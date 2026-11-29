/* Initialization tracking for Sail RTS bytes, independent of the permission
 * checks in the generated machine. Every load and fetch goes through these
 * callbacks. The C backend's RTS otherwise supplies zero for missing bytes. */
#define PAGE_SHIFT 12
#define PAGE_SIZE (1U << PAGE_SHIFT)
#define PAGE_BUCKETS 1024U

struct initialized_page {
    uint64_t number;
    unsigned char written[PAGE_SIZE / 8];
    struct initialized_page *next;
};

static struct initialized_page *initialized[PAGE_BUCKETS];

static struct initialized_page *initialized_page(uint64_t addr, bool create)
{
    uint64_t page = addr >> PAGE_SHIFT;
    unsigned bucket = (page ^ (page >> 17)) % PAGE_BUCKETS;
    for (struct initialized_page *entry = initialized[bucket]; entry; entry = entry->next)
        if (entry->number == page)
            return entry;
    if (!create)
        return NULL;
    struct initialized_page *entry = allocate(1, sizeof(*entry));
    entry->number = page;
    entry->next = initialized[bucket];
    initialized[bucket] = entry;
    return entry;
}

static uint64_t access_size(uint64_t addr, const mpz_t size)
{
    if (!mpz_fits_ulong_p(size))
        die("invalid memory callback width");
    uint64_t count = mpz_get_ui(size);
    if (count && addr > UINT64_MAX - (count - 1))
        die("wrapping memory callback");
    return count;
}

static void check_initialized(uint64_t addr, uint64_t count)
{
    for (uint64_t index = 0; index < count; ++index) {
        const struct initialized_page *page = initialized_page(addr + index, false);
        unsigned offset = (addr + index) & (PAGE_SIZE - 1);
        if (!page || !(page->written[offset / 8] & (1U << (offset % 8)))) {
            observation("stuck:unspecified memory read");
            exit(0);
        }
    }
}

void emulator_read_mem(lbits *data, uint64_t addr_size, sbits addr, const mpz_t size)
{
    check_initialized(addr.bits, access_size(addr.bits, size));
    platform_read_mem(data, 0, addr_size, addr, size);
}

void emulator_read_mem_ifetch(lbits *data, uint64_t addr_size, sbits addr, const mpz_t size)
{
    emulator_read_mem(data, addr_size, addr, size);
}

void emulator_read_mem_exclusive(lbits *data, uint64_t addr_size, sbits addr, const mpz_t size)
{
    die("exclusive memory access unsupported");
}

bool emulator_write_mem(uint64_t addr_size, sbits addr, const mpz_t size, lbits data)
{
    uint64_t count = access_size(addr.bits, size);
    if (!platform_write_mem(0, addr_size, addr, size, data))
        return false;
    for (uint64_t index = 0; index < count; ++index) {
        struct initialized_page *page = initialized_page(addr.bits + index, true);
        unsigned offset = (addr.bits + index) & (PAGE_SIZE - 1);
        page->written[offset / 8] |= 1U << (offset % 8);
    }
    return true;
}

bool emulator_write_mem_exclusive(uint64_t addr_size, sbits addr, const mpz_t size, lbits data)
{
    die("exclusive memory access unsupported");
    return false;
}
