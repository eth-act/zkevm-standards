/* CLI and platform adapters for the model emitted by Sail 0.20.2. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <lean/lean.h>

#include "cJSON.h"
#include "rts.h"
#include "zkvm_model.h"

unit cancel_reservation(unit arg);
unit load_reservation(uint64_t addr, int64_t width);
bool match_reservation(uint64_t addr);
bool valid_reservation(unit arg);
bool sys_enable_experimental_extensions(unit arg);
static void zkvm_c_accel_kernel(zz5listz8z5bvz9 *out, uint64_t slot, zz5listz8z5bvz9 input);

#include "zkvm_model.c"
#include "config-embedded.h"

/* This single-run harness does not use the runtime argument or coverage driver. */
void (*sail_rts_set_coverage_file)(const char *) = NULL;
void model_pre_exit(void) {}

static void die(const char *message)
{
    fprintf(stderr, "error: %s\n", message);
    exit(1);
}

#include "accelerators.inc"

static void *allocate(size_t count, size_t size)
{
    void *memory = calloc(count, size);
    if (!memory && count != 0)
        die("out of memory");
    return memory;
}

static zz5vecz8z5bv8z9 read_file(const char *path)
{
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END) != 0)
        die(path);
    long length = ftell(file);
    if (length < 0 || fseek(file, 0, SEEK_SET) != 0)
        die(path);
    zz5vecz8z5bv8z9 bytes;
    CREATE(zz5vecz8z5bv8z9)(&bytes);
    internal_vector_init_zz5vecz8z5bv8z9(&bytes, length);
    for (long index = 0; index < length; ++index) {
        int byte = getc(file);
        if (byte == EOF)
            die(path);
        bytes.data[index] = (unsigned)byte;
    }
    fclose(file);
    return bytes;
}

static uint64_t integer(const char *text, unsigned base)
{
    if (!text || !*text || (base == 16 && strncmp(text, "0x", 2) != 0))
        die("invalid numerical argument");
    const char *digits = text + (base == 16 ? 2 : 0);
    if (!*digits || digits[strspn(digits, base == 16 ? "0123456789abcdefABCDEF" : "0123456789")])
        die("invalid numerical argument");
    errno = 0;
    uint64_t value = strtoull(digits, NULL, base);
    if (errno)
        die("numerical argument exceeds 64 bits");
    return value;
}

static struct zzzkvm_range read_range(const cJSON *value)
{
    const char *base = cJSON_GetStringValue(cJSON_GetObjectItemCaseSensitive(value, "base"));
    const char *size = cJSON_GetStringValue(cJSON_GetObjectItemCaseSensitive(value, "size"));
    return (struct zzzkvm_range){.zbase = integer(base, 16), .zsizze = integer(size, 16)};
}

static struct zzzkvm_memory_profile read_profile(const char *path)
{
    zz5vecz8z5bv8z9 bytes = read_file(path);
    char *text = allocate(bytes.len + 1, sizeof(*text));
    for (size_t i = 0; i < bytes.len; ++i)
        text[i] = (char)bytes.data[i];
    cJSON *json = cJSON_ParseWithOpts(text, NULL, true);
    KILL(zz5vecz8z5bv8z9)(&bytes);
    free(text);
    if (!json)
        die("invalid profile JSON");

    struct zzzkvm_memory_profile profile;
    CREATE(zzzkvm_memory_profile)(&profile);
    profile.zaddress_space = read_range(cJSON_GetObjectItemCaseSensitive(json, "address_space"));
    profile.zstack = read_range(cJSON_GetObjectItemCaseSensitive(json, "stack"));
    profile.zinput = read_range(cJSON_GetObjectItemCaseSensitive(json, "input"));
    const char *perm = cJSON_GetStringValue(cJSON_GetObjectItemCaseSensitive(json, "exec_perm"));
    if (!perm || (strcmp(perm, "x") != 0 && strcmp(perm, "rx") != 0))
        die("invalid profile executable permission");
    profile.zexec_perm = strcmp(perm, "x") == 0 ? zZKVM_EXEC_X : zZKVM_EXEC_RX;
    const cJSON *boot = cJSON_GetObjectItemCaseSensitive(json, "boot_addr");
    if (!cJSON_IsNull(boot)) {
        lbits address;
        CREATE(lbits)(&address);
        address.len = 64;
        mpz_set_ui(*address.bits, integer(cJSON_GetStringValue(boot), 16));
        zSomezIbzK(&profile.zboot_addr, address);
        KILL(lbits)(&address);
    }
    const cJSON *memory = cJSON_GetObjectItemCaseSensitive(json, "memory");
    if (!cJSON_IsArray(memory))
        die("profile memory must be an array");
    struct node_zz5listz8z5structz0zzzzzzkvm_rangez9 **tail = &profile.zmemory;
    for (const cJSON *item = memory->child; item; item = item->next) {
        *tail = allocate(1, sizeof(**tail));
        (*tail)->rc = 1;
        (*tail)->hd = read_range(item);
        tail = &(*tail)->tl;
    }
    cJSON_Delete(json);
    return profile;
}

static void observation(const char *outcome)
{
    printf("outcome=%s output=", outcome);
    size_t length = 0;
    for (zz5listz8z5bvz9 item = zzzkvm_output_rev; item; item = item->tl)
        ++length;
    uint8_t *bytes = allocate(length, sizeof(*bytes));
    size_t index = length;
    for (zz5listz8z5bvz9 item = zzzkvm_output_rev; item; item = item->tl)
        bytes[--index] = (uint8_t)mpz_get_ui(*item->hd.bits);
    for (index = 0; index < length; ++index)
        printf("%02x", bytes[index]);
    free(bytes);
    printf(" misaligned=%" PRIu64 "\n", zzzkvm_misaligned_accesses);
}

static void report_outcome(void)
{
    if (have_exception) {
        observation("stuck:model error");
        return;
    }
    if (zzzkvm_halt.kind == Kind_zNonezIUzzkvm_outcomezK) {
        observation("lean_out_of_fuel");
        return;
    }
    struct zzzkvm_outcome halt = zzzkvm_halt.variants.zSomezIUzzkvm_outcomezK;
    char message[256];
    switch (halt.kind) {
        case Kind_zZKVM_Success: observation("success"); break;
        case Kind_zZKVM_Fault: observation("fault"); break;
        case Kind_zZKVM_Failure:
            snprintf(message, sizeof(message), "failure:%" PRIu32, (uint32_t)halt.variants.zZKVM_Failure);
            observation(message);
            break;
    }
}

#include "memory.inc"

unit cancel_reservation(unit arg) { return UNIT; }
unit load_reservation(uint64_t addr, int64_t width) { die("reservation extension disabled"); return UNIT; }
bool match_reservation(uint64_t addr) { return false; }
bool valid_reservation(unit arg) { return false; }
bool sys_enable_experimental_extensions(unit arg) { return false; }
unit zplat_term_write(uint64_t value) { die("platform terminal unsupported"); return UNIT; }

int main(int argc, char **argv)
{
    bool validate = argc > 1 && strcmp(argv[1], "--validate") == 0;
    bool decodes = argc > 1 && strcmp(argv[1], "--check-exec-decodes") == 0;
    bool sample = argc > 1 && strcmp(argv[1], "--sample-prefix") == 0;
    int offset = (validate || decodes || sample) ? 2 : 1;
    bool canary = !validate && !decodes && argc > offset && strcmp(argv[offset], "--canary") == 0;
    if (canary)
        ++offset;
    int count = argc - offset;
    if ((validate || decodes) ? count != 2 : (count != 3 && count != 4))
        die("usage: zkvm-run [--sample-prefix] [--canary] PROFILE ELF INPUT [FUEL] or zkvm-run --validate|--check-exec-decodes PROFILE ELF");
    if (sample && count != 4)
        die("--sample-prefix requires an explicit FUEL");

    initialize_accelerators();
    sail_config_set_string(model_config);
    model_init();
    for (int reg = 1; reg <= 31; ++reg)
        zwX(reg, canary ? UINT64_C(0xa5a5a5a5a5a5a500) + (uint64_t)reg : 0);

    struct zzzkvm_memory_profile profile = read_profile(argv[offset]);
    struct zoptionzIszK profile_error;
    CREATE(zoptionzIszK)(&profile_error);
    zzzkvm_profile_error(&profile_error, profile);
    if (profile_error.kind == Kind_zSomezIszK)
        die(profile_error.variants.zSomezIszK);
    KILL(zoptionzIszK)(&profile_error);

    zz5vecz8z5bv8z9 elf = read_file(argv[offset + 1]);
    struct zresultzIRzzkvm_imagezCszK image;
    CREATE(zresultzIRzzkvm_imagezCszK)(&image);
    zzzkvm_validate(&image, profile, elf);
    if (image.kind == Kind_zErrzIRzzkvm_imagezCszK) {
        printf("REJECT %s\n", image.variants.zErrzIRzzkvm_imagezCszK);
        return 2;
    }
    if (validate) {
        puts("OK");
        return 0;
    }
    struct zzzkvm_image accepted = image.variants.zOkzIRzzkvm_imagezCszK;
    zzzkvm_install(profile, accepted, elf);
    if (decodes) {
        struct zoptionzIizK invalid;
        CREATE(zoptionzIizK)(&invalid);
        zzzkvm_exec_undecodable(&invalid, elf, accepted.zelf.zphdrs);
        if (invalid.kind == Kind_zSomezIizK) {
            gmp_printf("UNDECODABLE 0x%Zx\n", invalid.variants.zSomezIizK);
            return 3;
        }
        puts("OK");
        return 0;
    }

    zz5vecz8z5bv8z9 input = read_file(argv[offset + 2]);
    if (!zzzkvm_provide_input(input)) {
        puts("REJECT input larger than the input region");
        return 2;
    }
    uint64_t fuel = count == 4 ? integer(argv[offset + 3], 10) : 50000000;
    if (sample)
        printf("sample=bounded fuel=%" PRIu64 " gprs=%s\n", fuel, canary ? "canary" : "zero");
    while (fuel != 0 && !have_exception && zzzkvm_halt.kind == Kind_zNonezIUzzkvm_outcomezK) {
        --fuel;
        zzzkvm_step(UNIT);
    }
    report_outcome();
    return 0;
}
