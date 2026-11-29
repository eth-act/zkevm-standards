/* Freestanding static startup for the reference-linked RV64IM guest. */
typedef void (*init_fn)(void);
typedef void (*destructor_fn)(void *);

extern init_fn __preinit_array_start[], __preinit_array_end[];
extern init_fn __init_array_start[], __init_array_end[];
extern init_fn __fini_array_start[], __fini_array_end[];

extern int main(void);
extern void __zkvm_ref_exit(int code) __attribute__((noreturn));

struct registration {
    destructor_fn call;
    void *arg;
    void *dso;
};

static struct registration registrations[256];
static unsigned registration_count;
void *__dso_handle = &__dso_handle;

int __cxa_atexit(destructor_fn call, void *arg, void *dso)
{
    if (registration_count == sizeof(registrations) / sizeof(registrations[0]))
        return -1;
    registrations[registration_count++] = (struct registration){call, arg, dso};
    return 0;
}

void __cxa_finalize(void *dso)
{
    for (unsigned index = registration_count; index != 0;) {
        struct registration *entry = &registrations[--index];
        if (entry->call && (!dso || dso == entry->dso)) {
            destructor_fn call = entry->call;
            entry->call = 0;
            call(entry->arg);
        }
    }
}

__attribute__((noreturn)) void __zkvm_ref_start(void)
{
    for (init_fn *call = __preinit_array_start; call != __preinit_array_end; ++call)
        (*call)();
    for (init_fn *call = __init_array_start; call != __init_array_end; ++call)
        (*call)();

    int code = main();
    __cxa_finalize(0);
    for (init_fn *call = __fini_array_end; call != __fini_array_start;)
        (*--call)();
    __zkvm_ref_exit(code);
}
