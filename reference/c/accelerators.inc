/* Representation-only bridge from generated Sail lists to the shared Lean kernel. */
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_zkvm_x2daccelerators_ZkvmAccelerators(uint8_t builtin);
extern lean_object *zkvm_lean_accel_kernel(uint8_t slot, lean_object *input);

static void initialize_accelerators(void)
{
    lean_initialize_runtime_module();
    lean_object *result = initialize_zkvm_x2daccelerators_ZkvmAccelerators(1);
    if (!lean_io_result_is_ok(result))
        die("cannot initialize the Lean accelerator kernel");
    lean_dec_ref(result);
    lean_io_mark_end_initialization();
}

static void zkvm_c_accel_kernel(zz5listz8z5bvz9 *out, uint64_t slot, zz5listz8z5bvz9 input)
{
    size_t size = 0;
    for (zz5listz8z5bvz9 current = input; current; current = current->tl)
        ++size;
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    uint8_t *data = lean_sarray_cptr(bytes);
    size_t i = 0;
    for (zz5listz8z5bvz9 current = input; current; current = current->tl)
        data[i++] = (uint8_t)CONVERT_OF(fbits, lbits)(current->hd, true);

    lean_object *result = zkvm_lean_accel_kernel((uint8_t)slot, bytes);
    const uint8_t *output = lean_sarray_cptr(result);
    KILL(zz5listz8z5bvz9)(out);
    // Sail's generated cons operation supports prepending to the same list.
    lbits byte;
    CREATE(lbits)(&byte);
    for (size_t length = lean_sarray_size(result); length > 0; --length) {
        CONVERT_OF(lbits, fbits)(&byte, output[length - 1], 8, true);
        zconsz3z5bv(out, byte, *out);
    }
    KILL(lbits)(&byte);
    lean_dec_ref(result);
}
