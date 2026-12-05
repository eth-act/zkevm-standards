/* _start sets PC to main directly, without a decoded jump. Before the alignment
 * gate, the coincident host binding intercepted that PC instead of faulting. */
__asm__(".pushsection .text\n"
        ".balign 4\n"
        ".2byte 0x0001\n"
        ".globl main, zkvm_keccak256\n"
        "main:\n"
        "zkvm_keccak256:\n"
        ".4byte 0x00008067\n" /* ret: also expose a silent rounded/skipped fetch. */
        ".popsection\n");
