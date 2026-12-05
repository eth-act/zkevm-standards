OUTPUT_ARCH(riscv)
ENTRY(_start)
PHDRS {
    host PT_LOAD FLAGS(5);
    code PT_LOAD FLAGS(5);
    left PT_LOAD FLAGS(4);
    right PT_LOAD FLAGS(6);
}
SECTIONS {
    . = 0x80000000;
    .text.zkvm_host : { KEEP(*(.text.zkvm_host)) } :host
    . = 0x80001000;
    .text : { *(.text) } :code
    . = 0x80001804;
    .seam.left : { *(.seam.left) } :left
    .seam.right : { *(.seam.right) } :right
    /DISCARD/ : { *(.comment) *(.riscv.attributes) *(.note*) }
}
