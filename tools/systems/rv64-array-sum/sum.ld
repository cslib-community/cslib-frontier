ENTRY(_start)

PHDRS {
    code PT_LOAD FLAGS(5);
}

SECTIONS {
    . = DEFINED(relocated) ? 0x12000 : 0x10000;
    .text.sum : { *(.text.sum) } :code
    . = ALIGN(0x1000);
    .text.entry : { *(.text.entry) } :code
}
