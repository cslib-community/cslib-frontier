ENTRY(select_word)

PHDRS {
    code PT_LOAD FLAGS(5);
}

SECTIONS {
    . = 0x10000;
    .text : { *(.text) } :code
}
