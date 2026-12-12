# Patch stacks

Local modifications of the vendored OpenTitan files are kept as patch stacks, never as edits of
`upstream/`. A stack is a directory `patches/<stack>/` with a file `series` (one patch file name
per line, applied in order with `patch -p1` to a copy of `upstream/`) and the patches themselves,
named `NNNN-<topic>.patch`. Every patch starts with a header naming its author, its purpose and
"Modified from OpenTitan (Apache-2.0)", and every file it changes gains a line
"Modified by cslib-frontier contributors" below its OpenTitan copyright line (Apache-2.0,
section 4(b)). A generator that applies a stack records the SHA-256 of each applied patch.

