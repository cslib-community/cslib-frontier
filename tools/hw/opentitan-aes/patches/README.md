# Patch stacks

Local modifications of the vendored OpenTitan files are kept as patch stacks, never as edits of
`upstream/`. A stack is a directory `patches/<stack>/` with a file `series` (one patch file name
per line, applied in order with `patch -p1` to a copy of `upstream/`) and the patches themselves,
named `NNNN-<topic>.patch`. Every patch starts with a header naming its author, its purpose and
"Modified from OpenTitan (Apache-2.0)", and every file it changes gains a line
"Modified by cslib-frontier contributors" below its OpenTitan copyright line (Apache-2.0,
section 4(b)). A generator that applies a stack records the SHA-256 of each applied patch.

- `wddl/`: the WDDL netlist (`generate.sh`, the default stack). It is empty: the WDDL
  substitution is done on the gate netlist by `wddl.py`, and the parameters of the unmasked core
  are set in `synth.ys`, so no RTL change is needed.
- Masked variants of the core (key remasking, masking randomness from a separately keyed
  CTR_DRBG) are separate stacks owned by the masking work, applied to the same `upstream/` copy.
