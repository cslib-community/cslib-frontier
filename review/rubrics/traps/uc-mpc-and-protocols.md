# Trap card: UC, MPC, and interactive protocols

Load this card from trusted `main` when authoring or reviewing changes under
`CslibFrontier/Crypto/Protocols/UC/`, `CslibFrontier/Crypto/Protocols/MPC/`, or interactive
protocol modules. Deduplicated against
[manual/workflows/uc-tcb-audit.md](../../../manual/workflows/uc-tcb-audit.md) (which holds the full
TCB glossary, Canetti ITM comparison, and 6-step unfolding triage); check these 9 modeling traps
before approving any UC/MPC headline:

1. **Corruption view includes state and coins (on new/modified models or routers):** Because
   `corruptRouter` only redirects I/O for `i ∈ C`, verify that corrupted parties receive their full
   internal state, keys, and random coins when modeled as corrupted, backed by a key- or
   record-exposure attack witness when introducing or modifying corruption models.
2. **Ideal functionality loopholes (`C = ∅` and leak-everything test):** With corruption set
   `C = ∅`, verify the ideal functionality delivers correct output (no uncorrupted abort) and uses
   no opaque unrealizable init keys or control-bit leaks. On PRs introducing or modifying a
   functionality or security predicate, also verify a leak-everything functionality fails security.
3. **Non-empty `Environment` and `Profile` classes (on new/modified classes):** Check that
   `MPC.Environment` or `Profile`-restricted adversary/tester classes are not silently emptied by
   off-support or empty-fiber predicates; require a concrete inhabitant (including the dummy
   adversary where applicable) distinguishing a broken protocol when introducing or changing those
   classes.
4. **Simulator budget fixed before the environment:** Verify simulator runtime/call budgets are
   explicit functions of the adversary budget fixed before quantifying over the environment (no
   tautological runtime-sharpness bounds).
5. **Port and wire routing:** Verify directed write discipline, tuple-component binding in
   decoders, and negative port-separation checks so honest parties communicate only over modeled
   channels.
6. **Local vs. global setup programmability:** Tag each setup explicitly as local
   (simulator-programmable, such as `fcrs`, `fro`, `fcom`) or global (`GlobalSetup`, shared without
   simulator interposition). Reject any simulator that reprograms a global setup.
7. **Ideal-primitive stand-ins (`_ideal`):** An `_ideal` theorem is a step, not a headline result,
   unless paired with a bridge to the real primitive (or explicitly named and documented as a
   rule-2 intermediate step).
8. **No honest secret inputs to the simulator:** Check simulator signatures directly; a simulator
   must never take honest parties' secret inputs or uncorrupted private randomness as arguments.
9. **Explicit security qualifiers:** Semi-honest, static-corruption, call-bounded (unbounded
   simulator), or synchronous-barrier theorems must carry those qualifiers in their names,
   docstrings, and PR titles.
