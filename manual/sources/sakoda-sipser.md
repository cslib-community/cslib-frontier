<a id="anthropiccryptonotes2026sakodasipser"></a>
## anthropiccryptonotes2026sakodasipser

Anthropic crypto-notes, note 000166, *A Short Proof of the Sakoda–Sipser Conjecture*, written by Claude, at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (PDF SHA-256 `1a3aad4dcf6a13615923f06f1cafae918b2c635faaa3b3b77a1de2cfc3a6964d`).
Theorem 1.1 states that for `h ≥ 2` and `Σ_h ⊆ Σ ⊆ B_h` every two-way deterministic automaton recognizing `Live(Σ)` has at least `2^(⌊(h−2)/7⌋−1)` states.
[LowerBound.lean](../../CslibFrontier/Computability/Automata/OneWayLiveness/LowerBound.lean) states it as `two_pow_le_two_mul_card` for any alphabet mapped onto relations whose image contains the four letters, with the note's conclusion `2^⌊(h−2)/7⌋ ≤ 2 s`.
The automaton model is the note's (`Definitions.lean`), with moves written as `SignType`; it is `TwoWayHaltingDA` in [Halting.lean](../../CslibFrontier/Computability/Automata/TwoWayDA/Halting.lean).
The note's Lean was checked for `sorry`, `axiom` and `native_decide` before porting and contains none.
Its idempotent power `x^ω` is replaced by existential positive idempotent powers, and its statements about `Fin s` states by a `Fintype` state type.
The better exponent, the binary and fixed four-letter `Fin 4` formulations, the polynomial formulation `SakodaSipser` and Section 6 are not ported.

<a id="openai2026onewayliveness"></a>
## openai2026onewayliveness

OpenAI, *An exponential two-way deterministic state lower bound for one-way liveness*, preprint dated 25 September 2026, at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185` (PDF SHA-256 `612819217a2929102a0e55c00cc4fb606b733d1f90dda513d42bf47783e0a92e`).
Theorem 1.1 (p. 2) states for `h ≥ 2` a nondeterministic automaton with `h + 3` states and no left moves for `OWL_h` and `4(s + 2)^2 ≥ 2^⌊(h−2)/31⌋` for every equivalent `s`-state deterministic two-way automaton, with `s + 1` under time-zero acceptance.
The comparator statement `lean/ComparatorChallenges/OneWayLiveness.lean` at the same revision fixes the model: partial transitions, stay moves, accepting states, and a `positive` flag choosing transitive or reflexive-transitive runs.
[Halting.lean](../../CslibFrontier/Computability/Automata/TwoWayDA/Halting.lean) transcribes that model as `TwoWayPartialDA`, with head positions in `ℕ` instead of `Fin (length + 2)`; the endmarker axioms make the reachable configurations the same.
The deterministic bound is `two_pow_le_of_accepts_iff_live` in [LowerBound.lean](../../CslibFrontier/Computability/Automata/OneWayLiveness/LowerBound.lean), derived from the stronger bound of the note through a translation without new states, not through the source's Brauer-monoid argument (Sections 2–5), which is not formalized.
The nondeterministic automaton here is Mathlib's one-way `NFA` with `h` states, all initial and accepting (`accepts_guessPath`), not the source's two-way machine with `h + 3` states and one initial state.
The source's Lean scope document `lean/docs/129.md` places the liveness result in its comparator list.
