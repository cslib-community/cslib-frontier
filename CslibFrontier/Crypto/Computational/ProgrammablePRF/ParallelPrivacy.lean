/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Tactic.Negligible

/-!
# Privacy of Figure 7 (the privacy claim of Theorem 5.3)

This module proves the general functional programming privacy claim of Theorem 5.3 of Ghoshal, Zhou,
Shi and Peng [GhoshalZhouShiPeng2025] for the construction of Figure 7
(`Cslib.Crypto.ProgrammablePRF.parallel`). If the one-bit scheme `P` is PPT, satisfies programming
correctness and has δ-XOR functional programming privacy, then for every `δ′` and every family of
PPT functions on `ℓout`-bit words that is δ′-random-to-random in the sense of Definition 4.1, read
member by member against distinguishers with polynomially bounded advice
(`FunctionFamily.NonuniformRandomToRandom`), the construction has functional programming privacy
with error `ℓout · δ + δ′`: the paper's `(ℓout · δ)`-general functional programming privacy. The
proof takes the random-to-random property in the chosen-member form `FunctionFamily.RandomToRandom`,
because its step from Hybrid 4 to Hybrid 5 applies the property to the member that the adversary
picked at run time; `FunctionFamily.NonuniformRandomToRandom.randomToRandom` derives that form from
Definition 4.1's, for every family. The results entry `parallel-pprf` registers this claim. Of the
theorem's other claims, programming correctness is
`Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect`, and the explicit key-size and
running-time bounds stay open in #12289 (below).

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivate_of_nonuniformRandomToRandom`: the
  privacy claim of Theorem 5.3. For every family `F` of PPT functions that is δ′-random-to-random
  member by member against distinguishers with advice, the advantage of every adversary is at most
  `outLen n · δ n + δ′ n` plus a negligible function. `F` need not preserve length, which Definition
  4.2 assumes.
* `Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith`: the step for families that are
  δ′-random-to-random in the chosen-member sense, with the simulator of the paper's proof,
  `parallelSim outLen sim`.
* `Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate`: the same step as
  `(outLen · δ)`-general functional programming privacy (`GeneralFunctionalProgPrivate`), whose
  families preserve length, as in Definition 4.2, and are random-to-random in the chosen-member
  sense.

The proof chains the hybrids of Section B.2 (`…ParallelHybrids`): Hybrid 1 = Hybrid 2, Hybrid 2
to Hybrid 3 (programming correctness), Hybrid 3 to Hybrid 4 (the hop reduction, `ℓout · δ`),
Hybrid 4 to Hybrid 5 (the random-to-random reduction, `δ′`), Hybrid 5 = ideal.

## The error

The error is `outLen n · δ n + δ′ n`, exactly the paper's `ℓout · δ + δ′`. The negligible function
collects `outLen n · 2ν n` for the correctness error `ν` of `P` (Hybrids 2 and 3), `outLen n` times
the negligible term of δ-XOR privacy, `2^-n` for the hop index and the negligible term of the
random-to-random property.

## Deviations from Theorem 5.3

* **Random-to-random families.** Definition 4.1 is read as
  `FunctionFamily.NonuniformRandomToRandom`: for sequences of members, one per parameter, whose
  indices have polynomially bounded encodings, against uniform strict PPT tests with polynomially
  bounded advice; the module docstring of
  `CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom` lists the deviations of that
  reading. The steps `parallel_functionalProgPrivateWith` and
  `parallel_generalFunctionalProgPrivate` assume the chosen-member form
  `FunctionFamily.RandomToRandom`, which is stronger than the per-member condition against uniform
  strict-PPT distinguishers and is implied by Definition 4.1's per-member condition against
  distinguishers with advice (`FunctionFamily.NonuniformRandomToRandom.randomToRandom`).
* **Adversaries.** The adversaries of the δ-XOR privacy assumed of `P` and of the privacy concluded
  are uniform strict PPT, as everywhere in the library, where the paper's are non-uniform; the
  distinguishers of Definition 4.1 for the family have polynomially bounded advice.
* **Setting.** The deviations of the definitions in
  `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` apply: evaluation is deterministic, the
  lengths are fixed before the simulator, which may depend on them, and the adversary names the
  member of `F` by its index.
* **Domain.** The valid points are those of `P`, where Figure 7 assumes `{0, …, 2^ℓin − 2}` (module
  docstring of `CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel`).
* **Performance bounds.** Theorem 5.3's key sizes are stated only as a transfer from the one-bit
  scheme (`parallel_keySizeBounded`) and its running time only as strict PPT (`parallel_isPPT`). The
  explicit bounds stay open in #12289.
* **Number of output bits.** `outLen` is computable in polynomial time from the unary security
  parameter; the paper asks only that it be polynomially bounded. Computability makes the
  simulator and the reductions uniform.
* **Families of PPT functions.** `FunctionFamily.IsPPT` asks one strict-PPT machine to evaluate
  every member from its index, where the paper says "a family of PPT functions"; the hop reduction
  evaluates the member the adversary chose.
* **Length.** `F` need not preserve length (`FunctionFamily.PreservesLength`), which Definition 4.2
  assumes: the proof does not use it. Only `GeneralFunctionalProgPrivate`, the library's form of
  Definition 4.2, asks it of its families.
* **The hop index** is drawn by bounded rejection sampling (`parallelHopIndex`), which costs `2^-n`
  inside the negligible function.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type}

/-- **Privacy of Figure 7 with the simulator named, under the chosen-member random-to-random
hypothesis**: a step of Theorem 5.3 of [GhoshalZhouShiPeng2025], following its proof in Section B.2.
The theorem's privacy claim, for the families of Definition 4.1, is
`parallel_functionalProgPrivate_of_nonuniformRandomToRandom`, which follows from this step. If the
one-bit scheme `P` is PPT, satisfies programming correctness and has δ-XOR functional programming
privacy with the simulator `sim`, take any `δ′` and any family `F` of PPT functions that is
δ′-random-to-random in the chosen-member sense. Then `parallel P outLen` has functional programming
privacy with respect to `F`, with error `outLen n · δ n + δ′ n` and the simulator of the paper's
proof, `parallelSim outLen sim`: `outLen n` independent runs of `sim` and a uniform pad. `F` need
not preserve length (`FunctionFamily.PreservesLength`), which Definition 4.2 assumes.

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.
`F` is random-to-random in the sense of `FunctionFamily.RandomToRandom`, where the distinguisher
chooses the member, since the step from Hybrid 4 to Hybrid 5 applies the property to the member
that the adversary picked. This is stronger than the per-member condition of Definition 4.1 against
uniform strict-PPT distinguishers, and Definition 4.1's per-member condition against distinguishers
with advice implies it (`FunctionFamily.NonuniformRandomToRandom.randomToRandom`).

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits,
polynomially many since `outLen` is computable in polynomial time from unary. The error
`outLen n · δ n + δ′ n` is the paper's `ℓout · δ + δ′`. Privacy says something only where
`outLen n · δ n + δ′ n < 1`, which the hypotheses do not ensure (`δ` and `δ′` are arbitrary). -/
theorem parallel_functionalProgPrivateWith (P : ProgrammablePRF MasterKey ProgKey)
    (outLen : ℕ → ℕ) {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) {δ : ℕ → ℝ≥0} {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim)
    (hprivate : P.FunctionalProgPrivateWith encProgKey encBits (xorFamily P.outLen) sim δ)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {Index : Type} (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) {δ' : ℕ → ℝ≥0}
    (hF : F.IsPPT encIndex) (hrtr : F.RandomToRandom encIndex (P.parallel outLen).outLen δ') :
    (P.parallel outLen).FunctionalProgPrivateWith (encParallelProgKey encProgKey) encIndex F
      (parallelSim outLen sim) (fun n => outLen n * δ n + δ' n) := by
  obtain ⟨νc, hνc, hcor⟩ := hcorrect
  intro σ encσ adversary hA
  obtain ⟨νB, hνB, hB⟩ := hprivate (encParallelHopState encσ encProgKey)
    (parallelHopReduction P outLen sim F adversary)
    (isPPT_parallelHopReduction P outLen hP hsim hF houtLen hA)
  obtain ⟨νC, hνC, hC⟩ := hrtr (encProd encσ encBits) (parallelRtrReduction P outLen sim adversary)
    (isPPT_parallelRtrReduction P outLen hP hsim houtLen hA)
  have houtPoly : PolynomiallyBounded outLen := houtLen.polynomiallyBounded
  refine ⟨fun n => (outLen n : ℝ≥0) * (2 * νc n) + ((outLen n : ℝ≥0) * νB n +
      ((2 : ℝ≥0) ^ n)⁻¹) + νC n, by negligible, fun n => ?_⟩
  let frame := progPrivFrame (P.parallel outLen) adversary n
  have hhop := (advantage_parallelHopHybrid_le P outLen sim F adversary n (hbit n)).trans
    (add_le_add_left (mul_le_mul_right (hB n) _) _)
  refine Game.advantage_le_of_approxEq (calc
      Pr[(P.parallel outLen).progPrivRealGame F adversary n]
        = Pr[frame (parallelHyb2 P outLen F adversary n)] := by
          rw [eval_progPrivRealGame_parallel]
      _ ≈[_] Pr[frame (parallelHopHybrid P outLen sim F adversary n 0)] :=
          Game.approxEq_of_advantage_le (advantage_parallelHyb2_le P outLen sim F adversary n
            fun x b hx => hcor n x [b] hx (by simp [hbit]))
      _ ≈[_] Pr[frame (parallelHopHybrid P outLen sim F adversary n (outLen n))] :=
          Game.approxEq_of_advantage_le hhop
      _ = Pr[F.randomToRandomRealGame outLen (parallelRtrReduction P outLen sim adversary) n] := by
          rw [eval_parallelHopHybrid_last]
      _ ≈[_] Pr[FunctionFamily.randomToRandomIdealGame outLen
          (parallelRtrReduction P outLen sim adversary) n] := Game.approxEq_of_advantage_le (hC n)
      _ = Pr[(P.parallel outLen).progPrivIdealGame (parallelSim outLen sim) adversary n] := by
          rw [eval_progPrivIdealGame_parallelSim]) (le_of_eq ?_)
  push_cast
  ring

/-- **Privacy of Figure 7 under the chosen-member random-to-random hypothesis**: a step of Theorem
5.3 of [GhoshalZhouShiPeng2025], stated with the library's `GeneralFunctionalProgPrivate`. The
theorem's privacy claim, for the families of Definition 4.1 read member by member against
distinguishers with advice, is `parallel_functionalProgPrivate_of_nonuniformRandomToRandom`; it
follows from the same step, `parallel_functionalProgPrivateWith`, through
`FunctionFamily.NonuniformRandomToRandom.randomToRandom`. The chosen-member form
(`FunctionFamily.RandomToRandom`) is used because the proof's step from Hybrid 4 to Hybrid 5 applies
the random-to-random property to the member that the adversary picked at run time. It is stronger
than the per-member condition against uniform strict-PPT distinguishers, and implied by the
per-member condition against distinguishers with advice.

If the one-bit scheme `P` is PPT, satisfies programming correctness and has δ-XOR functional
programming privacy, then `parallel P outLen` has `(outLen · δ)`-general functional programming
privacy (`GeneralFunctionalProgPrivate`). For every `δ′` and every family `F` of PPT functions from
`outLen n`-bit words to `outLen n`-bit words that is δ′-random-to-random in the chosen-member
sense, the advantage is at most `outLen n · δ n + δ′ n` plus a negligible function. The simulator
is `parallelSim outLen sim` for a simulator `sim` of `P` (`parallel_functionalProgPrivateWith`).

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.

Lengths and error: the valid points of `P`, `outLen n` output bits (polynomially many), and the
δ-loss `outLen n · δ n`, exactly the paper's `ℓout · δ`. Privacy with respect to a
δ′-random-to-random family says something only where `outLen n · δ n + δ′ n < 1`, which the
hypotheses do not ensure. -/
theorem parallel_generalFunctionalProgPrivate (P : ProgrammablePRF MasterKey ProgKey)
    (outLen : ℕ → ℕ) {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) {δ : ℕ → ℝ≥0}
    (hprivate : P.XorFunctionalProgPrivate encProgKey δ)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (P.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encProgKey)
      (fun n => outLen n * δ n) := by
  obtain ⟨sim, hsim, hpriv⟩ := hprivate
  intro Index encIndex F δ' hF _ hrtr
  exact ⟨parallelSim outLen sim, isPPTOn_parallelSim outLen hsim houtLen,
    parallel_functionalProgPrivateWith P outLen hP hbit hcorrect hsim hpriv houtLen encIndex F hF
      hrtr⟩

/-- **The privacy claim of Theorem 5.3 of [GhoshalZhouShiPeng2025]**: general functional programming
privacy of Figure 7, for the families of Definition 4.1 read member by member against distinguishers
with polynomially bounded advice (`FunctionFamily.NonuniformRandomToRandom`). If the one-bit scheme
`P` is PPT, satisfies programming correctness and has δ-XOR functional programming privacy, then for
every `δ′` and every family `F` of PPT functions that is δ′-random-to-random in that sense,
`parallel P outLen` has functional programming privacy with respect to `F` with total error
`outLen n · δ n + δ′ n`: the paper's `(ℓout · δ)`-general functional programming privacy, whose
total error is `δ′ + ℓout · δ`. `F` need not map `outLen n`-bit words to `outLen n`-bit words
(`FunctionFamily.PreservesLength`), as the families of Definition 4.2 do. The proof composes
`parallel_functionalProgPrivateWith`, which asks the chosen-member form
`FunctionFamily.RandomToRandom`, with `FunctionFamily.NonuniformRandomToRandom.randomToRandom`.

The theorem's other claims are programming correctness, proved in `parallel_programmingCorrect`, and
explicit key-size and running-time bounds, which stay open in #12289: the library has a key-size
transfer from `P` (`parallel_keySizeBounded`) and strict PPT (`parallel_isPPT`). Deviations: the
adversaries of the δ-XOR privacy assumed of `P` and of the privacy concluded are uniform strict PPT,
where the paper's are non-uniform, while the distinguishers of Definition 4.1 have advice; the
number of output bits is computable in polynomial time from the unary security parameter, where the
paper asks only that it be polynomially bounded; the valid points are those of `P`, where Figure 7
assumes `{0, …, 2^ℓin − 2}`; one strict-PPT machine evaluates every member of `F` from its index
(`FunctionFamily.IsPPT`); and the setting deviations of
`CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` apply (deterministic evaluation, lengths
fixed before the simulator, members named by their index).

Lengths and error: the valid points of `P`, `outLen n` output bits (polynomially many), and the
error `outLen n · δ n + δ′ n`. Privacy says something only where this is below one, which the
hypotheses do not ensure. -/
theorem parallel_functionalProgPrivate_of_nonuniformRandomToRandom
    (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) {δ : ℕ → ℝ≥0}
    (hprivate : P.XorFunctionalProgPrivate encProgKey δ)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) {Index : Type}
    (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) {δ' : ℕ → ℝ≥0}
    (hF : F.IsPPT encIndex) (hrtr : F.NonuniformRandomToRandom encIndex outLen δ') :
    (P.parallel outLen).FunctionalProgPrivate (encParallelProgKey encProgKey) encIndex F
      (fun n => outLen n * δ n + δ' n) := by
  obtain ⟨sim, hsim, hpriv⟩ := hprivate
  exact ⟨parallelSim outLen sim, isPPTOn_parallelSim outLen hsim houtLen,
    parallel_functionalProgPrivateWith P outLen hP hbit hcorrect hsim hpriv houtLen encIndex F hF
      hrtr.randomToRandom⟩

end ProgrammablePRF

end Cslib.Crypto
