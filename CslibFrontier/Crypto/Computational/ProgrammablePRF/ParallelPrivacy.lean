/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Tactic.Negligible

/-!
# Privacy of Figure 7 under the chosen-member hypothesis (a step toward Theorem 5.3)

This module proves the privacy of Figure 7 under the chosen-member random-to-random hypothesis, a
step toward Theorem 5.3 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] and not the theorem
itself. If the one-bit scheme `P` is PPT, satisfies programming correctness and has δ-XOR functional
programming privacy, then the construction of Figure 7 (`Cslib.Crypto.ProgrammablePRF.parallel`) has
`(ℓout · δ)`-general functional programming privacy with respect to every family of PPT functions
that is random-to-random in the chosen-member sense of `FunctionFamily.RandomToRandom`. The source
result, Theorem 5.3 with Definition 4.1's per-member condition on the family and the theorem's
explicit key-size and running-time bounds, stays open in #12289. The chosen-member form is used
because the proof's step from Hybrid 4 to Hybrid 5 applies the random-to-random property to the
member that the adversary picked at run time. The programming correctness of Figure 7, another
component, is `Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect`.

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith`: for every family `F` of PPT
  functions that is δ′-random-to-random in the chosen-member sense, the advantage of every
  adversary is at most `outLen n · δ n + δ′ n` plus a negligible function, with the simulator of
  the paper's proof, `parallelSim outLen sim`.
* `Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate`: `(outLen · δ)`-general
  functional programming privacy (`GeneralFunctionalProgPrivate`), whose families are
  random-to-random in the chosen-member sense.

The proof chains the hybrids of Section B.2 (`…ParallelHybrids`): Hybrid 1 = Hybrid 2, Hybrid 2
to Hybrid 3 (programming correctness), Hybrid 3 to Hybrid 4 (the hop reduction, `ℓout · δ`),
Hybrid 4 to Hybrid 5 (the random-to-random reduction, `δ′`), Hybrid 5 = ideal.

## The error

The error is `outLen n · δ n + δ′ n`, exactly the paper's `ℓout · δ + δ′`. The negligible function
collects `outLen n · 2ν n` for the correctness error `ν` of `P` (Hybrids 2 and 3), `outLen n` times
the negligible term of δ-XOR privacy, `2^-n` for the hop index and the negligible term of the
random-to-random property.

## Deviations from Theorem 5.3

* **Random-to-random families.** `F` is random-to-random in the sense of
  `FunctionFamily.RandomToRandom`, where the distinguisher chooses the member. Against uniform
  distinguishers, as here, this is a stronger hypothesis on `F` than the per-member condition of
  Definition 4.1 (module docstring of `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`).
  Deriving it from that condition means fixing the adversary's coins and state, which takes a
  non-uniform argument. This is why the results here are a step toward Theorem 5.3 and not the
  theorem.
* **Performance bounds.** Theorem 5.3's key sizes are stated only as a transfer from the one-bit
  scheme (`parallel_keySizeBounded`) and its running time only as strict PPT (`parallel_isPPT`).
* **Number of output bits.** `outLen` is computable in polynomial time from the unary security
  parameter; the paper asks only that it be polynomially bounded. Computability makes the
  simulator and the reductions uniform.
* **Families of PPT functions.** `FunctionFamily.IsPPT` asks one strict-PPT machine to evaluate
  every member from its index, where the paper says "a family of PPT functions"; the hop reduction
  evaluates the member the adversary chose.
* **Length.** With the simulator named, `F` need not preserve length
  (`FunctionFamily.PreservesLength`), which Definition 4.2 assumes.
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
hypothesis**: a step toward Theorem 5.3 of [GhoshalZhouShiPeng2025], not the theorem itself,
following its proof in Section B.2. Theorem 5.3 stays open in #12289
(`parallel_generalFunctionalProgPrivate`). If the one-bit scheme `P` is PPT, satisfies programming
correctness and has δ-XOR functional programming privacy with the simulator `sim`, take any `δ′` and
any family `F` of PPT functions that is δ′-random-to-random in the chosen-member sense. Then
`parallel P outLen` has functional programming privacy with respect to `F`, with error
`outLen n · δ n + δ′ n` and the simulator of the paper's proof, `parallelSim outLen sim`: `outLen n`
independent runs of `sim` and a uniform pad. `F` need not preserve length
(`FunctionFamily.PreservesLength`), which Definition 4.2 assumes.

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.
`F` is random-to-random in the sense of `FunctionFamily.RandomToRandom`, where the distinguisher
chooses the member, since the step from Hybrid 4 to Hybrid 5 applies the property to the member
that the adversary picked. Against uniform distinguishers, this is a stronger hypothesis on `F`
than the per-member condition of Definition 4.1.

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits,
polynomially many since `outLen` is computable in polynomial time from unary. The error
`outLen n · δ n + δ′ n` is the paper's `ℓout · δ + δ′`. It is below one only if
`δ n < 1 / outLen n`, which the hypotheses do not ensure (`δ` and `δ′` are arbitrary); where it is
at least one, privacy says nothing. -/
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

/-- **Privacy of Figure 7 under the chosen-member random-to-random hypothesis**: a step toward
Theorem 5.3 of [GhoshalZhouShiPeng2025], not the theorem itself. The source result is Theorem 5.3
with Definition 4.1's per-member condition on the family and the theorem's explicit key-size and
running-time bounds; it stays open in #12289. The chosen-member form
(`FunctionFamily.RandomToRandom`) is used because the proof's step from Hybrid 4 to Hybrid 5 applies
the random-to-random property to the member that the adversary picked at run time. Against uniform
distinguishers, as here, it is a stronger hypothesis on a family than the per-member condition.

If the one-bit scheme `P` is PPT, satisfies programming correctness and has δ-XOR functional
programming privacy, then `parallel P outLen` has `(outLen · δ)`-general functional programming
privacy (`GeneralFunctionalProgPrivate`). For every `δ′` and every family `F` of PPT functions from
`outLen n`-bit words to `outLen n`-bit words that is δ′-random-to-random in the chosen-member
sense, the advantage is at most `outLen n · δ n + δ′ n` plus a negligible function. The simulator
is `parallelSim outLen sim` for a simulator `sim` of `P` (`parallel_functionalProgPrivateWith`).

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.

Lengths and error: the valid points of `P`, `outLen n` output bits (polynomially many), and the
δ-loss `outLen n · δ n`, exactly the paper's `ℓout · δ`. It is below one only if
`δ n < 1 / outLen n`, which the hypotheses do not ensure. -/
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

end ProgrammablePRF

end Cslib.Crypto
