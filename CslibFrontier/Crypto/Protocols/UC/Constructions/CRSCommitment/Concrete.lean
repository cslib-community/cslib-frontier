/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Tactic.EncLen

/-!
# Concrete Security for CRS-Hybrid Dual-Mode DDH UC Commitment

This module proves concrete DDH-to-UC security theorems for `crsCommitProtocol F d` realizing
`fcom` in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid pull-based word-port UC
model (`#11047`, `#6043`, `#4088`), built additively on `CRSCommitment.Security` and
`CRSCommitment.Realize` with zero edits to existing UC files:

* `DDHWithinTime F d κ t D`: uniform halting `ComputesInTimeOn F.encDDHInput encBool`
  predicate bounding DDH distinguisher `D` within `t` steps on every `F.DDHInput` with
  `secParam = κ` and `groupParameters = d κ`.
* `ddhWithinTime_of_isPPT` and `ddh_of_indistinguishableWithin`: concrete-to-asymptotic DDH
  bridge showing `Game.IndistinguishableWithin ... (DDHWithinTime F d) ε` implies
  `F.DDH (fun n => PMF.pure (d n))` whenever `d` is polytime and `ε` is negligible along
  polynomially bounded step schedules.
* `crsCommit_dummy_advantage_le_of_ddhWithin` and `crsCommit_advantage_le_of_ddhWithin`:
  concrete UC real-vs-ideal bounds across all four static corruption sets `C ⊆ Fin 2`:
  - `C = {0, 1}` (`0 ∈ C ∧ 1 ∈ C`): `0`;
  - `C = {0}` (`0 ∈ C ∧ 1 ∉ C`): `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`;
  - honest committer (`0 ∉ C`): `ε κ (T κ) + 7 / 2 ^ κ` for a polynomially bounded `T`.
* `crsCommit_corrupt_indistinguishableWithin`: unconditional `Game.IndistinguishableWithin`
  bound when committer `0 ∈ C`.
* `crsCommit_emulatesOn_of_ddhWithin`: derives `Computational.EmulatesOn` directly from
  concrete `Game.IndistinguishableWithin` DDH security.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DDHWithinTime`: concrete halting-time predicate on
  `F.DDHDistinguisher` relative to group description schedule `d`.

## Main results

* `Cslib.Crypto.Protocols.UC.ddhWithinTime_of_isPPT`: any `DDHDistinguisher.IsPPT` admits a
  polynomially bounded `DDHWithinTime` step schedule when `d` is polytime.
* `Cslib.Crypto.Protocols.UC.ddh_of_indistinguishableWithin`: concrete DDH implies asymptotic
  `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.UC.crsCommit_dummy_advantage_le_of_ddhWithin`,
  `Cslib.Crypto.Protocols.UC.crsCommit_advantage_le_of_ddhWithin`: concrete 4-case UC
  advantage bounds from `Game.IndistinguishableWithin` DDH security.
* `Cslib.Crypto.Protocols.UC.crsCommit_corrupt_indistinguishableWithin`: unconditional
  `Game.IndistinguishableWithin` security for corrupt-committer sets `0 ∈ C`.
* `Cslib.Crypto.Protocols.UC.crsCommit_emulatesOn_of_ddhWithin`: asymptotic
  `Computational.EmulatesOn` corollary from concrete DDH security.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  $\mathcal{F}_{\mathrm{crs}}$-hybrid UC commitment context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 3.11 and 10.5 (Attack Game 10.6, concrete DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete DDH halting-time predicate and asymptotic bridge -/

/-- Concrete halting-time predicate for `F.DDHDistinguisher`: there exists a uniform fair-coin
machine realizing `D` on `F.encDDHInput` within `T x` steps, with `T x ≤ t` on every input with
`x.secParam = κ` and `x.groupParameters = d κ`. -/
@[expose] def DDHWithinTime (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ t : ℕ) (D : F.DDHDistinguisher) : Prop :=
  ∃ T : F.DDHInput → ℕ,
    ComputesInTimeOn F.encDDHInput encBool T
      (fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ∧
    ∀ x : F.DDHInput, x.secParam = κ → x.groupParameters = d κ → T x ≤ t

private theorem length_encDDHInput_le (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {x : F.DDHInput} {κ : ℕ} (hk : x.secParam = κ) (hd : x.groupParameters = d κ) :
    (F.encDDHInput x).length ≤
      2 * (κ + 1) + 2 * (F.encDesc (d κ)).length + 6 * elemLenBound F (d κ) + 10 := by
  rcases x with ⟨⟨sec, desc, lp, rp⟩, cs⟩
  dsimp only at hk hd
  subst hk hd
  have h1 : (F.encode (d sec) lp).length ≤ elemLenBound F (d sec) :=
    length_encode_le_elemLenBound F (d sec) lp
  have h2 : (F.encode (d sec) rp).length ≤ elemLenBound F (d sec) :=
    length_encode_le_elemLenBound F (d sec) rp
  have h3 : (F.encode (d sec) cs).length ≤ elemLenBound F (d sec) :=
    length_encode_le_elemLenBound F (d sec) cs
  simp only [PrimeOrderGroupFamily.encDDHInput_apply, PrimeOrderGroupFamily.encDDHInputFields]
  enc_len [encUnary_apply]

/-- Any strict-PPT DDH distinguisher admits a polynomially bounded `DDHWithinTime F d` step
schedule whenever `d` is computable in polynomial time. -/
theorem ddhWithinTime_of_isPPT {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {D : F.DDHDistinguisher}
    (hD : D.IsPPT) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ κ, DDHWithinTime F d κ (T κ) D := by
  obtain ⟨T₀, hT₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d₀, hle⟩ := hT₀.exists_le
  have hdescPB : PolynomiallyBounded (fun κ => (F.encDesc (d κ)).length) := by
    obtain ⟨c', d', h⟩ := hd.polyBounded_length.exists_le
    exact PolynomiallyBounded.of_forall_le c' d' (fun κ => by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using h κ)
  have helemPB : PolynomiallyBounded (fun κ => elemLenBound F (d κ)) := by
    obtain ⟨c', d', h⟩ := (computableInPolyTime_elemLenBound F hd).polyBounded_length.exists_le
    exact PolynomiallyBounded.of_forall_le c' d' (fun κ => by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using h κ)
  let B : ℕ → ℕ := fun κ =>
    2 * (κ + 1) + 2 * (F.encDesc (d κ)).length + 6 * elemLenBound F (d κ) + 10
  have hBPB : PolynomiallyBounded B :=
    ((((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 1))).add
      ((PolynomiallyBounded.const 2).mul hdescPB)).add
      ((PolynomiallyBounded.const 6).mul helemPB)).add (.const 10)
  let T : ℕ → ℕ := fun κ => c * (B κ + 1) ^ d₀
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((hBPB.add (.const 1)).pow d₀)
  refine ⟨T, hT, fun κ => ⟨T₀, hcomp, fun x hk hdx => ?_⟩⟩
  have hlen : (F.encDDHInput x).length ≤ B κ := length_encDDHInput_le F hk hdx
  exact (hle x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d₀))

/-- Concrete `(DDHWithinTime F d, ε)` indistinguishability implies asymptotic
`PrimeOrderGroupFamily.DDH` when `d` is polytime and `ε` is negligible along every polynomially
bounded step schedule. -/
theorem ddh_of_indistinguishableWithin {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => PMF.pure (d n)))
      (F.ddhRandomGame (fun n => PMF.pure (d n))) (DDHWithinTime F d) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    F.DDH (fun n => PMF.pure (d n)) :=
  Game.IndistinguishableWithin.indistinguishable PolynomiallyBounded hDDH
    (fun _ hD => ddhWithinTime_of_isPPT hd hD) hneg

/-! ### Concrete 4-case UC commitment security and asymptotic corollary -/

/-- **Concrete UC commitment bound for `dummyAdversary`:** given concrete `(DDHWithinTime F d, ε)`
DDH security, any strict-PPT environment `Z` and strict-PPT sampler `draw` admit a polynomially
bounded DDH-reduction schedule `T` such that across all four static corruption sets `C ⊆ Fin 2`,
the real-vs-ideal advantage is `0` for `C = {0, 1}`, `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for
`C = {0}`, and `ε κ (T κ) + 7 / 2 ^ κ` when committer `0` is honest (`0 ∉ C`). -/
theorem crsCommit_dummy_advantage_le_of_ddhWithin {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => PMF.pure (d n)))
      (F.ddhRandomGame (fun n => PMF.pure (d n))) (DDHWithinTime F d) ε)
    (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ κ : ℕ,
      Game.advantage
          (Computational.sampled
            (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z) draw κ)
          (Computational.sampled
            (exec fcom.toProtocol (crsCommitSim F d) C Z) draw κ) ≤
        if (0 : Fin 2) ∈ C then
          if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
        else ε κ (T κ) + 7 / (2 : ℝ≥0) ^ κ := by
  obtain ⟨T, hT, hDDHT⟩ :=
    ddhWithinTime_of_isPPT hd (isPPT_fixedCRSRun F C hZ hdraw)
  refine ⟨T, hT, fun κ => ?_⟩
  have hle := advantage_crsCommit_dummy_le F d C Z draw κ
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa only [h0, ↓reduceIte, Computational.sampled] using hle
  · simp only [h0, ↓reduceIte, Computational.sampled] at hle ⊢
    exact hle.trans (add_le_add (hDDH κ (T κ) (fixedCRSRun F C Z draw) (hDDHT κ)) le_rfl)

/-- **Concrete UC commitment bound for an arbitrary `crsCommitSource`-eligible adversary:**
absorbs `A` into `Z` via `Computational.AdversaryCap` and applies
`crsCommit_dummy_advantage_le_of_ddhWithin`. -/
theorem crsCommit_advantage_le_of_ddhWithin {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => PMF.pure (d n)))
      (F.ddhRandomGame (fun n => PMF.pure (d n))) (DDHWithinTime F d) ε)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (hA : (crsCommitSource control).Eligible control A) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hZ : (crsCommitSource control).Tests fcomPartyPort control A C Z)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ κ : ℕ,
      Game.advantage
          (Computational.sampled (exec (crsCommitProtocol F d) A C Z) draw κ)
          (Computational.sampled
            (exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z) draw κ) ≤
        if (0 : Fin 2) ∈ C then
          if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
        else ε κ (T κ) + 7 / (2 : ℝ≥0) ^ κ := by
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hZ.2
  have hAZ : (absorbAdversary C A Z).IsPPT fcomPartyPort crsCommitRealNetPort :=
    hZ.1.link_of_reachable (hA.1.liftAdversary (party := fcomPartyPort)) C capA hcapPoly hcapReach
  obtain ⟨T, hT, hbound⟩ :=
    crsCommit_dummy_advantage_le_of_ddhWithin hd hDDH C (absorbAdversary C A Z) hAZ draw hdraw
  refine ⟨T, hT, fun κ => ?_⟩
  have hreal : Computational.sampled (exec (crsCommitProtocol F d) A C Z) draw κ =
      Computational.sampled
        (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C (absorbAdversary C A Z))
        draw κ :=
    congrArg ((draw κ).eval.bind ·) (funext fun z =>
      congrArg ProbComp.eval (exec_eq_exec_dummy (crsCommitProtocol F d) A C Z κ z))
  have hideal : Computational.sampled
        (exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z) draw κ =
      Computational.sampled
        (exec fcom.toProtocol (crsCommitSim F d) C (absorbAdversary C A Z)) draw κ :=
    congrArg ((draw κ).eval.bind ·) (funext fun z =>
      congrArg ProbComp.eval (exec_compSim fcom.toProtocol (crsCommitSim F d) A C Z κ z))
  rw [hreal, hideal]
  exact hbound κ

/-- Unconditional concrete `Game.IndistinguishableWithin` bound whenever committer `0 ∈ C`:
`0` for `C = {0, 1}` and statistical `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for `C = {0}`. -/
theorem crsCommit_corrupt_indistinguishableWithin {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    Game.IndistinguishableWithin
      (fun tester : Environment 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
          (RoutedNetR CommitmentOutput CRSCommitFullNetR) × Computational.Sampler =>
        fun κ => Computational.sampled
          (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C tester.1) tester.2 κ)
      (fun tester κ => Computational.sampled
        (exec fcom.toProtocol (crsCommitSim F d) C tester.1) tester.2 κ)
      (fun _ (_ : Unit) _ => True)
      (fun κ _ =>
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ tester _
  simpa only [h0, ↓reduceIte, Computational.sampled] using
    advantage_crsCommit_dummy_le F d C tester.1 tester.2 κ

/-- Asymptotic `Computational.EmulatesOn` for `crsCommitProtocol F d` realizing `fcom` derived
directly from concrete `(DDHWithinTime F d, ε)` security. -/
theorem crsCommit_emulatesOn_of_ddhWithin {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => PMF.pure (d n)))
      (F.ddhRandomGame (fun n => PMF.pure (d n))) (DDHWithinTime F d) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol :=
  crsCommit_emulatesOn_admissible_of_ddh F hd control
    (ddh_of_indistinguishableWithin hd hDDH hneg)

end Cslib.Crypto.Protocols.UC
