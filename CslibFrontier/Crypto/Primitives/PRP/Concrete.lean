/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRP.BirthdayAttack
public import CslibFrontier.Crypto.Primitives.PRP.Finite

/-!
# Concrete finite-type PRP/PRF switching and birthday attack bounds

This module lifts the finite-type PRP/PRF switching lemma (`CslibFrontier.Crypto.PRP.Finite`)
and non-adaptive birthday distinguisher (`CslibFrontier.Crypto.PRP.BirthdayAttack`) into
`Cslib.Crypto.Game.IndistinguishableWithin`, without modifying existing library modules:

* `Cslib.Crypto.PRP.indistinguishableWithin_idealExperiment_prfIdealExperiment`: uniform
  permutation vs uniform function within `Q.choose 2 / |D|` for `Q`-query adversaries.
* `Cslib.Crypto.PRP.indistinguishableWithin_prfRealExperiment_of_prp`: conditional PRP-to-PRF
  switching step helper adding `Q.choose 2 / |D|`.
* `Cslib.Crypto.PRP.indistinguishableWithin_prp_of_strongPRP`: conditional strong-PRP-to-PRP
  step helper via `StrongAdversary.ofForward`.
* `Cslib.Crypto.PRP.not_indistinguishableWithin_prf_of_birthday`: query-bounded birthday
  lower-bound refutation (`min (Q * (Q - 1) / (4 * |D|)) (63 / 100)`) for any block
  cipher `E : Key → Equiv.Perm D`.

## Scope

* Per `#5285` and `#11120`, `indistinguishableWithin_idealExperiment_prfIdealExperiment` and the
  birthday refutations hold unconditionally over `ProbOracleComp.IsQueryBounded` (`WithinQueries` on
  finite `PRF.Adversary D D`), whereas the conditional step helpers
  `indistinguishableWithin_prfRealExperiment_of_prp` and
  `indistinguishableWithin_prp_of_strongPRP` quantify over arbitrary resource predicates `Within` /
  `StrongWithin`; meaningful computational security requires callers to instantiate predicates that
  charge adversary descriptions / runtime rather than query counts alone.
* Word-level `BlockCipher` games are handled separately in
  `CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.1.2, 4.1.3, 4.4.3 (Attack Games 4.1 and 4.3,
  Theorems 4.4 and 4.6, pp. 134–136).
-/

public section

namespace Cslib.Crypto.PRP

open Cslib.Crypto Probability
open scoped NNReal

/-- **Concrete finite-type ideal PRP/PRF switching bound** ([BonehShoup2023], Attack Game 4.3,
Theorem 4.6): any `q`-query adversary distinguishes a uniform permutation of `D` from a uniform
function `D → D` with advantage at most `q.choose 2 / |D|`. -/
theorem indistinguishableWithin_idealExperiment_prfIdealExperiment {D : Type}
    [Fintype D] [DecidableEq D] [Nonempty D] :
    Game.IndistinguishableWithin
      (fun (A : PRF.Adversary D D) (_ : ℕ) => ProbComp.eval (idealExperiment A))
      (fun (A : PRF.Adversary D D) (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A))
      (fun _ q A => A.IsQueryBounded q)
      (fun _ q => (q.choose 2 : ℝ≥0) * (Fintype.card D : ℝ≥0)⁻¹) := by
  intro _ q A hq
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← div_eq_mul_inv]
  exact advantage_idealExperiment_prfIdealExperiment_le hq

/-- Step helper (explicitly documenting `#5285` / `#11120` finite-transfer scope): any block cipher
`E : Key → Equiv.Perm D` that is `(Within, ε)`-PRP secure against adversaries making at most
`Q n r` queries is `(Within, fun n r => ε n r + (Q n r).choose 2 / |D|)`-PRF secure. Meaningful
computational security requires `Within` to charge adversary descriptions / runtime rather than
query counts alone. -/
theorem indistinguishableWithin_prfRealExperiment_of_prp {Key D : Type} {Resource : Type*}
    [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D]
    (E : Key → Equiv.Perm D) {Within : ℕ → Resource → PRF.Adversary D D → Prop}
    {ε : ℕ → Resource → ℝ≥0} (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (Q n r))
    (hprp : Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (realExperiment E A))
      (fun A (_ : ℕ) => ProbComp.eval (idealExperiment A)) Within ε) :
    Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (PRF.realExperiment (fun key => ⇑(E key)) A))
      (fun A (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun n r => ε n r + ((Q n r).choose 2 : ℝ≥0) * (Fintype.card D : ℝ≥0)⁻¹) := by
  intro n r A hw
  rw [← NNReal.coe_le_coe]
  push_cast
  have h1 : (PRF.advantage (fun key => ⇑(E key)) A : ℝ) ≤
      advantage E A + (Q n r).choose 2 / Fintype.card D :=
    prfAdvantage_le_advantage_add E (hQ n r A hw)
  have h2 : (advantage E A : ℝ) ≤ ε n r := NNReal.coe_le_coe.mpr (hprp n r A hw)
  rw [← div_eq_mul_inv]
  exact h1.trans (add_le_add h2 le_rfl)

/-- Step helper (explicitly documenting `#5285` / `#11120` finite-transfer scope): transfers
`(StrongWithin, ε)` strong-PRP security of `E` along `mapRes` certifying
`StrongAdversary.ofForward` to `(Within, fun n r => ε n (mapRes n r))` chosen-plaintext PRP
security. Meaningful computational security requires `Within` and `StrongWithin` to charge adversary
descriptions / runtime rather than query counts alone. -/
theorem indistinguishableWithin_prp_of_strongPRP
    {Key D : Type} {Resource TargetResource : Type*}
    [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D]
    (E : Key → Equiv.Perm D)
    {StrongWithin : ℕ → Resource → StrongAdversary D → Prop}
    {Within : ℕ → TargetResource → PRF.Adversary D D → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hstrong : Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (strongRealExperiment E A))
      (fun A (_ : ℕ) => ProbComp.eval (strongIdealExperiment A)) StrongWithin ε)
    (mapRes : ℕ → TargetResource → Resource)
    (hwithin : ∀ n r A, Within n r A →
      StrongWithin n (mapRes n r) (StrongAdversary.ofForward A)) :
    Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (realExperiment E A))
      (fun A (_ : ℕ) => ProbComp.eval (idealExperiment A)) Within
      (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hstrong.of_reduction StrongAdversary.ofForward mapRes (fun _ _ => 1) (fun _ _ => 0)
      hwithin fun n r A _ => by
        rw [one_mul, add_zero, show Game.advantage (ProbComp.eval (strongRealExperiment E
          (StrongAdversary.ofForward A))) (ProbComp.eval (strongIdealExperiment
          (StrongAdversary.ofForward A))) = strongAdvantage E (StrongAdversary.ofForward A)
          from rfl, strongAdvantage_ofForward]

private theorem coe_birthday_lower_le (q m : ℕ) :
    min ((((q : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)) / (4 * (m : ℝ≥0)) : ℝ≥0) : ℝ) 0.63 ≤
      min ((q : ℝ) * (q - 1) / (4 * (m : ℝ))) 0.63 := by
  refine min_le_min ?_ le_rfl
  cases q with
  | zero => simp
  | succ k => simp [add_sub_cancel_right]

/-- **Concrete query-bounded birthday refutation for any finite block cipher**: for injective
`x : Fin Q → D`, `birthdayDistinguisher x` makes at most `Q` queries and refutes any PRF
`Game.IndistinguishableWithin` bound with
`ε n Q < min (Q * (Q - 1) / (4 * |D|)) (63 / 100)`. -/
theorem not_indistinguishableWithin_prf_of_birthday {Key D : Type}
    [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D]
    (E : Key → Equiv.Perm D) {Q : ℕ} {x : Fin Q → D} (hx : Function.Injective x) (n : ℕ)
    {ε : ℕ → ℕ → ℝ≥0}
    (hlt : ε n Q <
      min (((Q : ℝ≥0) * ((Q - 1 : ℕ) : ℝ≥0)) / (4 * (Fintype.card D : ℝ≥0))) (63 / 100)) :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => ProbComp.eval (PRF.realExperiment (fun key => ⇑(E key)) A))
        (fun A (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A))
        (fun _ q A => A.IsQueryBounded q) ε := by
  intro h
  have hadv := h n Q (birthdayDistinguisher x) (isQueryBounded_birthdayDistinguisher x)
  have hlow := min_le_advantage_birthdayDistinguisher E hx
  have hltR : ((ε n Q : ℝ≥0) : ℝ) <
      min ((Q : ℝ) * (Q - 1) / (4 * Fintype.card D)) 0.63 := by
    refine lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hlt) ?_
    simpa only [NNReal.coe_min, show ((63 / 100 : ℝ≥0) : ℝ) = 0.63 by norm_num] using
      coe_birthday_lower_le Q (Fintype.card D)
  exact (NNReal.coe_le_coe.mpr hadv).not_gt (lt_of_lt_of_le hltR hlow)

end Cslib.Crypto.PRP
