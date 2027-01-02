/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unconditional `(P, T)`-`BF-ROM` Soundness for Salted OR-Proofs

Proves the unconditional `(P, T)`-`BF-ROM` adaptive and fixed-statement soundness bound
`P / |Salt| + (T + 1) / |F|` for the salted Fiat-Shamir 1-out-of-2 Schnorr OR-proof over any finite
field `F` and additive `F`-module `(G, g)`.

Key algebraic step: when neither `pk0` nor `pk1` lies in the `F`-span of `g`, each commitment `R0`
admits at most one challenge share `c0` with `exists z0, z0 * g = R0 + c0 * pk0` (otherwise
subtracting two equations recovers `pk0 = ((c0 - c0')^-1 * (z0 - z0')) * g`), and symmetrically for
`(pk1, R1)`. Consequently every false-statement hash query `(pk0, pk1, R0, R1)` has at most one
accepting challenge `c = c0 + c1` in `F`. Against any `P`-bit-fixing oracle `O`, at most `P` salts
carry any fixed coordinate; on every unfixed salt, each of the `T + 1` oracle queries hits its
unique bad challenge with probability at most `1 / |F|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedORProof.unique_challenge_of_not_inSpan`: single-branch unique bad
  challenge when `pk` is outside the `F`-span of `g`.
* `Cslib.Crypto.AIROM.SaltedORProof.unique_or_challenge_of_not_inSpan`: unique accepting total
  challenge `c` for any false statement `(pk0, pk1)` and fixed `(R0, R1)`.
* `Cslib.Crypto.AIROM.SaltedORProof.bfrom_saltedOrAdaptiveSoundness_le`: unconditional
  `(P, T)`-`BF-ROM` adaptive soundness bound `P / |Salt| + (T + 1) / |F|`.
* `Cslib.Crypto.AIROM.SaltedORProof.bfrom_saltedOrSoundness_le`: unconditional `(P, T)`-`BF-ROM`
  fixed-statement soundness bound `P / |Salt| + (T + 1) / |F|`.
-/

namespace Cslib.Crypto.AIROM.SaltedORProof

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section AlgebraicUniqueness

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **Single-Branch Unique Bad Challenge.** If `pk` is not in the `F`-span of `g`, then for a fixed
commitment `R`, at most one challenge `c : F` admits a response `z : F` with `z * g = R + c * pk`.
-/
public theorem unique_challenge_of_not_inSpan {g pk R : G} (hpk : ¬ InSpan (F := F) g pk)
    {c c' z z' : F} (h : z • g = R + c • pk) (h' : z' • g = R + c' • pk) : c = c' := by
  by_contra hne
  have hsub : (z - z') • g = (c - c') • pk := by
    rw [sub_smul, sub_smul, h, h']
    abel
  have hne0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  apply hpk
  refine ⟨(c - c')⁻¹ * (z - z'), ?_⟩
  rw [mul_smul, hsub, ← mul_smul, inv_mul_cancel₀ hne0, one_smul]

/-- **OR-Proof Unique Bad Challenge.** When neither `pk0` nor `pk1` lies in the `F`-span of `g`,
two accepting transcripts with the same commitments `(R0, R1)` must share the same challenge `c`. -/
public theorem unique_or_challenge_of_not_inSpan [DecidableEq F] [DecidableEq G]
    {g pk₀ pk₁ : G} (hpk₀ : ¬ InSpan (F := F) g pk₀) (hpk₁ : ¬ InSpan (F := F) g pk₁)
    {c c' : F} {π π' : ORProof G F} (hR₀ : π.R₀ = π'.R₀) (hR₁ : π.R₁ = π'.R₁)
    (hv : orTranscriptVerify g pk₀ pk₁ c π = true)
    (hv' : orTranscriptVerify g pk₀ pk₁ c' π' = true) : c = c' := by
  simp only [orTranscriptVerify, decide_eq_true_eq] at hv hv'
  rcases hv with ⟨h0, h1, hc⟩
  rcases hv' with ⟨h0', h1', hc'⟩
  have hc₀ : π.c₀ = π'.c₀ := unique_challenge_of_not_inSpan hpk₀ h0 (hR₀ ▸ h0')
  have hc₁ : π.c₁ = π'.c₁ := unique_challenge_of_not_inSpan hpk₁ h1 (hR₁ ▸ h1')
  rw [← hc, ← hc', hc₀, hc₁]

end AlgebraicUniqueness

/-! ### Cylinder-Level Bad-Challenge Induction in the `BF-ROM` -/

section BFROM

variable {F G Salt : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [DecidableEq Salt]

/-- Predicate indicating that challenge `c` enables an accepting OR-proof on false statement
`(x.pk0, x.pk1)` with commitments `(x.R0, x.R1)`. -/
private def IsBadOrQuery (g : G) (x : ORHashInput G) (c : F) : Prop :=
  ¬ InSpan (F := F) g x.pk₀ ∧ ¬ InSpan (F := F) g x.pk₁ ∧
    ∃ c₀ c₁ z₀ z₁ : F, z₀ • g = x.R₀ + c₀ • x.pk₀ ∧ z₁ • g = x.R₁ + c₁ • x.pk₁ ∧ c₀ + c₁ = c

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
private theorem isBadOrQuery_unique {g : G} {x : ORHashInput G} {c c' : F}
    (h : IsBadOrQuery g x c) (h' : IsBadOrQuery g x c') : c = c' := by
  rcases h with ⟨h0, h1, c₀, c₁, z₀, z₁, hz₀, hz₁, rfl⟩
  rcases h' with ⟨_, _, c₀', c₁', z₀', z₁', hz₀', hz₁', rfl⟩
  rw [unique_challenge_of_not_inSpan h0 hz₀ hz₀', unique_challenge_of_not_inSpan h1 hz₁ hz₁']

private noncomputable def orAdaptiveBody (g : G) (a : Salt)
    (p : ProbOracleComp (fun _ : Salt × ORHashInput G => F) (G × G × ORProof G F)) :
    ProbOracleComp (fun _ : Salt × ORHashInput G => F) Bool := do
  let (pk₀, pk₁, π) ← p
  let c ← ProbOracleComp.query (a, ⟨pk₀, pk₁, π.R₀, π.R₁⟩)
  return open scoped Classical in
    decide (¬ InSpan (F := F) g pk₀ ∧ ¬ InSpan (F := F) g pk₁) &&
      orTranscriptVerify g pk₀ pk₁ c π

private theorem cylinderAcc_query_badOr_le {P : ℕ}
    (O : BitFixingOracle (Salt × ORHashInput G) F P) (g : G) {a : Salt} {m : ℕ}
    {J : Finset (Salt × ORHashInput G)} (hJI : Disjoint J O.fixed)
    {z : Salt × ORHashInput G → F} {q : Salt × ORHashInput G}
    (haI : ∀ u ∈ O.fixed, u.1 ≠ a)
    (haJ : ∀ u ∈ J, u.1 = a → ¬ IsBadOrQuery g u.2 (z u))
    (f : F → ProbOracleComp (fun _ : Salt × ORHashInput G => F) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed →
      (∀ u ∈ J', u.1 = a → ¬ IsBadOrQuery g u.2 (z' u)) →
      (q.1 = a → ¬ IsBadOrQuery g q.2 r) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card F : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 1) := by
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI haJ fun hqa => absurd hqa (haI q hqI)).trans hm
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI haJ (haJ q hqJ)).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  classical
  let hit : F → Prop := fun r => q.1 = a ∧ IsBadOrQuery g q.2 r
  have hcard_le : (Finset.univ.filter hit).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
    rcases (Finset.mem_filter.mp hr₁).2 with ⟨_, hb₁⟩
    rcases (Finset.mem_filter.mp hr₂).2 with ⟨_, hb₂⟩
    exact isBadOrQuery_unique hb₁ hb₂
  refine (Finset.sum_le_sum (g := fun r =>
    (if hit r then 1 / (Fintype.card F : ℝ) ^ (J.card + 1) else 0) +
      (m : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 2)) fun r _ => ?_).trans ?_
  · by_cases hhr : hit r
    · rw [ite_eq_left hhr, ← Finset.card_insert_of_notMem hqJ,
        ← O.toPMF_cylinder_toReal hJI' (Function.update z q r)]
      exact (cylinderAcc_le_cylinder _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hhr, zero_add]
      have hbad : q.1 = a → ¬ IsBadOrQuery g q.2 r := fun hqa hb => hhr ⟨hqa, hb⟩
      refine (hstep _ _ r hJI' (fun u hu hua => (Finset.mem_insert.mp hu).elim
        (fun h => by
          subst h
          simpa using hbad hua)
        (fun h => by
          simp [show u ≠ q from fun e => hqJ (e ▸ h), haJ u h hua])) hbad).trans_eq
        (by rw [Finset.card_insert_of_notMem hqJ])
  · rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have hcardF : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hterm2 : (Fintype.card F : ℝ) * ((m : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 2)) =
        (m : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 1) := by
      rw [pow_succ _ (J.card + 1)]
      field_simp [hcardF]
    rw [hterm2]
    have h1 : ((Finset.univ.filter hit).card : ℝ) * (1 / (Fintype.card F : ℝ) ^ (J.card + 1)) ≤
        1 / (Fintype.card F : ℝ) ^ (J.card + 1) := by
      simpa using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard_le : ((Finset.univ.filter hit).card : ℝ) ≤ 1)
        (show (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) ^ (J.card + 1) by positivity)
    calc _ ≤ 1 / (Fintype.card F : ℝ) ^ (J.card + 1) +
            (m : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 1) := add_le_add h1 le_rfl
      _ = ((m + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 1) := by
            rw [← add_div, Nat.cast_add, Nat.cast_one, add_comm]

private theorem cylinderAcc_orAdaptiveBody_le {P : ℕ}
    (O : BitFixingOracle (Salt × ORHashInput G) F P) (g : G) {a : Salt}
    (haI : ∀ u ∈ O.fixed, u.1 ≠ a)
    {p : ProbOracleComp (fun _ : Salt × ORHashInput G => F) (G × G × ORProof G F)} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → ¬ IsBadOrQuery g u.2 (z u)) →
      cylinderAcc O.toPMF J z (orAdaptiveBody g a p) ≤
        ((k + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure out n =>
    rcases out with ⟨pk₀, pk₁, π⟩
    intro J hJI z haJ
    simp only [orAdaptiveBody, pure_bind, ProbOracleComp.query]
    refine cylinderAcc_query_badOr_le (m := n) O g hJI haI haJ _ fun _ _ r _ _ hr => ?_
    have hfalse : (open scoped Classical in
        decide (¬ InSpan (F := F) g pk₀ ∧ ¬ InSpan (F := F) g pk₁) &&
          orTranscriptVerify g pk₀ pk₁ r π) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hspan : ¬ InSpan (F := F) g pk₀ ∧ ¬ InSpan (F := F) g pk₁
      · right
        rw [orTranscriptVerify, decide_eq_false_iff_not]
        rintro ⟨h0, h1, hc⟩
        exact hr rfl ⟨hspan.1, hspan.2, π.c₀, π.c₁, π.z₀, π.z₁, h0, h1, hc⟩
      · exact Or.inl hspan
    rw [hfalse, cylinderAcc_pure_false]
    positivity
  | liftBind q cont n _ ih =>
    intro J hJI z haJ
    simp only [orAdaptiveBody, bind_assoc]
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z haJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      exact cylinderAcc_query_badOr_le (m := n + 1) O g hJI haI haJ _
        fun J' z' r hJ' haJ' _ => ih r J' hJ' z' haJ'

/-- **Unconditional `(P, T)`-`BF-ROM` Adaptive Soundness Bound.** Against any `P`-bit-fixing
oracle `O`, every `T`-query adaptive soundness adversary produces a verifying OR-proof for a false
statement `(pk0, pk1)` (with neither `pk0` nor `pk1` in the `F`-span of `g`) with probability at
most `P / |Salt| + (T + 1) / |F|`. Valid for all `P, T : Nat` and nonempty `Salt`. -/
public theorem bfrom_saltedOrAdaptiveSoundness_le [Nonempty Salt] {P T : ℕ}
    (O : BitFixingOracle (Salt × ORHashInput G) F P) (g : G)
    (B : ORAdaptiveOnline Salt G F) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedOrAdaptiveSoundnessExp g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals,
    saltedOrAdaptiveSoundnessExp, cylinderAcc_sample_unif_eq]
  change (Fintype.card Salt : ℝ)⁻¹ *
      ∑ a : Salt, cylinderAcc O.toPMF ∅ O.vals (orAdaptiveBody g a (B a)) ≤ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun a =>
    (if a ∈ badSalts then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / Fintype.card F) fun a _ => ?_)
    (by positivity)).trans ?_
  · by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha, cylinderAcc_empty]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right ha, zero_add]
      have haI : ∀ u ∈ O.fixed, u.1 ≠ a := fun u hu hua =>
        ha (Finset.mem_image.mpr ⟨u, hu, hua⟩)
      exact (cylinderAcc_orAdaptiveBody_le O g haI (hB a) ∅
        (Finset.disjoint_empty_left _) O.vals (by simp)).trans_eq (by simp)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
      inv_mul_eq_div, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    gcongr
    exact_mod_cast Finset.card_image_le.trans O.card_le

/-- **Unconditional `(P, T)`-`BF-ROM` Fixed-Statement Soundness Bound.** For any false statement
`(pk0, pk1)` with neither `pk0` nor `pk1` in the `F`-span of `g`, every `T`-query adversary against
a `P`-bit-fixing oracle succeeds with probability at most `P / |Salt| + (T + 1) / |F|`. -/
public theorem bfrom_saltedOrSoundness_le [Nonempty Salt] {P T : ℕ}
    (O : BitFixingOracle (Salt × ORHashInput G) F P) {g pk₀ pk₁ : G}
    (hpk₀ : ¬ InSpan (F := F) g pk₀) (hpk₁ : ¬ InSpan (F := F) g pk₁)
    (B : OROnline Salt G F) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedOrSoundnessExp g pk₀ pk₁) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let B' : ORAdaptiveOnline Salt G F := fun a => B a >>= fun π => pure (pk₀, pk₁, π)
  have hB' : ∀ a, (B' a).IsQueryBounded T := fun a =>
    ((hB a).bind fun π => .pure (pk₀, pk₁, π) 0).mono (by omega)
  have heq : bfromGame O (saltedOrSoundnessExp g pk₀ pk₁) B =
      bfromGame O (saltedOrAdaptiveSoundnessExp g) B' := by
    unfold bfromGame evalAgainstOracle saltedOrSoundnessExp saltedOrAdaptiveSoundnessExp B'
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    simp [hpk₀, hpk₁]
  rw [heq]
  exact bfrom_saltedOrAdaptiveSoundness_le O g B' hB'

end BFROM

end Cslib.Crypto.AIROM.SaltedORProof
