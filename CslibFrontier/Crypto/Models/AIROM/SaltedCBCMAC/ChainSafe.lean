/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fresh-Input Chain Runner for Inner CBC Collision Bounds

Internal helper module defining `chainSafeRun` and proving its cylinder-probability bound for
`CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Collision`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ChainSafe

variable {m : ℕ}

/-- Runs the inner CBC chain while aborting on repeated, avoided, or target-colliding inputs. -/
public def chainSafeRun (avoidIn targets extra : Finset (BitString m)) :
    Finset (BitString m) → BitString m → List (BitString m) →
      ProbOracleComp (fun _ : BitString m => BitString m)
        (Option (BitString m × Finset (BitString m)))
  | J, c, [] =>
    pure (if c ∈ extra ∨ ∃ t ∈ targets, c + t ∈ J then none else some (c, J))
  | J, c, x :: xs =>
    let u := c + x
    if u ∈ J ∨ u ∈ avoidIn then pure none
    else ProbOracleComp.query u >>= fun v =>
      chainSafeRun avoidIn targets extra (insert u J) v xs

/-- `chainSafeRun` on the empty list checks only the final `extra` and `targets` conditions. -/
public theorem chainSafeRun_nil (avoidIn targets extra J : Finset (BitString m))
    (c : BitString m) :
    chainSafeRun avoidIn targets extra J c [] =
      pure (if c ∈ extra ∨ ∃ t ∈ targets, c + t ∈ J then none else some (c, J)) := by
  rw [chainSafeRun]

/-- Deterministic execution of `chainSafeRun` always terminates with a pure outcome. -/
public theorem chainSafeRun_run_exists (f0 : BitString m → BitString m)
    (a t e : Finset (BitString m)) :
    ∀ (J : Finset (BitString m)) (c : BitString m) (s : List (BitString m)),
      ∃ o, (chainSafeRun a t e J c s).run (fun x => pure (f0 x)) = pure o
  | _, _, [] => ⟨_, rfl⟩
  | J, c, y :: ys => by
    simp only [chainSafeRun]
    split_ifs
    · exact ⟨none, rfl⟩
    · simpa [run_bind, run_query] using chainSafeRun_run_exists f0 a t e (insert (c + y) J)
        (f0 (c + y)) ys

/-- Specification of a non-aborting deterministic execution of `chainSafeRun`. -/
public theorem chainSafeRun_run_some_spec (f0 : BitString m → BitString m)
    (avoidIn targets extra : Finset (BitString m)) :
    ∀ (J : Finset (BitString m)) (c : BitString m) (s : List (BitString m))
      (c' : BitString m) (J' : Finset (BitString m)),
      Disjoint J avoidIn →
      (chainSafeRun avoidIn targets extra J c s).run (fun x => pure (f0 x)) =
        pure (some (c', J')) →
      c' = saltedCBCChain (fun x => f0 x.2) c s ∧ J ⊆ J' ∧
        J'.card = J.card + s.length ∧ Disjoint J' avoidIn ∧
        c' ∉ extra ∧ ∀ t ∈ targets, c' + t ∉ J'
  | J, c, [], c', J', hdisj, hrun => by
    simp only [chainSafeRun, run_pure] at hrun
    split_ifs at hrun with hbad
    · simp at hrun
    · have hpure : c = c' ∧ J = J' := by
        have hp := congrArg (fun p : ProbComp _ => ProbComp.eval p (some (c, J))) hrun
        simp only [ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte] at hp
        by_contra hne
        have : (some (c, J) : Option (BitString m × Finset (BitString m))) ≠ some (c', J') :=
          fun he => hne (Prod.mk.inj (Option.some.inj he))
        simp [this] at hp
      rcases hpure with ⟨rfl, rfl⟩
      push Not at hbad
      exact ⟨rfl, Finset.Subset.refl _, by simp, hdisj, hbad.1, hbad.2⟩
  | J, c, x :: xs, c', J', hdisj, hrun => by
    simp only [chainSafeRun] at hrun
    split_ifs at hrun with hbad
    · simp [run_pure] at hrun
    · push Not at hbad
      simp only [run_bind, run_query, pure_bind] at hrun
      have hdisj' : Disjoint (insert (c + x) J) avoidIn :=
        Finset.disjoint_insert_left.mpr ⟨hbad.2, hdisj⟩
      obtain ⟨hc', hsub, hcard, hdisj'', hex, htg⟩ :=
        chainSafeRun_run_some_spec f0 avoidIn targets extra (insert (c + x) J) (f0 (c + x))
          xs c' J' hdisj' hrun
      refine ⟨hc', (Finset.subset_insert _ _).trans hsub, ?_, hdisj'', hex, htg⟩
      rw [hcard, Finset.card_insert_of_notMem hbad.1, List.length_cons]
      omega

private theorem card_bitString_real (m : ℕ) :
    (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by
  simp [BitString]

private theorem card_bad_final_le (J targets extra : Finset (BitString m)) :
    (Finset.univ.filter fun v : BitString m => v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ J).card ≤
      targets.card * J.card + extra.card := by
  have hsub : (Finset.univ.filter fun v : BitString m =>
      v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ J) ⊆
      extra ∪ targets.biUnion fun t => J.image (· + t) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine Finset.mem_union.mpr (hv.imp id fun ⟨t, ht, hvJ⟩ => ?_)
    refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨v + t, hvJ, ?_⟩⟩
    exact BitString.add_cancel_right v t
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hbi : (targets.biUnion fun t => J.image (· + t)).card ≤ targets.card * J.card :=
    (Finset.card_biUnion_le).trans <| (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by simp)
  omega

private theorem card_bad_step_le (J avoidIn : Finset (BitString m)) (x' : BitString m) :
    (Finset.univ.filter fun v : BitString m => v + x' ∈ J ∨ v + x' ∈ avoidIn).card ≤
      J.card + avoidIn.card := by
  have hsub : (Finset.univ.filter fun v : BitString m =>
      v + x' ∈ J ∨ v + x' ∈ avoidIn) ⊆ (J ∪ avoidIn).image (· + x') := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_image.mpr ⟨v + x', Finset.mem_union.mpr hv, BitString.add_cancel_right v x'⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (Finset.card_union_le _ _))

private theorem chainSafe_bound_step {k jc ac tc ec : ℕ} (hk : 1 ≤ k) :
    ((jc + 1 + ac : ℕ) : ℝ) +
        (((k - 1) * (jc + 1 + k + ac) * max 1 tc + tc * (jc + 1 + k) + ec : ℕ) : ℝ) ≤
      ((k * (jc + (k + 1) + ac) * max 1 tc + tc * (jc + (k + 1)) + ec : ℕ) : ℝ) := by
  have h1 : jc + 1 + ac ≤ (jc + (k + 1) + ac) * max 1 tc :=
    (by omega : jc + 1 + ac ≤ jc + (k + 1) + ac).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : (k - 1) * (jc + 1 + k + ac) * max 1 tc + (jc + (k + 1) + ac) * max 1 tc =
      k * (jc + (k + 1) + ac) * max 1 tc := by
    rw [show jc + 1 + k + ac = jc + (k + 1) + ac by omega]
    set X := (jc + (k + 1) + ac) * max 1 tc
    calc (k - 1) * (jc + (k + 1) + ac) * max 1 tc + X
        = ((k - 1) + 1) * X := by
          dsimp only [X]
          ring
      _ = k * X := by rw [Nat.sub_add_cancel hk]
      _ = k * (jc + (k + 1) + ac) * max 1 tc := by
          dsimp only [X]
          ring
  have h3 : jc + 1 + k = jc + (k + 1) := by omega
  have hnat : jc + 1 + ac + ((k - 1) * (jc + 1 + k + ac) * max 1 tc + tc * (jc + 1 + k) + ec) ≤
      k * (jc + (k + 1) + ac) * max 1 tc + tc * (jc + (k + 1)) + ec := by
    calc jc + 1 + ac + ((k - 1) * (jc + 1 + k + ac) * max 1 tc + tc * (jc + 1 + k) + ec)
        ≤ (jc + (k + 1) + ac) * max 1 tc +
            ((k - 1) * (jc + 1 + k + ac) * max 1 tc + tc * (jc + 1 + k) + ec) :=
          Nat.add_le_add_right h1 _
      _ = ((k - 1) * (jc + 1 + k + ac) * max 1 tc + (jc + (k + 1) + ac) * max 1 tc) +
            tc * (jc + 1 + k) + ec := by ring
      _ = k * (jc + (k + 1) + ac) * max 1 tc + tc * (jc + (k + 1)) + ec := by
          rw [h2, h3]
  exact_mod_cast hnat

private theorem cylinderAcc_chainSafeRun_step_nil (avoidIn targets extra : Finset (BitString m))
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) (hnone : cont none = pure true)
    (J : Finset (BitString m)) (z : BitString m → BitString m) (c x : BitString m)
    (hfreshJ : c + x ∉ J) (hfreshA : c + x ∉ avoidIn) (hdisj : Disjoint J avoidIn)
    (hcont : ∀ (c' : BitString m) (J' : Finset (BitString m)) (z' : BitString m → BitString m),
      J ⊆ J' → J'.card = J.card + 1 → Disjoint J' avoidIn →
      c' ∉ extra → (∀ t ∈ targets, c' + t ∉ J') →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) J' z' (cont (some (c', J'))) ≤
        B / (2 ^ m : ℝ) ^ J'.card) :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (chainSafeRun avoidIn targets extra J c [x] >>= cont) ≤
      (B + ((targets.card * (J.card + 1) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)) /
        (2 ^ m : ℝ) ^ J.card := by
  set u := c + x
  have hJ' : (insert u J).card = J.card + 1 := Finset.card_insert_of_notMem hfreshJ
  have hdisj' : Disjoint (insert u J) avoidIn := Finset.disjoint_insert_left.mpr ⟨hfreshA, hdisj⟩
  have hrew : chainSafeRun avoidIn targets extra J c [x] >>= cont =
      OracleComp.query (Sum.inr u) >>= fun (v : BitString m) =>
        if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J then pure true
        else cont (some (v, insert u J)) := by
    have hbody : chainSafeRun avoidIn targets extra J c [x] =
        ProbOracleComp.query u >>= fun (v : BitString m) =>
          pure (if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J
            then none else some (v, insert u J)) := by
      simp [chainSafeRun, u, hfreshJ, hfreshA]
    rw [hbody, bind_assoc]
    refine congrArg (OracleComp.query (Sum.inr u) >>= ·) (funext fun (v : BitString m) => ?_)
    simp only [pure_bind]
    split_ifs <;> simp [hnone]
  rw [hrew, cylinderAcc_split_coord _ z hfreshJ]
  have hterm (v : BitString m) :
      cylinderAcc (uniformOracle (BitString m) (BitString m)) (insert u J)
        (Function.update z u v)
        (if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J then pure true
         else cont (some (v, insert u J))) ≤
      (if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J then (1 : ℝ) else B) /
        (2 ^ m : ℝ) ^ (J.card + 1) := by
    split_ifs with hv
    · rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, card_bitString_real, hJ']
    · push Not at hv
      rw [← hJ']
      exact hcont v (insert u J) (Function.update z u v) (Finset.subset_insert _ _)
        hJ' hdisj' hv.1 hv.2
  refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
  rw [← Finset.sum_div]
  have hsum : ∑ v : BitString m,
      (if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J then (1 : ℝ) else B) ≤
      (2 ^ m : ℝ) * B + ((targets.card * (J.card + 1) + extra.card : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum fun v _ => (by split_ifs <;> linarith :
      _ ≤ B + if v ∈ extra ∨ ∃ t ∈ targets, v + t ∈ insert u J then (1 : ℝ) else 0)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_bitString_real, Finset.sum_boole]
    gcongr
    exact_mod_cast (hJ' ▸ card_bad_final_le (insert u J) targets extra)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp [(by positivity : (0 : ℝ) < 2 ^ m).ne']

private theorem cylinderAcc_chainSafeRun_cons_sum {J avoidIn targets extra : Finset (BitString m)}
    {B : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ((J.card + 1 + avoidIn.card : ℕ) : ℝ) + (2 ^ m : ℝ) *
      (B + (((k - 1) * (J.card + 1 + k + avoidIn.card) * max 1 targets.card +
        targets.card * (J.card + 1 + k) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)) ≤
    (2 ^ m : ℝ) * (B + (((k * (J.card + (k + 1) + avoidIn.card) * max 1 targets.card +
      targets.card * (J.card + (k + 1)) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ))) := by
  have hstep := chainSafe_bound_step (k := k) (jc := J.card) (ac := avoidIn.card)
    (tc := targets.card) (ec := extra.card) hk
  have h2ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [mul_add (2 ^ m : ℝ) B, mul_div_cancel₀ _ h2ne,
    mul_add (2 ^ m : ℝ) B, mul_div_cancel₀ _ h2ne]
  linarith [hstep]

private theorem cylinderAcc_chainSafeRun_step_cons (avoidIn targets extra : Finset (BitString m))
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) (J : Finset (BitString m)) (z : BitString m → BitString m)
    (c x x' : BitString m) (xs' : List (BitString m))
    (hfreshJ : c + x ∉ J) (hfreshA : c + x ∉ avoidIn)
    (ih : ∀ (v : BitString m),
      v + x' ∉ insert (c + x) J → v + x' ∉ avoidIn →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) (insert (c + x) J)
        (Function.update z (c + x) v)
        (chainSafeRun avoidIn targets extra (insert (c + x) J) v (x' :: xs') >>= cont) ≤
      (B + ((((x' :: xs').length - 1) * ((insert (c + x) J).card + (x' :: xs').length +
          avoidIn.card) * max 1 targets.card + targets.card * ((insert (c + x) J).card +
          (x' :: xs').length) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)) /
        (2 ^ m : ℝ) ^ (insert (c + x) J).card) :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (chainSafeRun avoidIn targets extra J c (x :: x' :: xs') >>= cont) ≤
      (B + (((x' :: xs').length * (J.card + (x' :: xs').length.succ + avoidIn.card) *
          max 1 targets.card + targets.card * (J.card + (x' :: xs').length.succ) + extra.card : ℕ)
          : ℝ) / (2 ^ m : ℝ)) / (2 ^ m : ℝ) ^ J.card := by
  set u := c + x
  set k := (x' :: xs').length
  have hJ' : (insert u J).card = J.card + 1 := Finset.card_insert_of_notMem hfreshJ
  set errStep : ℝ := (((k - 1) * (J.card + 1 + k + avoidIn.card) * max 1 targets.card +
      targets.card * (J.card + 1 + k) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)
  have hrew : chainSafeRun avoidIn targets extra J c (x :: x' :: xs') >>= cont =
      OracleComp.query (Sum.inr u) >>= fun (v : BitString m) =>
        chainSafeRun avoidIn targets extra (insert u J) v (x' :: xs') >>= cont := by
    simp only [chainSafeRun, u, hfreshJ, hfreshA]
    rfl
  rw [hrew, cylinderAcc_split_coord _ z hfreshJ]
  have hterm (v : BitString m) :
      cylinderAcc (uniformOracle (BitString m) (BitString m)) (insert u J)
        (Function.update z u v)
        (chainSafeRun avoidIn targets extra (insert u J) v (x' :: xs') >>= cont) ≤
      ((if v + x' ∈ insert u J ∨ v + x' ∈ avoidIn then (1 : ℝ) else 0) +
        (B + errStep)) / (2 ^ m : ℝ) ^ (J.card + 1) := by
    by_cases hv : v + x' ∈ insert u J ∨ v + x' ∈ avoidIn
    · rw [ite_eq_left hv]
      exact ((cylinderAcc_le_cylinder _ _ _ _).trans_eq
        (by rw [uniformOracle_cylinder_toReal, card_bitString_real, hJ'])).trans
        (div_le_div_of_nonneg_right (by linarith [(by positivity : 0 ≤ errStep)]) (by positivity))
    · rw [ite_eq_right hv, zero_add]
      push Not at hv
      simpa only [hJ', k, errStep] using ih v hv.1 hv.2
  refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
  rw [← Finset.sum_div]
  have hsum : ∑ v : BitString m,
      ((if v + x' ∈ insert u J ∨ v + x' ∈ avoidIn then (1 : ℝ) else 0) + (B + errStep)) ≤
      (2 ^ m : ℝ) * (B + (((k * (J.card + (k + 1) + avoidIn.card) * max 1 targets.card +
        targets.card * (J.card + (k + 1)) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_bitString_real, Finset.sum_boole]
    have hbad : ((Finset.univ.filter fun v : BitString m =>
        v + x' ∈ insert u J ∨ v + x' ∈ avoidIn).card : ℝ) ≤ (J.card + 1 + avoidIn.card : ℕ) := by
      exact_mod_cast (hJ' ▸ card_bad_step_le (insert u J) avoidIn x')
    exact (add_le_add hbad le_rfl).trans
      (cylinderAcc_chainSafeRun_cons_sum (Nat.succ_pos xs'.length))
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp [(by positivity : (0 : ℝ) < 2 ^ m).ne']

/-- Cylinder-probability upper bound for `chainSafeRun` followed by a continuation. -/
public theorem cylinderAcc_chainSafeRun_bind_le (avoidIn targets extra : Finset (BitString m))
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) (hnone : cont none = pure true)
    (J : Finset (BitString m)) (z : BitString m → BitString m) (c : BitString m)
    (s : List (BitString m)) (x : BitString m) (xs : List (BitString m))
    (hs : s = x :: xs) (hfreshJ : c + x ∉ J) (hfreshA : c + x ∉ avoidIn)
    (hcont : ∀ (c' : BitString m) (J' : Finset (BitString m)) (z' : BitString m → BitString m),
      J ⊆ J' → J'.card = J.card + s.length → Disjoint J' avoidIn →
      c' ∉ extra → (∀ t ∈ targets, c' + t ∉ J') →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) J' z' (cont (some (c', J'))) ≤
        B / (2 ^ m : ℝ) ^ J'.card)
    (hdisj : Disjoint J avoidIn) :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (chainSafeRun avoidIn targets extra J c s >>= cont) ≤
      (B + (((s.length - 1) * (J.card + s.length + avoidIn.card) * max 1 targets.card +
          targets.card * (J.card + s.length) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)) /
        (2 ^ m : ℝ) ^ J.card := by
  subst hs
  induction xs generalizing J z c x with
  | nil =>
    simpa only [List.length_singleton, Nat.sub_self, zero_mul, zero_add] using
      cylinderAcc_chainSafeRun_step_nil avoidIn targets extra cont hB hnone J z c x
        hfreshJ hfreshA hdisj hcont
  | cons x' xs' ih =>
    simpa only [List.length_cons, Nat.add_sub_cancel] using
      cylinderAcc_chainSafeRun_step_cons avoidIn targets extra cont hB J z c x x' xs'
        hfreshJ hfreshA fun v hvJ hvA =>
          ih (insert (c + x) J) (Function.update z (c + x) v) v x' hvJ hvA
            (Finset.disjoint_insert_left.mpr ⟨hfreshA, hdisj⟩)
            fun c' J'' z'' hsub hcard hdisj'' hex htg =>
              hcont c' J'' z'' ((Finset.subset_insert _ _).trans hsub)
                (by
                  rw [hcard, Finset.card_insert_of_notMem hfreshJ]
                  simp only [List.length_cons]
                  omega)
                hdisj'' hex htg

end ChainSafe

end Cslib.Crypto.AIROM
