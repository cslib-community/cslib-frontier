/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Recursive `k`-Round Verifier

Word-level realization of the `k`-round recursive inner-product argument verifier `ipaVerify` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord`: single-pass multi-scalar-multiplication
  word-level verifier checking `ipaVerify` for arbitrary depth `k`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord_toWord`: exact faithfulness of
  `ipaVerifyWord` to `Protocols.BulletproofIPA.ipaVerify` on canonical word encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaVerifyWord_on`: uniform
  `ComputableInPolyTime` certificate for `ipaVerifyWord` on valid generator and round encodings.

## Implementation notes

* Instead of folding group elements round by round (which would re-encode intermediate group
  elements at every depth), `ipaVerifyWord` folds scalar weights via `ipaStepWeights` and evaluates
  a single `groupMsmWord` over the initial generators `gens.g` and `gens.h`.
* `ipaVerifyOkLen` checks `pow2Capped gens.g.length xs = gens.g.length` before running the weight
  fold so the folded weight list length never exceeds `gens.g.length + 1`, giving a polynomial
  encoding-length bound for `ComputableInPolyTime.foldlWith`.
* `sqModNat` and `invSqModNat` factor the repeated modular squaring `x^2 mod q` and
  `(x⁻¹)^2 mod q` used by the `L` and `R` cross-term multi-scalar multiplications.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped BigOperators

/-! ## Verifier definitions -/

variable (F : PrimeOrderGroupFamily)

/-- Square of `x` reduced modulo `q`. -/
private def sqModNat (q x : ℕ) : ℕ :=
  let xm := x % q
  (xm * xm) % q

/-- Square of the modular inverse `invModNat q x` reduced modulo `q`. -/
private def invSqModNat (q x : ℕ) : ℕ :=
  let xi := invModNat q x
  (xi * xi) % q

/-- Update scalar generator weights `(gWeights, hWeights)` for one IPA challenge `x : ℕ`. -/
private def ipaStepWeights (q : ℕ) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  let xm := x % q
  let xi := invModNat q x
  (st.1.flatMap fun c => [(c * xi) % q, (c * xm) % q],
    st.2.flatMap fun c => [(c * xm) % q, (c * xi) % q])

/-- Length and power-of-two guard checked before folding challenge weights in `ipaVerifyWord`. -/
private def ipaVerifyOkLen (gens : IPAGensWord) (xs : List ℕ) (pf : IPAProofWord) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (xs.length = pf.rounds.length) &&
  decide (PrimeOrderGroupFamily.pow2Capped gens.g.length xs = gens.g.length)

/-- Guarded challenge-weight fold `(gWeights, hWeights)` computed by `ipaVerifyWord`. -/
private def ipaVerifyWeights (q : ℕ) (gens : IPAGensWord) (xs : List ℕ)
    (pf : IPAProofWord) : List ℕ × List ℕ :=
  (if ipaVerifyOkLen gens xs pf then xs else []).foldl (ipaStepWeights q) ([1 % q], [1 % q])

/-- Folded scalar weights over typed challenges `xs : Fin k → (ZMod q)ˣ` starting from
`(cG, cH)`. -/
private def ipaFinalWeights (q : ℕ) {k : ℕ} (xs : Fin k → (ZMod q)ˣ)
    (cG cH : ZMod q) : List ℕ × List ℕ :=
  (List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights q) ([cG.val], [cH.val])

/-- Word-level `k`-round IPA verifier matching `ipaVerify` for arbitrary depth `k`. -/
def ipaVerifyWord (d : F.Desc) (gens : IPAGensWord) (P : List Bool) (xs : List ℕ)
    (pf : IPAProofWord) : Bool :=
  let q := F.order d
  let okLen := ipaVerifyOkLen gens xs pf
  let okXs := xs.all fun x => decide (x % q ≠ 0)
  let wt := ipaVerifyWeights q gens xs pf
  let lhs := F.add (d, F.add (d,
    F.groupMsmWord d (wt.1.map fun c => (c * pf.finalA) % q) gens.g,
    F.groupMsmWord d (wt.2.map fun c => (c * pf.finalB) % q) gens.h),
    F.smul (d, (pf.finalA * pf.finalB) % q, gens.u))
  let lSum := F.groupMsmWord d (xs.map (sqModNat q))
    (pf.rounds.map IPARoundWord.leftCommit)
  let rSum := F.groupMsmWord d (xs.map (invSqModNat q))
    (pf.rounds.map IPARoundWord.rightCommit)
  let rhs := F.add (d, F.add (d, lSum, P), rSum)
  okLen && okXs && decide (lhs = rhs)

/-! ## Algebraic bridge -/

section AlgebraicBridge

variable {K G : Type*} [Field K] [AddCommGroup G] [Module K G]

private theorem ipaFinalGens_g_indep_h :
    ∀ {k : ℕ} (xs : Fin k → Kˣ) (g : Fin (2 ^ k) → G) (h₁ h₂ : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g, h₁, u⟩ xs).g = (ipaFinalGens ⟨g, h₂, u⟩ xs).g
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, _, _, _, _ => by
    simp only [ipaFinalGens, ipaFoldGenerators]
    exact ipaFinalGens_g_indep_h (Fin.tail xs) _ _ _ _

private theorem ipaFinalGens_h_indep_g :
    ∀ {k : ℕ} (xs : Fin k → Kˣ) (g₁ g₂ : Fin (2 ^ k) → G) (h : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g₁, h, u⟩ xs).h = (ipaFinalGens ⟨g₂, h, u⟩ xs).h
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, _, _, _, _ => by
    simp only [ipaFinalGens, ipaFoldGenerators]
    exact ipaFinalGens_h_indep_g (Fin.tail xs) _ _ _ _

private theorem ipaFinalGens_g_linear :
    ∀ {k : ℕ} (xs : Fin k → Kˣ) (α β : K) (g₁ g₂ : Fin (2 ^ k) → G)
      (h : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨fun i => α • g₁ i + β • g₂ i, h, u⟩ xs).g 0 =
        α • (ipaFinalGens ⟨g₁, h, u⟩ xs).g 0 + β • (ipaFinalGens ⟨g₂, h, u⟩ xs).g 0
  | 0, _, _, _, _, _, _, _ => by simp [ipaFinalGens]
  | _ + 1, xs, α, β, g₁, g₂, h, u => by
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    have hg : (fun i => (xs 0)⁻¹.val • (α • g₁ (leftIdx i) + β • g₂ (leftIdx i)) +
        (xs 0).val • (α • g₁ (rightIdx i) + β • g₂ (rightIdx i))) =
        fun i => α • ((xs 0)⁻¹.val • g₁ (leftIdx i) + (xs 0).val • g₁ (rightIdx i)) +
          β • ((xs 0)⁻¹.val • g₂ (leftIdx i) + (xs 0).val • g₂ (rightIdx i)) := by
      funext i
      simp only [smul_add, smul_smul, mul_comm]
      abel
    rw [hg]
    exact ipaFinalGens_g_linear (Fin.tail xs) α β _ _ _ u

private theorem ipaFinalGens_h_linear :
    ∀ {k : ℕ} (xs : Fin k → Kˣ) (α β : K) (g h₁ h₂ : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g, fun i => α • h₁ i + β • h₂ i, u⟩ xs).h 0 =
        α • (ipaFinalGens ⟨g, h₁, u⟩ xs).h 0 + β • (ipaFinalGens ⟨g, h₂, u⟩ xs).h 0
  | 0, _, _, _, _, _, _, _ => by simp [ipaFinalGens]
  | _ + 1, xs, α, β, g, h₁, h₂, u => by
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    have hh : (fun i => (xs 0).val • (α • h₁ (leftIdx i) + β • h₂ (leftIdx i)) +
        (xs 0)⁻¹.val • (α • h₁ (rightIdx i) + β • h₂ (rightIdx i))) =
        fun i => α • ((xs 0).val • h₁ (leftIdx i) + (xs 0)⁻¹.val • h₁ (rightIdx i)) +
          β • ((xs 0).val • h₂ (leftIdx i) + (xs 0)⁻¹.val • h₂ (rightIdx i)) := by
      funext i
      simp only [smul_add, smul_smul, mul_comm]
      abel
    rw [hh]
    exact ipaFinalGens_h_linear (Fin.tail xs) α β _ _ _ u

private theorem ipaFinalTarget_eq_sum :
    ∀ {k : ℕ} (P : G) (rnds : Fin k → IPARound G) (xs : Fin k → Kˣ),
      (∑ j : Fin k, (xs j).val ^ 2 • (rnds j).L) + P +
          (∑ j : Fin k, (xs j)⁻¹.val ^ 2 • (rnds j).R) =
        ipaFinalTarget P rnds xs
  | 0, P, rnds, xs => by simp [ipaFinalTarget]
  | _ + 1, P, rnds, xs => by
    have ih := ipaFinalTarget_eq_sum (ipaFoldTarget P (rnds 0) (xs 0))
      (Fin.tail rnds) (Fin.tail xs)
    simp only [Fin.tail, ipaFoldTarget, Units.val_inv_eq_inv_val] at ih
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ipaFinalTarget]
    simp only [ipaFoldTarget, Units.val_inv_eq_inv_val]
    rw [← ih]
    abel

private theorem ipaFinalGens_u :
    ∀ {k : ℕ} (gens : IPAGens K G (2 ^ k)) (xs : Fin k → Kˣ),
      (ipaFinalGens gens xs).u = gens.u
  | 0, _, _ => rfl
  | _ + 1, gens, xs => by
    simp only [ipaFinalGens, ipaFoldGenerators]
    exact ipaFinalGens_u _ _

end AlgebraicBridge

/-! ## Verifier correctness -/

private theorem ipaStepWeights_append (q : ℕ) (xs : List ℕ)
    (l₁ l₂ r₁ r₂ : List ℕ) :
    xs.foldl (ipaStepWeights q) (l₁ ++ l₂, r₁ ++ r₂) =
      ((xs.foldl (ipaStepWeights q) (l₁, r₁)).1 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).1,
       (xs.foldl (ipaStepWeights q) (l₁, r₁)).2 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).2) := by
  induction xs generalizing l₁ l₂ r₁ r₂ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights, List.flatMap_append]
    exact ih _ _ _ _

private theorem ipaStepWeights_length (q : ℕ) (xs l r : List ℕ) :
    (xs.foldl (ipaStepWeights q) (l, r)).1.length = l.length * 2 ^ xs.length ∧
      (xs.foldl (ipaStepWeights q) (l, r)).2.length = r.length * 2 ^ xs.length := by
  have hflat (u : List ℕ) (f g : ℕ → ℕ) :
      (u.flatMap fun c => [f c, g c]).length = 2 * u.length := by
    simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  induction xs generalizing l r with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights, List.length_cons, Nat.pow_succ]
    rw [(ih _ _).1, (ih _ _).2, hflat, hflat]
    exact ⟨by ring, by ring⟩

private theorem ipaStepWeights_lt {q : ℕ} (hq : 0 < q) (xs l r : List ℕ)
    (hl : ∀ v ∈ l, v < q) (hr : ∀ v ∈ r, v < q) :
    (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).1, v < q) ∧
      (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).2, v < q) := by
  induction xs generalizing l r with
  | nil => exact ⟨hl, hr⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights]
    refine ih _ _ ?_ ?_
    · intro v hv
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨c, _, rfl | rfl⟩ <;> exact Nat.mod_lt _ hq
    · intro v hv
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨c, _, rfl | rfl⟩ <;> exact Nat.mod_lt _ hq

private lemma list_ofFn_map_halves {α β : Type*} (k : ℕ) (f : Fin (2 ^ (k + 1)) → α)
    (g : α → β) :
    (List.ofFn fun i : Fin (2 ^ (k + 1)) => g (f i)) =
      (List.ofFn (fun i : Fin (2 ^ k) => f (leftIdx i)) ++
        List.ofFn (fun i : Fin (2 ^ k) => f (rightIdx i))).map g := by
  have hraw : (List.ofFn fun i : Fin (2 ^ (k + 1)) => g (f i)) =
      (List.ofFn fun i : Fin (2 ^ (k + 1)) => f i).map g := by
    rw [List.map_ofFn]
    rfl
  rw [hraw, ← PrimeOrderGroupFamily.take_ofFn_leftIdx f,
    ← PrimeOrderGroupFamily.drop_ofFn_rightIdx f, List.take_append_drop]

private lemma ipaFinalWeights_succ (d : F.Desc) {k : ℕ}
    (xs : Fin (k + 1) → (ZMod (F.order d))ˣ) (cG cH : ZMod (F.order d)) :
    ipaFinalWeights (F.order d) xs cG cH =
      ((ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0)⁻¹.val) (cH * (xs 0).val)).1 ++
        (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0).val) (cH * (xs 0)⁻¹.val)).1,
       (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0)⁻¹.val) (cH * (xs 0).val)).2 ++
        (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0).val) (cH * (xs 0)⁻¹.val)).2) := by
  unfold ipaFinalWeights
  rw [List.ofFn_succ, List.foldl_cons]
  simp only [ipaStepWeights, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    invModNat_unit_val (F.prime_order d) (xs 0), Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul]
  exact ipaStepWeights_append (F.order d) (List.ofFn fun i : Fin k => (xs i.succ).val.val)
    [(cG * (xs 0)⁻¹.val).val] [(cG * (xs 0).val).val]
    [(cH * (xs 0).val).val] [(cH * (xs 0)⁻¹.val).val]

private theorem ipaFinalGens_weights_aux (d : F.Desc) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (cG cH a b : ZMod (F.order d)),
      F.groupMsmWord d
          ((ipaFinalWeights (F.order d) xs cG cH).1.map fun c => (c * a.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.g i)) =
        F.encode d ((cG * a) • (ipaFinalGens gens xs).g 0) ∧
      F.groupMsmWord d
          ((ipaFinalWeights (F.order d) xs cG cH).2.map fun c => (c * b.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.h i)) =
        F.encode d ((cH * b) • (ipaFinalGens gens xs).h 0)
  | 0, gens, xs, cG, cH, a, b => by
    have h1 (x y : ZMod (F.order d)) (e : F.Carrier d) :
        F.groupMsmWord d [(x.val * y.val) % F.order d] [F.encode d e] =
          F.encode d ((x * y) • e) := by
      simpa [ZMod.val_mul, Finset.univ_unique] using
        F.groupMsmWord_ofFn d (fun _ : Fin 1 => x * y) (fun _ : Fin 1 => e)
    simpa [ipaFinalWeights, ipaFinalGens] using ⟨h1 cG a (gens.g 0), h1 cH b (gens.h 0)⟩
  | k + 1, gens, xs, cG, cH, a, b => by
    have ihL := ipaFinalGens_weights_aux d
      ⟨fun i => gens.g (leftIdx i), fun i => gens.h (leftIdx i), gens.u⟩ (Fin.tail xs)
      (cG * (xs 0)⁻¹.val) (cH * (xs 0).val) a b
    have ihR := ipaFinalGens_weights_aux d
      ⟨fun i => gens.g (rightIdx i), fun i => gens.h (rightIdx i), gens.u⟩ (Fin.tail xs)
      (cG * (xs 0).val) (cH * (xs 0)⁻¹.val) a b
    have hlen := ipaStepWeights_length (F.order d)
      (List.ofFn fun i : Fin k => (Fin.tail xs i).val.val)
      [(cG * (xs 0)⁻¹.val).val] [(cH * (xs 0).val).val]
    simp only [List.length_singleton, List.length_ofFn, one_mul] at hlen
    have hfold_eq := F.ipaFinalWeights_succ d xs cG cH
    constructor
    · -- Split the `g`-MSM across the left and right halves and use linearity of `ipaFinalGens`.
      rw [hfold_eq, List.map_append, list_ofFn_map_halves k gens.g (F.encode d),
        F.groupMsmWord_append _ _ _ _ _
          (by rw [List.length_map, ipaFinalWeights, hlen.1, List.length_ofFn]),
        List.map_ofFn, List.map_ofFn]
      dsimp only [Function.comp_def]
      rw [ihL.1, ihR.1, F.add_encode]
      congr 1
      simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
      rw [ipaFinalGens_g_linear]
      simp only [smul_smul, smul_add, Units.val_inv_eq_inv_val, mul_right_comm cG a]
      simp only [ipaFinalGens_g_indep_h (Fin.tail xs) _ _ (fun _ => (0 : F.Carrier d)) gens.u]
    · -- Symmetric argument for the `h`-MSM with inverted challenge weights.
      rw [hfold_eq, List.map_append, list_ofFn_map_halves k gens.h (F.encode d),
        F.groupMsmWord_append _ _ _ _ _
          (by rw [List.length_map, ipaFinalWeights, hlen.2, List.length_ofFn]),
        List.map_ofFn, List.map_ofFn]
      dsimp only [Function.comp_def]
      rw [ihL.2, ihR.2, F.add_encode]
      congr 1
      simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
      rw [ipaFinalGens_h_linear]
      simp only [smul_smul, smul_add, Units.val_inv_eq_inv_val, mul_right_comm cH b]
      simp only [ipaFinalGens_h_indep_g (Fin.tail xs) _ (fun _ => (0 : F.Carrier d)) _ gens.u]

private lemma ipaVerifyWord_toWord_lrSums (d : F.Desc) {k : ℕ}
    (xs : Fin k → (ZMod (F.order d))ˣ) (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) :
    F.groupMsmWord d
        ((List.ofFn fun i => (xs i).val.val).map (sqModNat (F.order d)))
        ((pf.toWord F d).rounds.map IPARoundWord.leftCommit) =
      F.encode d (∑ j : Fin k, (xs j).val ^ 2 • (pf.rounds j).L) ∧
    F.groupMsmWord d
        ((List.ofFn fun i => (xs i).val.val).map (invSqModNat (F.order d)))
        ((pf.toWord F d).rounds.map IPARoundWord.rightCommit) =
      F.encode d (∑ j : Fin k, (xs j)⁻¹.val ^ 2 • (pf.rounds j).R) := by
  have hL : (pf.toWord F d).rounds.map IPARoundWord.leftCommit =
      List.ofFn fun j => F.encode d (pf.rounds j).L := by
    simp [IPAProof.toWord, IPARound.toWord, List.map_ofFn, Function.comp_def]
  have hR : (pf.toWord F d).rounds.map IPARoundWord.rightCommit =
      List.ofFn fun j => F.encode d (pf.rounds j).R := by
    simp [IPAProof.toWord, IPARound.toWord, List.map_ofFn, Function.comp_def]
  constructor
  · rw [List.map_ofFn, hL, ← F.groupMsmWord_ofFn]
    congr 2
    funext j
    rw [Function.comp_apply, sqModNat, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul, sq]
  · rw [List.map_ofFn, hR, ← F.groupMsmWord_ofFn]
    congr 2
    funext j
    rw [Function.comp_apply, invSqModNat, invModNat_unit_val (F.prime_order d), ← ZMod.val_mul, sq]

/-- `ipaVerifyWord` agrees identically with `ipaVerify` on canonical word encodings. -/
theorem ipaVerifyWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (P : F.Carrier d) (xs : Fin k → (ZMod (F.order d))ˣ)
    (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) :
    F.ipaVerifyWord d (gens.toWord F d) (F.encode d P)
        (List.ofFn fun i => (xs i).val.val) (pf.toWord F d) =
      ipaVerify gens P xs pf := by
  -- Discharge the length and nonzero-challenge guards.
  have hpow : PrimeOrderGroupFamily.pow2Capped (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) = 2 ^ k := by
    simpa only [List.length_ofFn] using PrimeOrderGroupFamily.pow2Capped_eq_pow (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) (by rw [List.length_ofFn])
  have hxsAll : (List.ofFn fun i : Fin k => (xs i).val.val).all
      (fun x => decide (x % F.order d ≠ 0)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩ h0
    have h1 : ((xs i).val.val : ZMod (F.order d)) = 0 := by
      rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
    rw [ZMod.natCast_zmod_val] at h1
    exact (xs i).ne_zero h1
  have hokLen : ipaVerifyOkLen (gens.toWord F d) (List.ofFn fun i => (xs i).val.val)
      (pf.toWord F d) = true := by
    simp [ipaVerifyOkLen, IPAGens.toWord, IPAProof.toWord, hpow]
  -- Match the folded-generator LHS and cross-term-summed RHS against `ipaVerify`.
  have hwt := F.ipaFinalGens_weights_aux d gens xs 1 1 pf.finalA pf.finalB
  have hq1 : (1 : ZMod (F.order d)).val = 1 % F.order d := by
    rw [← Nat.cast_one (R := ZMod (F.order d)), ZMod.val_natCast]
  have hul : (pf.finalA.val * pf.finalB.val) % F.order d = (pf.finalA * pf.finalB).val := by
    rw [ZMod.val_mul]
  obtain ⟨hlSum, hrSum⟩ := F.ipaVerifyWord_toWord_lrSums d xs pf
  have hwtEq : ipaVerifyWeights (F.order d) (gens.toWord F d)
      (List.ofFn fun i => (xs i).val.val) (pf.toWord F d) =
      ipaFinalWeights (F.order d) xs 1 1 := by
    simp [ipaVerifyWeights, ipaFinalWeights, hokLen, hq1]
  simp only [ipaVerifyWord, hokLen, hxsAll, Bool.true_and, hwtEq]
  have hlhs : F.add (d, F.add (d,
      F.groupMsmWord d
        ((ipaFinalWeights (F.order d) xs 1 1).1.map
            fun c => (c * (pf.toWord F d).finalA) % F.order d)
        (gens.toWord F d).g,
      F.groupMsmWord d
        ((ipaFinalWeights (F.order d) xs 1 1).2.map
            fun c => (c * (pf.toWord F d).finalB) % F.order d)
        (gens.toWord F d).h),
      F.smul (d, ((pf.toWord F d).finalA * (pf.toWord F d).finalB) % F.order d,
        (gens.toWord F d).u)) =
      F.encode d (ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩) := by
    dsimp only [IPAGens.toWord, IPAProof.toWord]
    rw [hwt.1, hwt.2, one_mul, one_mul, hul, F.add_encode, F.smul_encode, F.add_encode]
    simp [ipaCommit, Finset.univ_unique, ipaFinalGens_u, dotProduct]
  have hrhs : F.add (d, F.add (d,
      F.groupMsmWord d ((List.ofFn fun i => (xs i).val.val).map (sqModNat (F.order d)))
        ((pf.toWord F d).rounds.map IPARoundWord.leftCommit),
      F.encode d P),
      F.groupMsmWord d ((List.ofFn fun i => (xs i).val.val).map (invSqModNat (F.order d)))
        ((pf.toWord F d).rounds.map IPARoundWord.rightCommit)) =
      F.encode d (ipaFinalTarget P pf.rounds xs) := by
    rw [hlSum, hrSum, F.add_encode, F.add_encode, ipaFinalTarget_eq_sum]
  simp only [hlhs, hrhs, (F.encode_injective d).eq_iff, ipaVerify]

/-! ## Verifier polynomial-time certification -/

private theorem computableInPolyTime_ipaStepWeights_step :
    ComputableInPolyTime
      (fun ⟨⟨d, st⟩, x⟩ => ipaStepWeights (F.order d) st x)
      (encProd (encProd F.encDesc (encProd (encList encNat) (encList encNat))) encNat)
      (encProd (encList encNat) (encList encNat)) := by
  realize_ppt [ipaStepWeights]

private lemma ipaVerifyWord_weights_lenBound (d : F.Desc) (gens : IPAGensWord)
    (xs : List ℕ) (pf : IPAProofWord) (i : ℕ)
    (hi : i ≤ (if ipaVerifyOkLen gens xs pf then xs else []).length) :
    (((if ipaVerifyOkLen gens xs pf then xs else []).take i).foldl
        (ipaStepWeights (F.order d)) ([1 % F.order d], [1 % F.order d])).1.length ≤
      gens.g.length + 1 ∧
    (((if ipaVerifyOkLen gens xs pf then xs else []).take i).foldl
        (ipaStepWeights (F.order d)) ([1 % F.order d], [1 % F.order d])).2.length ≤
      gens.g.length + 1 := by
  by_cases hokT : ipaVerifyOkLen gens xs pf = true
  · obtain ⟨hl, hr⟩ := ipaStepWeights_length (F.order d)
      (xs.take i) [1 % F.order d] [1 % F.order d]
    simp only [List.length_singleton, one_mul] at hl hr
    simp only [hokT, ↓reduceIte] at hi ⊢
    simp only [ipaVerifyOkLen, Bool.and_eq_true, decide_eq_true_eq] at hokT
    have hgpow := PrimeOrderGroupFamily.pow_eq_of_pow2Capped_eq hokT.2
    have hpow : 2 ^ (xs.take i).length ≤ gens.g.length := calc
      2 ^ (xs.take i).length = 2 ^ i := by rw [List.length_take, Nat.min_eq_left hi]
      _ ≤ 2 ^ xs.length := Nat.pow_le_pow_right (by norm_num) hi
      _ = gens.g.length := hgpow.symm
    omega
  · have hf : (ipaVerifyOkLen gens xs pf = true) = False := eq_false hokT
    simp only [hf, ↓reduceIte] at hi ⊢
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [List.take_nil, List.foldl_nil, List.length_singleton]
    omega

private theorem computableInPolyTime_ipaVerifyWord_weights {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord) :
    ComputableInPolyTime
      (fun a => ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a))
      enc (encProd (encList encNat) (encList encNat)) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hgl : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by realize_ppt
  have hxsSafe : ComputableInPolyTime
      (fun a => if ipaVerifyOkLen (gens a) (xs a) (pf a) then xs a else [])
      enc (encList encNat) := by
    realize_ppt [ipaVerifyOkLen]
  have hinit : ComputableInPolyTime
      (fun a => ([1 % F.order (d a)], [1 % F.order (d a)]))
      enc (encProd (encList encNat) (encList encNat)) := by realize_ppt
  have hql : PolyBounded (fun a => (enc a).length) (fun a => (F.order (d a)).bits.length) := by
    simpa only [encNat_apply] using hq.polyBounded_length
  let B := fun a => 3 * (((gens a).g.length + 1) * (2 * (encNat (F.order (d a))).length + 1)) + 1
  have hB : PolyBounded (fun a => (enc a).length) B := by
    dsimp [B]
    growth_poly [hql]
  -- Apply `foldlWith` using the per-prefix length and modulus invariants.
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encProd (encList encNat) (encList encNat)) (encP := F.encDesc)
    (step := fun d => ipaStepWeights (F.order d))
    hd hxsSafe hinit F.computableInPolyTime_ipaStepWeights_step hB ?_
  intro a i hi
  have hlenBound := F.ipaVerifyWord_weights_lenBound (d a) (gens a) (xs a) (pf a) i hi
  have hinitLt : ∀ v ∈ [1 % F.order (d a)], v < F.order (d a) := fun v hv => by
    have hqp := (F.prime_order (d a)).pos
    rcases List.mem_singleton.mp hv with rfl
    exact Nat.mod_lt _ hqp
  obtain ⟨hlt1, hlt2⟩ := ipaStepWeights_lt (F.prime_order (d a)).pos
    ((if ipaVerifyOkLen (gens a) (xs a) (pf a) then xs a else []).take i)
    [1 % F.order (d a)] [1 % F.order (d a)] hinitLt hinitLt
  have h1 := length_encList_le_mul encNat hlenBound.1 fun v hv => length_encNat_mono (hlt1 v hv).le
  have h2 := length_encList_le_mul encNat hlenBound.2 fun v hv => length_encNat_mono (hlt2 v hv).le
  dsimp only [B]
  enc_len

private theorem computableInPolyTime_ipaVerifyWord_lhs {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hgens_valid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.add (d a, F.add (d a,
        F.groupMsmWord (d a)
          ((ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a)).1.map
            fun c => (c * (pf a).finalA) % F.order (d a))
          (gens a).g,
        F.groupMsmWord (d a)
          ((ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a)).2.map
            fun c => (c * (pf a).finalB) % F.order (d a))
          (gens a).h),
        F.smul (d a, ((pf a).finalA * (pf a).finalB) % F.order (d a), (gens a).u)))
      enc encBits := by
  have _ := F.computableInPolyTime_ipaVerifyWord_weights hd hgens hxs hpf
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a)).1.map
      fun c => (c * (pf a).finalA) % F.order (d a))
    (elems := fun a => (gens a).g) (by realize_ppt) (by realize_ppt)
    fun a => (hgens_valid a).g_mem_range
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a)).2.map
      fun c => (c * (pf a).finalB) % F.order (d a))
    (elems := fun a => (gens a).h) (by realize_ppt) (by realize_ppt)
    fun a => (hgens_valid a).h_mem_range
  realize_ppt

private theorem computableInPolyTime_ipaVerifyWord_rhs {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {P : α → List Bool} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc) (hP : ComputableInPolyTime P enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hrnds_valid : ∀ a, ∀ r ∈ (pf a).rounds, r.IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.add (d a, F.add (d a,
        F.groupMsmWord (d a) ((xs a).map (sqModNat (F.order (d a))))
          ((pf a).rounds.map IPARoundWord.leftCommit), P a),
        F.groupMsmWord (d a) ((xs a).map (invSqModNat (F.order (d a))))
          ((pf a).rounds.map IPARoundWord.rightCommit)))
      enc encBits := by
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (xs a).map (sqModNat (F.order (d a))))
    (elems := fun a => (pf a).rounds.map IPARoundWord.leftCommit)
    (by realize_ppt [sqModNat]) (by realize_ppt) fun a e he => by
      simp only [List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact (hrnds_valid a r hr).leftCommit_mem_range
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (xs a).map (invSqModNat (F.order (d a))))
    (elems := fun a => (pf a).rounds.map IPARoundWord.rightCommit)
    (by realize_ppt [invSqModNat]) (by realize_ppt) fun a e he => by
      simp only [List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact (hrnds_valid a r hr).rightCommit_mem_range
  realize_ppt

/-- `ipaVerifyWord` is uniformly computable in polynomial time on valid generators and rounds. -/
theorem computableInPolyTime_ipaVerifyWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {P : α → List Bool} {xs : α → List ℕ}
    {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hP : ComputableInPolyTime P enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hgens_valid : ∀ a, (gens a).IsValid F (d a))
    (hrnds_valid : ∀ a, ∀ r ∈ (pf a).rounds, r.IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaVerifyWord (d a) (gens a) (P a) (xs a) (pf a))
      enc encBool := by
  have hlhs := F.computableInPolyTime_ipaVerifyWord_lhs hd hgens hxs hpf hgens_valid
  have hrhs := F.computableInPolyTime_ipaVerifyWord_rhs hd hP hxs hpf hrnds_valid
  have hok : ComputableInPolyTime (fun a =>
      ipaVerifyOkLen (gens a) (xs a) (pf a) &&
      (xs a).all (fun x => decide (x % F.order (d a) ≠ 0))) enc encBool := by
    realize_ppt [ipaVerifyOkLen]
  exact (ComputableInPolyTime.bool_and' hok (hlhs.decide_eq' hrhs)).of_enc_eq fun _ => rfl

end Cslib.Crypto.PrimeOrderGroupFamily
