/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import all CslibFrontier.Foundations.Combinatorics.Matroid.MatroidAtlas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mason's Second Conjecture and Spanning-Forest Log-Concavity

Proves **Mason's second conjecture** (ultra-log-concavity of independent-set counts) for all finite
matroids `M : Matroid α` (`[M.Finite]`) via the elementary rational combinatorial-atlas method of
[ChanPak2022] (Section 4), derives independent-set log-concavity ([AdiprasitoHuhKatz2018],
Theorem 9.9(3)), constructs the graphic (cycle) matroid `SimpleGraph.cycleMatroid` on Mathlib's
`Matroid`, and deduces ultra-log-concavity and log-concavity for spanning-forest counts of all
finite simple graphs.

The matroid headline `Matroid.mason_ultra_log_concave` establishes **Mason's second conjecture**
`(k + 1) * I_{k+1}(M) * I_{k-1}(M) ≤ k * I_k(M)^2` ([HuhSchroterWang2022], Corollary 9;
[ChanPak2022], Theorem 4.1), not Mason's third/strongest conjecture with the additional
`(n - k + 1) / (n - k)` factor. For a simple graph `G`, `SimpleGraph.spanningForestCount G k`
counts all acyclic `k`-edge spanning subgraphs `H ≤ G` (distinguishing it from maximal spanning
forests in `CslibFrontier.Algorithms.Lean.Kruskal.Basic`).

## Main definitions

* `Matroid.indepCount`: number `I_k(M)` of `k`-element independent subsets of a matroid `M`.
* `SimpleGraph.cycleMatroid`: the graphic (cycle) matroid of a finite simple graph `G`.
* `SimpleGraph.spanningForestCount`: number `τ_k(G)` of `k`-edge acyclic spanning subgraphs of `G`.

## Main results

* `Matroid.mason_ultra_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`.
* `Matroid.indepCount_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2`.
* `SimpleGraph.spanningForestCount_ultra_log_concave`: for every finite simple graph `G` and
  `1 ≤ k`, `(k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  k * (G.spanningForestCount k) ^ 2`.
* `SimpleGraph.spanningForestCount_log_concave`: for every finite simple graph `G` and `1 ≤ k`,
  `G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤ (G.spanningForestCount k) ^ 2`.

## References

* [K. Adiprasito, J. Huh, and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), no. 2, 381–452][AdiprasitoHuhKatz2018] (arXiv:1511.02888, Section 9, Theorem 9.9(3)).
* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Section 4.1, Theorem 4.1 and Sections 3–4.4).
* [J. Huh, B. Schröter, and B. Wang, *Correlation bounds for fields and matroids*, J. Eur. Math.
  Soc. 24 (2022), no. 4, 1335–1351][HuhSchroterWang2022] (arXiv:1806.02675, Section 1,
  Conjecture 8(2) and Corollary 9).
* [J. H. Mason, *Matroids: unimodal conjectures and Motzkin's theorem*, Combinatorics (Oxford,
  1972), Inst. Math. Appl., 1972, pp. 207–220][Mason1972] (source of the three conjectures recorded
  as Conjecture 8(1)–(3) in [HuhSchroterWang2022]).
-/

public section

open Matrix

/-! ### 1. Inductive Combinatorial-Atlas Proof on the Private Finite-Set Kernel -/

section AtlasInduction

open Cslib.Combinatorics.Matroid

/-- Master induction: `MHypH M k` holds for every private finite matroid `M` and `1 ≤ k`. -/
private theorem mHypH_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E), MHypH M k := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk E _ _ M
    by_cases hm : m = 0
    · subst hm; exact mHypH_one M
    have hk2 : 2 ≤ m + 1 := by omega
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    by_cases hI0 : M.indepCount (m + 2) = 0
    · intro v
      rw [dotProduct_matroidMat_mh_mh, hI0, Nat.cast_zero, mul_zero, mul_zero]
      exact sq_nonneg _
    have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M (m + 1) *ᵥ mhVec E) := by
      rw [dotProduct_matroidMat_mh_mh]
      have := Nat.pos_of_ne_zero hI0
      positivity
    rw [FinMatroid.indepCount, ncard_setOf_eq_card_filter] at hI0
    obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hI0)
    obtain ⟨hS₀I, hS₀card⟩ := (Finset.mem_filter.mp hS₀).2
    have hsym := matroidMat_symm M (m + 1)
    have hnn := matroidMat_nonneg M (m + 1)
    refine hyp_of_orth_nonpos hsym (mhVec E) hhh_pos fun v hvh => ?_
    -- Everything below lives on the non-loops `NL`: the rows of `Q(M, m + 1)` at loops vanish.
    let NL := { u : E // {u} ∈ M.Indep }
    let R : (E ⊕ Unit → ℚ) → E → ℚ := fun w u => (matroidMat M (m + 1) *ᵥ w) (Sum.inl u)
    let d : E → ℚ := R (mhVec E)
    have hnl : ∀ {u : E} {S : Finset E}, S ∈ M.Indep → u ∈ S → {u} ∈ M.Indep := fun hS hu =>
      M.indep_subset (Finset.singleton_subset_iff.mpr hu) hS
    have hrow0 : ∀ u : E, {u} ∉ M.Indep → ∀ j, matroidMat M (m + 1) (Sum.inl u) j = 0 := by
      intro u hu j
      have hS : ∀ S : Finset E, S ∈ M.Indep → u ∉ S := fun S hS huS => hu (hnl hS huS)
      rcases j with f | ⟨⟩ <;>
        simp +contextual [matroidMat, ncard_setOf_eq_card_filter, Finset.filter_eq_empty_iff, hS]
    have hsum : ∀ g : E ⊕ Unit → ℚ, g (Sum.inr ()) = 0 →
        (∀ u, {u} ∉ M.Indep → g (Sum.inl u) = 0) → ∑ j, g j = ∑ u : NL, g (Sum.inl u.val) :=
      fun g h0 hl => by
        simpa [Fintype.sum_sum_type, h0] using sum_subtype_of_zero _ (g ∘ Sum.inl) hl
    have hdot : ∀ x w : E ⊕ Unit → ℚ, x (Sum.inr ()) = 0 →
        x ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) = ∑ u : NL, x (Sum.inl u.val) * R w u.val :=
      fun x w hx => hsum (fun j => x j * (matroidMat M (m + 1) *ᵥ w) j) (by simp [hx])
        fun u hu => by simp [mulVec, dotProduct, hrow0 u hu]
    -- Every non-loop extends to an independent `(m + 2)`-set.
    have hext : ∀ u : NL, ∃ S : Finset E, S ∈ M.Indep ∧ S.card = m + 2 ∧ u.val ∈ S := fun u => by
      obtain ⟨S, huS, -, hSI, hScard⟩ :=
        M.indep_extend (m + 1) u.property hS₀I (by rw [Finset.card_singleton]; omega)
      exact ⟨S, hSI, by omega, huS (Finset.mem_singleton_self _)⟩
    have hpos_of : ∀ {a b : E} {S : Finset E}, a ≠ b → S ∈ M.Indep → S.card = m + 2 →
        a ∈ S → b ∈ S → 0 < matroidMat M (m + 1) (Sum.inl a) (Sum.inl b) := by
      intro a b S hab hSI hSc haS hbS
      simp only [matroidMat, hab, ↓reduceIte, ncard_setOf_eq_card_filter, Nat.cast_pos]
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSI, hSc, haS, hbS⟩⟩
    let A : NL → NL → ℚ := fun a b => matroidMat M (m + 1) (Sum.inl a.val) (Sum.inl b.val)
    have hd_A : ∀ u : NL, ∑ u', A u u' = d u.val := fun u => by
      have h := hsum (fun j => matroidMat M (m + 1) (Sum.inl u.val) j * mhVec E j) (mul_zero _)
        fun w hw => by rw [hsym.apply (Sum.inl w) (Sum.inl u.val), hrow0 w hw, zero_mul]
      simpa [A, d, R, mulVec, dotProduct, Fintype.sum_sum_type, mhVec] using h.symm
    have hd_pos : ∀ u : NL, 0 < d u.val := fun u => by
      obtain ⟨S, hSI, hScard, huS⟩ := hext u
      obtain ⟨b, hbS, hbu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u.val
      have hb : A u ⟨b, hnl hSI hbS⟩ ≤ ∑ u', A u u' :=
        Finset.single_le_sum (fun _ _ => hnn _ _) (Finset.mem_univ _)
      exact hd_A u ▸ (hpos_of (Ne.symm hbu) hSI hScard huS hbS).trans_le hb
    -- Inheritance: the contraction pullback and the induction hypothesis on each `M / u`.
    have hquad_bound : ∀ w : E ⊕ Unit → ℚ,
        w ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) ≤ ∑ u : NL, R w u.val ^ 2 / d u.val := by
      intro w
      have hpb := matroid_pullback_quad M hk2 w
      simp only [Nat.add_sub_cancel] at hpb
      refine le_of_mul_le_mul_left ?_ hm_pos
      rw [← hpb, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hrow := matroid_pullback_row M hk2 u.val u.property
      simp only [Nat.add_sub_cancel] at hrow
      have hdu := hrow (mhVec E)
      rw [show restrictVec u.val (mhVec E) = mhVec { e : E // e ≠ u.val } from
        funext fun i => by rcases i with _ | _ <;> rfl] at hdu
      have hih := ih (by omega) (M.contract u.val u.property) (restrictVec u.val w)
      rw [hrow w, hdu] at hih
      rw [← mul_div_assoc, le_div_iff₀ (hd_pos u)]
      exact le_of_mul_le_mul_left (by linarith) hm_pos
    -- Irreducibility: the positive-weight graph on the non-loops has diameter `≤ 2`.
    have hA_conn : ∀ a b : NL, a ≠ b → 0 < A a b ∨ ∃ t : NL, 0 < A a t ∧ 0 < A t b := by
      intro a b hab
      have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      obtain ⟨S, hSI, hScard, haS⟩ := hext a
      obtain ⟨T, hbT, hTsub, hTI, hTcard⟩ :=
        M.indep_extend (m + 1) b.property hSI (by rw [Finset.card_singleton]; omega)
      replace hbT : b.val ∈ T := hbT (Finset.mem_singleton_self _)
      by_cases haT : a.val ∈ T
      · exact Or.inl (hpos_of hab' hTI (by omega) haT hbT)
      obtain ⟨x, hxT, hxb⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) b.val
      have hxS : x ∈ S := by simpa [hxb] using hTsub hxT
      have hxa : x ≠ a.val := fun h => haT (h ▸ hxT)
      exact Or.inr ⟨⟨x, hnl hTI hxT⟩, hpos_of (Ne.symm hxa) hSI hScard haS hxS,
        hpos_of hxb hTI (by omega) hxT hbT⟩
    -- Solve the Laplacian system `L w = R v` on `NL` and correct `v` by the extension `δ` of `w`.
    have : Nonempty NL := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
      exact ⟨⟨e, hnl hS₀I he⟩⟩
    obtain ⟨hL_psd, hL_surj⟩ := laplacian_surj A (fun a b => hsym.apply _ _) (fun _ _ => hnn _ _)
      hA_conn
    have hsum_Rv : ∑ u : NL, R v u.val = 0 := by
      have h := hdot (mhVec E) v rfl
      rw [hsym.dotProduct_mulVec_comm, hvh] at h
      simpa [mhVec] using h.symm
    obtain ⟨wU, hwU⟩ := hL_surj (fun u => R v u.val) hsum_Rv
    have hL : ∀ u : NL, d u.val * wU u - ∑ u', A u u' * wU u' = R v u.val := fun u => by
      rw [← hd_A]; exact congrFun hwU u
    let δ : E ⊕ Unit → ℚ := Sum.elim (fun e => if h : {e} ∈ M.Indep then wU ⟨e, h⟩ else 0) 0
    have hδ : ∀ u : NL, δ (Sum.inl u.val) = wU u := fun u => by simp [δ, u.property]
    let v' := v + δ
    have hRv' : ∀ u : NL, R v' u.val = d u.val * wU u := fun u => by
      have hRδ : R δ u.val = ∑ u', A u u' * wU u' :=
        (hsum (fun j => matroidMat M (m + 1) (Sum.inl u.val) j * δ j) (mul_zero _)
          fun w hw => by simp [δ, hw]).trans (Finset.sum_congr rfl fun u' _ => by rw [hδ])
      have hadd : R v' u.val = R v u.val + R δ u.val := by
        simp only [R, v', Matrix.mulVec_add, Pi.add_apply]
      linarith [hL u]
    have hbd : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') ≤ ∑ u : NL, d u.val * wU u ^ 2 :=
      (hquad_bound v').trans_eq <| Finset.sum_congr rfl fun u _ => by
        rw [hRv']; field_simp [(hd_pos u).ne']
    have hδv' : δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = ∑ u : NL, d u.val * wU u ^ 2 :=
      (hdot δ v' rfl).trans <| Finset.sum_congr rfl fun u _ => by rw [hδ, hRv']; ring
    have hδv : 0 ≤ δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) := by
      rw [hdot δ v rfl]
      refine (hL_psd wU).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      rw [hδ, ← hL u, ← hd_A]
    have hexp : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = v ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) +
        δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) + δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') := by
      simp only [v', add_dotProduct, Matrix.mulVec_add, dotProduct_add,
        hsym.dotProduct_mulVec_comm (x := v) (y := δ)]
    linarith

private theorem finMatroid_mason_ultra_log_concave {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  have h := mHypH_all k hk M (me0Vec E)
  rw [dotProduct_matroidMat_me0_me0, dotProduct_matroidMat_mh_mh,
    (matroidMat_symm M k).dotProduct_mulVec_comm, dotProduct_matroidMat_mh_me0] at h
  push_cast at h
  have hq : ((k : ℚ) + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤
      k * (M.indepCount k : ℚ) ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℚ) < k)
  exact_mod_cast hq

end AtlasInduction

/-! ### 2. Independent-Set Counts and Mason's Second Conjecture on `Matroid` -/

namespace Matroid

/-- The number `I_k(M)` of `k`-element independent subsets of a matroid `M`. -/
@[expose] noncomputable def indepCount {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  {I : Set α | M.Indep I ∧ I.encard = k}.ncard

/-- Every matroid has exactly one `0`-element independent set (the empty set). -/
@[simp] theorem indepCount_zero {α : Type*} (M : Matroid α) : M.indepCount 0 = 1 := by
  have hset : {I : Set α | M.Indep I ∧ I.encard = (0 : ℕ)} = {∅} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, Set.encard_eq_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ M.empty_indep, h⟩⟩
  rw [indepCount, hset, Set.ncard_singleton]

/-- On a finite ground type, `M.indepCount k` equals the number of `k`-element `Finset`s
independent in `M`. -/
theorem indepCount_eq_card_finset {α : Type*} [Fintype α] (M : Matroid α)
    (k : ℕ) [DecidablePred fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k] :
    M.indepCount k =
      (Finset.univ.filter fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k).card := by
  classical
  rw [indepCount, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun (S : Finset α) _ => (S : Set α))
    (fun S hS => by
      have ⟨hSI, hScard⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      exact ⟨hSI, by rw [Set.encard_coe_eq_coe_finsetCard, hScard]⟩)
    (fun _ _ _ _ h => Finset.coe_injective h)
    (fun I hI => by
      have hfin : I.Finite := Set.toFinite I
      refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa only [Set.Finite.coe_toFinset] using hI.1
      · have hcard := hI.2
        rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hcard
        exact Nat.cast_injective hcard)

/-- **Mason's second conjecture** (ultra-log-concavity of independent-set counts;
[HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1; conjectured by [Mason1972]):
for every finite matroid `M` and `1 ≤ k`,
`(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`.

This establishes Mason's second conjecture (`I_k^2 ≥ ((k + 1) / k) I_{k-1} I_{k+1}`), not Mason's
third/strongest conjecture with the additional `(n - k + 1) / (n - k)` factor. -/
theorem mason_ultra_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  classical
  let : Fintype M.E := M.ground_finite.fintype
  let M' : Cslib.Combinatorics.Matroid.FinMatroid M.E :=
    { Indep := { S : Finset M.E | M.Indep (Subtype.val '' (S : Set M.E)) }
      indep_empty := by simp
      indep_subset := fun _ _ hsub hJ => hJ.subset (Set.image_mono (Finset.coe_subset.mpr hsub))
      indep_aug := fun I J hI hJ hlt => by
        have hcard : (Subtype.val '' (I : Set M.E)).encard <
            (Subtype.val '' (J : Set M.E)).encard := by
          rw [Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
            Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_lt.mpr hlt
        obtain ⟨e, ⟨heJ, heI⟩, hIe⟩ := hI.exists_insert_of_encard_lt hJ hcard
        obtain ⟨x, hxJ, rfl⟩ := heJ
        have hxI : x ∉ I := fun h => heI ⟨x, h, rfl⟩
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩, ?_⟩
        change M.Indep (Subtype.val '' ((insert x I : Finset M.E) : Set M.E))
        rw [Finset.coe_insert, Set.image_insert_eq]
        exact hIe }
  have hcount : ∀ r : ℕ, M.indepCount r = M'.indepCount r := fun r => by
    symm
    refine Set.ncard_congr (fun (S : Finset M.E) _ => Subtype.val '' (S : Set M.E))
      (fun S hS => by
        refine ⟨hS.1, ?_⟩
        rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hS.2])
      (fun S₁ _ S₂ _ h =>
        Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h))
      (fun I hI => by
        let S : Finset M.E := Finset.univ.filter fun x : M.E => x.val ∈ I
        have himg : Subtype.val '' (S : Set M.E) = I := by
          ext a
          simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨⟨a, hI.1.subset_ground ha⟩, ha, rfl⟩⟩
        refine ⟨S, ⟨?_, ?_⟩, himg⟩
        · change M.Indep (Subtype.val '' (S : Set M.E))
          rw [himg]; exact hI.1
        · have henc := hI.2
          rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at henc
          exact Nat.cast_injective henc)
  rw [hcount (k + 1), hcount (k - 1), hcount k]
  exact finMatroid_mason_ultra_log_concave M' hk

/-- **Log-concavity of matroid independent-set counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3);
conjectured by [Mason1972]): for every finite matroid `M` and `1 ≤ k`,
`M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2`. -/
theorem indepCount_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2 := by
  have h := M.mason_ultra_log_concave hk
  have hle : k * (M.indepCount (k + 1) * M.indepCount (k - 1)) ≤ k * (M.indepCount k) ^ 2 :=
    calc k * (M.indepCount (k + 1) * M.indepCount (k - 1))
        ≤ (k + 1) * (M.indepCount (k + 1) * M.indepCount (k - 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) := by ring
      _ ≤ k * (M.indepCount k) ^ 2 := h
  exact Nat.le_of_mul_le_mul_left hle (by omega)

end Matroid

/-! ### 3. Graphic (Cycle) Matroid and Spanning-Forest Log-Concavity -/

namespace SimpleGraph

/-- The cycle (graphic) matroid of a finite simple graph `G` on ground set `G.edgeSet`:
an edge set `I : Set (Sym2 V)` is independent iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
noncomputable def cycleMatroid {V : Type*} [Finite V] (G : SimpleGraph V) : Matroid (Sym2 V) :=
  letI := Classical.decEq V
  (IndepMatroid.ofFinset G.edgeSet
    (fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic)
    ⟨by simp, by simp⟩
    (fun _ _ hJ hsub =>
      ⟨(Finset.coe_subset.mpr hsub).trans hJ.1,
        hJ.2.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hsub))⟩)
    (fun I J hI hJ hlt => by
      let GI := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
      let GJ := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      have hEdge_eq : ∀ {K : Finset (Sym2 V)}, (K : Set (Sym2 V)) ⊆ G.edgeSet →
          (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).edgeSet = (K : Set (Sym2 V)) := by
        intro K hK
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
        rw [Set.disjoint_left]
        intro e heK heD
        exact G.not_isDiag_of_mem_edgeSet (hK heK) heD
      have hcI : I.card + Nat.card GI.ConnectedComponent = Nat.card V := by
        have h := hI.2.ncard_edgeSet_add_card_connectedComponent
        rwa [hEdge_eq hI.1, Set.ncard_coe_finset] at h
      have hcJ : J.card + Nat.card GJ.ConnectedComponent = Nat.card V := by
        have h := hJ.2.ncard_edgeSet_add_card_connectedComponent
        rwa [hEdge_eq hJ.1, Set.ncard_coe_finset] at h
      have hcc_lt : Nat.card GJ.ConnectedComponent < Nat.card GI.ConnectedComponent := by omega
      have hex : ∃ e ∈ J, ∃ u v : V, e = s(u, v) ∧ ¬ GI.Reachable u v := by
        by_contra hnone
        push Not at hnone
        have hreach_imp : ∀ x y : V, GJ.Reachable x y → GI.Reachable x y := by
          intro x y ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.rfl
          | @cons a b c hadj _ ih =>
            rw [SimpleGraph.fromEdgeSet_adj] at hadj
            exact (hnone s(a, b) hadj.1 a b rfl).trans ih
        let φ : GJ.ConnectedComponent → GI.ConnectedComponent :=
          Quot.lift (fun x => GI.connectedComponentMk x) fun x y hxy =>
            SimpleGraph.ConnectedComponent.eq.mpr (hreach_imp x y hxy)
        have hsurj : Function.Surjective φ := fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          exact ⟨GJ.connectedComponentMk x, rfl⟩
        have : Finite GJ.ConnectedComponent :=
          Finite.of_surjective GJ.connectedComponentMk fun c => c.exists_rep
        have hle := Nat.card_le_card_of_surjective φ hsurj
        omega
      obtain ⟨e, heJ, u, v, rfl, hnotreach⟩ := hex
      have huv : u ≠ v := fun h => hnotreach (h ▸ SimpleGraph.Reachable.rfl)
      have heI : s(u, v) ∉ I := fun hmem => by
        have hadj : GI.Adj u v := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, huv⟩
        exact hnotreach hadj.reachable
      refine ⟨s(u, v), heJ, heI, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset (hJ.1 heJ) hI.1
      · have hsup : SimpleGraph.fromEdgeSet ((insert s(u, v) I : Finset (Sym2 V)) : Set (Sym2 V)) =
            GI ⊔ SimpleGraph.edge u v := by
          rw [Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, sup_comm]
          rfl
        rw [hsup]
        exact hI.2.sup_edge_of_not_reachable hnotreach)
    (fun _ hI => hI.1)).matroid

/-- The ground set of `G.cycleMatroid` is `G.edgeSet`. -/
@[simp] theorem cycleMatroid_ground {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cycleMatroid.E = G.edgeSet := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

/-- An edge set `I` is independent in `G.cycleMatroid` iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
@[simp] theorem cycleMatroid_indep_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    {I : Set (Sym2 V)} :
    G.cycleMatroid.Indep I ↔ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep']
  constructor
  · intro h
    have hfin : I.Finite := Set.toFinite I
    simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simp)
  · intro ⟨hsub, hacyc⟩ J hJI
    exact ⟨hJI.trans hsub, hacyc.anti (SimpleGraph.fromEdgeSet_mono hJI)⟩

/-- The number `τ_k(G)` of `k`-edge acyclic spanning subgraphs (spanning forests with `k` edges)
of a simple graph `G`. Unlike maximal spanning forests (`Maximal (fun H => H ≤ G ∧ H.IsAcyclic)`
as in Kruskal's algorithm), this counts all acyclic spanning subgraphs `H ≤ G` with `k` edges. -/
@[expose] noncomputable def spanningForestCount {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {H : SimpleGraph V | H ≤ G ∧ H.IsAcyclic ∧ H.edgeSet.encard = k}.ncard

/-- The number of `k`-edge acyclic spanning subgraphs of `G` equals the number of `k`-element
independent sets of `G.cycleMatroid`. -/
theorem spanningForestCount_eq_indepCount_cycleMatroid {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    G.spanningForestCount k = G.cycleMatroid.indepCount k := by
  rw [spanningForestCount, Matroid.indepCount]
  refine Set.ncard_congr (fun (H : SimpleGraph V) _ => H.edgeSet)
    (fun H ⟨hHG, hHacyc, hHcard⟩ =>
      ⟨(G.cycleMatroid_indep_iff).mpr
        ⟨SimpleGraph.edgeSet_mono hHG, by rwa [SimpleGraph.fromEdgeSet_edgeSet]⟩, hHcard⟩)
    (fun _ _ _ _ h => SimpleGraph.edgeSet_inj.mp h)
    (fun I ⟨hIind, hIcard⟩ => by
      have ⟨hIsub, hIacyc⟩ := (G.cycleMatroid_indep_iff).mp hIind
      have hedge : (SimpleGraph.fromEdgeSet I).edgeSet = I := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
        intro e heI heD
        exact G.not_isDiag_of_mem_edgeSet (hIsub heI) heD
      refine ⟨SimpleGraph.fromEdgeSet I, ⟨?_, hIacyc, by rwa [hedge]⟩, hedge⟩
      rw [← G.fromEdgeSet_edgeSet]
      exact SimpleGraph.fromEdgeSet_mono hIsub)

/-- On a finite vertex type, `G.spanningForestCount k` equals the number of `k`-element acyclic
subsets of `G.edgeSet`. -/
theorem spanningForestCount_eq_card_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    [DecidablePred fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k] :
    G.spanningForestCount k =
      (Finset.univ.filter fun I : Finset (Sym2 V) =>
        (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
          (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k).card := by
  classical
  rw [G.spanningForestCount_eq_indepCount_cycleMatroid, G.cycleMatroid.indepCount_eq_card_finset]
  congr 1; ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleMatroid_indep_iff]
  tauto

/-- **Ultra-log-concavity of spanning-forest counts** (Mason's second conjecture for graphic
matroids; [HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1): for every finite simple
graph `G` and `1 ≤ k`,
`(k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  k * (G.spanningForestCount k) ^ 2`. -/
theorem spanningForestCount_ultra_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
      k * (G.spanningForestCount k) ^ 2 := by
  simp_rw [G.spanningForestCount_eq_indepCount_cycleMatroid]
  exact G.cycleMatroid.mason_ultra_log_concave hk

/-- **Log-concavity of spanning-forest counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3)):
for every finite simple graph `G` and `1 ≤ k`,
`G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  (G.spanningForestCount k) ^ 2`. -/
theorem spanningForestCount_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
      (G.spanningForestCount k) ^ 2 := by
  simp_rw [G.spanningForestCount_eq_indepCount_cycleMatroid]
  exact G.cycleMatroid.indepCount_log_concave hk

end SimpleGraph
