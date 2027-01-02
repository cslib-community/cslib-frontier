/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Algorithms.ShortestPaths.TransitiveReduction
import Mathlib.NumberTheory.SiegelsLemma

/-!
# Realizing distances with auxiliary vertices

A graph `H` *realizes* distances `d` between given points if the points are some of its vertices
and the shortest distances of `H` between them are `d`. The other vertices of `H` are auxiliary.
They can save arcs: if all distances from `m` sources to `n` sinks are `0`, then `m * n` arcs are
needed without auxiliary vertices, but `m + n` arcs through one more vertex are enough. This file
shows when they do not save any.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsDistanceRealization`: a graph has the given distances between
  some of its vertices.
* `Cslib.Algorithms.ShortestPaths.blockGraph`: the graph of arcs from sources to sinks.

## Main results

* `isDistanceRealization_iff_forall`: `H` realizes `d` if and only if the feasible potentials of `H`
  take the same values at the given points as those of `d`. For simple temporal networks, this says
  that the schedules of `H`, without the auxiliary time-points, are the schedules of `d`.
* `IsShortestDistanceMatrix.exists_sum_zsmul_eq_zero`: if a graph has fewer arcs than there are
  distances in a finite family, then the distances satisfy a nontrivial integer relation whose
  coefficients are bounded in terms of these two numbers only.
* `IsDistanceRealization.card_le_ncard`: so distances without such a relation need as many arcs as
  there are distances, with any number of auxiliary vertices.
* `exists_isLeast_ncard_isDistanceRealization`: for all `m` and `n` there are integer distances from
  `m` sources to `n` sinks for which `m * n` arcs are the fewest.
* `isLeast_ncard_isShortestDistanceMatrix_blockGraph`: without auxiliary vertices, distances from
  sources to sinks need one arc each.

The reason for the integer relation is that each distance is the sum of the weights along a walk
without repeated arcs. This gives a linear system with entries `0` and `1`, with one equation for
each arc and one unknown for each distance. It has a small integer solution by Siegel's lemma.

The bound is for the number of arcs of arbitrary graphs. For undirected planar graphs,
[KrauthgamerZondiner2012] bounds the number of vertices from below, with terminal distances that are
"linearly independent" in a similar sense.

## References

* [R. Krauthgamer and T. Zondiner, *Preserving Terminal Distances using Minors*]
  [KrauthgamerZondiner2012], Section 3.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V W ι κ G : Type*}

/-- `H` realizes the distances `d` at the vertices `f`: the shortest distance in `H` from `f i` to
`f j` is `d i j`. All other vertices of `H` are auxiliary. If `f` is not injective, then it
identifies points, which must have the distance `0` in both directions. -/
@[expose] def IsDistanceRealization [AddCommMonoid G] [LinearOrder G] (H : W → W → WithTop G)
    (f : ι → W) (d : ι → ι → WithTop G) : Prop :=
  ∃ e, IsShortestDistanceMatrix H e ∧ ∀ i j, e (f i) (f j) = d i j

section Walk

variable [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] {D d : V → V → WithTop G}

/-- Every finite distance is the weight of a walk without repeated arcs. -/
private theorem exists_nodup_walk (hd : IsShortestDistanceMatrix D d) {i j : V} {w : G}
    (h : d i j = w) : ∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p ∧
      (distanceGraph D).walkWeight p = w ∧ p.Nodup := by
  classical
  have hex : ∃ n, ∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p ∧
      (distanceGraph D).walkWeight p = w ∧ p.length = n := by
    obtain ⟨p, hp, hw⟩ := hd.walk i j w h
    exact ⟨_, p, hp, hw, rfl⟩
  obtain ⟨p, hp, hw, hlen⟩ := Nat.find_spec hex
  refine ⟨p, hp, hw, List.nodup_iff_sublist.mpr fun a ha => ?_⟩
  -- Cutting out the closed walk between two passes through `a` gives a shorter list of arcs.
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.cons_sublist_iff.mp ha
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h₁
  obtain ⟨s', t', rfl⟩ := List.append_of_mem (List.singleton_sublist.mp h₂)
  simp only [List.append_assoc, List.cons_append] at hp hw hlen
  obtain ⟨u, hs, rfl, -, hp⟩ := ArcGraph.isWalk_append.mp hp
  rw [← List.append_assoc, ArcGraph.isWalk_append] at hp
  obtain ⟨v, hc, rfl, -, ht⟩ := hp
  have hclosed : (distanceGraph D).IsWalk (fun _ => True) ((distanceGraph D).src a)
      ((distanceGraph D).src a) (a :: (t ++ s')) := ⟨rfl, trivial, hc⟩
  have h0 := hd.le_walkWeight hclosed
  rw [hd.self] at h0
  have hp' : (distanceGraph D).IsWalk (fun _ => True) i j (s ++ a :: t') :=
    hs.append ⟨rfl, trivial, ht⟩
  have hle := hd.le_walkWeight hp'
  rw [h] at hle
  norm_cast at h0 hle
  have hge : (distanceGraph D).walkWeight (s ++ a :: t') ≤ w := by
    rw [← hw]
    simp only [ArcGraph.walkWeight_append, ArcGraph.walkWeight_cons] at h0 ⊢
    calc _ ≤ ((distanceGraph D).weight a + ((distanceGraph D).walkWeight t +
            (distanceGraph D).walkWeight s')) + ((distanceGraph D).walkWeight s +
            ((distanceGraph D).weight a + (distanceGraph D).walkWeight t')) :=
          le_add_of_nonneg_left h0
      _ = _ := by abel
  have := Nat.find_min' hex ⟨_, hp', hge.antisymm hle, rfl⟩
  simp only [List.length_append, List.length_cons] at this hlen
  omega

end Walk

/-- A homogeneous integer system with entries `0` and `1`, more unknowns than equations, has a small
nonzero solution. -/
private theorem exists_small_kernel {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℤ)
    (hA : ∀ a b, |A a b| ≤ 1) (h : Fintype.card α < Fintype.card β) :
    ∃ c : β → ℤ, c ≠ 0 ∧ A.mulVec c = 0 ∧
      ∀ b, |c b| ≤ (Fintype.card β : ℤ) ^ Fintype.card α := by
  classical
  have hβ : 0 < Fintype.card β := by omega
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · have := Fintype.card_eq_zero_iff.mp h0
    have := Fintype.card_pos_iff.mp hβ
    exact ⟨1, one_ne_zero, funext fun a => isEmptyElim a, fun b => by simp⟩
  let := Matrix.seminormedAddCommGroup (m := α) (n := β) (α := ℤ)
  obtain ⟨c, hc, hAc, hn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A h h0
  refine ⟨c, hc, hAc, fun b => ?_⟩
  have hA1 : max 1 ‖A‖ = 1 := max_eq_left <| (Matrix.norm_le_iff zero_le_one).mpr fun a b => by
    rw [Int.norm_eq_abs]
    exact_mod_cast hA a b
  rw [hA1, mul_one] at hn
  have hm : (1 : ℝ) ≤ Fintype.card β - Fintype.card α := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1 + Fintype.card α ≤ Fintype.card β)
  have : (|c b| : ℝ) ≤ (Fintype.card β : ℝ) ^ Fintype.card α := calc
    (|c b| : ℝ) = ‖c b‖ := by rw [Int.norm_eq_abs]
    _ ≤ ‖c‖ := norm_le_pi_norm c b
    _ ≤ _ := hn
    _ ≤ (Fintype.card β : ℝ) ^ (Fintype.card α : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hβ) (div_le_self (by positivity) hm)
    _ = _ := Real.rpow_natCast _ _
  exact_mod_cast this

section Group

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {D d : V → V → WithTop G}

/-- **Fewer arcs than distances force a small integer relation.** -/
theorem IsShortestDistanceMatrix.exists_sum_zsmul_eq_zero [Finite V] [Fintype ι]
    (hd : IsShortestDistanceMatrix D d) {u v : ι → V} {w : ι → G}
    (hw : ∀ i, d (u i) (v i) = w i) (hlt : {e : V × V | D e.1 e.2 ≠ ⊤}.ncard < Fintype.card ι) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ ∑ i, c i • w i = 0 ∧
      ∀ i, |c i| ≤ (Fintype.card ι : ℤ) ^ {e : V × V | D e.1 e.2 ≠ ⊤}.ncard := by
  classical
  have := Fintype.ofFinite V
  have hcard : {e : V × V | D e.1 e.2 ≠ ⊤}.ncard = Fintype.card {e : V × V // D e.1 e.2 ≠ ⊤} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  rw [hcard] at hlt ⊢
  choose p _ hpw hnd using fun i => exists_nodup_walk hd (hw i)
  obtain ⟨c, hc, hAc, hb⟩ := exists_small_kernel
    (Matrix.of fun e i => if e ∈ p i then (1 : ℤ) else 0)
    (fun e i => by simp only [Matrix.of_apply]; split_ifs <;> simp) hlt
  refine ⟨c, hc, ?_, hb⟩
  have hsum (i : ι) : w i = ∑ e, (if e ∈ p i then (1 : ℤ) else 0) • (distanceGraph D).weight e := by
    rw [← hpw i, ArcGraph.walkWeight, ← List.sum_toFinset _ (hnd i)]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  calc ∑ i, c i • w i
      = ∑ e, (∑ i, (if e ∈ p i then (1 : ℤ) else 0) * c i) • (distanceGraph D).weight e := by
        simp_rw [hsum, Finset.smul_sum, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    _ = 0 := Finset.sum_eq_zero fun e _ => by
        have := congrFun hAc e
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        rw [this, zero_smul]

/-- **Incompressible distances**: if finitely many finite distances satisfy no nontrivial integer
relation with small coefficients, then every realization has at least as many arcs, whatever its
auxiliary vertices. -/
theorem IsDistanceRealization.card_le_ncard [Finite W] [Fintype κ] {H : W → W → WithTop G}
    {f : ι → W} {d : ι → ι → WithTop G} (h : IsDistanceRealization H f d) {u v : κ → ι} {w : κ → G}
    (hw : ∀ k, d (u k) (v k) = w k)
    (hrel : ∀ c : κ → ℤ, (∀ k, |c k| ≤ (Fintype.card κ : ℤ) ^ (Fintype.card κ - 1)) →
      ∑ k, c k • w k = 0 → c = 0) :
    Fintype.card κ ≤ {e : W × W | H e.1 e.2 ≠ ⊤}.ncard := by
  obtain ⟨e, he, hfe⟩ := h
  by_contra! hlt
  obtain ⟨c, hc, hsum, hb⟩ := he.exists_sum_zsmul_eq_zero
    (fun k => (hfe (u k) (v k)).trans (hw k)) hlt
  have h1 : (1 : ℤ) ≤ Fintype.card κ := by omega
  exact hc (hrel c (fun k => (hb k).trans (pow_le_pow_right₀ h1 (Nat.le_sub_one_of_lt hlt))) hsum)

/-- **Realizations are projections**: `H` realizes the distances `d` at the vertices `f` if and only
if the values of its feasible potentials at `f` are the feasible potentials of `d`. -/
theorem isDistanceRealization_iff_forall [Finite W] [Finite ι] [Nontrivial G]
    {H : W → W → WithTop G} {f : ι → W} {d : ι → ι → WithTop G} (hd : IsDistanceMatrix d) :
    IsDistanceRealization H f d ↔ ∀ p : ι → G,
      (∃ s, (distanceGraph H).IsFeasiblePotential (fun _ => True) s ∧ s ∘ f = p) ↔
        (distanceGraph d).IsFeasiblePotential (fun _ => True) p := by
  constructor
  · rintro ⟨e, he, hfe⟩ p
    have h := he.exists_isFeasiblePotential_le_and_ge_iff (s := f) (t := f) (a := p) (b := p)
    simp only [hfe, ← he.isFeasiblePotential_iff, ← isFeasiblePotential_distanceGraph_iff] at h
    simpa only [funext_iff, Function.comp_apply, le_antisymm_iff (α := G), forall_and] using h
  · intro h
    obtain ⟨p, hp⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨d, hd.isShortestDistanceMatrix⟩
    obtain ⟨s, hs, -⟩ := (h p).mpr hp
    obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s, hs⟩
    refine ⟨e, he, fun i j => eq_of_forall_ge_iff fun m => ?_⟩
    rw [he.le_iff_forall_isFeasiblePotential, hd.le_iff_forall_isFeasiblePotential]
    simp only [← he.isFeasiblePotential_iff, ← h]
    exact ⟨fun hm p ⟨s, hs, hsp⟩ => hsp ▸ hm s hs, fun hm s hs => hm _ ⟨s, hs, rfl⟩⟩

end Group

/-- Only distances can be realized. -/
theorem IsDistanceRealization.isDistanceMatrix [AddCommMonoid G] [LinearOrder G]
    {H : W → W → WithTop G} {f : ι → W} {d : ι → ι → WithTop G} (h : IsDistanceRealization H f d) :
    IsDistanceMatrix d := by
  obtain ⟨e, he, hfe⟩ := h
  exact ⟨fun i => hfe i i ▸ he.self _, fun i j k => by simpa only [← hfe] using he.tri _ _ _⟩

/-! ### Blocks of distances -/

section Block

variable {α β : Type*}

/-- The graph with an arc of weight `M a b` from each `a : α` to each `b : β`. -/
@[expose] def blockGraph (M : α → β → WithTop G) : α ⊕ β → α ⊕ β → WithTop G
  | .inl a, .inr b => M a b
  | _, _ => ⊤

variable [AddCommMonoid G] [LinearOrder G] [DecidableEq α] [DecidableEq β]

/-- No two arcs of `blockGraph M` are adjacent, so its entries are its distances. -/
theorem isShortestDistanceMatrix_blockGraph (M : α → β → WithTop G) :
    IsShortestDistanceMatrix (blockGraph M) (zeroDiag (blockGraph M)) where
  toIsDistanceMatrix := isDistanceMatrix_zeroDiag (by rintro (_ | _) <;> simp [blockGraph]) (by
    rintro (_ | _) (_ | _) (_ | _) <;> simp [blockGraph])
  le := zeroDiag_le (by rintro (_ | _) <;> simp [blockGraph])
  walk i j w hw := by
    by_cases hij : i = j
    · subst hij
      exact ⟨[], rfl, by simpa [zeroDiag, eq_comm] using hw⟩
    · rw [zeroDiag_of_ne _ hij] at hw
      exact ⟨[⟨(i, j), by simp [hw]⟩], ⟨rfl, trivial, rfl⟩, by simp [distanceGraph, hw]⟩

omit [AddCommMonoid G] [LinearOrder G] [DecidableEq α] [DecidableEq β] in
/-- The arcs of a block are its finite entries. -/
theorem ncard_blockGraph (M : α → β → WithTop G) :
    {e : (α ⊕ β) × (α ⊕ β) | blockGraph M e.1 e.2 ≠ ⊤}.ncard =
      {e : α × β | M e.1 e.2 ≠ ⊤}.ncard := by
  rw [← Set.ncard_image_of_injective {e : α × β | M e.1 e.2 ≠ ⊤}
    (f := fun e => (Sum.inl e.1, Sum.inr e.2)) fun _ _ h => by simpa [Prod.ext_iff] using h]
  congr 1
  ext ⟨_ | _, _ | _⟩ <;> simp [blockGraph]

/-- **Without auxiliary vertices a block cannot be compressed**: its graph has the fewest arcs of
all graphs on the same vertices with the same distances. -/
theorem isLeast_ncard_isShortestDistanceMatrix_blockGraph [IsOrderedCancelAddMonoid G]
    [Finite α] [Finite β] (M : α → β → WithTop G) :
    IsLeast {k | ∃ B : α ⊕ β → α ⊕ β → WithTop G,
      IsShortestDistanceMatrix B (zeroDiag (blockGraph M)) ∧
        {e : (α ⊕ β) × (α ⊕ β) | B e.1 e.2 ≠ ⊤}.ncard = k}
      {e : α × β | M e.1 e.2 ≠ ⊤}.ncard := by
  have hM := isShortestDistanceMatrix_blockGraph M
  refine ⟨⟨_, hM, ncard_blockGraph M⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [← ncard_blockGraph]
  refine Set.ncard_le_ncard (fun e he => ?_) (Set.toFinite _)
  have hle := (isGreatest_linkMatrix hM.toIsDistanceMatrix (by
    rintro (_ | _) (_ | _) h
    · simpa [zeroDiag, blockGraph] using h.ne_top
    · exact absurd (by simp [zeroDiag, blockGraph]) h.symm.ne_top
    · exact absurd (by simp [zeroDiag, blockGraph]) h.ne_top
    · simpa [zeroDiag, blockGraph] using h.ne_top)).2 hB e.1 e.2
  obtain ⟨_ | a, a' | b⟩ := e <;> try exact absurd rfl he
  rename_i a
  have hl : IsLink (zeroDiag (blockGraph M)) (.inl a) (.inr b) := by
    refine ⟨by simp [AtFixedDistance, zeroDiag, blockGraph],
      by simpa [zeroDiag, blockGraph] using he, ?_⟩
    have hab : M a b ≠ ⊤ := he
    rintro (c | c) hc
    · by_cases h : a = c
      · exact .inl (h ▸ hM.atFixedDistance_self _)
      · simp [zeroDiag, blockGraph, h, hab.symm] at hc
    · by_cases h : c = b
      · exact .inr (h ▸ hM.atFixedDistance_self _)
      · simp [zeroDiag, blockGraph, h, hab.symm] at hc
  rw [linkMatrix, ite_eq_left hl] at hle
  exact ne_top_of_le_ne_top hl.ne_top hle

end Block

/-- Distinct powers of a large base satisfy no integer relation with small coefficients. -/
private theorem eq_zero_of_sum_mul_pow_eq_zero {b : ℤ} (hb : 0 < b) : ∀ {n : ℕ} (c : Fin n → ℤ),
    (∀ i, |c i| < b) → ∑ i, c i * b ^ (i : ℕ) = 0 → c = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, c, hc, h => by
    rw [Fin.sum_univ_succ] at h
    have hs : ∑ i : Fin n, c i.succ * b ^ (i.succ : ℕ) =
        b * ∑ i : Fin n, c i.succ * b ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [hs, Fin.val_zero, pow_zero, mul_one] at h
    have h0 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd (m := b)
      ⟨-∑ i : Fin n, c i.succ * b ^ (i : ℕ), by linarith⟩ (hc 0)
    rw [h0, zero_add, mul_eq_zero] at h
    have ih := eq_zero_of_sum_mul_pow_eq_zero hb (fun i => c i.succ) (fun i => hc _)
      (h.resolve_left hb.ne')
    exact funext (Fin.cases h0 (congrFun ih))

/-- **Some integer distances cannot be compressed**: between `m` sources and `n` sinks there are
integer distances for which `m * n` arcs are the fewest of any realization, although auxiliary
vertices are allowed. -/
theorem exists_isLeast_ncard_isDistanceRealization (m n : ℕ) : ∃ M : Fin m → Fin n → ℤ,
    IsLeast {k | ∃ (W : Type) (_ : Finite W) (H : W → W → WithTop ℤ) (f : Fin m ⊕ Fin n → W),
      IsDistanceRealization H f (zeroDiag (blockGraph fun i j => (M i j : WithTop ℤ))) ∧
        {e : W × W | H e.1 e.2 ≠ ⊤}.ncard = k} (m * n) := by
  let b : ℤ := ((m * n : ℕ) : ℤ) ^ (m * n - 1) + 1
  have hb : 0 < b := by positivity
  refine ⟨fun i j => b ^ (finProdFinEquiv (i, j) : ℕ), ⟨_, inferInstance, _, id,
    ⟨_, isShortestDistanceMatrix_blockGraph _, fun _ _ => rfl⟩, ?_⟩, ?_⟩
  · rw [ncard_blockGraph]
    simp [Set.ncard_univ]
  · rintro _ ⟨W, _, H, f, h, rfl⟩
    have := h.card_le_ncard (κ := Fin (m * n)) (u := fun k => .inl (finProdFinEquiv.symm k).1)
      (v := fun k => .inr (finProdFinEquiv.symm k).2) (w := fun k => b ^ (k : ℕ))
      (fun k => congrArg (fun l : Fin (m * n) => ((b ^ (l : ℕ) : ℤ) : WithTop ℤ))
        (finProdFinEquiv.apply_symm_apply k)) fun c hc h0 =>
        eq_zero_of_sum_mul_pow_eq_zero hb c
          (fun k => Int.lt_add_one_iff.mpr (by simpa using hc k)) (by simpa using h0)
    simpa using this

end Cslib.Algorithms.ShortestPaths
