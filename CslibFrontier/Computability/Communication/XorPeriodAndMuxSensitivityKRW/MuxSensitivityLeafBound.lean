/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.Multiplexor
import CslibFrontier.Computability.Communication.Operations

/-!
# Sensitivity-Product Protocol-Leaf Lower Bound on `KWMuxCompose`

Proves the sensitivity-product protocol-leaf lower bound on Or Meir's shared-table multiplexor
composition `KWMuxCompose f n` [Meir2020]: for `f : BooleanFunction m`, input `w : BitString m`,
and `g : BooleanFunction n`, every deterministic protocol solving `KWMuxCompose f n` has at least
`s(f, w) * formulaSize g` leaves, where `s(f, w)` is the number of coordinates sensitive for `f`
at `w`.

The proof prunes a solving protocol `p` separately to each sensitive coordinate bucket `z.1 = i`
(`pruneToPred`) and reuses the shared sensitive-edge embedding
`exists_kwMuxCompose_sensitiveEdge_embed` from `Multiplexor` to obtain a `KW_g` protocol whose
leaf count equals the `i`-th bucket size.

## Main results

* `Cslib.Communication.card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose`: sensitivity-
  product protocol-leaf lower bound `s(f, w) * formulaSize g ≤ minLeafCount (KWMuxCompose f n)`.

## References

* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Circuits.Boolean

section MuxSensitivityLeafBound

/-- Number of leaves of a protocol whose output label satisfies `P`. -/
private def matchingLeafCount {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Protocol X Y Z → ℕ
  | .output z => if P z then 1 else 0
  | .alice _ p₀ p₁ | .bob _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁

/-- If a protocol outputs a label satisfying `P` on some input pair, it has at least one matching
leaf. -/
private theorem matchingLeafCount_pos_of_run {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (x : X) (y : Y) (h : P (p.run x y)) :
    0 < matchingLeafCount P p := by
  have step {b : Bool} {p₀ p₁ : Protocol X Y Z}
      (ih₀ : P (p₀.run x y) → 0 < matchingLeafCount P p₀)
      (ih₁ : P (p₁.run x y) → 0 < matchingLeafCount P p₁)
      (hc : P (cond b (p₁.run x y) (p₀.run x y))) :
      0 < matchingLeafCount P p₀ + matchingLeafCount P p₁ := by
    cases b
    · have := ih₀ hc
      omega
    · have := ih₁ hc
      omega
  induction p with
  | output z =>
    simp only [Protocol.run_output] at h
    simp only [matchingLeafCount, h, ↓reduceIte, Nat.zero_lt_one]
  | alice _ _ _ ih₀ ih₁ => exact step ih₀ ih₁ h
  | bob _ _ _ ih₀ ih₁ => exact step ih₀ ih₁ h

/-- Summing matching leaf counts across the fibers of `key : Z → Q` recovers `p.leafCount`. -/
private theorem sum_matchingLeafCount {X Y Z Q : Type*} [Fintype Q] [DecidableEq Q]
    (key : Z → Q) (p : Protocol X Y Z) :
    ∑ q : Q, matchingLeafCount (fun z => key z = q) p = p.leafCount := by
  induction p with
  | output z =>
    simp only [matchingLeafCount, Protocol.leafCount_output, sum_ite_eq, mem_univ, ↓reduceIte]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [matchingLeafCount, Protocol.leafCount_alice, Protocol.leafCount_bob,
      sum_add_distrib, ih₀, ih₁]

/-- Shared Alice/Bob branch pruner retaining only subtrees with a leaf matching `P`. -/
private def pruneCombine {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (ctor : Protocol X Y Z → Protocol X Y Z → Protocol X Y Z)
    (p₀ p₁ : Protocol X Y Z)
    (q₀ : 0 < matchingLeafCount P p₀ → Protocol X Y Z)
    (q₁ : 0 < matchingLeafCount P p₁ → Protocol X Y Z)
    (h : 0 < matchingLeafCount P p₀ + matchingLeafCount P p₁) : Protocol X Y Z :=
  if h₀ : 0 < matchingLeafCount P p₀ then
    if h₁ : 0 < matchingLeafCount P p₁ then ctor (q₀ h₀) (q₁ h₁)
    else q₀ h₀
  else q₁ (by omega)

/-- Prune a protocol tree to the subtrees containing at least one leaf satisfying `P`. -/
private def pruneToPred {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    (p : Protocol X Y Z) → 0 < matchingLeafCount P p → Protocol X Y Z
  | .output z, _ => .output z
  | .alice send p₀ p₁, h =>
      pruneCombine P (.alice send) p₀ p₁ (pruneToPred P p₀) (pruneToPred P p₁) h
  | .bob send p₀ p₁, h =>
      pruneCombine P (.bob send) p₀ p₁ (pruneToPred P p₀) (pruneToPred P p₁) h

/-- Pruning preserves the number of leaves matching `P`. -/
private theorem leafCount_pruneToPred {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (h : 0 < matchingLeafCount P p) :
    (pruneToPred P p h).leafCount = matchingLeafCount P p := by
  induction p with
  | output z =>
    simp only [pruneToPred, Protocol.leafCount_output, matchingLeafCount] at h ⊢
    split_ifs at h ⊢ with hz
    · rfl
    · omega
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [pruneToPred, pruneCombine, matchingLeafCount]
    split_ifs with h₀ h₁
    · simp only [Protocol.leafCount_alice, Protocol.leafCount_bob, ih₀ h₀, ih₁ h₁]
    · have hm₁ : matchingLeafCount P p₁ = 0 := by omega
      rw [ih₀ h₀, hm₁, Nat.add_zero]
    · have hm₀ : matchingLeafCount P p₀ = 0 := by omega
      rw [ih₁ _, hm₀, Nat.zero_add]

/-- Pruning preserves the output of `p` on every input pair whose output satisfies `P`. -/
private theorem run_pruneToPred_eq {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (h : 0 < matchingLeafCount P p) (x : X) (y : Y)
    (hrun : P (p.run x y)) :
    (pruneToPred P p h).run x y = p.run x y := by
  have step {ctor : Protocol X Y Z → Protocol X Y Z → Protocol X Y Z} {b : Bool}
      {p₀ p₁ : Protocol X Y Z}
      (hctor : ∀ q₀ q₁, (ctor q₀ q₁).run x y = cond b (q₁.run x y) (q₀.run x y))
      (h : 0 < matchingLeafCount P p₀ + matchingLeafCount P p₁)
      (ih₀ : ∀ h₀, P (p₀.run x y) → (pruneToPred P p₀ h₀).run x y = p₀.run x y)
      (ih₁ : ∀ h₁, P (p₁.run x y) → (pruneToPred P p₁ h₁).run x y = p₁.run x y)
      (hrun : P (cond b (p₁.run x y) (p₀.run x y))) :
      (pruneCombine P ctor p₀ p₁ (pruneToPred P p₀) (pruneToPred P p₁) h).run x y =
        cond b (p₁.run x y) (p₀.run x y) := by
    dsimp only [pruneCombine]
    cases b
    · simp only [Bool.cond_false] at hrun ⊢
      have h₀ : 0 < matchingLeafCount P p₀ := matchingLeafCount_pos_of_run P p₀ x y hrun
      split_ifs with h₁'
      · rw [hctor, Bool.cond_false, ih₀ h₀ hrun]
      · exact ih₀ h₀ hrun
    · simp only [Bool.cond_true] at hrun ⊢
      have h₁ : 0 < matchingLeafCount P p₁ := matchingLeafCount_pos_of_run P p₁ x y hrun
      split_ifs with h₀'
      · rw [hctor, Bool.cond_true, ih₁ h₁ hrun]
      · exact ih₁ _ hrun
  induction p with
  | output z => rfl
  | alice _ _ _ ih₀ ih₁ => exact step (fun _ _ => rfl) h ih₀ ih₁ hrun
  | bob _ _ _ ih₀ ih₁ => exact step (fun _ _ => rfl) h ih₀ ih₁ hrun

private theorem formulaSize_le_matchingLeafCount_of_sensitive {m n : ℕ} [NeZero n]
    {f : BooleanFunction m} {w : BitString m} {g : BooleanFunction n}
    (hg : Function.Surjective g)
    {p : Protocol (BitString (2 ^ n) × (Fin m → BitString n))
      (BitString (2 ^ n) × (Fin m → BitString n)) (Fin m × Fin n)}
    (hp : p.Solves (KWMuxCompose f n) Set.univ Set.univ)
    {i : Fin m} (hsens : f (Function.update w i (!w i)) ≠ f w) :
    formulaSize g ≤ matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hagree⟩ := exists_sensitive_pair f w hsens
  obtain ⟨embA, embB, hspec⟩ := exists_kwMuxCompose_sensitiveEdge_embed (n := n) hu₀ hv₀ hagree
  let T : BitString (2 ^ n) := tableOfFn g
  let embA' : BitString n → BitString (2 ^ n) × (Fin m → BitString n) := fun x => embA (T, x)
  let embB' : BitString n → BitString (2 ^ n) × (Fin m → BitString n) := fun y => embB (T, y)
  have hrun : ∀ x ∈ {x | g x = true}, ∀ y ∈ {y | g y = false},
      (p.run (embA' x) (embB' y)).1 = i ∧ DiffersAt x y (p.run (embA' x) (embB' y)).2 :=
    fun x hx y hy =>
      hspec (T, x) (T, y) (p.run (embA' x) (embB' y)) rfl
        (by
          rw [tableFn_tableOfFn]
          exact hx)
        (by
          rw [tableFn_tableOfFn]
          exact hy)
        (hp (embA' x) (Set.mem_univ _) (embB' y) (Set.mem_univ _))
  obtain ⟨x₀, hx₀⟩ := hg true
  obtain ⟨y₀, hy₀⟩ := hg false
  have hpos : 0 < matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
    matchingLeafCount_pos_of_run _ p (embA' x₀) (embB' y₀) (hrun x₀ hx₀ y₀ hy₀).1
  let pq : Protocol (BitString n) (BitString n) (Fin n) :=
    ((pruneToPred (fun z : Fin m × Fin n => z.1 = i) p hpos).comap embA' embB').map Prod.snd
  have hpq_solves : pq.Solves DiffersAt {x | g x = true} {y | g y = false} :=
    fun x hx y hy => by
      simp only [pq, Protocol.run_map, Protocol.run_comap]
      rw [run_pruneToPred_eq _ p hpos (embA' x) (embB' y) (hrun x hx y hy).1]
      exact (hrun x hx y hy).2
  have hleaf_eq : pq.leafCount = matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p := by
    simp only [pq, Protocol.leafCount_map, Protocol.leafCount_comap, leafCount_pruneToPred]
  rw [← hleaf_eq]
  exact Nat.cast_le.mp ((formulaSize_eq_minLeafCount hg).symm ▸
    Protocol.minLeafCount_le_leafCount hpq_solves)

/-- **Sensitivity-product protocol-leaf lower bound on `KWMuxCompose`:** if `w : BitString m` has
sensitivity `k = #{i : Fin m | f (Function.update w i (!w i)) ≠ f w}` for `f : BooleanFunction m`
and `g : BooleanFunction n`, then every deterministic protocol solving `KWMuxCompose f n` has at
least `k * formulaSize g` leaves (disjoint leaf buckets per sensitive coordinate `i`). -/
theorem card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose {m n : ℕ}
    (f : BooleanFunction m) (w : BitString m) (g : BooleanFunction n) :
    ((#{i : Fin m | f (Function.update w i (!w i)) ≠ f w} * formulaSize g : ℕ) : ℕ∞) ≤
      Protocol.minLeafCount (KWMuxCompose f n) Set.univ Set.univ := by
  by_cases hg : Function.Surjective g
  · have : NeZero n := ⟨by
      rintro rfl
      obtain ⟨x, hx⟩ := hg true
      obtain ⟨y, hy⟩ := hg false
      exact Bool.noConfusion (hx.symm.trans ((Subsingleton.elim x y) ▸ hy))⟩
    refine Protocol.le_minLeafCount_iff.mpr fun p hp => Nat.cast_le.mpr ?_
    let S : Finset (Fin m) := univ.filter fun i => f (Function.update w i (!w i)) ≠ f w
    calc #S * formulaSize g
        = ∑ _ ∈ S, formulaSize g := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
          sum_le_sum fun i hi =>
            formulaSize_le_matchingLeafCount_of_sensitive hg hp (mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
          sum_le_sum_of_subset (subset_univ S)
      _ = p.leafCount := sum_matchingLeafCount Prod.fst p
  · simp only [formulaSize_eq_zero_of_not_surjective hg, Nat.mul_zero, Nat.cast_zero, zero_le]

end MuxSensitivityLeafBound

end Cslib.Communication
