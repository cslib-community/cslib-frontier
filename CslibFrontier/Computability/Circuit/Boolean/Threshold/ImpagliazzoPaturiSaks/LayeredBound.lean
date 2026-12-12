/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LayeredCircuit
public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WeightedMainLemma
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WireBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3 and Corollary 4 of Impagliazzo, Paturi and Saks

This module proves Theorem 3 and Corollary 4 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] for layered threshold circuits
(`LeveledCircuit.IsLayered`).

* **Theorem 3** (`LeveledCircuit.exists_constOn_output_of_isLayered`). The proof applies the
  weighted Lemma 6.1 (`main_lemma_weighted_rel`) to the gates of level one, with the fan-outs as
  weights, and absorbs them (`LeveledCircuit.collapseLayered`). With at most `|F| k` input wires,
  at most `n K` gate-to-gate wires and `n ≤ X |F|`, one step leads to the pair
  `(6 K k X, 2 (4k² + 2) X)` (`layerStep`).
* **Corollary 4** (`parity_wire_bound_of_isLayered`). A layered circuit of depth `d ≥ 1` with at
  most `n K` wires computing parity has `n ≤ c_d · K^(ν_d - 1)`, with `ν₁ = 1`, `ν₂ = 3` and
  `ν (i + 2) = 2 ν (i + 1) + ν i` (`depthExponent`). So `ν_d` grows like `(1 + √2)^d`, as in the
  original; the constants `c_d` (`layerConst`) are coarser.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.depthExponent`: the exponents `ν_d`.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.layerConst`: the constants `c_d`.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.exists_constOn_output_of_isLayered`:
  Theorem 3.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound_of_isLayered`: Corollary 4.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6, Theorem 3 and Corollary 4][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ### Theorem 3 -/

/-- One step `(k, X) ↦ (6 K k X, 2 (4k² + 2) X)` of the recursion of Theorem 3: input wires at
most `|F| k` and `n ≤ X |F|` before, the same with the new pair after collapsing one level. -/
def layerStep (K : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (6 * K * p.1 * p.2, 2 * (4 * p.1 * p.1 + 2) * p.2)

/-- `i` steps of the recursion of Theorem 3. -/
def layerIter (K : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | i + 1, p => layerIter K i (layerStep K p)

/-- The second component only grows along the recursion. -/
theorem le_layerIter_snd (K : ℕ) : ∀ i (p : ℕ × ℕ), p.2 ≤ (layerIter K i p).2
  | 0, _ => le_refl _
  | i + 1, p => by
    refine le_trans ?_ (le_layerIter_snd K i (layerStep K p))
    change p.2 ≤ 2 * (4 * p.1 * p.1 + 2) * p.2
    exact Nat.le_mul_of_pos_left _ (by positivity)

namespace LeveledCircuit

/-- **Theorem 3** [Impagliazzo, Paturi and Saks, Theorem 3], relative to a subcube and as a
recursion: a layered circuit of depth `i + 1` with at most `|F| k` input wires, at most `n K`
gate-to-gate wires and `n ≤ X |F|` becomes constant on a refinement `(ρ', F')` with
`n ≤ X' (2 |F'| + 1)`, where `X'` is the second component of `layerIter K i (k, X)`. -/
theorem exists_constOn_output_of_isLayered (K : ℕ) (hK : 1 ≤ K) :
    ∀ i (C : LeveledCircuit n R) (out : Fin C.N), C.IsLayered →
    C.level out ≤ i + 1 → ∀ (ρ : BitString n) (F : Finset (Fin n)) (k X : ℕ), 1 ≤ k → 1 ≤ X →
    C.inputWires F ≤ F.card * k → C.gateWires ≤ n * K → n ≤ X * F.card →
    ∃ ρ' F', Refines ρ F ρ' F' ∧ n ≤ (layerIter K i (k, X)).2 * (2 * F'.card + 1) ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  intro i
  induction i with
  | zero =>
    intro C out _ hd ρ F k X _ _ _ _ hn
    have ho : C.level out = 1 := by have := C.one_le_level out; omega
    obtain ⟨ρ', F', hv, hc, hk⟩ := exists_constOn_of_level_one C out ho ρ F
    refine ⟨ρ', F', hv, ?_, hk⟩
    change n ≤ X * (2 * F'.card + 1)
    calc n ≤ X * F.card := hn
      _ ≤ X * (2 * F'.card + 1) := Nat.mul_le_mul_left _ hc
  | succ i ih =>
    intro C out hC hd ρ F k X hk1 hX1 hein hgat hn
    by_cases ho : C.level out = 1
    · obtain ⟨ρ', F', hv, hc, hk⟩ := exists_constOn_of_level_one C out ho ρ F
      refine ⟨ρ', F', hv, ?_, hk⟩
      calc n ≤ X * F.card := hn
        _ ≤ X * (2 * F'.card + 1) := Nat.mul_le_mul_left _ hc
        _ ≤ (layerIter K (i + 1) (k, X)).2 * (2 * F'.card + 1) :=
            Nat.mul_le_mul_right _ (le_layerIter_snd K _ (k, X))
    classical
    let f : Fin C.N → BitString n → Bool := fun i =>
      if C.level i = 1 then fun α => C.eval α i else fun _ => false
    let S : Fin C.N → Finset (Fin n) := fun i => univ.filter (fun x => C.w i x ≠ 0)
    have hf : ∀ i, Monotone fun x => f i (x + orientation (C.w i)) := by
      intro i
      by_cases hi : C.level i = 1
      · have e : ∀ α, C.eval α i = gateValue (C.w i) (C.v i) (C.b i) α (fun _ => false) :=
          fun α => C.eval_of_level_one α hi
        simp only [f, hi, ite_true, e]
        exact monotone_gateValue_add _ _ _ _
      · simp only [f, hi, ite_false]; exact monotone_const
    have hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α' := by
      intro i α α' hag
      by_cases hi : C.level i = 1
      · simp only [f, hi, ite_true]
        rw [C.eval_of_level_one α hi, C.eval_of_level_one α' hi]
        apply gateValue_congr_inputs
        intro x hx
        apply hag
        simp [S, hx]
      · simp [f, hi]
    have hsum : ∑ i, (S i ∩ F).card ≤ F.card * k := by
      refine le_trans (le_of_eq ?_) hein
      unfold inputWires
      apply sum_congr rfl; intro i _
      congr 1; ext x; simp [S, and_comm]
    let g : Fin C.N → ℕ := fun i => if C.level i = 1 then C.fanout i else 0
    obtain ⟨ρ1, F1, hv1, hc1, hhe, hXg⟩ :=
      main_lemma_weighted_rel ρ F f (fun i => orientation (C.w i)) hf S hS k hk1 hsum g
    choose T0 hT0 using hhe
    let T : Fin C.N → Finset (Fin n) := fun i => if ConstOn (f i) ρ1 F1 then ∅ else T0 i
    have hT' : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧
        ∀ α α', AgreesOff F1 ρ1 α → AgreesOff F1 ρ1 α' → (∀ x ∈ T i, α x = α' x) →
          C.eval α i = C.eval α' i := by
      intro i hi
      by_cases hkon : ConstOn (f i) ρ1 F1
      · refine ⟨by simp [T, hkon], fun α α' h1 h2 _ => ?_⟩
        have := hkon α α' h1 h2
        simpa [f, hi] using this
      · refine ⟨by simpa [T, hkon] using (hT0 i).1, fun α α' h1 h2 h3 => ?_⟩
        have := (hT0 i).2 α α' h1 h2 (by simpa [T, hkon] using h3)
        simpa [f, hi] using this
    have hTk : ∀ i, (freeVar C T i).isSome → ¬ ConstOn (f i) ρ1 F1 := by
      intro i hs hkon
      have : T i = ∅ := by simp [T, hkon]
      simp [freeVar, this] at hs
    have hgesch := IsLayered.collapseLayered (ρ1 := ρ1) (T := T) hC
    have hdK : (collapseLayered C ρ1 T).level out ≤ i + 1 := by
      change (if C.level out = 1 then 1 else C.level out - 1) ≤ i + 1
      rw [ite_eq_right ho]; omega
    have hgatK : (collapseLayered C ρ1 T).gateWires ≤ n * K :=
        gateWires_collapseLayered_le.trans hgat
    have hnK : n ≤ (2 * (4 * k * k + 2) * X) * F1.card := by
      calc n ≤ X * F.card := hn
        _ ≤ X * (2 * (4 * k * k + 2) * F1.card) := Nat.mul_le_mul_left _ hc1
        _ = _ := by ring
    have hk'1 : 1 ≤ 6 * K * k * X :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hK) hk1) hX1
    have hX'1 : 1 ≤ 2 * (4 * k * k + 2) * X := Nat.mul_pos (by positivity) hX1
    have hE : (collapseLayered C ρ1 T).inputWires F1 ≤ F1.card * (6 * K * k * X) := by
      have h1 := inputWires_collapseLayered_le (ρ1 := ρ1) (T := T) hC F1
      have h2 : ∑ i ∈ univ.filter (fun i => (freeVar C T i).isSome), g i
          ≤ ∑ i ∈ univ.filter (fun i => ¬ ConstOn (f i) ρ1 F1), g i := by
        apply sum_le_sum_of_subset
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hTk i hi
      have hg : ∑ i, g i ≤ C.gateWires := by
        refine le_trans (sum_le_sum (fun i _ => ?_)) (le_of_eq (sum_fanout C))
        change (if C.level i = 1 then C.fanout i else 0) ≤ C.fanout i
        split_ifs <;> simp
      rcases Nat.eq_zero_or_pos F.card with h0 | hpos
      · have hF1 : F1 = ∅ := by
          have := card_le_card hv1.subset
          rw [h0] at this
          exact card_eq_zero.1 (by omega)
        rw [hF1]; simp [inputWires]
      · set E := ∑ i ∈ univ.filter (fun i => ¬ ConstOn (f i) ρ1 F1), g i
        have h3 : k * F.card * E ≤ (4 * k * k + 2) * (X * F.card * K) * F1.card :=
          calc k * F.card * E ≤ (4 * k * k + 2) * (∑ i, g i) * F1.card := hXg
            _ ≤ (4 * k * k + 2) * (n * K) * F1.card := by
                gcongr; exact hg.trans hgat
            _ ≤ (4 * k * k + 2) * (X * F.card * K) * F1.card := by
                gcongr
        have hc6 : 4 * k * k + 2 ≤ 6 * k * k := by nlinarith
        have h4 : F.card * (k * E) ≤ F.card * (6 * k * k * X * K * F1.card) :=
          calc F.card * (k * E) = k * F.card * E := by ring
            _ ≤ (4 * k * k + 2) * (X * F.card * K) * F1.card := h3
            _ ≤ (6 * k * k) * (X * F.card * K) * F1.card := by gcongr
            _ = F.card * (6 * k * k * X * K * F1.card) := by ring
        have h5 := Nat.le_of_mul_le_mul_left h4 hpos
        have h6 : k * E ≤ k * (F1.card * (6 * K * k * X)) :=
          calc k * E ≤ 6 * k * k * X * K * F1.card := h5
            _ = k * (F1.card * (6 * K * k * X)) := by ring
        exact h1.trans (h2.trans (Nat.le_of_mul_le_mul_left h6 hk1))
    obtain ⟨ρ2, F2, hv2, hc2, hk2⟩ := ih (collapseLayered C ρ1 T) out hgesch hdK ρ1 F1
      (6 * K * k * X) (2 * (4 * k * k + 2) * X) hk'1 hX'1 hE hgatK hnK
    refine ⟨ρ2, F2, hv1.trans hv2, hc2, ?_⟩
    intro α α' h1 h2
    change C.eval α out = C.eval α' out
    rw [← eval_collapseLayered hT' (hv2.agreesOff h1) out ho,
        ← eval_collapseLayered hT' (hv2.agreesOff h2) out ho]
    exact hk2 α α' h1 h2

/-- **Corollary 4**, recursion form. -/
theorem le_layerIter_of_parity (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d) (hC : C.IsLayered) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerIter K (d - 1) (K, 1)).2 := by
  rw [wires_eq_add] at hw
  obtain ⟨ρ', F', -, hc, hkk⟩ := exists_constOn_output_of_isLayered K hK (d - 1) C out hC
    (by have := hd out; omega) (fun _ => false) univ K 1 hK le_rfl
    (by rw [card_univ, Fintype.card_fin]; omega) (by omega)
    (by rw [card_univ, Fintype.card_fin]; omega)
  rcases F'.eq_empty_or_nonempty with he | hne
  · rw [he] at hc; simpa using hc
  · exfalso
    apply not_constOn_parity ρ' hne
    intro α α' h1 h2
    rw [← hpar, ← hpar]; exact hkk α α' h1 h2

end LeveledCircuit

/-! ### Estimating the recursion -/

/-- The pairs `(k, X)` met by the recursion of Theorem 3 from `(K, 1)`. -/
def layerSeq (K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (K, 1)
  | i + 1 => layerStep K (layerSeq K i)

/-- Iterating from a member of `layerSeq` moves along `layerSeq`. -/
theorem layerIter_layerSeq (K : ℕ) : ∀ i j, layerIter K i (layerSeq K j) = layerSeq K (i + j)
  | 0, j => by simp [layerIter]
  | i + 1, j => by
    change layerIter K i (layerSeq K (j + 1)) = layerSeq K (i + 1 + j)
    rw [layerIter_layerSeq K i (j + 1)]
    congr 1; omega

/-- The exponents `(a, b)` with `k ≤ c K^a` and `X ≤ c' K^b` along `layerSeq`. -/
def layerExp : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 => ((layerExp i).1 + (layerExp i).2 + 1, 2 * (layerExp i).1 + (layerExp i).2)

/-- The constants `(c, c')` with `k ≤ c K^a` and `X ≤ c' K^b` along `layerSeq`. -/
def layerConst : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | i + 1 =>
    (6 * (layerConst i).1 * (layerConst i).2,
      12 * (layerConst i).1 * (layerConst i).1 * (layerConst i).2)

/-- The constants of `layerConst` are positive. -/
theorem one_le_layerConst : ∀ i, 1 ≤ (layerConst i).1 ∧ 1 ≤ (layerConst i).2
  | 0 => by simp [layerConst]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := one_le_layerConst i
    exact ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h1) h2⟩

/-- The exponents `ν₀ = ν₁ = 1` and `ν (i + 2) = 2 ν (i + 1) + ν i`, so `ν` runs through
`1, 1, 3, 7, 17, 41, …` and grows like `(1 + √2)^d`. -/
def depthExponent : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i + 2 => 2 * depthExponent (i + 1) + depthExponent i

/-- The exponents of `layerExp` in terms of `depthExponent`. -/
theorem layerExp_spec : ∀ i, (layerExp i).2 + 1 = depthExponent (i + 1) ∧
    2 * (layerExp i).1 = depthExponent (i + 1) + depthExponent i
  | 0 => by simp [layerExp, depthExponent]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := layerExp_spec i
    change 2 * (layerExp i).1 + (layerExp i).2 + 1 = 2 * depthExponent (i + 1) + depthExponent i ∧
      2 * ((layerExp i).1 + (layerExp i).2 + 1) =
        (2 * depthExponent (i + 1) + depthExponent i) + depthExponent (i + 1)
    constructor <;> omega

/-- The bounds on the pairs of `layerSeq`. -/
private structure LayerSeqBound (K i : ℕ) : Prop where
  one_le_fst : 1 ≤ (layerSeq K i).1
  one_le_snd : 1 ≤ (layerSeq K i).2
  fst_le : (layerSeq K i).1 ≤ (layerConst i).1 * K ^ (layerExp i).1
  snd_le : (layerSeq K i).2 ≤ (layerConst i).2 * K ^ (layerExp i).2

private theorem layerSeqBound (K : ℕ) (hK : 1 ≤ K) : ∀ i, LayerSeqBound K i
  | 0 => ⟨hK, le_rfl, by simp [layerSeq, layerConst, layerExp],
      by simp [layerSeq, layerConst, layerExp]⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := layerSeqBound K hK i
    set k := (layerSeq K i).1
    set X := (layerSeq K i).2
    set c := (layerConst i).1
    set c' := (layerConst i).2
    set a := (layerExp i).1
    set b := (layerExp i).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 ≤ 6 * K * k * X
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hK) h1) h2
    · change 1 ≤ 2 * (4 * k * k + 2) * X
      exact Nat.mul_pos (by positivity) h2
    · change 6 * K * k * X ≤ (6 * c * c') * K ^ (a + b + 1)
      calc 6 * K * k * X ≤ 6 * K * (c * K ^ a) * (c' * K ^ b) := by gcongr
        _ = (6 * c * c') * K ^ (a + b + 1) := by ring
    · change 2 * (4 * k * k + 2) * X ≤ (12 * c * c * c') * K ^ (2 * a + b)
      have hc : 2 * (4 * k * k + 2) ≤ 12 * k * k := by nlinarith
      calc 2 * (4 * k * k + 2) * X ≤ 12 * k * k * X := Nat.mul_le_mul_right _ hc
        _ ≤ 12 * (c * K ^ a) * (c * K ^ a) * (c' * K ^ b) := by gcongr
        _ = _ := by ring

/-- **Corollary 4** [Impagliazzo, Paturi and Saks, Corollary 4]: a layered threshold circuit of
depth `d ≥ 1` with at most `n K` wires (`K ≥ 1`) computing parity has
`n ≤ c_d · K^(ν_d - 1)`, so it needs at least `n (n / c_d)^(1 / (ν_d - 1))` wires. -/
theorem parity_wire_bound_of_isLayered (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd1 : 1 ≤ d) (hd : ∀ j, C.level j ≤ d) (hC : C.IsLayered) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerConst (d - 1)).2 * K ^ (depthExponent d - 1) := by
  have h := LeveledCircuit.le_layerIter_of_parity C out d hd hC K hK hw hpar
  have he : layerIter K (d - 1) (K, 1) = layerSeq K (d - 1) := by
    simpa [layerSeq] using layerIter_layerSeq K (d - 1) 0
  rw [he] at h
  obtain ⟨hnu, -⟩ := layerExp_spec (d - 1)
  rw [show d - 1 + 1 = d by omega] at hnu
  rw [show depthExponent d - 1 = (layerExp (d - 1)).2 by omega]
  exact h.trans (layerSeqBound K hK (d - 1)).snd_le

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
