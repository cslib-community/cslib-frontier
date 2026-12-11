/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Circuit.Fusion.SparseNegationFusion

/-!
# Regression Tests for `SparseNegationFusion`

Verifies:
1. Concrete `t = 1` and `t = 2` De Morgan circuit witnesses for
   `Cslib.Circuits.Fusion.exists_monotone_boundary_cover_of_notCount`, exercising both comparable
   rises and comparable drops (with `s.val < 2 ^ t - 1`) as well as nonincreasing `binaryCost` and
   `depth` even in the presence of a deeper unused `NOT` gate.
2. Concrete `w = 1` (genuinely reading a negated input) and `w = 0` witnesses for
   `Cslib.Circuits.Fusion.sparseNegSources` and
   `Cslib.Circuits.Fusion.sparseNeg_pairCover_and_kwDepth_le`, confirming the tightened `2 ^ w * A`
   and `w + c.depth` bounds.
3. Binder-free inhabited asymptotic witnesses at `n = 2 ^ 40`, `k = 2 ^ 20 + 1` exercising
   `Cslib.Circuits.Fusion.two_pow_lt_size_sparseNeg_clique_separates` both on monotone
   `clique (2 ^ 40) (2 ^ 20 + 1)` with `w = 256` distinct negated edges and on a strictly
   non-monotone `(k, k - 1)`-clique separator (`¬ Monotone f`).
4. Zero transitive `Real` and `Complex` dependencies.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Fusion.SparseNegationFusion

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Fusion

/-- Concrete `t = 1` De Morgan circuit computing `x 0 && !x 1`: decomposes into `3` monotone
circuits of binary cost `≤ 1` and depth `≤ 2`, covering the rise `![false, false] ≤ ![true, false]`
and covering the drop `![true, false] ≤ ![true, true]` at the unique drop slot `s.val = 0 < 1`. -/
example :
    ∃ c : Circuit Boolean.signature 2 1,
      c.program.cost Boolean.notCost = 1 ∧
      c.program.cost Boolean.binaryCost = 1 ∧
      c.depth = 2 ∧
      ∃ M : Fin (2 ^ (c.program.cost Boolean.notCost + 1) - 1) → Circuit Monotone.signature 2 1,
        (∀ s, (M s).program.cost Monotone.binaryCost ≤ 1 ∧ (M s).depth ≤ 2) ∧
        (∃ s, (M s).eval Monotone.interpretation ![true, false] 0 = true ∧
          (M s).eval Monotone.interpretation ![false, false] 0 = false) ∧
        (∃ s, s.val = 0 ∧
          (M s).eval Monotone.interpretation ![true, true] 0 = true ∧
          (M s).eval Monotone.interpretation ![true, false] 0 = false) := by
  let p₁ : Program Boolean.signature 2 1 :=
    (Program.empty (σ := Boolean.signature)).gate ⟨.not, ![.input 1]⟩
  let p₂ : Program Boolean.signature 2 2 :=
    p₁.gate ⟨.and, ![.input 0, .gate 0]⟩
  let c : Circuit Boolean.signature 2 1 := ⟨p₂, fun _ => .gate 1⟩
  have hnot : c.program.cost Boolean.notCost = 1 := rfl
  have hbin : c.program.cost Boolean.binaryCost = 1 := rfl
  have hdep : c.depth = 2 := by decide
  obtain ⟨M, hcost, hrise, hdrop⟩ := exists_monotone_boundary_cover_of_notCount c
  have hyx₁ : (![false, false] : BitString 2) ≤ ![true, false] := fun i => by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => exact Bool.le_of_lt_or_eq (by simp)
    | ⟨_ + 2, hlt⟩ => omega
  have hyx₂ : (![true, false] : BitString 2) ≤ ![true, true] := fun i => by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => exact Bool.le_of_lt_or_eq (by simp)
    | ⟨_ + 2, hlt⟩ => omega
  obtain ⟨sr, hsr⟩ := hrise ![true, false] ![false, false] hyx₁ rfl rfl
  obtain ⟨sd, hsd_lt, hsdx, hsdy⟩ := hdrop ![true, true] ![true, false] hyx₂ rfl rfl
  have hbound : 2 ^ c.program.cost Boolean.notCost - 1 = 1 := by rw [hnot]; rfl
  have hsd0 : sd.val = 0 := by omega
  refine ⟨c, hnot, hbin, hdep, M, fun s => ?_, ⟨sr, hsr⟩, ⟨sd, hsd0, hsdx, hsdy⟩⟩
  exact ⟨(hcost s).1.trans_eq hbin, (hcost s).2.trans_eq hdep⟩

/-- Concrete `t = 2` witness whose second `NOT` gate sits on a dead depth-`3` chain while
`c.depth = 1`, verifying that all `7` monotone cover circuits still satisfy `depth ≤ 1`. -/
example :
    ∃ c : Circuit Boolean.signature 1 1,
      c.program.cost Boolean.notCost = 2 ∧
      c.depth = 1 ∧
      ∃ M : Fin (2 ^ (c.program.cost Boolean.notCost + 1) - 1) → Circuit Monotone.signature 1 1,
        (∀ s, (M s).depth ≤ 1) ∧
        (∃ s, s.val < 3 ∧
          (M s).eval Monotone.interpretation ![true] 0 = true ∧
          (M s).eval Monotone.interpretation ![false] 0 = false) := by
  let p₁ : Program Boolean.signature 1 1 :=
    (Program.empty (σ := Boolean.signature)).gate ⟨.not, ![.input 0]⟩
  let p₂ : Program Boolean.signature 1 2 :=
    p₁.gate ⟨.and, ![.gate 0, .input 0]⟩
  let p₃ : Program Boolean.signature 1 3 :=
    p₂.gate ⟨.not, ![.gate 1]⟩
  let c : Circuit Boolean.signature 1 1 := ⟨p₃, fun _ => .gate 0⟩
  have hnot : c.program.cost Boolean.notCost = 2 := rfl
  have hdep : c.depth = 1 := by decide
  obtain ⟨M, hcost, -, hdrop⟩ := exists_monotone_boundary_cover_of_notCount c
  have hyx : (![false] : BitString 1) ≤ ![true] := fun i => by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    decide
  obtain ⟨sd, hsd_lt, hsdx, hsdy⟩ := hdrop ![true] ![false] hyx rfl rfl
  have hbound : 2 ^ c.program.cost Boolean.notCost - 1 = 3 := by rw [hnot]; rfl
  exact ⟨c, hnot, hdep, M, fun s => (hcost s).2.trans_eq hdep, ⟨sd, by omega, hsdx, hsdy⟩⟩

/-- Concrete `w = 1` witness for `sparseNegSources` and `sparseNeg_pairCover_and_kwDepth_le`:
`c(x₀, x₁, !x₀) = x₀ || (!x₀ && x₁)` genuinely consumes the negated input `!x₀` to compute the
monotone disjunction `x₀ || x₁` with `A = 1` and `depth = 2`, compiling to a purely monotone
circuit and pair cover of cost `≤ 2` (`2 ^ 1 * 1`) and monotone formula depth `≤ 3` (`1 + 2`). -/
example :
    sparseNegSources (![0] : Fin 1 → Fin 2) ![false, true] 2 = true ∧
    (∃ M : Circuit Monotone.signature 2 1,
      M.Computes Monotone.interpretation (fun x : BitString 2 => fun _ => x 0 || x 1) ∧
        M.program.cost Monotone.andCost ≤ 2) ∧
    pairCoverComplexity {x : BitString 2 | (x 0 || x 1) = true} (fun i => {x | x i = true}) ≤ 2 ∧
    Monotone.eformulaDepth (fun x : BitString 2 => x 0 || x 1) ≤ 3 := by
  let f : BooleanFunction 2 := fun x => x 0 || x 1
  have hf : Monotone f := fun x y hxy => by
    have h0 := hxy 0
    have h1 := hxy 1
    revert h0 h1
    dsimp only [f]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
  let p₁ : Program Monotone.signature 3 1 :=
    (Program.empty (σ := Monotone.signature)).gate ⟨.and, ![.input 2, .input 1]⟩
  let p₂ : Program Monotone.signature 3 2 :=
    p₁.gate ⟨.or, ![.input 0, .gate 0]⟩
  let c : Circuit Monotone.signature (2 + 1) 1 := ⟨p₂, fun _ => .gate 1⟩
  have hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources ![0]) := by
    intro x
    funext o
    have ho : o = 0 := Fin.ext (Nat.lt_one_iff.mp o.isLt)
    subst ho
    have hev : c.eval Monotone.interpretation (sparseNegSources ![0] x) 0 =
        (x 0 || (!x 0 && x 1)) := rfl
    rw [hev]
    dsimp only [f]
    cases x 0 <;> cases x 1 <;> rfl
  have hcost : c.program.cost Monotone.andCost = 1 := rfl
  have hdep : c.depth = 2 := by decide
  obtain ⟨hM, hpc, hkw⟩ := sparseNeg_pairCover_and_kwDepth_le ![0] hf c hc
  have hkw2 := hkw inferInstance
  rw [hcost] at hM hpc
  rw [hdep] at hkw2
  exact ⟨rfl, hM, hpc, hkw2⟩

/-- Concrete `w = 0` branch of `sparseNeg_pairCover_and_kwDepth_le` on `x 0 && x 1`, recovering the
exact `Monotone.eformulaDepth ≤ 1` (`0 + 1`) bound. -/
example : Monotone.eformulaDepth (fun x : BitString 2 => x 0 && x 1) ≤ 1 := by
  let f : BooleanFunction 2 := fun x => x 0 && x 1
  have hf : Monotone f := fun x y hxy => by
    have h0 := hxy 0
    have h1 := hxy 1
    revert h0 h1
    dsimp only [f]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
  let c : Circuit Monotone.signature (2 + 0) 1 :=
    ⟨(Program.empty (σ := Monotone.signature)).gate ⟨.and, ![.input 0, .input 1]⟩,
      fun _ => .gate 0⟩
  have hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x)
      (sparseNegSources Fin.elim0) := by
    intro x
    funext o
    have ho : o = 0 := Fin.ext (Nat.lt_one_iff.mp o.isLt)
    subst ho
    rfl
  have hdep : c.depth = 1 := by decide
  have hkw := (sparseNeg_pairCover_and_kwDepth_le Fin.elim0 hf c hc).2.2 inferInstance
  simpa only [Nat.zero_add, hdep, Nat.cast_one] using hkw

/-- Binder-free inhabited asymptotic witness at `n = 2 ^ 40`, `k = 2 ^ 20 + 1`, `w = 256` with
`256` distinct negated edge variables, exercising `two_pow_lt_size_sparseNeg_clique_separates`
to certify `2 ^ 255 < c.size` on `clique (2 ^ 40) (2 ^ 20 + 1)`. -/
example :
    ∃ (negVar : Fin 256 → Fin (edgeCount (2 ^ 40)))
      (c : Circuit Monotone.signature (edgeCount (2 ^ 40) + 256) 1),
      Function.Injective negVar ∧
      c.ComputesFrom Monotone.interpretation
        (fun x _ => clique (2 ^ 40) (2 ^ 20 + 1) x) (sparseNegSources negVar) ∧
      2 ^ 255 < c.size := by
  have hpow9 : 2 ^ 9 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by decide)
  have hedge : 256 ≤ edgeCount (2 ^ 40) := by
    rw [edgeCount_eq_choose, Nat.choose_two_right]
    have h40 : 256 * 2 ≤ 2 ^ 40 := by omega
    have h39 : 1 ≤ 2 ^ 40 - 1 := by omega
    have hmul : 256 * 2 ≤ 2 ^ 40 * (2 ^ 40 - 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul h40 h39
    omega
  let negVar : Fin 256 → Fin (edgeCount (2 ^ 40)) := Fin.castLE hedge
  have hinj : Function.Injective negVar := Fin.castLE_injective hedge
  have hexC : ∀ (n k : ℕ) (nv : Fin 256 → Fin (edgeCount n)),
      ∃ c : Circuit Monotone.signature (edgeCount n + 256) 1,
        c.ComputesFrom Monotone.interpretation (fun x _ => clique n k x) (sparseNegSources nv) := by
    intro n k nv
    obtain ⟨F, hF⟩ := Monotone.exists_computes_of_monotone fun _ _ h => clique_le_clique h
    refine ⟨F.toCircuit.comp (Circuit.wiring Monotone.signature (Fin.castAdd 256)), fun x => ?_⟩
    rw [Circuit.eval_comp, Circuit.eval_wiring]
    have hproj : sparseNegSources nv x ∘ Fin.castAdd 256 = x := funext fun i => by
      simp only [Function.comp_apply, sparseNegSources, Fin.val_castAdd, i.isLt, ↓reduceDIte]
    rw [hproj]
    exact hF.toCircuit x
  obtain ⟨c, hc⟩ := hexC (2 ^ 40) (2 ^ 20 + 1) negVar
  have hsqrt1 : (2 ^ 40 : ℕ).sqrt = 2 ^ 20 := by
    have h40 : (2 ^ 40 : ℕ) = 2 ^ 20 * 2 ^ 20 := (pow_add 2 20 20).symm
    rw [h40, Nat.sqrt_eq]
  have hsqrt2 : (2 ^ 40 : ℕ).sqrt.sqrt = 2 ^ 10 := by
    have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := (pow_add 2 10 10).symm
    rw [hsqrt1, h20, Nat.sqrt_eq]
  have hk_lt : 2 ^ 20 + 1 - 1 < 2 ^ 20 + 1 := by omega
  have hlb := two_pow_lt_size_sparseNeg_clique_separates
    (n := 2 ^ 40) (k := 2 ^ 20 + 1) (w := 256)
    le_rfl (by omega) (by omega) (by omega)
    (Clique.separates_clique hk_lt) negVar c hc
  rw [hsqrt2] at hlb
  have hexp : (2 ^ 10 : ℕ) / 4 - 1 = 255 := by decide
  rw [hexp] at hlb
  exact ⟨negVar, c, hinj, hc, hlb⟩

/-- Graph joining `C₅` on vertices `0..4` to `K_{k - 3}` on vertices `5..k+1`. -/
private def c5CoreGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      (((5 ≤ u.val ∧ u.val < k + 2) ∧ (5 ≤ v.val ∧ v.val < k + 2)) ∨
        ((5 ≤ u.val ∧ u.val < k + 2) ∧ v.val < 5) ∨
        (u.val < 5 ∧ (5 ≤ v.val ∧ v.val < k + 2)) ∨
        (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)))
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.elim (fun h1 => Or.inl ⟨h1.2, h1.1⟩) fun h2 =>
      h2.elim (fun h1 => Or.inr (Or.inr (Or.inl ⟨h1.2, h1.1⟩))) fun h3 =>
        h3.elim (fun h1 => Or.inr (Or.inl ⟨h1.2, h1.1⟩)) fun h1 =>
          Or.inr (Or.inr (Or.inr ⟨h1.2.1, h1.1, h1.2.2.symm⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem card_c5CoreSet {n k : ℕ} (hk4 : 4 ≤ k) (hkn : k + 4 ≤ n) :
    (Finset.univ.filter fun u : Fin n => 5 ≤ u.val ∧ u.val < k + 2).card = k - 3 := by
  have hexp : (Finset.univ.filter fun u : Fin n => 5 ≤ u.val ∧ u.val < k + 2) =
      (Finset.range (k - 3)).attach.image
        (fun i => (⟨i.val + 5, by have := Finset.mem_range.mp i.property; omega⟩ : Fin n)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hu => ⟨u.val - 5, by omega, Fin.ext (by dsimp only; omega)⟩,
      fun ⟨i, hi, h⟩ => by subst h; dsimp only; omega⟩
  rw [hexp, Finset.card_image_of_injective _ fun a b h =>
    Subtype.ext (by have hv : a.val + 5 = b.val + 5 := Fin.val_eq_of_eq h; omega),
    Finset.card_attach, Finset.card_range]

private theorem not_colorable_c5CoreGraph {n k : ℕ} (hk4 : 4 ≤ k) (hkn : k + 4 ≤ n) :
    ¬ (c5CoreGraph n k).Colorable (k - 1) := by
  rintro ⟨col⟩
  let coreSet : Finset (Fin n) := Finset.univ.filter fun u => 5 ≤ u.val ∧ u.val < k + 2
  have hcore_inj : Set.InjOn col coreSet := fun u hu v hv heq => by
    by_contra hne
    exact col.valid (G := c5CoreGraph n k)
      ⟨hne, Or.inl ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩⟩ heq
  let remCols : Finset (Fin (k - 1)) := Finset.univ \ coreSet.image col
  have hrem_card : remCols.card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hcore_inj, card_c5CoreSet hk4 hkn]
    omega
  let v5 (i : Fin 5) : Fin n := ⟨i.val, by omega⟩
  have hv5_mem (i : Fin 5) : col (v5 i) ∈ remCols := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    have hu' := (Finset.mem_filter.mp hu).2
    have hne : u ≠ v5 i := fun h => by have hv : u.val = i.val := Fin.val_eq_of_eq h; omega
    exact col.valid (G := c5CoreGraph n k) ⟨hne, Or.inr (Or.inl ⟨hu', i.isLt⟩)⟩ heq
  have hv5_ne (i : Fin 5) :
      col (v5 i) ≠ col (v5 ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) :=
    col.valid (G := c5CoreGraph n k) ⟨fun h => by
      have hv : i.val = (i.val + 1) % 5 := Fin.val_eq_of_eq h
      have := i.isLt
      omega, Or.inr (Or.inr (Or.inr ⟨i.isLt, Nat.mod_lt _ (by decide), Or.inl rfl⟩))⟩
  have hpair {a b c : Fin (k - 1)} (ha : a ∈ remCols) (hb : b ∈ remCols) (hc : c ∈ remCols)
      (hab : a ≠ b) : c = a ∨ c = b := by
    by_contra hno
    have h3 : ({a, b, c} : Finset (Fin (k - 1))) ⊆ remCols := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset (Fin (k - 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm (not_or.mp hno).1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm (not_or.mp hno).2]), Finset.card_singleton]
    have := Finset.card_le_card h3
    omega
  have h01 := hv5_ne 0
  have hc2 : col (v5 2) = col (v5 0) :=
    (hpair (hv5_mem 0) (hv5_mem 1) (hv5_mem 2) h01).resolve_right (hv5_ne 1).symm
  have hc3 : col (v5 3) = col (v5 1) :=
    (hpair (hv5_mem 0) (hv5_mem 1) (hv5_mem 3) h01).resolve_left (hc2 ▸ (hv5_ne 2).symm)
  exact (hpair (hv5_mem 0) (hv5_mem 1) (hv5_mem 4) h01).elim
    (fun h => hv5_ne 4 h) (fun h => hv5_ne 3 (hc3.trans h.symm))

private theorem clique_c5CoreGraph_add_star_false {n k : ℕ} (hk4 : 4 ≤ k) (hkn : k + 4 ≤ n) :
    let uStar : Fin n := ⟨k + 2, by omega⟩
    let vStar : Fin n := ⟨k + 3, by omega⟩
    let eStar : Fin (edgeCount n) :=
      edgeEquiv n (edge (fun h : uStar = vStar => by
        have hv : k + 2 = k + 3 := Fin.val_eq_of_eq h
        omega))
    clique n k (Function.update (ofGraph (c5CoreGraph n k)) eStar true) = false := by
  intro uStar vStar eStar
  have huvStar : uStar ≠ vStar := fun h => by
    have hv : k + 2 = k + 3 := Fin.val_eq_of_eq h
    omega
  rw [Bool.eq_false_iff]
  intro hcl
  obtain ⟨s, hs, hcard⟩ := clique_eq_true_iff.mp hcl
  have hadj1 {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
      (c5CoreGraph n k).Adj u v ∨ (u = uStar ∧ v = vStar) ∨ (u = vStar ∧ v = uStar) := by
    have hx1 := (graph_adj huv).mp (hs hu hv huv)
    by_cases he : edgeEquiv n (edge huv) = eStar
    · have hsym : s(u, v) = s(uStar, vStar) := congrArg Subtype.val ((edgeEquiv n).injective he)
      have hu_mem : u ∈ s(uStar, vStar) := hsym ▸ Sym2.mem_mk_left u v
      have hv_mem : v ∈ s(uStar, vStar) := hsym ▸ Sym2.mem_mk_right u v
      rcases Sym2.mem_iff.mp hu_mem with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl huv
    · simp only [Function.update_of_ne he] at hx1
      have hg0 : (BitString.Graph.graph (ofGraph (c5CoreGraph n k))).Adj u v :=
        (graph_adj huv).mpr hx1
      rw [graph_ofGraph] at hg0
      exact Or.inl hg0
  by_cases hst : uStar ∈ s ∨ vStar ∈ s
  · have hsub : s ⊆ {uStar, vStar} := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnw
      rcases hst with hus | hvs
      · rcases hadj1 hw hus (fun h => hnw (Or.inl h)) with h0 | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have : uStar.val = k + 2 := rfl; simp only [c5CoreGraph, this] at h0; omega
        · exact hnw (Or.inl rfl)
        · exact hnw (Or.inr rfl)
      · rcases hadj1 hw hvs (fun h => hnw (Or.inr h)) with h0 | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have : vStar.val = k + 3 := rfl; simp only [c5CoreGraph, this] at h0; omega
        · exact hnw (Or.inl rfl)
        · exact hnw (Or.inr rfl)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · let coreSet : Finset (Fin n) := Finset.univ.filter fun u => 5 ≤ u.val ∧ u.val < k + 2
    have hs_sub : s ⊆ (s.filter fun u => u.val < 5) ∪ coreSet := fun u hu => by
      obtain ⟨v, hv, huv⟩ := s.exists_mem_ne (by omega) u
      rcases hadj1 hu hv huv.symm with h0 | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        dsimp only [c5CoreGraph] at h0
        by_cases h5 : u.val < 5
        · exact Or.inl ⟨hu, h5⟩
        · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
      · exact absurd (Or.inl hu) hst
      · exact absurd (Or.inr hu) hst
    have hc5_le : (s.filter fun u => u.val < 5).card ≤ 2 := by
      by_contra hgt
      obtain ⟨t, ht, ht3⟩ :=
        Finset.exists_subset_card_eq (by omega : 3 ≤ (s.filter fun u => u.val < 5).card)
      obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp ht3
      obtain ⟨has, ha5⟩ := Finset.mem_filter.mp (ht (Finset.mem_insert_self a _))
      obtain ⟨hbs, hb5⟩ := Finset.mem_filter.mp
        (ht (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
      obtain ⟨hds, hd5⟩ := Finset.mem_filter.mp
        (ht (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))))
      have hc5 {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) (hu5 : u.val < 5) (hv5 : v.val < 5)
          (huv : u ≠ v) : (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val := by
        rcases hadj1 hu hv huv with h0 | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [c5CoreGraph] at h0
          rcases h0.2 with h1 | h1 | h1 | h1 <;> [omega; omega; omega; exact h1.2.2]
        · exact absurd (Or.inl hu) hst
        · exact absurd (Or.inr hu) hst
      have h1 := hc5 has hbs ha5 hb5 hab
      have h2 := hc5 has hds ha5 hd5 had
      have h3 := hc5 hbs hds hb5 hd5 hbd
      have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hne2 : a.val ≠ d.val := fun h => had (Fin.ext h)
      have hne3 : b.val ≠ d.val := fun h => hbd (Fin.ext h)
      omega
    have htot := (Finset.card_le_card hs_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hc5_le (card_c5CoreSet hk4 hkn).le))
    omega

private theorem exists_nonMonotone_clique_sep (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k + 4 ≤ n) :
    ∃ (f : BooleanFunction (edgeCount n)) (nv : Fin 1 → Fin (edgeCount n))
      (c : Circuit Monotone.signature (edgeCount n + 1) 1),
      ¬ Monotone f ∧ Clique.Separates k (k - 1) f ∧
      c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources nv) := by
  let x₀ : BitString (edgeCount n) := ofGraph (c5CoreGraph n k)
  let uStar : Fin n := ⟨k + 2, by omega⟩
  let vStar : Fin n := ⟨k + 3, by omega⟩
  have huvStar : uStar ≠ vStar := fun h => by
    have hv : k + 2 = k + 3 := Fin.val_eq_of_eq h
    omega
  let eStar : Fin (edgeCount n) := edgeEquiv n (edge huvStar)
  have hx₀_star : x₀ eStar = false := by
    rw [Bool.eq_false_iff]
    intro hx
    have h : (c5CoreGraph n k).Adj uStar vStar :=
      graph_ofGraph (c5CoreGraph n k) ▸ (graph_adj huvStar).mpr hx
    have hu : uStar.val = k + 2 := rfl
    have hv : vStar.val = k + 3 := rfl
    simp only [c5CoreGraph, hu, hv] at h
    omega
  let x₁ : BitString (edgeCount n) := Function.update x₀ eStar true
  let up₀ : BooleanFunction (edgeCount n) := fun x => decide (x₀ ≤ x)
  let f : BooleanFunction (edgeCount n) := fun x => clique n k x || (up₀ x && !x eStar)
  have hnot_mono : ¬ Monotone f := fun hm => by
    have hx01 : x₀ ≤ x₁ := fun i => by
      by_cases hi : i = eStar
      · subst hi; simp [x₁]
      · simp [x₁, hi]
    have hf0 : f x₀ = true := by simp [f, up₀, hx₀_star]
    have hcl1 : clique n k x₁ = false := clique_c5CoreGraph_add_star_false hk4 hkn
    have hf1 : f x₁ = false := by simp [f, x₁, hcl1]
    have hle := hm hx01
    rw [hf0, hf1] at hle
    exact absurd hle (by decide)
  have hf_sep : Clique.Separates k (k - 1) f := by
    refine ⟨fun x hx => by simp [f, hx], fun x hcol => ?_⟩
    have hcl_f : clique n k x = false := (Clique.separates_clique (by omega)).2 x hcol
    have hup_f : up₀ x = false := by
      rw [Bool.eq_false_iff]
      intro hup
      have hgle : c5CoreGraph n k ≤ BitString.Graph.graph x := by
        rw [← graph_ofGraph (c5CoreGraph n k)]
        exact graph_mono fun i hi => Bool.eq_true_of_true_le (hi ▸ of_decide_eq_true hup i)
      exact not_colorable_c5CoreGraph hk4 hkn
        (let ⟨col⟩ := hcol; ⟨SimpleGraph.Coloring.mk col fun h => col.valid (hgle h)⟩)
    simp [f, hcl_f, hup_f]
  let gMono : BooleanFunction (edgeCount n + 1) := fun z =>
    clique n k (z ∘ Fin.castAdd 1) ||
      (up₀ (z ∘ Fin.castAdd 1) && z (Fin.last (edgeCount n)))
  have hgMono : Monotone gMono := fun a b hab => by
    have hcl := clique_le_clique (n := n) (k := k) fun i => hab (Fin.castAdd 1 i)
    have hup : up₀ (a ∘ Fin.castAdd 1) ≤ up₀ (b ∘ Fin.castAdd 1) :=
      Bool.le_iff_imp.mpr fun ha =>
        decide_eq_true fun i => (of_decide_eq_true ha i).trans (hab (Fin.castAdd 1 i))
    have hz := hab (Fin.last (edgeCount n))
    exact Bool.le_iff_imp.mpr fun ha => by
      rw [Bool.or_eq_true] at ha ⊢
      rcases ha with h1 | h2
      · exact Or.inl (Bool.eq_true_of_true_le (h1 ▸ hcl))
      · rw [Bool.and_eq_true] at h2
        refine Or.inr ?_
        rw [Bool.and_eq_true]
        exact ⟨Bool.eq_true_of_true_le (h2.1 ▸ hup), Bool.eq_true_of_true_le (h2.2 ▸ hz)⟩
  obtain ⟨F, hF⟩ := Monotone.exists_computes_of_monotone hgMono
  refine ⟨f, ![eStar], F.toCircuit, hnot_mono, hf_sep, fun x => funext fun o => ?_⟩
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  have hproj : sparseNegSources ![eStar] x ∘ Fin.castAdd 1 = x := funext fun i => by
    simp only [Function.comp_apply, sparseNegSources, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  have hlast : sparseNegSources ![eStar] x (Fin.last (edgeCount n)) = !x eStar := by
    simp only [sparseNegSources, Fin.val_last, lt_irrefl, ↓reduceDIte, Nat.sub_self]
    rfl
  have hev : F.toCircuit.eval Monotone.interpretation (sparseNegSources ![eStar] x) 0 =
      gMono (sparseNegSources ![eStar] x) := congrFun (hF.toCircuit _) 0
  rw [hev]
  dsimp only [gMono, f]
  rw [hproj, hlast]

/-- Strictly non-monotone `(k, k - 1)`-clique separator witness at `n = 2 ^ 40`, `k = 2 ^ 20 + 1`,
`w = 1` (joining `C₅` to `K_{k - 3}` gated by a disjoint negated edge `!x e*`), confirming
`two_pow_lt_size_sparseNeg_clique_separates` applies without `Monotone f`. -/
example :
    ∃ (f : BooleanFunction (edgeCount (2 ^ 40)))
      (negVar : Fin 1 → Fin (edgeCount (2 ^ 40)))
      (c : Circuit Monotone.signature (edgeCount (2 ^ 40) + 1) 1),
      ¬ Monotone f ∧
      Clique.Separates (2 ^ 20 + 1) (2 ^ 20 + 1 - 1) f ∧
      c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar) ∧
      2 ^ 255 < c.size := by
  have hpow4 : 2 ^ 4 ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by decide)
  have hpow21 : 2 ^ 21 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by decide)
  have h21 : 2 ^ 21 = 2 * 2 ^ 20 := pow_succ' 2 20
  obtain ⟨f, negVar, c, hnm, hf, hc⟩ :=
    exists_nonMonotone_clique_sep (2 ^ 40) (2 ^ 20 + 1) (by omega) (by omega)
  have hsqrt1 : (2 ^ 40 : ℕ).sqrt = 2 ^ 20 := by
    have h40 : (2 ^ 40 : ℕ) = 2 ^ 20 * 2 ^ 20 := (pow_add 2 20 20).symm
    rw [h40, Nat.sqrt_eq]
  have hsqrt2 : (2 ^ 40 : ℕ).sqrt.sqrt = 2 ^ 10 := by
    have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := (pow_add 2 10 10).symm
    rw [hsqrt1, h20, Nat.sqrt_eq]
  have hlb := two_pow_lt_size_sparseNeg_clique_separates
    (n := 2 ^ 40) (k := 2 ^ 20 + 1) (w := 1)
    le_rfl (by omega) (by omega) (by omega) hf negVar c hc
  rw [hsqrt2] at hlb
  have hexp : (2 ^ 10 : ℕ) / 4 - 1 = 255 := by decide
  rw [hexp] at hlb
  exact ⟨f, negVar, c, hnm, hf, hc, hlb⟩

end CslibFrontierTests.Computability.Circuit.Fusion.SparseNegationFusion
