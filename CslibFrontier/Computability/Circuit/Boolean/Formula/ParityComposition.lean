/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional parity-block formula shrinkage composition (`f ⋄ parity k`)

This module proves unconditional De Morgan formula leaf-size and binary-gate depth lower bounds for
block composition `f ⋄ parity k` with an **arbitrary** outer Boolean function
`f : BooleanFunction m` and inner parity blocks `parity k` (`k` bits per block), breaking the
quadratic `m²` (`2 log₂ m` depth) Khrapchenko and spectral-adversary ceiling on the outer function
`f` all the way up to Shannon-maximal `formulaSize f ≈ 2 ^ m / (3 * m)` and `formulaDepth f ≈ m`.

1. **Parity-block restriction projection** (`formulaSize_le_of_parityBlock_nonempty`,
   `formulaDepth_le_of_parityBlock_nonempty`): reusing the canonical block partition
   `BitString.blockBits k j`, whenever a partial assignment `ρ` on `Fin (m * k)` leaves at least
   one free coordinate in every block, substituting a literal `± x_j` for one free bit per block
   and `false` for all other inputs embeds `f` into `(f ⋄ parity k) ∘ ρ.fill` with zero extra
   binary gates and at most one leaf per substituted variable.
2. **Pure-`ℕ` Paterson–Zwick (`Γ = 25 / 16`) parity-block composition**
   (`formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity`,
   `pz_depth_le_blockCompose_parity_two_pow`): combining `PatersonZwick`'s rational weighted-twig
   shrinkage (`exists_mem_formulaSize_sub_pow_sixteen_le`, after
   [Paterson and Zwick, Sections 2–3][PatersonZwick1993]) with the fixed-`k` block-survival union
   bound (`PartialAssignment.card_extensions_le_two_mul_card_filter_forall_nonempty`) yields
   explicit natural-number size and depth composition lower bounds with zero `o(1)` exponent loss.
3. **Håstad (`Γ = 2 - δ`) parity-block composition & Shannon-hard `WeakKRW`-form depth lower
   bound** (`formulaSize_blockCompose_parity_of_hastad`,
   `hastad_depth_blockCompose_parity_two_pow`,
   `exists_hard_function_hastad_depth_blockCompose_parity`): combining `HastadShrinkage`'s
   `expected_formulaSize_restrict_le` [Hastad1998, Theorem 7.1] with `R_p` parity-block survival,
   the universal balanced-DNF depth bound (`formulaDepth_le_add_clog`), and Shannon counting
   (`exists_hard_function_formulaSize`) establishes:
   * for every surjective `f : BooleanFunction m` (`m ≥ 2`) and every `2 * log (2 * m) ≤ 2 ^ s`,
     `D(f) / 4 + (1 - δ / 2) * D(parity (2 ^ s))`
     `≤ D(f ⋄ parity (2 ^ s)) + (2 - δ) * log₂(log(2m)) + C`;
   * for all sufficiently large `m`, an explicit Shannon-hard `f` (`2 ^ m < 3 * m * L(f)` and
     `m ≤ D(f) + ⌈log₂(3 * m)⌉`) achieving coefficient `1` on `D(f)` and `1 - δ / 2` on
     `D(parity (2 ^ s))` up to `2 * log₂ m + (2 - δ) * log₂(log(2m)) + C` slack.

**Scope note.** These results are original clean-room compositions of existing shrinkage engines
for inner `parity k` in the block-size regime `k ≥ 2 * log (2 * m)` (Håstad) / `2 * m ≤ 2 ^ r`
with `r ≤ k` (Paterson–Zwick). The full Karchmer–Raz–Wigderson conjecture (`KRWConjecture`,
`WeakKRWConjecture`) for arbitrary inner functions `g` or `o(1)` slack remains open.

## Main results

* `Cslib.Circuits.Boolean.formulaSize_le_of_parityBlock_nonempty`,
  `Cslib.Circuits.Boolean.formulaDepth_le_of_parityBlock_nonempty`: projection of `formulaSize`
  and `formulaDepth` from `(f ⋄ parity k) ∘ ρ.fill` to `f` when every `BitString.blockBits k j`
  retains a free variable.
* `Cslib.Circuits.Boolean.formulaDepth_le_add_clog`: universal balanced-DNF upper bound
  `formulaDepth f ≤ m + ⌈log₂ m⌉`.
* `Cslib.Circuits.Boolean.formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity`,
  `Cslib.Circuits.Boolean.pz_depth_le_blockCompose_parity_two_pow`: pure-`ℕ` Paterson–Zwick
  (`Γ = 25 / 16`) size and depth lower bounds for `f ⋄ parity k`.
* `Cslib.Circuits.Boolean.formulaSize_blockCompose_parity_of_hastad`: Håstad (`Γ = 2 - δ`)
  leaf-size composition lower bound for `f ⋄ parity k`.
* `Cslib.Circuits.Boolean.hastad_depth_blockCompose_parity_two_pow`: general surjective-`f`
  Håstad depth composition lower bound for `f ⋄ parity (2 ^ s)`.
* `Cslib.Circuits.Boolean.exists_hard_function_hastad_depth_blockCompose_parity`: Shannon-hard
  `WeakKRW`-form depth composition lower bound with slope `1` on `formulaDepth f` and `1 - δ / 2`
  on `formulaDepth (parity (2 ^ s))`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM J. Comput. 27(1):48–64,
  1998][Hastad1998]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under Restriction*
  ][PatersonZwick1993]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function
open scoped Cslib.Circuits

/-! ### Step 1: Parity-block restriction projection -/

private theorem blockBits_eq_image (m k : ℕ) (j : Fin m) :
    BitString.blockBits k j = univ.image fun t : Fin k => finProdFinEquiv (j, t) := by
  ext u
  simp only [BitString.mem_blockBits, mem_image, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨(finProdFinEquiv.symm u).2, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨t, rfl⟩
    simp only [Equiv.symm_apply_apply]

private theorem card_blockBits (m k : ℕ) (j : Fin m) :
    #(BitString.blockBits k j) = k := by
  rw [blockBits_eq_image,
    card_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2,
    card_univ, Fintype.card_fin]

private theorem parity_update_of_eq_false {k : ℕ} {y : BitString k} {t₀ : Fin k}
    (hy : y t₀ = false) (v : Bool) :
    parity k (update y t₀ v) = (v ^^ parity k y) := by
  rw [parity, parityOn_eq_xor_erase (mem_univ t₀) (update y t₀ v), update_self,
    parityOn_update_of_notMem (notMem_erase t₀ univ),
    parityOn_eq_xor_erase (mem_univ t₀) y, hy, Bool.false_xor]

private theorem exists_subst_computes_of_parityBlock_nonempty {m k : ℕ} {f : BooleanFunction m}
    {ρ : PartialAssignment (Fin (m * k))}
    (hfree : ∀ j : Fin m, (ρ.free ∩ BitString.blockBits k j).Nonempty) :
    ∃ σ : Fin (m * k) → Formula signature m,
      (∀ u, (σ u).leafSize ≤ 1) ∧
      (∀ u, (σ u).depthWith binaryCost = 0) ∧
      ∀ z : BitString m,
        ((f ⋄ parity k) ∘ ρ.fill) (fun u => (σ u).eval interpretation z) = f z := by
  have hpivot (j : Fin m) : ∃ t : Fin k, finProdFinEquiv (j, t) ∈ ρ.free := by
    obtain ⟨u, hu⟩ := hfree j
    obtain ⟨hu_free, hu_blk⟩ := mem_inter.1 hu
    rw [blockBits_eq_image] at hu_blk
    obtain ⟨t, -, rfl⟩ := mem_image.1 hu_blk
    exact ⟨t, hu_free⟩
  choose t_fn ht_fn using hpivot
  let y₀ : Fin m → BitString k :=
    fun j t => ρ.fill (fun _ => false) (finProdFinEquiv (j, t))
  let c : Fin m → Bool := fun j => parity k (y₀ j)
  let σ : Fin (m * k) → Formula signature m := fun u =>
    let p := finProdFinEquiv.symm u
    if p.2 = t_fn p.1 then
      if c p.1 then (Formula.input p.1).not else Formula.input p.1
    else
      Formula.const false
  refine ⟨σ, fun u => ?_, fun u => ?_, fun z => ?_⟩
  · dsimp only [σ]
    split_ifs <;> simp only [Formula.leafSize_not, Formula.leafSize_input, Formula.leafSize_const,
      le_rfl, Nat.zero_le]
  · dsimp only [σ]
    split_ifs <;> simp only [Formula.depthWith_not, Formula.depthWith_input,
      Formula.depthWith_const, binaryCost_not, binaryCost_const, add_zero]
  · rw [comp_apply, BooleanFunction.blockCompose_apply]
    congr 1 with j : 1
    have hnone : ρ (finProdFinEquiv (j, t_fn j)) = none :=
      PartialAssignment.mem_free.1 (ht_fn j)
    have hblock_eq :
        BitString.block (ρ.fill (fun u => (σ u).eval interpretation z)) j =
          update (y₀ j) (t_fn j) (z j ^^ c j) := by
      funext t
      rw [BitString.block_apply]
      have hσ_val :
          (σ (finProdFinEquiv (j, t))).eval interpretation z =
            if t = t_fn j then (z j ^^ c j) else false := by
        dsimp only [σ]
        rw [Equiv.symm_apply_apply]
        split_ifs with ht hc
        · simp only [Formula.eval_not, Formula.eval_input, hc, Bool.xor_true]
        · simp only [Formula.eval_input, hc, Bool.xor_false]
        · simp only [Formula.eval_const]
      rcases eq_or_ne t (t_fn j) with rfl | ht
      · rw [PartialAssignment.fill_of_eq_none hnone, hσ_val, ite_eq_left rfl, update_self]
      · rw [update_of_ne ht]
        cases hρ : ρ (finProdFinEquiv (j, t)) with
        | none =>
          rw [PartialAssignment.fill_of_eq_none hρ, hσ_val, ite_eq_right ht]
          exact (PartialAssignment.fill_of_eq_none hρ (fun _ => false)).symm
        | some b =>
          rw [PartialAssignment.fill_of_eq_some hρ]
          exact (PartialAssignment.fill_of_eq_some hρ (fun _ => false)).symm
    rw [hblock_eq, parity_update_of_eq_false (PartialAssignment.fill_of_eq_none hnone _),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- **Parity-block leaf-size projection**: if every `k`-bit block `BitString.blockBits k j` retains
at least one free coordinate in `ρ`, then substituting one literal per block and `false` elsewhere
reduces `(f ⋄ parity k) ∘ ρ.fill` to `f` without increasing leaf size. -/
theorem formulaSize_le_of_parityBlock_nonempty {m k : ℕ} {f : BooleanFunction m}
    {ρ : PartialAssignment (Fin (m * k))}
    (hfree : ∀ j : Fin m, (ρ.free ∩ BitString.blockBits k j).Nonempty) :
    formulaSize f ≤ formulaSize ((f ⋄ parity k) ∘ ρ.fill) := by
  obtain ⟨σ, hσ_leaf, -, hσ_eval⟩ := exists_subst_computes_of_parityBlock_nonempty hfree
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq ((f ⋄ parity k) ∘ ρ.fill)
  have hcomp : (F.bind σ).Computes interpretation f := fun z => by
    rw [Formula.eval_bind, hF]
    exact hσ_eval z
  exact (formulaSize_le hcomp).trans ((F.leafSize_bind_le hσ_leaf).trans hFL.le)

private theorem depthWith_bind_le_of_eq_zero {σ : Signature} {n k : ℕ} (cost : σ.Op → ℕ)
    (F : Formula σ n) {s : Fin n → Formula σ k} (hs : ∀ i, (s i).depthWith cost = 0) :
    (F.bind s).depthWith cost ≤ F.depthWith cost := by
  induction F with
  | input i => simp only [Formula.input_bind, Formula.depthWith_input, hs i, le_rfl]
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.depthWith_gate, Formula.depthWith_gate]
    exact Nat.add_le_add_right
      (Finset.sup_le fun j _ => (ih j).trans
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j))) _

/-- **Parity-block depth projection**: if every `k`-bit block `BitString.blockBits k j` retains at
least one free coordinate in `ρ`, then substituting one literal per block and `false` elsewhere
reduces `(f ⋄ parity k) ∘ ρ.fill` to `f` without adding binary gates. -/
theorem formulaDepth_le_of_parityBlock_nonempty {m k : ℕ} {f : BooleanFunction m}
    {ρ : PartialAssignment (Fin (m * k))}
    (hfree : ∀ j : Fin m, (ρ.free ∩ BitString.blockBits k j).Nonempty) :
    formulaDepth f ≤ formulaDepth ((f ⋄ parity k) ∘ ρ.fill) := by
  obtain ⟨σ, -, hσ_depth, hσ_eval⟩ := exists_subst_computes_of_parityBlock_nonempty hfree
  obtain ⟨F, hF, hFd⟩ := exists_computes_depthWith_eq_formulaDepth ((f ⋄ parity k) ∘ ρ.fill)
  have hcomp : (F.bind σ).Computes interpretation f := fun z => by
    rw [Formula.eval_bind, hF]
    exact hσ_eval z
  exact (formulaDepth_le hcomp).trans
    ((depthWith_bind_le_of_eq_zero binaryCost F hσ_depth).trans hFd.le)

/-- **Universal balanced-DNF depth upper bound**: every `m`-bit Boolean function has De Morgan
formula depth at most `m + ⌈log₂ m⌉`. -/
theorem formulaDepth_le_add_clog {m : ℕ} (f : BooleanFunction m) :
    formulaDepth f ≤ m + Nat.clog 2 m := by
  classical
  let S : Finset (BitString m) := univ.filter fun z => f z = true
  let term : BitString m → Formula signature m :=
    fun z => Formula.andList ((List.finRange m).map (Formula.literal z))
  let F : Formula signature m := Formula.orList (S.toList.map term)
  have hF : F.Computes interpretation f := fun x => by
    dsimp only [F, term, S]
    rw [Formula.eval_orList, Bool.eq_iff_iff, List.any_eq_true]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hxz : x = z := funext fun i => by
        rw [Formula.eval_andList, List.all_eq_true] at h
        have hi := h (Formula.literal z i) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
        simpa only [Formula.eval_literal, beq_iff_eq] using hi
      rwa [hxz]
    · intro hx
      refine ⟨term x, ⟨x, hx, rfl⟩, ?_⟩
      dsimp only [term]
      rw [Formula.eval_andList, List.all_eq_true]
      intro G hG
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hG
      simp only [Formula.eval_literal, beq_self_eq_true]
  have hterm_depth (z : BitString m) : (term z).depthWith binaryCost ≤ Nat.clog 2 m := by
    have h := Formula.depthWith_binaryCost_andList_le
      (l := (List.finRange m).map (Formula.literal z)) (d := 0) fun G hG => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hG
        simp only [Formula.depthWith_literal, le_rfl]
    simpa only [List.length_map, List.length_finRange, zero_add] using h
  have hF_depth : F.depthWith binaryCost ≤ Nat.clog 2 m + Nat.clog 2 #S := by
    have h := Formula.depthWith_binaryCost_orList_le
      (l := S.toList.map term) (d := Nat.clog 2 m) fun G hG => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hG
        exact hterm_depth z
    simpa only [List.length_map, Finset.length_toList] using h
  have hScard : #S ≤ 2 ^ m := by
    calc #S ≤ #(univ : Finset (BitString m)) := card_le_card (subset_univ _)
      _ = 2 ^ m := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hclogS : Nat.clog 2 #S ≤ m := Nat.clog_le_of_le_pow hScard
  exact (formulaDepth_le hF).trans (by omega)

/-! ### Step 2: Pure-`ℕ` Paterson–Zwick (`Γ = 25 / 16`) parity-block composition -/

private theorem one_le_formulaSize_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) : 1 ≤ formulaSize f := by
  by_contra h
  have h0 : formulaSize f = 0 := by omega
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  rw [h0] at hFL
  obtain ⟨x, hx⟩ := hf true
  obtain ⟨y, hy⟩ := hf false
  have heq := Formula.eval_eq_of_leafSize_eq_zero hFL interpretation x y
  rw [hF x, hF y, hx, hy] at heq
  exact Bool.noConfusion heq

/-- **Pure-`ℕ` Paterson–Zwick parity-block leaf-size composition (`Γ = 25 / 16`)**: for any
`m ≥ 1`, any Boolean function `f : BooleanFunction m`, and any block size `k ≥ r ≥ 1` with
`2 * m ≤ 2 ^ r`,
`(175 * L(f) - 126) ^ 16 * k ^ 25 ≤ (400 * L(f ⋄ parity k)) ^ 16 * r ^ 25`. -/
theorem formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity
    {m k r : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hmr : 2 * m ≤ 2 ^ r)
    (f : BooleanFunction m) :
    (175 * formulaSize f - 126) ^ 16 * k ^ 25 ≤
      (400 * formulaSize (f ⋄ parity k)) ^ 16 * r ^ 25 := by
  let ρ₀ : PartialAssignment (Fin (m * k)) := PartialAssignment.empty
  have hfree₀ : #ρ₀.free = m * k := by
    rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin]
  have hmr1 : 1 ≤ m * r := Nat.mul_pos hm hr1
  have hmrk : m * r ≤ #ρ₀.free := hfree₀.symm ▸ Nat.mul_le_mul_left m hrk
  have hsub (j : Fin m) : BitString.blockBits k j ⊆ ρ₀.free := by
    rw [PartialAssignment.free_empty]
    exact subset_univ _
  let A := {ρ ∈ ρ₀.extensions (m * r) | ∀ j : Fin m, (ρ.free ∩ BitString.blockBits k j).Nonempty}
  have hAcard : #(ρ₀.extensions (m * r)) ≤ 2 * #A :=
    PartialAssignment.card_extensions_le_two_mul_card_filter_forall_nonempty ρ₀ hm hfree₀ hsub
      (card_blockBits m k) hmr
  obtain ⟨ρ, hρA, hshrink⟩ :=
    exists_mem_formulaSize_sub_pow_sixteen_le (f ⋄ parity k) ρ₀ hmr1 hmrk (filter_subset _ _) hAcard
  have hproj : formulaSize f ≤ formulaSize ((f ⋄ parity k) ∘ ρ.fill) :=
    formulaSize_le_of_parityBlock_nonempty (mem_filter.1 hρA).2
  have hfe : (f ⋄ parity k) ∘ ρ₀.fill = f ⋄ parity k := funext fun x => by
    simp only [comp_apply, ρ₀, PartialAssignment.fill_empty]
  rw [hfree₀, hfe] at hshrink
  have hsub_le :
      (175 * formulaSize f - 126) ^ 16 ≤
        (175 * formulaSize ((f ⋄ parity k) ∘ ρ.fill) - 126) ^ 16 :=
    Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left 175 hproj) 126) 16
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hm 25)
  calc (175 * formulaSize f - 126) ^ 16 * k ^ 25 * m ^ 25
      = (175 * formulaSize f - 126) ^ 16 * (m * k) ^ 25 := by ring
    _ ≤ (175 * formulaSize ((f ⋄ parity k) ∘ ρ.fill) - 126) ^ 16 * (m * k) ^ 25 :=
        Nat.mul_le_mul_right _ hsub_le
    _ ≤ (400 * formulaSize (f ⋄ parity k)) ^ 16 * (m * r) ^ 25 := hshrink
    _ = (400 * formulaSize (f ⋄ parity k)) ^ 16 * r ^ 25 * m ^ 25 := by ring

/-- **Pure-`ℕ` Paterson–Zwick depth composition (`Γ = 25 / 16`)**: for any `m ≥ 1`, any surjective
(non-constant) `f : BooleanFunction m`, and any `r, s` with `1 ≤ r ≤ 2 ^ s` and `2 * m ≤ 2 ^ r`,
`32 * ⌈log₂ L(f)⌉ + 25 * D(parity (2 ^ s)) ≤ 32 * D(f ⋄ parity (2 ^ s)) + 50 * ⌈log₂ r⌉ + 130`.
The surjectivity hypothesis is necessary since constant `f` collapses `D(f ⋄ parity (2 ^ s))`
to `0`. -/
theorem pz_depth_le_blockCompose_parity_two_pow
    {m s r : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrs : r ≤ 2 ^ s) (hmr : 2 * m ≤ 2 ^ r)
    {f : BooleanFunction m} (hf : Surjective f) :
    32 * Nat.clog 2 (formulaSize f) + 25 * formulaDepth (parity (2 ^ s)) ≤
      32 * formulaDepth (f ⋄ parity (2 ^ s)) + 50 * Nat.clog 2 r + 130 := by
  have hL1 : 1 ≤ formulaSize f := one_le_formulaSize_of_surjective hf
  have h49 : 49 * formulaSize f ≤ 175 * formulaSize f - 126 := by omega
  have hpz := formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity hm hr1 hrs hmr f
  have h400 : (400 : ℕ) ^ 16 ≤ 2 ^ 49 * 49 ^ 16 := by decide
  have hclean : (formulaSize f) ^ 16 * (2 ^ s) ^ 25 ≤
      2 ^ 49 * (formulaSize (f ⋄ parity (2 ^ s))) ^ 16 * r ^ 25 := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (49 : ℕ) ^ 16)
    calc 49 ^ 16 * (formulaSize f ^ 16 * (2 ^ s) ^ 25)
        = (49 * formulaSize f) ^ 16 * (2 ^ s) ^ 25 := by ring
      _ ≤ (175 * formulaSize f - 126) ^ 16 * (2 ^ s) ^ 25 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h49 16)
      _ ≤ (400 * formulaSize (f ⋄ parity (2 ^ s))) ^ 16 * r ^ 25 := hpz
      _ = 400 ^ 16 * (formulaSize (f ⋄ parity (2 ^ s)) ^ 16 * r ^ 25) := by ring
      _ ≤ (2 ^ 49 * 49 ^ 16) * (formulaSize (f ⋄ parity (2 ^ s)) ^ 16 * r ^ 25) :=
          Nat.mul_le_mul_right _ h400
      _ = 49 ^ 16 * (2 ^ 49 * formulaSize (f ⋄ parity (2 ^ s)) ^ 16 * r ^ 25) := by ring
  have hLlog : 2 ^ Nat.log 2 (formulaSize f) ≤ formulaSize f :=
    Nat.pow_log_le_self 2 (by omega)
  have hD : formulaSize (f ⋄ parity (2 ^ s)) ≤ 2 ^ formulaDepth (f ⋄ parity (2 ^ s)) :=
    formulaSize_le_two_pow_formulaDepth _
  have hr_pow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog one_lt_two r
  have hpow :
      2 ^ (16 * Nat.log 2 (formulaSize f) + 25 * s) ≤
        2 ^ (16 * formulaDepth (f ⋄ parity (2 ^ s)) + 25 * Nat.clog 2 r + 49) := by
    calc 2 ^ (16 * Nat.log 2 (formulaSize f) + 25 * s)
        = (2 ^ Nat.log 2 (formulaSize f)) ^ 16 * (2 ^ s) ^ 25 := by
            rw [pow_add, mul_comm 16, pow_mul, mul_comm 25, pow_mul]
      _ ≤ (formulaSize f) ^ 16 * (2 ^ s) ^ 25 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hLlog 16)
      _ ≤ 2 ^ 49 * (formulaSize (f ⋄ parity (2 ^ s))) ^ 16 * r ^ 25 := hclean
      _ ≤ 2 ^ 49 * (2 ^ formulaDepth (f ⋄ parity (2 ^ s))) ^ 16 * (2 ^ Nat.clog 2 r) ^ 25 := by
          gcongr
      _ = 2 ^ (16 * formulaDepth (f ⋄ parity (2 ^ s)) + 25 * Nat.clog 2 r + 49) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  have hexp := (Nat.pow_le_pow_iff_right one_lt_two).1 hpow
  have hclog_le : Nat.clog 2 (formulaSize f) ≤ Nat.log 2 (formulaSize f) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (formulaSize f)).le
  rw [formulaDepth_parity_two_pow]
  omega

/-! ### Step 3: Håstad (`Γ = 2 - δ`) parity-block composition and Shannon-hard depth bound -/

open Cslib.Circuits.Formula.Hastad in
private theorem rpProb_parityBlock_empty_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {p : ℝ} (hp : p = Real.log (2 * (m : ℝ)) / (k : ℝ)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rpProb p (univ.filter fun ρ : PartialAssignment (Fin (m * k)) =>
        ∃ j : Fin m, ρ.free ∩ BitString.blockBits k j = ∅) ≤
      1 / 2 := by
  let blockEv : Fin m → Finset (PartialAssignment (Fin (m * k))) := fun j =>
    univ.filter fun ρ => ∀ u ∈ BitString.blockBits k j, ρ u ≠ none
  have hsub :
      (univ.filter fun ρ : PartialAssignment (Fin (m * k)) =>
          ∃ j : Fin m, ρ.free ∩ BitString.blockBits k j = ∅) ⊆
        univ.biUnion blockEv := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    rcases hρ with ⟨j, hj⟩
    refine mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩
    simp only [blockEv, mem_filter, mem_univ, true_and]
    intro u hu hnone
    have hmem : u ∈ ρ.free ∩ BitString.blockBits k j :=
      mem_inter.mpr ⟨PartialAssignment.mem_free.mpr hnone, hu⟩
    rw [hj] at hmem
    exact notMem_empty u hmem
  have h1 :
      rpProb p (univ.filter fun ρ : PartialAssignment (Fin (m * k)) =>
          ∃ j : Fin m, ρ.free ∩ BitString.blockBits k j = ∅) ≤
        (m : ℝ) * (1 - p) ^ k := by
    calc rpProb p _ ≤ rpProb p (univ.biUnion blockEv) := rpProb_mono hp0 hp1 hsub
      _ ≤ ∑ j : Fin m, rpProb p (blockEv j) := rpProb_biUnion_le hp0 hp1 univ blockEv
      _ = ∑ _j : Fin m, (1 - p) ^ k := by
        refine sum_congr rfl fun j _ => ?_
        rw [rpProb_block_empty_eq p (BitString.blockBits k j), card_blockBits]
      _ = (m : ℝ) * (1 - p) ^ k := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkLog : Real.log (2 * (m : ℝ)) = (k : ℝ) * p := by
    rw [hp]
    field_simp [hk_pos.ne']
  refine h1.trans ((mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp hp1 hkLog.le)
    hm_pos.le).trans_eq ?_)
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hm_pos.ne']

open Cslib.Circuits.Formula.Hastad in
private theorem half_formulaSize_le_rpExpect_blockCompose_parity {m k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : BooleanFunction m)
    (hbad : rpProb p (univ.filter fun ρ : PartialAssignment (Fin (m * k)) =>
      ∃ j : Fin m, ρ.free ∩ BitString.blockBits k j = ∅) ≤ 1 / 2) :
    (1 / 2 : ℝ) * (formulaSize f : ℝ) ≤
      rpExpect p (fun ρ => (formulaSize ((f ⋄ parity k) ∘ ρ.fill) : ℝ)) := by
  let bad := univ.filter fun ρ : PartialAssignment (Fin (m * k)) =>
    ∃ j : Fin m, ρ.free ∩ BitString.blockBits k j = ∅
  let good := badᶜ
  have hsum1 : rpProb p good + rpProb p bad = 1 :=
    (sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight_eq_one p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p good := by linarith
  have hgood_lb : ∀ ρ ∈ good,
      (formulaSize f : ℝ) ≤ (formulaSize ((f ⋄ parity k) ∘ ρ.fill) : ℝ) := by
    intro ρ hρ
    have hnot : ρ ∉ bad := mem_compl.mp hρ
    have hblocks : ∀ j : Fin m, (ρ.free ∩ BitString.blockBits k j).Nonempty := by
      intro j
      rw [← ne_empty_iff_nonempty]
      intro hempty
      exact hnot (mem_filter.mpr ⟨mem_univ _, j, hempty⟩)
    exact_mod_cast formulaSize_le_of_parityBlock_nonempty hblocks
  calc (1 / 2 : ℝ) * (formulaSize f : ℝ)
      ≤ (formulaSize f : ℝ) * rpProb p good := by
        rw [mul_comm (1 / 2 : ℝ)]
        gcongr
    _ = rpExpect p (fun ρ => (formulaSize f : ℝ) * (if ρ ∈ good then 1 else 0)) := by
        rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ _ := rpExpect_mono hp0 hp1 fun ρ => by
        split_ifs with hρ
        · simpa only [mul_one] using hgood_lb ρ hρ
        · simp only [mul_zero, Nat.cast_nonneg]

private theorem pow_two_mul_logb_mul_sqrt_le_rpow {δ p : ℝ} (hδ : 0 < δ)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    p ^ 2 * (Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p))) ≤
      (1 / ((δ / 2) * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) := by
  have hx2 : (2 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have hx0 : (0 : ℝ) < 1 / p := by linarith
  have hlog_ge1 : 1 ≤ Real.logb 2 (1 / p) :=
    (Real.logb_self_eq_one one_lt_two).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two (by norm_num) hx2)
  have hsqrt_le : Real.sqrt (Real.logb 2 (1 / p)) ≤ Real.logb 2 (1 / p) := by
    calc Real.sqrt (Real.logb 2 (1 / p))
        ≤ Real.sqrt (Real.logb 2 (1 / p) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.logb 2 (1 / p) := Real.sqrt_sq (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_pos : 0 < δ / 2 := by linarith
  have hlog_le : Real.log (1 / p) ≤ (1 / p) ^ (δ / 2) / (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (δ / 2))
    rw [Real.log_rpow hx0] at h1
    rw [le_div_iff₀ ha_pos]
    linarith
  have hlogb_le : Real.logb 2 (1 / p) ≤ (1 / p) ^ (δ / 2) / ((δ / 2) * Real.log 2) := by
    rw [Real.logb, ← div_div]
    exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
  have hsq : Real.logb 2 (1 / p) ^ 2 ≤ (1 / p) ^ δ / ((δ / 2) * Real.log 2) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.logb 2 (1 / p)) hlogb_le 2
    rw [div_pow, ← Real.rpow_natCast ((1 / p) ^ (δ / 2)) 2,
      ← Real.rpow_mul hx0.le] at hpow
    have hmul2 : δ / 2 * (2 : ℕ) = δ := by push_cast; ring
    rwa [hmul2] at hpow
  have hmul_rpow : p ^ 2 * (1 / p) ^ δ = p ^ ((2 : ℝ) - δ) := by
    rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le,
      ← Real.rpow_natCast p 2, ← Real.rpow_add hp0]
    congr 1
  calc p ^ 2 * (Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)))
      ≤ p ^ 2 * (Real.logb 2 (1 / p) ^ 2) := by
        rw [sq (Real.logb 2 (1 / p))]
        gcongr
    _ ≤ p ^ 2 * ((1 / p) ^ δ / ((δ / 2) * Real.log 2) ^ 2) := by gcongr
    _ = (1 / ((δ / 2) * Real.log 2) ^ 2) * (p ^ 2 * (1 / p) ^ δ) := by ring
    _ = (1 / ((δ / 2) * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) := by rw [hmul_rpow]

/-- **Håstad parity-block leaf-size composition (`Γ = 2 - δ`)**: for every `δ > 0`, there is a
constant `C > 0` such that for all `m ≥ 2`, `k ≥ 1` with `Real.log (2 * m) / k ≤ 1 / 2`, and every
`f : BooleanFunction m`,
`formulaSize f ≤ 2 * C * (Real.log (2 * m) / k) ^ (2 - δ) * formulaSize (f ⋄ parity k) + 6`. -/
theorem formulaSize_blockCompose_parity_of_hastad {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m k : ℕ} (_hm : 2 ≤ m) (_hk : 1 ≤ k)
        (_hp : Real.log (2 * (m : ℝ)) / (k : ℝ) ≤ 1 / 2) (f : BooleanFunction m),
        (formulaSize f : ℝ) ≤
          2 * C * (Real.log (2 * (m : ℝ)) / (k : ℝ)) ^ ((2 : ℝ) - δ) *
            (formulaSize (f ⋄ parity k) : ℝ) + 6 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 12001 / ((δ / 2) * Real.log 2) ^ 2
  refine ⟨C, by positivity, fun {m k} hm hk hp f => ?_⟩
  set p : ℝ := Real.log (2 * (m : ℝ)) / (k : ℝ)
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hp0 : 0 < p := div_pos hlog_pos (by positivity)
  have hp1 : p ≤ 1 := by linarith
  have hbad := rpProb_parityBlock_empty_le (by omega) hk rfl hp0.le hp1
  have hexp_lb := half_formulaSize_le_rpExpect_blockCompose_parity hp0.le hp1 f hbad
  obtain ⟨F, hF_comp, hF_sz⟩ := exists_computes_leafSize_eq (f ⋄ parity k)
  have hexp_ub := Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le hp0 hp1 F
  rw [show F.eval interpretation = f ⋄ parity k from funext fun x => hF_comp x, hF_sz] at hexp_ub
  set L : ℝ := (formulaSize (f ⋄ parity k) : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have h1p_ge2 : (2 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  set a : ℝ := Real.logb 2 (1 / p)
  have ha : 1 ≤ a :=
    (Real.logb_self_eq_one one_lt_two).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two (by norm_num) h1p_ge2)
  have hsqrt_a : 1 ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have hM_bound : Real.logb 2 (max 2 (min (1 / p) L)) ≤ a :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (max_le h1p_ge2 (min_le_left _ _))
  have hM_nonneg : 0 ≤ Real.logb 2 (max 2 (min (1 / p) L)) :=
    Real.logb_nonneg one_lt_two ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hterm1 :
      12000 * p ^ 2 * L * Real.logb 2 (max 2 (min (1 / p) L)) *
          Real.sqrt (Real.logb 2 (max 2 (min (1 / p) L))) ≤
        12000 * p ^ 2 * L * a * Real.sqrt a := by
    gcongr
  have habs : 2 * p * Real.sqrt L ≤ p ^ 2 * L + 1 := by
    have hsq : (p * Real.sqrt L) ^ 2 = p ^ 2 * L := by
      rw [mul_pow, Real.sq_sqrt hL]
    nlinarith only [sq_nonneg (p * Real.sqrt L - 1), hsq]
  have hquad : p ^ 2 * L ≤ p ^ 2 * L * a * Real.sqrt a :=
    (le_mul_of_one_le_right (by positivity) ha).trans
      (le_mul_of_one_le_right (by positivity) hsqrt_a)
  have hhalf : (1 / 2 : ℝ) * (formulaSize f : ℝ) ≤
      12001 * (p ^ 2 * (a * Real.sqrt a)) * L + 1 := by
    nlinarith only [hexp_lb, hexp_ub, hterm1, habs, hquad]
  have hrpow := pow_two_mul_logb_mul_sqrt_le_rpow hδ hp0 hp
  have hmul :
      12001 * (p ^ 2 * (a * Real.sqrt a)) * L ≤ C * p ^ ((2 : ℝ) - δ) * L := by
    calc 12001 * (p ^ 2 * (a * Real.sqrt a)) * L
        ≤ 12001 * ((1 / ((δ / 2) * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ)) * L := by gcongr
      _ = C * p ^ ((2 : ℝ) - δ) * L := by dsimp only [C]; ring
  linarith

private theorem logb_two_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.logb 2 (x ^ y) = y * Real.logb 2 x := by
  rw [Real.logb, Real.logb, Real.log_rpow hx, mul_div_assoc]

private theorem logb_two_two_rpow (y : ℝ) :
    Real.logb 2 ((2 : ℝ) ^ y) = y := by
  rw [logb_two_rpow (by norm_num : (0 : ℝ) < 2), Real.logb_self_eq_one (by norm_num), mul_one]

private theorem clog_le_logb_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  rcases eq_or_ne (Nat.clog 2 n) 0 with hc | hc
  · rw [hc, Nat.cast_zero]
    have h0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith
  · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
    have hlt_r : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hlt
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hlt_r.le
    rw [logb_two_two_rpow] at hlog
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 n), Nat.cast_one]
    linarith

private theorem exists_sensitive_coord_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) :
    ∃ (a : BitString m) (j₀ : Fin m), f (update a j₀ true) ≠ f (update a j₀ false) := by
  obtain ⟨x, hx⟩ := hf true
  obtain ⟨y, hy⟩ := hf false
  let interp : ℕ → BitString m := fun r i => if i.val < r then y i else x i
  have h0 : f (interp 0) = true := by
    have : interp 0 = x := funext fun i => by simp only [interp, Nat.not_lt_zero, ↓reduceIte]
    rwa [this]
  have hm : f (interp m) = false := by
    have : interp m = y := funext fun i => by simp only [interp, i.isLt, ↓reduceIte]
    rwa [this]
  have hex : ∃ r < m, f (interp r) ≠ f (interp (r + 1)) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ r ≤ m, f (interp r) = true := by
      intro r hr
      induction r with
      | zero => exact h0
      | succ r ih => rw [← hall r (by omega), ih (by omega)]
    rw [hconst m le_rfl] at hm
    exact Bool.noConfusion hm
  obtain ⟨r, hrm, hne⟩ := hex
  let j₀ : Fin m := ⟨r, hrm⟩
  refine ⟨interp r, j₀, ?_⟩
  have heq : ∀ i ≠ j₀, interp (r + 1) i = interp r i := fun i hi => by
    have hval : i.val ≠ r := fun h => hi (Fin.ext h)
    dsimp only [interp]
    by_cases hlt : i.val < r
    · have hlt' : i.val < r + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ i.val < r + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
  have hupd_r : update (interp r) j₀ (interp r j₀) = interp r := update_eq_self j₀ (interp r)
  have hupd_s : update (interp r) j₀ (interp (r + 1) j₀) = interp (r + 1) := by
    funext i
    rcases eq_or_ne i j₀ with rfl | hi
    · rw [update_self]
    · rw [update_of_ne hi, heq i hi]
  cases h1 : interp r j₀ <;> cases h2 : interp (r + 1) j₀
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact absurd rfl hne
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact hne.symm
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact hne
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact absurd rfl hne

private theorem formulaDepth_parity_le_blockCompose_of_surjective {m k : ℕ} (hk : 1 ≤ k)
    {f : BooleanFunction m} (hf : Surjective f) :
    formulaDepth (parity k) ≤ formulaDepth (f ⋄ parity k) := by
  obtain ⟨a, j₀, hsens⟩ := exists_sensitive_coord_of_surjective hf
  let t₀ : Fin k := ⟨0, hk⟩
  let σ : Fin (m * k) → Formula signature k := fun u =>
    let p := finProdFinEquiv.symm u
    if p.1 = j₀ then Formula.input p.2
    else if p.2 = t₀ then Formula.const (a p.1)
    else Formula.const false
  have hσ_depth (u : Fin (m * k)) : (σ u).depthWith binaryCost = 0 := by
    dsimp only [σ]
    split_ifs <;> simp only [Formula.depthWith_input, Formula.depthWith_const, binaryCost_const]
  obtain ⟨F, hF, hFd⟩ := exists_computes_depthWith_eq_formulaDepth (f ⋄ parity k)
  have heval (w : BitString k) :
      (F.bind σ).eval interpretation w = f (update a j₀ (parity k w)) := by
    rw [Formula.eval_bind, hF, BooleanFunction.blockCompose_apply]
    congr 1 with j : 1
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      congr 1 with t : 1
      simp only [BitString.block_apply, σ, Equiv.symm_apply_apply, ↓reduceIte, Formula.eval_input]
    · rw [update_of_ne hj]
      have hblk : BitString.block (fun u => (σ u).eval interpretation w) j =
          update (fun _ => false) t₀ (a j) := by
        funext t
        simp only [BitString.block_apply, σ, Equiv.symm_apply_apply, hj, ↓reduceIte]
        rcases eq_or_ne t t₀ with rfl | ht
        · simp only [↓reduceIte, Formula.eval_const, update_self]
        · simp only [ht, ↓reduceIte, Formula.eval_const, update_of_ne ht]
      rw [hblk, parity_update_of_eq_false rfl]
      have hfalse : parity k (fun _ : Fin k => false) = false := by
        rw [parity, parityOn_eq_sum]
        exact sum_const_zero
      rw [hfalse, Bool.xor_false]
  cases ht : f (update a j₀ true) <;> cases hfl : f (update a j₀ false)
  · exact absurd (ht.trans hfl.symm) hsens
  · have hcomp : (F.bind σ).not.Computes interpretation (parity k) := fun w => by
      rw [Formula.eval_not, heval w]
      cases parity k w <;> simp only [ht, hfl, Bool.not_false, Bool.not_true]
    have hdn : (F.bind σ).not.depthWith binaryCost = (F.bind σ).depthWith binaryCost := by
      simp only [Formula.depthWith_not, binaryCost_not, add_zero]
    exact (formulaDepth_le hcomp).trans
      (hdn.le.trans ((depthWith_bind_le_of_eq_zero binaryCost F hσ_depth).trans hFd.le))
  · have hcomp : (F.bind σ).Computes interpretation (parity k) := fun w => by
      rw [heval w]
      cases parity k w <;> simp only [ht, hfl]
    exact (formulaDepth_le hcomp).trans
      ((depthWith_bind_le_of_eq_zero binaryCost F hσ_depth).trans hFd.le)
  · exact absurd (ht.trans hfl.symm) hsens

private theorem logb_add_depth_parity_le_of_hastad {δ C₁ A : ℝ} (hC₁pos : 0 < C₁) (hA : 0 < A)
    {m s : ℕ} (hm : 2 ≤ m) {f : BooleanFunction m}
    (hlow : (formulaSize f : ℝ) ≤
      2 * C₁ * (Real.log (2 * (m : ℝ)) / ((2 ^ s : ℕ) : ℝ)) ^ ((2 : ℝ) - δ) *
        (formulaSize (f ⋄ parity (2 ^ s)) : ℝ) + 6)
    (hA_le : A ≤ (formulaSize f : ℝ) - 6) :
    Real.logb 2 A + (1 - δ / 2) * (formulaDepth (parity (2 ^ s)) : ℝ) ≤
      (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) +
        ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + Real.logb 2 (2 * C₁) := by
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hD : (formulaSize (f ⋄ parity (2 ^ s)) : ℝ) ≤
      (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast formulaSize_le_two_pow_formulaDepth (f ⋄ parity (2 ^ s))
  have hpow2s : (((2 ^ s : ℕ) : ℝ)) = (2 : ℝ) ^ s := by push_cast; rfl
  rw [hpow2s, Real.div_rpow hlog_pos.le h2s_pos.le] at hlow
  have hC1_nonneg : 0 ≤ 2 * C₁ * (Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) /
      ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ)) := by positivity
  have hlowD : A ≤
      2 * C₁ * (Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) / ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ)) *
        (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) :=
    hA_le.trans ((by linarith : (formulaSize f : ℝ) - 6 ≤ _).trans
      (mul_le_mul_of_nonneg_left hD hC1_nonneg))
  have hden_pos : 0 < ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ) := Real.rpow_pos_of_pos h2s_pos _
  have hprod :
      A * ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ) ≤
        2 * C₁ * Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) *
          (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hlowD hden_pos.le
    have hR : 2 * C₁ *
        (Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) / ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ)) *
        (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) *
        ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ) =
        2 * C₁ * Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) *
          (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) := by
      field_simp [hden_pos.ne']
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hA hden_pos) hprod
  have h2s_rpow : ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ) = (2 : ℝ) ^ ((1 - δ / 2) * (2 * (s : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hlhs :
      Real.logb 2 (A * ((2 : ℝ) ^ s) ^ ((2 : ℝ) - δ)) =
        Real.logb 2 A + (1 - δ / 2) * (2 * (s : ℝ)) := by
    rw [Real.logb_mul hA.ne' hden_pos.ne', h2s_rpow, logb_two_two_rpow]
  have hrhs :
      Real.logb 2 (2 * C₁ * Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) *
          (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ)) =
        Real.logb 2 (2 * C₁) + ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) +
          (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) := by
    have h1 : (2 * C₁) ≠ 0 := by positivity
    have h2 : Real.log (2 * (m : ℝ)) ^ ((2 : ℝ) - δ) ≠ 0 :=
      (Real.rpow_pos_of_pos hlog_pos _).ne'
    have h3 : (2 : ℝ) ^ (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [Real.logb_mul (mul_ne_zero h1 h2) h3, Real.logb_mul h1 h2,
      logb_two_rpow hlog_pos, logb_two_two_rpow]
  rw [hlhs, hrhs] at hlog
  rw [formulaDepth_parity_two_pow]
  push_cast
  linarith

/-- **General Håstad depth composition for every surjective outer function**: for every
`0 < δ ≤ 2`, there exists `C > 0` such that for all `m ≥ 2`, every surjective
`f : BooleanFunction m`, and every `s : ℕ` with `2 * Real.log (2 * m) ≤ 2 ^ s`,
`D(f) / 4 + (1 - δ / 2) * D(parity (2 ^ s)) ≤ D(f ⋄ parity (2 ^ s)) + (2 - δ) * log₂(log(2m)) + C`.
-/
theorem hastad_depth_blockCompose_parity_two_pow {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℕ} (_hm : 2 ≤ m) {f : BooleanFunction m} (_hf : Surjective f)
        (s : ℕ), 2 * Real.log (2 * (m : ℝ)) ≤ (2 : ℝ) ^ s →
        (formulaDepth f : ℝ) / 4 + (1 - δ / 2) * (formulaDepth (parity (2 ^ s)) : ℝ) ≤
          (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) +
            ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + C := by
  obtain ⟨C₁, hC₁pos, hhastad⟩ := formulaSize_blockCompose_parity_of_hastad hδ0
  set C : ℝ := max (Real.logb 2 (2 * C₁) + Real.logb 2 7 + 1) 3
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right _ _),
    fun {m} hm {f} hf s hs => ?_⟩
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_gt_e : Real.exp 1 < 2 * (m : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
  have hlog_gt1 : 1 < Real.log (2 * (m : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h2m_gt_e
  by_cases hL7 : 7 ≤ formulaSize f
  · have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hp12 : Real.log (2 * (m : ℝ)) / ((2 ^ s : ℕ) : ℝ) ≤ 1 / 2 := by
      push_cast
      rw [div_le_iff₀ h2s_pos]
      linarith
    have hlow := hhastad hm (Nat.one_le_two_pow : 1 ≤ 2 ^ s) hp12 f
    have hL7r : (7 : ℝ) ≤ (formulaSize f : ℝ) := by exact_mod_cast hL7
    have hbase := logb_add_depth_parity_le_of_hastad hC₁pos
      (A := (formulaSize f : ℝ) / 7) (by linarith) hm hlow (by linarith)
    rw [Real.logb_div (by linarith) (by norm_num)] at hbase
    have hspira : (formulaDepth f : ℝ) / 4 ≤ Real.logb 2 (formulaSize f : ℝ) + 1 := by
      have h4 : (formulaDepth f : ℝ) ≤ 4 * (Nat.clog 2 (formulaSize f) : ℝ) := by
        exact_mod_cast formulaDepth_le_four_mul_clog_formulaSize f
      have hc := clog_le_logb_two_add_one (by omega : 1 ≤ formulaSize f)
      linarith
    have hCge : Real.logb 2 (2 * C₁) + Real.logb 2 7 + 1 ≤ C := le_max_left _ _
    linarith
  · have hfd12 : formulaDepth f ≤ 12 := by
      have hsp := formulaDepth_le_four_mul_clog_formulaSize f
      have hc : Nat.clog 2 (formulaSize f) ≤ 3 :=
        (Nat.clog_mono_right 2 (by omega : formulaSize f ≤ 6)).trans (by decide)
      omega
    have hfd_div : (formulaDepth f : ℝ) / 4 ≤ 3 := by
      have : (formulaDepth f : ℝ) ≤ 12 := by exact_mod_cast hfd12
      linarith
    have hpar_le : (formulaDepth (parity (2 ^ s)) : ℝ) ≤
        (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) := by
      exact_mod_cast formulaDepth_parity_le_blockCompose_of_surjective (Nat.one_le_two_pow) hf
    have hslope : (1 - δ / 2) * (formulaDepth (parity (2 ^ s)) : ℝ) ≤
        (formulaDepth (parity (2 ^ s)) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (formulaDepth (parity (2 ^ s)))]
    have hloglog_nonneg : 0 ≤ ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) :=
      mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hlog_gt1.le)
    have hC3 : 3 ≤ C := le_max_right _ _
    linarith

private theorem thirtysix_mul_le_two_pow {m : ℕ} (hm : 9 ≤ m) : 36 * m ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction d with
  | zero => decide
  | succ d ih =>
    calc 36 * (d + 1 + 9) = 36 * (d + 9) + 36 := by ring
      _ ≤ 2 * (36 * (d + 9)) := by omega
      _ ≤ 2 * 2 ^ (d + 9) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1 + 9) := by ring

/-- **Shannon-hard Håstad depth composition (`WeakKRW` slope `1` and `1 - δ / 2`)**: for every
`δ > 0`, there exist `C > 0` and `M₀` such that for every `m ≥ M₀`, there exists a Shannon-hard
outer function `f : BooleanFunction m` (explicitly satisfying both `2 ^ m < 3 * m * L(f)` and
`m ≤ D(f) + ⌈log₂ (3 * m)⌉`, breaking the quadratic `m²` / `2 log₂ m` Khrapchenko and `ADV±`
ceilings exponentially) such that for every `s : ℕ` with `2 * Real.log (2 * m) ≤ 2 ^ s`,
`D(f) + (1 - δ / 2) * D(parity (2 ^ s))`
`≤ D(f ⋄ parity (2 ^ s)) + 2 * log₂ m + (2 - δ) * log₂(log(2m)) + C`. -/
theorem exists_hard_function_hastad_depth_blockCompose_parity {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      2 ^ m < 3 * m * formulaSize f ∧
      m ≤ formulaDepth f + Nat.clog 2 (3 * m) ∧
      ∀ s : ℕ, 2 * Real.log (2 * (m : ℝ)) ≤ (2 : ℝ) ^ s →
        (formulaDepth f : ℝ) + (1 - δ / 2) * (formulaDepth (parity (2 ^ s)) : ℝ) ≤
          (formulaDepth (f ⋄ parity (2 ^ s)) : ℝ) +
            2 * Real.logb 2 (m : ℝ) +
            ((2 : ℝ) - δ) * Real.logb 2 (Real.log (2 * (m : ℝ))) + C := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  obtain ⟨C₁, hC₁pos, hhastad⟩ := formulaSize_blockCompose_parity_of_hastad hδ0
  set C : ℝ := max (Real.logb 2 (2 * C₁) + Real.logb 2 6 + 1) 1
  refine ⟨C, max B₀ 9, lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm => ?_⟩
  have hmB : B₀ ≤ m := (le_max_left B₀ 9).trans hm
  have hm9 : 9 ≤ m := (le_max_right B₀ 9).trans hm
  obtain ⟨f, hf_sz⟩ := hB₀ m hmB
  have hf_dp : m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by
    have hlt : 2 ^ m < 2 ^ (Nat.clog 2 (3 * m) + formulaDepth f) := by
      rw [pow_add]
      calc 2 ^ m < 3 * m * formulaSize f := hf_sz
        _ ≤ 2 ^ Nat.clog 2 (3 * m) * 2 ^ formulaDepth f :=
            Nat.mul_le_mul (Nat.le_pow_clog one_lt_two (3 * m))
              (formulaSize_le_two_pow_formulaDepth f)
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
    omega
  refine ⟨f, hf_sz, hf_dp, fun s hs => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hp12 : Real.log (2 * (m : ℝ)) / ((2 ^ s : ℕ) : ℝ) ≤ 1 / 2 := by
    push_cast
    rw [div_le_iff₀ h2s_pos]
    linarith
  have hlow := hhastad (by omega : 2 ≤ m) (Nat.one_le_two_pow : 1 ≤ 2 ^ s) hp12 f
  have h36 : (36 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast thirtysix_mul_le_two_pow hm9
  have hf_sz_r : (2 : ℝ) ^ m < 3 * (m : ℝ) * (formulaSize f : ℝ) := by
    exact_mod_cast hf_sz
  have hA_le : (2 : ℝ) ^ m / (6 * (m : ℝ)) ≤ (formulaSize f : ℝ) - 6 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (m : ℝ))]
    linarith
  have hbase := logb_add_depth_parity_le_of_hastad hC₁pos
    (A := (2 : ℝ) ^ m / (6 * (m : ℝ))) (by positivity) (by omega : 2 ≤ m) hlow hA_le
  have hlogA : Real.logb 2 ((2 : ℝ) ^ m / (6 * (m : ℝ))) =
      (m : ℝ) - (Real.logb 2 6 + Real.logb 2 (m : ℝ)) := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hm_pos.ne',
      ← Real.rpow_natCast (2 : ℝ) m, logb_two_two_rpow]
  rw [hlogA] at hbase
  have hdnf : (formulaDepth f : ℝ) ≤ (m : ℝ) + Real.logb 2 (m : ℝ) + 1 := by
    have h1 : (formulaDepth f : ℝ) ≤ (m : ℝ) + (Nat.clog 2 m : ℝ) := by
      exact_mod_cast formulaDepth_le_add_clog f
    have h2 := clog_le_logb_two_add_one (by omega : 1 ≤ m)
    linarith
  have hCge : Real.logb 2 (2 * C₁) + Real.logb 2 6 + 1 ≤ C := le_max_left _ _
  linarith

end Cslib.Circuits.Boolean
