/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import CslibFrontier.Logics.FirstOrder.Operator.DeterministicTransitiveClosure
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.TransitiveClosure
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Embeddings of `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and `FO(PFP)` into `L^k_{∞ω}`

Over any relational first-order language `L`, every formula of `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and
`FO(PFP)` translates into the infinitary finite-variable logic `L^k_{∞ω}`
(`Cslib.Logic.FO.FiniteVariable.InfinitaryFormula`), with an explicit variable count `k : ℕ`
determined solely by the syntax of the formula (independent of structure size) and with all
infinitary disjunctions indexed by `ULift.{w} ℕ` (in particular, `Type 0` at `w = 0`), formalizing
the fixed-point embeddings of [KolaitisVardi1992] and [Libkin2004, §11.1, Theorem 11.2] together
with transitive-closure and pebble-game invariance ([Libkin2004, §11.1, eq. (11.3); §11.2,
Theorem 11.5 and Corollary 11.9], [Immerman1999]).

* **First-order base.** Every `L.BoundedFormula α n` compiles into `InfinitaryFormula` using one
  variable slot per nested universal quantifier (`Cslib.Logic.FO.quantifierRank`).
* **Simultaneous parameter binding and sliding-pebble reuse.** For an `m`-ary fixed point bound at
  offset `base` whose body uses slots below `hi`, recursive calls `R(args)` evaluate a two-phase
  non-aliasing copy through `m` dedicated temporary slots `[hi, hi + m)` into the formal parameter
  slots `[base, base + m)` ([Libkin2004, §11.1, eq. (11.5)]), preserving every outer slot `< base`.
  Thus arbitrarily deep stage unrollings stay within the fixed variable budget `hi + m`.
* **`FO(PFP)` (arbitrary structures, finite or infinite).** Since `PFP.pfpVal F` is defined as
  `{x | ∃ t : ℕ, F^[t + 1] ∅ = F^[t] ∅ ∧ x ∈ F^[t] ∅}`, each partial fixed point unfolds as the
  countable disjunction over `t : ℕ` of `(∀ x₁ … xₘ, stage (t + 1) ↔ stage t) ∧ stage t (args)`
  ([Libkin2004, §11.1, Theorem 11.2]). Truth preservation holds on **all** `L`-structures (finite or
  infinite), including nullary fixed points (`m = 0`) and empty structures when the variable budget
  is `0`.
* **`FO(LFP)` (all finite structures).** Reuses the `FO(PFP)` translation via
  `PFP.realize_lfp_eq_pfp`, preserving truth of every checked `FO(LFP)` formula on all finite
  `L`-structures with the same syntax-determined variable budget.
* **`FO(TC)` and `FO(DTC)` (arbitrary structures, finite or infinite).** Each width-`r` tuple
  transitive closure unfolds via standard `3r`-pebble sliding composition over walk length `t : ℕ`
  (generalizing [Libkin2004, §11.1, eq. (11.3)] and short-circuiting width `0` to `⊤`), and
  `FO(DTC)` factors through `DTC.toTC`. Both hold on **all** `L`-structures (finite or infinite).
* **Pebble-game invariance.** Combining the embeddings with
  `PebbleWinsForever.realize_infinitaryGenFormula_iff` shows that winning positions of the infinite
  `k`-pebble game preserve `FO(PFP)`, `FO(TC)`, and `FO(DTC)` on all structures and `FO(LFP)` on
  all finite structures.

## Main definitions

* `Cslib.Logic.FO.PFP.infinitaryWidth`, `Cslib.Logic.FO.PFP.toInfinitary`,
  `Cslib.Logic.FO.PFP.toInfinitarySentence`: syntax-determined variable budget and embedding of
  `FO(PFP)` formulas (and sentences) into `L^k_{∞ω}`.
* `Cslib.Logic.FO.LFP.infinitaryWidth`, `Cslib.Logic.FO.LFP.toInfinitary`,
  `Cslib.Logic.FO.LFP.toInfinitarySentence`: variable budget and embedding of checked `FO(LFP)`
  formulas (and sentences) into `L^k_{∞ω}`.
* `Cslib.Logic.FO.TC.infinitaryWidth`, `Cslib.Logic.FO.TC.toInfinitary`,
  `Cslib.Logic.FO.TC.toInfinitarySentence`: `3r`-pebble variable budget and embedding of `FO(TC)`
  formulas (and sentences) into `L^k_{∞ω}`.
* `Cslib.Logic.FO.DTC.infinitaryWidth`, `Cslib.Logic.FO.DTC.toInfinitary`,
  `Cslib.Logic.FO.DTC.toInfinitarySentence`: variable budget and embedding of `FO(DTC)` formulas
  (and sentences) into `L^k_{∞ω}`.

## Main results

* `Cslib.Logic.FO.PFP.realize_toInfinitary`, `Cslib.Logic.FO.PFP.realize_toInfinitarySentence`,
  `Cslib.Logic.FO.PFP.freeVars_toInfinitarySentence`: exact truth and free-variable preservation
  for `FO(PFP)` on all structures (including `w = 0`).
* `Cslib.Logic.FO.LFP.realize_toInfinitary`, `Cslib.Logic.FO.LFP.realize_toInfinitarySentence`,
  `Cslib.Logic.FO.LFP.freeVars_toInfinitarySentence`: exact truth preservation for `FO(LFP)` on
  all finite structures.
* `Cslib.Logic.FO.TC.realize_toInfinitary`, `Cslib.Logic.FO.TC.realize_toInfinitarySentence`,
  `Cslib.Logic.FO.TC.freeVars_toInfinitarySentence`: exact truth preservation for `FO(TC)` on all
  structures.
* `Cslib.Logic.FO.DTC.realize_toInfinitary`, `Cslib.Logic.FO.DTC.realize_toInfinitarySentence`,
  `Cslib.Logic.FO.DTC.freeVars_toInfinitarySentence`: exact truth preservation for `FO(DTC)` on
  all structures.
* `Cslib.Logic.FO.PebbleWinsForever.realize_pfp_iff`,
  `Cslib.Logic.FO.PebbleWinsForever.realize_lfp_iff`,
  `Cslib.Logic.FO.PebbleWinsForever.realize_tc_iff`,
  `Cslib.Logic.FO.PebbleWinsForever.realize_dtc_iff` (and their open-formula `Fin r` variants):
  infinite `k`-pebble-game invariance for all four operator logics.

## References

* [P. G. Kolaitis and M. Y. Vardi, *Infinitary logic and 0-1 laws*][KolaitisVardi1992].
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 11.1, equations (11.3) and
  (11.5), Theorem 11.2 (pp. 212–214); Section 11.2, Theorem 11.5 and Corollary 11.9 (pp. 215–218).
* [N. Immerman, *Descriptive Complexity*][Immerman1999].
-/

public section

universe w u v w' z z'

open FirstOrder Language Structure Cslib.Logic.FO.FiniteVariable

namespace Cslib.Logic.FO

/-! ### Shared block-quantifier, simultaneous-binding, and FO compilation helpers -/

section Helpers

private def iffFormula {L : Language.{u, v}} {k : ℕ}
    (φ ψ : InfinitaryFormula.{w, u, v} L k) : InfinitaryFormula.{w, u, v} L k :=
  φ.imp ψ ⊓ ψ.imp φ

private theorem realize_iffFormula {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (φ ψ : InfinitaryFormula.{w, u, v} L k) (a : Fin k → M) :
    (iffFormula φ ψ).Realize a ↔ (φ.Realize a ↔ ψ.Realize a) := by
  simp only [iffFormula, InfinitaryGenFormula.realize_min, InfinitaryGenFormula.realize_imp,
    iff_def]

private theorem freeVars_iffFormula {L : Language.{u, v}} {k : ℕ}
    (φ ψ : InfinitaryFormula.{w, u, v} L k) :
    (iffFormula φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp only [iffFormula, InfinitaryGenFormula.freeVars_min, InfinitaryGenFormula.freeVars_imp,
    Set.union_comm ψ.freeVars φ.freeVars, Set.union_self]

/-- Overwrite the contiguous block `[dst, dst + m)` of assignment `a` with `xs`. -/
private def updateBlock {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ) {m : ℕ}
    (xs : Fin m → M) : Fin k → M :=
  fun i => if h : dst ≤ i.val ∧ i.val < dst + m then xs ⟨i.val - dst, by omega⟩ else a i

private theorem updateBlock_zero {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ)
    (xs : Fin 0 → M) : updateBlock a dst xs = a := by
  funext i
  simp only [updateBlock, Nat.add_zero]
  exact dite_eq_right (by omega)

private theorem updateBlock_in {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ) {m : ℕ}
    (xs : Fin m → M) (j : Fin m) (hj : dst + j.val < k) :
    updateBlock a dst xs ⟨dst + j.val, hj⟩ = xs j := by
  simp only [updateBlock]
  rw [dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt dst⟩]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left dst j.val)

private theorem updateBlock_out {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ) {m : ℕ}
    (xs : Fin m → M) {i : Fin k} (hi : ¬ (dst ≤ i.val ∧ i.val < dst + m)) :
    updateBlock a dst xs i = a i := by
  simp only [updateBlock, dite_eq_right hi]

private theorem updateBlock_lt {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ) {m : ℕ}
    (xs : Fin m → M) {i : Fin k} (hi : i.val < dst) :
    updateBlock a dst xs i = a i :=
  updateBlock_out a dst xs (by omega)

private theorem update_updateBlock_snoc {M : Type z} {k : ℕ} (a : Fin k → M) (dst : ℕ) {m : ℕ}
    (hle : dst + (m + 1) ≤ k) (xs : Fin m → M) (c : M) :
    Function.update (updateBlock a dst xs) ⟨dst + m, by omega⟩ c =
      updateBlock a dst (Fin.snoc xs c) := by
  funext i
  by_cases him : i = ⟨dst + m, by omega⟩
  · subst him
    rw [Function.update_self]
    have h := updateBlock_in a dst (Fin.snoc xs c) (Fin.last m) (by omega)
    simpa only [Fin.val_last, Fin.snoc_last] using h.symm
  · have hval : i.val ≠ dst + m := fun h => him (Fin.ext h)
    rw [Function.update_of_ne him]
    by_cases hlt : dst ≤ i.val ∧ i.val < dst + m
    · have hlt' : dst ≤ i.val ∧ i.val < dst + (m + 1) := by omega
      simp only [updateBlock, dite_eq_left hlt, dite_eq_left hlt']
      have hsub : (⟨i.val - dst, by omega⟩ : Fin (m + 1)) =
          (⟨i.val - dst, by omega⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hsub, Fin.snoc_castSucc]
    · have hlt' : ¬ (dst ≤ i.val ∧ i.val < dst + (m + 1)) := by omega
      simp only [updateBlock, dite_eq_right hlt, dite_eq_right hlt']

private theorem optionElim_slot_lt {α : Type w'} {k base : ℕ} (hb : base < k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base) (y : Option α) :
    (Option.elim y ⟨base, hb⟩ fv).val < base + 1 := by
  cases y with
  | none => exact Nat.lt_succ_self base
  | some x => exact Nat.lt_succ_of_lt (hfv x)

private theorem update_optionElim_eq {α : Type w'} {M : Type z} {k base : ℕ} (hb : base < k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base) (a : Fin k → M) (c : M) :
    (fun y => Function.update a ⟨base, hb⟩ c (Option.elim y ⟨base, hb⟩ fv)) =
      (Option.elim · c fun x => a (fv x)) := by
  funext y
  cases y with
  | none => simp only [Option.elim_none, Function.update_self]
  | some x =>
    have hne : fv x ≠ ⟨base, hb⟩ := fun h => by
      have hv : (fv x).val = base := congrArg Fin.val h
      have := hfv x
      omega
    simp only [Option.elim_some, Function.update_of_ne hne]

private theorem mem_sdiff_block_succ {k dst m : ℕ} {S : Set (Fin k)} {i : Fin k}
    (hle : dst + (m + 1) ≤ k)
    (h : i ∈ (S \ {⟨dst + m, by omega⟩}) \ {j : Fin k | dst ≤ j.val ∧ j.val < dst + m}) :
    i ∈ S \ {j : Fin k | dst ≤ j.val ∧ j.val < dst + (m + 1)} := by
  obtain ⟨⟨hiS, hne⟩, hout⟩ := h
  refine ⟨hiS, fun hrange => ?_⟩
  have hr : dst ≤ i.val ∧ i.val < dst + (m + 1) := hrange
  by_cases hm : i.val = dst + m
  · exact hne (Fin.ext hm)
  · exact hout ⟨hr.1, by omega⟩

/-- Bind the contiguous block `[dst, dst + m)` to the values of `src 0, …, src (m - 1)`. -/
private def bindTuple {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    (m : ℕ) → dst + m ≤ k → (Fin m → Fin k) →
      InfinitaryFormula.{w, u, v} L k → InfinitaryFormula.{w, u, v} L k
  | 0, _, _, φ => φ
  | m + 1, hle, src, φ =>
    let p : Fin k := ⟨dst + m, by omega⟩
    bindTuple dst m (by omega) (fun j => src j.castSucc)
      (.ex p (.equal p (src (Fin.last m)) ⊓ φ))

private theorem realize_bindTuple {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (src : Fin m → Fin k)
      (_hdisj : ∀ j, ¬ (dst ≤ (src j).val ∧ (src j).val < dst + m))
      (φ : InfinitaryFormula.{w, u, v} L k) (a : Fin k → M),
      (bindTuple dst m hle src φ).Realize a ↔
        φ.Realize (updateBlock a dst (fun j => a (src j)))
  | 0, _, _, _, φ, a => by
    rw [bindTuple, updateBlock_zero]
  | m + 1, hle, src, hdisj, φ, a => by
    rw [bindTuple, realize_bindTuple dst m (by omega) (fun j => src j.castSucc)
      (fun j h => hdisj j.castSucc ⟨h.1, by omega⟩)]
    simp only [InfinitaryGenFormula.realize_ex, InfinitaryGenFormula.realize_min,
      InfinitaryGenFormula.realize_equal]
    have hlast_ne : src (Fin.last m) ≠ ⟨dst + m, by omega⟩ := fun h => by
      have hv : (src (Fin.last m)).val = dst + m := congrArg Fin.val h
      exact hdisj (Fin.last m) ⟨by omega, by omega⟩
    have hlast_out : ¬ (dst ≤ (src (Fin.last m)).val ∧ (src (Fin.last m)).val < dst + m) :=
      fun h => hdisj (Fin.last m) ⟨h.1, by omega⟩
    have hval : ∀ c : M,
        Function.update (updateBlock a dst fun j => a (src j.castSucc)) ⟨dst + m, by omega⟩ c
            ⟨dst + m, by omega⟩ =
          Function.update (updateBlock a dst fun j => a (src j.castSucc)) ⟨dst + m, by omega⟩ c
            (src (Fin.last m)) ↔
        c = a (src (Fin.last m)) := fun c => by
      rw [Function.update_self, Function.update_of_ne hlast_ne, updateBlock_out _ _ _ hlast_out]
    simp_rw [hval, exists_eq_left, update_updateBlock_snoc _ _ hle]
    have hsnoc : Fin.snoc (fun j : Fin m => a (src j.castSucc)) (a (src (Fin.last m))) =
        fun j : Fin (m + 1) => a (src j) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rw [hsnoc]

private theorem freeVars_bindTuple_subset {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (src : Fin m → Fin k)
      (φ : InfinitaryFormula.{w, u, v} L k),
      (bindTuple dst m hle src φ).freeVars ⊆
        (φ.freeVars \ {i : Fin k | dst ≤ i.val ∧ i.val < dst + m}) ∪ Set.range src
  | 0, _, _, φ => by
    intro i hi
    exact Or.inl ⟨hi, fun h => by
      simp only [Set.mem_ofPred_eq, Nat.add_zero] at h
      omega⟩
  | m + 1, hle, src, φ => by
    intro i hi
    have hsub := freeVars_bindTuple_subset dst m (by omega) (fun j => src j.castSucc)
      (.ex ⟨dst + m, by omega⟩ (.equal ⟨dst + m, by omega⟩ (src (Fin.last m)) ⊓ φ)) hi
    rcases hsub with ⟨hi_ex, hi_out⟩ | ⟨j, rfl⟩
    · simp only [InfinitaryGenFormula.freeVars_ex, InfinitaryGenFormula.freeVars_min,
        InfinitaryGenFormula.freeVars_equal, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi_ex
      rcases hi_ex.1 with (rfl | rfl) | hiφ
      · exact absurd rfl hi_ex.2
      · exact Or.inr ⟨Fin.last m, rfl⟩
      · exact Or.inl (mem_sdiff_block_succ hle ⟨⟨hiφ, hi_ex.2⟩, hi_out⟩)
    · exact Or.inr ⟨j.castSucc, rfl⟩

/-- Two-phase non-aliasing call ([Libkin2004, §11.1, eq. (11.5)]): copies `src : Fin m → Fin k`
(all `< hi`) into temporary slots `[hi, hi + m)`, then into formal slots `[base, base + m)`, and
evaluates `φ`. -/
private def callBlock {L : Language.{u, v}} {k : ℕ} (base hi m : ℕ)
    (hbh : base + m ≤ hi) (hhk : hi + m ≤ k)
    (src : Fin m → Fin k) (φ : InfinitaryFormula.{w, u, v} L k) :
    InfinitaryFormula.{w, u, v} L k :=
  bindTuple hi m hhk src
    (bindTuple base m (by omega) (fun j : Fin m => ⟨hi + j.val, by omega⟩) φ)

private theorem realize_callBlock {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (base hi m : ℕ) (hbh : base + m ≤ hi) (hhk : hi + m ≤ k)
    (src : Fin m → Fin k) (hsrc : ∀ j, (src j).val < hi)
    (φ : InfinitaryFormula.{w, u, v} L k) (a : Fin k → M) :
    (callBlock base hi m hbh hhk src φ).Realize a ↔
      φ.Realize (updateBlock (updateBlock a hi (fun j => a (src j))) base
        (fun j => a (src j))) := by
  rw [callBlock, realize_bindTuple hi m hhk src (fun j h => by have := hsrc j; omega),
    realize_bindTuple base m (by omega) (fun j : Fin m => ⟨hi + j.val, by omega⟩)
      (fun j h => by dsimp only at h; omega)]
  have hcopy : (fun j : Fin m =>
      updateBlock a hi (fun j' => a (src j')) ⟨hi + j.val, by omega⟩) =
      fun j : Fin m => a (src j) :=
    funext fun j => updateBlock_in a hi (fun j' => a (src j')) j (by omega)
  rw [hcopy]

private theorem freeVars_callBlock_subset {L : Language.{u, v}} {k : ℕ}
    (base hi m : ℕ) (hbh : base + m ≤ hi) (hhk : hi + m ≤ k)
    (src : Fin m → Fin k) (φ : InfinitaryFormula.{w, u, v} L k)
    (hφ : ∀ i ∈ φ.freeVars, i.val < base + m) :
    (callBlock base hi m hbh hhk src φ).freeVars ⊆
      {i : Fin k | i.val < base} ∪ Set.range src := by
  intro i hmem
  rcases freeVars_bindTuple_subset hi m hhk src _ hmem with ⟨hin, hout⟩ | hrange
  · rcases freeVars_bindTuple_subset base m (by omega) _ φ hin with ⟨hiφ, hout_b⟩ | ⟨j, rfl⟩
    · have hlt := hφ i hiφ
      have hout' : ¬ (base ≤ i.val ∧ i.val < base + m) := hout_b
      exact Or.inl (Nat.lt_of_not_ge fun hge => hout' ⟨hge, hlt⟩)
    · exact absurd ⟨Nat.le_add_right hi j.val, Nat.add_lt_add_left j.isLt hi⟩ hout
  · exact Or.inr hrange

/-- Universal quantification over the contiguous block `[dst, dst + m)`. -/
private def forallBlock {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    (m : ℕ) → dst + m ≤ k →
      InfinitaryFormula.{w, u, v} L k → InfinitaryFormula.{w, u, v} L k
  | 0, _, φ => φ
  | m + 1, hle, φ => forallBlock dst m (by omega) (.all ⟨dst + m, by omega⟩ φ)

private theorem realize_forallBlock {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (φ : InfinitaryFormula.{w, u, v} L k) (a : Fin k → M),
      (forallBlock dst m hle φ).Realize a ↔ ∀ xs : Fin m → M, φ.Realize (updateBlock a dst xs)
  | 0, _, φ, a => by
    rw [forallBlock]
    refine ⟨fun h xs => by rwa [updateBlock_zero], fun h => ?_⟩
    simpa only [updateBlock_zero] using h Fin.elim0
  | m + 1, hle, φ, a => by
    rw [forallBlock, realize_forallBlock dst m (by omega)]
    simp only [InfinitaryGenFormula.realize_all, update_updateBlock_snoc _ _ hle]
    refine ⟨fun h xs => ?_, fun h xs c => h (Fin.snoc xs c)⟩
    simpa only [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last m))

private theorem mem_sdiff_block_zero {k dst : ℕ} {i : Fin k} {S : Set (Fin k)} (hi : i ∈ S) :
    i ∈ S \ {j : Fin k | dst ≤ j.val ∧ j.val < dst + 0} :=
  ⟨hi, fun h => by
    simp only [Set.mem_ofPred_eq, Nat.add_zero] at h
    omega⟩

private theorem freeVars_forallBlock_subset {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (φ : InfinitaryFormula.{w, u, v} L k),
      (forallBlock dst m hle φ).freeVars ⊆
        φ.freeVars \ {i : Fin k | dst ≤ i.val ∧ i.val < dst + m}
  | 0, _, _ => fun _ hi => mem_sdiff_block_zero hi
  | m + 1, hle, φ => fun _ hi =>
      mem_sdiff_block_succ hle <|
        (InfinitaryGenFormula.freeVars_all ⟨dst + m, by omega⟩ φ) ▸
          freeVars_forallBlock_subset dst m (by omega) (.all ⟨dst + m, by omega⟩ φ) hi

/-- Existential quantification over the contiguous block `[dst, dst + m)`. -/
private def existsBlock {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    (m : ℕ) → dst + m ≤ k →
      InfinitaryFormula.{w, u, v} L k → InfinitaryFormula.{w, u, v} L k
  | 0, _, φ => φ
  | m + 1, hle, φ => existsBlock dst m (by omega) (.ex ⟨dst + m, by omega⟩ φ)

private theorem realize_existsBlock {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (φ : InfinitaryFormula.{w, u, v} L k) (a : Fin k → M),
      (existsBlock dst m hle φ).Realize a ↔ ∃ xs : Fin m → M, φ.Realize (updateBlock a dst xs)
  | 0, _, φ, a => by
    rw [existsBlock]
    refine ⟨fun h => ⟨Fin.elim0, by rwa [updateBlock_zero]⟩, fun ⟨xs, h⟩ => ?_⟩
    rwa [updateBlock_zero] at h
  | m + 1, hle, φ, a => by
    rw [existsBlock, realize_existsBlock dst m (by omega)]
    simp only [InfinitaryGenFormula.realize_ex, update_updateBlock_snoc _ _ hle]
    exact ⟨fun ⟨xs, c, h⟩ => ⟨Fin.snoc xs c, h⟩,
      fun ⟨xs, h⟩ => ⟨Fin.init xs, xs (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

private theorem freeVars_existsBlock_subset {L : Language.{u, v}} {k : ℕ} (dst : ℕ) :
    ∀ (m : ℕ) (hle : dst + m ≤ k) (φ : InfinitaryFormula.{w, u, v} L k),
      (existsBlock dst m hle φ).freeVars ⊆
        φ.freeVars \ {i : Fin k | dst ≤ i.val ∧ i.val < dst + m}
  | 0, _, _ => fun _ hi => mem_sdiff_block_zero hi
  | m + 1, hle, φ => fun _ hi =>
      mem_sdiff_block_succ hle <|
        (InfinitaryGenFormula.freeVars_ex ⟨dst + m, by omega⟩ φ) ▸
          freeVars_existsBlock_subset dst m (by omega) (.ex ⟨dst + m, by omega⟩ φ) hi

/-- Pointwise equality between the contiguous blocks `[dst₁, dst₁ + m)` and `[dst₂, dst₂ + m)`. -/
private def eqBlock {L : Language.{u, v}} {k : ℕ} (dst₁ dst₂ : ℕ) :
    (m : ℕ) → dst₁ + m ≤ k → dst₂ + m ≤ k → InfinitaryFormula.{w, u, v} L k
  | 0, _, _ => ⊤
  | m + 1, h₁, h₂ =>
    eqBlock dst₁ dst₂ m (by omega) (by omega) ⊓
      .equal ⟨dst₁ + m, by omega⟩ ⟨dst₂ + m, by omega⟩

private theorem realize_eqBlock {L : Language.{u, v}} {k : ℕ} {M : Type z} [L.Structure M]
    (dst₁ dst₂ : ℕ) :
    ∀ (m : ℕ) (h₁ : dst₁ + m ≤ k) (h₂ : dst₂ + m ≤ k) (a : Fin k → M),
      (eqBlock.{w} (L := L) dst₁ dst₂ m h₁ h₂).Realize a ↔
        ∀ j : Fin m, a ⟨dst₁ + j.val, by omega⟩ = a ⟨dst₂ + j.val, by omega⟩
  | 0, _, _, _ => by
    simp only [eqBlock, InfinitaryGenFormula.realize_top, IsEmpty.forall_iff]
  | m + 1, h₁, h₂, a => by
    rw [eqBlock, InfinitaryGenFormula.realize_min, InfinitaryGenFormula.realize_equal,
      realize_eqBlock dst₁ dst₂ m (by omega) (by omega)]
    refine ⟨fun ⟨hprev, hlast⟩ j => ?_, fun h => ⟨fun j => h j.castSucc, h (Fin.last m)⟩⟩
    exact Fin.lastCases hlast (fun i => hprev i) j

private theorem freeVars_eqBlock_subset {L : Language.{u, v}} {k : ℕ} (dst₁ dst₂ : ℕ) :
    ∀ (m : ℕ) (h₁ : dst₁ + m ≤ k) (h₂ : dst₂ + m ≤ k) {i : Fin k},
      i ∈ (eqBlock.{w} (L := L) dst₁ dst₂ m h₁ h₂).freeVars →
        i.val < max (dst₁ + m) (dst₂ + m)
  | 0, _, _, _, hi => by
    simp only [eqBlock, InfinitaryGenFormula.freeVars_top, Set.mem_empty_iff_false] at hi
  | m + 1, h₁, h₂, i, hi => by
    simp only [eqBlock, InfinitaryGenFormula.freeVars_min, InfinitaryGenFormula.freeVars_equal,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hprev | rfl | rfl
    · have := freeVars_eqBlock_subset dst₁ dst₂ m (by omega) (by omega) hprev
      omega
    · dsimp only
      omega
    · dsimp only
      omega

private def bTermSlot {L : Language.{u, v}} [L.IsRelational] {α : Type w'} {k n : ℕ}
    (base : ℕ) (hle : base + n ≤ k) (fv : α → Fin k) (t : L.Term (α ⊕ Fin n)) : Fin k :=
  Sum.elim fv (fun j : Fin n => ⟨base + j.val, by omega⟩) (termVar t)

private theorem bTermSlot_lt {L : Language.{u, v}} [L.IsRelational] {α : Type w'} {k n : ℕ}
    (base : ℕ) (hle : base + n ≤ k) (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (t : L.Term (α ⊕ Fin n)) : (bTermSlot base hle fv t).val < base + n := by
  cases hx : termVar t with
  | inl x =>
    simp only [bTermSlot, hx, Sum.elim_inl]
    exact Nat.lt_of_lt_of_le (hfv x) (Nat.le_add_right base n)
  | inr j =>
    simp only [bTermSlot, hx, Sum.elim_inr]
    exact Nat.add_lt_add_left j.isLt base

private theorem bTermSlot_realize {L : Language.{u, v}} [L.IsRelational] {α : Type w'}
    {M : Type z} [L.Structure M] {k n : ℕ} (base : ℕ) (hle : base + n ≤ k)
    (fv : α → Fin k) (a : Fin k → M) (t : L.Term (α ⊕ Fin n)) :
    t.realize (Sum.elim (fun x => a (fv x)) (fun j : Fin n => a ⟨base + j.val, by omega⟩)) =
      a (bTermSlot base hle fv t) := by
  rw [realize_termVar]
  dsimp only [bTermSlot]
  cases termVar t <;> rfl

/-- Compile a relational Mathlib `BoundedFormula` into `InfinitaryFormula`, mapping free variables
through `fv` and bound variables `Fin n` to `[base, base + n)`. -/
private def compileFO {L : Language.{u, v}} [L.IsRelational] {α : Type w'} {k : ℕ}
    (base : ℕ) (fv : α → Fin k) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), base + n + quantifierRank φ ≤ k →
      InfinitaryFormula.{w, u, v} L k
  | _, .falsum, _ => ⊥
  | _, .equal t₁ t₂, hle =>
    .equal (bTermSlot base (by omega) fv t₁) (bTermSlot base (by omega) fv t₂)
  | _, .rel R ts, hle =>
    .rel R (fun j => bTermSlot base (by omega) fv (ts j))
  | _, .imp φ ψ, hle =>
    have h1 : quantifierRank φ ≤ quantifierRank (φ.imp ψ) := by
      rw [quantifierRank_imp]
      exact Nat.le_max_left _ _
    have h2 : quantifierRank ψ ≤ quantifierRank (φ.imp ψ) := by
      rw [quantifierRank_imp]
      exact Nat.le_max_right _ _
    (compileFO base fv φ (by omega)).imp (compileFO base fv ψ (by omega))
  | n, .all φ, hle =>
    have hdepth : quantifierRank φ.all = quantifierRank φ + 1 := quantifierRank_all φ
    .all ⟨base + n, by omega⟩ (compileFO base fv φ (by omega))

private theorem freeVars_compileFO_subset {L : Language.{u, v}} [L.IsRelational] {α : Type w'}
    {k : ℕ} (base : ℕ) (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (hle : base + n + quantifierRank φ ≤ k)
      {i : Fin k}, i ∈ (compileFO.{w} base fv φ hle).freeVars → i.val < base + n
  | _, .falsum, _, _, hi => by
    simp only [compileFO, InfinitaryGenFormula.freeVars_bot, Set.mem_empty_iff_false] at hi
  | n, .equal t₁ t₂, hle, i, hi => by
    simp only [compileFO, InfinitaryGenFormula.freeVars_equal, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact bTermSlot_lt base (by omega) fv hfv t₁
    · exact bTermSlot_lt base (by omega) fv hfv t₂
  | n, .rel R ts, hle, i, hi => by
    simp only [compileFO, InfinitaryGenFormula.freeVars_rel, Set.mem_range] at hi
    obtain ⟨j, rfl⟩ := hi
    exact bTermSlot_lt base (by omega) fv hfv (ts j)
  | _, .imp φ ψ, hle, i, hi => by
    simp only [compileFO, InfinitaryGenFormula.freeVars_imp, Set.mem_union] at hi
    exact hi.elim (freeVars_compileFO_subset base fv hfv φ _)
      (freeVars_compileFO_subset base fv hfv ψ _)
  | n, .all φ, hle, i, hi => by
    simp only [compileFO, InfinitaryGenFormula.freeVars_all, Set.mem_sdiff,
      Set.mem_singleton_iff] at hi
    have hlt := freeVars_compileFO_subset base fv hfv φ _ hi.1
    have hne : i.val ≠ base + n := fun h => hi.2 (Fin.ext h)
    omega

private theorem realize_compileFO {L : Language.{u, v}} [L.IsRelational] {α : Type w'}
    {M : Type z} [L.Structure M] {k : ℕ} (base : ℕ) (fv : α → Fin k)
    (hfv : ∀ x, (fv x).val < base) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (hle : base + n + quantifierRank φ ≤ k)
      (a : Fin k → M),
      (compileFO.{w} base fv φ hle).Realize a ↔
        φ.Realize (fun x => a (fv x)) (fun j : Fin n => a ⟨base + j.val, by omega⟩)
  | _, .falsum, _, _ => by
    rw [compileFO, InfinitaryGenFormula.realize_bot]
    exact Iff.rfl
  | n, .equal t₁ t₂, hle, a => by
    rw [compileFO, InfinitaryGenFormula.realize_equal]
    change _ ↔ t₁.realize _ = t₂.realize _
    rw [bTermSlot_realize base (by omega) fv a t₁, bTermSlot_realize base (by omega) fv a t₂]
  | n, .rel R ts, hle, a => by
    rw [compileFO, InfinitaryGenFormula.realize_rel]
    change _ ↔ RelMap R _
    rw [show (fun j => (ts j).realize _) = a ∘ fun j => bTermSlot base (by omega) fv (ts j) from
      funext fun j => bTermSlot_realize base (by omega) fv a (ts j)]
  | _, .imp φ ψ, hle, a => by
    simp only [compileFO, InfinitaryGenFormula.realize_imp, BoundedFormula.realize_imp,
      realize_compileFO base fv hfv φ, realize_compileFO base fv hfv ψ]
  | n, .all φ, hle, a => by
    have hbn : base + n < k := by
      rw [quantifierRank_all] at hle
      omega
    simp only [compileFO, InfinitaryGenFormula.realize_all, BoundedFormula.realize_all]
    refine forall_congr' fun c => ?_
    rw [realize_compileFO base fv hfv φ]
    have hfv_eq : (fun x => Function.update a ⟨base + n, hbn⟩ c (fv x)) =
        fun x => a (fv x) := funext fun x =>
      Function.update_of_ne (fun h => by
        have hv : (fv x).val = base + n := congrArg Fin.val h
        have := hfv x
        omega) c a
    have hxs_eq : (fun j : Fin (n + 1) =>
        Function.update a ⟨base + n, hbn⟩ c ⟨base + j.val, by omega⟩) =
        Fin.snoc (fun j : Fin n => a ⟨base + j.val, by omega⟩) c := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.val_last, Function.update_self, Fin.snoc_last]
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        have hne : (⟨base + i.val, by omega⟩ : Fin k) ≠ ⟨base + n, hbn⟩ := fun h => by
          have := Fin.mk.inj h
          omega
        exact Function.update_of_ne hne c a
    rw [hfv_eq, hxs_eq]

private def RelWalk {β : Type z} (R : β → β → Prop) : ℕ → β → β → Prop
  | 0, x, y => x = y
  | t + 1, x, y => ∃ z, R x z ∧ RelWalk R t z y

private theorem reflTransGen_iff_exists_relWalk {β : Type z} {R : β → β → Prop} {x y : β} :
    Relation.ReflTransGen R x y ↔ ∃ t : ℕ, RelWalk R t x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hxz _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, _, hxz, ht⟩
  · rintro ⟨t, ht⟩
    induction t generalizing x with
    | zero => exact ht ▸ .refl
    | succ t ih =>
      obtain ⟨z, hxz, hzy⟩ := ht
      exact .head hxz (ih hzy)

end Helpers

/-! ### Embedding `FO(PFP)` into `L^k_{∞ω}` (all structures) -/

namespace PFP

variable {L : Language.{u, v}}

/-- Syntax-determined variable watermark needed to compile an `FO(PFP)` formula starting at free
variable offset `base`. Independent of structure size. -/
@[expose] def infinitaryWidth : {Γ : List ℕ} → {α : Type w'} → PFP.Formula L Γ α → ℕ → ℕ
  | _, _, .ofFO ψ, base => base + quantifierRank ψ
  | _, _, .rel _ _, base => base
  | _, _, .neg ψ, base => infinitaryWidth ψ base
  | _, _, .conj ψ₁ ψ₂, base => max (infinitaryWidth ψ₁ base) (infinitaryWidth ψ₂ base)
  | _, _, .ex ψ, base => infinitaryWidth ψ (base + 1)
  | _, _, .op m body _, base => infinitaryWidth (body 0) (base + m) + m

/-- Every formula's variable watermark is at least its starting offset `base`. -/
theorem le_infinitaryWidth :
    {Γ : List ℕ} → {α : Type w'} → (φ : PFP.Formula L Γ α) → (base : ℕ) →
      base ≤ infinitaryWidth φ base
  | _, _, .ofFO _, base => Nat.le_add_right base _
  | _, _, .rel _ _, _ => le_rfl
  | _, _, .neg ψ, base => le_infinitaryWidth ψ base
  | _, _, .conj ψ₁ _, base => (le_infinitaryWidth ψ₁ base).trans (Nat.le_max_left _ _)
  | _, _, .ex ψ, base => (Nat.le_succ base).trans (le_infinitaryWidth ψ (base + 1))
  | _, _, .op m body _, base =>
      Nat.le_trans (Nat.le_add_right base m) <|
        Nat.le_trans (le_infinitaryWidth (body 0) (base + m)) (Nat.le_add_right _ m)

private def consMacro {k m : ℕ} {Γ : List ℕ}
    (head : (Fin m → Fin k) → InfinitaryFormula.{w, u, v} L k)
    (tail : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k) :
    ∀ {l}, Operator.RelVar (m :: Γ) l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k
  | _, .here => head
  | _, .there r => tail r

private def pfpBodyFv {α : Type w'} {k m : ℕ} (base : ℕ) (hbm : base + m ≤ k) (fv : α → Fin k) :
    α ⊕ Fin m → Fin k :=
  Sum.elim fv (fun j => ⟨base + j.val, by omega⟩)

private theorem pfpBodyFv_lt {α : Type w'} {k m : ℕ} (base : ℕ) (hbm : base + m ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base) :
    ∀ z, (pfpBodyFv base hbm fv z).val < base + m
  | .inl x => Nat.lt_of_lt_of_le (hfv x) (Nat.le_add_right base m)
  | .inr j => Nat.add_lt_add_left j.isLt base

private def compile [L.IsRelational] {k : ℕ} :
    {Γ : List ℕ} → {α : Type w'} → (φ : PFP.Formula L Γ α) → (base : ℕ) →
      infinitaryWidth φ base ≤ k →
      (α → Fin k) →
      (∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k) →
      InfinitaryFormula.{w, u, v} L k
  | _, _, .ofFO ψ, base, hle, fv, _ =>
    compileFO base fv ψ (by rw [Nat.add_zero]; exact hle)
  | _, _, .rel r ts, _, _, fv, mρ =>
    mρ r (fun j => fv (termVar (ts j)))
  | _, _, .neg ψ, base, hle, fv, mρ =>
    (compile ψ base hle fv mρ).not
  | _, _, .conj ψ₁ ψ₂, base, hle, fv, mρ =>
    have h1 : infinitaryWidth ψ₁ base ≤ k := (Nat.le_max_left _ _).trans hle
    have h2 : infinitaryWidth ψ₂ base ≤ k := (Nat.le_max_right _ _).trans hle
    compile ψ₁ base h1 fv mρ ⊓ compile ψ₂ base h2 fv mρ
  | _, _, .ex ψ, base, hle, fv, mρ =>
    have hb : base < k := by
      have := le_infinitaryWidth ψ (base + 1)
      dsimp only [infinitaryWidth] at hle
      omega
    let p : Fin k := ⟨base, hb⟩
    .ex p (compile ψ (base + 1) hle (Option.elim · p fv) mρ)
  | _, _, .op m body ts, base, hle, fv, mρ =>
    let hi := infinitaryWidth (body 0) (base + m)
    have hbh : base + m ≤ hi := le_infinitaryWidth (body 0) (base + m)
    have hhk : hi + m ≤ k := hle
    let stage : ℕ → InfinitaryFormula.{w, u, v} L k :=
      Nat.rec ⊥ fun _ prev =>
        compile (body 0) (base + m) (by omega) (pfpBodyFv (m := m) base (by omega) fv)
          (consMacro (fun args => callBlock base hi m hbh hhk args prev) mρ)
    .iSup fun t : ULift.{w} ℕ =>
      forallBlock base m (by omega) (iffFormula (stage (t.down + 1)) (stage t.down)) ⊓
        callBlock base hi m hbh hhk (fun j => fv (termVar (ts j))) (stage t.down)

private def pfpStage [L.IsRelational] {k : ℕ} {Γ : List ℕ} {α : Type w'} {m : ℕ}
    (body0 : PFP.Formula L (m :: Γ) (α ⊕ Fin m)) (base : ℕ)
    (hle : infinitaryWidth body0 (base + m) + m ≤ k) (fv : α → Fin k)
    (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k) :
    ℕ → InfinitaryFormula.{w, u, v} L k :=
  let hiW := infinitaryWidth body0 (base + m)
  have hbh : base + m ≤ hiW := le_infinitaryWidth body0 (base + m)
  Nat.rec ⊥ fun _ prev =>
    compile body0 (base + m) (by omega) (pfpBodyFv base (by omega) fv)
      (consMacro (fun args => callBlock base hiW m hbh hle args prev) mρ)

private theorem freeVars_compile_op_subset [L.IsRelational] {k : ℕ} {Γ : List ℕ} {α : Type w'}
    {m : ℕ} (body : Fin 1 → PFP.Formula L (m :: Γ) (α ⊕ Fin m)) (ts : Fin m → L.Term α)
    (base : ℕ) (hle : infinitaryWidth (.op m body ts) base ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
    (hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
      (∀ j, (args j).val < infinitaryWidth (.op m body ts) base) →
      (mρ r args).freeVars ⊆ {i : Fin k | i.val < base} ∪ Set.range args)
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth (body 0) base' ≤ k)
      (fv' : α ⊕ Fin m → Fin k) (_hfv' : ∀ z, (fv' z).val < base')
      (mρ' : ∀ {l}, Operator.RelVar (m :: Γ) l → (Fin l → Fin k) →
        InfinitaryFormula.{w, u, v} L k)
      (_hmρ' : ∀ {l} (r : Operator.RelVar (m :: Γ) l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth (body 0) base') →
        (mρ' r args).freeVars ⊆ {i : Fin k | i.val < base'} ∪ Set.range args)
      {i : Fin k}, i ∈ (compile.{w} (body 0) base' hle' fv' mρ').freeVars → i.val < base')
    {i : Fin k} (hi : i ∈ (compile.{w} (.op m body ts) base hle fv mρ).freeVars) :
    i.val < base := by
  set hiW := infinitaryWidth (body 0) (base + m)
  have hbh : base + m ≤ hiW := le_infinitaryWidth (body 0) (base + m)
  have hhk : hiW + m ≤ k := hle
  have hstage : ∀ t (j : Fin k), j ∈ (pfpStage.{w} (body 0) base hhk fv mρ t).freeVars →
      j.val < base + m := by
    intro t
    induction t with
    | zero =>
      intro j hj
      change j ∈ (⊥ : InfinitaryFormula.{w, u, v} L k).freeVars at hj
      rw [InfinitaryGenFormula.freeVars_bot] at hj
      exact False.elim hj
    | succ t iht =>
      intro j hj
      dsimp only [pfpStage] at hj
      refine ih (base + m) (by omega) (pfpBodyFv base (by omega) fv)
        (pfpBodyFv_lt base _ fv hfv) _ ?_ hj
      intro l r args hargs q hq
      cases r with
      | here =>
        exact (freeVars_callBlock_subset base hiW m hbh hhk args _ iht hq).imp
          (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right base m)) id
      | there r =>
        exact (hmρ r args (fun p => Nat.lt_of_lt_of_le (hargs p) (Nat.le_add_right hiW m)) hq).imp
          (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right base m)) id
  change i ∈ (InfinitaryGenFormula.iSup fun t : ULift.{w} ℕ =>
    forallBlock base m (by omega)
      (iffFormula (pfpStage.{w} (body 0) base hhk fv mρ (t.down + 1))
        (pfpStage.{w} (body 0) base hhk fv mρ t.down)) ⊓
      callBlock base hiW m hbh hhk (fun j => fv (termVar (ts j)))
        (pfpStage.{w} (body 0) base hhk fv mρ t.down)).freeVars at hi
  simp only [InfinitaryGenFormula.freeVars_iSup, Set.mem_iUnion, ULift.exists,
    InfinitaryGenFormula.freeVars_min, Set.mem_union] at hi
  obtain ⟨t, hfix | happ⟩ := hi
  · obtain ⟨hiff, hout⟩ := freeVars_forallBlock_subset base m (by omega) _ hfix
    rw [freeVars_iffFormula] at hiff
    have hlt : i.val < base + m := hiff.elim (hstage (t + 1) i) (hstage t i)
    have hout' : ¬ (base ≤ i.val ∧ i.val < base + m) := hout
    omega
  · rcases freeVars_callBlock_subset base hiW m hbh hhk _ _ (hstage t) happ with
      hlt | ⟨j, rfl⟩
    · exact hlt
    · exact hfv _

private theorem freeVars_compile_subset [L.IsRelational] {k : ℕ} {Γ : List ℕ} {α : Type w'}
    (φ : PFP.Formula L Γ α) :
    ∀ (base : ℕ) (hle : infinitaryWidth φ base ≤ k)
      (fv : α → Fin k) (_hfv : ∀ x, (fv x).val < base)
      (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
      (_hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth φ base) →
        (mρ r args).freeVars ⊆ {i : Fin k | i.val < base} ∪ Set.range args)
      {i : Fin k}, i ∈ (compile.{w} φ base hle fv mρ).freeVars → i.val < base := by
  induction φ with
  | ofFO ψ =>
    intro base hle fv hfv _ _ i hi
    simpa only [Nat.add_zero] using freeVars_compileFO_subset base fv hfv ψ _ hi
  | rel r ts =>
    intro base _ fv hfv mρ hmρ i hi
    rcases hmρ r (fun j => fv (termVar (ts j))) (fun j => hfv _) hi with hlt | ⟨j, rfl⟩
    · exact hlt
    · exact hfv _
  | neg ψ ih =>
    intro base hle fv hfv mρ hmρ i hi
    rw [compile, InfinitaryGenFormula.freeVars_not] at hi
    exact ih base hle fv hfv mρ hmρ hi
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro base hle fv hfv mρ hmρ i hi
    simp only [compile, InfinitaryGenFormula.freeVars_min, Set.mem_union] at hi
    rcases hi with hi | hi
    · exact ih₁ base ((Nat.le_max_left _ _).trans hle) fv hfv mρ
        (fun r args hargs => hmρ r args fun j =>
          Nat.lt_of_lt_of_le (hargs j) (Nat.le_max_left _ _)) hi
    · exact ih₂ base ((Nat.le_max_right _ _).trans hle) fv hfv mρ
        (fun r args hargs => hmρ r args fun j =>
          Nat.lt_of_lt_of_le (hargs j) (Nat.le_max_right _ _)) hi
  | ex ψ ih =>
    intro base hle fv hfv mρ hmρ i hi
    simp only [compile, InfinitaryGenFormula.freeVars_ex, Set.mem_sdiff,
      Set.mem_singleton_iff] at hi
    have hb : base < k := by
      have := le_infinitaryWidth ψ (base + 1)
      dsimp only [infinitaryWidth] at hle
      omega
    have hlt := ih (base + 1) hle _ (optionElim_slot_lt hb fv hfv) mρ
      (fun r args hargs j hj => (hmρ r args hargs hj).imp (fun h => Nat.lt_succ_of_lt h) id) hi.1
    have hne : i.val ≠ base := fun h => hi.2 (Fin.ext h)
    omega
  | @op _ _ m body ts ih =>
    intro base hle fv hfv mρ hmρ i hi
    exact freeVars_compile_op_subset body ts base hle fv hfv mρ hmρ (ih 0) hi

private theorem realize_compile_ex [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {Γ : List ℕ} {α : Type w'} (ψ : PFP.Formula L Γ (Option α))
    (base : ℕ) (hle : infinitaryWidth (.ex ψ) base ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
    (ρ : Operator.RelEnv Γ M) (a₀ : Fin k → M)
    (hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
      (∀ j, (args j).val < infinitaryWidth (.ex ψ) base) →
      ∀ a : Fin k → M, (∀ i : Fin k, i.val < base → a i = a₀ i) →
        ((mρ r args).Realize a ↔ (fun j => a (args j)) ∈ ρ r))
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth ψ base' ≤ k)
      (fv' : Option α → Fin k) (_hfv' : ∀ x, (fv' x).val < base')
      (mρ' : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
      (ρ' : Operator.RelEnv Γ M) (a₀' : Fin k → M)
      (_hmρ' : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth ψ base') →
        ∀ a : Fin k → M, (∀ i : Fin k, i.val < base' → a i = a₀' i) →
          ((mρ' r args).Realize a ↔ (fun j => a (args j)) ∈ ρ' r))
      (a : Fin k → M) (_ha : ∀ i : Fin k, i.val < base' → a i = a₀' i),
      (compile.{w} ψ base' hle' fv' mρ').Realize a ↔
        ψ.Realize PFP.interpretation ρ' (fun x => a₀' (fv' x)))
    (a : Fin k → M) (ha : ∀ i : Fin k, i.val < base → a i = a₀ i) :
    (compile.{w} (.ex ψ) base hle fv mρ).Realize a ↔
      (Operator.Formula.ex ψ).Realize PFP.interpretation ρ (fun x => a₀ (fv x)) := by
  have hb : base < k := by
    have := le_infinitaryWidth ψ (base + 1)
    dsimp only [infinitaryWidth] at hle
    omega
  let p : Fin k := ⟨base, hb⟩
  rw [compile, InfinitaryGenFormula.realize_ex, Operator.Formula.realize_ex]
  refine exists_congr fun c => ?_
  let a₀' := Function.update a₀ p c
  let a' := Function.update a p c
  have ha' : ∀ i : Fin k, i.val < base + 1 → a' i = a₀' i := fun i hi => by
    by_cases hip : i = p
    · subst hip
      simp only [a', a₀', Function.update_self]
    · have hne : i.val ≠ base := fun h => hip (Fin.ext h)
      simp only [a', a₀', Function.update_of_ne hip]
      exact ha i (by omega)
  have hmρ' : ∀ {l} (r : Operator.RelVar _ l) (args : Fin l → Fin k),
      (∀ j, (args j).val < infinitaryWidth ψ (base + 1)) →
      ∀ b : Fin k → M, (∀ i : Fin k, i.val < base + 1 → b i = a₀' i) →
        ((mρ r args).Realize b ↔ (fun j => b (args j)) ∈ ρ r) := fun r args hargs b hb' =>
    hmρ r args hargs b fun i hi => by
      have hip : i ≠ p := fun h => by
        have hv : i.val = base := congrArg Fin.val h
        omega
      simpa only [a₀', Function.update_of_ne hip] using hb' i (Nat.lt_succ_of_lt hi)
  rw [ih (base + 1) hle (Option.elim · p fv) (optionElim_slot_lt hb fv hfv) mρ ρ a₀' hmρ' a' ha',
    update_optionElim_eq hb fv hfv a₀ c]

private theorem realize_pfpStage [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {Γ : List ℕ} {α : Type w'} {m : ℕ} (body0 : PFP.Formula L (m :: Γ) (α ⊕ Fin m))
    (base : ℕ) (hle : infinitaryWidth body0 (base + m) + m ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
    (ρ : Operator.RelEnv Γ M) (a₀ : Fin k → M)
    (hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
      (∀ j, (args j).val < infinitaryWidth body0 (base + m) + m) →
      ∀ a : Fin k → M, (∀ i : Fin k, i.val < base → a i = a₀ i) →
        ((mρ r args).Realize a ↔ (fun j => a (args j)) ∈ ρ r))
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth body0 base' ≤ k)
      (fv' : α ⊕ Fin m → Fin k) (_hfv' : ∀ z, (fv' z).val < base')
      (mρ' : ∀ {l}, Operator.RelVar (m :: Γ) l → (Fin l → Fin k) →
        InfinitaryFormula.{w, u, v} L k)
      (ρ' : Operator.RelEnv (m :: Γ) M) (a₀' : Fin k → M)
      (_hmρ' : ∀ {l} (r : Operator.RelVar (m :: Γ) l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth body0 base') →
        ∀ a : Fin k → M, (∀ i : Fin k, i.val < base' → a i = a₀' i) →
          ((mρ' r args).Realize a ↔ (fun j => a (args j)) ∈ ρ' r))
      (a : Fin k → M) (_ha : ∀ i : Fin k, i.val < base' → a i = a₀' i),
      (compile.{w} body0 base' hle' fv' mρ').Realize a ↔
        body0.Realize PFP.interpretation ρ' (fun z => a₀' (fv' z))) :
    ∀ t (b : Fin k → M), (∀ i : Fin k, i.val < base → b i = a₀ i) →
      ((pfpStage.{w} body0 base hle fv mρ t).Realize b ↔
        (fun j : Fin m => b ⟨base + j.val,
          by have := le_infinitaryWidth body0 (base + m); omega⟩) ∈
          (PFP.step body0 ρ (fun x => a₀ (fv x)))^[t] ∅) := by
  set hiW := infinitaryWidth body0 (base + m)
  have hbh : base + m ≤ hiW := le_infinitaryWidth body0 (base + m)
  intro t
  induction t with
  | zero =>
    intro b _
    change (⊥ : InfinitaryFormula.{w, u, v} L k).Realize b ↔ _
    simp only [InfinitaryGenFormula.realize_bot, Function.iterate_zero, id_eq,
      Set.mem_empty_iff_false]
  | succ t iht =>
    intro b hb
    rw [Function.iterate_succ_apply']
    dsimp only [pfpStage]
    refine (ih (base + m) (by omega) (pfpBodyFv base (by omega) fv)
      (pfpBodyFv_lt base _ fv hfv) _
      (ScopedEnv.cons ((PFP.step body0 ρ (fun x => a₀ (fv x)))^[t] ∅) ρ) b ?_ b
      fun _ _ => rfl).trans ?_
    · intro l r args hargs b' hb'
      cases r with
      | here =>
        rw [consMacro, realize_callBlock base hiW m hbh hle args hargs _ b']
        refine (iht _ fun i hi => ?_).trans ?_
        · rw [updateBlock_lt _ _ _ hi, updateBlock_lt _ _ _ (by omega), hb' i (by omega), hb i hi]
        · have hslot : (fun j : Fin m =>
              updateBlock (updateBlock b' hiW fun j' => b' (args j')) base
                (fun j' => b' (args j')) ⟨base + j.val, by omega⟩) =
              fun j : Fin m => b' (args j) :=
            funext fun j => updateBlock_in _ base _ j (by omega)
          rw [hslot]
          rfl
      | there r =>
        exact hmρ r args (fun j => Nat.lt_of_lt_of_le (hargs j) (Nat.le_add_right hiW m)) b'
          fun i hi => (hb' i (by omega)).trans (hb i hi)
    · have hv_eq : (fun z => b (pfpBodyFv base (by omega) fv z)) =
          Sum.elim (fun x => a₀ (fv x)) (fun j : Fin m => b ⟨base + j.val, by omega⟩) := by
        funext z
        cases z with
        | inl x => exact hb (fv x) (hfv x)
        | inr j => rfl
      rw [hv_eq]
      rfl

private theorem realize_compile_op [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {Γ : List ℕ} {α : Type w'} {m : ℕ}
    (body : Fin 1 → PFP.Formula L (m :: Γ) (α ⊕ Fin m)) (ts : Fin m → L.Term α)
    (base : ℕ) (hle : infinitaryWidth (.op m body ts) base ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
    (ρ : Operator.RelEnv Γ M) (a₀ : Fin k → M)
    (hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
      (∀ j, (args j).val < infinitaryWidth (.op m body ts) base) →
      ∀ a : Fin k → M, (∀ i : Fin k, i.val < base → a i = a₀ i) →
        ((mρ r args).Realize a ↔ (fun j => a (args j)) ∈ ρ r))
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth (body 0) base' ≤ k)
      (fv' : α ⊕ Fin m → Fin k) (_hfv' : ∀ z, (fv' z).val < base')
      (mρ' : ∀ {l}, Operator.RelVar (m :: Γ) l → (Fin l → Fin k) →
        InfinitaryFormula.{w, u, v} L k)
      (ρ' : Operator.RelEnv (m :: Γ) M) (a₀' : Fin k → M)
      (_hmρ' : ∀ {l} (r : Operator.RelVar (m :: Γ) l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth (body 0) base') →
        ∀ a : Fin k → M, (∀ i : Fin k, i.val < base' → a i = a₀' i) →
          ((mρ' r args).Realize a ↔ (fun j => a (args j)) ∈ ρ' r))
      (a : Fin k → M) (_ha : ∀ i : Fin k, i.val < base' → a i = a₀' i),
      (compile.{w} (body 0) base' hle' fv' mρ').Realize a ↔
        (body 0).Realize PFP.interpretation ρ' (fun z => a₀' (fv' z)))
    (a : Fin k → M) (ha : ∀ i : Fin k, i.val < base → a i = a₀ i) :
    (compile.{w} (.op m body ts) base hle fv mρ).Realize a ↔
      (Operator.Formula.op m body ts).Realize PFP.interpretation ρ (fun x => a₀ (fv x)) := by
  have hop : (Operator.Formula.op m body ts).Realize PFP.interpretation ρ (fun x => a₀ (fv x)) ↔
      (PFP.pfp (body 0) ts).Realize PFP.interpretation ρ (fun x => a₀ (fv x)) := by
    refine iff_of_eq (congrArg (fun f : PFP.Formula L Γ α =>
      f.Realize PFP.interpretation ρ _) ?_)
    unfold PFP.pfp
    congr 1 with i : 1
    rw [Subsingleton.elim i 0]
  set hiW := infinitaryWidth (body 0) (base + m)
  have hbh : base + m ≤ hiW := le_infinitaryWidth (body 0) (base + m)
  have hhk : hiW + m ≤ k := hle
  let F := PFP.step (body 0) ρ (fun x => a₀ (fv x))
  have hstage := realize_pfpStage (body 0) base hhk fv hfv mρ ρ a₀ hmρ ih
  rw [hop, PFP.realize_pfp]
  change (InfinitaryGenFormula.iSup fun t : ULift.{w} ℕ =>
    forallBlock base m (by omega)
      (iffFormula (pfpStage.{w} (body 0) base hhk fv mρ (t.down + 1))
        (pfpStage.{w} (body 0) base hhk fv mρ t.down)) ⊓
      callBlock base hiW m hbh hhk (fun j => fv (termVar (ts j)))
        (pfpStage.{w} (body 0) base hhk fv mρ t.down)).Realize a ↔ _
  simp only [InfinitaryGenFormula.realize_iSup, ULift.exists, InfinitaryGenFormula.realize_min,
    pfpVal, Set.mem_ofPred_eq]
  refine exists_congr fun t => and_congr ?_ ?_
  · rw [realize_forallBlock base m (by omega)]
    have hiff (xs : Fin m → M) :
        (iffFormula (pfpStage.{w} (body 0) base hhk fv mρ (t + 1))
          (pfpStage.{w} (body 0) base hhk fv mρ t)).Realize (updateBlock a base xs) ↔
          (xs ∈ F^[t + 1] ∅ ↔ xs ∈ F^[t] ∅) := by
      rw [realize_iffFormula]
      have hlt : ∀ i : Fin k, i.val < base → updateBlock a base xs i = a₀ i := fun i hi =>
        (updateBlock_lt a base xs hi).trans (ha i hi)
      have hxs : (fun j : Fin m => updateBlock a base xs ⟨base + j.val, by omega⟩) = xs :=
        funext fun j => updateBlock_in a base xs j (by omega)
      rw [hstage (t + 1) _ hlt, hstage t _ hlt, hxs]
    simp_rw [hiff]
    exact Set.ext_iff.symm
  · rw [realize_callBlock base hiW m hbh hhk (fun j => fv (termVar (ts j)))
      (fun j => by have := hfv (termVar (ts j)); omega)]
    have hlt : ∀ i : Fin k, i.val < base →
        updateBlock (updateBlock a hiW fun j => a (fv (termVar (ts j)))) base
          (fun j => a (fv (termVar (ts j)))) i = a₀ i := fun i hi => by
      rw [updateBlock_lt _ _ _ hi, updateBlock_lt _ _ _ (by omega), ha i hi]
    rw [hstage t _ hlt]
    have hargs : (fun j : Fin m =>
        updateBlock (updateBlock a hiW fun j' => a (fv (termVar (ts j')))) base
          (fun j' => a (fv (termVar (ts j')))) ⟨base + j.val, by omega⟩) =
        fun j : Fin m => (ts j).realize (fun x => a₀ (fv x)) := by
      funext j
      rw [updateBlock_in _ base _ j (by omega), realize_termVar, ha _ (hfv _)]
    rw [hargs]

private theorem realize_compile [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {Γ : List ℕ} {α : Type w'} (φ : PFP.Formula L Γ α) :
    ∀ (base : ℕ) (hle : infinitaryWidth φ base ≤ k)
      (fv : α → Fin k) (_hfv : ∀ x, (fv x).val < base)
      (mρ : ∀ {l}, Operator.RelVar Γ l → (Fin l → Fin k) → InfinitaryFormula.{w, u, v} L k)
      (ρ : Operator.RelEnv Γ M) (a₀ : Fin k → M)
      (_hmρ : ∀ {l} (r : Operator.RelVar Γ l) (args : Fin l → Fin k),
        (∀ j, (args j).val < infinitaryWidth φ base) →
        ∀ a : Fin k → M, (∀ i : Fin k, i.val < base → a i = a₀ i) →
          ((mρ r args).Realize a ↔ (fun j => a (args j)) ∈ ρ r))
      (a : Fin k → M) (_ha : ∀ i : Fin k, i.val < base → a i = a₀ i),
      (compile.{w} φ base hle fv mρ).Realize a ↔
        φ.Realize PFP.interpretation ρ (fun x => a₀ (fv x)) := by
  induction φ with
  | ofFO ψ =>
    intro base hle fv hfv _ _ a₀ _ a ha
    rw [compile, realize_compileFO base fv hfv ψ]
    have hfv_eq : (fun x => a (fv x)) = fun x => a₀ (fv x) := funext fun x => ha (fv x) (hfv x)
    rw [hfv_eq]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | rel r ts =>
    intro base _ fv hfv mρ ρ a₀ hmρ a ha
    rw [compile, hmρ r (fun j => fv (termVar (ts j))) (fun j => hfv _) a ha,
      Operator.Formula.realize_rel]
    have hargs : (fun j => a (fv (termVar (ts j)))) =
        fun j => (ts j).realize (fun x => a₀ (fv x)) := by
      funext j
      rw [realize_termVar, ha _ (hfv _)]
    rw [hargs]
  | neg ψ ih =>
    intro base hle fv hfv mρ ρ a₀ hmρ a ha
    rw [compile, InfinitaryGenFormula.realize_not, Operator.Formula.realize_neg]
    exact not_congr (ih base hle fv hfv mρ ρ a₀ hmρ a ha)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro base hle fv hfv mρ ρ a₀ hmρ a ha
    rw [compile, InfinitaryGenFormula.realize_min, Operator.Formula.realize_conj]
    exact and_congr
      (ih₁ base ((Nat.le_max_left _ _).trans hle) fv hfv mρ ρ a₀
        (fun r args hargs => hmρ r args fun j =>
          Nat.lt_of_lt_of_le (hargs j) (Nat.le_max_left _ _)) a ha)
      (ih₂ base ((Nat.le_max_right _ _).trans hle) fv hfv mρ ρ a₀
        (fun r args hargs => hmρ r args fun j =>
          Nat.lt_of_lt_of_le (hargs j) (Nat.le_max_right _ _)) a ha)
  | ex ψ ih =>
    intro base hle fv hfv mρ ρ a₀ hmρ a ha
    exact realize_compile_ex ψ base hle fv hfv mρ ρ a₀ hmρ ih a ha
  | @op _ _ m body ts ih =>
    intro base hle fv hfv mρ ρ a₀ hmρ a ha
    exact realize_compile_op body ts base hle fv hfv mρ ρ a₀ hmρ (ih 0) a ha

/-- Embed an open `FO(PFP)` formula with `r` free variables into `L^k_{∞ω}`, where
`k = infinitaryWidth φ r` depends only on the syntax of `φ` ([Libkin2004, §11.1, Theorem 11.2]). -/
def toInfinitary [L.IsRelational] {r : ℕ} (φ : PFP.Formula L [] (Fin r)) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ r) :=
  compile φ r le_rfl
    (fun j : Fin r => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩)
    (fun r => nomatch r)

/-- Every free variable of `PFP.toInfinitary φ` has index `< r`. -/
theorem freeVars_toInfinitary_subset [L.IsRelational] {r : ℕ} (φ : PFP.Formula L [] (Fin r)) :
    (toInfinitary.{w} φ).freeVars ⊆ {i | i.val < r} :=
  fun _ hi => freeVars_compile_subset φ r le_rfl _ (fun j => j.isLt) _ (fun r => nomatch r) hi

/-- **Truth preservation for `FO(PFP) ↪ L^k_{∞ω}` (open formulas, all structures)**
([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2]). -/
theorem realize_toInfinitary [L.IsRelational] {M : Type z} [L.Structure M] {r : ℕ}
    (φ : PFP.Formula L [] (Fin r)) (a : Fin (infinitaryWidth φ r) → M) :
    (toInfinitary.{w} φ).Realize a ↔
      φ.Realize PFP.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩) :=
  realize_compile φ r le_rfl _ (fun j => j.isLt) _ ScopedEnv.empty a
    (fun r => nomatch r) a (fun _ _ => rfl)

/-- Embed a closed `FO(PFP)` sentence (`α = Empty`) into `L^k_{∞ω}`, with
`k = infinitaryWidth φ 0` determined solely by the syntax of `φ` (and `k = 0` for
quantifier-free / nullary-only sentences, so even empty structures admit an assignment). -/
def toInfinitarySentence [L.IsRelational] (φ : PFP.Formula L [] Empty) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ 0) :=
  compile φ 0 le_rfl Empty.elim (fun r => nomatch r)

/-- The translation of a closed `FO(PFP)` sentence is closed (`freeVars = ∅`). -/
@[simp] theorem freeVars_toInfinitarySentence [L.IsRelational] (φ : PFP.Formula L [] Empty) :
    (toInfinitarySentence.{w} φ).freeVars = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  exact Nat.not_lt_zero i.val
    (freeVars_compile_subset φ 0 le_rfl Empty.elim (fun x => x.elim) _ (fun r => nomatch r) hi)

/-- **Truth preservation for `FO(PFP) ↪ L^k_{∞ω}` (sentences, all structures)**
([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2]). Holds on both finite and infinite
structures (and on empty structures when `infinitaryWidth φ 0 = 0`, where `a = Fin.elim0`). -/
theorem realize_toInfinitarySentence [L.IsRelational] {M : Type z} [L.Structure M]
    (φ : PFP.Formula L [] Empty) (a : Fin (infinitaryWidth φ 0) → M) :
    (toInfinitarySentence.{w} φ).Realize a ↔
      φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  refine (realize_compile φ 0 le_rfl Empty.elim (fun x => x.elim) _ ScopedEnv.empty a
    (fun r => nomatch r) a (fun _ _ => rfl)).trans ?_
  exact iff_of_eq (congrArg (φ.Realize (M := M) PFP.interpretation ScopedEnv.empty)
    (Subsingleton.elim _ _))

end PFP

/-! ### Embedding `FO(LFP)` into `L^k_{∞ω}` (all finite structures) -/

namespace LFP

variable {L : Language.{u, v}}

/-- Syntax-determined variable budget for embedding an `FO(LFP)` formula into `L^k_{∞ω}`,
reusing `PFP.infinitaryWidth`. -/
@[expose] def infinitaryWidth {Γ : List ℕ} {α : Type w'} (φ : LFP.Formula L Γ α) (base : ℕ) : ℕ :=
  PFP.infinitaryWidth φ.val base

/-- Every formula's variable watermark is at least its starting offset `base`. -/
theorem le_infinitaryWidth {Γ : List ℕ} {α : Type w'} (φ : LFP.Formula L Γ α) (base : ℕ) :
    base ≤ infinitaryWidth φ base :=
  PFP.le_infinitaryWidth φ.val base

/-- Embed an open checked `FO(LFP)` formula into `L^k_{∞ω}` ([Libkin2004, §11.1, Theorem 11.2]). -/
def toInfinitary [L.IsRelational] {r : ℕ} (φ : LFP.Formula L [] (Fin r)) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ r) :=
  PFP.toInfinitary φ.val

/-- Every free variable of `LFP.toInfinitary φ` has index `< r`. -/
theorem freeVars_toInfinitary_subset [L.IsRelational] {r : ℕ} (φ : LFP.Formula L [] (Fin r)) :
    (toInfinitary.{w} φ).freeVars ⊆ {i | i.val < r} :=
  PFP.freeVars_toInfinitary_subset φ.val

/-- **Truth preservation for `FO(LFP) ↪ L^k_{∞ω}` (open formulas, all finite structures)**
([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2]). -/
theorem realize_toInfinitary [L.IsRelational] {M : Type z} [L.Structure M] [Finite M] {r : ℕ}
    (φ : LFP.Formula L [] (Fin r)) (a : Fin (infinitaryWidth φ r) → M) :
    (toInfinitary.{w} φ).Realize a ↔
      φ.Realize ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩) :=
  (PFP.realize_toInfinitary φ.val a).trans
    (PFP.realize_lfp_eq_pfp φ.val φ.property _ _).symm

/-- Embed a closed checked `FO(LFP)` sentence (`α = Empty`) into `L^k_{∞ω}`. -/
def toInfinitarySentence [L.IsRelational] (φ : LFP.Formula L [] Empty) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ 0) :=
  PFP.toInfinitarySentence φ.val

/-- The translation of a closed `FO(LFP)` sentence is closed (`freeVars = ∅`). -/
@[simp] theorem freeVars_toInfinitarySentence [L.IsRelational] (φ : LFP.Formula L [] Empty) :
    (toInfinitarySentence.{w} φ).freeVars = ∅ :=
  PFP.freeVars_toInfinitarySentence φ.val

/-- **Truth preservation for `FO(LFP) ↪ L^k_{∞ω}` (sentences, all finite structures)**
([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2]). -/
theorem realize_toInfinitarySentence [L.IsRelational] {M : Type z} [L.Structure M] [Finite M]
    (φ : LFP.Formula L [] Empty) (a : Fin (infinitaryWidth φ 0) → M) :
    (toInfinitarySentence.{w} φ).Realize a ↔
      φ.Realize (M := M) ScopedEnv.empty Empty.elim :=
  (PFP.realize_toInfinitarySentence φ.val a).trans
    (PFP.realize_lfp_eq_pfp φ.val φ.property _ _).symm

end LFP

/-! ### Embedding `FO(TC)` into `L^k_{∞ω}` via `3r`-pebble sliding composition (all structures) -/

namespace TC

variable {L : Language.{u, v}}

/-- Syntax-determined variable watermark for embedding an `FO(TC)` formula into `L^k_{∞ω}`. A
width-`r` (`r ≥ 1`) closure allocates `3 * r` sliding pebbles; width `0` needs no extra pebbles. -/
@[expose] def infinitaryWidth : {Γ : List ℕ} → {α : Type w'} →
    Operator.Formula L TC.shape Γ α → ℕ → ℕ
  | _, _, .ofFO ψ, base => base + quantifierRank ψ
  | _, _, .rel _ _, base => base
  | _, _, .neg ψ, base => infinitaryWidth ψ base
  | _, _, .conj ψ₁ ψ₂, base => max (infinitaryWidth ψ₁ base) (infinitaryWidth ψ₂ base)
  | _, _, .ex ψ, base => infinitaryWidth ψ (base + 1)
  | _, _, .op 0 _ _, base => base
  | _, _, .op (m + 1) body _, base => infinitaryWidth (body (0 : Fin 1)) (base + 3 * (m + 1))

/-- Every `FO(TC)` formula's variable watermark is at least its starting offset `base`. -/
theorem le_infinitaryWidth :
    {Γ : List ℕ} → {α : Type w'} → (φ : Operator.Formula L TC.shape Γ α) → (base : ℕ) →
      base ≤ infinitaryWidth φ base
  | _, _, .ofFO _, base => Nat.le_add_right base _
  | _, _, .rel _ _, _ => le_rfl
  | _, _, .neg ψ, base => le_infinitaryWidth ψ base
  | _, _, .conj ψ₁ _, base => (le_infinitaryWidth ψ₁ base).trans (Nat.le_max_left _ _)
  | _, _, .ex ψ, base => (Nat.le_succ base).trans (le_infinitaryWidth ψ (base + 1))
  | _, _, .op 0 _ _, _ => le_rfl
  | _, _, .op (m + 1) body _, base =>
      Nat.le_trans (Nat.le_add_right base (3 * (m + 1)))
        (le_infinitaryWidth (body (0 : Fin 1)) (base + 3 * (m + 1)))

private def reachStep {k : ℕ} (base r : ℕ) (h3 : base + 3 * r ≤ k)
    (bodyInf : InfinitaryFormula.{w, u, v} L k) : ℕ → InfinitaryFormula.{w, u, v} L k
  | 0 => eqBlock base (base + r) r (by omega) (by omega)
  | t + 1 =>
    existsBlock (base + 2 * r) r (by omega)
      (bodyInf ⊓
        bindTuple base r (by omega) (fun j : Fin r => ⟨base + 2 * r + j.val, by omega⟩)
          (reachStep base r h3 bodyInf t))

private theorem freeVars_reachStep_subset {k : ℕ} (base r : ℕ) (h3 : base + 3 * r ≤ k)
    (bodyInf : InfinitaryFormula.{w, u, v} L k)
    (hbody : ∀ i ∈ bodyInf.freeVars, i.val < base + 3 * r) :
    ∀ t (i : Fin k), i ∈ (reachStep base r h3 bodyInf t).freeVars → i.val < base + 2 * r
  | 0, i, hi => by
    have := freeVars_eqBlock_subset base (base + r) r (by omega) (by omega) hi
    omega
  | t + 1, i, hi => by
    obtain ⟨hin, hout⟩ := freeVars_existsBlock_subset (base + 2 * r) r (by omega) _ hi
    simp only [InfinitaryGenFormula.freeVars_min, Set.mem_union] at hin
    have hout' : ¬ (base + 2 * r ≤ i.val ∧ i.val < base + 2 * r + r) := hout
    rcases hin with hbi | hrec
    · have := hbody i hbi
      omega
    · rcases freeVars_bindTuple_subset base r (by omega) _ _ hrec with ⟨hi', _⟩ | ⟨j, rfl⟩
      · exact freeVars_reachStep_subset base r h3 bodyInf hbody t i hi'
      · exact absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt (base + 2 * r)⟩ hout'

private theorem realize_reachStep {M : Type z} [L.Structure M] {k : ℕ} (base r : ℕ)
    (h3 : base + 3 * r ≤ k) (bodyInf : InfinitaryFormula.{w, u, v} L k)
    (a₀ : Fin k → M) (R : (Fin r → M) → (Fin r → M) → Prop)
    (hbody : ∀ b : Fin k → M, (∀ i : Fin k, i.val < base → b i = a₀ i) →
      (bodyInf.Realize b ↔
        R (fun j : Fin r => b ⟨base + j.val, by omega⟩)
          (fun j : Fin r => b ⟨base + 2 * r + j.val, by omega⟩))) :
    ∀ t (b : Fin k → M), (∀ i : Fin k, i.val < base → b i = a₀ i) →
      ((reachStep base r h3 bodyInf t).Realize b ↔
        RelWalk R t (fun j : Fin r => b ⟨base + j.val, by omega⟩)
          (fun j : Fin r => b ⟨base + r + j.val, by omega⟩))
  | 0, _, _ => by
    rw [reachStep, realize_eqBlock, RelWalk, funext_iff]
  | t + 1, b, hb => by
    rw [reachStep, realize_existsBlock (base + 2 * r) r (by omega), RelWalk]
    refine exists_congr fun zs => ?_
    rw [InfinitaryGenFormula.realize_min]
    set b₁ := updateBlock b (base + 2 * r) zs
    have hb₁ : ∀ i : Fin k, i.val < base → b₁ i = a₀ i := fun i hi =>
      (updateBlock_lt b (base + 2 * r) zs (by omega)).trans (hb i hi)
    have hxs : (fun j : Fin r => b₁ ⟨base + j.val, by omega⟩) =
        fun j : Fin r => b ⟨base + j.val, by omega⟩ :=
      funext fun j => updateBlock_lt b (base + 2 * r) zs (by dsimp only; omega)
    have hys : (fun j : Fin r => b₁ ⟨base + r + j.val, by omega⟩) =
        fun j : Fin r => b ⟨base + r + j.val, by omega⟩ :=
      funext fun j => updateBlock_lt b (base + 2 * r) zs (by dsimp only; omega)
    have hzs : (fun j : Fin r => b₁ ⟨base + 2 * r + j.val, by omega⟩) = zs :=
      funext fun j => updateBlock_in b (base + 2 * r) zs j (by omega)
    refine and_congr ?_ ?_
    · rw [hbody b₁ hb₁, hxs, hzs]
    · rw [realize_bindTuple base r (by omega) (fun j : Fin r => ⟨base + 2 * r + j.val, by omega⟩)
        (fun j h => by dsimp only at h; omega)]
      have hb₂ : ∀ i : Fin k, i.val < base →
          updateBlock b₁ base (fun j : Fin r => b₁ ⟨base + 2 * r + j.val, by omega⟩) i = a₀ i :=
        fun i hi => (updateBlock_lt b₁ base _ hi).trans (hb₁ i hi)
      rw [realize_reachStep base r h3 bodyInf a₀ R hbody t _ hb₂]
      have hleft : (fun j : Fin r =>
          updateBlock b₁ base (fun j' : Fin r => b₁ ⟨base + 2 * r + j'.val, by omega⟩)
            ⟨base + j.val, by omega⟩) = zs := by
        funext j
        rw [updateBlock_in b₁ base _ j (by omega)]
        exact updateBlock_in b (base + 2 * r) zs j (by omega)
      have hright : (fun j : Fin r =>
          updateBlock b₁ base (fun j' : Fin r => b₁ ⟨base + 2 * r + j'.val, by omega⟩)
            ⟨base + r + j.val, by omega⟩) =
          fun j : Fin r => b ⟨base + r + j.val, by omega⟩ := by
        funext j
        rw [updateBlock_out b₁ base _ (by dsimp only; omega)]
        exact updateBlock_lt b (base + 2 * r) zs (by dsimp only; omega)
      rw [hleft, hright]

private def bodyFv {α : Type w'} {k : ℕ} (base r : ℕ) (h3 : base + 3 * r ≤ k)
    (fv : α → Fin k) : α ⊕ Fin (2 * r) → Fin k :=
  Sum.elim fv
    (TC.pair (fun j : Fin r => (⟨base + j.val, by omega⟩ : Fin k))
      (fun j : Fin r => (⟨base + 2 * r + j.val, by omega⟩ : Fin k)))

private theorem bodyFv_lt {α : Type w'} {k : ℕ} (base r : ℕ) (h3 : base + 3 * r ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base) (z : α ⊕ Fin (2 * r)) :
    (bodyFv base r h3 fv z).val < base + 3 * r := by
  rcases z with x | j
  · exact Nat.lt_of_lt_of_le (hfv x) (Nat.le_add_right _ _)
  · simp only [bodyFv, Sum.elim_inr, TC.pair]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (Nat.two_mul r) j)
    · simp only [Fin.append_left, Fin.val_mk]
      omega
    · simp only [Fin.append_right, Fin.val_mk]
      omega

private def compile [L.IsRelational] {k : ℕ} :
    {Γ : List ℕ} → {α : Type w'} → (φ : Operator.Formula L TC.shape Γ α) → Γ = [] →
      (base : ℕ) → infinitaryWidth φ base ≤ k → (α → Fin k) →
      InfinitaryFormula.{w, u, v} L k
  | _, _, .ofFO ψ, _, base, hle, fv =>
    compileFO base fv ψ (by rw [Nat.add_zero]; exact hle)
  | _, _, .rel r _, hΓ, _, _, _ => by
    subst hΓ
    exact nomatch r
  | _, _, .neg ψ, hΓ, base, hle, fv =>
    (compile ψ hΓ base hle fv).not
  | _, _, .conj ψ₁ ψ₂, hΓ, base, hle, fv =>
    compile ψ₁ hΓ base ((Nat.le_max_left _ _).trans hle) fv ⊓
      compile ψ₂ hΓ base ((Nat.le_max_right _ _).trans hle) fv
  | _, _, .ex ψ, hΓ, base, hle, fv =>
    have hb : base < k := by
      have := le_infinitaryWidth ψ (base + 1)
      dsimp only [infinitaryWidth] at hle
      omega
    let p : Fin k := ⟨base, hb⟩
    .ex p (compile ψ hΓ (base + 1) hle (Option.elim · p fv))
  | _, _, .op 0 _ _, _, _, _, _ => ⊤
  | _, _, .op (m + 1) body ts, hΓ, base, hle, fv =>
    let r := m + 1
    have h3 : base + 3 * r ≤ k :=
      (le_infinitaryWidth (body (0 : Fin 1)) (base + 3 * r)).trans hle
    let bodyInf := compile (body (0 : Fin 1)) hΓ (base + 3 * r) hle (bodyFv base r h3 fv)
    bindTuple base (2 * r) (by omega) (fun j : Fin (2 * r) => fv (termVar (ts j)))
      (.iSup fun t : ULift.{w} ℕ => reachStep base r h3 bodyInf t.down)

private theorem freeVars_compile_op_subset [L.IsRelational] {k : ℕ} {Γ : List ℕ} {α : Type w'}
    {m : ℕ} (body : Fin 1 → Operator.Formula L TC.shape Γ (α ⊕ Fin (2 * (m + 1))))
    (ts : Fin (2 * (m + 1)) → L.Term α) (hΓ : Γ = []) (base : ℕ)
    (hle : infinitaryWidth (.op (m + 1) body ts) base ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth (body (0 : Fin 1)) base' ≤ k)
      (fv' : α ⊕ Fin (2 * (m + 1)) → Fin k) (_hfv' : ∀ z, (fv' z).val < base')
      {i : Fin k}, i ∈ (compile.{w} (body (0 : Fin 1)) hΓ base' hle' fv').freeVars → i.val < base')
    {i : Fin k} (hi : i ∈ (compile.{w} (.op (m + 1) body ts) hΓ base hle fv).freeVars) :
    i.val < base := by
  let r := m + 1
  have h3 : base + 3 * r ≤ k :=
    (le_infinitaryWidth (body (0 : Fin 1)) (base + 3 * r)).trans hle
  have hbody : ∀ j ∈ (compile.{w} (body (0 : Fin 1)) hΓ (base + 3 * r) hle
      (bodyFv base r h3 fv)).freeVars, j.val < base + 3 * r :=
    fun _ hj => ih (base + 3 * r) hle (bodyFv base r h3 fv) (bodyFv_lt base r h3 fv hfv) hj
  have h2 : base + 2 * r ≤ k := by
    dsimp only [r] at h3 ⊢
    omega
  unfold compile at hi
  rcases freeVars_bindTuple_subset base (2 * r) h2 _ _ hi with ⟨hsup, hout⟩ | ⟨j, rfl⟩
  · simp only [InfinitaryGenFormula.freeVars_iSup, Set.mem_iUnion, ULift.exists] at hsup
    obtain ⟨t, ht⟩ := hsup
    have hlt := freeVars_reachStep_subset base r h3 _ hbody t i ht
    have hout' : ¬ (base ≤ i.val ∧ i.val < base + 2 * r) := hout
    omega
  · exact hfv _

private theorem freeVars_compile_subset [L.IsRelational] {k : ℕ} {Γ : List ℕ} {α : Type w'}
    (φ : Operator.Formula L TC.shape Γ α) :
    ∀ (hΓ : Γ = []) (base : ℕ) (hle : infinitaryWidth φ base ≤ k)
      (fv : α → Fin k) (_hfv : ∀ x, (fv x).val < base)
      {i : Fin k}, i ∈ (compile.{w} φ hΓ base hle fv).freeVars → i.val < base := by
  induction φ with
  | ofFO ψ =>
    intro _ base hle fv hfv i hi
    simpa only [Nat.add_zero] using freeVars_compileFO_subset base fv hfv ψ _ hi
  | rel r _ =>
    intro hΓ
    subst hΓ
    exact nomatch r
  | neg ψ ih =>
    intro hΓ base hle fv hfv i hi
    rw [compile, InfinitaryGenFormula.freeVars_not] at hi
    exact ih hΓ base hle fv hfv hi
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro hΓ base hle fv hfv i hi
    simp only [compile, InfinitaryGenFormula.freeVars_min, Set.mem_union] at hi
    exact hi.elim (ih₁ hΓ base _ fv hfv) (ih₂ hΓ base _ fv hfv)
  | ex ψ ih =>
    intro hΓ base hle fv hfv i hi
    simp only [compile, InfinitaryGenFormula.freeVars_ex, Set.mem_sdiff,
      Set.mem_singleton_iff] at hi
    have hb : base < k := by
      have := le_infinitaryWidth ψ (base + 1)
      dsimp only [infinitaryWidth] at hle
      omega
    have hlt := ih hΓ (base + 1) hle _ (optionElim_slot_lt hb fv hfv) hi.1
    have hne : i.val ≠ base := fun h => hi.2 (Fin.ext h)
    omega
  | @op _ _ m body ts ih =>
    cases m with
    | zero =>
      intro _ _ _ _ _ i hi
      simp only [compile, InfinitaryGenFormula.freeVars_top, Set.mem_empty_iff_false] at hi
    | succ m =>
      intro hΓ base hle fv hfv i hi
      exact freeVars_compile_op_subset body ts hΓ base hle fv hfv (ih (0 : Fin 1) hΓ) hi

private theorem updateBlock_tc_left_right [L.IsRelational] {M : Type z} [L.Structure M]
    {α : Type w'} {k base r : ℕ} (h2 : base + 2 * r ≤ k) (fv : α → Fin k)
    (ts : Fin (2 * r) → L.Term α) (a : Fin k → M) :
    let a₁ := updateBlock a base (fun j : Fin (2 * r) => a (fv (termVar (ts j))))
    (fun j : Fin r => a₁ ⟨base + j.val, by omega⟩) =
        (fun j : Fin r => (TC.left ts j).realize (fun x => a (fv x))) ∧
    (fun j : Fin r => a₁ ⟨base + r + j.val, by omega⟩) =
        (fun j : Fin r => (TC.right ts j).realize (fun x => a (fv x))) := by
  intro a₁
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · have hltj : base + (Fin.cast (Nat.two_mul r).symm (Fin.castAdd r j)).val < k := by
      simp only [Fin.val_cast, Fin.val_castAdd]
      omega
    rw [realize_termVar]
    exact updateBlock_in a base (fun q : Fin (2 * r) => a (fv (termVar (ts q))))
      (Fin.cast (Nat.two_mul r).symm (Fin.castAdd r j)) hltj
  · have hltj : base + (Fin.cast (Nat.two_mul r).symm (Fin.natAdd r j)).val < k := by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    have hfin : (⟨base + r + j.val, by omega⟩ : Fin k) =
        ⟨base + (Fin.cast (Nat.two_mul r).symm (Fin.natAdd r j)).val, hltj⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
    rw [hfin, realize_termVar]
    exact updateBlock_in a base (fun q : Fin (2 * r) => a (fv (termVar (ts q))))
      (Fin.cast (Nat.two_mul r).symm (Fin.natAdd r j)) hltj

private theorem realize_compile_op [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {α : Type w'} {m : ℕ}
    (body : Fin 1 → Operator.Formula L TC.shape [] (α ⊕ Fin (2 * (m + 1))))
    (ts : Fin (2 * (m + 1)) → L.Term α) (base : ℕ)
    (hle : infinitaryWidth (.op (m + 1) body ts) base ≤ k)
    (fv : α → Fin k) (hfv : ∀ x, (fv x).val < base)
    (ih : ∀ (base' : ℕ) (hle' : infinitaryWidth (body (0 : Fin 1)) base' ≤ k)
      (fv' : α ⊕ Fin (2 * (m + 1)) → Fin k) (_hfv' : ∀ z, (fv' z).val < base')
      (b : Fin k → M),
      (compile.{w} (body (0 : Fin 1)) rfl base' hle' fv').Realize b ↔
        (body (0 : Fin 1)).Realize (M := M) TC.interpretation ScopedEnv.empty (fun z => b (fv' z)))
    (a : Fin k → M) :
    (compile.{w} (.op (m + 1) body ts) rfl base hle fv).Realize a ↔
      (Operator.Formula.op (m + 1) body ts).Realize (M := M) TC.interpretation ScopedEnv.empty
        (fun x => a (fv x)) := by
  let r := m + 1
  have h3 : base + 3 * r ≤ k :=
    (le_infinitaryWidth (body (0 : Fin 1)) (base + 3 * r)).trans hle
  let R : (Fin r → M) → (Fin r → M) → Prop := fun xs zs =>
    (body (0 : Fin 1)).Realize TC.interpretation ScopedEnv.empty
      (Sum.elim (fun x => a (fv x)) (TC.pair xs zs))
  have hbody : ∀ b : Fin k → M, (∀ i : Fin k, i.val < base → b i = a i) →
      ((compile.{w} (body (0 : Fin 1)) rfl (base + 3 * r) hle
          (bodyFv base r h3 fv)).Realize b ↔
        R (fun j : Fin r => b ⟨base + j.val, by omega⟩)
          (fun j : Fin r => b ⟨base + 2 * r + j.val, by omega⟩)) := by
    intro b hb
    rw [ih (base + 3 * r) hle (bodyFv base r h3 fv) (bodyFv_lt base r h3 fv hfv) b]
    have hv_eq : (fun z => b (bodyFv base r h3 fv z)) =
        Sum.elim (fun x => a (fv x))
          (TC.pair (fun j : Fin r => b ⟨base + j.val, by omega⟩)
            (fun j : Fin r => b ⟨base + 2 * r + j.val, by omega⟩)) := by
      funext z
      cases z with
      | inl x => exact hb (fv x) (hfv x)
      | inr j =>
        simp only [bodyFv, Sum.elim_inr]
        exact congrFun (Fin.comp_append b _ _) (Fin.cast (Nat.two_mul r) j)
    exact iff_of_eq (congrArg
      (Operator.Formula.Realize TC.interpretation (body (0 : Fin 1)) ScopedEnv.empty) hv_eq)
  unfold compile
  rw [realize_bindTuple base (2 * r) (by omega) (fun j => fv (termVar (ts j)))
    (fun j h => by have := hfv (termVar (ts j)); omega)]
  simp only [InfinitaryGenFormula.realize_iSup, ULift.exists]
  set a₁ := updateBlock a base (fun j : Fin (2 * r) => a (fv (termVar (ts j))))
  have ha₁ : ∀ i : Fin k, i.val < base → a₁ i = a i := fun i hi => updateBlock_lt a base _ hi
  obtain ⟨hl, hr⟩ := updateBlock_tc_left_right (by omega : base + 2 * r ≤ k) fv ts a
  have hsteps : ∀ t : ℕ,
      (reachStep base r h3
        (compile.{w} (body (0 : Fin 1)) rfl (base + 3 * r) hle (bodyFv base r h3 fv)) t).Realize
          a₁ ↔
      RelWalk R t (fun j : Fin r => (TC.left ts j).realize (fun x => a (fv x)))
        (fun j : Fin r => (TC.right ts j).realize (fun x => a (fv x))) := fun t => by
    rw [realize_reachStep base r h3 _ a R hbody t a₁ ha₁, hl, hr]
  exact (exists_congr hsteps).trans reflTransGen_iff_exists_relWalk.symm

private theorem realize_compile [L.IsRelational] {M : Type z} [L.Structure M] {k : ℕ}
    {Γ : List ℕ} {α : Type w'} (φ : Operator.Formula L TC.shape Γ α) :
    ∀ (hΓ : Γ = []) (base : ℕ) (hle : infinitaryWidth φ base ≤ k)
      (fv : α → Fin k) (_hfv : ∀ x, (fv x).val < base)
      (a : Fin k → M),
      (compile.{w} φ hΓ base hle fv).Realize a ↔
        φ.Realize (M := M) TC.interpretation (hΓ ▸ ScopedEnv.empty) (fun x => a (fv x)) := by
  induction φ with
  | ofFO ψ =>
    intro _ base hle fv hfv a
    rw [compile, realize_compileFO base fv hfv ψ]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | rel r _ =>
    intro hΓ
    subst hΓ
    exact nomatch r
  | neg ψ ih =>
    intro hΓ base hle fv hfv a
    rw [compile, InfinitaryGenFormula.realize_not, Operator.Formula.realize_neg]
    exact not_congr (ih hΓ base hle fv hfv a)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro hΓ base hle fv hfv a
    rw [compile, InfinitaryGenFormula.realize_min, Operator.Formula.realize_conj]
    exact and_congr (ih₁ hΓ base _ fv hfv a) (ih₂ hΓ base _ fv hfv a)
  | ex ψ ih =>
    intro hΓ base hle fv hfv a
    have hb : base < k := by
      have := le_infinitaryWidth ψ (base + 1)
      dsimp only [infinitaryWidth] at hle
      omega
    let p : Fin k := ⟨base, hb⟩
    rw [compile, InfinitaryGenFormula.realize_ex, Operator.Formula.realize_ex]
    refine exists_congr fun c => ?_
    rw [ih hΓ (base + 1) hle _ (optionElim_slot_lt hb fv hfv), update_optionElim_eq hb fv hfv a c]
  | @op _ _ m body ts ih =>
    intro hΓ
    subst hΓ
    cases m with
    | zero =>
      intro _ _ fv _ a
      simp only [compile, InfinitaryGenFormula.realize_top, true_iff]
      change Relation.ReflTransGen _ _ _
      exact (congrArg (Relation.ReflTransGen _
        (TC.left (k := 0) fun i => (ts i).realize (fun x => a (fv x))))
        (Subsingleton.elim (TC.left (k := 0) _) (TC.right (k := 0) _))).mp
        Relation.ReflTransGen.refl
    | succ m =>
      intro base hle fv hfv a
      exact realize_compile_op body ts base hle fv hfv (ih (0 : Fin 1) rfl) a

/-- Embed an open `FO(TC)` formula with `r` free variables into `L^k_{∞ω}`
([Libkin2004, §11.1, eq. (11.3)]). -/
def toInfinitary [L.IsRelational] {r : ℕ} (φ : Operator.Formula L TC.shape [] (Fin r)) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ r) :=
  compile φ rfl r le_rfl
    (fun j : Fin r => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩)

/-- Every free variable of `TC.toInfinitary φ` has index `< r`. -/
theorem freeVars_toInfinitary_subset [L.IsRelational] {r : ℕ}
    (φ : Operator.Formula L TC.shape [] (Fin r)) :
    (toInfinitary.{w} φ).freeVars ⊆ {i | i.val < r} :=
  fun _ hi => freeVars_compile_subset φ rfl r le_rfl _ (fun j => j.isLt) hi

/-- **Truth preservation for `FO(TC) ↪ L^k_{∞ω}` (open formulas, all structures)**
([Libkin2004, §11.1, eq. (11.3)], [Immerman1999]). -/
theorem realize_toInfinitary [L.IsRelational] {M : Type z} [L.Structure M] {r : ℕ}
    (φ : Operator.Formula L TC.shape [] (Fin r)) (a : Fin (infinitaryWidth φ r) → M) :
    (toInfinitary.{w} φ).Realize a ↔
      φ.Realize (M := M) TC.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩) :=
  realize_compile φ rfl r le_rfl _ (fun j => j.isLt) a

/-- Embed a closed `FO(TC)` sentence (`α = Empty`) into `L^k_{∞ω}`. -/
def toInfinitarySentence [L.IsRelational] (φ : Operator.Formula L TC.shape [] Empty) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ 0) :=
  compile φ rfl 0 le_rfl Empty.elim

/-- The translation of a closed `FO(TC)` sentence is closed (`freeVars = ∅`). -/
@[simp] theorem freeVars_toInfinitarySentence [L.IsRelational]
    (φ : Operator.Formula L TC.shape [] Empty) :
    (toInfinitarySentence.{w} φ).freeVars = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  exact Nat.not_lt_zero i.val
    (freeVars_compile_subset φ rfl 0 le_rfl Empty.elim (fun x => x.elim) hi)

/-- **Truth preservation for `FO(TC) ↪ L^k_{∞ω}` (sentences, all structures)**
([Libkin2004, §11.1, eq. (11.3)], [Immerman1999]). -/
theorem realize_toInfinitarySentence [L.IsRelational] {M : Type z} [L.Structure M]
    (φ : Operator.Formula L TC.shape [] Empty) (a : Fin (infinitaryWidth φ 0) → M) :
    (toInfinitarySentence.{w} φ).Realize a ↔
      φ.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim := by
  refine (realize_compile φ rfl 0 le_rfl Empty.elim (fun x => x.elim) a).trans ?_
  exact iff_of_eq (congrArg (φ.Realize (M := M) TC.interpretation ScopedEnv.empty)
    (Subsingleton.elim _ _))

end TC

/-! ### Embedding `FO(DTC)` into `L^k_{∞ω}` via `DTC.toTC` (all structures) -/

namespace DTC

variable {L : Language.{u, v}}

/-- Syntax-determined variable budget for embedding an `FO(DTC)` formula into `L^k_{∞ω}`, defined
by first translating through `DTC.toTC`. -/
@[expose] def infinitaryWidth {Γ : List ℕ} {α : Type w'} (φ : Operator.Formula L TC.shape Γ α)
    (base : ℕ) : ℕ :=
  TC.infinitaryWidth (toTC φ) base

/-- Every `FO(DTC)` formula's variable watermark is at least its starting offset `base`. -/
theorem le_infinitaryWidth {Γ : List ℕ} {α : Type w'} (φ : Operator.Formula L TC.shape Γ α)
    (base : ℕ) : base ≤ infinitaryWidth φ base :=
  TC.le_infinitaryWidth (toTC φ) base

/-- Embed an open `FO(DTC)` formula with `r` free variables into `L^k_{∞ω}`. -/
def toInfinitary [L.IsRelational] {r : ℕ} (φ : Operator.Formula L TC.shape [] (Fin r)) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ r) :=
  TC.toInfinitary (toTC φ)

/-- Every free variable of `DTC.toInfinitary φ` has index `< r`. -/
theorem freeVars_toInfinitary_subset [L.IsRelational] {r : ℕ}
    (φ : Operator.Formula L TC.shape [] (Fin r)) :
    (toInfinitary.{w} φ).freeVars ⊆ {i | i.val < r} :=
  TC.freeVars_toInfinitary_subset (toTC φ)

/-- **Truth preservation for `FO(DTC) ↪ L^k_{∞ω}` (open formulas, all structures)**
([Immerman1999]). -/
theorem realize_toInfinitary [L.IsRelational] {M : Type z} [L.Structure M] {r : ℕ}
    (φ : Operator.Formula L TC.shape [] (Fin r)) (a : Fin (infinitaryWidth φ r) → M) :
    (toInfinitary.{w} φ).Realize a ↔
      φ.Realize (M := M) DTC.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_infinitaryWidth φ r)⟩) :=
  (TC.realize_toInfinitary (toTC φ) a).trans (realize_toTC φ _ _)

/-- Embed a closed `FO(DTC)` sentence (`α = Empty`) into `L^k_{∞ω}`. -/
def toInfinitarySentence [L.IsRelational] (φ : Operator.Formula L TC.shape [] Empty) :
    InfinitaryFormula.{w, u, v} L (infinitaryWidth φ 0) :=
  TC.toInfinitarySentence (toTC φ)

/-- The translation of a closed `FO(DTC)` sentence is closed (`freeVars = ∅`). -/
@[simp] theorem freeVars_toInfinitarySentence [L.IsRelational]
    (φ : Operator.Formula L TC.shape [] Empty) :
    (toInfinitarySentence.{w} φ).freeVars = ∅ :=
  TC.freeVars_toInfinitarySentence (toTC φ)

/-- **Truth preservation for `FO(DTC) ↪ L^k_{∞ω}` (sentences, all structures)**
([Immerman1999]). -/
theorem realize_toInfinitarySentence [L.IsRelational] {M : Type z} [L.Structure M]
    (φ : Operator.Formula L TC.shape [] Empty) (a : Fin (infinitaryWidth φ 0) → M) :
    (toInfinitarySentence.{w} φ).Realize a ↔
      φ.Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim :=
  (TC.realize_toInfinitarySentence (toTC φ) a).trans (realize_toTC φ _ _)

end DTC

/-! ### Infinite pebble-game invariance corollaries -/

section PebbleInvariance

variable {L : Language.{u, v}} [L.IsRelational] {M : Type z} {N : Type z'}
  [L.Structure M] [L.Structure N]

/-- Infinite `k`-pebble game invariance for closed `FO(PFP)` sentences (all structures)
([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2; §11.2, Theorem 11.5]). -/
theorem PebbleWinsForever.realize_pfp_iff {φ : PFP.Formula L [] Empty}
    {S : Set (Fin (PFP.infinitaryWidth φ 0))}
    {a : Fin (PFP.infinitaryWidth φ 0) → M} {b : Fin (PFP.infinitaryWidth φ 0) → N}
    (h : PebbleWinsForever L S a b) :
    φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) PFP.interpretation ScopedEnv.empty Empty.elim := by
  rw [← PFP.realize_toInfinitarySentence.{0} φ a, ← PFP.realize_toInfinitarySentence.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff (by simp only [PFP.freeVars_toInfinitarySentence,
    Set.empty_subset])

/-- Infinite `k`-pebble game invariance for open `FO(PFP)` formulas on `Fin r` (all structures)
([Libkin2004, §11.1, Theorem 11.2; §11.2, Corollary 11.9]). -/
theorem PebbleWinsForever.realize_pfp_fin_iff {r : ℕ} {φ : PFP.Formula L [] (Fin r)}
    {S : Set (Fin (PFP.infinitaryWidth φ r))}
    {a : Fin (PFP.infinitaryWidth φ r) → M} {b : Fin (PFP.infinitaryWidth φ r) → N}
    (h : PebbleWinsForever L S a b)
    (hS : ∀ i : Fin (PFP.infinitaryWidth φ r), i.val < r → i ∈ S) :
    φ.Realize (M := M) PFP.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (PFP.le_infinitaryWidth φ r)⟩) ↔
      φ.Realize (M := N) PFP.interpretation ScopedEnv.empty
        (fun j : Fin r => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (PFP.le_infinitaryWidth φ r)⟩) := by
  rw [← PFP.realize_toInfinitary.{0} φ a, ← PFP.realize_toInfinitary.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff fun i hi =>
    hS i (PFP.freeVars_toInfinitary_subset φ hi)

/-- Infinite `k`-pebble game invariance for closed checked `FO(LFP)` sentences on finite
structures ([KolaitisVardi1992], [Libkin2004, §11.1, Theorem 11.2; §11.2, Theorem 11.5]). -/
theorem PebbleWinsForever.realize_lfp_iff [Finite M] [Finite N] {φ : LFP.Formula L [] Empty}
    {S : Set (Fin (LFP.infinitaryWidth φ 0))}
    {a : Fin (LFP.infinitaryWidth φ 0) → M} {b : Fin (LFP.infinitaryWidth φ 0) → N}
    (h : PebbleWinsForever L S a b) :
    φ.Realize (M := M) ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) ScopedEnv.empty Empty.elim := by
  rw [← LFP.realize_toInfinitarySentence.{0} φ a, ← LFP.realize_toInfinitarySentence.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff (by simp only [LFP.freeVars_toInfinitarySentence,
    Set.empty_subset])

/-- Infinite `k`-pebble game invariance for open checked `FO(LFP)` formulas on finite
structures ([Libkin2004, §11.1, Theorem 11.2; §11.2, Corollary 11.9]). -/
theorem PebbleWinsForever.realize_lfp_fin_iff [Finite M] [Finite N] {r : ℕ}
    {φ : LFP.Formula L [] (Fin r)}
    {S : Set (Fin (LFP.infinitaryWidth φ r))}
    {a : Fin (LFP.infinitaryWidth φ r) → M} {b : Fin (LFP.infinitaryWidth φ r) → N}
    (h : PebbleWinsForever L S a b)
    (hS : ∀ i : Fin (LFP.infinitaryWidth φ r), i.val < r → i ∈ S) :
    φ.Realize (M := M) ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (LFP.le_infinitaryWidth φ r)⟩) ↔
      φ.Realize (M := N) ScopedEnv.empty
        (fun j : Fin r => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (LFP.le_infinitaryWidth φ r)⟩) := by
  rw [← LFP.realize_toInfinitary.{0} φ a, ← LFP.realize_toInfinitary.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff fun i hi =>
    hS i (LFP.freeVars_toInfinitary_subset φ hi)

/-- Infinite `k`-pebble game invariance for closed `FO(TC)` sentences (all structures)
([Libkin2004, §11.1, eq. (11.3); §11.2, Theorem 11.5]). -/
theorem PebbleWinsForever.realize_tc_iff {φ : Operator.Formula L TC.shape [] Empty}
    {S : Set (Fin (TC.infinitaryWidth φ 0))}
    {a : Fin (TC.infinitaryWidth φ 0) → M} {b : Fin (TC.infinitaryWidth φ 0) → N}
    (h : PebbleWinsForever L S a b) :
    φ.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) TC.interpretation ScopedEnv.empty Empty.elim := by
  rw [← TC.realize_toInfinitarySentence.{0} φ a, ← TC.realize_toInfinitarySentence.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff (by simp only [TC.freeVars_toInfinitarySentence,
    Set.empty_subset])

/-- Infinite `k`-pebble game invariance for open `FO(TC)` formulas on `Fin r` (all structures)
([Libkin2004, §11.1, eq. (11.3); §11.2, Corollary 11.9]). -/
theorem PebbleWinsForever.realize_tc_fin_iff {r : ℕ} {φ : Operator.Formula L TC.shape [] (Fin r)}
    {S : Set (Fin (TC.infinitaryWidth φ r))}
    {a : Fin (TC.infinitaryWidth φ r) → M} {b : Fin (TC.infinitaryWidth φ r) → N}
    (h : PebbleWinsForever L S a b)
    (hS : ∀ i : Fin (TC.infinitaryWidth φ r), i.val < r → i ∈ S) :
    φ.Realize (M := M) TC.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (TC.le_infinitaryWidth φ r)⟩) ↔
      φ.Realize (M := N) TC.interpretation ScopedEnv.empty
        (fun j : Fin r => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (TC.le_infinitaryWidth φ r)⟩) := by
  rw [← TC.realize_toInfinitary.{0} φ a, ← TC.realize_toInfinitary.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff fun i hi =>
    hS i (TC.freeVars_toInfinitary_subset φ hi)

/-- Infinite `k`-pebble game invariance for closed `FO(DTC)` sentences (all structures)
([Immerman1999], [Libkin2004, §11.2, Theorem 11.5]). -/
theorem PebbleWinsForever.realize_dtc_iff {φ : Operator.Formula L TC.shape [] Empty}
    {S : Set (Fin (DTC.infinitaryWidth φ 0))}
    {a : Fin (DTC.infinitaryWidth φ 0) → M} {b : Fin (DTC.infinitaryWidth φ 0) → N}
    (h : PebbleWinsForever L S a b) :
    φ.Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := N) DTC.interpretation ScopedEnv.empty Empty.elim := by
  rw [← DTC.realize_toInfinitarySentence.{0} φ a, ← DTC.realize_toInfinitarySentence.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff (by simp only [DTC.freeVars_toInfinitarySentence,
    Set.empty_subset])

/-- Infinite `k`-pebble game invariance for open `FO(DTC)` formulas on `Fin r` (all structures)
([Immerman1999], [Libkin2004, §11.2, Corollary 11.9]). -/
theorem PebbleWinsForever.realize_dtc_fin_iff {r : ℕ} {φ : Operator.Formula L TC.shape [] (Fin r)}
    {S : Set (Fin (DTC.infinitaryWidth φ r))}
    {a : Fin (DTC.infinitaryWidth φ r) → M} {b : Fin (DTC.infinitaryWidth φ r) → N}
    (h : PebbleWinsForever L S a b)
    (hS : ∀ i : Fin (DTC.infinitaryWidth φ r), i.val < r → i ∈ S) :
    φ.Realize (M := M) DTC.interpretation ScopedEnv.empty
        (fun j : Fin r => a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (DTC.le_infinitaryWidth φ r)⟩) ↔
      φ.Realize (M := N) DTC.interpretation ScopedEnv.empty
        (fun j : Fin r => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (DTC.le_infinitaryWidth φ r)⟩) := by
  rw [← DTC.realize_toInfinitary.{0} φ a, ← DTC.realize_toInfinitary.{0} φ b]
  exact h.realize_infinitaryGenFormula_iff fun i hi =>
    hS i (DTC.freeVars_toInfinitary_subset φ hi)

end PebbleInvariance

end Cslib.Logic.FO
