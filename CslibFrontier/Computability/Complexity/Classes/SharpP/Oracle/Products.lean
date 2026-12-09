/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Counting.GapSubring
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.LinearAlgebra.CubeSum
import CslibFrontier.Tactic.PolyTime

/-!
# Ring closure, uniform sums and uniform products for relativized counting

Bundles `SharpPWithOracle` as a subsemiring and `GapPWithOracle` as a subring via `gapSubring`,
and proves closure under polynomial-time Boolean selection, uniform unary-range sums, and uniform
unary-range products relative to an arbitrary language oracle `A`
[Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994].

## Main definitions

* `Cslib.Complexity.SharpPWithOracle.subsemiring`: `SharpPWithOracle A enc` as a subsemiring.
* `Cslib.Complexity.GapPWithOracle.subring`: `GapPWithOracle A enc` as a subring.
* `Cslib.Complexity.SharpP.indexedProductVerifier`: check an indexed verifier on each row.

## Main results

* `Cslib.Complexity.SharpPWithOracle.ite_mem`, `Cslib.Complexity.GapPWithOracle.ite_mem`:
  selection by a polynomial-time Boolean test.
* `Cslib.Complexity.SharpP.acceptCount_indexedProductVerifier`,
  `Cslib.Complexity.computableInPolyTimeWithOracle_indexedProductVerifier`: exact cardinality
  factorization and oracle polynomial-time certification of `SharpP.indexedProductVerifier`.
* `Cslib.Complexity.SharpPWithOracle.prod_range_mem`,
  `Cslib.Complexity.GapPWithOracle.prod_range_mem`: uniform unary-range products.
* `Cslib.Complexity.SharpPWithOracle.sum_range_mem`,
  `Cslib.Complexity.GapPWithOracle.sum_range_mem`: uniform unary-range sums.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994].
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM Finset

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

namespace SharpPWithOracle

/-- The constant function `1` is in `SharpPWithOracle A enc`. -/
theorem one_mem : (1 : α → ℕ) ∈ SharpPWithOracle A enc :=
  ⟨0, fun _ => true, (ComputableInPolyTime.const true).computableInPolyTimeWithOracle A,
    fun _ => by simp⟩

/-- `SharpPWithOracle A enc` as a subsemiring of the functions to `ℕ`. -/
@[expose] def subsemiring (A : Set (List Bool)) (enc : α ↪ List Bool) : Subsemiring (α → ℕ) where
  carrier := SharpPWithOracle A enc
  mul_mem' := mul_mem
  one_mem' := one_mem
  add_mem' := add_mem
  zero_mem' := zero_mem

@[simp]
theorem coe_subsemiring : (subsemiring A enc : Set (α → ℕ)) = SharpPWithOracle A enc := rfl

@[simp]
theorem mem_subsemiring {f : α → ℕ} : f ∈ subsemiring A enc ↔ f ∈ SharpPWithOracle A enc := Iff.rfl

/-- A polynomial-time Boolean test selects between two `SharpPWithOracle` functions. -/
theorem ite_mem {c : α → Bool} {f g : α → ℕ}
    (hc : ComputableInPolyTime c enc encBool)
    (hf : f ∈ SharpPWithOracle A enc) (hg : g ∈ SharpPWithOracle A enc) :
    (fun a => if c a then f a else g a) ∈ SharpPWithOracle A enc := by
  have hmask (m : Bool → ℕ) : (fun a => m (c a)) ∈ SharpPWithOracle A enc :=
    mem_SharpPWithOracle_of_polyTime
      (((ComputableInPolyTime.of_finite m).comp hc).computableInPolyTimeWithOracle A)
  convert add_mem (mul_mem (hmask Bool.toNat) hf)
    (mul_mem (hmask fun b => (!b).toNat) hg) using 1
  funext a
  cases h : c a <;> simp [h]

end SharpPWithOracle

namespace GapPWithOracle

/-- `GapPWithOracle A enc` as a subring of the functions to `ℤ`. -/
@[expose] def subring (A : Set (List Bool)) (enc : α ↪ List Bool) : Subring (α → ℤ) :=
  gapSubring (SharpPWithOracle.subsemiring A enc)

@[simp]
theorem coe_subring : (subring A enc : Set (α → ℤ)) = GapPWithOracle A enc := rfl

@[simp]
theorem mem_subring {g : α → ℤ} : g ∈ subring A enc ↔ g ∈ GapPWithOracle A enc := Iff.rfl

/-- The zero function is in `GapPWithOracle A enc`. -/
theorem zero_mem : (0 : α → ℤ) ∈ GapPWithOracle A enc := (subring A enc).zero_mem

/-- `GapPWithOracle` is closed under addition. -/
theorem add_mem {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapPWithOracle A enc) (h₂ : g₂ ∈ GapPWithOracle A enc) :
    g₁ + g₂ ∈ GapPWithOracle A enc :=
  (subring A enc).add_mem h₁ h₂

/-- `GapPWithOracle` is closed under subtraction. -/
theorem sub_mem {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapPWithOracle A enc) (h₂ : g₂ ∈ GapPWithOracle A enc) :
    g₁ - g₂ ∈ GapPWithOracle A enc :=
  (subring A enc).sub_mem h₁ h₂

/-- `GapPWithOracle` is closed under multiplication. -/
theorem mul_mem {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapPWithOracle A enc) (h₂ : g₂ ∈ GapPWithOracle A enc) :
    g₁ * g₂ ∈ GapPWithOracle A enc :=
  (subring A enc).mul_mem h₁ h₂

/-- A polynomial-time Boolean test selects between two `GapPWithOracle` functions. -/
theorem ite_mem {c : α → Bool} {f g : α → ℤ}
    (hc : ComputableInPolyTime c enc encBool)
    (hf : f ∈ GapPWithOracle A enc) (hg : g ∈ GapPWithOracle A enc) :
    (fun a => if c a then f a else g a) ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hf⟩ := hf
  obtain ⟨g₁, hg₁, g₂, hg₂, hg⟩ := hg
  refine ⟨_, SharpPWithOracle.ite_mem hc hf₁ hg₁, _, SharpPWithOracle.ite_mem hc hf₂ hg₂,
    fun a => ?_⟩
  cases h : c a <;> simp [h, hf a, hg a]

end GapPWithOracle

namespace SharpP

/-- The verifier checks row `i` using the indexed instance `(a, i)`, for every `i < r(a)`. -/
def indexedProductVerifier (r k : α → ℕ) (V : (α × ℕ) × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  (List.range (r x.1)).all fun i => V ((x.1, i), BitString.listRow (k x.1) i x.2)

/-- Indexed row tuples have the product of their individual acceptance counts. -/
theorem acceptCount_indexedProductVerifier (r k : α → ℕ)
    (V : (α × ℕ) × List Bool → Bool) (a : α) :
    acceptCount (indexedProductVerifier r k V) a (r a * k a) =
      ∏ i ∈ range (r a), acceptCount V (a, i) (k a) := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [acceptCount, ← Fintype.card_piFinset]
  refine card_equiv BitString.blocksEquiv fun x => ?_
  simp only [mem_filter, mem_univ, true_and, indexedProductVerifier, List.all_eq_true,
    List.mem_range, Fintype.mem_piFinset]
  exact ⟨fun h i => by simpa [BitString.listRow_eq_ofFn] using h i i.isLt,
    fun h i hi => by simpa [BitString.listRow_eq_ofFn (k a) ⟨i, hi⟩] using h ⟨i, hi⟩⟩

end SharpP

private theorem interpret_mapM {m : Type → Type} [Monad m] [LawfulMonad m]
    {ι β γ : Type} {spec : OracleSpec ι} (oracle : (q : ι) → m (spec q))
    (f : β → OracleComp spec γ) (xs : List β) :
    OracleComp.interpret oracle (xs.mapM f) =
      xs.mapM (fun b => OracleComp.interpret oracle (f b)) := by
  induction xs with
  | nil => simp [OracleComp.interpret_pure]
  | cons b xs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure, ih]

/-- Uniform row counts, widths and an indexed oracle verifier give a polynomial-time oracle product
verifier. -/
theorem computableInPolyTimeWithOracle_indexedProductVerifier
    {r k : α → ℕ} {V : (α × ℕ) × List Bool → Bool}
    (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hV : ComputableInPolyTimeWithOracle A V (encProd (encProd enc encUnary) encBits) encBool) :
    ComputableInPolyTimeWithOracle A (SharpP.indexedProductVerifier r k V)
      (encProd enc encBits) encBool := by
  obtain ⟨prog, hprog, hprog_eq⟩ := hV
  have hmapM : IsOraclePPTOn (encProd enc encBits) (encList encBool)
      (fun x : α × List Bool => (List.range (r x.1)).mapM fun i =>
        OracleComp.interpret ProbOracleComp.query
          (prog ((x.1, i), BitString.listRow (k x.1) i x.2))) :=
    IsOraclePPTOn.mapM_with_of_bounded_output (0 : ℕ)
      (list := fun x : α × List Bool => List.range (r x.1)) (by fun_prop)
      (hprog.preprocess (input := encProd (encProd enc encBits) encUnary)
        (prepare := fun p : (α × List Bool) × ℕ =>
          ((p.1.1, p.2), BitString.listRow (k p.1.1) p.2 p.1.2)) (by fun_prop))
      (bound := fun _ => 1) (.const 1) fun _ _ res _ => by
        simp only [encBool_apply, List.length_singleton, le_refl]
  have hlist : ComputableInPolyTimeWithOracle A
      (fun x : α × List Bool =>
        (List.range (r x.1)).map fun i => V ((x.1, i), BitString.listRow (k x.1) i x.2))
      (encProd enc encBits) (encList encBool) := by
    refine ⟨fun x => (List.range (r x.1)).mapM fun i =>
        prog ((x.1, i), BitString.listRow (k x.1) i x.2), ?_, fun x => ?_⟩
    · simpa only [interpret_mapM] using hmapM
    · rw [interpret_mapM]
      exact (List.idRun_mapM (f := fun i =>
        OracleComp.interpret (m := Id) (languageOracle A)
          (prog ((x.1, i), BitString.listRow (k x.1) i x.2)))).trans
        (List.map_congr_left fun i _ => hprog_eq _)
  convert hlist.map (g := fun bs : List Bool => bs.all id) (output := encBool) (by fun_prop) using 1
  funext x
  simp only [SharpP.indexedProductVerifier, List.all_map]
  rfl

/-- A jointly uniform `SharpPWithOracle` family on an instance and unary index may be multiplied
over a polynomial-time unary range. -/
theorem SharpPWithOracle.prod_range_mem {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), f (a, i)) ∈ SharpPWithOracle A enc := by
  obtain ⟨p, V, hV, hf⟩ := hf
  let width : α × ℕ → ℕ := fun x => p.eval ((encProd enc encUnary) x).length
  let k : α → ℕ := fun a => p.eval (2 * (enc a).length + 1 + r a)
  let W := padVerifier width V
  have hk : ComputableInPolyTime k enc encUnary := by polytime [k]
  have hW : ComputableInPolyTimeWithOracle A W
      (encProd (encProd enc encUnary) encBits) encBool :=
    computableInPolyTimeWithOracle_padVerifier (by polytime [width]) hV
  convert mem_SharpPWithOracle_of_polyTime_length (r := fun a => r a * k a)
    (computableInPolyTimeWithOracle_indexedProductVerifier hr hk hW) (by polytime) using 1
  ext a
  rw [SharpP.acceptCount_indexedProductVerifier]
  refine prod_congr rfl fun i hi => ?_
  have hle : width (a, i) ≤ k a := by
    simp only [width, k, length_encProd, encUnary_apply, List.length_replicate]
    exact p.eval_mono (by lia [mem_range.mp hi])
  rw [acceptCount_padVerifier_of_le width V hle, hf]

/-- A jointly uniform `GapPWithOracle` family on an instance and unary index may be multiplied over
a polynomial-time unary range. -/
theorem GapPWithOracle.prod_range_mem {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), g (a, i)) ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, h₁, f₂, h₂, hg⟩ := hg
  let select : (α × List Bool) × ℕ → ℕ := fun x =>
    if x.1.2.getD x.2 false then f₂ (x.1.1, x.2) else f₁ (x.1.1, x.2)
  have hselect : select ∈ SharpPWithOracle A (encProd (encProd enc encBits) encUnary) :=
    SharpPWithOracle.ite_mem (by polytime)
      (SharpPWithOracle.comp_mem h₂ (by polytime)) (SharpPWithOracle.comp_mem h₁ (by polytime))
  have hprod := SharpPWithOracle.prod_range_mem hselect (hr.comp (.fst enc encBits))
  have hsign : ComputableInPolyTime
      (fun x : α × List Bool => (-1 : ℤ) ^ x.2.countP id)
      (encProd enc encBits) encIntBin := by fun_prop
  have hsum := GapPWithOracle.sum_bits_mem
    (GapPWithOracle.mul_mem
      (mem_GapPWithOracle_of_polyTime (hsign.computableInPolyTimeWithOracle A))
      (SharpPWithOracle.natCast_mem_GapPWithOracle hprod)) hr
  convert hsum using 1
  ext a
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [hg]
  rw [prod_sub_eq_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [Pi.mul_apply, Function.comp_apply, Nat.cast_prod]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => by simp [select, List.getD, i.isLt]

/-- Accept words of the form `true^i ++ false^(n - i)` with `i < n`. -/
private def isUnaryPrefix (w : List Bool) : Bool :=
  decide (w.count true < w.length) &&
    w == List.replicate (w.count true) true ++ List.replicate (w.length - w.count true) false

private theorem sum_isUnaryPrefix (n : ℕ) (F : ℕ → ℕ) :
    ∑ w : Fin n → Bool,
      (if isUnaryPrefix (List.ofFn w) then F ((List.ofFn w).count true) else 0) =
    ∑ i ∈ range n, F i := by
  rw [← Finset.sum_filter]
  have hcount : ∀ {i : ℕ}, i ≤ n →
      (List.ofFn fun j : Fin n => decide ((j : ℕ) < i)).count true = i := fun hi => by
    rw [BitString.ofFn_decide_lt hi]
    simp [List.count_replicate]
  symm
  refine Finset.sum_bij (fun i _ j => decide ((j : ℕ) < i)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [mem_filter, isUnaryPrefix, hcount hi'.le, List.length_ofFn, BitString.ofFn_decide_lt hi'.le]
    simp [hi']
  · intro i hi j hj h
    have := congrArg (fun w => (List.ofFn w).count true) h
    simpa [hcount (mem_range.mp hi).le, hcount (mem_range.mp hj).le] using this
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, isUnaryPrefix, Bool.and_eq_true,
      decide_eq_true_eq, List.length_ofFn, beq_iff_eq] at hw
    exact ⟨(List.ofFn w).count true, mem_range.mpr hw.1,
      List.ofFn_injective (by rw [BitString.ofFn_decide_lt hw.1.le, ← hw.2])⟩
  · intro i hi
    rw [hcount (mem_range.mp hi).le]

/-- A jointly uniform `SharpPWithOracle` family on an instance and unary index may be summed over a
polynomial-time unary range. -/
theorem SharpPWithOracle.sum_range_mem {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ range (r a), f (a, i)) ∈ SharpPWithOracle A enc := by
  have hterm : (fun x : α × List Bool =>
      if isUnaryPrefix x.2 then f (x.1, x.2.count true) else 0) ∈
      SharpPWithOracle A (encProd enc encBits) :=
    SharpPWithOracle.ite_mem (by polytime [isUnaryPrefix])
      (SharpPWithOracle.comp_mem hf (by polytime)) SharpPWithOracle.zero_mem
  convert SharpPWithOracle.sum_bits_mem hterm hr using 1
  ext a
  exact (sum_isUnaryPrefix (r a) fun i => f (a, i)).symm

/-- A jointly uniform `GapPWithOracle` family on an instance and unary index may be summed over a
polynomial-time unary range. -/
theorem GapPWithOracle.sum_range_mem {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ range (r a), g (a, i)) ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, h₁, f₂, h₂, hg⟩ := hg
  refine ⟨_, SharpPWithOracle.sum_range_mem h₁ hr,
    _, SharpPWithOracle.sum_range_mem h₂ hr, fun a => ?_⟩
  simp only [hg, Finset.sum_sub_distrib, Nat.cast_sum]

end Cslib.Complexity
