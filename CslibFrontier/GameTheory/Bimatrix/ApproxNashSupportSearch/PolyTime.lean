/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.RationalSolver
public import CslibFrontier.GameTheory.Bimatrix.FNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.Internal
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-time `MultiTapeTM` approximate bimatrix Nash algorithms

Canonical polynomial-time multi-tape Turing machine algorithms (`ComputableInPolyTime`) on
`BimatrixCode`: unconditional `(1 / 2)`-approximate `(≤ 2, 1)`-support `dmpHalfCode`
([DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]) and denominator-cleared `(73 / 200)`
(`< 3 / 8`) BBM refinement `bbmRefineFromZeroSum` ([BosseByrkaMarkakis2010, Algorithm 2]; LP
solving on `MultiTapeTM` remains tracked in #7789).

## Main definitions

* `Cslib.GameTheory.BimatrixZeroSumInput`, `Cslib.GameTheory.encBimatrixZeroSumInput`,
  `Cslib.GameTheory.dmpHalfCode`, `Cslib.GameTheory.bbmRefineFromZeroSum`.

## Main results

* `Cslib.GameTheory.dmpHalfCode_polytime`, `Cslib.GameTheory.dmpHalfCode_isApproxNash`,
  `Cslib.GameTheory.bbmRefineFromZeroSum_polytime`,
  `Cslib.GameTheory.bbmRefineFromZeroSum_isApproxNash`.

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *A Note on Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2006]
-/

public section

namespace Cslib.GameTheory

open Cslib.GameTheory.BimatrixCode Cslib.GameTheory.BimatrixGame
  Cslib.GameTheory.BimatrixGame.Internal Mathlib.Tactic.Matrix Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-- Input pairing a rational bimatrix game `code` with a rational strategy pair `zeroSumEq` for the
auxiliary zero-sum difference game `code.toGame.zeroSumDiff`. -/
@[ext]
structure BimatrixZeroSumInput where
  /-- Rational bimatrix game instance. -/
  code : BimatrixCode
  /-- Candidate rational mixed strategy pair for `code.toGame.zeroSumDiff`. -/
  zeroSumEq : StrategyPair
deriving DecidableEq, Repr

/-- Canonical binary encoding of `BimatrixZeroSumInput` via `encBimatrix` and `encWitness`. -/
enc_structure encBimatrixZeroSumInput : BimatrixZeroSumInput where
  code : encBimatrix,
  zeroSumEq : encWitness

private def argmaxListRat (m : ℕ) (l : List ℚ) : ℕ :=
  ((List.range m).find? fun k =>
    (List.range m).all fun k' => decide (l.getD k' 0 ≤ l.getD k 0)).getD 0

private def transposeRatList (m n : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  (List.range n).map fun j => (List.range m).map fun i => (M.getD i []).getD j 0

/-- Unconditional `MultiTapeTM` polynomial-time Daskalakis–Mehta–Papadimitriou `(1 / 2)`-approximate
Nash solver on `BimatrixCode` ([DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]): computes
pure best response `j₀` to row `0`, pure best response `i₁` to column `j₀`, and returns
`((1/2) e_0 + (1/2) e_{i₁}, e_{j₀})`. -/
def dmpHalfCode (c : BimatrixCode) : StrategyPair :=
  if c.wellFormedB then
    let j₀ := argmaxListRat c.cols (c.matB.headD [])
    let i₁ := argmaxListRat c.rows ((transposeRatList c.rows c.cols c.matA).getD j₀ [])
    { x := (List.range c.rows).map fun i =>
        (if i = 0 then (1 / 2 : ℚ) else 0) + (if i = i₁ then (1 / 2 : ℚ) else 0)
      y := (List.range c.cols).map fun j => if j = j₀ then (1 : ℚ) else 0 }
  else { x := [], y := [] }

private def prodDenList (l : List ℚ) : ℤ :=
  (l.map fun q => (q.den : ℤ)).prod

private def ratListDot (k : ℕ) (u v : List ℚ) : ℚ :=
  let Du := prodDenList u
  let Dv := prodDenList v
  Rat.divInt (ListMatrix.dotProduct k (u.map (scaledEntry Du)) (v.map (scaledEntry Dv))) (Du * Dv)

private def matMulVecList (m n : ℕ) (M : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (List.range m).map fun i => ratListDot n ((M.getD i []).take n) (v.take n)

private def mixPureListRat (m : ℕ) (α : ℚ) (z : List ℚ) (idx : ℕ) : List ℚ :=
  (List.range m).map fun k => (1 - α) * z.getD k 0 + if k = idx then α else 0

private def bbmRefineOrientedList (m n : ℕ) (matA matB : List (List ℚ))
    (xL yL : List ℚ) : StrategyPair :=
  let Ay := matMulVecList m n matA yL
  let By := matMulVecList m n matB yL
  let u₁ := ratListDot m (xL.take m) Ay
  let u₂ := ratListDot m (xL.take m) By
  let i₁ := argmaxListRat m Ay
  let g₁ := Ay.getD i₁ 0 - u₁
  if g₁ ≤ bbmRatApproxBound then ⟨xL.take m, yL.take n⟩
  else
    let α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    let xHat := mixPureListRat m α xL i₁
    let bt := transposeRatList m n matB
    let j₂ := argmaxListRat n (matMulVecList n m bt xHat)
    let d := (matMulVecList n m bt xL).getD j₂ 0 - u₂
    ⟨xHat, mixPureListRat n (bbmAdaptiveDeltaRat α g₁ d) yL j₂⟩

/-- Polynomial-time `MultiTapeTM` Bosse–Byrka–Markakis refinement map: given a well-formed
`BimatrixCode` and a rational strategy pair for its auxiliary zero-sum difference game, computes the
refined rational strategy pair achieving `(73 / 200)` (`< 3 / 8`) additive approximation. -/
def bbmRefineFromZeroSum (inp : BimatrixZeroSumInput) : StrategyPair :=
  let c := inp.code
  if c.wellFormedB && decide (inp.zeroSumEq.x.length = c.rows) &&
      decide (inp.zeroSumEq.y.length = c.cols) then
    let m := c.rows
    let n := c.cols
    let xL := inp.zeroSumEq.x
    let yL := inp.zeroSumEq.y
    let Ay := matMulVecList m n c.matA yL
    let bt := transposeRatList m n c.matB
    let xB := matMulVecList n m bt xL
    let By := matMulVecList m n c.matB yL
    let g₁ := Ay.getD (argmaxListRat m Ay) 0 - ratListDot m (xL.take m) Ay
    let g₂ := xB.getD (argmaxListRat n xB) 0 - ratListDot m (xL.take m) By
    if g₂ ≤ g₁ then bbmRefineOrientedList m n c.matA c.matB xL yL
    else
      let p := bbmRefineOrientedList n m bt (transposeRatList m n c.matA) yL xL
      ⟨p.y, p.x⟩
  else ⟨[], []⟩

section PolyTimeCertificates

variable {α : Type} {encIn : α ↪ List Bool}

@[local fun_prop]
private theorem argmaxListRat_polytime {m : α → ℕ} {l : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun x => argmaxListRat (m x) (l x)) encIn encUnary := by
  polytime [argmaxListRat]

@[local fun_prop]
private theorem transposeRatList_polytime {m n : α → ℕ} {M : α → List (List ℚ)}
    (hm : ComputableInPolyTime m encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => transposeRatList (m x) (n x) (M x)) encIn
      (encList (encList encRat)) := by
  polytime [transposeRatList]

/-- **`dmpHalfCode` is computable in polynomial time on a multi-tape Turing machine.** -/
@[fun_prop]
theorem dmpHalfCode_polytime :
    ComputableInPolyTime dmpHalfCode encBimatrix encWitness := by
  polytime [dmpHalfCode]

@[local fun_prop]
private theorem ratListDot_polytime {k : α → ℕ} {u v : α → List ℚ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => ratListDot (k x) (u x) (v x)) encIn encRat := by
  polytime [ratListDot, prodDenList]

@[local fun_prop]
private theorem matMulVecList_polytime {m n : α → ℕ} {M : α → List (List ℚ)} {v : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat)))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => matMulVecList (m x) (n x) (M x) (v x)) encIn
      (encList encRat) := by
  polytime [matMulVecList]

@[local fun_prop]
private theorem mixPureListRat_polytime {m : α → ℕ} {w : α → ℚ} {z : α → List ℚ} {idx : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hw : ComputableInPolyTime w encIn encRat)
    (hz : ComputableInPolyTime z encIn (encList encRat))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => mixPureListRat (m x) (w x) (z x) (idx x)) encIn
      (encList encRat) := by
  polytime [mixPureListRat]

@[local fun_prop]
private theorem bbmRefineOrientedList_polytime {m n : α → ℕ}
    {matA matB : α → List (List ℚ)} {xL yL : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime matA encIn (encList (encList encRat)))
    (hB : ComputableInPolyTime matB encIn (encList (encList encRat)))
    (hxL : ComputableInPolyTime xL encIn (encList encRat))
    (hyL : ComputableInPolyTime yL encIn (encList encRat)) :
    ComputableInPolyTime
      (fun x => bbmRefineOrientedList (m x) (n x) (matA x) (matB x) (xL x) (yL x))
      encIn encWitness := by
  simp only [bbmRefineOrientedList, bbmAdaptiveDeltaRat, max_def]
  fun_prop

/-- **`bbmRefineFromZeroSum` is computable in polynomial time on a multi-tape Turing machine.** -/
@[fun_prop]
theorem bbmRefineFromZeroSum_polytime :
    ComputableInPolyTime bbmRefineFromZeroSum encBimatrixZeroSumInput encWitness := by
  have hguard : ComputableInPolyTime (fun inp : BimatrixZeroSumInput =>
      inp.code.wellFormedB && decide (inp.zeroSumEq.x.length = inp.code.rows) &&
        decide (inp.zeroSumEq.y.length = inp.code.cols)) encBimatrixZeroSumInput encBool :=
    bool_and' (bool_and' (wellFormedB_polytime.comp (by polytime))
      (decide_eq' (by polytime) (codeRows_polytime.comp (by polytime))))
      (decide_eq' (by polytime) (codeCols_polytime.comp (by polytime)))
  exact (hguard.ite' (by fun_prop) (const (⟨[], []⟩ : StrategyPair))).of_enc_eq fun _ => rfl

end PolyTimeCertificates

private def listVec (m : ℕ) (l : List ℚ) : Fin m → ℚ := fun i => l.getD i.val 0

private def listMat (m n : ℕ) (M : List (List ℚ)) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => (M.getD i.val []).getD j.val 0

private lemma transposeRatList_spec (m n : ℕ) (M : List (List ℚ)) :
    (transposeRatList m n M).length = n ∧
      (∀ r ∈ transposeRatList m n M, r.length = m) ∧
      listMat n m (transposeRatList m n M) = (listMat m n M)ᵀ := by
  refine ⟨by simp [transposeRatList], fun r hr => ?_, ?_⟩
  · rcases List.mem_map.1 hr with ⟨_, _, rfl⟩
    simp
  · ext j i
    dsimp only [listMat, transposeRatList, transpose_apply]
    rw [List.getD_map_range _ [] j.isLt, List.getD_map_range _ 0 i.isLt]

private lemma argmaxListRat_spec {m : ℕ} (hm : 0 < m) (l : List ℚ) :
    argmaxListRat m l < m ∧ ∀ k < m, l.getD k 0 ≤ l.getD (argmaxListRat m l) 0 := by
  obtain ⟨k, hk, hfind, hmax⟩ := find?_argmax_nat_eq_some hm (fun k => l.getD k 0)
  simpa only [argmaxListRat, hfind, Option.getD_some] using ⟨hk, hmax⟩

/-- **Soundness of `dmpHalfCode`** ([DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]): on
any well-formed `[0, 1]`-normalized `BimatrixCode`, `dmpHalfCode c` outputs a `(1 / 2)`-approximate
Nash equilibrium of `c.toGame` with supports of sizes at most `2` and `1`. -/
theorem dmpHalfCode_isApproxNash {c : BimatrixCode} (hc : c.WellFormed)
    (hA : ∀ i j, c.toMatA i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, c.toMatB i j ∈ Set.Icc (0 : ℚ) 1) :
    let s := dmpHalfCode c
    c.toGame.IsApproxNash (1 / 2) (strategyVec s.x) (strategyVec s.y) ∧
      (Function.support (strategyVec (n := c.rows) s.x)).ncard ≤ 2 ∧
      (Function.support (strategyVec (n := c.cols) s.y)).ncard = 1 := by
  have hwfB : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  obtain ⟨hrows, hcols, _, _, _⟩ := hc
  have hheadB : c.matB.headD [] = c.matB.getD 0 [] := by cases c.matB <;> rfl
  obtain ⟨hj₀_lt, hj₀_max⟩ := argmaxListRat_spec hcols (c.matB.headD [])
  set j₀ : Fin c.cols := ⟨argmaxListRat c.cols (c.matB.headD []), hj₀_lt⟩
  let colA : List ℚ := (transposeRatList c.rows c.cols c.matA).getD j₀.val []
  obtain ⟨hi₁_lt, hi₁_max⟩ := argmaxListRat_spec hrows colA
  set i₀ : Fin c.rows := ⟨0, hrows⟩
  set i₁ : Fin c.rows := ⟨argmaxListRat c.rows colA, hi₁_lt⟩
  have hx_eq : strategyVec (n := c.rows) (dmpHalfCode c).x =
      mixPure (1 / 2) (Pi.single i₀ 1) i₁ := by
    ext i
    simp only [dmpHalfCode, hwfB, ↓reduceIte, strategyVec_apply]
    rw [List.getD_map_range _ 0 i.isLt]
    simp only [mixPure_apply, Pi.single_apply, Fin.ext_iff, i₀, i₁, j₀, colA]
    split_ifs <;> push_cast <;> norm_num
  have hy_eq : strategyVec (n := c.cols) (dmpHalfCode c).y = Pi.single j₀ 1 := by
    ext j
    simp only [dmpHalfCode, hwfB, ↓reduceIte, strategyVec_apply]
    rw [List.getD_map_range _ 0 j.isLt]
    simp only [Pi.single_apply, Fin.ext_iff, j₀]
    split_ifs <;> push_cast <;> norm_num
  have hsupp_one : ∀ {n : ℕ} (k : Fin n), (Function.support (Pi.single k (1 : ℝ))).ncard = 1 :=
    fun k => by
      rw [show Function.support (Pi.single k (1 : ℝ)) = {k} from Set.ext fun a => by simp,
        Set.ncard_singleton]
  have hT := congrFun (transposeRatList_spec c.rows c.cols c.matA).2.2 j₀
  refine ⟨?_, ?_, by rw [hy_eq, hsupp_one j₀]⟩
  · rw [hx_eq, hy_eq, mixPure, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact c.toGame.isApproxNash_half_dmp (fun i j => rat_mem_Icc_cast (hA i j))
      (fun i j => rat_mem_Icc_cast (hB i j)) i₀
      (fun j => (Rat.cast_le (K := ℝ)).2 (by
        simpa only [toMatB, i₀, j₀, hheadB] using hj₀_max j.val j.isLt))
      (fun i => (Rat.cast_le (K := ℝ)).2 (by
        have h1 : colA.getD i.val 0 = c.toMatA i j₀ := congrFun hT i
        have h2 : colA.getD i₁.val 0 = c.toMatA i₁ j₀ := congrFun hT i₁
        exact h1 ▸ h2 ▸ hi₁_max i.val i.isLt))
  · rw [hx_eq]
    exact (ncard_support_mixPure_le _ _ _).trans (by rw [hsupp_one i₀])

/-! ### List-to-matrix bridge for `bbmRefineFromZeroSum` -/

private lemma strategyVec_eq_of_listVec {m : ℕ} {l : List ℚ} {v : Fin m → ℚ}
    (h : listVec m l = v) : strategyVec l = fun i => (v i : ℝ) :=
  congrArg (fun w i => (w i : ℝ)) h

private lemma ratListDot_eq_sum {k : ℕ} {u v : List ℚ} (hu : u.length = k) (hv : v.length = k) :
    ratListDot k u v = listVec k u ⬝ᵥ listVec k v := by
  have hpos : ∀ l : List ℚ, (0 : ℤ) < prodDenList l := fun l =>
    List.prod_pos <| List.forall_mem_map.2 fun q _ => Int.natCast_pos.2 q.den_pos
  have hdvd : ∀ {l : List ℚ} {q : ℚ}, q ∈ l → (q.den : ℤ) ∣ prodDenList l := fun hq =>
    List.dvd_prod (List.mem_map_of_mem (f := fun r : ℚ => (r.den : ℤ)) hq)
  dsimp only [ratListDot, dotProduct, listVec]
  rw [Rat.divInt_eq_div, Int.cast_mul, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
  push_cast
  rw [← mul_div_cancel_left₀ (∑ i : Fin k, u.getD i.val 0 * v.getD i.val 0)
    (mul_ne_zero (Int.cast_ne_zero.2 (hpos u).ne') (Int.cast_ne_zero.2 (hpos v).ne'))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_map_of_lt _ u 0 0 (hu ▸ i.isLt), List.getD_map_of_lt _ v 0 0 (hv ▸ i.isLt),
    scaledEntry_cast (hdvd (List.getD_mem 0 (hu ▸ i.isLt))),
    scaledEntry_cast (hdvd (List.getD_mem 0 (hv ▸ i.isLt)))]
  ring

private lemma length_mixPureListRat (m : ℕ) (α : ℚ) (z : List ℚ) (idx : ℕ) :
    (mixPureListRat m α z idx).length = m := by simp [mixPureListRat]

private lemma listVec_matMulVecList {m n : ℕ} {M : List (List ℚ)} {v : List ℚ}
    (hMlen : M.length = m) (hMrows : ∀ r ∈ M, r.length = n) (hv : v.length = n) :
    listVec m (matMulVecList m n M v) = listMat m n M *ᵥ listVec n v := by
  ext i
  have hrlen : (M.getD i.val []).length = n := hMrows _ (List.getD_mem [] (hMlen ▸ i.isLt))
  dsimp only [listVec, matMulVecList]
  rw [List.getD_map_range _ 0 i.isLt, List.take_of_length_le hrlen.le,
    List.take_of_length_le hv.le, ratListDot_eq_sum hrlen hv]
  rfl

private lemma listVec_matMulVecList_transpose {m n : ℕ} {u : List ℚ} {M : List (List ℚ)}
    (hu : u.length = m) :
    listVec n (matMulVecList n m (transposeRatList m n M) u) = listVec m u ᵥ* listMat m n M := by
  obtain ⟨hlen, hrows, hmat⟩ := transposeRatList_spec m n M
  rw [listVec_matMulVecList hlen hrows hu, hmat, mulVec_transpose]

private lemma ratListDot_matMulVecList {m n : ℕ} {M : List (List ℚ)} {xL yL : List ℚ}
    (hMlen : M.length = m) (hMrows : ∀ r ∈ M, r.length = n)
    (hx : xL.length = m) (hy : yL.length = n) :
    ratListDot m (xL.take m) (matMulVecList m n M yL) =
      listVec m xL ⬝ᵥ (listMat m n M *ᵥ listVec n yL) := by
  rw [List.take_of_length_le hx.le, ratListDot_eq_sum hx (by simp [matMulVecList]),
    listVec_matMulVecList hMlen hMrows hy]

private lemma listVec_mixPureListRat {m : ℕ} (α : ℚ) (z : List ℚ) (idx : Fin m) :
    listVec m (mixPureListRat m α z idx.val) = mixPureRat α (listVec m z) idx := by
  ext i
  dsimp only [listVec, mixPureListRat, mixPureRat]
  rw [List.getD_map_range _ 0 i.isLt]
  simp only [Fin.ext_iff]

private lemma argmaxListRat_eq_argmaxFinRat {m : ℕ} [NeZero m] (l : List ℚ) :
    argmaxListRat m l = (argmaxFinRat (listVec m l)).val := by
  obtain ⟨k, hk_lt, hfind, _⟩ := find?_argmax_nat_eq_some (NeZero.pos m) (fun k => l.getD k 0)
  have hcongr := (find?_range_argmax_congr (listVec m l) (fun k => l.getD k 0) fun _ => rfl).trans
    hfind
  dsimp only [argmaxListRat, argmaxFinRat]
  rw [hfind, hcongr]
  simp [hk_lt]

private lemma listMax_eq_finMax {m : ℕ} [NeZero m] {l : List ℚ} {v : Fin m → ℚ}
    (h : listVec m l = v) : l.getD (argmaxListRat m l) 0 = v (argmaxFinRat v) := by
  rw [argmaxListRat_eq_argmaxFinRat, h]
  exact congrFun h _

private lemma bbmRefineOrientedList_eq_rat {m n : ℕ} [NeZero m] [NeZero n]
    {matA matB : List (List ℚ)} {xL yL : List ℚ}
    (hAlen : matA.length = m) (hBlen : matB.length = m)
    (hArows : ∀ r ∈ matA, r.length = n) (hBrows : ∀ r ∈ matB, r.length = n)
    (hx : xL.length = m) (hy : yL.length = n) :
    let out := bbmRefineOrientedList m n matA matB xL yL
    let p := bbmRefineOrientedRat (listMat m n matA) (listMat m n matB)
      (listVec m xL) (listVec n yL)
    out.x.length = m ∧ out.y.length = n ∧ listVec m out.x = p.1 ∧ listVec n out.y = p.2 := by
  have hAy := listVec_matMulVecList hAlen hArows hy
  have hu₁ := ratListDot_matMulVecList hAlen hArows hx hy
  have hu₂ := ratListDot_matMulVecList hBlen hBrows hx hy
  dsimp only [bbmRefineOrientedList, bbmRefineOrientedRat]
  rw [listMax_eq_finMax hAy, hu₁]
  set g₁ := (listMat m n matA *ᵥ listVec n yL)
    (argmaxFinRat (listMat m n matA *ᵥ listVec n yL)) -
      listVec m xL ⬝ᵥ (listMat m n matA *ᵥ listVec n yL)
  by_cases hle : g₁ ≤ bbmRatApproxBound
  · simp only [hle, ↓reduceIte]
    rw [List.take_of_length_le hx.le, List.take_of_length_le hy.le]
    exact ⟨hx, hy, rfl, rfl⟩
  · simp only [hle, ↓reduceIte]
    set α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    set i₁ : Fin m := argmaxFinRat (listMat m n matA *ᵥ listVec n yL)
    have hi₁ : argmaxListRat m (matMulVecList m n matA yL) = i₁.val := by
      rw [argmaxListRat_eq_argmaxFinRat, hAy]
    have hxHat := listVec_mixPureListRat α xL i₁
    have hj₂ : argmaxListRat n
        (matMulVecList n m (transposeRatList m n matB) (mixPureListRat m α xL i₁.val)) =
        (argmaxFinRat (mixPureRat α (listVec m xL) i₁ ᵥ* listMat m n matB)).val := by
      rw [argmaxListRat_eq_argmaxFinRat,
        listVec_matMulVecList_transpose (length_mixPureListRat ..), hxHat]
    rw [hi₁, hj₂, hu₂, show (matMulVecList n m (transposeRatList m n matB) xL).getD _ 0 =
        (listVec m xL ᵥ* listMat m n matB) _ from congrFun (listVec_matMulVecList_transpose hx) _]
    exact ⟨length_mixPureListRat .., length_mixPureListRat .., hxHat, listVec_mixPureListRat _ yL _⟩

/-- **Soundness of `bbmRefineFromZeroSum`**: whenever `inp.code` is well-formed with payoffs in
`[0, 1]` and `inp.zeroSumEq` has lengths `(rows, cols)` and induces a Nash equilibrium of
`inp.code.toGame.zeroSumDiff`, `bbmRefineFromZeroSum inp` produces a `(73 / 200)`-approximate
(`< 3 / 8`) Nash equilibrium of `inp.code.toGame`. -/
theorem bbmRefineFromZeroSum_isApproxNash {inp : BimatrixZeroSumInput}
    (hc : inp.code.WellFormed)
    (hA : ∀ i j, inp.code.toMatA i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, inp.code.toMatB i j ∈ Set.Icc (0 : ℚ) 1)
    (hxlen : inp.zeroSumEq.x.length = inp.code.rows)
    (hylen : inp.zeroSumEq.y.length = inp.code.cols)
    (hzs : inp.code.toGame.zeroSumDiff.IsNash
      (strategyVec inp.zeroSumEq.x) (strategyVec inp.zeroSumEq.y)) :
    let out := bbmRefineFromZeroSum inp
    out.x.length = inp.code.rows ∧ out.y.length = inp.code.cols ∧
      inp.code.toGame.IsApproxNash (bbmRatApproxBound : ℝ)
        (strategyVec out.x) (strategyVec out.y) := by
  rcases inp with ⟨c, ⟨xL, yL⟩⟩
  dsimp only at hc hA hB hxlen hylen hzs ⊢
  have hwfB : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  obtain ⟨hrows, hcols, hBlen, hArows, hBrows⟩ := hc
  have : NeZero c.rows := ⟨hrows.ne'⟩
  have : NeZero c.cols := ⟨hcols.ne'⟩
  have hmain := isApproxNash_bbmRefineRat (listMat c.rows c.cols c.matA)
    (listMat c.rows c.cols c.matB) hA hB (xStar := listVec c.rows xL) (yStar := listVec c.cols yL)
    hzs
  have hmax₁ :=
    listMax_eq_finMax (listVec_matMulVecList (m := c.rows) (n := c.cols) rfl hArows hylen)
  have hmax₂ :=
    listMax_eq_finMax (listVec_matMulVecList_transpose (M := c.matB) (n := c.cols) hxlen)
  have hu₁ := ratListDot_matMulVecList (m := c.rows) (n := c.cols) rfl hArows hxlen hylen
  have hu₂ := ratListDot_matMulVecList (m := c.rows) (n := c.cols) hBlen hBrows hxlen hylen
  dsimp only [bbmRefineFromZeroSum]
  simp only [hwfB, hxlen, hylen, decide_true, Bool.and_self, ↓reduceIte]
  rw [hmax₁, hmax₂, hu₁, hu₂]
  dsimp only [bbmRefineRat] at hmain
  set xV := listVec c.rows xL
  set yV := listVec c.cols yL
  set mA := listMat c.rows c.cols c.matA
  set mB := listMat c.rows c.cols c.matB
  by_cases hcmp : (xV ᵥ* mB) (argmaxFinRat (xV ᵥ* mB)) - xV ⬝ᵥ (mB *ᵥ yV) ≤
      (mA *ᵥ yV) (argmaxFinRat (mA *ᵥ yV)) - xV ⬝ᵥ (mA *ᵥ yV)
  · simp only [hcmp, ↓reduceIte] at hmain ⊢
    obtain ⟨hlx, hly, hgx, hgy⟩ :=
      bbmRefineOrientedList_eq_rat (m := c.rows) (n := c.cols) rfl hBlen hArows hBrows hxlen hylen
    exact ⟨hlx, hly, strategyVec_eq_of_listVec hgx ▸ strategyVec_eq_of_listVec hgy ▸ hmain⟩
  · simp only [hcmp, ↓reduceIte] at hmain ⊢
    obtain ⟨hTB_len, hTB_rows, hTB_mat⟩ := transposeRatList_spec c.rows c.cols c.matB
    obtain ⟨hTA_len, hTA_rows, hTA_mat⟩ := transposeRatList_spec c.rows c.cols c.matA
    obtain ⟨hlx, hly, hgx, hgy⟩ :=
      bbmRefineOrientedList_eq_rat hTB_len hTA_len hTB_rows hTA_rows hylen hxlen
    rw [hTB_mat, hTA_mat] at hgx hgy
    exact ⟨hly, hlx, strategyVec_eq_of_listVec hgy ▸ strategyVec_eq_of_listVec hgx ▸ hmain⟩

end Cslib.GameTheory
