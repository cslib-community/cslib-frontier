/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
import CslibFrontier.GameTheory.Bimatrix.RationalVertex
import CslibFrontier.GameTheory.Bimatrix.ShapleyOrientation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.Circuit.Rational.Runtime.Point
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Two-player Nash equilibrium is in PPAD

Finding a mixed Nash equilibrium of a two-player bimatrix game with rational payoffs belongs to
`PPAD` [Papadimitriou1994PPAD], [vonStengel2007], Chapter 3.

The encoded game type `BimatrixCode` (under `encBimatrix`), strategy-pair encoding `StrategyPair`
(under `encWitness`), exact rational Nash search relation `BimatrixNash`, and its `FNP` membership
are developed in `CslibFrontier.GameTheory.Bimatrix.FNP`.

The reduction to `EndOfLine` normalizes `(A, B)` to positive integers in `[1, H]`, perturbs the
right-hand sides of the best-response polytopes `(P, Q)` by powers of `K_B = 2 ^ bitBound m n H`,
and walks completely-labelled / `k₀ = 0`-almost-completely-labelled basis pairs `(T₁, T₂)`
represented by `2 * (m + n)` bits (with the artificial origin `(T₁⁰, T₂⁰)` mapped to `0^(2(m+n))`).
Incident half-edges are oriented by Shapley's determinant index (`ShapleyOrientation`), pivoting
without division via `detRows` and `cramerRows`. Every unbalanced non-origin vertex yields an
unperturbed exact rational Nash equilibrium by Cramer rounding (`RationalVertex`), giving a
polynomial-time search reduction to `endOfLineRel` (`BimatrixNash_mem_PPAD`).

## Main definitions

* `Cslib.GameTheory.BimatrixCode.vertexLen`, `Cslib.GameTheory.BimatrixCode.pred`,
  `Cslib.GameTheory.BimatrixCode.succ`: polynomial-time Shapley-oriented Lemke–Howson graph maps.
* `Cslib.GameTheory.BimatrixCode.extractNash`: polynomial-time exact rational Nash witness
  extractor.

## Main results

* `Cslib.GameTheory.BimatrixCode.BimatrixNash.isNash`: witnesses of well-formed codes decode to
  mixed Nash equilibria of `c.toGame`.
* `Cslib.GameTheory.BimatrixCode.extractNash_sound`: every end-of-line witness extracts via
  `extractNash` to a valid rational Nash equilibrium witness.
* `Cslib.GameTheory.BimatrixCode.BimatrixNash_searchReducible_endOfLineRel`,
  `Cslib.GameTheory.BimatrixCode.BimatrixNash_mem_PPAD`: two-player Nash is in `PPAD`.
* `Cslib.GameTheory.BimatrixCode.BimatrixNash_mem_TFNP`,
  `Cslib.GameTheory.BimatrixCode.BimatrixNash_isTotalSearch`,
  `Cslib.GameTheory.BimatrixCode.BimatrixNash_searchReducible_EndOfLine`: totality and
  `EndOfLine` reduction corollaries.

## References

* [C. E. Lemke and J. T. Howson, Jr., *Equilibrium points of bimatrix games*][LemkeHowson1964]
* [L. S. Shapley, *A note on the Lemke–Howson algorithm*][Shapley1974]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs of
  existence*][Papadimitriou1994PPAD]
* [B. von Stengel, *Equilibrium computation for two-player games in strategic and extensive
  form*][vonStengel2007], Chapter 3
-/

public section

namespace Cslib.GameTheory.BimatrixCode

open Cslib Cslib.BitString Cslib.Circuits.Rational Cslib.Complexity Cslib.GameTheory.BimatrixGame
  Mathlib.Tactic.Matrix Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Positive normalization, vertex encoding, and polytope execution -/

/-- Sum of absolute scaled entries of a rational matrix. -/
private def matAbsSum (D : ℤ) (M : List (List ℚ)) : ℤ :=
  (M.map fun row => (row.map fun q => |scaledEntry D q|).sum).sum

/-- Positive integer shift `1 + ∑ |scaled entries|` ensuring all payoffs are strictly positive. -/
private def shiftVal (c : BimatrixCode) : ℤ :=
  let D := clearScale c
  1 + matAbsSum D c.matA + matAbsSum D c.matB

/-- Positive entry upper bound `H = 2 * (shiftVal c).natAbs`. -/
private def HVal (c : BimatrixCode) : ℕ :=
  2 * (shiftVal c).natAbs

/-- Positive integer normalized payoff matrices `posMat c M`. -/
private def posMat (c : BimatrixCode) (M : List (List ℚ)) : List (List ℤ) :=
  M.map fun row => row.map fun q => scaledEntry (clearScale c) q + shiftVal c

@[local fun_prop]
private theorem intBin_abs' {α : Type} {encIn : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => |f x|) encIn encIntBin := by
  simpa only [Int.natCast_natAbs] using
    (by fun_prop : ComputableInPolyTime (fun x => ((f x).natAbs : ℤ)) encIn encIntBin)

@[local fun_prop]
private theorem shiftVal_polytime :
    ComputableInPolyTime shiftVal encBimatrix encIntBin := by
  polytime [shiftVal, matAbsSum]

@[local fun_prop]
private theorem HVal_polytime :
    ComputableInPolyTime HVal encBimatrix encNat := by
  polytime [HVal]

@[local fun_prop]
private theorem posMat_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {M : α → List (List ℚ)}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => posMat (c x) (M x)) encIn encIntTable := by
  polytime [posMat]

@[instance_reducible]
private def sumLinearOrder (m n : ℕ) : LinearOrder (Fin m ⊕ Fin n) :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

private local instance (priority := high) instLinearOrderFinSumPPAD (m n : ℕ) :
    LinearOrder (Fin m ⊕ Fin n) :=
  sumLinearOrder m n

private local instance (priority := high) instLEFinSumPPAD (m n : ℕ) :
    LE (Fin m ⊕ Fin n) :=
  (sumLinearOrder m n).toLE

private local instance (priority := high) instLTFinSumPPAD (m n : ℕ) :
    LT (Fin m ⊕ Fin n) :=
  (sumLinearOrder m n).toLT

private def finsetOfList (m n : ℕ) (L : List ℕ) : Finset (Fin m ⊕ Fin n) :=
  Finset.univ.filter fun r => (finSumFinEquiv r).val ∈ L

@[simp]
private lemma mem_finsetOfList {m n : ℕ} {L : List ℕ} {r : Fin m ⊕ Fin n} :
    r ∈ finsetOfList m n L ↔ (finSumFinEquiv r).val ∈ L := by
  simp [finsetOfList]

@[simp]
private lemma mem_finsetOfList_symm {m n : ℕ} {L : List ℕ} {a : ℕ} (ha : a < m + n) :
    finSumFinEquiv.symm ⟨a, ha⟩ ∈ finsetOfList m n L ↔ a ∈ L := by
  simp [mem_finsetOfList]

private lemma card_finsetOfList {m n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hlt : ∀ k ∈ L, k < m + n) : (finsetOfList m n L).card = L.length := by
  have himg : finsetOfList m n L = L.attach.toFinset.image (fun x =>
      finSumFinEquiv.symm ⟨x.val, hlt x.val x.property⟩) := by
    ext r
    simp only [mem_finsetOfList, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and]
    exact ⟨fun hr => ⟨⟨(finSumFinEquiv r).val, hr⟩, by simp⟩,
      fun ⟨⟨k, hk⟩, hEq⟩ => by simpa [← hEq] using hk⟩
  rw [himg, Finset.card_image_of_injective]
  · simp [List.toFinset_card_of_nodup (List.nodup_attach.2 hnd)]
  · exact fun x y hxy => Subtype.ext (by simpa using congrArg (fun z => (finSumFinEquiv z).val) hxy)

/-- Sorted list of `k` row indices strictly below `m + n`, representing a `k`-element basis. -/
private structure IsBasisList (m n k : ℕ) (T : List ℕ) : Prop where
  sorted : T.Pairwise (· < ·)
  lt : ∀ r ∈ T, r < m + n
  len : T.length = k

private lemma IsBasisList.card {m n k : ℕ} {T : List ℕ} (h : IsBasisList m n k T) :
    (finsetOfList m n T).card = k :=
  (card_finsetOfList h.sorted.nodup h.lt).trans h.len

private lemma orderIsoOfFin_finsetOfList {m n k : ℕ} {L : List ℕ} (hL : IsBasisList m n k L)
    (i : Fin k) :
    (finSumFinEquiv ((finsetOfList m n L).orderIsoOfFin hL.card i).val).val = L.getD i.val 0 := by
  let e : Fin k ≃o finsetOfList m n L := (finsetOfList m n L).orderIsoOfFin hL.card
  let f : Fin k → ℕ := fun j => (finSumFinEquiv (e j).val).val
  have hf_mono : StrictMono f := fun a b hab =>
    Nat.lt_of_le_of_ne (e.le_iff_le.2 hab.le) fun h =>
      hab.ne <| e.injective <| Subtype.ext <| finSumFinEquiv.injective <| Fin.ext h
  have hsort_ofFn : (List.ofFn f).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun a b _ _ hab => by
      simpa only [List.getElem_ofFn] using hf_mono (Fin.mk_lt_mk.2 hab)
  have heq : List.ofFn f = L := hsort_ofFn.eq_of_mem_iff hL.sorted fun x => by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ mem_finsetOfList.1 (e j).property, fun hx =>
      ⟨e.symm ⟨finSumFinEquiv.symm ⟨x, hL.lt x hx⟩, by simp [hx]⟩, by simp [f]⟩⟩
  exact (List.getD_ofFn f i 0).symm.trans (congrArg (·.getD i.val 0) heq)

private lemma IsBasisList.orderIso_eq_symm {m n k : ℕ} {T : List ℕ} (h : IsBasisList m n k T)
    (i : Fin k) :
    ((finsetOfList m n T).orderIsoOfFin h.card i).val =
      finSumFinEquiv.symm ⟨T.getD i.val 0, h.lt _ (List.getD_mem 0 (h.len ▸ i.isLt))⟩ := by
  apply finSumFinEquiv.injective
  ext
  simpa only [Equiv.apply_symm_apply] using orderIsoOfFin_finsetOfList h i

private lemma eq_of_finsetOfList_eq {m n : ℕ} {L₁ L₂ : List ℕ}
    (hs₁ : L₁.Pairwise (· < ·)) (hs₂ : L₂.Pairwise (· < ·))
    (hlt₁ : ∀ r ∈ L₁, r < m + n) (hlt₂ : ∀ r ∈ L₂, r < m + n)
    (hfin : finsetOfList m n L₁ = finsetOfList m n L₂) : L₁ = L₂ :=
  hs₁.eq_of_mem_iff hs₂ fun k => by
    by_cases hk : k < m + n
    · simpa only [mem_finsetOfList_symm hk] using
        Finset.ext_iff.1 hfin (finSumFinEquiv.symm ⟨k, hk⟩)
    · exact ⟨fun h => absurd (hlt₁ k h) hk, fun h => absurd (hlt₂ k h) hk⟩

private lemma isBasisList_range_rows (m n : ℕ) : IsBasisList m n m (List.range m) :=
  ⟨List.pairwise_lt_range, fun _ hr => by rw [List.mem_range] at hr; omega, List.length_range⟩

private lemma isBasisList_map_add_rows (m n : ℕ) :
    IsBasisList m n n ((List.range n).map (· + m)) :=
  ⟨List.pairwise_lt_range.map _ fun _ _ h => by omega,
    fun _ hr => by rcases List.mem_map.1 hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega,
    by simp⟩

/-- Positive normalized integer matrix `A` of `c`. -/
private def posMatA (c : BimatrixCode) : Matrix (Fin c.rows) (Fin c.cols) ℤ :=
  fun i j => ((posMat c c.matA).getD i.val []).getD j.val 0

/-- Positive normalized integer matrix `B` of `c`. -/
private def posMatB (c : BimatrixCode) : Matrix (Fin c.rows) (Fin c.cols) ℤ :=
  fun i j => ((posMat c c.matB).getD i.val []).getD j.val 0

private lemma matAbsSum_nonneg (D : ℤ) (M : List (List ℚ)) : 0 ≤ matAbsSum D M :=
  List.sum_nonneg fun _ hx => by
    rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
    exact List.sum_nonneg fun _ hy => by
      rcases List.mem_map.1 hy with ⟨_, _, rfl⟩; exact abs_nonneg _

private lemma posMat_getD_eq {c : BimatrixCode} (hc : c.WellFormed)
    (i : Fin c.rows) (j : Fin c.cols) :
    posMatA c i j = scaledEntry (clearScale c) (c.toMatA i j) + shiftVal c ∧
      posMatB c i j = scaledEntry (clearScale c) (c.toMatB i j) + shiftVal c := by
  have aux {M : List (List ℚ)} (hlen : M.length = c.rows) (hrows : ∀ r ∈ M, r.length = c.cols) :
      ((posMat c M).getD i.val []).getD j.val 0 =
        scaledEntry (clearScale c) ((M.getD i.val []).getD j.val 0) + shiftVal c := by
    have hi : i.val < M.length := by rw [hlen]; exact i.isLt
    have hj : j.val < (M.getD i.val []).length := by
      rw [hrows _ (List.getD_mem [] hi)]; exact j.isLt
    rw [posMat, List.getD_map_of_lt _ M [] [] hi, List.getD_map_of_lt _ (M.getD i.val []) 0 0 hj]
  exact ⟨aux rfl hc.2.2.2.1, aux hc.2.2.1 hc.2.2.2.2⟩

private lemma abs_scaledEntry_lt_shiftVal {c : BimatrixCode} (hc : c.WellFormed)
    (i : Fin c.rows) (j : Fin c.cols) :
    |scaledEntry (clearScale c) (c.toMatA i j)| < shiftVal c ∧
      |scaledEntry (clearScale c) (c.toMatB i j)| < shiftVal c := by
  have aux {M : List (List ℚ)} (hlen : M.length = c.rows) (hrows : ∀ r ∈ M, r.length = c.cols) :
      |scaledEntry (clearScale c) ((M.getD i.val []).getD j.val 0)| ≤
        matAbsSum (clearScale c) M := by
    have hrmem := List.getD_mem (l := M) [] (by rw [hlen]; exact i.isLt)
    have hqmem := List.getD_mem (l := M.getD i.val []) 0 (by rw [hrows _ hrmem]; exact j.isLt)
    have h1 : |scaledEntry (clearScale c) ((M.getD i.val []).getD j.val 0)| ≤
        ((M.getD i.val []).map fun q => |scaledEntry (clearScale c) q|).sum :=
      List.single_le_sum (fun _ hx => by
        rcases List.mem_map.1 hx with ⟨_, _, rfl⟩; exact abs_nonneg _)
        _ (List.mem_map.2 ⟨_, hqmem, rfl⟩)
    exact h1.trans (List.single_le_sum (fun _ hx => by
      rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
      exact List.sum_nonneg fun _ hy => by
        rcases List.mem_map.1 hy with ⟨_, _, rfl⟩; exact abs_nonneg _)
      _ (List.mem_map.2 ⟨_, hrmem, rfl⟩))
  have hA := aux rfl hc.2.2.2.1
  have hB := aux hc.2.2.1 hc.2.2.2.2
  have := matAbsSum_nonneg (clearScale c) c.matA
  have := matAbsSum_nonneg (clearScale c) c.matB
  dsimp only [shiftVal, toMatA, toMatB] at *
  exact ⟨by omega, by omega⟩

private lemma shiftVal_pos (c : BimatrixCode) : 1 ≤ shiftVal c := by
  have := matAbsSum_nonneg (clearScale c) c.matA
  have := matAbsSum_nonneg (clearScale c) c.matB
  dsimp only [shiftVal]
  omega

private lemma posMat_bounds {c : BimatrixCode} (hc : c.WellFormed)
    (i : Fin c.rows) (j : Fin c.cols) :
    1 ≤ HVal c ∧ 1 ≤ posMatA c i j ∧ posMatA c i j ≤ (HVal c : ℤ) ∧
      1 ≤ posMatB c i j ∧ posMatB c i j ≤ (HVal c : ℤ) := by
  have hs := shiftVal_pos c
  have hH : (HVal c : ℤ) = 2 * shiftVal c := by
    dsimp only [HVal]; push_cast; rw [abs_of_nonneg (by omega)]
  obtain ⟨hposA, hposB⟩ := posMat_getD_eq hc i j
  obtain ⟨habsA, habsB⟩ := abs_scaledEntry_lt_shiftVal hc i j
  have hbd {p s : ℤ} (hp : p = s + shiftVal c) (habs : |s| < shiftVal c) :
      1 ≤ p ∧ p ≤ (HVal c : ℤ) := by
    have := neg_abs_le s; have := le_abs_self s; exact ⟨by omega, by omega⟩
  exact ⟨by omega, (hbd hposA habsA).1, (hbd hposA habsA).2,
    (hbd hposB habsB).1, (hbd hposB habsB).2⟩

private lemma isNash_posMat {c : BimatrixCode} (hc : c.WellFormed)
    (x : Fin c.rows → ℝ) (y : Fin c.cols → ℝ) :
    ({ A := (posMatA c).map Int.cast, B := (posMatB c).map Int.cast } :
        BimatrixGame (Fin c.rows) (Fin c.cols)).IsNash x y ↔ c.toGame.IsNash x y := by
  have hDc : (0 : ℝ) < (clearScale c : ℝ) := by exact_mod_cast clearScale_pos c
  have hentry {M : List (List ℚ)} (hM : M = c.matA ∨ M = c.matB)
      (hlen : M.length = c.rows) (hrows : ∀ r ∈ M, r.length = c.cols)
      {P : Matrix (Fin c.rows) (Fin c.cols) ℤ}
      (hP : ∀ i j, P i j = scaledEntry (clearScale c) ((M.getD i.val []).getD j.val 0) + shiftVal c)
      (i : Fin c.rows) (j : Fin c.cols) :
      ((P.map Int.cast) i j : ℝ) =
        (clearScale c : ℝ) * (((M.getD i.val []).getD j.val 0 : ℚ) : ℝ) + (shiftVal c : ℝ) := by
    have hrmem := List.getD_mem (l := M) [] (by rw [hlen]; exact i.isLt)
    have hsc := congrArg (Rat.cast : ℚ → ℝ)
      (scaledEntry_cast (den_dvd_clearScale hM hrmem
        (List.getD_mem 0 (by rw [hrows _ hrmem]; exact j.isLt))))
    simp only [Matrix.map_apply, hP i j, Int.cast_add, Rat.cast_mul, Rat.cast_intCast] at hsc ⊢
    rw [hsc]
  let GD : BimatrixGame (Fin c.rows) (Fin c.cols) :=
    ⟨(clearScale c : ℝ) • c.toGame.A, (clearScale c : ℝ) • c.toGame.B⟩
  have hadd : ({ A := (posMatA c).map Int.cast, B := (posMatB c).map Int.cast } :
        BimatrixGame (Fin c.rows) (Fin c.cols)) = GD.addConst (shiftVal c : ℝ) := by
    refine congr_arg₂ BimatrixGame.mk ?_ ?_ <;> ext i j
    · rw [BimatrixGame.addConst_A_apply]
      exact hentry (.inl rfl) rfl hc.2.2.2.1 (fun a b => (posMat_getD_eq hc a b).1) i j
    · rw [BimatrixGame.addConst_B_apply]
      exact hentry (.inr rfl) hc.2.2.1 hc.2.2.2.2 (fun a b => (posMat_getD_eq hc a b).2) i j
  rw [hadd, BimatrixGame.isNash_addConst, BimatrixGame.isNash_smul hDc c.toGame]

private def bitBoundVal (c : BimatrixCode) : ℕ :=
  bitBound c.rows c.cols (HVal c)

/-- Target Shapley orientation `(-1) ^ (c.rows + c.cols)` computed without exponentiation. -/
private def targetSign (c : BimatrixCode) : ℤ :=
  if decide (((c.rows + c.cols : ℤ) - 2 * ((c.rows + c.cols : ℤ).tdiv 2)) = 0) then 1 else -1

private lemma targetSign_eq (c : BimatrixCode) :
    targetSign c = (-1 : ℤ) ^ (c.rows + c.cols) := by
  have hsub : ∀ k : ℕ, (k : ℤ) - 2 * ((k : ℤ).tdiv 2) = ((k % 2 : ℕ) : ℤ) := fun k => by
    change (k : ℤ) - 2 * ((k / 2 : ℕ) : ℤ) = _; have := Nat.div_add_mod k 2; omega
  dsimp only [targetSign]
  rw [← Int.natCast_add, hsub, ← Nat.div_add_mod (c.rows + c.cols) 2]
  rcases Nat.mod_two_eq_zero_or_one (c.rows + c.cols) with h | h <;> simp [h, pow_add, pow_mul]

private lemma targetSign_eq_one_or_neg_one (c : BimatrixCode) :
    targetSign c = 1 ∨ targetSign c = -1 := by
  rw [targetSign_eq]; exact neg_one_pow_eq_or ℤ _

/-- Vertex bit-length for the PPAD graph: `2 * (rows + cols)` on well-formed inputs, else `0`. -/
@[expose] def vertexLen (c : BimatrixCode) : ℕ :=
  if c.wellFormedB then 2 * (c.rows + c.cols) else 0

/-- Decode player-1 tight row indices in `[0 .. rows + cols - 1]` from bit string `u`,
XORed with the artificial origin mask `k < rows`. -/
private def decodeT₁ (c : BimatrixCode) (u : List Bool) : List ℕ :=
  (List.range (c.rows + c.cols)).filter fun k => (u.getD k false) != decide (k < c.rows)

/-- Decode player-2 tight row indices in `[0 .. rows + cols - 1]` from bit string `u`,
XORed with the artificial origin mask `rows ≤ k`. -/
private def decodeT₂ (c : BimatrixCode) (u : List Bool) : List ℕ :=
  (List.range (c.rows + c.cols)).filter fun k =>
    (u.getD (c.rows + c.cols + k) false) != decide (c.rows ≤ k)

/-- Encode basis label lists `(T₁, T₂)` into a `2 * (rows + cols)`-bit vertex string, mapping the
artificial origin `([0..m-1], [m..m+n-1])` to `0^(2*(m+n))`. -/
private def encodeNodes (c : BimatrixCode) (T₁ T₂ : List ℕ) : List Bool :=
  let d := c.rows + c.cols
  (List.range (2 * d)).map fun k =>
    if k < d then decide (k ∈ T₁) != decide (k < c.rows)
    else decide (k - d ∈ T₂) != decide (c.rows ≤ k - d)

private lemma length_encodeNodes (c : BimatrixCode) (T₁ T₂ : List ℕ) :
    (encodeNodes c T₁ T₂).length = 2 * (c.rows + c.cols) := by
  simp [encodeNodes]

private lemma encodeNodes_origin (c : BimatrixCode) :
    encodeNodes c (List.range c.rows) ((List.range c.cols).map (· + c.rows)) =
      zeroVertex (2 * (c.rows + c.cols)) := by
  refine List.ext_getElem (by simp [encodeNodes]) fun k hk1 _ => ?_
  simp only [encodeNodes, List.length_map, List.length_range] at hk1
  simp only [encodeNodes, zeroVertex, List.getElem_map, List.getElem_range, List.getElem_replicate]
  by_cases hkd : k < c.rows + c.cols
  · simp [hkd, List.mem_range, bne_self_eq_false]
  · have hmem : k - (c.rows + c.cols) ∈ (List.range c.cols).map (· + c.rows) ↔
        c.rows ≤ k - (c.rows + c.cols) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨_, _, hj⟩ => by omega,
        fun _ => ⟨k - (c.rows + c.cols) - c.rows, by omega, by omega⟩⟩
    simp [hkd, hmem, bne_self_eq_false]

private lemma decodeT₁_sorted (c : BimatrixCode) (u : List Bool) :
    (decodeT₁ c u).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma decodeT₂_sorted (c : BimatrixCode) (u : List Bool) :
    (decodeT₂ c u).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma decodeT₁_lt (c : BimatrixCode) (u : List Bool) {k : ℕ} (hk : k ∈ decodeT₁ c u) :
    k < c.rows + c.cols := by
  simp only [decodeT₁, List.mem_filter, List.mem_range] at hk; exact hk.1

private lemma decodeT₂_lt (c : BimatrixCode) (u : List Bool) {k : ℕ} (hk : k ∈ decodeT₂ c u) :
    k < c.rows + c.cols := by
  simp only [decodeT₂, List.mem_filter, List.mem_range] at hk; exact hk.1

private lemma encodeNodes_decode {c : BimatrixCode} {u : List Bool}
    (hu : u.length = 2 * (c.rows + c.cols)) :
    encodeNodes c (decodeT₁ c u) (decodeT₂ c u) = u := by
  refine List.ext_getElem (by simp [encodeNodes, hu]) fun k hk1 hk2 => ?_
  simp only [encodeNodes, List.length_map, List.length_range] at hk1
  simp only [encodeNodes, List.getElem_map, List.getElem_range]
  have hget : u.getD k false = u[k] := List.getD_eq_getElem u false hk2
  by_cases hkd : k < c.rows + c.cols
  · simp only [hkd, ↓reduceIte, decodeT₁, List.mem_filter, List.mem_range, true_and, hget]
    cases u[k] <;> cases decide (k < c.rows) <;> decide
  · have hsumk : c.rows + c.cols + (k - (c.rows + c.cols)) = k := by omega
    simp only [hkd, ↓reduceIte, decodeT₂, List.mem_filter, List.mem_range,
      show k - (c.rows + c.cols) < c.rows + c.cols by omega, true_and, hsumk, hget]
    cases u[k] <;> cases decide (c.rows ≤ k - (c.rows + c.cols)) <;> decide

private lemma decodeT₁_encodeNodes {c : BimatrixCode} (T₁ T₂ : List ℕ) {k : ℕ}
    (hk : k < c.rows + c.cols) :
    k ∈ decodeT₁ c (encodeNodes c T₁ T₂) ↔ k ∈ T₁ := by
  simp only [decodeT₁, List.mem_filter, List.mem_range, hk, true_and]
  rw [List.getD_eq_getElem _ false (by simp [encodeNodes]; omega)]
  simp only [encodeNodes, List.getElem_map, List.getElem_range, hk, ↓reduceIte]
  cases hkT : decide (k ∈ T₁) <;> cases decide (k < c.rows) <;> simp_all

private lemma decodeT₂_encodeNodes {c : BimatrixCode} (T₁ T₂ : List ℕ) {k : ℕ}
    (hk : k < c.rows + c.cols) :
    k ∈ decodeT₂ c (encodeNodes c T₁ T₂) ↔ k ∈ T₂ := by
  simp only [decodeT₂, List.mem_filter, List.mem_range, hk, true_and]
  rw [List.getD_eq_getElem _ false (by simp [encodeNodes]; omega)]
  simp only [encodeNodes, List.getElem_map, List.getElem_range,
    show ¬ c.rows + c.cols + k < c.rows + c.cols by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  cases hkT : decide (k ∈ T₂) <;> cases decide (c.rows ≤ k) <;> simp_all

private lemma decodeT₁_encodeNodes_eq {c : BimatrixCode} {v : List Bool} {L₁ L₂ : List ℕ}
    (hv : v = encodeNodes c L₁ L₂) (hsort : L₁.Pairwise (· < ·))
    (hlt : ∀ k ∈ L₁, k < c.rows + c.cols) : decodeT₁ c v = L₁ :=
  (decodeT₁_sorted c v).eq_of_mem_iff hsort fun k =>
    ⟨fun hk => (decodeT₁_encodeNodes L₁ L₂ (decodeT₁_lt c v hk)).1 (hv ▸ hk),
     fun hk => hv ▸ (decodeT₁_encodeNodes L₁ L₂ (hlt k hk)).2 hk⟩

private lemma decodeT₂_encodeNodes_eq {c : BimatrixCode} {v : List Bool} {L₁ L₂ : List ℕ}
    (hv : v = encodeNodes c L₁ L₂) (hsort : L₂.Pairwise (· < ·))
    (hlt : ∀ k ∈ L₂, k < c.rows + c.cols) : decodeT₂ c v = L₂ :=
  (decodeT₂_sorted c v).eq_of_mem_iff hsort fun k =>
    ⟨fun hk => (decodeT₂_encodeNodes L₁ L₂ (decodeT₂_lt c v hk)).1 (hv ▸ hk),
     fun hk => hv ▸ (decodeT₂_encodeNodes L₁ L₂ (hlt k hk)).2 hk⟩

private lemma decodeT₁_zeroVertex (c : BimatrixCode) :
    decodeT₁ c (zeroVertex (2 * (c.rows + c.cols))) = List.range c.rows :=
  decodeT₁_encodeNodes_eq (encodeNodes_origin c).symm
    (isBasisList_range_rows c.rows c.cols).sorted (isBasisList_range_rows c.rows c.cols).lt

private lemma decodeT₂_zeroVertex (c : BimatrixCode) :
    decodeT₂ c (zeroVertex (2 * (c.rows + c.cols))) = (List.range c.cols).map (· + c.rows) :=
  decodeT₂_encodeNodes_eq (encodeNodes_origin c).symm
    (isBasisList_map_add_rows c.rows c.cols).sorted (isBasisList_map_add_rows c.rows c.cols).lt

@[local fun_prop]
private theorem bitBoundVal_polytime :
    ComputableInPolyTime bitBoundVal encBimatrix encUnary := by
  have hb : ComputableInPolyTime
      (fun c : BimatrixCode => 4 * (c.rows + c.cols) * (c.rows + c.cols + ((HVal c).size - 1) + 3))
      encBimatrix encUnary := by
    polytime
  exact hb.of_enc_eq fun c => by
    simp only [bitBoundVal, bitBound, ← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one]

@[local fun_prop]
private theorem targetSign_polytime :
    ComputableInPolyTime targetSign encBimatrix encIntBin := by
  polytime [targetSign]

@[local fun_prop]
private theorem vertexLen_polytime :
    ComputableInPolyTime vertexLen encBimatrix encUnary := by
  polytime [vertexLen]

@[local fun_prop]
private theorem decodeT₁_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {u : α → List Bool}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => decodeT₁ (c x) (u x)) encIn (encList encUnary) := by
  polytime [decodeT₁]

@[local fun_prop]
private theorem decodeT₂_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {u : α → List Bool}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => decodeT₂ (c x) (u x)) encIn (encList encUnary) := by
  polytime [decodeT₂]

@[local fun_prop]
private theorem encodeNodes_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {T₁ T₂ : α → List ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (h1 : ComputableInPolyTime T₁ encIn (encList encUnary))
    (h2 : ComputableInPolyTime T₂ encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => encodeNodes (c x) (T₁ x) (T₂ x)) encIn encBits := by
  polytime [encodeNodes]

/-- All `m + n` rows of `intMatP (posMatB c)` as `List (List ℤ)`. -/
private def allRowsP (c : BimatrixCode) : List (List ℤ) :=
  let Bpos := posMat c c.matB
  tabulateTable (c.rows + c.cols) c.rows fun r i =>
    if r < c.rows then if i = r then -1 else 0 else rowEntry Bpos i (r - c.rows)

/-- All `m + n` entries of the perturbed RHS `pertRhsPInt` for `P_ε`. -/
private def allRhsP (c : BimatrixCode) : List ℤ :=
  let E := bitBoundVal c
  (List.range (c.rows + c.cols)).map fun r =>
    if r < c.rows then 0
    else ((2 ^ (E * c.cols) : ℕ) : ℤ) + ((2 ^ (E * (c.cols - 1 - (r - c.rows))) : ℕ) : ℤ)

/-- All `m + n` rows of `intMatQ (posMatA c)` as `List (List ℤ)`. -/
private def allRowsQ (c : BimatrixCode) : List (List ℤ) :=
  let Apos := posMat c c.matA
  tabulateTable (c.rows + c.cols) c.cols fun r j =>
    if r < c.rows then rowEntry Apos r j else if j = r - c.rows then -1 else 0

/-- All `m + n` entries of the perturbed RHS `pertRhsQInt` for `Q_ε`. -/
private def allRhsQ (c : BimatrixCode) : List ℤ :=
  let E := bitBoundVal c
  (List.range (c.rows + c.cols)).map fun r =>
    if r < c.rows then
      ((2 ^ (E * c.rows) : ℕ) : ℤ) + ((2 ^ (E * (c.rows - 1 - r)) : ℕ) : ℤ)
    else 0

/-- All `m + n` entries of the unperturbed RHS `intRhsP`. -/
private def allIntRhsP (c : BimatrixCode) : List ℤ :=
  (List.range (c.rows + c.cols)).map fun r => if r < c.rows then 0 else 1

/-- All `m + n` entries of the unperturbed RHS `intRhsQ`. -/
private def allIntRhsQ (c : BimatrixCode) : List ℤ :=
  (List.range (c.rows + c.cols)).map fun r => if r < c.rows then 1 else 0

/-- Extract the `k × k` basis submatrix for row list `T` from full row table `allRows`. -/
private def subRows (k : ℕ) (allRows : List (List ℤ)) (T : List ℕ) : List (List ℤ) :=
  T.map fun r => (List.range k).map fun j => rowEntry allRows r j

/-- Extract the `k`-element RHS vector for row list `T` from full RHS list `rhsAll`. -/
private def subRhs (rhsAll : List ℤ) (T : List ℕ) : List ℤ :=
  T.map fun r => rhsAll.getD r 0

/-- Replace column `col` of `k × k` list matrix `M` with vector `rhs`. -/
private def updateColRows (k : ℕ) (M : List (List ℤ)) (col : ℕ) (rhs : List ℤ) :
    List (List ℤ) :=
  tabulateTable k k fun r j => if j = col then rhs.getD r 0 else rowEntry M r j

/-- Cramer vector `(det (M.updateCol i rhs))_{i < k}`. -/
private def cramerVecRows (k : ℕ) (M : List (List ℤ)) (rhs : List ℤ) : List ℤ :=
  (List.range k).map fun i => detRows (updateColRows k M i rhs)

/-- Executable feasibility check matching `IsFeasibleBasis` on `(k, allRows, rhsAll, T)`. -/
private def isFeasibleBasisRows (k d : ℕ) (allRows : List (List ℤ)) (rhsAll : List ℤ)
    (T : List ℕ) : Bool :=
  let M := subRows k allRows T
  let D := detRows M
  let cv := cramerVecRows k M (subRhs rhsAll T)
  decide (D ≠ 0) &&
    (List.range d).all fun r =>
      let row := (List.range k).map fun j => rowEntry allRows r j
      decide (D.sign * ListMatrix.dotProduct k row cv ≤ |D| * rhsAll.getD r 0)

@[local fun_prop]
private theorem allRowsP_polytime :
    ComputableInPolyTime allRowsP encBimatrix encIntTable := by
  polytime [allRowsP]

@[local fun_prop]
private theorem allRowsQ_polytime :
    ComputableInPolyTime allRowsQ encBimatrix encIntTable := by
  polytime [allRowsQ]

@[local fun_prop]
private theorem allRhsP_polytime :
    ComputableInPolyTime allRhsP encBimatrix (encList encIntBin) := by
  polytime [allRhsP]

@[local fun_prop]
private theorem allRhsQ_polytime :
    ComputableInPolyTime allRhsQ encBimatrix (encList encIntBin) := by
  polytime [allRhsQ]

@[local fun_prop]
private theorem allIntRhsP_polytime :
    ComputableInPolyTime allIntRhsP encBimatrix (encList encIntBin) := by
  polytime [allIntRhsP]

@[local fun_prop]
private theorem allIntRhsQ_polytime :
    ComputableInPolyTime allIntRhsQ encBimatrix (encList encIntBin) := by
  polytime [allIntRhsQ]

@[local fun_prop]
private theorem subRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {allRows : α → List (List ℤ)} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subRows (k x) (allRows x) (T x)) encIn encIntTable := by
  polytime [subRows]

@[local fun_prop]
private theorem subRhs_polytime {α : Type} {encIn : α ↪ List Bool}
    {rhsAll : α → List ℤ} {T : α → List ℕ}
    (hrhs : ComputableInPolyTime rhsAll encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subRhs (rhsAll x) (T x)) encIn (encList encIntBin) := by
  polytime [subRhs]

@[local fun_prop]
private theorem cramerVecRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {M : α → List (List ℤ)} {rhs : α → List ℤ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hM : ComputableInPolyTime M encIn encIntTable)
    (hrhs : ComputableInPolyTime rhs encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => cramerVecRows (k x) (M x) (rhs x))
      encIn (encList encIntBin) := by
  polytime [cramerVecRows, updateColRows]

@[local fun_prop]
private theorem isFeasibleBasisRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k d : α → ℕ} {allRows : α → List (List ℤ)} {rhsAll : α → List ℤ} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hrhs : ComputableInPolyTime rhsAll encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun x => isFeasibleBasisRows (k x) (d x) (allRows x) (rhsAll x) (T x)) encIn encBool := by
  have hM : ComputableInPolyTime (fun x => subRows (k x) (allRows x) (T x)) encIn encIntTable := by
    fun_prop
  have hcv : ComputableInPolyTime
      (fun x => cramerVecRows (k x) (subRows (k x) (allRows x) (T x)) (subRhs (rhsAll x) (T x)))
      encIn (encList encIntBin) := by fun_prop
  unfold isFeasibleBasisRows
  refine bool_and' (by fun_prop) (allWithInput (range.comp hd) ?_)
  have hrow : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (k p.1)).map fun j => rowEntry (allRows p.1) p.2 j)
      (encProd encIn encUnary) (encList encIntBin) := by fun_prop
  have hdot := listDotProduct.comp
    ((hk.comp (fst encIn encUnary)).prod (hrow.prod (hcv.comp (fst encIn encUnary))))
  exact intBin_le' (intBin_mul' (by fun_prop) hdot) (by fun_prop)

/-- Bundled integer inequality system `(M, b)` with its row-table and RHS-list representations. -/
private structure IntSystem (m n k : ℕ) where
  M : Matrix (Fin m ⊕ Fin n) (Fin k) ℤ
  b : Fin m ⊕ Fin n → ℤ
  rows : List (List ℤ)
  rhs : List ℤ
  hrows : ∀ (r : Fin (m + n)) (j : Fin k),
    rowEntry rows r.val j.val = M (finSumFinEquiv.symm r) j
  hrhs : ∀ (r : Fin (m + n)), rhs.getD r.val 0 = b (finSumFinEquiv.symm r)

private abbrev IntSystem.M_Q {m n k : ℕ} (S : IntSystem m n k) :
    Matrix (Fin m ⊕ Fin n) (Fin k) ℚ := S.M.map Int.cast

private abbrev IntSystem.b_Q {m n k : ℕ} (S : IntSystem m n k) :
    Fin m ⊕ Fin n → ℚ := fun r => (S.b r : ℚ)

private lemma subRows_eq_basisMat {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    (subRows k S.rows T).length = k ∧
      (∀ i j : Fin k, rowEntry (subRows k S.rows T) i.val j.val =
        basisMat S.M (finsetOfList m n T) hT.card i j) ∧
      detRows (subRows k S.rows T) = (basisMat S.M (finsetOfList m n T) hT.card).det := by
  have hsublen : (subRows k S.rows T).length = k := by simp [subRows, hT.len]
  have hentry : ∀ i j : Fin k, rowEntry (subRows k S.rows T) i.val j.val =
      basisMat S.M (finsetOfList m n T) hT.card i j := fun i j => by
    have hi : i.val < T.length := hT.len ▸ i.isLt
    change ((subRows k S.rows T).getD i.val []).getD j.val 0 = _
    rw [subRows, List.getD_map_of_lt _ T 0 [] hi, List.getD_map_range _ 0 j.isLt,
      S.hrows ⟨T.getD i.val 0, hT.lt _ (List.getD_mem 0 hi)⟩ j, ← hT.orderIso_eq_symm i]
    rfl
  exact ⟨hsublen, hentry, detRows_eq_det_of_rowEntry _ hsublen hentry⟩

private lemma cramerVecRows_eq_cramerVec {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    let cv := cramerVecRows k (subRows k S.rows T) (subRhs S.rhs T)
    cv.length = k ∧
      ∀ i : Fin k, cv.getD i.val 0 = cramerVec S.M S.b (finsetOfList m n T) hT.card i := by
  intro cv
  obtain ⟨_, hentry, _⟩ := subRows_eq_basisMat S hT
  have hsubRhs (r : Fin k) :
      (subRhs S.rhs T).getD r.val 0 = S.b ↑(((finsetOfList m n T).orderIsoOfFin hT.card) r) := by
    have hr : r.val < T.length := hT.len ▸ r.isLt
    rw [subRhs, List.getD_map_of_lt _ T 0 0 hr,
      S.hrhs ⟨T.getD r.val 0, hT.lt _ (List.getD_mem 0 hr)⟩, ← hT.orderIso_eq_symm r]
  refine ⟨by simp [cv, cramerVecRows], fun i => ?_⟩
  rw [show cv.getD i.val 0 = detRows (updateColRows k (subRows k S.rows T) i.val (subRhs S.rhs T))
      from List.getD_map_range _ 0 i.isLt]
  have hup_entry : ∀ r j : Fin k,
      rowEntry (updateColRows k (subRows k S.rows T) i.val (subRhs S.rhs T)) r.val j.val =
        ((basisMat S.M (finsetOfList m n T) hT.card).updateCol i
          (fun r => S.b ↑(((finsetOfList m n T).orderIsoOfFin hT.card) r))) r j := fun r j => by
    dsimp only [updateColRows]
    rw [rowEntry_tabulateTable, ite_eq_left ⟨r.isLt, j.isLt⟩, Matrix.updateCol_apply]
    by_cases hji : j = i
    · subst hji; simpa using hsubRhs r
    · simp only [Fin.val_ne_of_ne hji, hji, ↓reduceIte]; exact hentry r j
  rw [detRows_eq_det_of_rowEntry _ (by simp [updateColRows, tabulateTable]) hup_entry,
    ← Matrix.cramer_apply]
  rfl

private lemma isFeasibleBasisRows_iff {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    isFeasibleBasisRows k (m + n) S.rows S.rhs T = true ↔
      IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card := by
  obtain ⟨_, _, hdet⟩ := subRows_eq_basisMat S hT
  obtain ⟨_, hcv⟩ := cramerVecRows_eq_cramerVec S hT
  have hdot (r : Fin (m + n)) :
      ListMatrix.dotProduct k ((List.range k).map fun j => rowEntry S.rows r.val j)
        (cramerVecRows k (subRows k S.rows T) (subRhs S.rhs T)) =
        S.M (finSumFinEquiv.symm r) ⬝ᵥ cramerVec S.M S.b (finsetOfList m n T) hT.card := by
    rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
    exact Finset.sum_congr rfl fun j _ => by rw [List.getD_map_range _ 0 j.isLt, S.hrows r j, hcv j]
  simp only [isFeasibleBasisRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, hdet, IsFeasibleBasis]
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, fun r => ?_⟩, fun ⟨hne, h⟩ => ⟨hne, fun r hr => ?_⟩⟩
  · have h1 := h (finSumFinEquiv r).val (finSumFinEquiv r).isLt
    rwa [hdot (finSumFinEquiv r), S.hrhs (finSumFinEquiv r), Equiv.symm_apply_apply] at h1
  · rw [S.hrhs ⟨r, hr⟩, hdot ⟨r, hr⟩]; exact h (finSumFinEquiv.symm ⟨r, hr⟩)

/-! ### Section 2: Executable pivoting, Shapley orientation, and PPAD graph -/

private lemma finSumFinEquiv_symm_of_lt {m n r : ℕ} (hr : r < m) :
    finSumFinEquiv.symm ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right m n)⟩ = Sum.inl ⟨r, hr⟩ := by
  apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.castAdd_mk]

private lemma finSumFinEquiv_symm_of_le {m n r : ℕ} (hm : m ≤ r) (hr : r < m + n) :
    finSumFinEquiv.symm ⟨r, hr⟩ = Sum.inr ⟨r - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.natAdd_mk]
  ext; simp only; omega

private lemma rowEntry_tabulateTable_sumElim {m n k : ℕ} {h : ℕ → ℕ → ℤ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin k) ℤ}
    (hl : ∀ (i : Fin m) (j : Fin k), h i.val j.val = M (.inl i) j)
    (hr : ∀ (i : Fin n) (j : Fin k), h (m + i.val) j.val = M (.inr i) j)
    (r : Fin (m + n)) (j : Fin k) :
    rowEntry (tabulateTable (m + n) k h) r.val j.val = M (finSumFinEquiv.symm r) j := by
  rw [rowEntry_tabulateTable, ite_eq_left ⟨r.isLt, j.isLt⟩]
  by_cases hlt : r.val < m
  · rw [show r = ⟨r.val, by omega⟩ from rfl, finSumFinEquiv_symm_of_lt hlt]; exact hl ⟨r.val, hlt⟩ j
  · rw [finSumFinEquiv_symm_of_le (Nat.le_of_not_lt hlt) r.isLt, ← hr ⟨r.val - m, by omega⟩ j]
    exact congrFun (congrArg h (by dsimp only; omega)) j.val

private lemma neg_one_diag_ite {k : ℕ} (a b : Fin k) :
    (if b.val = a.val then (-1 : ℤ) else 0) = if a = b then -1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right (fun h => hab (Fin.ext h.symm)), ite_eq_right hab]

private lemma allRowsP_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) (j : Fin c.rows) :
    rowEntry (allRowsP c) r.val j.val = intMatP (posMatB c) (finSumFinEquiv.symm r) j :=
  rowEntry_tabulateTable_sumElim
    (fun i j => by rw [ite_eq_left i.isLt, intMatP_inl, neg_one_diag_ite])
    (fun i j => by simp [intMatP_inr, posMatB, rowEntry]) r j

private lemma allRowsQ_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) (j : Fin c.cols) :
    rowEntry (allRowsQ c) r.val j.val = intMatQ (posMatA c) (finSumFinEquiv.symm r) j :=
  rowEntry_tabulateTable_sumElim
    (fun i j => by rw [ite_eq_left i.isLt, intMatQ_inl]; rfl)
    (fun i j => by
      rw [ite_eq_right (by omega : ¬ c.rows + i.val < c.rows), Nat.add_sub_cancel_left,
        intMatQ_inr, neg_one_diag_ite]) r j

private lemma getD_map_range_sumElim {m n : ℕ} {h : ℕ → ℤ}
    {f' : Fin m → ℤ} {g' : Fin n → ℤ}
    (hf : ∀ i : Fin m, h i.val = f' i)
    (hg : ∀ j : Fin n, h (m + j.val) = g' j) (r : Fin (m + n)) :
    ((List.range (m + n)).map h).getD r.val 0 = Sum.elim f' g' (finSumFinEquiv.symm r) := by
  rw [List.getD_map_range _ 0 r.isLt]
  by_cases hr : r.val < m
  · rw [show r = ⟨r.val, by omega⟩ from rfl, finSumFinEquiv_symm_of_lt hr, Sum.elim_inl]
    exact hf ⟨r.val, hr⟩
  · rw [finSumFinEquiv_symm_of_le (Nat.le_of_not_lt hr) r.isLt, Sum.elim_inr,
      ← hg ⟨r.val - m, by omega⟩]
    exact congrArg h (by dsimp only; omega)

private lemma allRhsP_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) :
    (allRhsP c).getD r.val 0 =
      pertRhsPInt c.rows c.cols ((2 : ℤ) ^ bitBoundVal c) (finSumFinEquiv.symm r) :=
  getD_map_range_sumElim (fun i => ite_eq_left i.isLt) (fun _ => by simp [pow_mul]) r

private lemma allRhsQ_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) :
    (allRhsQ c).getD r.val 0 =
      pertRhsQInt c.rows c.cols ((2 : ℤ) ^ bitBoundVal c) (finSumFinEquiv.symm r) :=
  getD_map_range_sumElim (fun i => by simp [i.isLt, pow_mul]) (fun _ => by simp) r

private lemma allIntRhsP_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) :
    (allIntRhsP c).getD r.val 0 = intRhsP c.rows c.cols (finSumFinEquiv.symm r) :=
  getD_map_range_sumElim (fun i => ite_eq_left i.isLt) (fun _ => by simp) r

private lemma allIntRhsQ_spec (c : BimatrixCode) (r : Fin (c.rows + c.cols)) :
    (allIntRhsQ c).getD r.val 0 = intRhsQ c.rows c.cols (finSumFinEquiv.symm r) :=
  getD_map_range_sumElim (fun i => ite_eq_left i.isLt) (fun _ => by simp) r

private abbrev sysPertP (c : BimatrixCode) : IntSystem c.rows c.cols c.rows :=
  ⟨intMatP (posMatB c), pertRhsPInt c.rows c.cols ((2 : ℤ) ^ bitBoundVal c),
    allRowsP c, allRhsP c, allRowsP_spec c, allRhsP_spec c⟩

private abbrev sysPertQ (c : BimatrixCode) : IntSystem c.rows c.cols c.cols :=
  ⟨intMatQ (posMatA c), pertRhsQInt c.rows c.cols ((2 : ℤ) ^ bitBoundVal c),
    allRowsQ c, allRhsQ c, allRowsQ_spec c, allRhsQ_spec c⟩

private abbrev LHNode {c : BimatrixCode} (hc : c.WellFormed) : Type :=
  LemkeHowson.Node (sysPertP c).M_Q (sysPertP c).b_Q (sysPertQ c).M_Q (sysPertQ c).b_Q
    (.inl ⟨0, hc.1⟩)

private lemma pertP_nondegenerate {c : BimatrixCode} (hc : c.WellFormed) :
    IsNondegenerateSystem (sysPertP c).M_Q (sysPertP c).b_Q :=
  isNondegenerateSystem_pertP (posMat_bounds hc ⟨0, hc.1⟩ ⟨0, hc.2.1⟩).1
    (fun i j => ⟨(posMat_bounds hc i j).2.2.2.1, (posMat_bounds hc i j).2.2.2.2⟩)
    (by exact_mod_cast kernelVecBound_mul_lt_two_pow_bitBound hc.1 hc.2.1)

private lemma pertQ_nondegenerate {c : BimatrixCode} (hc : c.WellFormed) :
    IsNondegenerateSystem (sysPertQ c).M_Q (sysPertQ c).b_Q :=
  isNondegenerateSystem_pertQ (posMat_bounds hc ⟨0, hc.1⟩ ⟨0, hc.2.1⟩).1
    (fun i j => ⟨(posMat_bounds hc i j).2.1, (posMat_bounds hc i j).2.2.1⟩)
    (by exact_mod_cast kernelVecBound_mul_lt_two_pow_bitBound_symm hc.1 hc.2.1)

private lemma pertP_recession {c : BimatrixCode} (hc : c.WellFormed) (v : Fin c.rows → ℚ)
    (hv : (sysPertP c).M_Q *ᵥ v ≤ 0) : v = 0 :=
  recession_intMatP hc.2.1 (fun i j => (posMat_bounds hc i j).2.2.2.1) v hv

private lemma pertQ_recession {c : BimatrixCode} (hc : c.WellFormed) (v : Fin c.cols → ℚ)
    (hv : (sysPertQ c).M_Q *ᵥ v ≤ 0) : v = 0 :=
  recession_intMatQ hc.1 (fun i j => (posMat_bounds hc i j).2.1) v hv

/-- Sorted replacement `(T \ {l}) ∪ {c}` bounded below `d`. -/
private def replaceSorted (d : ℕ) (T : List ℕ) (l c : ℕ) : List ℕ :=
  (List.range d).filter fun x => decide (x = c) || (decide (x ∈ T) && !decide (x = l))

private lemma replaceSorted_sorted (d : ℕ) (T : List ℕ) (l c : ℕ) :
    (replaceSorted d T l c).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma replaceSorted_lt {d : ℕ} {T : List ℕ} {l c x : ℕ}
    (hx : x ∈ replaceSorted d T l c) : x < d := by
  simp only [replaceSorted, List.mem_filter, List.mem_range] at hx
  exact hx.1

private lemma mem_replaceSorted {d : ℕ} {T : List ℕ} {l c x : ℕ} :
    x ∈ replaceSorted d T l c ↔ x < d ∧ (x = c ∨ (x ∈ T ∧ x ≠ l)) := by
  simp only [replaceSorted, List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]

private lemma finsetOfList_replaceSorted {m n : ℕ} {T : List ℕ}
    {l' c' : Fin m ⊕ Fin n} :
    finsetOfList m n (replaceSorted (m + n) T (finSumFinEquiv l').val (finSumFinEquiv c').val) =
      insert c' ((finsetOfList m n T).erase l') := by
  ext r
  have heq : ∀ a b : Fin m ⊕ Fin n, (finSumFinEquiv a).val = (finSumFinEquiv b).val ↔ a = b :=
    fun a b => ⟨fun h => finSumFinEquiv.injective (Fin.ext h),
      congrArg fun z => (finSumFinEquiv z).val⟩
  simp only [mem_finsetOfList, Finset.mem_insert, Finset.mem_erase, mem_replaceSorted,
    (finSumFinEquiv r).isLt, true_and, ne_eq, heq, and_comm]

@[local fun_prop]
private lemma replaceSorted_polytime {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {T : α → List ℕ} {l c : α → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hT : ComputableInPolyTime T encIn (encList encUnary))
    (hl : ComputableInPolyTime l encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => replaceSorted (d x) (T x) (l x) (c x))
      encIn (encList encUnary) := by
  polytime [replaceSorted]

/-- Executable pivot step on a sorted basis list `T` dropping label `l`. -/
private def pivotBasisRows (k d : ℕ) (allRows : List (List ℤ)) (rhsAll : List ℤ)
    (T : List ℕ) (l : ℕ) : List ℕ :=
  ((List.range d).find? fun c =>
    !decide (c ∈ T) && isFeasibleBasisRows k d allRows rhsAll (replaceSorted d T l c)).elim T
    (replaceSorted d T l)

@[local fun_prop]
private theorem pivotBasisRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {k d : α → ℕ} {allRows : α → List (List ℤ)} {rhsAll : α → List ℤ}
    {T : α → List ℕ} {l : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hrhs : ComputableInPolyTime rhsAll encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary))
    (hl : ComputableInPolyTime l encIn encUnary) :
    ComputableInPolyTime (fun x => pivotBasisRows (k x) (d x) (allRows x) (rhsAll x) (T x) (l x))
      encIn (encList encUnary) := by
  polytime [pivotBasisRows]

private lemma pivotBasisRows_spec {m n k : ℕ} (S : IntSystem m n k)
    (hnd : IsNondegenerateSystem S.M_Q S.b_Q)
    (hrec : ∀ v : Fin k → ℚ, S.M_Q *ᵥ v ≤ 0 → v = 0)
    {T : List ℕ} (hT : IsBasisList m n k T)
    (hfb : IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card)
    {l' : Fin m ⊕ Fin n} (hl' : l' ∈ finsetOfList m n T) :
    let T' := pivotBasisRows k (m + n) S.rows S.rhs T (finSumFinEquiv l').val
    ∃ hT' : IsBasisList m n k T',
      IsFeasibleBasis S.M S.b (finsetOfList m n T') hT'.card ∧
        finsetOfList m n T' = tightRows S.M_Q S.b_Q
          (pivotVertex S.M_Q S.b_Q (ratBasisSol S.M S.b (finsetOfList m n T) hT.card) l') := by
  intro T'
  set l := (finSumFinEquiv l').val
  set x := ratBasisSol S.M S.b (finsetOfList m n T) hT.card
  obtain ⟨hx_v, _⟩ := isVertex_ratBasisSol_of_isFeasibleBasis hfb (K := ℚ)
  have htx : tightRows S.M_Q S.b_Q x = finsetOfList m n T := tightRows_ratBasisSol_eq hfb hnd
  have hl_tight : l' ∈ tightRows S.M_Q S.b_Q x := htx ▸ hl'
  obtain ⟨hy_v, _, hy_sub⟩ := hx_v.pivotVertex_spec hnd hrec hl_tight
  set y := pivotVertex S.M_Q S.b_Q x l'
  obtain ⟨hTy, hfb_y, -⟩ := exists_isFeasibleBasis_of_isVertex hnd hy_v
  set T_y := tightRows S.M_Q S.b_Q y
  have hTy' : T_y.card = k := hTy
  have hl'_not_y : l' ∉ T_y := hx_v.notMem_tightRows_pivotVertex hnd hrec hl_tight
  have hsub_erase : (finsetOfList m n T).erase l' ⊆ T_y := htx ▸ hy_sub
  have hcard_erase : ((finsetOfList m n T).erase l').card = k - 1 := by
    rw [Finset.card_erase_of_mem hl', hT.card]
  have hkpos : 1 ≤ k := hT.card ▸ Finset.card_pos.2 ⟨l', hl'⟩
  have hcard_sdiff : (T_y \ (finsetOfList m n T).erase l').card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_erase, hTy', hcard_erase]; omega
  obtain ⟨c', hc'eq⟩ := Finset.card_eq_one.1 hcard_sdiff
  have hc'_sdiff : c' ∈ T_y \ (finsetOfList m n T).erase l' := by simp [hc'eq]
  have hc'_not_Tset : c' ∉ finsetOfList m n T := fun h =>
    (Finset.mem_sdiff.1 hc'_sdiff).2 (Finset.mem_erase.2
      ⟨fun he => hl'_not_y (he ▸ (Finset.mem_sdiff.1 hc'_sdiff).1), h⟩)
  have hTy_eq : T_y = insert c' ((finsetOfList m n T).erase l') := by
    rw [← Finset.union_sdiff_of_subset hsub_erase, hc'eq, Finset.union_comm, Finset.singleton_union]
  set cNat := (finSumFinEquiv c').val
  have hrep_c_fin : finsetOfList m n (replaceSorted (m + n) T l cNat) = T_y := by
    rw [finsetOfList_replaceSorted, hTy_eq]
  have hrep_c : IsBasisList m n k (replaceSorted (m + n) T l cNat) :=
    ⟨replaceSorted_sorted _ _ _ _, fun _ hr => replaceSorted_lt hr,
      (card_finsetOfList (replaceSorted_sorted _ _ _ _).nodup
        fun _ hr => replaceSorted_lt hr).symm.trans (hrep_c_fin.symm ▸ hTy)⟩
  set p := fun c => !decide (c ∈ T) &&
    isFeasibleBasisRows k (m + n) S.rows S.rhs (replaceSorted (m + n) T l c)
  have htest_c : p cNat = true := by
    simp only [p, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨fun h => hc'_not_Tset (mem_finsetOfList.2 h), (isFeasibleBasisRows_iff S hrep_c).2 ?_⟩
    revert hfb_y; simp only [hrep_c_fin]; exact id
  obtain ⟨c₀, hfind⟩ := Option.isSome_iff_exists.1 <|
    List.find?_isSome.2 ⟨cNat, List.mem_range.2 (finSumFinEquiv c').isLt, htest_c⟩
  have hT'_eq : T' = replaceSorted (m + n) T l c₀ := by
    dsimp only [T', pivotBasisRows]; change ((List.range (m + n)).find? p).elim _ _ = _
    rw [hfind]; rfl
  have hc₀_lt : c₀ < m + n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hc₀_pred := List.find?_some hfind
  simp only [p, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc₀_pred
  set c₀' : Fin m ⊕ Fin n := finSumFinEquiv.symm ⟨c₀, hc₀_lt⟩
  have hc₀'_not_Tset : c₀' ∉ finsetOfList m n T := by
    rw [mem_finsetOfList_symm hc₀_lt]; exact hc₀_pred.1
  have hT'_fin : finsetOfList m n T' = insert c₀' ((finsetOfList m n T).erase l') := by
    rw [hT'_eq, ← show (finSumFinEquiv c₀').val = c₀ by simp [c₀']]
    exact finsetOfList_replaceSorted
  have hT'_card : (finsetOfList m n T').card = k := by
    rw [hT'_fin, Finset.card_insert_of_notMem fun h => hc₀'_not_Tset (Finset.mem_erase.1 h).2,
      hcard_erase]
    omega
  have hT' : IsBasisList m n k T' :=
    ⟨hT'_eq ▸ replaceSorted_sorted _ _ _ _, fun _ hr => replaceSorted_lt (hT'_eq ▸ hr),
      (card_finsetOfList (hT'_eq ▸ replaceSorted_sorted _ _ _ _).nodup
        fun _ hr => replaceSorted_lt (hT'_eq ▸ hr)).symm.trans hT'_card⟩
  have hfb_T' : IsFeasibleBasis S.M S.b (finsetOfList m n T') hT'.card :=
    (isFeasibleBasisRows_iff S hT').1 (hT'_eq ▸ hc₀_pred.2)
  set z := ratBasisSol S.M S.b (finsetOfList m n T') hT'.card
  have htz : tightRows S.M_Q S.b_Q z = finsetOfList m n T' := tightRows_ratBasisSol_eq hfb_T' hnd
  have hzx : z ≠ x := fun hzx => hc₀'_not_Tset (by
    have h : c₀' ∈ tightRows S.M_Q S.b_Q z := by rw [htz, hT'_fin]; exact Finset.mem_insert_self _ _
    rwa [hzx, htx] at h)
  have hz_erase : (tightRows S.M_Q S.b_Q x).erase l' ⊆ tightRows S.M_Q S.b_Q z := by
    rw [htx, htz, hT'_fin]; exact Finset.subset_insert _ _
  have hzy : z = y := hx_v.eq_pivotVertex hnd hrec hl_tight
    (isVertex_ratBasisSol_of_isFeasibleBasis hfb_T' (K := ℚ)).1 hzx hz_erase
  exact ⟨hT', hfb_T', by rw [← htz, hzy]⟩

private lemma leaveLabel_comm {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (A B : Finset κ) (k₀ : κ) :
    LemkeHowson.leaveLabel A B k₀ = LemkeHowson.leaveLabel B A k₀ := by
  simp only [LemkeHowson.leaveLabel, Finset.union_comm A B, Finset.inter_comm A B]

/-- Executable tie-breaking leaving label matching `ShapleyOrientation.leaveLabel` for `k₀ = 0`. -/
private def leaveLabelExec (T₁ T₂ : List ℕ) : ℕ :=
  if decide (0 ∈ T₁) || decide (0 ∈ T₂) then 0
  else (T₁.filter fun x => decide (x ∈ T₂)).getD 0 0

@[local fun_prop]
private theorem leaveLabelExec_polytime {α : Type} {encIn : α ↪ List Bool}
    {T₁ T₂ : α → List ℕ}
    (h1 : ComputableInPolyTime T₁ encIn (encList encUnary))
    (h2 : ComputableInPolyTime T₂ encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => leaveLabelExec (T₁ x) (T₂ x)) encIn encUnary := by
  polytime [leaveLabelExec]

private lemma leaveLabelExec_eq {m n : ℕ} (hm : 0 < m)
    {T₁ T₂ : List ℕ} (hsort₁ : T₁.Pairwise (· < ·)) (hlt₁ : ∀ r ∈ T₁, r < m + n) :
    (finSumFinEquiv (LemkeHowson.leaveLabel (finsetOfList m n T₁) (finsetOfList m n T₂)
      (Sum.inl ⟨0, hm⟩))).val = leaveLabelExec T₁ T₂ := by
  set T₁s := finsetOfList m n T₁
  set T₂s := finsetOfList m n T₂
  set k₀ : Fin m ⊕ Fin n := Sum.inl ⟨0, hm⟩
  have hk₀_mem : k₀ ∈ T₁s ∪ T₂s ↔ 0 ∈ T₁ ∨ 0 ∈ T₂ := by
    simp only [Finset.mem_union, T₁s, T₂s, mem_finsetOfList]; rfl
  by_cases h0 : 0 ∈ T₁ ∨ 0 ∈ T₂
  · simp [LemkeHowson.leaveLabel, hk₀_mem.2 h0, leaveLabelExec, h0, k₀]
  · simp only [LemkeHowson.leaveLabel, ite_eq_right (mt hk₀_mem.1 h0), leaveLabelExec,
      Bool.or_eq_true, decide_eq_true_eq, ite_eq_right h0]
    set F := T₁.filter fun x => decide (x ∈ T₂)
    have hmemF (x : Fin m ⊕ Fin n) : x ∈ T₁s ∩ T₂s ↔ (finSumFinEquiv x).val ∈ F := by
      simp [T₁s, T₂s, F]
    rcases hFc : F with _ | ⟨a, rest⟩
    · have hemp : ¬(T₁s ∩ T₂s).Nonempty := fun ⟨x, hx⟩ => by
        have := (hmemF x).1 hx; rw [hFc] at this; simp at this
      simp [hemp, k₀]
    · have haF : a ∈ F := hFc ▸ List.mem_cons_self
      have ha_lt : a < m + n := hlt₁ a (List.mem_filter.1 haF).1
      set a' : Fin m ⊕ Fin n := finSumFinEquiv.symm ⟨a, ha_lt⟩
      have ha'_mem : a' ∈ T₁s ∩ T₂s := (hmemF a').2 (by simpa [a'] using haF)
      have hne : (T₁s ∩ T₂s).Nonempty := ⟨a', ha'_mem⟩
      rw [dite_eq_left hne]
      have hle1 : (finSumFinEquiv ((T₁s ∩ T₂s).min' hne)).val ≤ a := by
        have h := Finset.min'_le _ a' ha'_mem
        change (finSumFinEquiv _).val ≤ (finSumFinEquiv a').val at h
        simpa [a'] using h
      have hF_sort : F.Pairwise (· < ·) := hsort₁.filter _
      have hminF : (finSumFinEquiv ((T₁s ∩ T₂s).min' hne)).val ∈ a :: rest :=
        hFc ▸ (hmemF _).1 (Finset.min'_mem _ hne)
      have hle2 : a ≤ (finSumFinEquiv ((T₁s ∩ T₂s).min' hne)).val := by
        rcases List.mem_cons.1 hminF with h | h
        · exact h.ge
        · exact ((List.pairwise_cons.1 (hFc ▸ hF_sort)).1 _ h).le
      exact le_antisymm hle1 hle2

/-- Image of `ShapleyOrientation.halfEdgeFun` on `[0 .. m+n-1]` for `k₀ = 0`. -/
private def halfEdgeList (T₁ T₂ : List ℕ) (side : Bool) : List ℕ :=
  let l := leaveLabelExec T₁ T₂
  (if !side then T₁.map fun x => if decide (x = l) then 0 else x else T₁) ++
    (if side then T₂.map fun x => if decide (x = l) then 0 else x else T₂)

@[local fun_prop]
private theorem halfEdgeList_polytime {α : Type} {encIn : α ↪ List Bool}
    {T₁ T₂ : α → List ℕ} {side : α → Bool}
    (h1 : ComputableInPolyTime T₁ encIn (encList encUnary))
    (h2 : ComputableInPolyTime T₂ encIn (encList encUnary))
    (hs : ComputableInPolyTime side encIn encBool) :
    ComputableInPolyTime (fun x => halfEdgeList (T₁ x) (T₂ x) (side x))
      encIn (encList encUnary) := by
  polytime [halfEdgeList]

/-- `d × d` permutation matrix rows for index list `L`. -/
private def permRows (d : ℕ) (L : List ℕ) : List (List ℤ) :=
  tabulateTable d d fun i j => if decide (L.getD i 0 = j) then 1 else 0

@[local fun_prop]
private theorem permRows_polytime {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {L : α → List ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hL : ComputableInPolyTime L encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => permRows (d x) (L x)) encIn encIntTable := by
  unfold permRows
  fun_prop

private lemma detRows_permRows {d : ℕ} (σ : Equiv.Perm (Fin d)) {L : List ℕ}
    (hL : ∀ i : Fin d, (σ i).val = L.getD i.val 0) :
    detRows (permRows d L) = (Equiv.Perm.sign σ : ℤ) := by
  have hlen : (permRows d L).length = d := by simp [permRows, tabulateTable]
  have hentry : ∀ i j : Fin d,
      rowEntry (permRows d L) i.val j.val =
        ((1 : Matrix (Fin d) (Fin d) ℤ).submatrix σ id) i j := by
    intro i j
    dsimp only [permRows]
    rw [rowEntry_tabulateTable, ite_eq_left ⟨i.isLt, j.isLt⟩, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, ← hL i]
    by_cases hij : σ i = j
    · simp [hij]
    · simp [hij, Fin.val_ne_of_ne hij]
  simp [detRows_eq_det_of_rowEntry _ hlen hentry, Matrix.det_permute]

/-- Executable Shapley orientation index in `{-1, 0, 1}` using integer determinants. -/
private def halfEdgeIndexExec (c : BimatrixCode) (T₁ T₂ : List ℕ) (side : Bool) : ℤ :=
  let d := c.rows + c.cols
  let M₁ := subRows c.rows (allRowsP c) T₁
  let M₂ := subRows c.cols (allRowsQ c) T₂
  detRows (permRows d (halfEdgeList T₁ T₂ side)) * (detRows M₁).sign * (detRows M₂).sign

@[local fun_prop]
private theorem halfEdgeIndexExec_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {T₁ T₂ : α → List ℕ} {side : α → Bool}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (h1 : ComputableInPolyTime T₁ encIn (encList encUnary))
    (h2 : ComputableInPolyTime T₂ encIn (encList encUnary))
    (hs : ComputableInPolyTime side encIn encBool) :
    ComputableInPolyTime (fun x => halfEdgeIndexExec (c x) (T₁ x) (T₂ x) (side x))
      encIn encIntBin := by
  polytime [halfEdgeIndexExec]

private lemma halfEdgeIndexExec_eq (c : BimatrixCode) (hm : 0 < c.rows)
    {T₁ T₂ : List ℕ} (hT₁ : IsBasisList c.rows c.cols c.rows T₁)
    (hT₂ : IsBasisList c.rows c.cols c.cols T₂) (side : Bool)
    (hacl : ∀ k : Fin c.rows ⊕ Fin c.cols,
      k ≠ .inl ⟨0, hm⟩ → k ∈ finsetOfList c.rows c.cols T₁ ∨ k ∈ finsetOfList c.rows c.cols T₂)
    (hact : if side then .inl ⟨0, hm⟩ ∉ finsetOfList c.rows c.cols T₁
      else .inl ⟨0, hm⟩ ∉ finsetOfList c.rows c.cols T₂) :
    halfEdgeIndexExec c T₁ T₂ side =
      LemkeHowson.halfEdgeIndex (sysPertP c).M_Q (sysPertQ c).M_Q
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (finsetOfList c.rows c.cols T₁) (finsetOfList c.rows c.cols T₂)
        hT₁.card hT₂.card (.inl ⟨0, hm⟩) side := by
  set T₁s := finsetOfList c.rows c.cols T₁
  set T₂s := finsetOfList c.rows c.cols T₂
  set k₀ : Fin c.rows ⊕ Fin c.cols := .inl ⟨0, hm⟩
  have hbij := LemkeHowson.halfEdgeFun_bijective_of_acl (Fintype.card_sum.trans (by simp))
    hT₁.card hT₂.card hacl hact
  rw [LemkeHowson.halfEdgeIndex, dite_eq_left hbij]
  dsimp only
  set π : Equiv.Perm (Fin c.rows ⊕ Fin c.cols) :=
    (Equiv.ofBijective _ hbij).trans (Equiv.refl _).symm
  set σ : Equiv.Perm (Fin (c.rows + c.cols)) := Equiv.permCongr finSumFinEquiv π
  have hleave := leaveLabelExec_eq hm (T₂ := T₂) hT₁.sorted hT₁.lt
  have hmap_leave {k : ℕ} {T : List ℕ} (hT : IsBasisList c.rows c.cols k T) (j : Fin k) :
      (finSumFinEquiv (if (((finsetOfList c.rows c.cols T).orderIsoOfFin hT.card).toEquiv j :
          Fin c.rows ⊕ Fin c.cols) = LemkeHowson.leaveLabel T₁s T₂s k₀ then k₀
        else (((finsetOfList c.rows c.cols T).orderIsoOfFin hT.card).toEquiv j :
          Fin c.rows ⊕ Fin c.cols))).val =
        (T.map fun x => if decide (x = leaveLabelExec T₁ T₂) then 0 else x).getD j.val 0 := by
    have hord := orderIsoOfFin_finsetOfList hT j
    rw [List.getD_map_of_lt _ T 0 0 (hT.len ▸ j.isLt)]
    have hiff : (((finsetOfList c.rows c.cols T).orderIsoOfFin hT.card).toEquiv j :
        Fin c.rows ⊕ Fin c.cols) = LemkeHowson.leaveLabel T₁s T₂s k₀ ↔
        T.getD j.val 0 = leaveLabelExec T₁ T₂ :=
      ⟨fun h => hord.symm.trans ((congrArg (fun z => (finSumFinEquiv z).val) h).trans hleave),
       fun h => finSumFinEquiv.injective (Fin.ext (hord.trans (h.trans hleave.symm)))⟩
    by_cases hc_eq : T.getD j.val 0 = leaveLabelExec T₁ T₂
    · rw [ite_eq_left (hiff.2 hc_eq), ite_eq_left (decide_eq_true hc_eq)]; rfl
    · rw [ite_eq_right (mt hiff.1 hc_eq), ite_eq_right (fun h => hc_eq (of_decide_eq_true h))]
      exact hord
  have hσ_list (i : Fin (c.rows + c.cols)) :
      (σ i).val = (halfEdgeList T₁ T₂ side).getD i.val 0 := by
    change (finSumFinEquiv (LemkeHowson.halfEdgeFun T₁s T₂s hT₁.card hT₂.card k₀ side
      (finSumFinEquiv.symm i))).val = (halfEdgeList T₁ T₂ side).getD i.val 0
    have hlhs_len : (if !side then
        T₁.map fun x => if decide (x = leaveLabelExec T₁ T₂) then 0 else x
        else T₁).length = c.rows := by cases side <;> simp [hT₁.len]
    by_cases hi : i.val < c.rows
    · rw [halfEdgeList, List.getD_append _ _ 0 i.val (by rw [hlhs_len]; exact hi),
        show i = ⟨i.val, by omega⟩ from rfl, finSumFinEquiv_symm_of_lt hi]
      cases side <;> simp only [LemkeHowson.halfEdgeFun, Sum.elim_inl, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact hmap_leave hT₁ ⟨i.val, hi⟩
      · exact orderIsoOfFin_finsetOfList hT₁ ⟨i.val, hi⟩
    · have hge : c.rows ≤ i.val := Nat.le_of_not_lt hi
      rw [finSumFinEquiv_symm_of_le hge i.isLt, halfEdgeList,
        List.getD_append_right _ _ 0 i.val (by rw [hlhs_len]; exact hge), hlhs_len]
      cases side <;>
        simp only [LemkeHowson.halfEdgeFun, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
      · exact orderIsoOfFin_finsetOfList hT₂ ⟨i.val - c.rows, by omega⟩
      · exact hmap_leave hT₂ ⟨i.val - c.rows, by omega⟩
  have hcast_det {k : ℕ} (M : Matrix (Fin c.rows ⊕ Fin c.cols) (Fin k) ℤ)
      (Ts : Finset (Fin c.rows ⊕ Fin c.cols)) (hcard : Ts.card = k) :
      ((M.map Int.cast : Matrix _ _ ℚ).submatrix
        (fun i => (Ts.orderIsoOfFin hcard i : Fin c.rows ⊕ Fin c.cols)) (Equiv.refl _)).det =
        ((basisMat M Ts hcard).det : ℚ) := by
    rw [show (M.map Int.cast : Matrix _ _ ℚ).submatrix
          (fun i => (Ts.orderIsoOfFin hcard i : Fin c.rows ⊕ Fin c.cols)) (Equiv.refl _) =
          (basisMat M Ts hcard).map Int.cast from rfl, ← Int.cast_det]
  dsimp only [halfEdgeIndexExec, T₁s, T₂s] at hbij ⊢
  rw [(detRows_permRows σ hσ_list).trans (by rw [Equiv.Perm.sign_permCongr]),
    (subRows_eq_basisMat (sysPertP c) hT₁).2.2, (subRows_eq_basisMat (sysPertQ c) hT₂).2.2,
    hcast_det (sysPertP c).M _ hT₁.card, hcast_det (sysPertQ c).M _ hT₂.card,
    LemkeHowson.signOfK_intCast, LemkeHowson.signOfK_intCast]

/-- Executable check that `u` encodes a valid `k₀ = 0`-almost-completely-labelled basis pair. -/
private def isValidNodeExec (c : BimatrixCode) (u : List Bool) : Bool :=
  let d := c.rows + c.cols
  let T₁ := decodeT₁ c u
  let T₂ := decodeT₂ c u
  c.wellFormedB &&
  decide (u.length = 2 * d) &&
  decide (T₁.length = c.rows) &&
  decide (T₂.length = c.cols) &&
  ((List.range d).all fun k => decide (k = 0) || decide (k ∈ T₁) || decide (k ∈ T₂)) &&
  isFeasibleBasisRows c.rows d (allRowsP c) (allRhsP c) T₁ &&
  isFeasibleBasisRows c.cols d (allRowsQ c) (allRhsQ c) T₂

@[local fun_prop]
private theorem isValidNodeExec_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {u : α → List Bool}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => isValidNodeExec (c x) (u x)) encIn encBool := by
  unfold isValidNodeExec
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (by fun_prop) (by fun_prop))
    (decide_eq' ((length_list encUnary).comp (by fun_prop)) (by fun_prop)))
    (decide_eq' ((length_list encUnary).comp (by fun_prop)) (by fun_prop)))
    (allWithInput (by fun_prop) (by polytime))) (by fun_prop)) (by fun_prop)

/-- Follow the active half-edge with orientation `-targetSign c` (`wantNeg = true`) or
`targetSign c` (`wantNeg = false`), fixing non-valid or non-matching nodes. -/
private def stepGraph (wantNeg : Bool) (c : BimatrixCode) (u : List Bool) : List Bool :=
  if !isValidNodeExec c u then u
  else
    let d := c.rows + c.cols
    let T₁ := decodeT₁ c u
    let T₂ := decodeT₂ c u
    let wanted := if wantNeg then -targetSign c else targetSign c
    let l := leaveLabelExec T₁ T₂
    if !decide (0 ∈ T₂) && decide (halfEdgeIndexExec c T₁ T₂ false = wanted) then
      encodeNodes c (pivotBasisRows c.rows d (allRowsP c) (allRhsP c) T₁ l) T₂
    else if !decide (0 ∈ T₁) && decide (halfEdgeIndexExec c T₁ T₂ true = wanted) then
      encodeNodes c T₁ (pivotBasisRows c.cols d (allRowsQ c) (allRhsQ c) T₂ l)
    else u

/-- Polynomial-time predecessor map on encoded Lemke–Howson graph nodes (`-targetSign c`). -/
def pred (p : BimatrixCode × List Bool) : List Bool := stepGraph true p.1 p.2

/-- Polynomial-time successor map on encoded Lemke–Howson graph nodes (`+targetSign c`). -/
def succ (p : BimatrixCode × List Bool) : List Bool := stepGraph false p.1 p.2

private theorem stepGraph_polytime (wantNeg : Bool) :
    ComputableInPolyTime (fun p : BimatrixCode × List Bool => stepGraph wantNeg p.1 p.2)
      (encProd encBimatrix encBits) encBits := by
  polytime [stepGraph]

private lemma length_stepGraph (wantNeg : Bool) (c : BimatrixCode) (u : List Bool)
    (hu : u.length = vertexLen c) : (stepGraph wantNeg c u).length = vertexLen c := by
  dsimp only [stepGraph]
  cases hv : isValidNodeExec c u
  · simpa using hu
  · have hwf : c.wellFormedB = true := by
      simp only [isValidNodeExec, Bool.and_eq_true] at hv
      exact hv.1.1.1.1.1.1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [length_encodeNodes, vertexLen, hwf, hu]

private lemma isFeasibleBasis_of_basisMat_eq_neg_one {κ : Type*}
    [LinearOrder κ] {k : ℕ} {M : Matrix κ (Fin k) ℤ} {b : κ → ℤ} {T : Finset κ}
    (hcard : T.card = k) (hB : basisMat M T hcard = -1)
    (hbT : ∀ i : Fin k, b (T.orderIsoOfFin hcard i) = 0) (hb_nn : ∀ r : κ, 0 ≤ b r) :
    IsFeasibleBasis M b T hcard := by
  have hdet : (basisMat M T hcard).det ≠ 0 := by
    rw [hB, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
    exact pow_ne_zero _ (by decide)
  have hcv : cramerVec M b T hcard = 0 := by
    have hmul : basisMat M T hcard *ᵥ cramerVec M b T hcard = 0 := by
      dsimp only [cramerVec]
      rw [Matrix.mulVec_cramer]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hbT i, mul_zero]
    rwa [hB, Matrix.neg_mulVec, Matrix.one_mulVec, neg_eq_zero] at hmul
  exact ⟨hdet, fun r => by
    rw [hcv, dotProduct_zero, mul_zero]; exact mul_nonneg (abs_nonneg _) (hb_nn r)⟩

private lemma almostComplete_all_range_eq_true (m n : ℕ) (L₁ L₂ : List ℕ)
    {k₀ : Fin m ⊕ Fin n} (hk₀ : (finSumFinEquiv k₀).val = 0)
    (hacl : ∀ k : Fin m ⊕ Fin n, k ≠ k₀ → k ∈ finsetOfList m n L₁ ∨ k ∈ finsetOfList m n L₂) :
    ((List.range (m + n)).all fun k =>
      decide (k = 0) || decide (k ∈ L₁) || decide (k ∈ L₂)) = true := by
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases hk0 : k = 0
  · exact .inl (.inl hk0)
  · have hk' : finSumFinEquiv.symm ⟨k, hk⟩ ≠ k₀ := fun h => hk0 <| by
      simpa only [Equiv.apply_symm_apply] using
        (congrArg (fun z => (finSumFinEquiv z).val) h).trans hk₀
    rcases hacl _ hk' with h1 | h2
    · exact .inl (.inr ((mem_finsetOfList_symm hk).1 h1))
    · exact .inr ((mem_finsetOfList_symm hk).1 h2)

private lemma isValidNodeExec_zeroVertex {c : BimatrixCode} (hc : c.WellFormed) :
    isValidNodeExec c (zeroVertex (vertexLen c)) = true := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  have hvlen : vertexLen c = 2 * (c.rows + c.cols) := by simp [vertexLen, hwb]
  have hB₁ := isBasisList_range_rows c.rows c.cols
  have hB₂ := isBasisList_map_add_rows c.rows c.cols
  have ho₁ (i : Fin c.rows) :
      ((finsetOfList c.rows c.cols (List.range c.rows)).orderIsoOfFin hB₁.card i).val = .inl i := by
    have ho := orderIsoOfFin_finsetOfList hB₁ i
    rw [List.getD_eq_getElem _ 0 (by simp [i.isLt]), List.getElem_range] at ho
    apply finSumFinEquiv.injective; ext; exact ho
  have ho₂ (i : Fin c.cols) :
      ((finsetOfList c.rows c.cols ((List.range c.cols).map (· + c.rows))).orderIsoOfFin
        hB₂.card i).val = .inr i := by
    rw [hB₂.orderIso_eq_symm]
    apply finSumFinEquiv.injective; ext
    simp only [Equiv.apply_symm_apply, List.getD_map_range _ 0 i.isLt, finSumFinEquiv_apply_right,
      Fin.val_natAdd]
    omega
  have hfb₁ : IsFeasibleBasis (sysPertP c).M (sysPertP c).b _ hB₁.card :=
    isFeasibleBasis_of_basisMat_eq_neg_one hB₁.card
      (by ext i j; simp only [basisMat, Matrix.submatrix_apply, id_eq, ho₁ i, intMatP_inl,
        Matrix.neg_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij])
      (fun i => by simp [ho₁ i, pertRhsPInt]) fun
      | .inl _ => by simp [pertRhsPInt]
      | .inr _ => by simp only [pertRhsPInt, Sum.elim_inr]; positivity
  have hfb₂ : IsFeasibleBasis (sysPertQ c).M (sysPertQ c).b _ hB₂.card :=
    isFeasibleBasis_of_basisMat_eq_neg_one hB₂.card
      (by ext i j; simp only [basisMat, Matrix.submatrix_apply, id_eq, ho₂ i, intMatQ_inr,
        Matrix.neg_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij])
      (fun i => by simp [ho₂ i, pertRhsQInt]) fun
      | .inl _ => by simp only [pertRhsQInt, Sum.elim_inl]; positivity
      | .inr _ => by simp [pertRhsQInt]
  have hall := almostComplete_all_range_eq_true c.rows c.cols (List.range c.rows)
    ((List.range c.cols).map (· + c.rows)) (k₀ := .inl ⟨0, hc.1⟩) rfl fun
    | .inl i, _ => .inl (by simp [mem_finsetOfList, i.isLt])
    | .inr j, _ => .inr (by simp [mem_finsetOfList, Nat.add_comm])
  simp only [isValidNodeExec, hwb, hvlen, length_zeroVertex, decodeT₁_zeroVertex,
    decodeT₂_zeroVertex, hB₁.len, hB₂.len, hall, (isFeasibleBasisRows_iff (sysPertP c) hB₁).2 hfb₁,
    (isFeasibleBasisRows_iff (sysPertQ c) hB₂).2 hfb₂, decide_true, Bool.and_self]

private lemma validNode_props {c : BimatrixCode} (hc : c.WellFormed) {u : List Bool}
    (hu : isValidNodeExec c u = true) :
    u.length = 2 * (c.rows + c.cols) ∧
      ∃ (hT₁ : IsBasisList c.rows c.cols c.rows (decodeT₁ c u))
        (hT₂ : IsBasisList c.rows c.cols c.cols (decodeT₂ c u)),
        (∀ k : Fin c.rows ⊕ Fin c.cols, k ≠ .inl ⟨0, hc.1⟩ →
          k ∈ finsetOfList c.rows c.cols (decodeT₁ c u) ∨
            k ∈ finsetOfList c.rows c.cols (decodeT₂ c u)) ∧
        IsFeasibleBasis (sysPertP c).M (sysPertP c).b
          (finsetOfList c.rows c.cols (decodeT₁ c u)) hT₁.card ∧
        IsFeasibleBasis (sysPertQ c).M (sysPertQ c).b
          (finsetOfList c.rows c.cols (decodeT₂ c u)) hT₂.card := by
  simp only [isValidNodeExec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at hu
  rcases hu with ⟨⟨⟨⟨⟨⟨_, hlen_u⟩, hlen₁⟩, hlen₂⟩, hall⟩, hf1⟩, hf2⟩
  have hT₁ : IsBasisList c.rows c.cols c.rows (decodeT₁ c u) :=
    ⟨decodeT₁_sorted c u, fun _ => decodeT₁_lt c u, hlen₁⟩
  have hT₂ : IsBasisList c.rows c.cols c.cols (decodeT₂ c u) :=
    ⟨decodeT₂_sorted c u, fun _ => decodeT₂_lt c u, hlen₂⟩
  refine ⟨hlen_u, hT₁, hT₂, fun k hk => ?_,
    (isFeasibleBasisRows_iff (sysPertP c) hT₁).1 hf1,
    (isFeasibleBasisRows_iff (sysPertQ c) hT₂).1 hf2⟩
  rcases hall (finSumFinEquiv k).val (finSumFinEquiv k).isLt with (h0 | h1) | h2
  · exact absurd (finSumFinEquiv.injective (Fin.ext h0)) hk
  · exact .inl (mem_finsetOfList.2 h1)
  · exact .inr (mem_finsetOfList.2 h2)

private lemma node_of_isValidNodeExec {c : BimatrixCode} (hc : c.WellFormed) {u : List Bool}
    (hu : isValidNodeExec c u = true) :
    ∃ (hT₁ : IsBasisList c.rows c.cols c.rows (decodeT₁ c u))
      (hT₂ : IsBasisList c.rows c.cols c.cols (decodeT₂ c u))
      (p : LHNode hc),
      tightRows (sysPertP c).M_Q (sysPertP c).b_Q p.x =
        finsetOfList c.rows c.cols (decodeT₁ c u) ∧
      tightRows (sysPertQ c).M_Q (sysPertQ c).b_Q p.y =
        finsetOfList c.rows c.cols (decodeT₂ c u) ∧
      p.x = ratBasisSol (sysPertP c).M (sysPertP c).b
        (finsetOfList c.rows c.cols (decodeT₁ c u)) hT₁.card ∧
      p.y = ratBasisSol (sysPertQ c).M (sysPertQ c).b
        (finsetOfList c.rows c.cols (decodeT₂ c u)) hT₂.card := by
  obtain ⟨_, hT₁, hT₂, hacl, hfb₁, hfb₂⟩ := validNode_props hc hu
  have htx := tightRows_ratBasisSol_eq hfb₁ (pertP_nondegenerate hc)
  have hty := tightRows_ratBasisSol_eq hfb₂ (pertQ_nondegenerate hc)
  exact ⟨hT₁, hT₂,
    ⟨_, _, (isVertex_ratBasisSol_of_isFeasibleBasis hfb₁ (K := ℚ)).1,
      (isVertex_ratBasisSol_of_isFeasibleBasis hfb₂ (K := ℚ)).1,
      fun k hk => by rw [htx, hty]; exact hacl k hk⟩,
    htx, hty, rfl, rfl⟩

private lemma halfEdgeIndexExec_eq_of_node {c : BimatrixCode} (hc : c.WellFormed)
    {T₁ T₂ : List ℕ} (hT₁ : IsBasisList c.rows c.cols c.rows T₁)
    (hT₂ : IsBasisList c.rows c.cols c.cols T₂) (p : LHNode hc)
    (htx : tightRows (sysPertP c).M_Q (sysPertP c).b_Q p.x = finsetOfList c.rows c.cols T₁)
    (hty : tightRows (sysPertQ c).M_Q (sysPertQ c).b_Q p.y = finsetOfList c.rows c.cols T₂)
    (side : Bool) (hact : if side then 0 ∉ T₁ else 0 ∉ T₂) :
    halfEdgeIndexExec c T₁ T₂ side =
      LemkeHowson.halfEdgeIndex (sysPertP c).M_Q (sysPertQ c).M_Q
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (tightRows _ _ p.x) (tightRows _ _ p.y) (htx ▸ hT₁.card) (hty ▸ hT₂.card)
        (.inl ⟨0, hc.1⟩) side := by
  have hacl : ∀ k : Fin c.rows ⊕ Fin c.cols,
      k ≠ .inl ⟨0, hc.1⟩ → k ∈ finsetOfList c.rows c.cols T₁ ∨ k ∈ finsetOfList c.rows c.cols T₂ :=
    fun k hk => by simpa only [htx, hty] using p.almostCompletelyLabeled k hk
  have hact' : if side then .inl ⟨0, hc.1⟩ ∉ finsetOfList c.rows c.cols T₁
      else .inl ⟨0, hc.1⟩ ∉ finsetOfList c.rows c.cols T₂ := by
    cases side <;> exact fun h => hact (mem_finsetOfList.1 h)
  rw [halfEdgeIndexExec_eq c hc.1 hT₁ hT₂ side hacl hact']
  have hcongr : ∀ {A A' B B' : Finset (Fin c.rows ⊕ Fin c.cols)}
      (hA : A.card = c.rows) (hA' : A'.card = c.rows)
      (hB : B.card = c.cols) (hB' : B'.card = c.cols),
      A = A' → B = B' →
      LemkeHowson.halfEdgeIndex (sysPertP c).M_Q (sysPertQ c).M_Q
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) A B hA hB (.inl ⟨0, hc.1⟩) side =
      LemkeHowson.halfEdgeIndex (sysPertP c).M_Q (sysPertQ c).M_Q
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) A' B' hA' hB' (.inl ⟨0, hc.1⟩) side := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  exact hcongr _ _ _ _ htx.symm hty.symm

private lemma halfEdgeIndexExec_true_eq_neg_false_of_node {c : BimatrixCode} (hc : c.WellFormed)
    {T₁ T₂ : List ℕ} (hT₁ : IsBasisList c.rows c.cols c.rows T₁)
    (hT₂ : IsBasisList c.rows c.cols c.cols T₂) (p : LHNode hc)
    (htx : tightRows (sysPertP c).M_Q (sysPertP c).b_Q p.x = finsetOfList c.rows c.cols T₁)
    (hty : tightRows (sysPertQ c).M_Q (sysPertQ c).b_Q p.y = finsetOfList c.rows c.cols T₂)
    (h01 : 0 ∉ T₁) (h02 : 0 ∉ T₂) :
    halfEdgeIndexExec c T₁ T₂ true = -halfEdgeIndexExec c T₁ T₂ false := by
  rw [halfEdgeIndexExec_eq_of_node hc hT₁ hT₂ p htx hty true h01,
    halfEdgeIndexExec_eq_of_node hc hT₁ hT₂ p htx hty false h02]
  exact LemkeHowson.halfEdgeIndex_true_eq_neg_false (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Fintype.card_sum.trans (by simp)) p (hT₁ := htx ▸ hT₁.card) (hT₂ := hty ▸ hT₂.card)
    fun hcl => by
      rcases (LemkeHowson.completelyLabeled_iff.1 hcl) (.inl ⟨0, hc.1⟩) with h1 | h2
      · exact h01 (mem_finsetOfList.1 (htx ▸ h1))
      · exact h02 (mem_finsetOfList.1 (hty ▸ h2))

private lemma leaveLabel_mem_left_of_acl {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    {k k_fix : ℕ} {A B : Finset κ} {k₀ : κ} (hsum : Fintype.card κ = k + k_fix)
    (hA : A.card = k) (hB : B.card = k_fix)
    (hacl : ∀ r : κ, r ≠ k₀ → r ∈ A ∨ r ∈ B) (hk₀ : k₀ ∉ B) :
    LemkeHowson.leaveLabel A B k₀ ∈ A := by
  by_cases h : k₀ ∈ A
  · simp [LemkeHowson.leaveLabel, Finset.mem_union.2 (.inl h), h]
  · exact (Finset.mem_inter.1 (LemkeHowson.mem_inter_of_acl_not_mem hsum hA hB hacl
      (Finset.notMem_union.2 ⟨h, hk₀⟩)).1).1

private lemma pivotBasisRows_acl_roundTrip {m n k k_fix : ℕ} (hm : 0 < m)
    (hk_sum : k + k_fix = m + n) (S : IntSystem m n k)
    (hnd : IsNondegenerateSystem S.M_Q S.b_Q)
    (hrec : ∀ v : Fin k → ℚ, S.M_Q *ᵥ v ≤ 0 → v = 0)
    {T T_fix : List ℕ} (hT : IsBasisList m n k T)
    (hcard_fix : (finsetOfList m n T_fix).card = k_fix)
    (hfb : IsFeasibleBasis S.M S.b (finsetOfList m n T) hT.card)
    (hacl : ∀ r : Fin m ⊕ Fin n, r ≠ .inl ⟨0, hm⟩ →
      r ∈ finsetOfList m n T ∨ r ∈ finsetOfList m n T_fix)
    (hk₀_not_fix : (.inl ⟨0, hm⟩ : Fin m ⊕ Fin n) ∉ finsetOfList m n T_fix)
    {x : Fin k → ℚ} (hx_v : IsVertex S.M_Q S.b_Q x)
    (htx : tightRows S.M_Q S.b_Q x = finsetOfList m n T)
    (hx_eq : x = ratBasisSol S.M S.b (finsetOfList m n T) hT.card)
    {l_exec : ℕ}
    (hl_exec : (finSumFinEquiv (LemkeHowson.leaveLabel (finsetOfList m n T)
      (finsetOfList m n T_fix) (.inl ⟨0, hm⟩))).val = l_exec)
    {l_back : List ℕ → ℕ}
    (hl_back : ∀ T', IsBasisList m n k T' →
      (finSumFinEquiv (LemkeHowson.leaveLabel (finsetOfList m n T')
        (finsetOfList m n T_fix) (.inl ⟨0, hm⟩))).val = l_back T') :
    let T' := pivotBasisRows k (m + n) S.rows S.rhs T l_exec
    let q := pivotVertex S.M_Q S.b_Q x
      (LemkeHowson.leaveLabel (finsetOfList m n T) (finsetOfList m n T_fix) (.inl ⟨0, hm⟩))
    IsBasisList m n k T' ∧
      isFeasibleBasisRows k (m + n) S.rows S.rhs T' = true ∧ T' ≠ T ∧
      (∀ r : Fin m ⊕ Fin n, r ≠ .inl ⟨0, hm⟩ →
        r ∈ finsetOfList m n T' ∨ r ∈ finsetOfList m n T_fix) ∧
      IsVertex S.M_Q S.b_Q q ∧ q ≠ x ∧ VertexAdj S.M_Q S.b_Q x q ∧
      tightRows S.M_Q S.b_Q q = finsetOfList m n T' ∧
      pivotBasisRows k (m + n) S.rows S.rhs T' (l_back T') = T := by
  intro T' q
  set Ts := finsetOfList m n T
  set Tfs := finsetOfList m n T_fix
  set k₀ : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  set l' := LemkeHowson.leaveLabel Ts Tfs k₀
  have hsum_card : Fintype.card (Fin m ⊕ Fin n) = k + k_fix := by simp [hk_sum]
  have hl'_in_Ts : l' ∈ Ts :=
    leaveLabel_mem_left_of_acl hsum_card hT.card hcard_fix hacl hk₀_not_fix
  have hpiv := pivotBasisRows_spec S hnd hrec hT hfb hl'_in_Ts
  dsimp only [Ts, l'] at hpiv
  rw [hl_exec, ← hx_eq] at hpiv
  obtain ⟨hT', hfb', hT'_tight⟩ := hpiv
  have hl'_in_x : l' ∈ tightRows S.M_Q S.b_Q x := htx ▸ hl'_in_Ts
  obtain ⟨hq_v, hq_ne, hq_sub⟩ := hx_v.pivotVertex_spec hnd hrec hl'_in_x
  have hT'_not_l' : l' ∉ finsetOfList m n T' :=
    hT'_tight ▸ hx_v.notMem_tightRows_pivotVertex hnd hrec hl'_in_x
  have hacl_q : ∀ r : Fin m ⊕ Fin n, r ≠ k₀ → r ∈ finsetOfList m n T' ∨ r ∈ Tfs := fun r hr => by
    by_cases hrl : r = l'
    · subst hrl
      have hk₀_not_T : k₀ ∉ Ts := fun h => hr (by simp [l', LemkeHowson.leaveLabel, h])
      exact .inr (Finset.mem_inter.1 (LemkeHowson.mem_inter_of_acl_not_mem hsum_card hT.card
        hcard_fix hacl (Finset.notMem_union.2 ⟨hk₀_not_T, hk₀_not_fix⟩)).1).2
    · exact (hacl r hr).imp (fun h1 => hT'_tight ▸ hq_sub (Finset.mem_erase.2 ⟨hrl, htx ▸ h1⟩)) id
  let m'_fin := LemkeHowson.leaveLabel (finsetOfList m n T') Tfs k₀
  have hm'_in_T' : m'_fin ∈ finsetOfList m n T' :=
    leaveLabel_mem_left_of_acl hsum_card hT'.card hcard_fix hacl_q hk₀_not_fix
  have hqm'_eq_x : pivotVertex S.M_Q S.b_Q q m'_fin = x := by
    symm
    refine hq_v.eq_pivotVertex hnd hrec (hT'_tight ▸ hm'_in_T') hx_v hq_ne.symm ?_
    rw [← hT'_tight, htx]
    intro z hz
    rw [Finset.mem_erase] at hz
    have hnot_fix : z ∉ Tfs := fun hzf => by
      by_cases hk₀_q : k₀ ∈ finsetOfList m n T'
      · have hmem : z ∈ finsetOfList m n T' ∩ Tfs := Finset.mem_inter.2 ⟨hz.2, hzf⟩
        rw [LemkeHowson.inter_eq_empty_of_mem_union hsum_card hT'.card hcard_fix hacl_q
          (Finset.mem_union.2 (.inl hk₀_q))] at hmem
        exact Finset.notMem_empty z hmem
      · exact hz.1 (Finset.mem_singleton.1 ((LemkeHowson.mem_inter_of_acl_not_mem hsum_card
          hT'.card hcard_fix hacl_q (Finset.notMem_union.2 ⟨hk₀_q, hk₀_not_fix⟩)).2 ▸
          Finset.mem_inter.2 ⟨hz.2, hzf⟩))
    have hzk₀ : z ≠ k₀ := fun hzk => by
      have hk₀_q : k₀ ∈ finsetOfList m n T' ∪ Tfs := Finset.mem_union.2 (.inl (hzk ▸ hz.2))
      exact hz.1 (hzk.trans (by simp only [m'_fin, LemkeHowson.leaveLabel, ite_eq_left hk₀_q]))
    exact (hacl z hzk₀).resolve_right hnot_fix
  have hpiv_back := pivotBasisRows_spec S hnd hrec hT' hfb' hm'_in_T'
  have hrat_q : ratBasisSol S.M S.b (finsetOfList m n T') hT'.card = q :=
    (isVertex_ratBasisSol_of_isFeasibleBasis hfb' (K := ℚ)).1.eq_of_tightRows_eq
      ((tightRows_ratBasisSol_eq hfb' hnd).trans hT'_tight)
  dsimp only at hpiv_back
  rw [hrat_q, hqm'_eq_x, hl_back T' hT', htx] at hpiv_back
  obtain ⟨hTb, -, hTb_fin⟩ := hpiv_back
  exact ⟨hT', (isFeasibleBasisRows_iff S hT').2 hfb',
    fun heq => hT'_not_l' (congrArg (finsetOfList m n) heq ▸ hl'_in_Ts),
    hacl_q, hq_v, hq_ne, (vertexAdj_iff_exists_pivotVertex hnd hrec hx_v).2 ⟨l', hl'_in_x, rfl⟩,
    hT'_tight.symm, eq_of_finsetOfList_eq hTb.sorted hT.sorted hTb.lt hT.lt hTb_fin⟩

private lemma encodeNodes_valid_decode {c : BimatrixCode} (hc : c.WellFormed)
    {v : List Bool} {L₁ L₂ : List ℕ} (hv : v = encodeNodes c L₁ L₂)
    (hL₁ : IsBasisList c.rows c.cols c.rows L₁) (hL₂ : IsBasisList c.rows c.cols c.cols L₂)
    (hf₁ : isFeasibleBasisRows c.rows (c.rows + c.cols) (allRowsP c) (allRhsP c) L₁ = true)
    (hf₂ : isFeasibleBasisRows c.cols (c.rows + c.cols) (allRowsQ c) (allRhsQ c) L₂ = true)
    (hacl : ∀ k : Fin c.rows ⊕ Fin c.cols, k ≠ .inl ⟨0, hc.1⟩ →
      k ∈ finsetOfList c.rows c.cols L₁ ∨ k ∈ finsetOfList c.rows c.cols L₂) :
    decodeT₁ c v = L₁ ∧ decodeT₂ c v = L₂ ∧ isValidNodeExec c v = true := by
  have hd₁ := decodeT₁_encodeNodes_eq hv hL₁.sorted hL₁.lt
  have hd₂ := decodeT₂_encodeNodes_eq hv hL₂.sorted hL₂.lt
  have hlen_v : v.length = 2 * (c.rows + c.cols) := by rw [hv, length_encodeNodes]
  refine ⟨hd₁, hd₂, ?_⟩
  simp only [isValidNodeExec, (wellFormed_iff_wellFormedB c).1 hc, hlen_v, hd₁, hd₂, hL₁.len,
    hL₂.len, almostComplete_all_range_eq_true c.rows c.cols L₁ L₂ rfl hacl, hf₁, hf₂,
    decide_true, Bool.and_self]

private lemma stepGraph_roundTrip {c : BimatrixCode} (hc : c.WellFormed) (wantNeg : Bool)
    {u : List Bool} (hu : isValidNodeExec c u = true)
    (hact :
      (!decide (0 ∈ decodeT₂ c u) &&
        decide (halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false =
          if wantNeg then -targetSign c else targetSign c)) = true ∨
      (!decide (0 ∈ decodeT₁ c u) &&
        decide (halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) true =
          if wantNeg then -targetSign c else targetSign c)) = true) :
    let v := stepGraph wantNeg c u
    isValidNodeExec c v = true ∧ v ≠ u ∧ stepGraph (!wantNeg) c v = u := by
  intro v
  have hsum_card : Fintype.card (Fin c.rows ⊕ Fin c.cols) = c.rows + c.cols := by simp
  obtain ⟨hT₁, hT₂, p, htx, hty, hpx_eq, hpy_eq⟩ := node_of_isValidNodeExec hc hu
  obtain ⟨hlen_u, _, _, hacl, hfb₁, hfb₂⟩ := validNode_props hc hu
  have hfe : isFeasibleBasisRows c.rows (c.rows + c.cols) (allRowsP c) (allRhsP c)
        (decodeT₁ c u) = true ∧
      isFeasibleBasisRows c.cols (c.rows + c.cols) (allRowsQ c) (allRhsQ c)
        (decodeT₂ c u) = true := by
    simp only [isValidNodeExec, Bool.and_eq_true] at hu; exact ⟨hu.1.2, hu.2⟩
  let T₁ := decodeT₁ c u
  let T₂ := decodeT₂ c u
  let wanted := if wantNeg then -targetSign c else targetSign c
  let wanted' := if !wantNeg then -targetSign c else targetSign c
  have hw_opp : wanted' = -wanted := by cases wantNeg <;> simp [wanted, wanted']
  have hvalid_b : (!isValidNodeExec c u) = false := by simp [hu]
  by_cases hL : (!decide (0 ∈ T₂) && decide (halfEdgeIndexExec c T₁ T₂ false = wanted)) = true
  · let T₁' := pivotBasisRows c.rows (c.rows + c.cols) (allRowsP c) (allRhsP c) T₁
      (leaveLabelExec T₁ T₂)
    have hv_eq : v = encodeNodes c T₁' T₂ := by
      simp only [v, stepGraph, hvalid_b, Bool.false_eq_true, ↓reduceIte, T₂]
      rw [ite_eq_left hL]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hL
    obtain ⟨h0_not_T₂, hidxL⟩ := hL
    obtain ⟨hT₁', hf1', hT₁'_ne, hacl_q, hqx_v, hqx_ne, hadj_x, hT₁'_tight, hT₁b_eq⟩ :=
      pivotBasisRows_acl_roundTrip hc.1 rfl (sysPertP c)
        (pertP_nondegenerate hc) (pertP_recession hc) hT₁ hT₂.card hfb₁ hacl
        (fun h => h0_not_T₂ (mem_finsetOfList.1 h)) p.isVertex_x htx hpx_eq
        (leaveLabelExec_eq hc.1 hT₁.sorted hT₁.lt) (fun _ h => leaveLabelExec_eq hc.1 h.sorted h.lt)
    let q_node : LHNode hc :=
      ⟨_, p.y, hqx_v, p.isVertex_y, fun k hk => by rw [hT₁'_tight, hty]; exact hacl_q k hk⟩
    obtain ⟨hv_dec1, hv_dec2, hv_valid⟩ :=
      encodeNodes_valid_decode hc hv_eq hT₁' hT₂ hf1' hfe.2 hacl_q
    have hidxL_v : halfEdgeIndexExec c T₁' T₂ false = wanted' := by
      rw [halfEdgeIndexExec_eq_of_node hc hT₁' hT₂ q_node hT₁'_tight hty false h0_not_T₂,
        LemkeHowson.halfEdgeIndex_pivot_left_eq_neg (pertP_nondegenerate hc)
          (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) hsum_card
          (p := p) (q := q_node) (hT₁p := htx ▸ hT₁.card) (hT₁q := hT₁'_tight ▸ hT₁'.card)
          (hT₂p := hty ▸ hT₂.card) (hT₂q := hty ▸ hT₂.card)
          rfl hqx_ne.symm (LemkeHowson.graph_adj.2 (.inr ⟨rfl, hadj_x⟩)),
        ← halfEdgeIndexExec_eq_of_node hc hT₁ hT₂ p htx hty false h0_not_T₂, hidxL, hw_opp]
    refine ⟨hv_valid, fun heq => hT₁'_ne (hv_dec1.symm.trans (congrArg (decodeT₁ c) heq)), ?_⟩
    simp only [stepGraph, hv_valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv_dec1, hv_dec2]
    rw [ite_eq_left (by simp [T₂, h0_not_T₂, hidxL_v, wanted']), hT₁b_eq]
    exact encodeNodes_decode hlen_u
  · have hR := hact.resolve_left hL
    let T₂' := pivotBasisRows c.cols (c.rows + c.cols) (allRowsQ c) (allRhsQ c) T₂
      (leaveLabelExec T₁ T₂)
    have hv_eq : v = encodeNodes c T₁ T₂' := by
      simp only [v, stepGraph, hvalid_b, Bool.false_eq_true, ↓reduceIte, T₁]
      rw [ite_eq_right hL, ite_eq_left hR]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hR
    obtain ⟨h0_not_T₁, hidxR⟩ := hR
    obtain ⟨hT₂', hf2', hT₂'_ne, hacl_q_symm, hqy_v, hqy_ne, hadj_y, hT₂'_tight, hT₂b_eq⟩ :=
      pivotBasisRows_acl_roundTrip hc.1 (Nat.add_comm _ _) (sysPertQ c)
        (pertQ_nondegenerate hc) (pertQ_recession hc) hT₂ hT₁.card hfb₂
        (fun r hr => (hacl r hr).symm) (fun h => h0_not_T₁ (mem_finsetOfList.1 h))
        p.isVertex_y hty hpy_eq (l_exec := leaveLabelExec T₁ T₂)
        (by rw [leaveLabel_comm]; exact leaveLabelExec_eq hc.1 hT₁.sorted hT₁.lt)
        (l_back := leaveLabelExec T₁)
        (fun _ _ => by rw [leaveLabel_comm]; exact leaveLabelExec_eq hc.1 hT₁.sorted hT₁.lt)
    let q_node : LHNode hc := ⟨p.x, _, p.isVertex_x, hqy_v,
      fun k hk => by rw [htx, hT₂'_tight]; exact (hacl_q_symm k hk).symm⟩
    obtain ⟨hv_dec1, hv_dec2, hv_valid⟩ :=
      encodeNodes_valid_decode hc hv_eq hT₁ hT₂' hfe.1 hf2' fun r hr => (hacl_q_symm r hr).symm
    have hidxR_v : halfEdgeIndexExec c T₁ T₂' true = wanted' := by
      rw [halfEdgeIndexExec_eq_of_node hc hT₁ hT₂' q_node htx hT₂'_tight true h0_not_T₁,
        LemkeHowson.halfEdgeIndex_pivot_right_eq_neg (pertQ_nondegenerate hc)
          (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) hsum_card
          (p := p) (q := q_node) (hT₁p := htx ▸ hT₁.card) (hT₁q := htx ▸ hT₁.card)
          (hT₂p := hty ▸ hT₂.card) (hT₂q := hT₂'_tight ▸ hT₂'.card)
          rfl hqy_ne.symm (LemkeHowson.graph_adj.2 (.inl ⟨rfl, hadj_y⟩)),
        ← halfEdgeIndexExec_eq_of_node hc hT₁ hT₂ p htx hty true h0_not_T₁, hidxR, hw_opp]
    have hL_v_false :
        (!decide (0 ∈ T₂') && decide (halfEdgeIndexExec c T₁ T₂' false = wanted')) = false := by
      by_cases h02' : 0 ∈ T₂'
      · simp [h02']
      · simp only [Bool.and_eq_false_imp, Bool.not_eq_true', decide_eq_false_iff_not]
        intro _ heq_f
        have hopp := halfEdgeIndexExec_true_eq_neg_false_of_node hc hT₁ hT₂' q_node htx hT₂'_tight
          h0_not_T₁ h02'
        rw [hidxR_v, heq_f] at hopp
        rcases targetSign_eq_one_or_neg_one c with hts | hts <;> cases wantNeg <;>
          simp only [wanted', Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, hts] at hopp <;> omega
    refine ⟨hv_valid, fun heq => hT₂'_ne (hv_dec2.symm.trans (congrArg (decodeT₂ c) heq)), ?_⟩
    simp only [stepGraph, hv_valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv_dec1, hv_dec2]
    rw [ite_eq_right (Bool.eq_false_iff.1 (by simpa only [wanted'] using hL_v_false)),
      ite_eq_left (by simp [T₁, h0_not_T₁, hidxR_v, wanted']), hT₂b_eq]
    exact encodeNodes_decode hlen_u

private lemma finsetOfList_range_rows (m n : ℕ) :
    finsetOfList m n (List.range m) = Finset.univ.image Sum.inl := by
  ext r
  cases r with
  | inl i => simp [mem_finsetOfList, i.isLt]
  | inr j => simp [mem_finsetOfList]

private lemma finsetOfList_map_add_rows (m n : ℕ) :
    finsetOfList m n ((List.range n).map (· + m)) = Finset.univ.image Sum.inr := by
  ext (i | j)
  · simp only [mem_finsetOfList, List.mem_map, List.mem_range, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Finset.mem_image, Finset.mem_univ, reduceCtorEq, and_false, exists_false,
      iff_false, not_exists, not_and]
    intro _ _; omega
  · simp [mem_finsetOfList, Nat.add_comm]

private lemma endOfLineRel_wellFormed_props {c : BimatrixCode} (hc : c.WellFormed) {u : List Bool}
    (hu : endOfLineRel vertexLen pred succ c u) :
    isValidNodeExec c u = true ∧ u ≠ zeroVertex (vertexLen c) ∧
      (0 ∈ decodeT₁ c u ∨ 0 ∈ decodeT₂ c u) := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  have hvlen : vertexLen c = 2 * (c.rows + c.cols) := by simp [vertexLen, hwb]
  have hvalid_zero := isValidNodeExec_zeroVertex hc
  have hu_valid : isValidNodeExec c u = true := by
    by_contra hnot
    have hnot' : (!isValidNodeExec c u) = true := by cases h : isValidNodeExec c u <;> simp_all
    have hp : pred (c, u) = u := by dsimp only [pred, stepGraph]; rw [ite_eq_left hnot']
    have hs : succ (c, u) = u := by dsimp only [succ, stepGraph]; rw [ite_eq_left hnot']
    have hne : u ≠ zeroVertex (vertexLen c) := fun h => hnot (h ▸ hvalid_zero)
    rcases hu with ⟨-, hrel⟩
    simp [hasIn, hasOut, hp, hs, hne] at hrel
  set u0 := zeroVertex (vertexLen c)
  have hT₁_eq0 : decodeT₁ c u0 = List.range c.rows := by
    dsimp only [u0]; rw [hvlen, decodeT₁_zeroVertex]
  have hT₂_eq0 : decodeT₂ c u0 = (List.range c.cols).map (· + c.rows) := by
    dsimp only [u0]; rw [hvlen, decodeT₂_zeroVertex]
  have h01_0 : 0 ∈ decodeT₁ c u0 := by rw [hT₁_eq0, List.mem_range]; exact hc.1
  have h02_0 : 0 ∉ decodeT₂ c u0 := by
    rw [hT₂_eq0, List.mem_map]; rintro ⟨_, _, hj⟩; have := hc.1; omega
  have hidx0 : halfEdgeIndexExec c (decodeT₁ c u0) (decodeT₂ c u0) false = targetSign c := by
    obtain ⟨_, hT₁, hT₂, hacl, _, _⟩ := validNode_props hc hvalid_zero
    rw [halfEdgeIndexExec_eq c hc.1 hT₁ hT₂ false hacl (fun h => h02_0 (mem_finsetOfList.1 h)),
      LemkeHowson.halfEdgeIndex_zero_zero _ _ _ _ _ _ _
        (hT₁_eq0 ▸ finsetOfList_range_rows c.rows c.cols)
        (hT₂_eq0 ▸ finsetOfList_map_add_rows c.rows c.cols)
        (by
          ext i j
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.refl_apply,
            Matrix.map_apply, intMatP_inl, Matrix.neg_apply, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij])
        (by
          ext i j
          simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.refl_apply,
            Matrix.map_apply, intMatQ_inr, Matrix.neg_apply, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]),
      ← targetSign_eq]
  have hpred0 : pred (c, u0) = u0 := by
    have hne_neg : halfEdgeIndexExec c (decodeT₁ c u0) (decodeT₂ c u0) false ≠ -targetSign c := by
      rw [hidx0]; rcases targetSign_eq_one_or_neg_one c with h | h <;> omega
    dsimp only [pred, stepGraph]
    simp [hvalid_zero, hne_neg, h01_0]
  have hu_ne_zero : u ≠ u0 := by
    rintro rfl
    have hrt := stepGraph_roundTrip hc false hvalid_zero (.inl (by simp [h02_0, hidx0]))
    have hout : hasOut vertexLen pred succ c u0 = true := by
      simp only [hasOut, decide_eq_true_eq]; exact ⟨hrt.2.2, hrt.2.1, hrt.2.1⟩
    rcases hu with ⟨-, hrel⟩
    simp [u0, hout] at hrel
  have hcl : 0 ∈ decodeT₁ c u ∨ 0 ∈ decodeT₂ c u := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h01, h02⟩ := hnot
    obtain ⟨hT₁, hT₂, p, htx, hty, _, _⟩ := node_of_isValidNodeExec hc hu_valid
    have hidx_opp := halfEdgeIndexExec_true_eq_neg_false_of_node hc hT₁ hT₂ p htx hty h01 h02
    have hidx_sq : halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false = targetSign c ∨
        halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false = -targetSign c := by
      have heq := halfEdgeIndexExec_eq_of_node hc hT₁ hT₂ p htx hty false h02
      have hne0 : halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false ≠ 0 := by
        rw [heq]
        exact LemkeHowson.halfEdgeIndex_ne_zero (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
          (Fintype.card_sum.trans (by simp)) p (hT₁ := htx ▸ hT₁.card) (hT₂ := hty ▸ hT₂.card)
          (side := false) fun h => h02 (mem_finsetOfList.1 (hty ▸ h))
      have hle1 : |halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false| ≤ 1 := by
        rw [heq, LemkeHowson.halfEdgeIndex]
        have hs1 : ∀ z : ℤˣ, |(z : ℤ)| ≤ 1 := fun z => by
          rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
        have hs2 : ∀ x : ℚ, |LemkeHowson.signOfK x| ≤ 1 := fun x => by
          simp only [LemkeHowson.signOfK]; cases SignType.sign x <;> norm_num
        split_ifs
        · rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hs1 _) (hs2 _) (abs_nonneg _) (by norm_num))
            (hs2 _) (abs_nonneg _) (by norm_num)
        · norm_num
      have habs : |halfEdgeIndexExec c (decodeT₁ c u) (decodeT₂ c u) false| = 1 := by
        have := abs_pos.2 hne0; omega
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs
      rcases targetSign_eq_one_or_neg_one c with hts | hts <;> rcases habs with h1 | h1 <;>
        [exact .inl (by omega); exact .inr (by omega); exact .inr (by omega); exact .inl (by omega)]
    have hout : hasOut vertexLen pred succ c u = true := by
      have hrt := stepGraph_roundTrip hc false hu_valid
        (hidx_sq.imp (fun hpos => by simp [h02, hpos]) (fun hneg => by simp [h01, hidx_opp, hneg]))
      simp only [hasOut, decide_eq_true_eq]
      exact ⟨hrt.2.2, hrt.2.1, fun h0 =>
        hu_ne_zero ((hrt.2.2.symm.trans (congrArg (fun w => pred (c, w)) h0)).trans hpred0)⟩
    have hin : hasIn vertexLen pred succ c u = true := by
      have hrt := stepGraph_roundTrip hc true hu_valid
        (hidx_sq.symm.imp (fun hneg => by simp [h02, hneg])
          (fun hpos => by simp [h01, hidx_opp, hpos]))
      simp only [hasIn, decide_eq_true_eq]
      exact ⟨hrt.2.2, hrt.2.1, hu_ne_zero⟩
    rcases hu with ⟨-, hrel⟩
    have hu_ne' : u ≠ zeroVertex (vertexLen c) := hu_ne_zero
    simp [hin, hout, hu_ne'] at hrel
  exact ⟨hu_valid, hu_ne_zero, hcl⟩

/-! ### Section 3: Witness extraction and `PPAD` membership -/

/-- Sign-adjusted unperturbed Cramer numerator vector `det(M_T).sign • cramerVec(M_T, b|_T)`
computed from row lists without division. -/
private def extractStrategyNum (k : ℕ) (allRows : List (List ℤ)) (allRhs : List ℤ)
    (T : List ℕ) : List ℤ :=
  let M := subRows k allRows T
  let s := (detRows M).sign
  (cramerVecRows k M (subRhs allRhs T)).map fun x => s * x

/-- Normalize a list of integer weights by their sum into exact rationals via `Rat.divInt`. -/
private def normalizeRatList (nums : List ℤ) : List ℚ :=
  let S := nums.sum
  nums.map fun num => Rat.divInt num S

@[local fun_prop]
private theorem extractStrategyNum_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {allRows : α → List (List ℤ)} {allRhs : α → List ℤ} {T : α → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hall : ComputableInPolyTime allRows encIn encIntTable)
    (hrhs : ComputableInPolyTime allRhs encIn (encList encIntBin))
    (hT : ComputableInPolyTime T encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extractStrategyNum (k x) (allRows x) (allRhs x) (T x))
      encIn (encList encIntBin) := by
  polytime [extractStrategyNum]

@[local fun_prop]
private theorem normalizeRatList_polytime {α : Type} {encIn : α ↪ List Bool}
    {nums : α → List ℤ} (hnums : ComputableInPolyTime nums encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => normalizeRatList (nums x)) encIn (encList encRat) := by
  polytime [normalizeRatList]

/-- Polynomial-time Nash witness extractor from any non-origin end-of-line basis pair `(T₁, T₂)`.
Produces the canonical bit-encoded pair `(x, y)` on well-formed games and `[]` otherwise. -/
def extractNash (p : BimatrixCode × List Bool) : List Bool :=
  let c := p.1
  let u := p.2
  if c.wellFormedB then
    let T₁ := decodeT₁ c u
    let T₂ := decodeT₂ c u
    let x := normalizeRatList (extractStrategyNum c.rows (allRowsP c) (allIntRhsP c) T₁)
    let y := normalizeRatList (extractStrategyNum c.cols (allRowsQ c) (allIntRhsQ c) T₂)
    encWitness ⟨x, y⟩
  else []

private theorem extractNash_polytime :
    ComputableInPolyTime extractNash (encProd encBimatrix encBits) encBits := by
  have hreenc : ComputableInPolyTime (fun s : StrategyPair => encWitness s) encWitness encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  polytime [extractNash]

private lemma extractStrategyNum_spec {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    let nums := extractStrategyNum k S.rows S.rhs T
    nums.length = k ∧
      ∀ i : Fin k, nums.getD i.val 0 = basisSignNum S.M S.b (finsetOfList m n T) hT.card i := by
  intro nums
  obtain ⟨_, _, hsub_det⟩ := subRows_eq_basisMat S hT
  obtain ⟨hcv_len, hcv_get⟩ := cramerVecRows_eq_cramerVec S hT
  refine ⟨by simp [nums, extractStrategyNum, hcv_len], fun i => ?_⟩
  dsimp only [nums, extractStrategyNum]
  rw [List.getD_map_of_lt _ _ 0 0 (hcv_len.symm ▸ i.isLt), hsub_det, hcv_get i]
  rfl

private lemma normalizeRatList_spec {k : ℕ} {nums : List ℤ} (hlen : nums.length = k)
    (hnn : ∀ i : Fin k, 0 ≤ nums.getD i.val 0) (hpos : 0 < nums.sum) :
    let v := normalizeRatList nums
    v.length = k ∧ (∀ q ∈ v, 0 ≤ q) ∧
      ∀ i : Fin k, v.getD i.val 0 = (nums.getD i.val 0 : ℚ) / (nums.sum : ℚ) := by
  intro v
  refine ⟨by simp [v, normalizeRatList, hlen], fun q hq => ?_, fun i => ?_⟩
  · rcases List.mem_map.1 hq with ⟨num, hnum, rfl⟩
    rcases List.mem_iff_getElem.1 hnum with ⟨i, hi, rfl⟩
    rw [Rat.divInt_eq_div]
    exact div_nonneg (by exact_mod_cast (List.getD_eq_getElem nums 0 hi ▸ hnn ⟨i, hlen ▸ hi⟩))
      (by exact_mod_cast hpos.le)
  · dsimp only [v, normalizeRatList]
    rw [List.getD_map_of_lt _ nums 0 0 (hlen.symm ▸ i.isLt), Rat.divInt_eq_div]

private lemma list_sum_eq_one_of_div {k : ℕ} {v : List ℚ} {num : List ℤ}
    (hv_len : v.length = k) (hnum_len : num.length = k) (hpos : 0 < num.sum)
    (hget : ∀ i : Fin k, v.getD i.val 0 = (num.getD i.val 0 : ℚ) / (num.sum : ℚ)) :
    v.sum = 1 := by
  rw [← List.ofFn_getD_eq_of_length (l := v) 0 hv_len, List.sum_ofFn,
    Finset.sum_congr rfl fun i _ => hget i, ← Finset.sum_div, ← Int.cast_sum, ← List.sum_ofFn,
    List.ofFn_getD_eq_of_length 0 hnum_len]
  exact div_self (by exact_mod_cast hpos.ne')

/-- Lower bound on the framed bit-length of `encList enc l` from an elementwise lower bound. -/
theorem length_encList_ge_mul {α : Type*} (enc : α ↪ List Bool) (l : List α) (K : ℕ)
    (hK : ∀ a ∈ l, K ≤ (enc a).length) : l.length * (2 * K + 1) ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have := hK a (by simp)
    have := ih fun b hb => hK b (by simp [hb])
    omega

private lemma size_prod_le {α : Type*} (l : List α) (f w : α → ℕ)
    (h : ∀ x ∈ l, (f x).size ≤ w x) : (l.map f).prod.size ≤ (l.map w).sum + 1 := by
  have hp := Int.size_natAbs_prod_le ((l.map f).map (Nat.cast : ℕ → ℤ))
  rw [← Nat.cast_list_prod, Int.natAbs_natCast, List.map_map, List.map_map] at hp
  exact hp.trans (Nat.add_le_add_right
    (List.sum_le_sum fun x hx => by
      simpa only [Function.comp_apply, Int.natAbs_natCast] using h x hx) 1)

private lemma natAbs_prod_mat (M : List (List ℚ)) :
    Int.natAbs ((M.map fun row : List ℚ => (row.map fun q => (q.den : ℤ)).prod).prod) =
      (M.map fun row : List ℚ => (row.map fun q => q.den).prod).prod := by
  have hrow (row : List ℚ) : (row.map fun q => (q.den : ℤ)).prod = ↑(row.map Rat.den).prod := by
    simpa only [List.map_map, Function.comp_def] using (Nat.cast_list_prod (row.map Rat.den)).symm
  simpa only [hrow, ← Function.comp_def, ← List.map_map, ← Nat.cast_list_prod] using
    Int.natAbs_natCast _

private lemma natAbs_sum_mat (D : ℤ) (M : List (List ℚ)) :
    ((M.map fun row : List ℚ => (row.map fun q => (scaledEntry D q).natAbs).sum).sum : ℤ) =
      matAbsSum D M := by
  simp [matAbsSum, Nat.cast_list_sum, List.map_map, Function.comp_def]

private lemma size_HVal_and_dims_le {c : BimatrixCode} (hc : c.WellFormed) :
    38 * c.rows * c.cols + 1 ≤ (encBimatrix c).length ∧
      (HVal c).size ≤ 4 * (encBimatrix c).length + 4 := by
  set L := (encBimatrix c).length
  have hL : L = 2 * (encList (encList encRat) c.matA).length + 1 +
      (encList (encList encRat) c.matB).length := by
    dsimp only [L]; rw [encBimatrix_apply, length_encProd]
  have hrows_cols : 38 * c.rows * c.cols + 1 ≤ L := by
    have hmat {M : List (List ℚ)} (hMlen : M.length = c.rows)
        (hMrow : ∀ row ∈ M, row.length = c.cols) :
        18 * (c.rows * c.cols) + c.rows ≤ (encList (encList encRat) M).length := by
      have h := length_encList_ge_mul (encList encRat) M (c.cols * 9) fun row hrow =>
        hMrow row hrow ▸ length_encList_ge_mul encRat row 4 fun q _ =>
          Turing.MultiTapeTM.four_le_length_encRat q
      rw [hMlen, show c.rows * (2 * (c.cols * 9) + 1) =
        18 * (c.rows * c.cols) + c.rows by ring] at h
      exact h
    have := hmat rfl hc.2.2.2.1; have := hmat hc.2.2.1 hc.2.2.2.2
    rw [mul_assoc]; omega
  have hprod_mat_le (M : List (List ℚ)) :
      Nat.size ((M.map fun row : List ℚ => (row.map fun q => q.den).prod).prod) ≤
        (encList (encList encRat) M).length + 1 := by
    refine (size_prod_le M _ (fun row => 2 * (encList encRat row).length + 1) fun row _ => ?_).trans
      (by rw [← length_encList (encList encRat) M])
    have hrow_p := (size_prod_le row (fun q => q.den) (fun q => (encRat q).length) fun q _ => by
      have := Turing.MultiTapeTM.length_encRat q; omega).trans
      (Nat.add_le_add_right (sum_length_le_length_encList encRat row) 1)
    omega
  have hD_size : (clearScale c).natAbs.size ≤ L := by
    have h1 := hprod_mat_le c.matA; have h2 := hprod_mat_le c.matB
    have hnat : (clearScale c).natAbs =
        (c.matA.map fun row : List ℚ => (row.map fun q => q.den).prod).prod *
          (c.matB.map fun row : List ℚ => (row.map fun q => q.den).prod).prod := by
      dsimp only [clearScale]; rw [Int.natAbs_mul, natAbs_prod_mat, natAbs_prod_mat]
    have hne0 : 1 ≤ (encList (encList encRat) c.matA).length :=
      (Nat.le_mul_of_pos_right _ (by decide)).trans <| (Nat.mul_le_mul_right 1 hc.1).trans <|
        length_encList_ge_mul (encList encRat) c.matA 0 fun _ _ => Nat.zero_le _
    have := Nat.size_mul_le
      (c.matA.map fun row : List ℚ => (row.map fun q => q.den).prod).prod
      (c.matB.map fun row : List ℚ => (row.map fun q => q.den).prod).prod
    rw [hnat]; omega
  have hsum_mat_le (M : List (List ℚ)) (hML : (encList (encList encRat) M).length ≤ L) :
      Nat.size ((M.map fun row : List ℚ =>
          (row.map fun q => (scaledEntry (clearScale c) q).natAbs).sum).sum) ≤ 4 * L := by
    have hM_sum := Nat.size_sum_le
      (l := M.map fun row : List ℚ => (row.map fun q => (scaledEntry (clearScale c) q).natAbs).sum)
      (b := 3 * L) fun _ hs => by
        rcases List.mem_map.1 hs with ⟨row, hrow, rfl⟩
        have hrow_enc := (length_le_encList_of_mem (encList encRat) hrow).trans hML
        have hrow_sum := Nat.size_sum_le
          (l := row.map fun q => (scaledEntry (clearScale c) q).natAbs) (b := 2 * L) fun _ hs' => by
            rcases List.mem_map.1 hs' with ⟨q, hq, rfl⟩
            have hq_enc := (length_le_encList_of_mem encRat hq).trans hrow_enc
            have := Turing.MultiTapeTM.length_encRat q
            have hsc_le : (scaledEntry (clearScale c) q).natAbs ≤
                q.num.natAbs * (clearScale c).natAbs := by
              dsimp only [scaledEntry]; rw [Int.natAbs_mul, Int.natAbs_tdiv, Int.natAbs_natCast]
              exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
            have := (Nat.size_le_size hsc_le).trans (Nat.size_mul_le _ _)
            omega
        rw [List.length_map] at hrow_sum
        have := (Nat.size_le_self row.length).trans
          ((length_le_length_encList encRat row).trans hrow_enc)
        omega
    rw [List.length_map] at hM_sum
    have := (Nat.size_le_self M.length).trans
      ((length_le_length_encList (encList encRat) M).trans hML)
    omega
  let sA := (c.matA.map fun row : List ℚ =>
    (row.map fun q => (scaledEntry (clearScale c) q).natAbs).sum).sum
  let sB := (c.matB.map fun row : List ℚ =>
    (row.map fun q => (scaledEntry (clearScale c) q).natAbs).sum).sum
  have hs1 : sA.size ≤ 4 * L := hsum_mat_le c.matA (by omega)
  have hs2 : sB.size ≤ 4 * L := hsum_mat_le c.matB (by omega)
  have hshift_nat : (shiftVal c).natAbs = 1 + sA + sB := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natAbs_of_nonneg (le_of_lt (shiftVal_pos c))]
    simp only [shiftVal, sA, sB, Nat.cast_add, Nat.cast_one, natAbs_sum_mat]
  have ha := Nat.size_add_le_max (1 + sA) sB
  have hb := Nat.size_add_le_max 1 sA
  have h1_size : (1 : ℕ).size = 1 := by decide
  have h2_size : (2 : ℕ).size = 2 := by decide
  have hm := Nat.size_mul_le 2 (shiftVal c).natAbs
  rw [hshift_nat] at hm
  dsimp only [HVal]
  rw [hshift_nat]
  exact ⟨hrows_cols, by omega⟩

private lemma isRationalNash_of_toGame_isNash {c : BimatrixCode} {x y : List ℚ}
    (hx_len : x.length = c.rows) (hy_len : y.length = c.cols)
    (hx_nn : ∀ q ∈ x, 0 ≤ q) (hx_sum : x.sum = 1)
    (hy_nn : ∀ q ∈ y, 0 ≤ q) (hy_sum : y.sum = 1)
    (hGameNash : c.toGame.IsNash (strategyVec x) (strategyVec y)) :
    c.IsRationalNash x y := by
  obtain ⟨h₁, h₂⟩ := BimatrixGame.isNash_iff.1 hGameNash
  refine ⟨hx_len, hy_len, hx_nn, hx_sum, hy_nn, hy_sum, fun i => ?_, fun j => ?_⟩
  · rw [← Rat.cast_le (K := ℝ)]
    have h := h₁.le_payoff₁ i
    rw [BimatrixGame.payoff₁_eq_dotProduct] at h
    simpa only [strategyVec_apply, toGame, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, mul_assoc] using h
  · rw [← Rat.cast_le (K := ℝ)]
    have h := h₂.le_payoff₂ j
    rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct_comm (strategyVec y)] at h
    simp only [strategyVec_apply, toGame, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc] at h ⊢
    rwa [Finset.sum_comm] at h

private lemma strategy_pair_size_bd {k H L : ℕ} (hkL : k ≤ L) (hH_sz : H.size ≤ 4 * L + 4)
    {num_l : List ℤ} (hlen : num_l.length = k)
    (hbd : ∀ i : Fin k, |num_l.getD i.val 0| ≤ ((k.factorial * H ^ k : ℕ) : ℤ))
    (hpos : 0 < num_l.sum) :
    ∀ q ∈ normalizeRatList num_l, (encRat q).length ≤ 3 * (k * (5 * L + 5) + 2) + 3 := by
  intro q hq
  rcases List.mem_map.1 hq with ⟨num, hnum, rfl⟩
  rcases List.mem_iff_getElem.1 hnum with ⟨idx, hidx, rfl⟩
  have hbd_num : num_l[idx].natAbs ≤ k.factorial * H ^ k := Int.ofNat_le.1 <| by
    simpa only [Int.natCast_natAbs, List.getD_eq_getElem num_l 0 hidx] using hbd ⟨idx, hlen ▸ hidx⟩
  have hbd_sum : num_l.sum.natAbs ≤ k * (k.factorial * H ^ k) := Int.ofNat_le.1 <| by
    rw [Int.natAbs_of_nonneg hpos.le, ← List.ofFn_getD_eq_of_length (l := num_l) 0 hlen,
      List.sum_ofFn]
    refine (Finset.sum_le_sum fun i' _ => (le_abs_self _).trans (hbd i')).trans ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, le_refl]
  have hfac := Nat.size_factorial_le k
  have hpow := Nat.size_pow_le H k
  have hks := Nat.size_le_self k
  have hbase_sz : (k.factorial * H ^ k).size ≤ k * (5 * L + 4) + 2 := by
    have := Nat.size_mul_le k.factorial (H ^ k)
    have := Nat.mul_le_mul_left k (hks.trans hkL)
    have := Nat.mul_le_mul_left k hH_sz
    have : k * L + 1 + (k * (4 * L + 4) + 1) = k * (5 * L + 4) + 2 := by ring
    omega
  have hsum_sz : num_l.sum.natAbs.size ≤ k * (5 * L + 5) + 2 := by
    have := (Nat.size_le_size hbd_sum).trans (Nat.size_mul_le _ _)
    have : k + (k * (5 * L + 4) + 2) = k * (5 * L + 5) + 2 := by ring
    omega
  have hnum_sz : num_l[idx].natAbs.size ≤ k * (5 * L + 5) + 2 := by
    have := (Nat.size_le_size hbd_num).trans hbase_sz
    have := Nat.mul_le_mul_left k (by omega : 5 * L + 4 ≤ 5 * L + 5)
    omega
  exact (length_encRat_le _
    (Rat.natAbs_num_divInt_le _ _ hpos.ne')
    (Rat.den_divInt_le _ _ hpos.ne')).trans (by omega)

private lemma witness_length_arith {m n L ax ay : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hrc : 38 * m * n + 1 ≤ L)
    (hx : ax ≤ m * (6 * (m * (5 * L + 5) + 2) + 7))
    (hy : ay ≤ n * (6 * (n * (5 * L + 5) + 2) + 7)) :
    2 * ax + 1 + ay ≤ 120 * L ^ 3 + 400 * L + 100 := by
  have hL2_le : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have side_bd {k a : ℕ} (hk : 38 * k ≤ L) (ha : a ≤ k * (6 * (k * (5 * L + 5) + 2) + 7)) :
      a ≤ 2 * L ^ 3 + L := by
    have hk2 : 1444 * k ^ 2 ≤ L ^ 2 := by
      have h := Nat.mul_le_mul hk hk; linarith [sq L]
    have hk2L : 1444 * (k ^ 2 * L) ≤ L ^ 3 := by
      have h := Nat.mul_le_mul_right L hk2; linarith [pow_succ L 2]
    rw [show k * (6 * (k * (5 * L + 5) + 2) + 7) = 30 * (k ^ 2 * L) + 30 * k ^ 2 + 19 * k by
      ring] at ha
    omega
  have := side_bd ((Nat.le_mul_of_pos_right _ hn).trans (by omega)) hx
  have := side_bd
    ((Nat.mul_le_mul_right n (Nat.mul_le_mul_left 38 hm)).trans' (by omega) |>.trans (by omega)) hy
  omega

/-- One player's extracted strategy: normalizing the sign-adjusted Cramer numerators of the basis
`T` gives a probability vector equal to the normalized basis numerators, with the per-player
encoding length bound used by `witness_length_arith`. -/
private lemma extractSide_spec {m n k H L : ℕ} (S : IntSystem m n k)
    {T : List ℕ} (hT : IsBasisList m n k T)
    (hnum_nn : ∀ i : Fin k, 0 ≤ basisSignNum S.M S.b (finsetOfList m n T) hT.card i)
    (hS_pos : 0 < ∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i)
    (hbd : ∀ i : Fin k,
      |basisSignNum S.M S.b (finsetOfList m n T) hT.card i| ≤ ((k.factorial * H ^ k : ℕ) : ℤ))
    (hkL : k ≤ L) (hH_sz : H.size ≤ 4 * L + 4) :
    let v := normalizeRatList (extractStrategyNum k S.rows S.rhs T)
    v.length = k ∧ (∀ q ∈ v, 0 ≤ q) ∧ v.sum = 1 ∧
      (strategyVec v : Fin k → ℝ) =
        (fun i => ((basisSignNum S.M S.b (finsetOfList m n T) hT.card i : ℤ) : ℝ) /
          ((∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i : ℤ) : ℝ)) ∧
      (encList encRat v).length ≤ k * (6 * (k * (5 * L + 5) + 2) + 7) := by
  intro v
  obtain ⟨hnum_len, hnum_get⟩ := extractStrategyNum_spec S hT
  let num_l := extractStrategyNum k S.rows S.rhs T
  have hS_eq : num_l.sum = ∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i := by
    rw [← List.ofFn_getD_eq_of_length (l := num_l) 0 hnum_len, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hnum_get i
  have hv := normalizeRatList_spec hnum_len (fun i => hnum_get i ▸ hnum_nn i) (hS_eq ▸ hS_pos)
  have hB := strategy_pair_size_bd hkL hH_sz hnum_len (fun i => hnum_get i ▸ hbd i) (hS_eq ▸ hS_pos)
  refine ⟨hv.1, hv.2.1, list_sum_eq_one_of_div hv.1 hnum_len (hS_eq ▸ hS_pos) hv.2.2,
    funext fun i => by rw [strategyVec_apply, hv.2.2 i, hnum_get i, hS_eq]; simp only [Rat.cast_div,
      Rat.cast_intCast], ?_⟩
  exact (hv.1 ▸ length_encList_le encRat v hB).trans (Nat.mul_le_mul_left _ (by omega))

/-- Every vertex solving `endOfLineRel vertexLen pred succ c` extracts via `extractNash` to a
solution of `BimatrixNash c`. -/
theorem extractNash_sound {c : BimatrixCode} {u : List Bool}
    (hu : endOfLineRel vertexLen pred succ c u) :
    BimatrixNash c (extractNash (c, u)) := by
  by_cases hwb : c.wellFormedB = true
  · have hc : c.WellFormed := (wellFormed_iff_wellFormedB c).2 hwb
    obtain ⟨hu_valid, hu_ne0, hcl0⟩ := endOfLineRel_wellFormed_props hc hu
    obtain ⟨hlen_u, hT₁, hT₂, hacl, hfb₁, hfb₂⟩ := validNode_props hc hu_valid
    let T₁ := decodeT₁ c u
    let T₂ := decodeT₂ c u
    let T₁s := finsetOfList c.rows c.cols T₁
    let T₂s := finsetOfList c.rows c.cols T₂
    have huniv : T₁s ∪ T₂s = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hk : k = .inl ⟨0, hc.1⟩
      · exact hk ▸ hcl0.imp mem_finsetOfList.2 mem_finsetOfList.2
      · exact hacl k hk
    have hne0 : (T₁s, T₂s) ≠ (Finset.univ.image Sum.inl, Finset.univ.image Sum.inr) := by
      intro heq
      have hB₁ := isBasisList_range_rows c.rows c.cols
      have hB₂ := isBasisList_map_add_rows c.rows c.cols
      have hT₁_eq : T₁ = List.range c.rows := eq_of_finsetOfList_eq hT₁.sorted hB₁.sorted hT₁.lt
        hB₁.lt ((congrArg Prod.fst heq).trans (finsetOfList_range_rows c.rows c.cols).symm)
      have hT₂_eq : T₂ = (List.range c.cols).map (· + c.rows) := eq_of_finsetOfList_eq hT₂.sorted
        hB₂.sorted hT₂.lt hB₂.lt
        ((congrArg Prod.snd heq).trans (finsetOfList_map_add_rows c.rows c.cols).symm)
      exact hu_ne0 <| by
        rw [show vertexLen c = 2 * (c.rows + c.cols) by simp [vertexLen, hwb],
          ← encodeNodes_origin c, ← hT₁_eq, ← hT₂_eq]
        exact (encodeNodes_decode hlen_u).symm
    obtain ⟨hnumP_nn, hS₁_pos, hP_bd, hnumQ_nn, hS₂_pos, hQ_bd, hNashPos⟩ :=
      BimatrixGame.isNash_extractNum hc.1 hc.2.1 (posMat_bounds hc ⟨0, hc.1⟩ ⟨0, hc.2.1⟩).1
        (fun i j => ⟨(posMat_bounds hc i j).2.1, (posMat_bounds hc i j).2.2.1⟩)
        (fun i j => ⟨(posMat_bounds hc i j).2.2.2.1, (posMat_bounds hc i j).2.2.2.2⟩)
        hfb₁ hfb₂ huniv hne0
    obtain ⟨hrc, hH_size⟩ := size_HVal_and_dims_le hc
    set L := (encBimatrix c).length
    have hm_le_L : c.rows ≤ L :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 38)).trans <|
        (Nat.le_mul_of_pos_right _ hc.2.1).trans (by omega)
    have hn_le_L : c.cols ≤ L :=
      (Nat.le_mul_of_pos_left _ (by have := hc.1; omega : 0 < 38 * c.rows)).trans (by omega)
    obtain ⟨hx_len, hx_nn, hx_sum, hx_getR, hlen_x⟩ := extractSide_spec
      ⟨intMatP (posMatB c), intRhsP c.rows c.cols, allRowsP c, allIntRhsP c,
        allRowsP_spec c, allIntRhsP_spec c⟩
      hT₁ hnumP_nn hS₁_pos hP_bd hm_le_L hH_size
    obtain ⟨hy_len, hy_nn, hy_sum, hy_getR, hlen_y⟩ := extractSide_spec
      ⟨intMatQ (posMatA c), intRhsQ c.rows c.cols, allRowsQ c, allIntRhsQ c,
        allRowsQ_spec c, allIntRhsQ_spec c⟩
      hT₂ hnumQ_nn hS₂_pos hQ_bd hn_le_L hH_size
    let x := normalizeRatList (extractStrategyNum c.rows (allRowsP c) (allIntRhsP c) T₁)
    let y := normalizeRatList (extractStrategyNum c.cols (allRowsQ c) (allIntRhsQ c) T₂)
    have hw_eq : extractNash (c, u) = encWitness ⟨x, y⟩ := by simp [extractNash, hwb, x, y, T₁, T₂]
    have hlen_w : (extractNash (c, u)).length ≤ 120 * L ^ 3 + 400 * L + 100 := by
      rw [hw_eq, encWitness_apply]
      change (encProd (encList encRat) (encList encRat) (x, y)).length ≤ _
      rw [length_encProd]
      exact witness_length_arith hc.1 hc.2.1 hrc hlen_x hlen_y
    simp only [BimatrixNash, hwb, ite_true, witnessPoly_eval]
    exact ⟨hlen_w, ⟨x, y⟩, hw_eq, isRationalNash_of_toGame_isNash hx_len hy_len hx_nn hx_sum
      hy_nn hy_sum (by rw [hx_getR, hy_getR]; exact (isNash_posMat hc _ _).1 hNashPos)⟩
  · simp only [BimatrixNash, extractNash, Bool.eq_false_iff.2 hwb, Bool.false_eq_true, ite_false]

/-- Every solution witness of a well-formed game decodes to a Nash equilibrium of `c.toGame`. -/
theorem BimatrixNash.isNash {c : BimatrixCode} {w : List Bool}
    (hc : c.WellFormed) (hw : BimatrixNash c w) :
    ∃ s : StrategyPair, w = encWitness s ∧ c.toGame.IsNash (strategyVec s.x) (strategyVec s.y) := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  simp only [BimatrixNash, hwb, ite_true] at hw
  obtain ⟨-, s, rfl, hrat⟩ := hw
  exact ⟨s, rfl, hrat.toGame_isNash⟩

/-- Two-player rational Nash equilibrium search-reduces in polynomial time to the canonical
PPAD problem `endOfLineRel vertexLen pred succ`. -/
theorem BimatrixNash_searchReducible_endOfLineRel :
    SearchReducible encBimatrix encBimatrix BimatrixNash (endOfLineRel vertexLen pred succ) :=
  .of_isTotalSearch (isTotalSearch_endOfLineRel (length_stepGraph false)) ComputableInPolyTime.id'
    extractNash_polytime fun _ _ hw => extractNash_sound hw

/-- **Two-player rational Nash equilibrium is in `PPAD`.** -/
theorem BimatrixNash_mem_PPAD : BimatrixNash ∈ PPAD encBimatrix :=
  mem_PPAD.2 ⟨BimatrixNash_mem_FNP, vertexLen, pred, succ,
    vertexLen_polytime, stepGraph_polytime true, stepGraph_polytime false,
    length_stepGraph true, length_stepGraph false,
    BimatrixNash_searchReducible_endOfLineRel⟩

/-- **Two-player rational Nash equilibrium is in `TFNP`** (and hence total by Brouwer /
Lemke–Howson). -/
theorem BimatrixNash_mem_TFNP : BimatrixNash ∈ TFNP encBimatrix :=
  PPAD_subset_TFNP BimatrixNash_mem_PPAD

/-- **Totality of two-player Nash:** every encoded rational game has a valid rational Nash
equilibrium witness (or empty witness on malformed inputs). -/
theorem BimatrixNash_isTotalSearch : IsTotalSearch BimatrixNash :=
  BimatrixNash_mem_TFNP.2

/-- **Reduction to circuit `EndOfLine`:** two-player rational Nash search-reduces in polynomial
time to canonical circuit `EndOfLine`. -/
theorem BimatrixNash_searchReducible_EndOfLine :
    SearchReducible encBimatrix encEndOfLine BimatrixNash EndOfLine :=
  EndOfLine_searchComplete.2 _ _ BimatrixNash_mem_PPAD

end Cslib.GameTheory.BimatrixCode
