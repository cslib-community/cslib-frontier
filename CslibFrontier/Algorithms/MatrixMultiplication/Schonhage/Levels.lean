/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
public import CslibFrontier.Foundations.Data.Finset.OrderGlue
public import Mathlib.Data.Nat.Sqrt

/-!
# Matrix entries indexed by tensor strings, batch correctness and tiling layout

Encodes families of `N0 × D` and `D × N0` integer matrices as tensor-string arrays supported on
strings with `m` inner levels, proves exact batch matrix multiplication at output strings with
`m` inner levels, and defines the block-tiling `Layout` data and band arrays.

## Main definitions

* `arrayL`, `arrayR`: batch arrays with exactly `m` inner levels.
* `leftStrOf`, `rightStrOf`, `outStrOf`: entry strings.
* `Layout`: index equivalences and an injective assignment of level sets to block pairs.
* `wantedStrings`, `tiles`: requested outputs grouped by tile.

## Main results

* `existsUnique_leftStr`, `existsUnique_rightStr`, `existsUnique_outStr`: unique entry strings.
* `bilinearProduct_arrays_eq_mul`: exact integer matrix multiplication at selected strings.
* `batch_product_spec`: arbitrary output strings with `m` inner levels.

## References

Adapted selectively from [AlmanWilliams2026, Section 2] and
[Anthropic's pinned formal source](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2).
Source pin: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. These are finite mathematical
counts and identities; they give no native program or instruction-cost certificate.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

section

/-- Recognize the constructors `.p i j` as inner left variables. -/
def LeftVar.IsInner : LeftVar → Prop
  | .x _ => False
  | .p _ _ => True
/-- Recognize the constructors `.q i j` as inner right variables. -/
def RightVar.IsInner : RightVar → Prop
  | .y _ => False
  | .q _ _ => True
instance LeftVar.instDecidablePredIsInner : DecidablePred LeftVar.IsInner
  | .x _ => isFalse fun h => h
  | .p _ _ => isTrue trivial
instance RightVar.instDecidablePredIsInner : DecidablePred RightVar.IsInner
  | .y _ => isFalse fun h => h
  | .q _ _ => isTrue trivial
/-- Positions of the inner left variables in `u`. -/
def innerSetL {L : ℕ} (u : LeftStr L) : Finset (Fin L) := univ.filter fun ℓ => (u ℓ).IsInner
/-- Positions of the inner right variables in `v`. -/
def innerSetR {L : ℕ} (v : RightStr L) : Finset (Fin L) := univ.filter fun ℓ => (v ℓ).IsInner
/-- Positions at which the output string is `.z0`. -/
def innerSetO {L : ℕ} (w : OutStr L) : Finset (Fin L) := univ.filter fun ℓ => (w ℓ).IsInner

/-- The outer dimension `3 ^ (L - m)`, with natural-number subtraction. In particular, this
definition gives `1` if `m > L`. -/
def N0 (L m : ℕ) : ℕ := 3 ^ (L - m)
/-- The thin dimension `4 ^ m`. -/
def D (m : ℕ) : ℕ := 4 ^ m
/-- The binomial coefficient `L.choose m`, counting size-`m` subsets of `Fin L`. -/
def K (L m : ℕ) : ℕ := L.choose m

/-- Extract `i` from `.x i`; return `0` on inner left variables. -/
def LeftVar.outerIndex : LeftVar → Fin 3
  | .x i => i
  | .p _ _ => 0
/-- Extract `(i, j)` from `.p i j`; return `(0, 0)` on outer left variables. -/
def LeftVar.innerIndex : LeftVar → Fin 2 × Fin 2
  | .x _ => (0, 0)
  | .p i j => (i, j)
/-- Extract `j` from `.y j`; return `0` on inner right variables. -/
def RightVar.outerIndex : RightVar → Fin 3
  | .y j => j
  | .q _ _ => 0
/-- Extract `(i, j)` from `.q i j`; return `(0, 0)` on outer right variables. -/
def RightVar.innerIndex : RightVar → Fin 2 × Fin 2
  | .y _ => (0, 0)
  | .q i j => (i, j)
/-- Extract the first index from `.z i j`; return `0` on `.z0`. -/
def OutVar.rowIndex : OutVar → Fin 3
  | .z i _ => i
  | .z0 => 0
/-- Extract the second index from `.z i j`; return `0` on `.z0`. -/
def OutVar.colIndex : OutVar → Fin 3
  | .z _ j => j
  | .z0 => 0

/-- Functions from `Fin (L - m)` to `Fin 3`, used as outer row and column indices. Each value
specifies the index of an outer left or right variable. -/
abbrev OuterStr (L m : ℕ) : Type := Fin (L - m) → Fin 3

/-- Functions from `Fin m` to pairs of `Fin 2` indices, used for the common inner dimension of
the two matrices. Left and right inner variables with the same pair of indices share one
element of this type, so contraction over `InnerStr m` is ordinary matrix multiplication. -/
abbrev InnerStr (m : ℕ) : Type := Fin m → Fin 2 × Fin 2

/-- Extract the outer left indices in increasing order of their positions, assuming `u` has
exactly `m` inner positions. -/
def outerPartL {L m : ℕ} (u : LeftStr L) (h : (innerSetL u).card = m) : OuterStr L m :=
  fun k => (u (((innerSetL u)ᶜ.orderEmbOfFin (card_compl_of_card_eq (innerSetL u) h)) k)).outerIndex
/-- Extract the inner left index pairs in increasing order of their positions, assuming `u`
has exactly `m` inner positions. -/
def innerPartL {L m : ℕ} (u : LeftStr L) (h : (innerSetL u).card = m) : InnerStr m :=
  fun k => (u (Finset.orderEmbOfFin (innerSetL u) h k)).innerIndex
/-- The outer part of a right string whose inner set has `m` elements. -/
def outerPartR {L m : ℕ} (v : RightStr L) (h : (innerSetR v).card = m) : OuterStr L m :=
  fun k => (v (((innerSetR v)ᶜ.orderEmbOfFin (card_compl_of_card_eq (innerSetR v) h)) k)).outerIndex
/-- The inner part of a right string whose inner set has `m` elements. -/
def innerPartR {L m : ℕ} (v : RightStr L) (h : (innerSetR v).card = m) : InnerStr m :=
  fun k => (v (Finset.orderEmbOfFin (innerSetR v) h k)).innerIndex

/-- Read the first indices of the outer output variables in increasing position order,
assuming `w` has exactly `m` inner positions. -/
def rowO {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m) : OuterStr L m :=
  fun k => (w (((innerSetO w)ᶜ.orderEmbOfFin (card_compl_of_card_eq (innerSetO w) h)) k)).rowIndex
/-- Read the second indices of the outer output variables in increasing position order,
assuming `w` has exactly `m` inner positions. -/
def colO {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m) : OuterStr L m :=
  fun k => (w (((innerSetO w)ᶜ.orderEmbOfFin (card_compl_of_card_eq (innerSetO w) h)) k)).colIndex

/-- Integer matrices with outer row indices and inner column indices. -/
abbrev LeftMat (L m : ℕ) : Type := Matrix (OuterStr L m) (InnerStr m) ℤ
/-- Integer matrices with inner row indices and outer column indices. -/
abbrev RightMat (L m : ℕ) : Type := Matrix (InnerStr m) (OuterStr L m) ℤ

/-- Encode a family of integer matrices as a left array. A string with exactly `m` inner
positions selects `X` at that set of positions, with row `outerPartL` and column
`innerPartL`; every other string has value zero. -/
def arrayL {L : ℕ} (m : ℕ) (X : Finset (Fin L) → LeftMat L m) : LeftStr L → ℤ :=
  fun u =>
    if h : (innerSetL u).card = m then X (innerSetL u) (outerPartL u h) (innerPartL u h) else 0

/-- Encode a family of integer matrices as a right array. A string with exactly `m` inner
positions selects `Y` at that set of positions, with row `innerPartR` and column
`outerPartR`; every other string has value zero. -/
def arrayR {L : ℕ} (m : ℕ) (Y : Finset (Fin L) → RightMat L m) : RightStr L → ℤ :=
  fun v =>
    if h : (innerSetR v).card = m then Y (innerSetR v) (innerPartR v h) (outerPartR v h) else 0

/-! ### The block-count parameter `M` -/

/-- The quantity `K L m * N0 L m ^ 2` used in the leaf and tile bounds. -/
def M (L m : ℕ) : ℕ := K L m * N0 L m ^ 2


variable {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)

/-! ### Left, right and output strings with a given inner set, outer part and inner part -/

/-- The left string with inner set `Q`, outer part `r` and inner part `π`. -/
def leftStrOf (r : OuterStr L m) (π : InnerStr m) : LeftStr L :=
  glue Q hQ (fun k => .p (π k).1 (π k).2) (fun k => .x (r k))

/-- The right string with inner set `Q`, inner part `π` and outer part `c`. -/
def rightStrOf (π : InnerStr m) (c : OuterStr L m) : RightStr L :=
  glue Q hQ (fun k => .q (π k).1 (π k).2) (fun k => .y (c k))

/-- Construct an output string with `.z0` at `Q` and `.z (r k) (c k)` at the `k`-th position
of its complement. Both sets of positions use increasing order. -/
def outStrOf (r c : OuterStr L m) : OutStr L :=
  glue Q hQ (fun _ => .z0) (fun k => .z (r k) (c k))

/-- The inner set of `leftStrOf Q hQ r π` is `Q`. -/
@[simp]
theorem innerSetL_leftStrOf (r : OuterStr L m) (π : InnerStr m) :
    innerSetL (leftStrOf Q hQ r π) = Q :=
  filter_glue Q hQ LeftVar.IsInner (fun _ => trivial) fun _ => id

/-- The inner set of `rightStrOf Q hQ π c` is `Q`. -/
@[simp]
theorem innerSetR_rightStrOf (π : InnerStr m) (c : OuterStr L m) :
    innerSetR (rightStrOf Q hQ π c) = Q :=
  filter_glue Q hQ RightVar.IsInner (fun _ => trivial) fun _ => id

/-- The inner set of `outStrOf Q hQ r c` is `Q`. -/
@[simp]
theorem innerSetO_outStrOf (r c : OuterStr L m) : innerSetO (outStrOf Q hQ r c) = Q :=
  filter_glue Q hQ OutVar.IsInner (fun _ => trivial) fun _ => id

/-- The outer part of `leftStrOf Q hQ r π` is `r`. -/
@[simp]
theorem outerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : outerPartL (leftStrOf Q hQ r π) h = r :=
  funext fun k => congrArg LeftVar.outerIndex
    (glue_orderEmbOfFin_compl_of_eq Q hQ _ _ (innerSetL_leftStrOf Q hQ r π) h k)

/-- The inner part of `leftStrOf Q hQ r π` is `π`. -/
@[simp]
theorem innerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : innerPartL (leftStrOf Q hQ r π) h = π :=
  funext fun k => congrArg LeftVar.innerIndex
    (glue_orderEmbOfFin_of_eq Q hQ _ _ (innerSetL_leftStrOf Q hQ r π) h k)

/-- The inner part of `rightStrOf Q hQ π c` is `π`. -/
@[simp]
theorem innerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : innerPartR (rightStrOf Q hQ π c) h = π :=
  funext fun k => congrArg RightVar.innerIndex
    (glue_orderEmbOfFin_of_eq Q hQ _ _ (innerSetR_rightStrOf Q hQ π c) h k)

/-- The outer part of `rightStrOf Q hQ π c` is `c`. -/
@[simp]
theorem outerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : outerPartR (rightStrOf Q hQ π c) h = c :=
  funext fun k => congrArg RightVar.outerIndex
    (glue_orderEmbOfFin_compl_of_eq Q hQ _ _ (innerSetR_rightStrOf Q hQ π c) h k)

/-- The variable of `outStrOf Q hQ r c` at the `k`-th lowest level outside its inner set. -/
private theorem outStrOf_outerLevel (r c : OuterStr L m)
    (h : (innerSetO (outStrOf Q hQ r c)).card = m) (k : Fin (L - m)) :
    outStrOf Q hQ r c (((innerSetO (outStrOf Q hQ r c))ᶜ.orderEmbOfFin (card_compl_of_card_eq
      (innerSetO (outStrOf Q hQ r c)) h)) k) = .z (r k) (c k) := by
  simp only [innerSetO_outStrOf] at h ⊢
  exact glue_orderEmbOfFin_compl Q hQ _ _ k

/-- The row of `outStrOf Q hQ r c` is `r`. -/
@[simp]
theorem rowO_outStrOf (r c : OuterStr L m) (h : (innerSetO (outStrOf Q hQ r c)).card = m) :
    rowO (outStrOf Q hQ r c) h = r :=
  funext fun k => congrArg OutVar.rowIndex (outStrOf_outerLevel Q hQ r c h k)

/-- The column of `outStrOf Q hQ r c` is `c`. -/
@[simp]
theorem colO_outStrOf (r c : OuterStr L m) (h : (innerSetO (outStrOf Q hQ r c)).card = m) :
    colO (outStrOf Q hQ r c) h = c :=
  funext fun k => congrArg OutVar.colIndex (outStrOf_outerLevel Q hQ r c h k)

variable {Q}

/-- A left string with inner set `Q` is the string `leftStrOf` of its outer part and its inner
part. -/
theorem leftStr_eq_leftStrOf {u : LeftStr L} (hu : innerSetL u = Q) (h : (innerSetL u).card = m) :
    u = leftStrOf Q hQ (outerPartL u h) (innerPartL u h) := by
  subst hu
  exact eq_glue_of_reconstruct _ h LeftVar.IsInner
    (fromSubset := fun π : Fin 2 × Fin 2 => .p π.1 π.2)
    (fun | .x _, hs => hs.elim | .p _ _, _ => rfl)
    (fun | .x _, _ => rfl | .p _ _, hs => (hs trivial).elim) rfl

/-- A right string with inner set `Q` is the string `rightStrOf` of its inner part and its outer
part. -/
theorem rightStr_eq_rightStrOf {v : RightStr L} (hv : innerSetR v = Q)
    (h : (innerSetR v).card = m) : v = rightStrOf Q hQ (innerPartR v h) (outerPartR v h) := by
  subst hv
  exact eq_glue_of_reconstruct _ h RightVar.IsInner
    (fromSubset := fun π : Fin 2 × Fin 2 => .q π.1 π.2)
    (fun | .y _, ht => ht.elim | .q _ _, _ => rfl)
    (fun | .y _, _ => rfl | .q _ _, ht => (ht trivial).elim) rfl

/-- An output string with inner set `Q` is the string `outStrOf` of its row and its column. -/
theorem outStr_eq_outStrOf {w : OutStr L} (hw : innerSetO w = Q) (h : (innerSetO w).card = m) :
    w = outStrOf Q hQ (rowO w h) (colO w h) := by
  subst hw
  exact eq_glue_of_reconstruct _ h OutVar.IsInner (fromSubset := fun _ : Unit => .z0)
    (fromCompl := fun rc : Fin 3 × Fin 3 => .z rc.1 rc.2) (toSubset := fun _ => ())
    (toCompl := fun z => (z.rowIndex, z.colIndex))
    (fun | .z _ _, hz => hz.elim | .z0, _ => rfl)
    (fun | .z _ _, _ => rfl | .z0, hz => (hz trivial).elim) rfl

variable {hQ}

/-- Left strings with the same inner set and different outer or inner parts are different. -/
theorem leftStrOf_inj {r r' : OuterStr L m} {π π' : InnerStr m} :
    leftStrOf Q hQ r π = leftStrOf Q hQ r' π' ↔ r = r' ∧ π = π' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨hp, hx⟩ := (glue_inj Q hQ).mp h
  exact ⟨funext fun k => LeftVar.x.inj (congrFun hx k),
    funext fun k => Prod.ext (LeftVar.p.inj (congrFun hp k)).1 (LeftVar.p.inj (congrFun hp k)).2⟩

/-- Output strings with different inner sets, rows or columns are different. -/
theorem outStrOf_inj {Q' : Finset (Fin L)} {hQ' : Q'.card = m} {r c r' c' : OuterStr L m} :
    outStrOf Q hQ r c = outStrOf Q' hQ' r' c' ↔ Q = Q' ∧ r = r' ∧ c = c' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  obtain rfl : Q = Q' := by rw [← innerSetO_outStrOf Q hQ r c, h, innerSetO_outStrOf]
  have hz := fun k => OutVar.z.inj (congrFun ((glue_inj Q hQ).mp h).2 k)
  exact ⟨rfl, funext fun k => (hz k).1, funext fun k => (hz k).2⟩

variable (Q) (hQ)
include hQ

/-- For a set `Q` of cardinality `m`, an outer index `r` and an inner index `π` determine a
unique left string with those extracted parts and inner set `Q`. -/
theorem existsUnique_leftStr (r : OuterStr L m) (π : InnerStr m) :
    ∃! u : LeftStr L, innerSetL u = Q
      ∧ ∃ h : (innerSetL u).card = m, outerPartL u h = r ∧ innerPartL u h = π := by
  have hset := innerSetL_leftStrOf Q hQ r π
  exact ⟨leftStrOf Q hQ r π, ⟨hset, hset.symm ▸ hQ, outerPartL_leftStrOf Q hQ r π _,
    innerPartL_leftStrOf Q hQ r π _⟩,
    fun _ ⟨hu, h, hr, hπ⟩ => hr ▸ hπ ▸ leftStr_eq_leftStrOf hQ hu h⟩

/-- For a set `Q` of cardinality `m`, an inner index `π` and an outer index `c` determine a
unique right string with those extracted parts and inner set `Q`. -/
theorem existsUnique_rightStr (π : InnerStr m) (c : OuterStr L m) :
    ∃! v : RightStr L, innerSetR v = Q
      ∧ ∃ h : (innerSetR v).card = m, innerPartR v h = π ∧ outerPartR v h = c := by
  have hset := innerSetR_rightStrOf Q hQ π c
  exact ⟨rightStrOf Q hQ π c, ⟨hset, hset.symm ▸ hQ, innerPartR_rightStrOf Q hQ π c _,
    outerPartR_rightStrOf Q hQ π c _⟩,
    fun _ ⟨hv, h, hπ, hc⟩ => hπ ▸ hc ▸ rightStr_eq_rightStrOf hQ hv h⟩

/-- For a set `Q` of cardinality `m`, a row `r` and a column `c` determine a unique output
string with those extracted indices and inner set `Q`. -/
theorem existsUnique_outStr (r c : OuterStr L m) :
    ∃! w : OutStr L, innerSetO w = Q
      ∧ ∃ h : (innerSetO w).card = m, rowO w h = r ∧ colO w h = c := by
  have hset := innerSetO_outStrOf Q hQ r c
  exact ⟨outStrOf Q hQ r c, ⟨hset, hset.symm ▸ hQ, rowO_outStrOf Q hQ r c _,
    colO_outStrOf Q hQ r c _⟩,
    fun _ ⟨hw, h, hr, hc⟩ => hr ▸ hc ▸ outStr_eq_outStrOf hQ hw h⟩

end

end Cslib.Algorithms.MatrixMultiplication.Schonhage

end

public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Batch correctness of the tensor product -/

/-! ### Cardinalities of index types -/

/-- The outer-index type has `N0 L m` elements. -/
theorem card_outerStr (L m : ℕ) : Fintype.card (OuterStr L m) = N0 L m := by
  simp [N0]

/-- The inner-index type has `D m` elements. -/
theorem card_innerStr (m : ℕ) : Fintype.card (InnerStr m) = D m := by
  simp [D]

/-- There are `K L m` subsets of `Fin L` with cardinality `m`. -/
theorem card_subsets_eq_K (L m : ℕ) :
    (univ.filter fun Q : Finset (Fin L) => Q.card = m).card = K L m := by
  rw [univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_fin, K]

/-! ### The input arrays -/

/-- The entry of the left input array at the string with inner set `Q`, outer part `r` and inner
part `π` is `X_Q[r, π]`. -/
@[simp]
theorem arrayL_leftStrOf {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (r : OuterStr L m) (π : InnerStr m) :
    arrayL m X (leftStrOf Q hQ r π) = X Q r π := by
  have h : (innerSetL (leftStrOf Q hQ r π)).card = m := by rw [innerSetL_leftStrOf, hQ]
  rw [arrayL, dite_eq_left h, outerPartL_leftStrOf, innerPartL_leftStrOf, innerSetL_leftStrOf]

/-- The entry of the right input array at the string with inner set `Q`, inner part `π` and outer
part `c` is `Y_Q[π, c]`. -/
@[simp]
theorem arrayR_rightStrOf {L m : ℕ} (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (π : InnerStr m) (c : OuterStr L m) :
    arrayR m Y (rightStrOf Q hQ π c) = Y Q π c := by
  have h : (innerSetR (rightStrOf Q hQ π c)).card = m := by rw [innerSetR_rightStrOf, hQ]
  rw [arrayR, dite_eq_left h, innerPartR_rightStrOf, outerPartR_rightStrOf, innerSetR_rightStrOf]

/-! ### Coefficients and batch correctness -/

/-- The inner-output coefficient selects equal inner index pairs (Section 2.3.3).
Checked directly on `coefficient`; no polynomial coefficient bridge is assumed. -/
theorem coefficient_z0 (s : LeftVar) (t : RightVar) :
    coefficient s t .z0 = if ∃ i j, s = .p i j ∧ t = .q i j then 1 else 0 := by
  decide +revert

/-- With two outer inputs, the outer-output coefficient selects exactly the matching row
and column (Section 2.3.3). -/
theorem coefficient_x_y_z (i' j' i j : Fin 3) :
    coefficient (.x i') (.y j') (.z i j) = if i' = i ∧ j' = j then 1 else 0 := by
  decide +revert

/-- The statement on `γ(x_i', y_j', z_ij)` as it is used: if `s` and `t` are outer and
`γ(s, t, z_ij) ≠ 0`, then `(s, t) = (x_i, y_j)`. -/
private theorem eq_x_y_of_gamma_ne_zero {s : LeftVar} {t : RightVar} {i j : Fin 3}
    (hs : ¬ s.IsInner) (ht : ¬ t.IsInner) (h : coefficient s t (.z i j) ≠ 0) : s = .x i ∧ t = .y j
      := by
  rcases s with i' | _
  · rcases t with j' | _
    · by_contra hne
      exact h ((coefficient_x_y_z i' j' i j).trans
        (ite_eq_right fun ⟨hi, hj⟩ => hne ⟨hi ▸ rfl, hj ▸ rfl⟩))
    · exact (ht trivial).elim
  · exact (hs trivial).elim

/-- The summands of Lemma 8 that can be nonzero. Let `w` be the output string with inner
set `Q`, row `r` and column `c`. If `γ(u_ℓ, v_ℓ, w_ℓ) ≠ 0` at every level and the inner sets of `u`
and `v` have `m` elements, then `u` has inner set `Q`, outer part `r` and some inner part `π`, and
`v` has inner set `Q`, outer part `c` and the inner part with the same indices. -/
private theorem exists_of_summand_ne_zero {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) {u : LeftStr L} {v : RightStr L}
    (hγ : ∀ ℓ, coefficient (u ℓ) (v ℓ) (outStrOf Q hQ r c ℓ) ≠ 0) (hu : (innerSetL u).card = m)
    (hv : (innerSetR v).card = m) : ∃ π, u = leftStrOf Q hQ r π ∧ v = rightStrOf Q hQ π c := by
  simp only [outStrOf, forall_iff_orderEmbOfFin_and_compl Q hQ, glue_orderEmbOfFin,
    glue_orderEmbOfFin_compl] at hγ
  obtain ⟨hγin, hγout⟩ := hγ
  -- at a level ℓ ∈ Q we have w_ℓ = z₀ […] So (u_ℓ, v_ℓ) = (p_ij, q_ij) for some i, j.
  have hin : ∀ k, ∃ ij : Fin 2 × Fin 2,
      u (Finset.orderEmbOfFin Q hQ k) = .p ij.1 ij.2 ∧ v (Finset.orderEmbOfFin Q hQ k) = .q ij.1
        ij.2 := fun k => by
    by_contra hne
    exact hγin k ((coefficient_z0 _ _).trans (ite_eq_right fun ⟨i, j, h⟩ => hne ⟨(i, j), h⟩))
  choose π hπ using hin
  -- Thus u and v have an inner variable at every level of Q, and their inner sets are therefore
  -- exactly Q.  So u_ℓ and v_ℓ are outer at the levels outside Q.
  have huQ : innerSetL u = Q :=
    filter_eq_of_forall_orderEmbOfFin Q hQ (fun k => by rw [(hπ k).1]; trivial) hu
  have hvQ : innerSetR v = Q :=
    filter_eq_of_forall_orderEmbOfFin Q hQ (fun k => by rw [(hπ k).2]; trivial) hv
  have huout := ((filter_eq_iff_orderEmbOfFin_and_compl Q hQ).mp huQ).2
  have hvout := ((filter_eq_iff_orderEmbOfFin_and_compl Q hQ).mp hvQ).2
  -- at a level ℓ ∉ Q we have w_ℓ = z_ij for some i, j […] so (u_ℓ, v_ℓ) = (x_i, y_j).
  have hout : ∀ k, u ((Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ)) k) = .x (r k) ∧ v
    ((Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ)) k) = .y (c k) :=
    fun k => eq_x_y_of_gamma_ne_zero (huout k) (hvout k) (hγout k)
  exact ⟨π, (eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).1, fun k => (hout k).1⟩,
    (eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).2, fun k => (hout k).2⟩⟩

/-- In the proof of Lemma 9: the coefficient of the summand of `π` is 1. -/
private theorem prod_gamma_eq_one {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) (π : InnerStr m) :
    ∏ ℓ, coefficient (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ) (outStrOf Q hQ r c ℓ) = 1 := by
  have hone : ∀ ℓ,
      coefficient (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ) (outStrOf Q hQ r c ℓ) = 1 := by
    simp only [forall_iff_orderEmbOfFin_and_compl Q hQ, leftStrOf, rightStrOf, outStrOf,
      glue_orderEmbOfFin, glue_orderEmbOfFin_compl]
    exact ⟨fun _ => (coefficient_z0 _ _).trans (ite_eq_left ⟨_, _, rfl, rfl⟩),
      fun _ => (coefficient_x_y_z _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)⟩
  exact prod_eq_one fun ℓ _ => hone ℓ

/-- At the output string for a size-`m` set `Q` and indices `r`, `c`, the bilinear product of
the batch arrays equals `(X Q * Y Q) r c`. The matrices have arbitrary integer entries
(cf. [AlmanWilliams2026, Lemma 9]). -/
theorem bilinearProduct_arrays_eq_mul {L m : ℕ} (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) :
    bilinearProduct (arrayL m X) (arrayR m Y) (outStrOf Q hQ r c) = (X Q * Y Q) r c := by
  -- To show: `∑_{(u,v)} ∏_ℓ γ(u_ℓ, v_ℓ, w_ℓ) a[u] b[v] = ∑_π X_Q[r, π] Y_Q[π, c]`. The right-hand
  -- side is the part of the left-hand side over the pairs `(u, v)` that belong to some `π`.
  rw [tensor_expansion, Matrix.mul_apply, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun π => (leftStrOf Q hQ r π, rightStrOf Q hQ π c)) ?_ _ _ ?_ ?_
  · -- There is one such summand for each of the D strings π.
    exact fun π π' h => (leftStrOf_inj.mp (congrArg Prod.fst h)).2
  · -- Every other summand is zero.  a[u] b[v] ≠ 0 requires the inner sets of u and v to have
    -- exactly m elements.
    rintro ⟨u, v⟩ hnot
    by_contra hne
    obtain ⟨⟨hγ, ha⟩, hb⟩ : ((∏ ℓ, coefficient (u ℓ) (v ℓ) (outStrOf Q hQ r c ℓ)) ≠ 0
        ∧ arrayL m X u ≠ 0) ∧ arrayR m Y v ≠ 0 := by
      simpa only [mul_ne_zero_iff] using hne
    obtain ⟨π, rfl, rfl⟩ := exists_of_summand_ne_zero Q hQ r c
      (fun ℓ => prod_ne_zero_iff.mp hγ ℓ (mem_univ ℓ))
      (by_contra fun h => ha (dite_eq_right h)) (by_contra fun h => hb (dite_eq_right h))
    exact hnot ⟨π, rfl⟩
  · -- The summand of `π` is `1 · X_Q[r, π] · Y_Q[π, c]`.
    intro π
    rw [prod_gamma_eq_one, one_mul, arrayL_leftStrOf, arrayR_rightStrOf]

/-- An output string with exactly `m` inner levels selects the product of the two matrices
indexed by its inner set, at its extracted row and column. This is an equality of integer
values for the arrays `arrayL m X` and `arrayR m Y` (cf. [AlmanWilliams2026, Lemma 9]). -/
theorem batch_product_spec {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Y : Finset (Fin L) →
  RightMat L m)
    (w : OutStr L) (h : (innerSetO w).card = m) :
    bilinearProduct (arrayL m X) (arrayR m Y) w
      = (X (innerSetO w) * Y (innerSetO w)) (rowO w h) (colO w h) := by
  -- `w` is the output string with the inner set, the row and the column of `w`.
  conv_lhs => rw [outStr_eq_outStrOf h rfl h]
  exact bilinearProduct_arrays_eq_mul X Y (innerSetO w) h (rowO w h) (colO w h)

/-- `Full.result` on the batch arrays agrees with the matrix product for every size-`m` set
`Q` and every row and column index. -/
theorem Full.arrays_eq_mul {L m : ℕ} (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) :
    Full.result L (arrayL m X) (arrayR m Y) (outStrOf Q hQ r c) = (X Q * Y Q) r c := by
  rw [Full.result_eq_bilinearProduct]
  exact bilinearProduct_arrays_eq_mul X Y Q hQ r c

end Cslib.Algorithms.MatrixMultiplication.Schonhage

end

@[expose] public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Tiling layout data -/

/-- The natural square root of the number `K L m` of size-`m` level sets. -/
def K0 (L m : ℕ) : ℕ := Nat.sqrt (K L m)

/-- `N₀ = 3^{L-m}` is positive. -/
theorem N0_pos (L m : ℕ) : 0 < N0 L m := Nat.pow_pos (by decide)

/-- `K₀ = ⌊√binom(L, m)⌋` is positive when `m ≤ L`. -/
theorem K0_pos {L m : ℕ} (h : m ≤ L) : 0 < K0 L m := Nat.sqrt_pos.mpr (Nat.choose_pos h)

/-- Indexing data for the block decomposition, under `m ≤ L`.

The three equivalences identify block rows, block columns and the thin dimension with
their string indices. The injective `table` assigns a size-`m` subset of `Fin L` to each
pair of block indices in a tile. All tiles use this same table. The structure contains no
matrix values or solver certificate; the correctness results hold for any such indexing
choices. -/
structure Layout (L m : ℕ) where
  hmL : m ≤ L
  /-- Index a block's rows by outer strings. -/
  rowIdx : Fin (N0 L m) ≃ OuterStr L m
  /-- Index a block's columns by outer strings. -/
  colIdx : Fin (N0 L m) ≃ OuterStr L m
  /-- Index the thin matrix dimension by strings of inner index pairs. -/
  innerIdx : Fin (D m) ≃ InnerStr m
  /-- Assign a distinct size-`m` level set to each block product in a tile. -/
  table : Fin (K0 L m) × Fin (K0 L m) → Finset (Fin L)
  table_card : ∀ gh, (table gh).card = m
  table_injective : Function.Injective table

/-- The common band dimension `K0 L m * N0 L m`: each band contains `K0 L m` consecutive
blocks of size `N0 L m`. -/
def bandSize (L m : ℕ) : ℕ := K0 L m * N0 L m

/-- The quotient `(N + bandSize L m - 1) / bandSize L m`. When `m ≤ L`, the band size is
positive and this is the number of bands needed to cover `N` positions, including `N = 0`. -/
def numBands (L m N : ℕ) : ℕ := (N + bandSize L m - 1) / bandSize L m

/-- The dimension covered by `numBands L m N` complete bands. -/
def padN (L m N : ℕ) : ℕ := numBands L m N * bandSize L m

/-- Extend `X` to natural-number row indices by returning zero at indices `I ≥ N`. -/
def padRows {N D' : ℕ} (X : Matrix (Fin N) (Fin D') ℤ) (I : ℕ) (k : Fin D') : ℤ :=
  if h : I < N then X ⟨I, h⟩ k else 0

/-- Extend `Y` to natural-number column indices by returning zero at indices `J ≥ N`. -/
def padCols {N D' : ℕ} (Y : Matrix (Fin D') (Fin N) ℤ) (k : Fin D') (J : ℕ) : ℤ :=
  if h : J < N then Y k ⟨J, h⟩ else 0

/-- Extract the `N0 L m` rows starting at `B * N0 L m` from `padRows X`, using `lay.rowIdx`
and `lay.innerIdx` to index the resulting integer matrix by strings. -/
def rowBlock {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (B : ℕ) :
    LeftMat L m :=
  fun r π => padRows X (B * N0 L m + lay.rowIdx.symm r) (lay.innerIdx.symm π)

/-- Extract the `N0 L m` columns starting at `B * N0 L m` from `padCols Y`, using
`lay.innerIdx` and `lay.colIdx` to index the resulting integer matrix by strings. -/
def colBlock {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (B : ℕ) :
    RightMat L m :=
  fun π c => padCols Y (lay.innerIdx.symm π) (B * N0 L m + lay.colIdx.symm c)

/-- For a table entry `Q = lay.table (g, h)`, select row block `β * K0 L m + g` of `X`; return
the zero matrix for sets outside the table's image. Injectivity of the table ensures that
the defining sum selects at most one matrix. -/
def bandFamilyL {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) :
    Finset (Fin L) → LeftMat L m :=
  fun Q => ∑ gh, if lay.table gh = Q then rowBlock lay X (β * K0 L m + gh.1) else 0

/-- For a table entry `Q = lay.table (g, h)`, select column block `β * K0 L m + h` of `Y`;
return the zero matrix for sets outside the table's image. -/
def bandFamilyR {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) :
    Finset (Fin L) → RightMat L m :=
  fun Q => ∑ gh, if lay.table gh = Q then colBlock lay Y (β * K0 L m + gh.2) else 0

/-- The left batch array formed from the block family for row band `β`. -/
def bandArrayL {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) :
    LeftStr L → ℤ :=
  arrayL m (bandFamilyL lay X β)

/-- The right batch array formed from the block family for column band `β`. -/
def bandArrayR {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) :
    RightStr L → ℤ :=
  arrayR m (bandFamilyR lay Y β)

/-- The band that contains row (or column) `I`. -/
def bandOf (L m I : ℕ) : ℕ := I / bandSize L m

/-- The position, within its band, of the block that contains row (or column) `I`. -/
def blockOf {L m : ℕ} (lay : Layout L m) (I : ℕ) : Fin (K0 L m) :=
  ⟨I / N0 L m % K0 L m, Nat.mod_lt _ (K0_pos lay.hmL)⟩

/-- The position of row (or column) `I` within its block. -/
def offsetOf (L m I : ℕ) : Fin (N0 L m) := ⟨I % N0 L m, Nat.mod_lt _ (N0_pos L m)⟩

/-- Encode the within-tile position `(I, J)` as an output string. Its inner set comes from the
table at the two block indices, and its outer indices come from the two offsets within
those blocks. The tile itself is identified separately by `(bandOf L m I, bandOf L m J)`. -/
def outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) : OutStr L :=
  outStrOf (lay.table (blockOf lay I, blockOf lay J)) (lay.table_card _)
    (lay.rowIdx (offsetOf L m I)) (lay.colIdx (offsetOf L m J))

/-- Output strings for the positions of `W` whose row band is `β` and column band is `β'`.
This is the image of the filtered position set under `outStrOfPos lay`. -/
def wantedStrings {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N)) (β β' : ℕ) :
    Finset (OutStr L) :=
  (W.filter fun IJ => bandOf L m IJ.1 = β ∧ bandOf L m IJ.2 = β').image
    fun IJ => outStrOfPos lay IJ.1 IJ.2

/-- All the tiles: pairs of a row band and a column band. -/
def tiles (L m N : ℕ) : Finset (ℕ × ℕ) := range (numBands L m N) ×ˢ range (numBands L m N)

end Cslib.Algorithms.MatrixMultiplication.Schonhage
