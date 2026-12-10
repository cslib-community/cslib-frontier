/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Exact unbalanced covering-code schemes (Theorem 1) and general radius-`r` covers

`PIR.CoveringCode` formalizes [Chor, Goldreich, Kushilevitz and Sudan, Section
3.3][ChorGoldreichKushilevitzSudan1998] in the uniform `PIR.Scheme` model, where every server sends
answers of the same fixed bit length. Because non-perfect covering codes assign unequal numbers of
non-codewords to different servers, `PIR.CoveringCode` proves Theorem 1's exact bit count
`k + (2 ^ d + (d - 1) · k) · ℓ` only for *balanced* covers (`k · (m + 1) = 2 ^ d`, which forces `k`
to divide `2 ^ d`, excluding for example Figure 1's optimal `d = 5, k = 7` and `d = 6, k = 12`
codes) and covers only radius `1`.

This module completes both directions of Section 3.3 (pp. 8–10):

* **Multi-coordinate subcube emulation and slice decomposition (`PIR.diffCoords`,
  `PIR.emulateCubeQuery`, `PIR.query_cube_eq_emulateCubeQuery`, `PIR.sliceCubeQuery`,
  `PIR.answer_cube_eq_sum_sliceCubeQuery`).** Generalizing `PIR.query_update_cube` from Hamming
  distance `1` to arbitrary distance: for any two words `σ, w : D → Bool`, the subcube query of `w`
  in `PIR.cube D ι` agrees with `q σ` outside `diffCoords σ w = {l | σ l ≠ w l}` and adds `e_{i l}`
  at each `l ∈ diffCoords σ w`. Moreover, whenever two subcube queries `a, a'` agree outside a
  coordinate subset `T ⊆ D`, `(cube D ι).answer σ x a'` is a linear combination over `Bool` of the
  `|ι| ^ |T|` slice parities `(cube D ι).answer σ x (sliceCubeQuery a T δ)` fixing each `l ∈ T` to
  the singleton `{δ l}`.
* **Full CGKS Theorem 1 via per-server answer widths (`PIR.ExactRadiusOneCover`,
  `PIR.hasIndexedScheme_of_hammingDist`).** Following Footnote 1 of Section 3.3 (p. 9), an
  `ExactRadiusOneCover S D` partitions `D → Bool` across `k = |S|` distinct codewords `code s` so
  every word `w` is assigned to a server within Hamming distance `1` and each codeword is assigned
  to itself (`ExactRadiusOneCover.ofHammingDist` builds one canonically from any injective
  radius-`1` covering code). Server `s` replies with `1` bit for `code s` and `ℓ` bits for each of
  its `m_s = |AssignedNeighbour K s|` assigned non-codewords (`PIR.IndexedScheme`). Because
  `k + ∑ s, m_s = 2 ^ d` (`card_add_sum_card_assignedNeighbour`), total communication is
  `k + (2 ^ d + (d - 1) · k) · ℓ` for *every* injective `k`-word radius-`1` covering code on `d ≥ 1`
  coordinates (`hasIndexedScheme_of_hammingDist`). Instantiated on the explicit `7`-word radius-`1`
  covering code of `Fin 5 → Bool` (`sevenWordCode`, `K(5, 1) = 7` in Figure 1, p. 10), this yields a
  `7`-server scheme communicating `60 · ℓ + 7` bits for `n ≤ ℓ ^ 5`
  (`hasIndexedScheme_seven_of_le_pow_five`), whereas `7 ∤ 32` rules out any balanced uniform cover.
* **General radius-`r` and literal radius-`2` covering-code schemes (`PIR.RadiusSliceQuery`,
  `PIR.radiusCoverScheme`, `PIR.hasScheme_of_hammingDist_le`, `PIR.hasScheme_of_hammingDist_two`).**
  For any radius-`r` covering code of `D → Bool` with `r ≤ d = |D|`, each server replies only with
  the exact-size-`r` slice parities over `RadiusSliceQuery D r ι` (`C(d, r) · ℓ ^ r` bits). Because
  every disagreement set of size `≤ r` embeds into an `r`-element subset `T ⊆ D`, the user
  reconstructs every distance-`≤ r` emulated subcube answer—including distance-`0` and lower-radius
  words—from those slices via `answer_cube_eq_sum_sliceCubeQuery`, yielding a uniform `PIR.Scheme`
  communicating `k · (d · ℓ + C(d, r) · ℓ ^ r)` bits (`hasScheme_of_hammingDist_le`). At `r = 2`
  this gives CGKS Section 3.3 p. 10's literal bound `k · d · ℓ + k · C(d, 2) · ℓ²` for every
  `0 < d` (`hasScheme_of_hammingDist_two`, handling `d = 1` via full-database download, with no
  lower-order distance-`0`/`1` answer terms). Instantiated on `{00000, 11111}` (`repetitionFive`),
  this gives a `2`-server radius-`2` scheme on `n ≤ ℓ ^ 5` with `20 ℓ² + 10 ℓ` bits
  (`hasScheme_two_radius_two_of_le_pow_five`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.diffCoords`, `Cslib.Crypto.Protocols.PIR.emulateCubeQuery`,
  `Cslib.Crypto.Protocols.PIR.sliceCubeQuery`: disagreement coordinates, multi-coordinate query
  emulation, and fixed-coordinate slice queries on `PIR.cube`.
* `Cslib.Crypto.Protocols.PIR.ExactRadiusOneCover`: exact partitions of `D → Bool` into subsets of
  radius-`1` balls around `k` distinct codewords (CGKS Section 3.3, Footnote 1).
* `Cslib.Crypto.Protocols.PIR.ExactRadiusOneCover.indexedScheme`: per-server covering-code scheme.
* `Cslib.Crypto.Protocols.PIR.sevenWordCode`: explicit `7`-word radius-`1` covering code of
  `Fin 5 → Bool` (CGKS Figure 1).
* `Cslib.Crypto.Protocols.PIR.RadiusSliceQuery`, `Cslib.Crypto.Protocols.PIR.radiusCoverScheme`:
  exact-radius slice covering-code PIR scheme.
* `Cslib.Crypto.Protocols.PIR.repetitionFive`: the `2`-word radius-`2` covering code
  `{00000, 11111}` of `Fin 5 → Bool`.

## Main results

* `Cslib.Crypto.Protocols.PIR.query_cube_eq_emulateCubeQuery`,
  `Cslib.Crypto.Protocols.PIR.answer_cube_eq_sum_sliceCubeQuery`: multi-coordinate emulation and
  slice decomposition identities.
* `Cslib.Crypto.Protocols.PIR.ExactRadiusOneCover.indexedCommunication_indexedScheme_eq`,
  `Cslib.Crypto.Protocols.PIR.hasIndexedScheme_of_hammingDist`: full CGKS Theorem 1 for arbitrary
  injective radius-`1` covering codes.
* `Cslib.Crypto.Protocols.PIR.hasIndexedScheme_seven_of_le_pow_five`: `7`-server `60 ℓ + 7`-bit PIR
  for `n ≤ ℓ ^ 5` (CGKS Figure 1, `d = 5`).
* `Cslib.Crypto.Protocols.PIR.hasScheme_of_hammingDist_le`,
  `Cslib.Crypto.Protocols.PIR.hasScheme_of_hammingDist_two`: general radius-`r` (`r ≤ |D|`) and
  literal CGKS p. 10 radius-`2` (`0 < |D|`) covering-code PIR bounds.
* `Cslib.Crypto.Protocols.PIR.hasScheme_two_radius_two_of_le_pow_five`: `2`-server `20 ℓ² + 10 ℓ`
  radius-`2` PIR on `Fin 5 → Bool`.

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private information
  retrieval*][ChorGoldreichKushilevitzSudan1998], Section 3.3 (Theorem 1, Footnote 1, Figure 1, and
  pp. 8–10); numbering of the authors' journal version of April 21, 1998
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Probability

/-! ### Multi-coordinate subcube emulation -/

section EmulateCube

variable {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq ι]

/-- Coordinates at which `σ` and `w` disagree; its cardinality is definitionally `hammingDist σ w`.
-/
@[expose] def diffCoords (σ w : D → Bool) : Finset D :=
  Finset.univ.filter fun l => σ l ≠ w l

@[simp] theorem card_diffCoords (σ w : D → Bool) :
    (diffCoords σ w).card = hammingDist σ w :=
  rfl

@[simp] theorem mem_diffCoords {σ w : D → Bool} {l : D} :
    l ∈ diffCoords σ w ↔ σ l ≠ w l :=
  Finset.mem_filter_univ l

/-- Emulate a subcube query at disagreement set `T : Finset D` by flipping coordinate `δ ⟨l, hl⟩` in
`a l` for every `l ∈ T` and leaving `a l` unchanged outside `T`. -/
@[expose] def emulateCubeQuery [DecidableEq D] (a : D → ι → Bool) (T : Finset D) (δ : T → ι)
    (l : D) : ι → Bool :=
  if h : l ∈ T then a l + Pi.single (δ ⟨l, h⟩) true else a l

omit [Fintype D] [Fintype ι] in
@[simp] theorem emulateCubeQuery_of_mem [DecidableEq D] (a : D → ι → Bool) (T : Finset D)
    (δ : T → ι) {l : D} (hl : l ∈ T) :
    emulateCubeQuery a T δ l = a l + Pi.single (δ ⟨l, hl⟩) true :=
  dite_eq_left hl

omit [Fintype D] [Fintype ι] in
@[simp] theorem emulateCubeQuery_of_notMem [DecidableEq D] (a : D → ι → Bool) (T : Finset D)
    (δ : T → ι) {l : D} (hl : l ∉ T) :
    emulateCubeQuery a T δ l = a l :=
  dite_eq_right hl

/-- Multi-coordinate generalization of `PIR.query_update_cube`: for any draw `(r, q)` of
`PIR.cube D ι` on target `i` and any two words `σ, w : D → Bool`, the query `q w` is obtained from
`q σ` by flipping `(i l)` on `diffCoords σ w`. -/
theorem query_cube_eq_emulateCubeQuery [DecidableEq D] {i : D → ι} {r : Unit}
    {q : (D → Bool) → D → ι → Bool}
    (hrq : (r, q) ∈ (ProbComp.eval ((cube D ι).query i)).support) (σ w : D → Bool) :
    q w = emulateCubeQuery (q σ) (diffCoords σ w) (fun l => i l.val) := by
  suffices ∀ (T : Finset D) (σ : D → Bool), diffCoords σ w = T →
      q w = emulateCubeQuery (q σ) T (fun l => i l.val) from this _ σ rfl
  intro T
  induction T using Finset.induction with
  | empty =>
    intro σ hT
    obtain rfl : σ = w := funext fun l => by_contra fun hne =>
      Finset.notMem_empty l (hT ▸ mem_diffCoords.mpr hne)
    funext l
    simp [emulateCubeQuery]
  | @insert l₀ T' hl₀ ih =>
    intro σ hT
    have hne₀ : σ l₀ ≠ w l₀ := mem_diffCoords.mp (hT ▸ Finset.mem_insert_self l₀ T')
    have hσ' : diffCoords (Function.update σ l₀ (!σ l₀)) w = T' := by
      ext l
      rcases eq_or_ne l l₀ with rfl | hll₀
      · simp [Bool.eq_not_of_ne hne₀.symm, hl₀]
      · simpa [hll₀] using mem_diffCoords.symm.trans (Finset.ext_iff.mp hT l)
    rw [ih _ hσ', query_update_cube hrq σ l₀]
    funext l
    rcases eq_or_ne l l₀ with rfl | hll₀ <;> simp [emulateCubeQuery, *]

/-- Slice query on coordinate subset `T ⊆ D`: fix each `l ∈ T` to the singleton `{δ ⟨l, h⟩}` and
keep `a l` unchanged outside `T`. -/
@[expose] def sliceCubeQuery [DecidableEq D] (a : D → ι → Bool) (T : Finset D) (δ : T → ι)
    (l : D) : ι → Bool :=
  if h : l ∈ T then Pi.single (δ ⟨l, h⟩) true else a l

omit [Fintype D] [Fintype ι] in
@[simp] theorem sliceCubeQuery_of_mem [DecidableEq D] (a : D → ι → Bool) (T : Finset D)
    (δ : T → ι) {l : D} (hl : l ∈ T) :
    sliceCubeQuery a T δ l = Pi.single (δ ⟨l, hl⟩) true :=
  dite_eq_left hl

omit [Fintype D] [Fintype ι] in
@[simp] theorem sliceCubeQuery_of_notMem [DecidableEq D] (a : D → ι → Bool) (T : Finset D)
    (δ : T → ι) {l : D} (hl : l ∉ T) :
    sliceCubeQuery a T δ l = a l :=
  dite_eq_right hl

/-- **Slice decomposition of subcube answers**: whenever two subcube queries `a, a' : D → ι → Bool`
agree outside `T : Finset D`, `(cube D ι).answer σ x a'` equals the XOR of the `|ι| ^ |T|` slice
parities `(cube D ι).answer σ x (sliceCubeQuery a T δ)` weighted by `∏ l : T, a' l.val (δ l)`.
Thus sending exact-size-`r` coordinate slices of `a` determines every subcube answer whose
disagreement set lies inside some `r`-element subset of `D`. -/
theorem answer_cube_eq_sum_sliceCubeQuery [DecidableEq D] (σ : D → Bool) (x : (D → ι) → Bool)
    {a a' : D → ι → Bool} {T : Finset D} (hagree : ∀ l ∉ T, a' l = a l) :
    (cube D ι).answer σ x a' =
      ∑ δ : T → ι, (∏ l : T, a' l.val (δ l)) *
        (cube D ι).answer σ x (sliceCubeQuery a T δ) := by
  simp only [answer_cube, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm (δ : T → ι) :
      (∏ l : T, a' l.val (δ l)) * (x j * ∏ l : D, sliceCubeQuery a T δ l (j l)) =
        x j * ((∏ l : T, a' l.val (δ l)) * (∏ l : D, sliceCubeQuery a T δ l (j l))) := by
    ring
  simp only [hterm, ← Finset.mul_sum]
  congr 1
  have hsingle (δ : T → ι) :
      (∏ l : T, (Pi.single (δ l) true : ι → Bool) (j l.val)) =
        if δ = (fun l : T => j l.val) then 1 else 0 := by
    split_ifs with h
    · subst h
      exact Finset.prod_eq_one fun l _ => Pi.single_eq_same _ _
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ l) (Pi.single_eq_of_ne (Ne.symm hl) _)
  have hprod (δ : T → ι) :
      ∏ l : D, sliceCubeQuery a T δ l (j l) =
        (if δ = (fun l : T => j l.val) then 1 else 0) *
          ∏ l ∈ Tᶜ, a' l (j l) := by
    rw [← Finset.prod_mul_prod_compl T (fun l => sliceCubeQuery a T δ l (j l)),
      ← Finset.prod_coe_sort T (fun l => sliceCubeQuery a T δ l (j l)), ← hsingle δ]
    congr 1
    · exact Finset.prod_congr rfl fun l _ => by rw [sliceCubeQuery_of_mem _ _ _ l.property]
    · exact Finset.prod_congr rfl fun l hl => by
        have hnot : l ∉ T := Finset.mem_compl.mp hl
        rw [sliceCubeQuery_of_notMem _ _ _ hnot, hagree l hnot]
  simp_rw [hprod, ← mul_assoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.prod_coe_sort T (fun l => a' l (j l)), Finset.prod_mul_prod_compl]

end EmulateCube

/-- Embed `Fin n` into the `|D|`-dimensional cube `D → Fin ℓ` whenever `n ≤ ℓ ^ |D|`. -/
private noncomputable def cubeIndexEmb (D : Type) [Fintype D] {n ℓ : ℕ}
    (h : n ≤ ℓ ^ Fintype.card D) : Fin n ↪ (D → Fin ℓ) :=
  letI := Classical.decEq D
  have hcard : Fintype.card (D → Fin ℓ) = ℓ ^ Fintype.card D := by
    rw [Fintype.card_fun, Fintype.card_fin]
  (Fin.castLEEmb (h.trans_eq hcard.symm)).trans (Fintype.equivFin (D → Fin ℓ)).symm.toEmbedding

/-! ### Exact partitions of radius-`1` covers and full CGKS Theorem 1 -/

/-- An exact partition of the cube `D → Bool` into subsets of radius-`1` balls around `|S|` distinct
codewords [CGKS, Section 3.3, Footnote 1, p. 9][ChorGoldreichKushilevitzSudan1998]: each word `w` is
assigned to a server `assign w` within Hamming distance `1`, and each codeword `code s` is assigned
to `s` itself (which forces `code` to be injective). -/
structure ExactRadiusOneCover (S D : Type) [Fintype D] where
  /-- The distinct codeword held by each server. -/
  code : S → D → Bool
  /-- Assignment of every cube word to the server whose ball covers it. -/
  assign : (D → Bool) → S
  /-- Each codeword is covered by its own server (`c_s ∈ S(c_s)`). -/
  assign_code : ∀ s, assign (code s) = s
  /-- Every word lies within Hamming distance `1` of its assigned server's codeword. -/
  hammingDist_assign_le_one : ∀ w, hammingDist (code (assign w)) w ≤ 1

namespace ExactRadiusOneCover

variable {S D : Type} [Fintype D]

/-- Different servers in an `ExactRadiusOneCover` hold distinct codewords. -/
theorem code_injective (K : ExactRadiusOneCover S D) : Function.Injective K.code :=
  Function.LeftInverse.injective K.assign_code

/-- Build an `ExactRadiusOneCover` canonically from any injective radius-`1` covering code
`code : S → D → Bool`: each codeword `code s` is assigned to `s`, and each non-codeword is assigned
to a covering codeword within Hamming distance `1`. -/
noncomputable def ofHammingDist (code : S → D → Bool) (hinj : Function.Injective code)
    (hc : ∀ w, ∃ s, hammingDist (code s) w ≤ 1) : ExactRadiusOneCover S D where
  code := code
  assign := Function.extend code id fun w => (hc w).choose
  assign_code s := hinj.extend_apply id _ s
  hammingDist_assign_le_one w := by
    by_cases hex : ∃ s, code s = w
    · obtain ⟨s, rfl⟩ := hex
      rw [hinj.extend_apply, id, hammingDist_self]
      exact Nat.zero_le 1
    · rw [Function.extend_apply' _ _ _ hex]
      exact (hc w).choose_spec

@[simp] theorem code_ofHammingDist (code : S → D → Bool) (hinj : Function.Injective code)
    (hc : ∀ w, ∃ s, hammingDist (code s) w ≤ 1) :
    (ofHammingDist code hinj hc).code = code := by
  rfl

section Partition

variable (K : ExactRadiusOneCover S D)

/-- Non-codeword cube vertices assigned to server `s` in the exact cover `K`. -/
abbrev AssignedNeighbour (s : S) : Type :=
  {w : D → Bool // K.assign w = s ∧ w ≠ K.code s}

/-- The `|S|` codewords together with all `AssignedNeighbour K s` partition `D → Bool`. -/
noncomputable def partitionEquiv : S ⊕ (Σ s, K.AssignedNeighbour s) ≃ (D → Bool) where
  toFun
    | Sum.inl s => K.code s
    | Sum.inr ⟨_, w⟩ => w.val
  invFun w :=
    if h : w = K.code (K.assign w) then Sum.inl (K.assign w)
    else Sum.inr ⟨K.assign w, ⟨w, rfl, h⟩⟩
  left_inv
    | Sum.inl s => by
      dsimp only
      split_ifs with h
      · exact congrArg Sum.inl (K.assign_code s)
      · exact False.elim (h (congrArg K.code (K.assign_code s)).symm)
    | Sum.inr ⟨s, ⟨w, hassign, hne⟩⟩ => by
      subst hassign
      dsimp only
      split_ifs with h
      · exact False.elim (hne h)
      · rfl
  right_inv w := by
    dsimp only
    split_ifs with h
    · exact h.symm
    · rfl

theorem card_add_sum_card_assignedNeighbour (K : ExactRadiusOneCover S D) [DecidableEq D]
    [Fintype S] [DecidableEq S] :
    Fintype.card S + ∑ s : S, Fintype.card (K.AssignedNeighbour s) = 2 ^ Fintype.card D := by
  classical
  have h := Fintype.card_congr K.partitionEquiv
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool] at h
  convert h using 2

theorem card_le_two_pow (K : ExactRadiusOneCover S D) [Fintype S] :
    Fintype.card S ≤ 2 ^ Fintype.card D := by
  classical
  have h := K.card_add_sum_card_assignedNeighbour
  omega

theorem sum_card_assignedNeighbour (K : ExactRadiusOneCover S D) [DecidableEq D] [Fintype S]
    [DecidableEq S] :
    ∑ s : S, Fintype.card (K.AssignedNeighbour s) = 2 ^ Fintype.card D - Fintype.card S := by
  have h := K.card_add_sum_card_assignedNeighbour
  omega

end Partition

section Scheme

variable (K : ExactRadiusOneCover S D) [DecidableEq D]
  (ι : Type) [Fintype ι] [DecidableEq ι]

/-- **Per-server covering-code PIR scheme**
[CGKS, Section 3.3, Theorem 1 and Footnote 1][ChorGoldreichKushilevitzSudan1998]: server `s`
receives the subcube query for `K.code s`, replies with `1` bit for `K.code s` itself and `|ι|` bits
for each assigned non-codeword `w : K.AssignedNeighbour s`, and the user sums the `2 ^ |D|`
recovered subcube parities. -/
noncomputable def indexedScheme :
    IndexedScheme (D → ι) S Unit (fun _ => D → ι → Bool)
      (fun s => Bool × (K.AssignedNeighbour s → ι → Bool)) where
  query i := (fun rq => (rq.1, fun s => rq.2 (K.code s))) <$> (cube D ι).query i
  answer s x a :=
    ((cube D ι).answer (K.code s) x a, fun w k =>
      (cube D ι).answer (K.code s) x (emulateCubeQuery a (diffCoords (K.code s) w.val) fun _ => k))
  reconstruct i _ a :=
    ∑ w : D → Bool,
      let s := K.assign w
      if h : w = K.code s then (a s).1
      else (a s).2 ⟨w, rfl, h⟩ (i (Classical.choose (Function.ne_iff.mp (Ne.symm h))))

variable {K ι}

theorem eval_serverQuery_indexedScheme (s : S) (i : D → ι) :
    ProbComp.eval ((K.indexedScheme ι).serverQuery s i) =
      ProbComp.eval ((cube D ι).serverQuery (K.code s) i) := by
  rw [IndexedScheme.eval_serverQuery, IndexedScheme.eval_serverQuery, indexedScheme,
    ProbComp.eval_map,
    PMF.map_comp]
  rfl

/-- `K.indexedScheme ι` is perfectly private, inheriting uniform subcube queries from `PIR.cube`. -/
theorem isPrivate_indexedScheme : (K.indexedScheme ι).IsPrivate :=
  (K.indexedScheme ι).isPrivate_iff.mpr fun s i i' => by
    rw [eval_serverQuery_indexedScheme, eval_serverQuery_indexedScheme,
      isPrivate_cube.eval_serverQuery_eq (K.code s) i i']

/-- `K.indexedScheme ι` is perfectly correct: every word `w : D → Bool` is either `K.code s` or
differs from `K.code s` at a single coordinate `l₀`, so `(a s)` supplies its exact `PIR.cube`
answer. -/
theorem isCorrect_indexedScheme : (K.indexedScheme ι).IsCorrect := by
  rw [IndexedScheme.isCorrect_iff]
  rintro x i r q hrq
  simp only [indexedScheme, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hrq
  obtain ⟨⟨r₀, q₀⟩, h₀, -, rfl⟩ := hrq
  refine Eq.trans ?_ (isCorrect_cube.reconstruct_eq x i h₀)
  rw [reconstruct_cube]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [indexedScheme]
  split_ifs with hw
  · rw [← hw]
  · have hl₀ : K.code (K.assign w) (Classical.choose (Function.ne_iff.mp (Ne.symm hw))) ≠ w _ :=
      Classical.choose_spec (Function.ne_iff.mp (Ne.symm hw))
    have hfun : (fun _ : diffCoords (K.code (K.assign w)) w =>
        i (Classical.choose (Function.ne_iff.mp (Ne.symm hw)))) = fun l => i l.val :=
      funext fun l => congrArg i (Finset.card_le_one.mp (K.hammingDist_assign_le_one w) _
        (mem_diffCoords.mpr hl₀) l.val l.property)
    rw [hfun, ← query_cube_eq_emulateCubeQuery h₀ (K.code (K.assign w)) w, answer_cube, answer_cube]

/-- Raw exact communication count of `K.indexedScheme ι` (valid even when `D` is empty): `|S|`
queries of `|D| · |ι|` bits, `|S|` codeword bits, and `(2 ^ |D| - |S|) · |ι|` non-codeword bits. -/
theorem indexedCommunication_indexedScheme (K : ExactRadiusOneCover S D) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Fintype S] [DecidableEq S] :
    indexedCommunication S (fun _ => D → ι → Bool)
      (fun s => Bool × (K.AssignedNeighbour s → ι → Bool)) =
      Fintype.card S * Fintype.card D * Fintype.card ι + Fintype.card S +
        (2 ^ Fintype.card D - Fintype.card S) * Fintype.card ι := by
  rw [indexedCommunication_of_card_answer S (fun _ => D → ι → Bool)
      (fun s => Bool × (K.AssignedNeighbour s → ι → Bool))
      (aBits := fun s => 1 + Fintype.card (K.AssignedNeighbour s) * Fintype.card ι) (fun s => by
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ← pow_mul, pow_add,
          pow_one, Nat.mul_comm (Fintype.card ι)])]
  simp only [Fintype.card_fun, Fintype.card_bool, ← pow_mul, Nat.mul_comm (Fintype.card ι),
    Nat.clog_pow 2 _ (by norm_num)]
  trans Fintype.card S * (Fintype.card D * Fintype.card ι + 1) +
      (∑ s : S, Fintype.card (K.AssignedNeighbour s)) * Fintype.card ι
  · sum_ring [Finset.card_univ]
  · rw [K.sum_card_assignedNeighbour]
    ring

/-- **Theorem 1's exact communication count for arbitrary radius-`1` covers**
[CGKS, Section 3.3, Theorem 1, p. 9][ChorGoldreichKushilevitzSudan1998]: on any nonempty coordinate
set (`0 < |D|`), `K.indexedScheme ι` communicates `k + (2 ^ d + (d - 1) · k) · ℓ` bits, with no
balancedness assumption on `K`. -/
theorem indexedCommunication_indexedScheme_eq (K : ExactRadiusOneCover S D) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Fintype S] [DecidableEq S] (hD : 0 < Fintype.card D) :
    indexedCommunication S (fun _ => D → ι → Bool)
      (fun s => Bool × (K.AssignedNeighbour s → ι → Bool)) =
      Fintype.card S +
        (2 ^ Fintype.card D + (Fintype.card D - 1) * Fintype.card S) * Fintype.card ι := by
  rw [K.indexedCommunication_indexedScheme ι]
  have hle := K.card_le_two_pow
  calc Fintype.card S * Fintype.card D * Fintype.card ι + Fintype.card S +
        (2 ^ Fintype.card D - Fintype.card S) * Fintype.card ι
      = Fintype.card S * (Fintype.card D - 1 + 1) * Fintype.card ι + Fintype.card S +
          (2 ^ Fintype.card D - Fintype.card S) * Fintype.card ι := by
        rw [Nat.sub_add_cancel hD]
    _ = Fintype.card S + (Fintype.card S + (2 ^ Fintype.card D - Fintype.card S) +
          (Fintype.card D - 1) * Fintype.card S) * Fintype.card ι := by ring
    _ = _ := by rw [Nat.add_sub_of_le hle]

omit [DecidableEq D] in
/-- Any `ExactRadiusOneCover` on `d ≥ 1` coordinates yields a `k`-server `IndexedScheme` for
`n ≤ ℓ ^ d` communicating `k + (2 ^ d + (d - 1) · k) · ℓ` bits. -/
theorem hasIndexedScheme (K : ExactRadiusOneCover S D) [Fintype S] (hD : 0 < Fintype.card D)
    {n ℓ : ℕ} (h : n ≤ ℓ ^ Fintype.card D) :
    HasIndexedScheme (Fin n) (Fintype.card S)
      (Fintype.card S + (2 ^ Fintype.card D + (Fintype.card D - 1) * Fintype.card S) * ℓ) := by
  classical
  have hP := (K.isCorrect_indexedScheme (ι := Fin ℓ)).comap (cubeIndexEmb D h) false
    |>.hasIndexedScheme ((K.isPrivate_indexedScheme (ι := Fin ℓ)).comap (cubeIndexEmb D h) false)
  rwa [K.indexedCommunication_indexedScheme_eq (Fin ℓ) hD, Fintype.card_fin] at hP

end Scheme

end ExactRadiusOneCover

/-- **CGKS Section 3.3, Theorem 1 (general unbalanced form)**
[CGKS, p. 9][ChorGoldreichKushilevitzSudan1998]: if `D → Bool` (`0 < |D|`) admits an injective
`k`-word radius-`1` covering code `c : S → D → Bool`, then every `n ≤ ℓ ^ |D|` has a perfectly
correct and perfectly private `k`-server `IndexedScheme` communicating
`k + (2 ^ d + (d - 1) · k) · ℓ` bits. -/
theorem hasIndexedScheme_of_hammingDist {S D : Type} [Fintype S] [Fintype D]
    (hD : 0 < Fintype.card D) {c : S → D → Bool} (hinj : Function.Injective c)
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ 1) {n ℓ : ℕ} (h : n ≤ ℓ ^ Fintype.card D) :
    HasIndexedScheme (Fin n) (Fintype.card S)
      (Fintype.card S + (2 ^ Fintype.card D + (Fintype.card D - 1) * Fintype.card S) * ℓ) :=
  (ExactRadiusOneCover.ofHammingDist c hinj hc).hasIndexedScheme hD h

/-! ### Explicit `7`-word unbalanced radius-`1` covering code of `Fin 5 → Bool` (CGKS Figure 1) -/

/-- Explicit `7`-word radius-`1` covering code of `{0, 1}^5` attaining optimal size `K(5, 1) = 7`
listed in [CGKS, Figure 1, p. 10][ChorGoldreichKushilevitzSudan1998]. Because `7 ∤ 2 ^ 5`, no
balanced `PIR.RadiusOneCover` exists for `(d, k) = (5, 7)`. -/
@[expose] def sevenWordCode : Fin 7 → Fin 5 → Bool
  | 0 => ![false, false, false, false, false]
  | 1 => ![false, false, false, false, true]
  | 2 => ![false, false, false, true, false]
  | 3 => ![false, true, true, true, true]
  | 4 => ![true, false, true, true, true]
  | 5 => ![true, true, false, true, true]
  | 6 => ![true, true, true, false, false]

theorem sevenWordCode_injective : Function.Injective sevenWordCode := by
  decide

theorem sevenWordCode_covers :
    ∀ w : Fin 5 → Bool, ∃ s : Fin 7, hammingDist (sevenWordCode s) w ≤ 1 := by
  decide

/-- **Seven servers with `60 · ℓ + 7` bits (`d = 5` row of CGKS Figure 1, p. 10)**
[CGKS, Section 3.3][ChorGoldreichKushilevitzSudan1998]: every `n ≤ ℓ ^ 5` has a perfectly correct
and perfectly private `7`-server `IndexedScheme` communicating `60 · ℓ + 7` bits (saving `10 · ℓ`
bits over the uniform `70 · ℓ + 7` bound of `PIR.RadiusOneCover.hasScheme_of_hammingDist`). -/
theorem hasIndexedScheme_seven_of_le_pow_five {n ℓ : ℕ} (h : n ≤ ℓ ^ 5) :
    HasIndexedScheme (Fin n) 7 (60 * ℓ + 7) := by
  have hP := hasIndexedScheme_of_hammingDist (S := Fin 7) (D := Fin 5)
    (by simp) sevenWordCode_injective sevenWordCode_covers (n := n) (ℓ := ℓ)
    (by simpa using h)
  simp only [Fintype.card_fin] at hP
  exact hP.mono (by omega)

/-! ### General radius-`r` and literal radius-`2` covering-code schemes -/

section RadiusCover

variable {S D : Type} [Fintype D] [DecidableEq D]

/-- Index of exact-radius-`r` slice parities: a coordinate subset `coords ⊆ D` of exact cardinality
`r` together with fixed coordinates `offsets : coords → ι`. -/
structure RadiusSliceQuery (D : Type) (r : ℕ) (ι : Type) where
  /-- Subset of `r` coordinates fixed to singletons in the slice parity. -/
  coords : Finset D
  /-- The slice fixes exactly `r` coordinates. -/
  card_coords : coords.card = r
  /-- Coordinate value fixed along each dimension in `coords`. -/
  offsets : coords → ι

/-- Equivalence between `RadiusSliceQuery D r ι` and the corresponding dependent pair. -/
@[expose] def RadiusSliceQuery.sigmaEquiv (D : Type) (r : ℕ) (ι : Type) :
    RadiusSliceQuery D r ι ≃ Σ T : {T : Finset D // T.card = r}, (T.val → ι) where
  toFun u := ⟨⟨u.coords, u.card_coords⟩, u.offsets⟩
  invFun := fun ⟨⟨T, hT⟩, δ⟩ => ⟨T, hT, δ⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

instance instDecidableEqRadiusSliceQuery (D : Type) [DecidableEq D] (r : ℕ) (ι : Type)
    [DecidableEq ι] : DecidableEq (RadiusSliceQuery D r ι) :=
  (RadiusSliceQuery.sigmaEquiv D r ι).decidableEq

instance instFintypeRadiusSliceQuery (D : Type) [Fintype D] [DecidableEq D] (r : ℕ)
    (ι : Type) [Fintype ι] : Fintype (RadiusSliceQuery D r ι) :=
  Fintype.ofEquiv _ (RadiusSliceQuery.sigmaEquiv D r ι).symm

/-- A server sending exact-size-`r` coordinate slices tabulates `C(|D|, r) · |ι| ^ r` single-bit
slice parities. -/
theorem card_radiusSliceQuery (D : Type) [Fintype D] [DecidableEq D] (r : ℕ) (ι : Type)
    [Fintype ι] :
    Fintype.card (RadiusSliceQuery D r ι) = (Fintype.card D).choose r * Fintype.card ι ^ r := by
  rw [Fintype.card_congr (RadiusSliceQuery.sigmaEquiv D r ι), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  calc ∑ T : {T : Finset D // T.card = r}, Fintype.card ι ^ T.val.card
      = ∑ _T : {T : Finset D // T.card = r}, Fintype.card ι ^ r :=
        Finset.sum_congr rfl fun T _ => by rw [T.property]
    _ = Fintype.card {T : Finset D // T.card = r} * Fintype.card ι ^ r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (Fintype.card D).choose r * Fintype.card ι ^ r := by
        congr 1
        have h : Fintype.card {T : Finset D // T.card = r} =
            ((Finset.univ : Finset D).powersetCard r).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun T =>
                ⟨T.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.property⟩⟩
              invFun := fun T => ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h, Finset.card_powersetCard, Finset.card_univ]

/-- **Exact-radius slice covering-code PIR scheme**
[CGKS, Section 3.3, pp. 9–10][ChorGoldreichKushilevitzSudan1998]: given a radius-`r` covering code
`c : S → D → Bool` with `r ≤ |D|`, server `s` receives the subcube query `q (c s)` and returns only
the exact-size-`r` slice parities (`RadiusSliceQuery D r ι → Bool`). Retaining `q (c ·)`, the user
embeds each disagreement set `diffCoords (c s) w` into an `r`-element subset `T ⊆ D` and
reconstructs `(cube D ι).answer w x (q w)` via `answer_cube_eq_sum_sliceCubeQuery`. -/
noncomputable def radiusCoverScheme (r : ℕ) (hr : r ≤ Fintype.card D) (c : S → D → Bool)
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ r) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Scheme (D → ι) S (S → D → ι → Bool) (D → ι → Bool) (RadiusSliceQuery D r ι → Bool) where
  query i := (fun rq => (fun s => rq.2 (c s), fun s => rq.2 (c s))) <$> (cube D ι).query i
  answer s x a u := (cube D ι).answer (c s) x (sliceCubeQuery a u.coords u.offsets)
  reconstruct i r_q a :=
    ∑ w : D → Bool,
      let s := Classical.choose (hc w)
      let hT := Finset.exists_subsuperset_card_eq (Finset.subset_univ (diffCoords (c s) w))
        (Classical.choose_spec (hc w)) (by simpa using hr)
      let T := hT.choose
      let hcard : T.card = r := hT.choose_spec.2.2
      let q' := emulateCubeQuery (r_q s) (diffCoords (c s) w) fun l => i l.val
      ∑ δ : T → ι, (∏ l : T, q' l.val (δ l)) * a s ⟨T, hcard, δ⟩

theorem eval_serverQuery_radiusCoverScheme (r : ℕ) (hr : r ≤ Fintype.card D) (c : S → D → Bool)
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ r) (ι : Type) [Fintype ι] [DecidableEq ι]
    (s : S) (i : D → ι) :
    ProbComp.eval ((radiusCoverScheme r hr c hc ι).serverQuery s i) =
      ProbComp.eval ((cube D ι).serverQuery (c s) i) := by
  rw [IndexedScheme.eval_serverQuery, IndexedScheme.eval_serverQuery, radiusCoverScheme,
    ProbComp.eval_map, PMF.map_comp]
  rfl

theorem isPrivate_radiusCoverScheme (r : ℕ) (hr : r ≤ Fintype.card D) (c : S → D → Bool)
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ r) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (radiusCoverScheme r hr c hc ι).IsPrivate :=
  (radiusCoverScheme r hr c hc ι).isPrivate_iff.mpr fun s i i' => by
    rw [eval_serverQuery_radiusCoverScheme, eval_serverQuery_radiusCoverScheme,
      isPrivate_cube.eval_serverQuery_eq (c s) i i']

theorem isCorrect_radiusCoverScheme (r : ℕ) (hr : r ≤ Fintype.card D) (c : S → D → Bool)
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ r) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (radiusCoverScheme r hr c hc ι).IsCorrect := by
  rw [IndexedScheme.isCorrect_iff]
  intro x i r_q q hrq
  simp only [radiusCoverScheme, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hrq
  obtain ⟨⟨r₀, q₀⟩, h₀, rfl, rfl⟩ := hrq
  refine Eq.trans ?_ (isCorrect_cube.reconstruct_eq x i h₀)
  rw [reconstruct_cube]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [radiusCoverScheme]
  set s := Classical.choose (hc w)
  set hT := Finset.exists_subsuperset_card_eq (Finset.subset_univ (diffCoords (c s) w))
    (Classical.choose_spec (hc w)) (by simpa using hr)
  have hagree : ∀ l ∉ hT.choose,
      emulateCubeQuery (q₀ (c s)) (diffCoords (c s) w) (fun l => i l.val) l = q₀ (c s) l :=
    fun l hl => emulateCubeQuery_of_notMem _ _ _ fun hmem => hl (hT.choose_spec.1 hmem)
  rw [← answer_cube_eq_sum_sliceCubeQuery (c s) x hagree,
    ← query_cube_eq_emulateCubeQuery h₀ (c s) w, answer_cube, answer_cube]

theorem communication_radiusCoverScheme [Fintype S] (r : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι] :
    communication S (D → ι → Bool) (RadiusSliceQuery D r ι → Bool) =
      Fintype.card S * (Fintype.card D * Fintype.card ι +
        (Fintype.card D).choose r * Fintype.card ι ^ r) := by
  rw [communication_of_card_answer S (D → ι → Bool) (RadiusSliceQuery D r ι → Bool)
    (ℓ := (Fintype.card D).choose r * Fintype.card ι ^ r)
    (by rw [Fintype.card_fun, Fintype.card_bool, card_radiusSliceQuery])]
  simp only [Fintype.card_fun, Fintype.card_bool, ← pow_mul, Nat.clog_pow 2 _ (by norm_num),
    Nat.mul_comm (Fintype.card ι)]

omit [DecidableEq D] in
/-- **Schemes from radius-`r` covering codes**
[CGKS, Section 3.3, pp. 9–10][ChorGoldreichKushilevitzSudan1998]: if every word of `D → Bool` is
within Hamming distance `r` (`r ≤ |D|`) of one of `k = |S|` codewords, every `n ≤ ℓ ^ d` has a
perfectly correct and perfectly private `k`-server uniform scheme communicating
`k · (d · ℓ + C(d, r) · ℓ ^ r)` bits. -/
theorem hasScheme_of_hammingDist_le [Fintype S] {r : ℕ} (hr : r ≤ Fintype.card D)
    {c : S → D → Bool} (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ r) {n ℓ : ℕ}
    (h : n ≤ ℓ ^ Fintype.card D) :
    HasScheme (Fin n) (Fintype.card S)
      (Fintype.card S * (Fintype.card D * ℓ + (Fintype.card D).choose r * ℓ ^ r)) := by
  classical
  have hP := (isCorrect_radiusCoverScheme r hr c hc (Fin ℓ)).comap (cubeIndexEmb D h) false
    |>.hasScheme ((isPrivate_radiusCoverScheme r hr c hc (Fin ℓ)).comap (cubeIndexEmb D h) false)
  rwa [communication_radiusCoverScheme, Fintype.card_fin] at hP

omit [DecidableEq D] in
/-- **CGKS Section 3.3, p. 10 literal radius-`2` covering-code PIR bound**
[CGKS, p. 10][ChorGoldreichKushilevitzSudan1998]: if every word of `D → Bool` (`0 < |D|`) is within
Hamming distance `2` of one of `k = |S|` codewords, every `n ≤ ℓ ^ d` has a perfectly correct and
perfectly private `k`-server uniform scheme communicating `k · d · ℓ + k · C(d, 2) · ℓ²` bits
(with no lower-order distance-`0` or distance-`1` answer terms). -/
theorem hasScheme_of_hammingDist_two [Fintype S] (hD : 0 < Fintype.card D) {c : S → D → Bool}
    (hc : ∀ w, ∃ s, hammingDist (c s) w ≤ 2) {n ℓ : ℕ} (h : n ≤ ℓ ^ Fintype.card D) :
    HasScheme (Fin n) (Fintype.card S)
      (Fintype.card S * Fintype.card D * ℓ +
        Fintype.card S * (Fintype.card D).choose 2 * ℓ ^ 2) := by
  by_cases hD2 : 2 ≤ Fintype.card D
  · refine (hasScheme_of_hammingDist_le hD2 hc h).mono (le_of_eq ?_)
    ring
  · have hD1 : Fintype.card D = 1 := by omega
    obtain ⟨s₀, -⟩ := hc (fun _ => false)
    let P : Scheme (Fin n) S Unit Unit (Fin n → Bool) :=
      { query := fun _ => pure ((), fun _ => ())
        answer := fun _ x _ => x
        reconstruct := fun i _ a => a s₀ i }
    have hcorr : P.IsCorrect := P.isCorrect_iff.mpr fun _ _ _ _ _ => rfl
    have hpriv : P.IsPrivate := P.isPrivate_iff.mpr fun _ _ _ => by
      rw [IndexedScheme.eval_serverQuery, IndexedScheme.eval_serverQuery]
    have hcomm : communication S Unit (Fin n → Bool) = Fintype.card S * n := by
      rw [communication_of_card_answer S Unit (Fin n → Bool) (ℓ := n)
          (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]),
        Fintype.card_unit, Nat.clog_one_right, zero_add]
    have hP := hcorr.hasScheme hpriv
    rw [hcomm] at hP
    refine hP.mono ?_
    rw [hD1] at h ⊢
    simp only [pow_one, mul_one, show (1 : ℕ).choose 2 = 0 by decide, mul_zero, zero_mul, add_zero]
      at h ⊢
    exact Nat.mul_le_mul_left _ h

end RadiusCover

/-- The `2`-word repetition code `{00000, 11111}` on `Fin 5 → Bool` has covering radius `2` (every
`5`-bit word has at most `2` zeros or at most `2` ones), but not covering radius `1`. -/
@[expose] def repetitionFive : Bool → Fin 5 → Bool :=
  fun b _ => b

theorem repetitionFive_covers_two :
    ∀ w : Fin 5 → Bool, ∃ b : Bool, hammingDist (repetitionFive b) w ≤ 2 := by
  decide

theorem not_repetitionFive_covers_one :
    ¬ ∀ w : Fin 5 → Bool, ∃ b : Bool, hammingDist (repetitionFive b) w ≤ 1 := by
  decide

/-- Two servers using the radius-`2` cover `{00000, 11111}` of `Fin 5 → Bool` achieve CGKS p. 10's
literal bound `20 ℓ² + 10 ℓ` bits for every `n ≤ ℓ ^ 5`. -/
theorem hasScheme_two_radius_two_of_le_pow_five {n ℓ : ℕ} (h : n ≤ ℓ ^ 5) :
    HasScheme (Fin n) 2 (20 * ℓ ^ 2 + 10 * ℓ) := by
  have hP := hasScheme_of_hammingDist_two (by decide) repetitionFive_covers_two (n := n) (ℓ := ℓ)
    (by simpa using h)
  simp only [Fintype.card_bool, Fintype.card_fin, show (5 : ℕ).choose 2 = 10 by decide] at hP
  exact hP.mono (by omega)

end Cslib.Crypto.Protocols.PIR
