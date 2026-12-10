/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.Circuit.Frontier.MultiPass

/-!
# Trace covers by embedded rectangles

Rectangle-based lower bounds for branching programs decompose accepting computations into few
classes. In read-`k` programs, balanced rectangles leave the fixed set empty (`fixed = ∅`)
[BorodinRazborovSmolensky1993], whereas general time–space decompositions use *embedded rectangles*
fixing a subset of coordinates `F` to an assignment while factoring membership across two disjoint
blocks `A`, `B` of the remaining coordinates [Ajtai1999], [BeameJayramSaks2001]. This module fixes
that intermediate representation between branching-program compilers and downstream counting
arguments.

Compared to `Cslib.BranchingPrograms.BalancedRectangle`, which leaves the outside coordinates
`(left ∪ right)ᶜ` implicit inside both `predLeft` and `predRight`, `EmbeddedRectCover` exposes
`(fixed i, slice i)` explicitly so each class is `extendAssign (fixed i) (slice i)` applied to a
`rectangle` (`EmbeddedRectCover.classSet_eq_image`), allowing slice-restriction invariance
(`RectangleFree.restrictSlice`, `RectangleBias.restrictSlice`) to apply directly
(`EmbeddedRectCover.classSet_subset_iff`). Both directions of the bridge are proved:
`EmbeddedRectCover.toBalancedRectangle` (`toBalancedRectangle_toSet`) and
`EmbeddedRectCover.ofBalancedRectangles` (`accepted_ofBalancedRectangles`).

The `d`-block generalization `MultipartyTraceCover` colours the unfixed coordinates of each class
by `d` parties and asks for a **number-in-hand (NIH)** `d`-way product rectangle (each side sees
only its own party's coordinates `party i ⁻¹' {k}`, not a number-on-forehead (NOF) cylinder
intersection over `(party i ⁻¹' {k})ᶜ`); grouping one party against the others turns it into a
2-block cover with the same classes (`MultipartyTraceCover.accepted_toEmbeddedRectCover`).

## Main definitions

* `EmbeddedRectCover ι U Idx m`: classes indexed by `Idx`, each a slice assignment on fixed
  coordinates and a rectangle whose two blocks have at least `m` coordinates.
* `EmbeddedRectCover.classSet`, `EmbeddedRectCover.accepted`, `EmbeddedRectCover.IsPartition`,
  `EmbeddedRectCover.accepting`, `EmbeddedRectCover.blockA`, `EmbeddedRectCover.blockB`.
* `EmbeddedRectCover.toBalancedRectangle`, `EmbeddedRectCover.ofBalancedRectangles`: bidirectional
  bridge with `Cslib.BranchingPrograms.BalancedRectangle`.
* `MultipartyTraceCover ι U Idx d m`: NIH `d`-block covers of block size `m`.

## Main results

* `EmbeddedRectCover.classSet_eq_image`, `EmbeddedRectCover.classSet_subset_iff`,
  `EmbeddedRectCover.ncard_classSet`: a class is the image of its rectangle under `extendAssign`.
* `EmbeddedRectCover.piecewise_mem_classSet`, `EmbeddedRectCover.two_mul_le_card`: exchange closure
  and coordinate lower bound.
* `EmbeddedRectCover.toBalancedRectangle_toSet`, `EmbeddedRectCover.accepted_ofBalancedRectangles`:
  semantic preservation of the `BalancedRectangle` bridge.
* `MultipartyTraceCover.accepted_toEmbeddedRectCover`: a `d`-block cover is a 2-block cover.

## References

* [M. Ajtai, *A Non-linear Time Lower Bound for Boolean Branching Programs*][Ajtai1999]
* [P. Beame, T. S. Jayram, M. Saks, *Time–Space Tradeoffs for Branching
  Programs*][BeameJayramSaks2001]
* [A. Borodin, A. Razborov, R. Smolensky, *On lower bounds for read-k-times branching
  programs*][BorodinRazborovSmolensky1993]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*, Ch. 1][KushilevitzNisan1997]
-/

public section

namespace Cslib.BranchingPrograms.TraceFrontier

open Set Cslib.Circuits.Frontier

/-- An *embedded-rectangle trace cover* of the inputs `ι → U` with block size `m`, with classes
indexed by `Idx`. Class `i` fixes the coordinates `fixed i` to the assignment `slice i`, cuts the
unfixed coordinates into a first block `cut i` and a second block, its complement, each of at
least `m` coordinates, and consists of the inputs whose part on the first block lies in `sideA i`
and whose part on the second block lies in `sideB i`. -/
structure EmbeddedRectCover (ι U Idx : Type*) (m : ℕ) where
  /-- The coordinates fixed by class `i`. -/
  fixed : Idx → Set ι
  /-- The assignment of class `i` to its fixed coordinates. -/
  slice : (i : Idx) → fixed i → U
  /-- The first block of class `i`, a set of unfixed coordinates; the second block is the rest of
  the unfixed coordinates. -/
  cut : (i : Idx) → Set ↥(fixed i)ᶜ
  /-- The side of the rectangle of class `i` on its first block. -/
  sideA : (i : Idx) → Set (cut i → U)
  /-- The side of the rectangle of class `i` on its second block. -/
  sideB : (i : Idx) → Set (↥(cut i)ᶜ → U)
  /-- The first block has at least `m` coordinates. -/
  le_ncard_cut : ∀ i, m ≤ (cut i).ncard
  /-- The second block has at least `m` coordinates. -/
  le_ncard_compl_cut : ∀ i, m ≤ (cut i)ᶜ.ncard

namespace EmbeddedRectCover

variable {ι U Idx : Type*} {m : ℕ} (C : EmbeddedRectCover ι U Idx m)

/-- The inputs of class `i`: those that agree with `slice i` on the fixed coordinates and whose
unfixed part lies in the rectangle `rectangle (cut i) (sideA i) (sideB i)`. -/
@[expose] def classSet (i : Idx) : Set (ι → U) :=
  {x | (C.fixed i).domRestrict x = C.slice i ∧
    (C.fixed i)ᶜ.domRestrict x ∈ rectangle (C.cut i) (C.sideA i) (C.sideB i)}

/-- The inputs accepted by the cover: the union of its classes. -/
@[expose] def accepted : Set (ι → U) := ⋃ i, C.classSet i

/-- The cover is a *partition*: every input lies in exactly one class, as the traces of a
deterministic program do. -/
@[expose] def IsPartition : Prop := ∀ x, ∃! i, x ∈ C.classSet i

/-- The subcover of the classes labeled `true`. For a deterministic trace partition labeled by
the output of each trace, its accepted set is the set the program decides. -/
@[expose] def accepting (label : Idx → Bool) : EmbeddedRectCover ι U {i // label i = true} m where
  fixed i := C.fixed i
  slice i := C.slice i
  cut i := C.cut i
  sideA i := C.sideA i
  sideB i := C.sideB i
  le_ncard_cut i := C.le_ncard_cut i
  le_ncard_compl_cut i := C.le_ncard_compl_cut i

@[simp]
theorem classSet_accepting (label : Idx → Bool) (i : {i // label i = true}) :
    (C.accepting label).classSet i = C.classSet i.val :=
  rfl

/-- The first block of class `i` as a set of coordinates. -/
@[expose] def blockA (i : Idx) : Set ι := Subtype.val '' C.cut i

/-- The second block of class `i` as a set of coordinates. -/
@[expose] def blockB (i : Idx) : Set ι := Subtype.val '' (C.cut i)ᶜ

/-- A class is the image of its rectangle under `extendAssign` with the slice assignment. -/
theorem classSet_eq_image (i : Idx) :
    C.classSet i =
      extendAssign (C.fixed i) (C.slice i) '' rectangle (C.cut i) (C.sideA i) (C.sideB i) := by
  ext x
  exact ⟨fun ⟨hF, hR⟩ => ⟨_, hR, by rw [← hF, extendAssign_domRestrict]⟩,
    fun ⟨_, hy, h⟩ => h ▸ ⟨domRestrict_extendAssign_left _ _ _,
      by rwa [domRestrict_extendAssign_right]⟩⟩

/-- A class lies inside `S` exactly when its rectangle lies inside the slice of `S`. -/
theorem classSet_subset_iff {S : Set (ι → U)} (i : Idx) :
    C.classSet i ⊆ S ↔
      rectangle (C.cut i) (C.sideA i) (C.sideB i) ⊆ restrictSlice S (C.fixed i) (C.slice i) := by
  rw [classSet_eq_image, image_subset_iff]; rfl

/-- A class has as many inputs as pairs of its sides. -/
theorem ncard_classSet (i : Idx) :
    (C.classSet i).ncard = (C.sideA i).ncard * (C.sideB i).ncard := by
  rw [classSet_eq_image, ncard_image_of_injective _ (extendAssign_injective _ _), ncard_rectangle]

/-- The two blocks of a class are disjoint. -/
theorem disjoint_blockA_blockB (i : Idx) : Disjoint (C.blockA i) (C.blockB i) :=
  (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right

/-- The two blocks of a class are its unfixed coordinates. -/
theorem blockA_union_blockB (i : Idx) : C.blockA i ∪ C.blockB i = (C.fixed i)ᶜ := by
  rw [blockA, blockB, ← image_union, union_compl_self, image_univ, Subtype.range_coe]

/-- The first block has at least `m` coordinates. -/
theorem le_ncard_blockA (i : Idx) : m ≤ (C.blockA i).ncard := by
  rw [blockA, ncard_image_of_injective _ Subtype.val_injective]; exact C.le_ncard_cut i

/-- The second block has at least `m` coordinates. -/
theorem le_ncard_blockB (i : Idx) : m ≤ (C.blockB i).ncard := by
  rw [blockB, ncard_image_of_injective _ Subtype.val_injective]; exact C.le_ncard_compl_cut i

include C in
/-- A cover with a class and block size `m` has at least `2 m` coordinates. -/
theorem two_mul_le_card [Finite ι] (i : Idx) : 2 * m ≤ Nat.card ι := by
  have := ncard_union_eq (C.disjoint_blockA_blockB i)
  have := ncard_le_card (C.blockA i ∪ C.blockB i)
  have := C.le_ncard_blockA i; have := C.le_ncard_blockB i; omega

/-- **Exchanging parts.** If `x` and `y` lie in class `i`, so does the input that agrees with `x`
on the first block and with `y` elsewhere. -/
theorem piecewise_mem_classSet {i : Idx} [∀ j, Decidable (j ∈ C.blockA i)] {x y : ι → U}
    (hx : x ∈ C.classSet i) (hy : y ∈ C.classSet i) :
    (C.blockA i).piecewise x y ∈ C.classSet i := by
  obtain ⟨-, hxA, -⟩ := hx; obtain ⟨hyF, -, hyB⟩ := hy
  have hcut {j : ↥(C.fixed i)ᶜ} : j.val ∈ C.blockA i ↔ j ∈ C.cut i :=
    ⟨fun ⟨k, hk, hkj⟩ => Subtype.ext hkj ▸ hk, fun h => ⟨j, h, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (funext fun j => ?_).trans hyF
    exact piecewise_eq_of_notMem _ _ _ fun ⟨k, _, h⟩ => k.property (h ▸ j.property)
  · convert hxA using 1; exact funext fun j => piecewise_eq_of_mem _ _ _ (hcut.2 j.property)
  · convert hyB using 1; exact funext fun j => piecewise_eq_of_notMem _ _ _ (hcut.not.2 j.property)

/-- View class `i` of an embedded-rectangle cover on `Fin n → α` as a `BalancedRectangle n α s`,
absorbing the fixed-slice constraint `(C.fixed i).domRestrict x = C.slice i` into both
predicates. -/
@[expose] noncomputable def toBalancedRectangle {n s : ℕ} {α Idx : Type*}
    (C : EmbeddedRectCover (Fin n) α Idx s) (i : Idx) : BalancedRectangle n α s :=
  open Classical in
  { left := (C.blockA i).toFinset
    right := (C.blockB i).toFinset
    disjoint := Finset.disjoint_left.2 fun _ hA hB =>
      Set.disjoint_left.1 (C.disjoint_blockA_blockB i) (mem_toFinset.1 hA) (mem_toFinset.1 hB)
    card_left := ncard_eq_toFinset_card' (C.blockA i) ▸ C.le_ncard_blockA i
    card_right := ncard_eq_toFinset_card' (C.blockB i) ▸ C.le_ncard_blockB i
    predLeft := fun x => (C.fixed i).domRestrict x = C.slice i ∧
      (C.cut i).domRestrict ((C.fixed i)ᶜ.domRestrict x) ∈ C.sideA i
    predRight := fun x => (C.fixed i).domRestrict x = C.slice i ∧
      (C.cut i)ᶜ.domRestrict ((C.fixed i)ᶜ.domRestrict x) ∈ C.sideB i
    indepLeft := fun x y hxy => by
      classical
      have hF : (C.fixed i).domRestrict x = (C.fixed i).domRestrict y := funext fun j =>
        hxy j.val fun hj => let ⟨k, _, hkj⟩ := mem_toFinset.1 hj; k.property (hkj ▸ j.property)
      have hA : (C.cut i).domRestrict ((C.fixed i)ᶜ.domRestrict x) =
          (C.cut i).domRestrict ((C.fixed i)ᶜ.domRestrict y) := funext fun j =>
        hxy j.val.val fun hj =>
          Set.disjoint_left.1 (C.disjoint_blockA_blockB i) ⟨j.val, j.property,
              rfl⟩ (mem_toFinset.1 hj)
      rw [hF, hA]
    indepRight := fun x y hxy => by
      classical
      have hF : (C.fixed i).domRestrict x = (C.fixed i).domRestrict y := funext fun j =>
        hxy j.val fun hj => let ⟨k, _, hkj⟩ := mem_toFinset.1 hj; k.property (hkj ▸ j.property)
      have hB : (C.cut i)ᶜ.domRestrict ((C.fixed i)ᶜ.domRestrict x) =
          (C.cut i)ᶜ.domRestrict ((C.fixed i)ᶜ.domRestrict y) := funext fun j =>
        hxy j.val.val fun hj =>
          Set.disjoint_left.1 (C.disjoint_blockA_blockB i) (mem_toFinset.1 hj) ⟨j.val, j.property,
              rfl⟩
      rw [hF, hB] }

/-- `toBalancedRectangle` preserves the set of inputs of each class. -/
theorem toBalancedRectangle_toSet {n s : ℕ} {α Idx : Type*}
    (C : EmbeddedRectCover (Fin n) α Idx s) (i : Idx) :
    (C.toBalancedRectangle i).toSet = C.classSet i := by
  ext x; simp only [BalancedRectangle.toSet, toBalancedRectangle, classSet, mem_ofPred_eq,
    mem_rectangle]; tauto

/-- Compile a family of `BalancedRectangle`s into an `EmbeddedRectCover` by slicing over
assignments on the unmentioned coordinates `((R i).left ∪ (R i).right)ᶜ`. -/
@[expose] def ofBalancedRectangles {n s : ℕ} {α Idx : Type*}
    (R : Idx → BalancedRectangle n α s) :
    EmbeddedRectCover (Fin n) α
      (Σ i : Idx, ↥(((R i).left ∪ (R i).right : Finset (Fin n)) : Set (Fin n))ᶜ → α) s where
  fixed p := (((R p.1).left ∪ (R p.1).right : Finset (Fin n)) : Set (Fin n))ᶜ
  slice p := p.2
  cut p := {j | j.val ∈ (R p.1).left}
  sideA p := {u | ∃ x,
    ((((R p.1).left ∪ (R p.1).right : Finset (Fin n)) : Set (Fin n))ᶜ).domRestrict x = p.2 ∧
    ({j | j.val ∈ (R p.1).left}).domRestrict
      (((((R p.1).left ∪ (R p.1).right : Finset (Fin n)) : Set (Fin n))ᶜ)ᶜ.domRestrict x) = u ∧
    (R p.1).predLeft x}
  sideB p := {v | ∃ x,
    ((((R p.1).left ∪ (R p.1).right : Finset (Fin n)) : Set (Fin n))ᶜ).domRestrict x = p.2 ∧
    ({j | j.val ∈ (R p.1).left})ᶜ.domRestrict
      (((((R p.1).left ∪ (R p.1).right : Finset (Fin n)) : Set (Fin n))ᶜ)ᶜ.domRestrict x) = v ∧
    (R p.1).predRight x}
  le_ncard_cut p := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, show Subtype.val '' _ =
      ((R p.1).left : Set (Fin n)) from Set.ext fun k => by
        simp only [mem_image, mem_ofPred_eq, Finset.mem_coe, Subtype.exists, mem_compl_iff,
          not_not, Finset.mem_union]
        exact ⟨fun ⟨_, _, hk, h⟩ => h ▸ hk, fun hk => ⟨k, Or.inl hk, hk, rfl⟩⟩, ncard_coe_finset]
    exact (R p.1).card_left
  le_ncard_compl_cut p := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, show Subtype.val '' _ =
      ((R p.1).right : Set (Fin n)) from Set.ext fun k => by
        simp only [mem_image, mem_compl_iff, mem_ofPred_eq, Finset.mem_coe, Subtype.exists,
          not_not, Finset.mem_union]
        exact ⟨fun ⟨_, hlr, hnl, h⟩ => h ▸ hlr.resolve_left hnl,
          fun hk => ⟨k, Or.inr hk, Finset.disjoint_right.1 (R p.1).disjoint hk, rfl⟩⟩,
      ncard_coe_finset]
    exact (R p.1).card_right

/-- `ofBalancedRectangles` accepts the exact union of the given balanced rectangles. -/
theorem accepted_ofBalancedRectangles {n s : ℕ} {α Idx : Type*}
    (R : Idx → BalancedRectangle n α s) :
    (ofBalancedRectangles R).accepted = ⋃ i, (R i).toSet := by
  ext x
  simp only [accepted, classSet, ofBalancedRectangles, mem_iUnion, mem_ofPred_eq,
    BalancedRectangle.toSet]
  refine ⟨fun ⟨⟨i, σ⟩, hF, ⟨x₁, h₁F, h₁A, h₁P⟩, ⟨x₂, h₂F, h₂B, h₂P⟩⟩ =>
    ⟨i, ((R i).indepLeft x₁ x fun k hk => ?_).1 h₁P, ((R i).indepRight x₂ x fun k hk => ?_).1 h₂P⟩,
    fun ⟨i, hL, hR⟩ =>
      ⟨⟨i, (((R i).left ∪ (R i).right : Finset (Fin n)) : Set (Fin n))ᶜ.domRestrict x⟩,
        rfl, ⟨x, rfl, rfl, hL⟩, ⟨x, rfl, rfl, hR⟩⟩⟩
  · by_cases hkL : k ∈ (R i).left
    · exact congrFun h₁A ⟨⟨k, by simp [hkL]⟩, hkL⟩
    · have hkm : k ∈ (((R i).left ∪ (R i).right : Finset (Fin n)) : Set (Fin n))ᶜ := by
        simp [hkL, hk]
      exact (congrFun h₁F ⟨k, hkm⟩).trans (congrFun hF ⟨k, hkm⟩).symm
  · by_cases hkR : k ∈ (R i).right
    · exact congrFun h₂B ⟨⟨k, by simp [hkR]⟩, Finset.disjoint_right.1 (R i).disjoint hkR⟩
    · have hkm : k ∈ (((R i).left ∪ (R i).right : Finset (Fin n)) : Set (Fin n))ᶜ := by
        simp [hk, hkR]
      exact (congrFun h₂F ⟨k, hkm⟩).trans (congrFun hF ⟨k, hkm⟩).symm

end EmbeddedRectCover

/-- A **number-in-hand (NIH)** *multiparty trace cover* of the inputs `ι → U` with `d` blocks of at
least `m` coordinates. Class `i` fixes `fixed i` to `slice i`, colours each unfixed coordinate by
one of `d` parties, and restricts each party `k` to its own coordinates (`party i ⁻¹' {k} → U`),
forming a `d`-way NIH product rectangle embedded in a slice — not a number-on-forehead (NOF)
cylinder intersection over `(party i ⁻¹' {k})ᶜ`. -/
structure MultipartyTraceCover (ι U Idx : Type*) (d m : ℕ) where
  /-- The coordinates fixed by class `i`. -/
  fixed : Idx → Set ι
  /-- The assignment of class `i` to its fixed coordinates. -/
  slice : (i : Idx) → fixed i → U
  /-- The party owning each unfixed coordinate of class `i`. -/
  party : (i : Idx) → ↥(fixed i)ᶜ → Fin d
  /-- The side of class `i` on the block of party `k`. -/
  side : (i : Idx) → (k : Fin d) → Set (↥(party i ⁻¹' {k}) → U)
  /-- Every block has at least `m` coordinates. -/
  le_ncard_party : ∀ i k, m ≤ (party i ⁻¹' {k}).ncard

namespace MultipartyTraceCover

variable {ι U Idx : Type*} {d m : ℕ} (P : MultipartyTraceCover ι U Idx d m)

/-- The inputs of class `i`. -/
@[expose] def classSet (i : Idx) : Set (ι → U) :=
  {x | (P.fixed i).domRestrict x = P.slice i ∧
    ∀ k, (P.party i ⁻¹' {k}).domRestrict ((P.fixed i)ᶜ.domRestrict x) ∈ P.side i k}

/-- The inputs accepted by the cover: the union of its classes. -/
@[expose] def accepted : Set (ι → U) := ⋃ i, P.classSet i

/-- The 2-block cover grouping party `k₀` against all other parties; `k₁ ≠ k₀` witnesses that
the second block contains a whole party block. -/
@[expose] def toEmbeddedRectCover [Finite ι] {k₀ k₁ : Fin d} (h : k₁ ≠ k₀) :
    EmbeddedRectCover ι U Idx m where
  fixed := P.fixed
  slice := P.slice
  cut i := P.party i ⁻¹' {k₀}
  sideA i := P.side i k₀
  sideB i := {β | ∀ k (hk : k ≠ k₀),
    (fun j : ↥(P.party i ⁻¹' {k}) => β ⟨j.val,
        fun h' => hk (j.property.symm.trans h')⟩) ∈ P.side i k}
  le_ncard_cut i := P.le_ncard_party i k₀
  le_ncard_compl_cut i := (P.le_ncard_party i k₁).trans
    (ncard_le_ncard (fun j hj (h' : P.party i j = k₀) => h (hj.symm.trans h')) (toFinite _))

/-- Grouping one party against the others does not change the classes. -/
theorem classSet_toEmbeddedRectCover [Finite ι] {k₀ k₁ : Fin d} (h : k₁ ≠ k₀) (i : Idx) :
    (P.toEmbeddedRectCover h).classSet i = P.classSet i := by
  ext x
  refine ⟨fun ⟨hF, hA, hB⟩ => ⟨hF, fun k => ?_⟩, fun ⟨hF, hall⟩ =>
    ⟨hF, hall k₀, fun k _ => hall k⟩⟩
  rcases eq_or_ne k k₀ with rfl | hk
  · exact hA
  · exact hB k hk

/-- **A `d`-block cover is a 2-block cover.** Grouping party `k₀` against the others gives an
embedded-rectangle cover with block size `m` accepting the same inputs. -/
theorem accepted_toEmbeddedRectCover [Finite ι] {k₀ k₁ : Fin d} (h : k₁ ≠ k₀) :
    (P.toEmbeddedRectCover h).accepted = P.accepted :=
  iUnion_congr (P.classSet_toEmbeddedRectCover h)

end MultipartyTraceCover

end Cslib.BranchingPrograms.TraceFrontier
