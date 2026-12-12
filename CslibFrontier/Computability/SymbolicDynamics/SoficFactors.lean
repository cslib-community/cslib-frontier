/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.SoficShift
public import Mathlib.Computability.MyhillNerode

import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.SymbolicDynamics.MarkovShift
import CslibFrontier.Foundations.Data.List.Append
import Mathlib.Tactic.Linarith

/-!
# Right-Resolving Presentations, Weiss's Theorem, and Strict Hierarchy for Sofic Shifts

Builds on `CslibFrontier/Computability/SymbolicDynamics/SoficShift.lean` and
`CslibFrontier/Computability/SymbolicDynamics/MarkovShift.lean` to establish the remaining
structural characterizations and separation results for one-dimensional two-sided sofic shifts,
following [Béal and Perrin, Chapter 10][BealPerrin1997], [Weiss][Weiss1973], and
[Lind and Marcus][LindMarcus1995].

## Main definitions

* `Cslib.SymbolicDynamics.evenShiftForbidden`, `Cslib.SymbolicDynamics.evenShift`,
  `Cslib.SymbolicDynamics.evenShiftLTS`: Weiss's even shift and its 2-state deterministic
  presentation ([Weiss1973]).
* `Cslib.SymbolicDynamics.squareShiftForbidden`, `Cslib.SymbolicDynamics.squareShift`: a non-sofic
  binary subshift whose runs of `false` between `true`s have perfect-square lengths.

## Main results

* `Cslib.SymbolicDynamics.deterministic_essentialCore`: trimming an `LTS` to `essentialCore`
  preserves `Cslib.LTS.Deterministic` (right-resolvingness).
* `Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_deterministic_essential_lts`: every sofic
  shift admits a finite deterministic (right-resolving) essential `LTS` presentation
  ([BealPerrin1997]; [LindMarcus1995]).
* `Cslib.SymbolicDynamics.Subshift.isSofic_iff_finite_range_leftQuotient`: **Follower-set
  characterization** ([LindMarcus1995]): a two-sided subshift is sofic iff its block language has
  finitely many distinct follower sets (`Language.leftQuotient`).
* `Cslib.SymbolicDynamics.Subshift.IsSofic.union`,
  `Cslib.SymbolicDynamics.Subshift.IsSofic.inter`,
  `Cslib.SymbolicDynamics.Subshift.IsSofic.image`: closure of sofic shifts under unions,
  intersections, and sliding block codes (`ShiftHom`).
* `Cslib.SymbolicDynamics.Subshift.IsSFT.isSofic`: every shift of finite type is sofic.
* `Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_sft_oneBlock_image`,
  `Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_sft_shiftHom_image`: **Weiss's factor
  characterizations** ([Weiss1973]; [BealPerrin1997]; [LindMarcus1995]): over a finite alphabet,
  a subshift is sofic iff it is a 1-block (equivalently, surjective `ShiftHom`) image of a shift
  of finite type over a finite alphabet.
* `Cslib.SymbolicDynamics.ofLTS_evenShiftLTS`, `Cslib.SymbolicDynamics.evenShift_isSofic`,
  `Cslib.SymbolicDynamics.evenShift_not_isSFT`, `Cslib.SymbolicDynamics.squareShift_not_isSofic`:
  strict hierarchy `SFT ⊊ Sofic ⊊ Subshift`.

## References

* [M.-P. Béal and D. Perrin, *Symbolic Dynamics and Finite Automata*][BealPerrin1997]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
* [B. Weiss, *Subshifts of Finite Type and Sofic Systems*][Weiss1973]
-/

public section

namespace Cslib.SymbolicDynamics

open Cslib Automata

variable {State A B : Type*}

/-! ### Right-resolving essential presentations and follower sets -/

/-- Trimming to `essentialCore G` preserves determinism (right-resolvingness). -/
instance deterministic_essentialCore (G : LTS State A) [G.Deterministic] :
    (essentialCore G).Deterministic where
  deterministic _ _ _ _ h₁ h₂ :=
    Subtype.ext (LTS.Deterministic.eq_of_tr
      ((essentialCore_tr G).mp h₁) ((essentialCore_tr G).mp h₂))

namespace Subshift

/-- A two-sided subshift is sofic if and only if it is presented by a finite deterministic
(right-resolving) essential labeled transition system ([BealPerrin1997]; [LindMarcus1995]). -/
theorem isSofic_iff_exists_deterministic_essential_lts (S : Subshift A) :
    S.IsSofic ↔
      ∃ (Q : Type) (_ : Finite Q) (G : LTS Q A),
        G.Deterministic ∧ G.IsEssential ∧ (S : Set (ℤ → A)) = biInfLabels G := by
  constructor
  · intro hsofic
    by_cases hne : (S : Set (ℤ → A)).Nonempty
    · obtain ⟨Q₀, _, M, hM⟩ :=
        Cslib.Language.IsRegular.iff_dfa.mp (S.isSofic_iff_isRegular.mp hsofic)
      let Q := {s : Q₀ // (∃ u : List A, M.mtr M.start u = s) ∧ s ∈ M.accept}
      let G : LTS Q A := ⟨fun s₁ a s₂ => M.tr s₁.val a = s₂.val⟩
      have _ : G.Deterministic := ⟨fun _ _ _ _ h₁ h₂ => Subtype.ext (h₁.symm.trans h₂)⟩
      have hstart : M.start ∈ M.accept := by
        obtain ⟨x, hx⟩ := hne
        exact show [] ∈ Acceptor.language M from hM ▸ (⟨x, hx, 0, by simp⟩ : [] ∈ S.language)
      let q₀ : Q := ⟨M.start, ⟨[], rfl⟩, hstart⟩
      have hpres : (S : Set (ℤ → A)) = biInfLabels G := by
        ext x
        constructor
        · intro hx
          refine biInfExecution_of_forall_mTr_block G x fun a n => ?_
          have hacc (m : ℕ) : M.mtr M.start (block x a m) ∈ M.accept :=
            show block x a m ∈ Acceptor.language M from hM ▸ S.block_mem_language hx a m
          refine ⟨q₀, ⟨M.mtr M.start (block x a n), ⟨block x a n, rfl⟩, hacc n⟩, ?_⟩
          induction n with
          | zero =>
            simp only [block_zero]
            exact LTS.MTr.refl
          | succ n ih =>
            have hblk : block x a (n + 1) = block x a n ++ [x (a + n)] := by
              rw [block_add, block_one]
            have hstep : G.MTr q₀ (block x a n ++ [x (a + n)])
                ⟨M.mtr M.start (block x a n ++ [x (a + n)]), ⟨_, rfl⟩,
                  hblk ▸ hacc (n + 1)⟩ :=
              LTS.MTr.stepR G ih (FLTS.mtr_concat_eq (flts := M.toFLTS)).symm
            simpa only [← hblk] using hstep
        · rintro ⟨ss, hss⟩
          rw [SetLike.mem_coe, S.mem_iff_forall_block_mem_language]
          intro k n
          have hmtr : M.mtr (ss k).val (block x k n) = (ss (k + n)).val := by
            induction n with
            | zero => simp [block_zero]
            | succ n ih =>
              rw [block_add, block_one, FLTS.mtr_concat_eq, ih, Nat.cast_succ, ← add_assoc]
              exact hss (k + n)
          obtain ⟨u, hu⟩ := (ss k).property.1
          have huw : u ++ block x k n ∈ S.language := by
            rw [← hM]
            change M.mtr M.start (u ++ block x k n) ∈ M.accept
            rw [FLTS.mtr_append_eq, hu, hmtr]
            exact (ss (k + n)).property.2
          exact S.mem_language_of_infix ⟨u, [], by simp⟩ huw
      exact ⟨{q : Q // HasBiInfPath G q}, inferInstance, essentialCore G,
        inferInstance, isEssential_essentialCore G, hpres.trans (biInfLabels_essentialCore G).symm⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨Empty, inferInstance, ⟨fun q _ _ => q.elim⟩, ⟨fun q => q.elim⟩, fun q => q.elim, ?_⟩
      ext x
      rw [hne]
      simp only [Set.mem_empty_iff_false, biInfLabels, Set.mem_ofPred_eq, false_iff, not_exists]
      exact fun ss _ => (ss 0).elim
  · rintro ⟨Q, hfin, G, -, -, hG⟩
    exact ⟨Q, hfin, G, hG⟩

/-- **Follower-set characterization of sofic shifts** ([LindMarcus1995]): a two-sided subshift is
sofic if and only if its block language has finitely many distinct follower sets
(`Language.leftQuotient`). -/
theorem isSofic_iff_finite_range_leftQuotient (S : Subshift A) :
    S.IsSofic ↔ (Set.range S.language.leftQuotient).Finite :=
  S.isSofic_iff_isRegular.trans _root_.Language.isRegular_iff_finite_range_leftQuotient

/-! ### Closure properties, SFT containment, and Weiss's factor characterizations -/

/-- Sofic shifts are closed under union. -/
theorem IsSofic.union {X Y : Subshift A} (hX : X.IsSofic) (hY : Y.IsSofic) :
    (X.union Y).IsSofic := by
  rw [isSofic_iff_isRegular] at hX hY ⊢
  rw [language_union]
  exact hX.add hY

/-- Sofic shifts are closed under intersection (via the product `LTS`). -/
theorem IsSofic.inter {X Y : Subshift A} (hX : X.IsSofic) (hY : Y.IsSofic) :
    (X.inter Y).IsSofic := by
  obtain ⟨Q₁, _, G₁, hG₁⟩ := hX
  obtain ⟨Q₂, _, G₂, hG₂⟩ := hY
  let P : LTS (Q₁ × Q₂) A := ⟨fun p a p' => G₁.Tr p.1 a p'.1 ∧ G₂.Tr p.2 a p'.2⟩
  refine IsSofic.of_lts P ?_
  ext xs
  rw [SetLike.mem_coe, mem_inter, ← SetLike.mem_coe, ← SetLike.mem_coe, hG₁, hG₂]
  constructor
  · rintro ⟨⟨ss₁, h₁⟩, ⟨ss₂, h₂⟩⟩
    exact ⟨fun i => (ss₁ i, ss₂ i), fun i => ⟨h₁ i, h₂ i⟩⟩
  · rintro ⟨ss, hss⟩
    exact ⟨⟨fun i => (ss i).1, fun i => (hss i).1⟩, ⟨fun i => (ss i).2, fun i => (hss i).2⟩⟩

/-- Sliding-window state reconstruction: if each length-`M` window `win i : Fin M → A` shifts left
by appending `ys i`, then `win i` records the `M` symbols immediately preceding `i`. -/
private theorem windowState_eq {M : ℕ} {win : ℤ → (Fin M → A)} {ys : ℤ → A}
    (hwin : ∀ (i : ℤ) (j : Fin M),
      win (i + 1) j = if h : j.val + 1 < M then win i ⟨j.val + 1, h⟩ else ys i) :
    ∀ (d : ℕ) (hd : d < M) (i : ℤ), win i ⟨M - 1 - d, by omega⟩ = ys (i - 1 - d) := by
  intro d
  induction d with
  | zero =>
    intro hd i
    have h := hwin (i - 1) ⟨M - 1, by omega⟩
    rw [sub_add_cancel] at h
    simp only [show ¬ (M - 1 + 1 < M) by omega, ↓reduceDIte] at h
    simpa only [Nat.sub_zero, Nat.cast_zero, sub_zero] using h
  | succ d ih =>
    intro hd i
    have h := hwin (i - 1) ⟨M - 1 - (d + 1), by omega⟩
    rw [sub_add_cancel] at h
    simp only [show M - 1 - (d + 1) + 1 < M by omega, ↓reduceDIte] at h
    have hfin : (⟨M - 1 - (d + 1) + 1, by omega⟩ : Fin M) = ⟨M - 1 - d, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    rw [h, hfin, ih (by omega) (i - 1)]
    congr 1
    push_cast
    omega

/-- Reconstruct the full length-`M` sliding window as `block ys (i - M) M`. -/
private theorem ofFn_eq_block_of_windowShift {M : ℕ} {win : ℤ → (Fin M → A)} {ys : ℤ → A}
    (hwin : ∀ (i : ℤ) (j : Fin M),
      win (i + 1) j = if h : j.val + 1 < M then win i ⟨j.val + 1, h⟩ else ys i) (i : ℤ) :
    List.ofFn (win i) = block ys (i - M) M := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.length_ofFn] at hj
  rw [List.getElem_ofFn, getElem_block]
  have hfin : (⟨j, hj⟩ : Fin M) = ⟨M - 1 - (M - 1 - j), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hfin, windowState_eq hwin (M - 1 - j) (by omega) i]
  exact congrArg ys (by omega)

/-- Sofic shifts over finite alphabets are closed under sliding block codes (`ShiftHom`)
([BealPerrin1997]; [LindMarcus1995]). -/
theorem IsSofic.image [Finite A] {X : Subshift A} {Y : Subshift B}
    (hX : X.IsSofic) (f : ShiftHom X Y) : f.image.IsSofic := by
  obtain ⟨Q, _, G, hG⟩ := hX
  obtain ⟨m, a, hrule⟩ := f.isSlidingBlockCode
  let M := m + a
  let W : LTS (Q × (Fin M → A)) B :=
    { Tr := fun p c p' => ∃ b : A, G.Tr p.1 b p'.1 ∧
        (∀ j : Fin M, p'.2 j = if h : j.val + 1 < M then p.2 ⟨j.val + 1, h⟩ else b) ∧
        ∃ (x : X) (k : ℤ), block x.val (k - m) (m + a + 1) = List.ofFn p.2 ++ [b] ∧
          (f x).val k = c }
  refine IsSofic.of_lts W ?_
  ext xs
  change xs ∈ f.image ↔ xs ∈ biInfLabels W
  rw [ShiftHom.mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨qs, hqs⟩ : y.val ∈ biInfLabels G := hG ▸ y.property
    let ys' : ℤ → A := shiftBy (a : ℤ) y.val
    let qs' : ℤ → Q := shiftBy (a : ℤ) qs
    refine ⟨fun i => (qs' i, fun j : Fin M => ys' (i - M + j)), fun i =>
      ⟨ys' i, hqs.shiftBy (a : ℤ) i, fun j => ?_, y, i, ?_, rfl⟩⟩
    · split_ifs with h
      · refine congrArg ys' ?_
        dsimp only
        push_cast
        omega
      · exact congrArg ys' (by omega)
    · change block y.val (i - m) (M + 1) = block ys' (i - M) M ++ [ys' i]
      rw [show i - (m : ℤ) = i - (M : ℤ) + (a : ℤ) by omega,
        ← block_shiftBy (a : ℤ), block_add, block_one, sub_add_cancel]
  · rintro ⟨ss, hbi⟩
    choose ys hspec using hbi
    have hysX : shiftBy (-(a : ℤ)) ys ∈ X := by
      rw [X.shiftBy_mem_iff, ← SetLike.mem_coe, hG]
      exact ⟨fun i => (ss i).1, fun i => (hspec i).1⟩
    refine ⟨⟨shiftBy (-(a : ℤ)) ys, hysX⟩, funext fun i => ?_⟩
    obtain ⟨x, k, hblk, hfk⟩ := (hspec i).2.2
    rw [← hfk]
    apply hrule ⟨shiftBy (-(a : ℤ)) ys, hysX⟩ x i k
    have hwin := ofFn_eq_block_of_windowShift (win := fun t => (ss t).2)
      (fun t => (hspec t).2.1) i
    rw [hblk, hwin]
    change block (shiftBy (-(a : ℤ)) ys) (i - m) (M + 1) = _
    rw [block_shiftBy, show i - (m : ℤ) + -(a : ℤ) = i - (M : ℤ) by omega,
      block_add, block_one, sub_add_cancel]

/-- Every shift of finite type is sofic ([BealPerrin1997]; [LindMarcus1995]). -/
theorem IsSFT.isSofic {X : Subshift A} (hX : X.IsSFT) : X.IsSofic := by
  classical
  obtain ⟨F, rfl⟩ := hX
  let supp : Finset A := F.biUnion List.toFinset
  let f : A → Option ↥supp := fun a => if h : a ∈ supp then some ⟨a, h⟩ else none
  have hf_inj : ∀ {a b : A}, b ∈ supp → f a = f b → a = b := by
    intro a b hb h
    simp only [f, hb, ↓reduceDIte] at h
    split_ifs at h with ha
    exact congrArg Subtype.val (Option.some.inj h)
  let M : ℕ := F.sup List.length
  let Q := {q : Fin M → Option ↥supp // ∀ w ∈ F, ¬ (w.map f <:+: List.ofFn q)}
  let G : LTS Q A := ⟨fun q a q' =>
    ∀ j : Fin M, q'.val j = if h : j.val + 1 < M then q.val ⟨j.val + 1, h⟩ else f a⟩
  refine IsSofic.of_lts G ?_
  ext x
  change x ∈ ofForbidden (F : Set (List A)) ↔ x ∈ biInfLabels G
  rw [mem_ofForbidden]
  constructor
  · intro hx
    have hwin : ∀ i : ℤ, ∀ w ∈ F,
        ¬ (w.map f <:+: List.ofFn fun j : Fin M => f (x (i - M + j))) := by
      rintro i w hw ⟨u, v, huv⟩
      have hlen : u.length + w.length ≤ M := by
        have h := congrArg List.length huv
        simp only [List.length_append, List.length_map, List.length_ofFn] at h
        omega
      refine hx w hw ⟨i - M + u.length, List.ext_getElem (by simp) fun j hj _ => ?_⟩
      rw [length_block] at hj
      have hj' : j < (w.map f).length := by simpa using hj
      have hgj := congrArg (fun l : List (Option ↥supp) => l[u.length + j]?) huv
      simp only [List.append_assoc, List.getElem?_append_right (Nat.le_add_right u.length j),
        Nat.add_sub_cancel_left, List.getElem?_append_left hj',
        List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        List.getElem?_ofFn, show u.length + j < M by omega, ↓reduceDIte, Option.some.injEq] at hgj
      rw [getElem_block]
      refine hf_inj (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr (List.getElem_mem hj)⟩) ?_
      rw [hgj]
      exact congrArg (fun k => f (x k)) (by push_cast; omega)
    refine ⟨fun i => ⟨fun j : Fin M => f (x (i - M + j)), hwin i⟩, fun i j => ?_⟩
    split_ifs with h
    · exact congrArg (fun k => f (x k)) (by dsimp only; push_cast; omega)
    · exact congrArg (fun k => f (x k)) (by omega)
  · rintro ⟨ss, hss⟩ w hw ⟨p, hp⟩
    have hwM : w.length ≤ M := Finset.le_sup (f := List.length) hw
    have hofFn : List.ofFn (ss (p + M)).val = block (f ∘ x) p M := by
      simpa only [add_sub_cancel_right] using
        ofFn_eq_block_of_windowShift (win := fun t => (ss t).val) (ys := f ∘ x) hss (p + M)
    refine (ss (p + M)).property w hw ⟨[], block (f ∘ x) (p + w.length) (M - w.length), ?_⟩
    rw [List.nil_append, hofFn]
    have hsplit : block (f ∘ x) p M =
        block (f ∘ x) p w.length ++ block (f ∘ x) (p + w.length) (M - w.length) := by
      rw [← block_add, Nat.add_sub_of_le hwM]
    rw [hsplit]
    congr 1
    conv_lhs => rw [← hp]
    simp only [block, List.map_ofFn]
    rfl

/-- A transition edge of an `LTS` bundled with named fields. -/
private structure LtsEdge (G : LTS State A) where
  src : State
  label : A
  tgt : State
  tr : G.Tr src label tgt

private theorem finite_ltsEdge [Finite State] [Finite A] (G : LTS State A) :
    Finite (LtsEdge G) :=
  Finite.of_injective (fun e : LtsEdge G => (e.src, e.label, e.tgt)) fun e₁ e₂ h => by
    cases e₁
    cases e₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- **Weiss's 1-block factor characterization of sofic shifts** ([Weiss1973]; [BealPerrin1997];
[LindMarcus1995]): over a finite alphabet `A`, a two-sided subshift is sofic if and only if it is
the 1-block image of a shift of finite type over a finite alphabet. Finiteness of `A` is essential
(the full shift over `ℕ` is sofic via a 1-state `LTS`, but cannot be the image of any shift over a
finite alphabet). -/
theorem isSofic_iff_exists_sft_oneBlock_image [Finite A] (S : Subshift A) :
    S.IsSofic ↔
      ∃ (B : Type) (_ : Finite B) (Y : Subshift B) (π : B → A),
        Y.IsSFT ∧ (π ∘ ·) '' (Y : Set (ℤ → B)) = (S : Set (ℤ → A)) := by
  constructor
  · rintro ⟨Q, _, G, hG⟩
    have _ : Finite (LtsEdge G) := finite_ltsEdge G
    let eEquiv : LtsEdge G ≃ Fin (Nat.card (LtsEdge G)) := Finite.equivFin (LtsEdge G)
    let B := Fin (Nat.card (LtsEdge G))
    let T : B → B → Prop := fun b₁ b₂ => (eEquiv.symm b₁).tgt = (eEquiv.symm b₂).src
    let π : B → A := fun b => (eEquiv.symm b).label
    refine ⟨B, inferInstance, markovShift T, π, markovShift_isSFT T, ?_⟩
    ext xs
    rw [hG]
    simp only [Set.mem_image, SetLike.mem_coe, mem_markovShift, biInfLabels, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => (eEquiv.symm (y i)).src, fun i => ?_⟩
      dsimp only [Function.comp_apply, π]
      rw [← hy i]
      exact (eEquiv.symm (y i)).tr
    · rintro ⟨ss, hss⟩
      let y : ℤ → B := fun i => eEquiv ⟨ss i, xs i, ss (i + 1), hss i⟩
      refine ⟨y, fun i => ?_, funext fun i => ?_⟩
      · simp only [T, y, Equiv.symm_apply_apply]
      · simp only [Function.comp_apply, π, y, Equiv.symm_apply_apply]
  · rintro ⟨B, _, Y, π, hY, himg⟩
    have hmaps : ∀ y ∈ Y, (π ∘ y) ∈ S := fun y hy => by
      change (π ∘ y) ∈ (S : Set (ℤ → A))
      rw [← himg]
      exact ⟨y, hy, rfl⟩
    let f : ShiftHom Y S := ShiftHom.ofOneBlock π hmaps
    have hfimg : f.image = S := by
      ext xs
      rw [ShiftHom.mem_image]
      simp only [f, ShiftHom.ofOneBlock_apply]
      rw [← SetLike.mem_coe, ← himg]
      exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨y, hy, hxy⟩ => ⟨⟨y, hy⟩, hxy⟩⟩
    rw [← hfimg]
    exact hY.isSofic.image f

/-- **Sliding-block factor characterization of sofic shifts** ([Weiss1973]; [LindMarcus1995]):
over a finite alphabet `A`, a two-sided subshift is sofic if and only if it is the image of a
shift of finite type under a surjective sliding block code (`ShiftHom`). -/
theorem isSofic_iff_exists_sft_shiftHom_image [Finite A] (S : Subshift A) :
    S.IsSofic ↔
      ∃ (B : Type) (_ : Finite B) (Y : Subshift B) (f : ShiftHom Y S),
        Y.IsSFT ∧ Function.Surjective f := by
  constructor
  · intro h
    obtain ⟨B, hfinB, Y, π, hY, himg⟩ := S.isSofic_iff_exists_sft_oneBlock_image.mp h
    have hmaps : ∀ y ∈ Y, (π ∘ y) ∈ S := fun y hy => by
      change (π ∘ y) ∈ (S : Set (ℤ → A))
      rw [← himg]
      exact ⟨y, hy, rfl⟩
    refine ⟨B, hfinB, Y, ShiftHom.ofOneBlock π hmaps, hY, fun x => ?_⟩
    have hx : x.val ∈ (π ∘ ·) '' (Y : Set (ℤ → B)) := himg.symm ▸ x.property
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext ((ShiftHom.ofOneBlock_apply π hmaps ⟨y, hy⟩).trans hyx)⟩
  · rintro ⟨B, _, Y, f, hY, hsurj⟩
    have himg : f.image = S := by
      ext x
      simp only [ShiftHom.mem_image]
      constructor
      · rintro ⟨y, rfl⟩
        exact (f y).property
      · intro hx
        obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
    rw [← himg]
    exact hY.isSofic.image f

end Subshift

/-! ### Strict separation: `SFT ⊊ Sofic ⊊ Subshift` -/

/-- Forbidden words of Weiss's even shift: odd-length runs of `false` flanked by `true`. -/
@[expose] def evenShiftForbidden : Set (List Bool) :=
  {w : List Bool | ∃ k : ℕ, w = true :: List.replicate (2 * k + 1) false ++ [true]}

/-- Weiss's even shift: binary bi-infinite sequences in which every maximal block of `false`s
between two `true`s has even length ([Weiss1973]; [BealPerrin1997]). -/
def evenShift : Subshift Bool :=
  Subshift.ofForbidden evenShiftForbidden

@[simp]
theorem mem_evenShift {x : ℤ → Bool} :
    x ∈ evenShift ↔ ∀ w ∈ evenShiftForbidden, ¬ OccursIn w x := by
  rw [evenShift, Subshift.mem_ofForbidden]

/-- Two-state deterministic essential `LTS` presenting `evenShift` (`false` = even parity / ready
for `true`, `true` = odd parity). -/
def evenShiftLTS : LTS Bool Bool where
  Tr s b s' := (s = false ∧ b = true ∧ s' = false) ∨ (b = false ∧ s' = !s)

@[simp]
theorem evenShiftLTS_tr {s b s' : Bool} :
    evenShiftLTS.Tr s b s' ↔ (s = false ∧ b = true ∧ s' = false) ∨ (b = false ∧ s' = !s) :=
  Iff.rfl

instance : evenShiftLTS.Deterministic where
  deterministic s b s₁ s₂ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨_, h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · rfl

/-- Reading `n` copies of `false` in `evenShiftLTS` toggles the state `n` times. -/
private theorem evenShiftLTS_mTr_replicate_false (s : Bool) (n : ℕ) :
    evenShiftLTS.MTr s (List.replicate n false) (xor s (decide (n % 2 = 1))) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, Nat.zero_mod, zero_ne_one, decide_false, Bool.xor_false]
    exact LTS.MTr.refl
  | succ n ih =>
    rw [List.replicate_succ]
    refine .stepL (Or.inr ⟨rfl, rfl⟩) ?_
    have hxor : xor (!s) (decide (n % 2 = 1)) = xor s (decide ((n + 1) % 2 = 1)) := by
      cases s <;> by_cases h : n % 2 = 1
      · simp [h, show (n + 1) % 2 = 0 by omega]
      · simp [h, show (n + 1) % 2 = 1 by omega]
      · simp [h, show (n + 1) % 2 = 0 by omega]
      · simp [h, show (n + 1) % 2 = 1 by omega]
    rw [← hxor]
    exact ih (!s)

/-- Any word starting with `true` and avoiding odd flanked runs of `false` labels a path in
`evenShiftLTS` starting from state `false`. -/
private theorem evenShiftLTS_mTr_cons_true (v : List Bool)
    (hv : ∀ k : ℕ, ¬ (true :: List.replicate (2 * k + 1) false ++ [true] <:+: true :: v)) :
    ∃ q, evenShiftLTS.MTr false (true :: v) q := by
  by_cases ht : true ∈ v
  · let n := v.idxOf true
    let v' := v.drop (n + 1)
    have hv1 : v = List.replicate n false ++ true :: v' := List.eq_replicate_idxOf_true ht
    have hlt : v'.length < v.length := by
      rw [hv1]
      simp
      omega
    have hv' : ∀ k : ℕ, ¬ (true :: List.replicate (2 * k + 1) false ++ [true] <:+: true :: v') :=
      fun k hinf => hv k (hinf.trans ⟨true :: List.replicate n false, [], by simp [hv1]⟩)
    obtain ⟨q, hq⟩ := evenShiftLTS_mTr_cons_true v' hv'
    have heven : n % 2 = 0 := by
      by_contra hodd
      have hlen : n = 2 * (n / 2) + 1 := by omega
      refine hv (n / 2) ⟨[], v', ?_⟩
      rw [hv1, ← hlen]
      simp [List.append_assoc]
    have hrun : evenShiftLTS.MTr false (true :: List.replicate n false) false := by
      refine .stepL (Or.inl ⟨rfl, rfl, rfl⟩) ?_
      simpa [heven] using evenShiftLTS_mTr_replicate_false false n
    exact ⟨q, by simpa [hv1, List.cons_append] using LTS.MTr.comp evenShiftLTS hrun hq⟩
  · have hv0 : v = List.replicate v.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb => Bool.eq_false_iff.mpr fun h => ht (h ▸ hb)⟩
    rw [hv0]
    exact ⟨_, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (evenShiftLTS_mTr_replicate_false false v.length)⟩
termination_by v.length
decreasing_by exact hlt

/-- Any finite word avoiding odd flanked runs of `false` labels a path in `evenShiftLTS`. -/
private theorem evenShiftLTS_mTr_of_no_odd_run (w : List Bool)
    (hw : ∀ k : ℕ, ¬ (true :: List.replicate (2 * k + 1) false ++ [true] <:+: w)) :
    ∃ p q, evenShiftLTS.MTr p w q := by
  by_cases ht : true ∈ w
  · let n := w.idxOf true
    let v' := w.drop (n + 1)
    have hw1 : w = List.replicate n false ++ true :: v' := List.eq_replicate_idxOf_true ht
    have hv' : ∀ k : ℕ, ¬ (true :: List.replicate (2 * k + 1) false ++ [true] <:+: true :: v') :=
      fun k hinf => hw k (hinf.trans ⟨List.replicate n false, [], by simp [hw1]⟩)
    obtain ⟨q, hq⟩ := evenShiftLTS_mTr_cons_true v' hv'
    let p : Bool := decide (n % 2 = 1)
    have hpre : evenShiftLTS.MTr p (List.replicate n false) false := by
      simpa [p] using evenShiftLTS_mTr_replicate_false p n
    exact ⟨p, q, hw1 ▸ LTS.MTr.comp evenShiftLTS hpre hq⟩
  · have hw0 : w = List.replicate w.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb => Bool.eq_false_iff.mpr fun h => ht (h ▸ hb)⟩
    rw [hw0]
    exact ⟨false, _, evenShiftLTS_mTr_replicate_false false w.length⟩

/-- `evenShiftLTS` presents `evenShift` exactly. -/
theorem ofLTS_evenShiftLTS : Subshift.ofLTS evenShiftLTS = evenShift := by
  ext xs
  rw [Subshift.mem_ofLTS, mem_evenShift]
  constructor
  · rintro ⟨ss, hbi⟩ w ⟨k, rfl⟩ ⟨p, hblock⟩
    let u : List Bool := true :: List.replicate (2 * k + 1) false ++ [true]
    have hmtr : evenShiftLTS.MTr (ss p) u (ss (p + u.length)) := by
      simpa only [u, hblock] using hbi.mTr_block p u.length
    obtain ⟨q₁, htr₁, hmtr₁⟩ := LTS.MTr.cons_iff.mp hmtr
    have hq₁ : q₁ = false := by
      rcases htr₁ with ⟨_, _, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact Bool.noConfusion h
    subst hq₁
    obtain ⟨q₂, hmid, hend⟩ := LTS.MTr.split hmtr₁
    have hq₂ : q₂ = true := by
      have hdet := LTS.Deterministic.eq_of_mTr hmid
        (evenShiftLTS_mTr_replicate_false false (2 * k + 1))
      simpa [show (2 * k + 1) % 2 = 1 by omega] using hdet
    subst hq₂
    have htr₂ : evenShiftLTS.Tr true true (ss (p + u.length)) := (LTS.MTr.singleton_iff ..).mp hend
    rcases htr₂ with ⟨h, _, _⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion h
  · intro hxs
    refine biInfExecution_of_forall_mTr_block evenShiftLTS xs fun a n => ?_
    refine evenShiftLTS_mTr_of_no_odd_run (block xs a n) fun k hinf => ?_
    exact hxs _ ⟨k, rfl⟩ (occursIn_of_infix hinf ⟨a, by simp⟩)

/-- Weiss's even shift is sofic ([Weiss1973]; [BealPerrin1997]). -/
theorem evenShift_isSofic : evenShift.IsSofic :=
  ⟨Bool, inferInstance, evenShiftLTS, by rw [← ofLTS_evenShiftLTS, Subshift.coe_ofLTS]⟩

/-- Characterization of occurrences of `true :: false^n ++ [true]` in a binary sequence. -/
private theorem block_eq_flanked_false_iff (x : ℤ → Bool) (p : ℤ) (n : ℕ) :
    block x p (true :: List.replicate n false ++ [true]).length =
      true :: List.replicate n false ++ [true] ↔
      x p = true ∧ (∀ j : ℕ, j < n → x (p + 1 + j) = false) ∧ x (p + 1 + n) = true := by
  have hlen : (true :: List.replicate n false ++ [true]).length = 1 + n + 1 := by
    simp
    omega
  rw [hlen, block_add, block_add, block_one, block_one, List.singleton_append]
  simp only [List.cons_append, List.cons.injEq, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨h0, hrest⟩
    have ⟨hmid, hlast⟩ := List.append_inj hrest (by simp)
    refine ⟨h0, fun j hj => ?_, ?_⟩
    · have hg := congrArg (fun l : List Bool => l[j]?) hmid
      simpa [hj] using hg
    · rw [add_assoc]
      simpa using hlast
  · rintro ⟨h0, hmid, hlast⟩
    refine ⟨h0, congrArg₂ (· ++ ·) ?_ ?_⟩
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      rw [length_block] at hj
      simpa [hj] using hmid j hj
    · rw [← add_assoc, hlast]

/-- Any binary configuration with at most one `true` belongs to `evenShift`. -/
private theorem single_true_mem_evenShift (t : ℤ) :
    (fun i : ℤ => decide (i = t)) ∈ evenShift := by
  rw [mem_evenShift]
  rintro w ⟨k, rfl⟩ ⟨p, hblock⟩
  obtain ⟨hp0, _, hpl⟩ := (block_eq_flanked_false_iff _ p (2 * k + 1)).mp hblock
  simp only [decide_eq_true_eq] at hp0 hpl
  omega

/-- Weiss's even shift is not of finite type ([Weiss1973]; [BealPerrin1997]). -/
theorem evenShift_not_isSFT : ¬ evenShift.IsSFT := by
  rintro ⟨F, hEq⟩
  let M : ℕ := F.sup List.length
  let x : ℤ → Bool := fun i => decide (i = 0 ∨ i = 2 * M + 2)
  have hx_not : x ∉ evenShift := by
    rw [mem_evenShift]
    intro hx
    refine hx _ ⟨M, rfl⟩ ⟨0, (block_eq_flanked_false_iff x 0 (2 * M + 1)).mpr ?_⟩
    refine ⟨by simp [x], fun j hj => ?_, ?_⟩
    · simp only [x, decide_eq_false_iff_not, not_or]
      omega
    · simp only [x, zero_add, decide_eq_true_eq]
      right
      push_cast
      omega
  have hx_in : x ∈ Subshift.ofForbidden (F : Set (List Bool)) := by
    rw [Subshift.mem_ofForbidden]
    intro w hw ⟨k, hblock⟩
    have hwM : w.length ≤ M := Finset.le_sup (f := List.length) hw
    by_cases h0 : k ≤ 0 ∧ (0 : ℤ) < k + w.length
    · have hagree : block x k w.length = block (fun i : ℤ => decide (i = 0)) k w.length := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        rw [length_block] at hj
        simp only [getElem_block, x, show k + (j : ℤ) ≠ 2 * M + 2 by omega, or_false]
      have h0mem := single_true_mem_evenShift 0
      rw [hEq, Subshift.mem_ofForbidden] at h0mem
      exact h0mem w hw ⟨k, hagree.symm.trans hblock⟩
    · have hagree : block x k w.length =
          block (fun i : ℤ => decide (i = 2 * M + 2)) k w.length := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        rw [length_block] at hj
        simp only [getElem_block, x, show k + (j : ℤ) ≠ 0 by omega, false_or]
      have h2mem := single_true_mem_evenShift (2 * M + 2)
      rw [hEq, Subshift.mem_ofForbidden] at h2mem
      exact h2mem w hw ⟨k, hagree.symm.trans hblock⟩
  exact hx_not (hEq.symm ▸ hx_in)

/-- Forbidden words of `squareShift`: runs of `false` of non-square length flanked by `true`. -/
@[expose] def squareShiftForbidden : Set (List Bool) :=
  {w : List Bool | ∃ n : ℕ, (∀ r : ℕ, n ≠ r * r) ∧ w = true :: List.replicate n false ++ [true]}

/-- A non-sofic binary subshift: every maximal run of `false`s between two `true`s has
perfect-square length. -/
def squareShift : Subshift Bool :=
  Subshift.ofForbidden squareShiftForbidden

@[simp]
theorem mem_squareShift {x : ℤ → Bool} :
    x ∈ squareShift ↔ ∀ w ∈ squareShiftForbidden, ¬ OccursIn w x := by
  rw [squareShift, Subshift.mem_ofForbidden]

/-- `squareShift` is not sofic (its block language has infinitely many distinct follower sets). -/
theorem squareShift_not_isSofic : ¬ squareShift.IsSofic := by
  rw [Subshift.isSofic_iff_finite_range_leftQuotient]
  intro hfin
  have hinj : Function.Injective (fun k : ℕ =>
      squareShift.language.leftQuotient (true :: List.replicate k false)) := by
    intro k₁ k₂ hEq
    dsimp only at hEq
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this hEq.symm (Ne.symm hne) (by omega)
    let sq : ℕ := (k₂ + 1) * (k₂ + 1)
    let d : ℕ := sq - k₂
    have hk₂_le : k₂ ≤ sq := by
      dsimp only [sq]
      nlinarith
    let v : List Bool := List.replicate d false ++ [true]
    have hv_in : v ∈ squareShift.language.leftQuotient (true :: List.replicate k₂ false) := by
      rw [Language.mem_leftQuotient]
      let x : ℤ → Bool := fun i => decide (i = 0 ∨ i = sq + 1)
      have hx_mem : x ∈ squareShift := by
        rw [mem_squareShift]
        rintro w ⟨n, hnsq, rfl⟩ ⟨p, hblock⟩
        obtain ⟨hp0, _, hpl⟩ := (block_eq_flanked_false_iff x p n).mp hblock
        simp only [x, decide_eq_true_eq] at hp0 hpl
        exact hnsq (k₂ + 1) (by omega)
      refine ⟨x, hx_mem, 0, ?_⟩
      have hconcat : (true :: List.replicate k₂ false) ++ v =
          true :: List.replicate sq false ++ [true] := by
        simp only [v, List.cons_append, ← List.append_assoc, ← List.replicate_add]
        rw [show k₂ + d = sq from Nat.add_sub_of_le hk₂_le]
      rw [hconcat]
      refine (block_eq_flanked_false_iff x 0 sq).mpr ⟨by simp [x], fun j hj => ?_, ?_⟩
      · simp only [x, decide_eq_false_iff_not, not_or]
        omega
      · simp only [x, zero_add, decide_eq_true_eq]
        right
        omega
    rw [← hEq, Language.mem_leftQuotient] at hv_in
    obtain ⟨x, hx, k, hblock⟩ := hv_in
    have hconcat : (true :: List.replicate k₁ false) ++ v =
        true :: List.replicate (k₁ + d) false ++ [true] := by
      simp only [v, List.cons_append, ← List.append_assoc, ← List.replicate_add]
    rw [hconcat] at hblock
    have hnot_sq : ∀ r : ℕ, k₁ + d ≠ r * r := by
      intro r hr
      have hd_add : d + k₂ = (k₂ + 1) * (k₂ + 1) := Nat.sub_add_cancel hk₂_le
      have hlo : k₂ * k₂ < k₁ + d := by nlinarith
      have hhi : k₁ + d < (k₂ + 1) * (k₂ + 1) := by omega
      have hgt : k₂ < r := by nlinarith
      have hlt' : r < k₂ + 1 := by nlinarith
      omega
    exact (mem_squareShift.mp hx) _ ⟨k₁ + d, hnot_sq, rfl⟩ ⟨k, hblock⟩
  have hinf : Set.Infinite (Set.range fun k : ℕ =>
      squareShift.language.leftQuotient (true :: List.replicate k false)) :=
    Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset fun _ ⟨k, hk⟩ => ⟨true :: List.replicate k false, hk⟩)

/-! ### Checked boundary witnesses -/

-- `Subshift.fullShift ℕ` is an SFT (hence sofic by `Subshift.IsSFT.isSofic` without
-- `[Finite ℕ]`), yet cannot be a 1-block image of any subshift over a finite alphabet, witnessing
-- that `[Finite A]` is essential in Weiss's factor characterizations while unnecessary for
-- `IsSFT.isSofic` and `IsSofic` itself.
private example :
    (Subshift.fullShift ℕ).IsSofic ∧
      ¬ ∃ (B : Type) (_ : Finite B) (Y : Subshift B) (π : B → ℕ),
          (π ∘ ·) '' (Y : Set (ℤ → B)) = (Subshift.fullShift ℕ : Set (ℤ → ℕ)) := by
  refine ⟨Subshift.IsSFT.isSofic ⟨∅, by ext x; simp [Subshift.mem_ofForbidden]⟩, ?_⟩
  · rintro ⟨B, _, Y, π, himg⟩
    have hsurj : Function.Surjective π := fun n => by
      have hmem : (fun _ : ℤ => n) ∈ (π ∘ ·) '' (Y : Set (ℤ → B)) := by
        rw [himg]
        exact Subshift.mem_fullShift _
      obtain ⟨y, _, hy⟩ := hmem
      exact ⟨y 0, congrFun hy 0⟩
    exact Set.infinite_univ (hsurj.range_eq ▸ Set.finite_range π)

end Cslib.SymbolicDynamics
