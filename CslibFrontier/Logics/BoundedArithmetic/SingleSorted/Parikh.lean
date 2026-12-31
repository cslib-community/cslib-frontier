/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.Basic
public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Models
public import Mathlib.ModelTheory.Substructures
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Single-Sorted and Two-Sorted Parikh's Theorem

This module proves Parikh's theorem for both single-sorted bounded arithmetic (`S^i_2(R)`,
`T^i_2(R)`, and any cut-closed theory extending `BASIC`) via first-order compactness and
downward-closed polynomial cuts, and two-sorted bounded arithmetic (`V^i`, [CookNguyen2010],
§5C Theorem 5.24) via ultraproducts and polynomial cuts of `ViModel`.

## Main definitions & results

* `IsDownwardClosed`, `IsCutClosed`: downward-closed substructures and cut-closed `L_{S_2}(R)`
  theories.
* `realize_bounded_cut_iff`: absoluteness of bounded `L_{S_2}(R)` formulas on downward-closed cuts.
* `isCutClosed_basicRelTheory`, `isCutClosed_s2RelTheory`, `isCutClosed_t2RelTheory`: cut closure
  of `BASIC`, `S^i_2(R)`, and `T^i_2(R)`.
* `parikh_singleSorted`: single-sorted Parikh's theorem for any cut-closed theory `T ⊇ BASIC`.
* `parikh_twoSorted_str`, `parikh_twoSorted_num`: two-sorted Parikh's theorem for string and
  number witnesses over `ViModel`.

## References

* R. Parikh, *Existence and Feasibility in Arithmetic*, J. Symbolic Logic 36 (1971), 494-508;
  S. R. Buss, *Bounded Arithmetic* (1986), §4.7; [S. Cook and P. Nguyen, *Logical Foundations of
  Proof Complexity*][CookNguyen2010] (Sept. 3, 2008 draft), §5C Theorem 5.24; [E. Jeřábek, *Dual
  Weak Pigeonhole Principle, Boolean Complexity, and Derandomization*][Jerabek2004], Prop. 0.1.
* Direct repository dependencies and references:
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`) and
    `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
    `cc40325c6eb885d36fc476337a7fc609326ccc66` (reused read-only for `L2Interp`,
    `BoundedFormula2`, `L2NumTerm`, `ViModel`, and `Env`).
-/

namespace Cslib.Logic.BoundedArithmetic.SingleSorted

open FirstOrder Language Cslib.Logic.FO

/-! ### 1. Single-Sorted Parikh's Theorem via Compactness and Polynomial Cuts -/

public section

/-- A substructure `I` of an `L_{S_2}(R)`-structure `M` is downward closed under `≤`. -/
@[expose] def IsDownwardClosed {R : ℕ → Type} {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) : Prop :=
  ∀ x : M, x ∈ I → ∀ y : M, leRel (R := R) y x → y ∈ I
/-- `T` is cut closed if every downward-closed substructure of a model of `T` models `T`. -/
@[expose] def IsCutClosed {R : ℕ → Type} (T : (ls2RelLang R).Theory) : Prop :=
  ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
    ∀ (I : (ls2RelLang R).Substructure M), IsDownwardClosed I → (I : Type) ⊨ T

section SingleSortedParikh
variable {R : ℕ → Type}
local notation:max "z₀" => zVal (R := R)
local infix:50 " ≤ₘ " => leRel (R := R)

private lemma cut_term_val {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) {α n} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (v : α → I) (xs : Fin n → I) :
    ((t.realize (Sum.elim v xs : α ⊕ Fin n → I) : I) : M) =
      t.realize (Sum.elim (fun a => (v a : M)) (fun j => (xs j : M))) :=
  (HomClass.realize_term I.subtype (t := t) (v := Sum.elim v xs)).symm.trans
    (congrArg t.realize (funext fun | .inl _ => rfl | .inr _ => rfl))

/-- **Bounded-formula absoluteness on downward-closed cuts**. -/
theorem realize_bounded_cut_iff {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) (hI : IsDownwardClosed I)
    {s i α n} {φ : (ls2RelLang R).BoundedFormula α n}
    (hφ : HasBoundedRank R s i φ) (v : α → I) (xs : Fin n → I) :
    φ.Realize v xs ↔ φ.Realize (fun a => (v a : M)) (fun j => (xs j : M)) := by
  have hLe (a b : I) : leRel (R := R) a b ↔ (a : M) ≤ₘ (b : M) :=
    ((funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl : I.subtype ∘ ![a, b] = ![a.val, b.val]) ▸
      I.subtype.map_rel (LS2Rel.le : (ls2RelLang R).Relations 2) ![a, b]).symm
  have hSnoc {m} (ys : Fin m → I) (a : I) :
      (fun j : Fin (m + 1) => ((Fin.snoc (α := fun _ => I) ys a j : I) : M)) =
        Fin.snoc (α := fun _ => M) (fun j => (ys j : M)) a.val :=
    funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j
  have hBAll {m β} (v' : β → I) (xs' : Fin m → I) (t : (ls2RelLang R).Term (β ⊕ Fin m))
      {ψ : (ls2RelLang R).BoundedFormula β (m + 1)}
      (h : ∀ a : I, ψ.Realize v' (Fin.snoc xs' a) ↔
        ψ.Realize (fun u => (v' u : M)) (Fin.snoc (fun j => (xs' j : M)) a.val)) :
      (ls2BAll t ψ).Realize v' xs' ↔
        (ls2BAll t ψ).Realize (fun u => (v' u : M)) (fun j => (xs' j : M)) := by
    simp only [realize_ls2BAll, ← cut_term_val I t v' xs']
    exact ⟨fun H a ha => (h ⟨a, hI _ (t.realize (Sum.elim v' xs')).property a ha⟩).mp
        (H _ ((hLe _ _).mpr ha)), fun H a ha => (h a).mpr (H a.val ((hLe _ _).mp ha))⟩
  induction hφ with
  | falsum => rfl
  | equal _ _ =>
    simp only [BoundedFormula.realize_bdEqual]
    rw [Subtype.ext_iff, cut_term_val, cut_term_val]
  | rel r ts =>
    change Structure.RelMap r _ ↔ Structure.RelMap r _
    exact (funext fun j => (cut_term_val I (ts j) v xs).symm :
      (fun j => (ts j).realize _) = I.subtype ∘ _) ▸ (I.subtype.map_rel r _).symm
  | imp _ _ ih1 ih2 => simp only [BoundedFormula.realize_imp, ih1 v xs, ih2 v xs]
  | sbAll t _ ih =>
    exact hBAll v xs (ls2Len t) fun a => by simpa only [hSnoc] using ih v (Fin.snoc xs a)
  | bAll t _ ih => exact hBAll v xs t fun a => by simpa only [hSnoc] using ih v (Fin.snoc xs a)
  | of_flip _ ih | of_succ _ ih => exact ih v xs

/-- `BASIC` is cut closed (in fact, universal). -/
theorem isCutClosed_basicRelTheory (R : ℕ → Type) : IsCutClosed (basicRelTheory R) :=
  fun _ _ _ I _ =>
    have : (basicRelTheory R).IsUniversal := isUniversal_basicRelTheory R
    Theory.IsUniversal.models_of_embedding I.subtype

private lemma isCutClosed_indScheme (i : ℕ)
    (ax : ∀ {k}, (ls2RelLang R).Formula (Unit ⊕ Fin k) → (ls2RelLang R).Sentence)
    (fL fR : ∀ {N : Type} [(ls2RelLang R).Structure N], N → N)
    (hAx : ∀ {N : Type} [(ls2RelLang R).Structure N] {k}
      (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)),
      N ⊨ ax φ ↔ ∀ p : Fin k → N, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
        (∀ x : N, φ.Realize (Sum.elim (fun _ => fL x) p) → φ.Realize (Sum.elim (fun _ => fR x) p)) →
        ∀ y : N, φ.Realize (Sum.elim (fun _ => y) p))
    (hMapL : ∀ {N : Type} [(ls2RelLang R).Structure N] (I : (ls2RelLang R).Substructure N)
      (x : I), ((fL x : I) : N) = fL x.val)
    (hMapR : ∀ {N : Type} [(ls2RelLang R).Structure N] (I : (ls2RelLang R).Substructure N)
      (x : I), ((fR x : I) : N) = fR x.val)
    (hLeLR : ∀ {N : Type} [(ls2RelLang R).Structure N] [N ⊨ basicRelTheory R] (x : N), fL x ≤ₘ fR x)
    (hLeId : ∀ {N : Type} [(ls2RelLang R).Structure N] [N ⊨ basicRelTheory R] (x : N), x ≤ₘ fR x) :
    IsCutClosed (sigmaBSchemeTheory R i ax) := by
  intro M _ hM I hI
  have hB : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  refine Theory.Model.union (isCutClosed_basicRelTheory R M hB I hI) ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, hAx]
  intro p h0 hstep y
  have hAt (a : I) : φ.Realize (Sum.elim (fun _ => a) p) ↔
      φ.Realize (Sum.elim (fun _ => (a : M)) (fun j => (p j : M))) :=
    (realize_bounded_cut_iff I hI hφ (Sum.elim (fun _ => a) p) default).trans
      (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
        (funext fun | .inl _ => rfl | .inr _ => rfl) (Subsingleton.elim _ _)))
  let φ' : (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) :=
    ls2LeBD (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr 0))) ⟹
      Formula.relabel (Sum.map id Fin.succ) φ
  have hG (u : M) : φ'.Realize (Sum.elim (fun _ => u) (Fin.cons y.val fun j => (p j : M))) ↔
      (u ≤ₘ y.val → φ.Realize (Sum.elim (fun _ => u) fun j => (p j : M))) := by
    rw [Formula.Realize]
    fo_simp [φ', Formula.relabel]
    exact imp_congr_right fun _ => iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
      (funext fun | .inl () => rfl | .inr _ => by simp [Fin.cons_succ]) (Subsingleton.elim _ _))
  have hz : ((zVal (R := R) : I) : M) = z₀ :=
    (I.subtype.map_fun LS2Func.zero Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))
  have hIndM := (hAx φ').mp ((Theory.model_iff _).mp hM _
    (Set.mem_union_right _ ⟨k + 1, φ', .imp (.rel _ _) (hφ.relabel _), rfl⟩))
  exact (hAt y).mpr ((hG y.val).mp (hIndM (Fin.cons y.val fun j => (p j : M))
    ((hG _).mpr fun _ => hz ▸ (hAt (zVal (R := R))).mp h0)
    (fun x hx => (hG _).mpr fun hRy => by
      have hxI : x ∈ I := hI y.val y.property x (basic_le_trans (hLeId x) hRy)
      have hLI := (hAt (fL ⟨x, hxI⟩)).mpr
        (hMapL I ⟨x, hxI⟩ ▸ (hG _).mp hx (basic_le_trans (hLeLR x) hRy))
      exact hMapR I ⟨x, hxI⟩ ▸ (hAt (fR ⟨x, hxI⟩)).mp (hstep ⟨x, hxI⟩ hLI)) y.val)
    (basic_le_refl y.val))

/-- `S^i_2(R)` is cut closed for every `i : ℕ`. -/
theorem isCutClosed_s2RelTheory (R : ℕ → Type) (i : ℕ) : IsCutClosed (s2RelTheory R i) :=
  isCutClosed_indScheme i pindAxiom (fun x => halfVal (R := R) x) id realize_pindAxiom
    (fun I x => (I.subtype.map_fun LS2Func.half ![x]).trans
      (congrArg (Structure.funMap (L := ls2RelLang R) LS2Func.half) (funext fun | ⟨0, _⟩ => rfl)))
    (fun _ _ => rfl) basic_half_le basic_le_refl

/-- `T^i_2(R)` is cut closed for every `i : ℕ`. -/
theorem isCutClosed_t2RelTheory (R : ℕ → Type) (i : ℕ) : IsCutClosed (t2RelTheory R i) :=
  isCutClosed_indScheme i indAxiom id (fun x => sVal (R := R) x) realize_indAxiom (fun _ _ => rfl)
    (fun I x => (I.subtype.map_fun LS2Func.succ ![x]).trans
      (congrArg (Structure.funMap (L := ls2RelLang R) LS2Func.succ) (funext fun | ⟨0, _⟩ => rfl)))
    (fun x => basic_le_succ_of_le (basic_le_refl x))
    (fun x => basic_le_succ_of_le (basic_le_refl x))

private lemma polyCut_fun_mem {m} {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    (x : Fin m → M) {n : ℕ} (f : (ls2RelLang R).Functions n) (v : Fin n → M)
    (hv : ∀ i, ∃ t : (ls2RelLang R).Term (Fin m), v i ≤ₘ t.realize x) :
    ∃ t : (ls2RelLang R).Term (Fin m), Structure.funMap (L := ls2RelLang R) f v ≤ₘ t.realize x := by
  let P (a : M) := ∃ t : (ls2RelLang R).Term (Fin m), a ≤ₘ t.realize x
  have h1 (g : (ls2RelLang R).Functions 1) (hm : ∀ a b : M, a ≤ₘ b →
      Structure.funMap (L := ls2RelLang R) g ![a] ≤ₘ Structure.funMap (L := ls2RelLang R) g ![b])
      (w : Fin 1 → M) (hw : ∀ i, P (w i)) : P (Structure.funMap (L := ls2RelLang R) g w) :=
    let ⟨t, ht⟩ := hw 0
    ⟨Term.func g ![t], (funext fun | ⟨0, _⟩ => rfl : w = ![w 0]) ▸
      (Term.realize_func (v := x) (f := g) (ts := ![t]) ▸
        (funext fun | ⟨0, _⟩ => rfl : (fun i => (![t] i).realize x) = ![t.realize x]) ▸
          hm _ _ ht)⟩
  have h2 (g : (ls2RelLang R).Functions 2) (hm : ∀ a₁ a₂ b₁ b₂ : M, a₁ ≤ₘ a₂ → b₁ ≤ₘ b₂ →
      Structure.funMap (L := ls2RelLang R) g ![a₁, b₁] ≤ₘ
        Structure.funMap (L := ls2RelLang R) g ![a₂, b₂])
      (w : Fin 2 → M) (hw : ∀ i, P (w i)) : P (Structure.funMap (L := ls2RelLang R) g w) :=
    let ⟨t₁, h₁⟩ := hw 0
    let ⟨t₂, h₂⟩ := hw 1
    ⟨Term.func g ![t₁, t₂], (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl : w = ![w 0, w 1]) ▸
      (Term.realize_func (v := x) (f := g) (ts := ![t₁, t₂]) ▸
        (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl :
          (fun i => (![t₁, t₂] i).realize x) = ![t₁.realize x, t₂.realize x]) ▸
          hm _ _ _ _ h₁ h₂)⟩
  cases f with
  | zero => exact ⟨ls2Zero, by
      rw [realize_ls2Zero, Subsingleton.elim v Fin.elim0]
      exact basic_le_refl _⟩
  | succ => exact h1 LS2Func.succ (fun a b h => by
      change sVal (R := R) a ≤ₘ sVal (R := R) b
      rw [← basic_add_one (R := R) a, ← basic_add_one (R := R) b]
      exact basic_add_le_add h (basic_le_refl _)) v hv
  | half => exact h1 LS2Func.half (fun _ _ => basic_half_mono) v hv
  | len => exact h1 LS2Func.len (fun _ _ => basic_len_mono) v hv
  | add => exact h2 LS2Func.add (fun _ _ _ _ => basic_add_le_add) v hv
  | mul => exact h2 LS2Func.mul (fun _ _ _ _ => basic_mul_le_mul) v hv
  | smash => exact h2 LS2Func.smash (fun _ _ _ _ => basic_smash_le_smash) v hv

private def polyCutSubstructure {m} {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    (x : Fin m → M) : (ls2RelLang R).Substructure M where
  carrier := { a : M | ∃ t : (ls2RelLang R).Term (Fin m), a ≤ₘ t.realize x }
  fun_mem := fun {_} f v hv => polyCut_fun_mem x f v hv

private def parikhNegSent {m} (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit))
    (t : (ls2RelLang R).Term (Fin m)) : (ls2RelLang R)[[Fin m]].Sentence :=
  ∼(∃' ((((ls2RelLang R).lhomWithConstants (Fin m)).onBoundedFormula
    (ls2LeBD (Term.var (Sum.inr 0)) (t.relabel Sum.inl) ⊓
      BoundedFormula.relabel (Sum.elim Sum.inl (fun _ => Sum.inr 0)) φ)).subst
        fun i => ((ls2RelLang R).con i).term))

private lemma realize_parikhNegSent {m} {M : Type} [(ls2RelLang R).Structure M]
    [(ls2RelLang R)[[Fin m]].Structure M]
    [((ls2RelLang R).lhomWithConstants (Fin m)).IsExpansionOn M]
    (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit)) (t : (ls2RelLang R).Term (Fin m)) :
    M ⊨ parikhNegSent φ t ↔
      ¬ ∃ y : M, y ≤ₘ (t.realize fun i => ((ls2RelLang R).con i : M)) ∧
        φ.Realize (Sum.elim (fun i => ((ls2RelLang R).con i : M)) (fun _ => y)) := by
  simp only [parikhNegSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula,
    BoundedFormula.realize_inf, realize_ls2LeBD, BoundedFormula.realize_relabel,
    Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  exact not_congr (exists_congr fun y => and_congr
    (iff_of_eq (congrArg (y ≤ₘ ·) (congrArg t.realize (funext fun _ => by simp))))
    (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun
      | .inl _ => by simp | .inr () => by simp [Fin.snoc]) (Subsingleton.elim _ _))))

private lemma parikh_singleSorted_finSat {m} (T : (ls2RelLang R).Theory)
    (hBasic : basicRelTheory R ⊆ T) (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit))
    (hno : ∀ t : (ls2RelLang R).Term (Fin m), ∃ (M : Type) (_ : (ls2RelLang R).Structure M),
      M ⊨ T ∧ ∃ x : Fin m → M, ∀ y : M, y ≤ₘ t.realize x → ¬ φ.Realize (Sum.elim x (fun _ => y))) :
    (((ls2RelLang R).lhomWithConstants (Fin m)).onTheory T ∪
      Set.range (parikhNegSent φ)).IsFinitelySatisfiable := by
  classical
  let Lc := (ls2RelLang R).lhomWithConstants (Fin m)
  intro F hF
  let Fneg := F.filter (· ∉ Lc.onTheory T)
  have hEx : ∀ ψ ∈ Fneg, ∃ t : (ls2RelLang R).Term (Fin m), parikhNegSent φ t = ψ :=
    fun _ hψ => (hF (Finset.mem_filter.mp hψ).1).resolve_left (Finset.mem_filter.mp hψ).2
  let terms := Fneg.attach.toList.map fun s => Classical.choose (hEx s.val s.property)
  obtain ⟨M, hS, hMT, x, hFail⟩ := hno (terms.foldr ls2Add ls2Zero)
  let _ : (ls2RelLang R).Structure M := hS
  have : M ⊨ basicRelTheory R := Theory.Model.mono hMT hBasic
  have : Nonempty M := ⟨z₀⟩
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure x
  let _ : (ls2RelLang R)[[Fin m]].Structure M := (ls2RelLang R).withConstantsStructure (Fin m)
  have : Lc.IsExpansionOn M := (ls2RelLang R).withConstants_expansion (Fin m)
  have hLeSum (l : List ((ls2RelLang R).Term (Fin m))) (t : (ls2RelLang R).Term (Fin m))
      (ht : t ∈ l) : t.realize x ≤ₘ (l.foldr ls2Add ls2Zero).realize x := by
    induction l with
    | nil => cases ht
    | cons _ _ ih =>
      simp only [List.foldr_cons, realize_ls2Add]
      exact (List.mem_cons.mp ht).elim (fun h => h ▸ basic_le_add_right _ _) (fun h =>
        basic_le_trans (ih h) (basic_add_comm (R := R) (M := M) _ _ ▸ basic_le_add_right _ _))
  have : M ⊨ (F : (ls2RelLang R)[[Fin m]].Theory) := ⟨fun ψ hψ => by
    by_cases hIn : ψ ∈ Lc.onTheory T
    · exact (Theory.model_iff _).mp ((LHom.onTheory_model Lc T).mpr hMT) ψ hIn
    · have hmem : ψ ∈ Fneg := Finset.mem_filter.mpr ⟨hψ, hIn⟩
      rw [← Classical.choose_spec (hEx ψ hmem), realize_parikhNegSent]
      rintro ⟨y, hyt, hφy⟩
      exact hFail y (basic_le_trans hyt (hLeSum terms _
        (List.mem_map.mpr ⟨⟨ψ, hmem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))) hφy⟩
  exact ⟨Theory.ModelType.of (F : (ls2RelLang R)[[Fin m]].Theory) M⟩

/-- **Single-Sorted Parikh's Theorem** (Parikh 1971; Buss 1986, §4.7; [Jerabek2004], Prop. 0.1):
every bounded `∀ x⃗ ∃ y, φ(x⃗, y)` provable in a cut-closed `T ⊇ BASIC` has a term bound `t(x⃗)`. -/
theorem parikh_singleSorted {m} (T : (ls2RelLang R).Theory) (hBasic : basicRelTheory R ⊆ T)
    (hCut : IsCutClosed T) (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit)) (hφ : IsBoundedFormula φ)
    (hAll : ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
      ∀ x : Fin m → M, ∃ y : M, φ.Realize (Sum.elim x (fun _ => y))) :
    ∃ t : (ls2RelLang R).Term (Fin m),
      ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
        ∀ x : Fin m → M, ∃ y : M, y ≤ₘ t.realize x ∧ φ.Realize (Sum.elim x (fun _ => y)) := by
  classical
  by_contra hno
  push Not at hno
  let Lc := (ls2RelLang R).lhomWithConstants (Fin m)
  let T' : (ls2RelLang R)[[Fin m]].Theory := Lc.onTheory T ∪ Set.range (parikhNegSent φ)
  obtain ⟨M⟩ := (Theory.isSatisfiable_iff_isFinitelySatisfiable (T := T')).mpr
    (parikh_singleSorted_finSat T hBasic φ hno)
  let _ : (ls2RelLang R).Structure M := Lc.reduct M
  have : Lc.IsExpansionOn M := LHom.isExpansionOn_reduct Lc M
  have hMT : (M : Type) ⊨ T :=
    (LHom.onTheory_model Lc T).mp (Theory.Model.mono M.is_model Set.subset_union_left)
  have : (M : Type) ⊨ basicRelTheory R := Theory.Model.mono hMT hBasic
  let x : Fin m → M := fun i => ((ls2RelLang R).con i : M)
  let I := polyCutSubstructure (R := R) x
  have hI : IsDownwardClosed I := fun _ ⟨t, ht⟩ _ hyx => ⟨t, basic_le_trans hyx ht⟩
  let xI : Fin m → I := fun i => ⟨x i, Term.var i, basic_le_refl _⟩
  obtain ⟨yI, hφyI⟩ := hAll I (hCut M hMT I hI) xI
  obtain ⟨r, hr⟩ := hφ
  have hφyM : φ.Realize (Sum.elim x (fun _ => (yI : M))) := by
    have h := (realize_bounded_cut_iff I hI hr (Sum.elim xI (fun _ => yI)) default).mp hφyI
    have heq : Sum.elim x (fun _ : Unit => (yI : M)) =
        fun a => ((Sum.elim xI (fun _ => yI) a : I) : M) := funext fun a => by cases a <;> rfl
    rw [Formula.Realize]
    exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) heq (Subsingleton.elim _ _))).mpr h
  obtain ⟨t, hyt⟩ := yI.property
  exact ((realize_parikhNegSent φ t).mp
    ((Theory.model_iff T').mp M.is_model _ (Set.mem_union_right _ ⟨t, rfl⟩))) ⟨yI, hyt, hφyM⟩
end SingleSortedParikh

end

/-! ### 2. Two-Sorted Parikh's Theorem via `ViModel` Ultraproducts ([CookNguyen2010], §5C) -/

section TwoSortedParikh
open Filter
section UltraVi
variable {ι : Type} (u : Ultrafilter ι)
abbrev uMk {A : ι → Type} (f : ∀ a, A a) : (u : Filter ι).Product A :=
  Quotient.mk ((u : Filter ι).productSetoid A) f
@[elab_as_elim] lemma uInd {A : ι → Type} {P : (u : Filter ι).Product A → Prop}
    (x : (u : Filter ι).Product A) (h : ∀ f, P (uMk u f)) : P x :=
  Quotient.inductionOn (s := (u : Filter ι).productSetoid A) x h
@[elab_as_elim] lemma uInd₂ {A B : ι → Type}
    {P : (u : Filter ι).Product A → (u : Filter ι).Product B → Prop}
    (x : (u : Filter ι).Product A) (y : (u : Filter ι).Product B)
    (h : ∀ f g, P (uMk u f) (uMk u g)) : P x y :=
  Quotient.inductionOn₂ (s₁ := (u : Filter ι).productSetoid A)
    (s₂ := (u : Filter ι).productSetoid B) x y h
abbrev uLift2 {A B C : ι → Type} (op : ∀ a, A a → B a → C a) :
    (u : Filter ι).Product A → (u : Filter ι).Product B → (u : Filter ι).Product C :=
  Quotient.lift₂ (fun f g => uMk u fun a => op a (f a) (g a))
    (fun _ _ _ _ hf hg => Quotient.sound <| (hf.and hg).mono fun a ⟨h1, h2⟩ =>
      congrArg₂ (op a) h1 h2)
abbrev uRel2 {A B : ι → Type} (rel : ∀ a, A a → B a → Prop) :
    (u : Filter ι).Product A → (u : Filter ι).Product B → Prop :=
  Quotient.lift₂ (fun f g => ∀ᶠ a in u, rel a (f a) (g a))
    (fun _ _ _ _ hf hg => propext <| eventually_congr <| (hf.and hg).mono fun _ ⟨h1, h2⟩ => by
      rw [h1, h2])
abbrev uL2 (M : ι → L2Interp.{0}) : L2Interp.{0} where
  Num := (u : Filter ι).Product (fun a => (M a).Num)
  Str := (u : Filter ι).Product (fun a => (M a).Str)
  zero := uMk u fun a => (M a).zero
  one := uMk u fun a => (M a).one
  add := uLift2 u fun a => (M a).add
  mul := uLift2 u fun a => (M a).mul
  le := uRel2 u fun a => (M a).le
  len := Quotient.lift (fun f => uMk u fun a => (M a).len (f a))
    (fun _ _ hf => Quotient.sound <| hf.mono fun a h => congrArg (M a).len h)
  bit := uRel2 u fun a => (M a).bit
lemma ultra_lt_iff (M : ι → L2Interp.{0}) (f g : ∀ a, (M a).Num) :
    (uL2 u M).lt (uMk u f) (uMk u g) ↔ ∀ᶠ a in u, (M a).lt (f a) (g a) :=
  (and_congr_right fun _ => (not_congr (Quotient.eq (r := (u : Filter ι).productSetoid _))).trans
    Ultrafilter.eventually_not.symm).trans eventually_and.symm
abbrev uSortMk (M : ι → L2Interp.{0}) :
    ∀ {s : Sort2}, (∀ a, SortCarrier (M a).Num (M a).Str s) →
      SortCarrier (uL2 u M).Num (uL2 u M).Str s
  | .num, f => uMk u f | .str, f => uMk u f
def envMk (M : ι → L2Interp.{0}) {Γ} (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    Env (uL2 u M).Num (uL2 u M).Str Γ := ⟨fun v => uSortMk u M fun a => ρa a v⟩
lemma envMk_cons (M : ι → L2Interp.{0}) {Γ s}
    (f : ∀ a, SortCarrier (M a).Num (M a).Str s) (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    (ScopedEnv.cons (uSortMk u M f) (envMk u M ρa) : Env (uL2 u M).Num (uL2 u M).Str (s :: Γ)) =
      envMk u M (fun a => (ScopedEnv.cons (f a) (ρa a) : Env (M a).Num (M a).Str (s :: Γ))) := by
  ext s0 v
  cases v with | here => rfl | there _ => cases s0 <;> rfl
noncomputable def envProj (M : ι → L2Interp.{0}) {Γ}
    (ρ : Env (uL2 u M).Num (uL2 u M).Str Γ) (a : ι) : Env (M a).Num (M a).Str Γ :=
  ⟨fun {s} v => match s with | .num => Quotient.out (ρ v) a | .str => Quotient.out (ρ v) a⟩
lemma envMk_envProj (M : ι → L2Interp.{0}) {Γ} (ρ : Env (uL2 u M).Num (uL2 u M).Str Γ) :
    envMk u M (envProj u M ρ) = ρ := by
  ext s v
  cases s <;> exact Quotient.out_eq (ρ v)
lemma envMk_eval2 (M : ι → L2Interp.{0}) {Γ} (t : L2NumTerm Γ)
    (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    t.eval2 (uL2 u M) (envMk u M ρa) = uMk u (fun a => t.eval2 (M a) (ρa a)) := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb =>
    simp only [L2NumTerm.eval2, iha, ihb]
    rfl
lemma ultra_bAll_iff {A : ι → Type} [∀ a, Nonempty (A a)]
    {B P : (u : Filter ι).Product A → Prop} {Ba Pa : ∀ a, A a → Prop}
    (hB : ∀ f : ∀ a, A a, B (uMk u f) ↔ ∀ᶠ a in u, Ba a (f a))
    (hP : ∀ f : ∀ a, A a, P (uMk u f) ↔ ∀ᶠ a in u, Pa a (f a)) :
    (∀ x, B x → P x) ↔ ∀ᶠ a in u, ∀ x : A a, Ba a x → Pa a x := by
  classical
  refine ⟨fun h => by_contra fun hn => ?_, fun h x =>
    uInd u x fun f hf => (hP f).mpr ((h.and ((hB f).mp hf)).mono fun a ⟨ha, hfa⟩ => ha (f a) hfa)⟩
  rw [← Ultrafilter.eventually_not] at hn
  let f a := if hex : ∃ x, Ba a x ∧ ¬ Pa a x then Classical.choose hex else Classical.arbitrary _
  have h1 : ∀ᶠ a in u, Ba a (f a) ∧ ¬ Pa a (f a) := hn.mono fun a ha => by
    push Not at ha
    simpa only [f, ha, ↓reduceDIte] using Classical.choose_spec ha
  have h2 := (hP f).mp (h (uMk u f) ((hB f).mpr (h1.mono fun _ h => h.1)))
  exact ((h1.and h2).mono fun _ ⟨⟨_, hnp⟩, hp⟩ => hnp hp).exists.elim fun _ h => h
lemma ultra_bEx_iff {A : ι → Type} [∀ a, Nonempty (A a)]
    {B P : (u : Filter ι).Product A → Prop} {Ba Pa : ∀ a, A a → Prop}
    (hB : ∀ f : ∀ a, A a, B (uMk u f) ↔ ∀ᶠ a in u, Ba a (f a))
    (hP : ∀ f : ∀ a, A a, P (uMk u f) ↔ ∀ᶠ a in u, Pa a (f a)) :
    (∃ x, B x ∧ P x) ↔ ∀ᶠ a in u, ∃ x : A a, Ba a x ∧ Pa a x := by
  rw [← not_iff_not, not_exists, ← Ultrafilter.eventually_not]
  simp only [not_and, not_exists]
  exact ultra_bAll_iff u hB fun f => (not_congr (hP f)).trans Ultrafilter.eventually_not.symm
lemma realize_uL2 (M : ι → L2Interp.{0}) [∀ a, Nonempty (M a).Num] [∀ a, Nonempty (M a).Str] :
    ∀ {Γ} (φ : BoundedFormula2 Γ) (ρa : ∀ a, Env (M a).Num (M a).Str Γ),
      φ.Realize (uL2 u M) (envMk u M ρa) ↔ ∀ᶠ a in u, φ.Realize (M a) (ρa a)
  | _, .eqNum a b, ρa =>
    (iff_of_eq (congrArg₂ Eq (envMk_eval2 u M a ρa) (envMk_eval2 u M b ρa))).trans
      (Quotient.eq (r := (u : Filter ι).productSetoid _))
  | _, .leNum a b, ρa =>
    iff_of_eq (congrArg₂ (uL2 u M).le (envMk_eval2 u M a ρa) (envMk_eval2 u M b ρa))
  | _, .bit _ a, ρa => iff_of_eq (congrArg ((uL2 u M).bit _) (envMk_eval2 u M a ρa))
  | _, .eqStr _ _, _ => Quotient.eq (r := (u : Filter ι).productSetoid _)
  | _, .not φ, ρa => (not_congr (realize_uL2 M φ ρa)).trans Ultrafilter.eventually_not.symm
  | _, .and φ ψ, ρa =>
    (and_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans eventually_and.symm
  | _, .or φ ψ, ρa =>
    (or_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans Ultrafilter.eventually_or.symm
  | _, .imp φ ψ, ρa =>
    (imp_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans Ultrafilter.eventually_imp.symm
  | _, .bAllNum t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bAll_iff u (fun f => ultra_lt_iff u M f _)
      (fun f => (envMk_cons (s := .num) u M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bExNum t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bEx_iff u (fun f => ultra_lt_iff u M f _)
      (fun f => (envMk_cons (s := .num) u M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bAllStr t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bAll_iff u (fun _ => Iff.rfl)
      (fun f => (envMk_cons (s := .str) u M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bExStr t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bEx_iff u (fun _ => Iff.rfl)
      (fun f => (envMk_cons (s := .str) u M f ρa).symm ▸ realize_uL2 M φ _)
private lemma ultraViModel_b12 {i} (M : ι → ViModel.{0} i)
    {x : (uL2 u (fun a => (M a).toL2Interp)).Num}
    (hne : x ≠ (uL2 u (fun a => (M a).toL2Interp)).zero) :
    ∃ y : (uL2 u (fun a => (M a).toL2Interp)).Num,
      (uL2 u (fun a => (M a).toL2Interp)).le y x ∧
      (uL2 u (fun a => (M a).toL2Interp)).add y (uL2 u (fun a => (M a).toL2Interp)).one = x :=
  uInd u x (fun f hne => by
    classical
    have hne' : ∀ᶠ a in u, f a ≠ (M a).zero :=
      Ultrafilter.eventually_not.mpr fun heq => hne (Quotient.sound heq)
    let g a := if h : f a ≠ (M a).zero then Classical.choose ((M a).b12 h) else (M a).zero
    exact ⟨uMk u g,
      hne'.mono fun a ha => by simpa only [g, dite_eq_left_of_eq_true (eq_true ha)] using
        (Classical.choose_spec ((M a).b12 ha)).1,
      Quotient.sound (hne'.mono fun a ha => by
        simpa only [g, dite_eq_left_of_eq_true (eq_true ha)] using
          (Classical.choose_spec ((M a).b12 ha)).2)⟩) hne

private lemma ultraViModel_se {i} (M : ι → ViModel.{0} i)
    (X Y : (uL2 u (fun a => (M a).toL2Interp)).Str)
    (hlen : (uL2 u (fun a => (M a).toL2Interp)).len X = (uL2 u (fun a => (M a).toL2Interp)).len Y)
    (hbits : ∀ k, (uL2 u (fun a => (M a).toL2Interp)).lt k
        ((uL2 u (fun a => (M a).toL2Interp)).len X) →
      ((uL2 u (fun a => (M a).toL2Interp)).bit X k ↔
        (uL2 u (fun a => (M a).toL2Interp)).bit Y k)) : X = Y :=
  uInd₂ u X Y (fun f g hlen hbits => by
    classical
    have : ∀ a, Nonempty (M a).Num := fun a => ⟨(M a).zero⟩
    have hall : ∀ᶠ a in u, ∀ k, (M a).lt k ((M a).len (f a)) →
        ((M a).bit (f a) k ↔ (M a).bit (g a) k) :=
      (ultra_bAll_iff u
        (fun k => ultra_lt_iff u (fun a => (M a).toL2Interp) k (fun a => (M a).len (f a)))
        (fun _ => by
          change ((∀ᶠ a in (u : Filter ι), _) ↔ (∀ᶠ a in (u : Filter ι), _)) ↔ _
          simp only [iff_def, Ultrafilter.eventually_imp, eventually_and])).mp hbits
    exact Quotient.sound
      (((Quotient.exact hlen).and hall).mono fun a ⟨hl, hb⟩ => (M a).se _ _ hl hb)) hlen hbits

private lemma ultraViModel_comp {i} (M : ι → ViModel.{0} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i)
    (ρ : Env (uL2 u (fun a => (M a).toL2Interp)).Num (uL2 u (fun a => (M a).toL2Interp)).Str Δ)
    (y : (uL2 u (fun a => (M a).toL2Interp)).Num) :
    ∃ X : (uL2 u (fun a => (M a).toL2Interp)).Str,
      (uL2 u (fun a => (M a).toL2Interp)).le ((uL2 u (fun a => (M a).toL2Interp)).len X) y ∧
      ∀ z, (uL2 u (fun a => (M a).toL2Interp)).bit X z ↔
        (uL2 u (fun a => (M a).toL2Interp)).lt z y ∧
          φ.Realize (uL2 u (fun a => (M a).toL2Interp)) (ScopedEnv.cons z ρ) :=
  uInd u y fun fy => by
    classical
    have : ∀ a, Nonempty (M a).Num := fun a => ⟨(M a).zero⟩
    have : ∀ a, Nonempty (M a).Str := fun a => ⟨Classical.choose (M a).exists_emptyStr⟩
    let MI := fun a => (M a).toL2Interp
    let ρa := envProj u MI ρ
    let Xf a := Classical.choose ((M a).comp φ hφ (ρa a) (fy a))
    have hX a := Classical.choose_spec ((M a).comp φ hφ (ρa a) (fy a))
    refine ⟨uMk u Xf, Eventually.of_forall fun a => (hX a).1, fun z => uInd u z fun fz => ?_⟩
    change (∀ᶠ a in u, (M a).bit (Xf a) (fz a)) ↔
      (uL2 u MI).lt (uMk u fz) (uMk u fy) ∧ φ.Realize (uL2 u MI) (ScopedEnv.cons (uMk u fz) ρ)
    rw [ultra_lt_iff, ← envMk_envProj u MI ρ, envMk_cons (s := .num) u MI fz ρa,
      realize_uL2, ← eventually_and]
    exact eventually_congr (Eventually.of_forall fun a => (hX a).2 (fz a))

noncomputable def ultraViModel {i} (M : ι → ViModel.{0} i) : ViModel.{0} i where
  toL2Interp := uL2 u (fun a => (M a).toL2Interp)
  b1 x := uInd u x fun _ h =>
    ((Quotient.exact h).mono fun a ha => (M a).b1 _ ha).exists.elim fun _ h => h
  b2 x y := uInd₂ u x y fun _ _ h => Quotient.sound ((Quotient.exact h).mono fun a => (M a).b2 _ _)
  b3 x := uInd u x fun _ => Quotient.sound (Eventually.of_forall fun a => (M a).b3 _)
  b4 x y := uInd₂ u x y fun _ _ => Quotient.sound (Eventually.of_forall fun a => (M a).b4 _ _)
  b5 x := uInd u x fun _ => Quotient.sound (Eventually.of_forall fun a => (M a).b5 _)
  b6 x y := uInd₂ u x y fun _ _ => Quotient.sound (Eventually.of_forall fun a => (M a).b6 _ _)
  b7 x y := uInd₂ u x y fun _ _ h1 h2 =>
    Quotient.sound ((h1.and h2).mono fun a ⟨h1, h2⟩ => (M a).b7 _ _ h1 h2)
  b8 x y := uInd₂ u x y fun _ _ => Eventually.of_forall fun a => (M a).b8 _ _
  b9 x := uInd u x fun _ => Eventually.of_forall fun a => (M a).b9 _
  b10 x y := uInd₂ u x y fun _ _ =>
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun a => (M a).b10 _ _)
  b11 x y := uInd₂ u x y fun f g =>
    (eventually_congr (Eventually.of_forall fun a => (M a).b11 (f a) (g a))).trans
      (ultra_lt_iff u (fun a => (M a).toL2Interp) f fun a => (M a).add (g a) (M a).one).symm
  b12 {_} := ultraViModel_b12 u M
  l1 X y := uInd₂ u X y fun f g h =>
    (ultra_lt_iff u (fun a => (M a).toL2Interp) g (fun a => (M a).len (f a))).mpr
      (h.mono fun a ha => (M a).l1 (f a) (g a) ha)
  l2 X y := uInd₂ u X y fun _ _ h => (Quotient.exact h).mono fun a ha => (M a).l2 _ _ ha
  se := ultraViModel_se u M
  comp φ hφ ρ y := ultraViModel_comp u M φ hφ ρ y
end UltraVi

section CutVi
variable {i : ℕ} {Γ : List Sort2} (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ)
abbrev cL2 : L2Interp.{0} where
  Num := { x : M.Num // ∃ t : L2NumTerm Γ, M.le x (t.eval2 M.toL2Interp ρ) }
  Str := { X : M.Str // ∃ t : L2NumTerm Γ, M.le (M.len X) (t.eval2 M.toL2Interp ρ) }
  zero := ⟨M.zero, .zero, M.le_refl _⟩
  one := ⟨M.one, .one, M.le_refl _⟩
  add x y := ⟨M.add x.val y.val, ⟨.add x.property.choose y.property.choose,
    M.add_le_add x.property.choose_spec y.property.choose_spec⟩⟩
  mul x y := ⟨M.mul x.val y.val, ⟨.mul x.property.choose y.property.choose,
    M.mul_le_mul x.property.choose_spec y.property.choose_spec⟩⟩
  le x y := M.le x.val y.val
  len X := ⟨M.len X.val, X.property⟩
  bit X y := M.bit X.val y.val
lemma cut_lt_iff (x y : (cL2 M ρ).Num) : (cL2 M ρ).lt x y ↔ M.lt x.val y.val :=
  and_congr_right fun _ => not_congr Subtype.ext_iff
abbrev cVal : ∀ {s : Sort2}, SortCarrier (cL2 M ρ).Num (cL2 M ρ).Str s → SortCarrier M.Num M.Str s
  | .num, x => x.val | .str, X => X.val
def cEnv {Ω} (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) : Env M.Num M.Str Ω :=
  ⟨fun v => cVal M ρ (σ v)⟩
lemma cEnv_cons {Ω s} (z : SortCarrier (cL2 M ρ).Num (cL2 M ρ).Str s)
    (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    cEnv M ρ (ScopedEnv.cons z σ : Env (cL2 M ρ).Num (cL2 M ρ).Str (s :: Ω)) =
      (ScopedEnv.cons (cVal M ρ z) (cEnv M ρ σ) : Env M.Num M.Str (s :: Ω)) := by
  ext s0 v
  cases v with | here => rfl | there _ => cases s0 <;> rfl
lemma cut_eval2 {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (t.eval2 (cL2 M ρ) σ).val = t.eval2 M.toL2Interp (cEnv M ρ σ) := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb => exact congrArg₂ M.add iha ihb
  | mul _ _ iha ihb => exact congrArg₂ M.mul iha ihb
lemma cut_bQuant {A : Type} {P : A → Prop} {B' Q : Subtype P → Prop} {B R : A → Prop}
    (hB : ∀ x : Subtype P, B' x ↔ B x.val) (hBP : ∀ x, B x → P x)
    (hQR : ∀ x : Subtype P, Q x ↔ R x.val) :
    ((∀ x : Subtype P, B' x → Q x) ↔ (∀ x : A, B x → R x)) ∧
    ((∃ x : Subtype P, B' x ∧ Q x) ↔ (∃ x : A, B x ∧ R x)) :=
  ⟨⟨fun h x hx => (hQR ⟨x, hBP x hx⟩).mp (h ⟨x, hBP x hx⟩ ((hB _).mpr hx)),
    fun h x hx => (hQR x).mpr (h x.val ((hB x).mp hx))⟩,
   ⟨fun ⟨x, hx, hq⟩ => ⟨x.val, (hB x).mp hx, (hQR x).mp hq⟩,
    fun ⟨x, hx, hr⟩ => ⟨⟨x, hBP x hx⟩, (hB _).mpr hx, (hQR _).mpr hr⟩⟩⟩
lemma cut_numQ {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (∀ z : (cL2 M ρ).Num, (cL2 M ρ).lt z (t.eval2 (cL2 M ρ) σ) ↔
      M.lt z.val (t.eval2 M.toL2Interp (cEnv M ρ σ))) ∧
    (∀ z : M.Num, M.lt z (t.eval2 M.toL2Interp (cEnv M ρ σ)) →
      ∃ tb : L2NumTerm Γ, M.le z (tb.eval2 M.toL2Interp ρ)) :=
  let ⟨tb, htb⟩ := (t.eval2 (cL2 M ρ) σ).property
  ⟨fun _ => (cut_lt_iff M ρ _ _).trans (iff_of_eq (congrArg (M.lt _) (cut_eval2 M ρ t σ))),
   fun _ hz => ⟨tb, M.le_trans hz.1 (cut_eval2 M ρ t σ ▸ htb)⟩⟩
lemma cut_strQ {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (∀ X : (cL2 M ρ).Str, (cL2 M ρ).le ((cL2 M ρ).len X) (t.eval2 (cL2 M ρ) σ) ↔
      M.le (M.len X.val) (t.eval2 M.toL2Interp (cEnv M ρ σ))) ∧
    (∀ X : M.Str, M.le (M.len X) (t.eval2 M.toL2Interp (cEnv M ρ σ)) →
      ∃ tb : L2NumTerm Γ, M.le (M.len X) (tb.eval2 M.toL2Interp ρ)) :=
  let ⟨tb, htb⟩ := (t.eval2 (cL2 M ρ) σ).property
  ⟨fun _ => iff_of_eq (congrArg (M.le _) (cut_eval2 M ρ t σ)),
   fun _ hX => ⟨tb, M.le_trans (cut_eval2 M ρ t σ ▸ hX) htb⟩⟩
lemma realize_cL2 : ∀ {Ω} (ψ : BoundedFormula2 Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω),
    ψ.Realize (cL2 M ρ) σ ↔ ψ.Realize M.toL2Interp (cEnv M ρ σ)
  | _, .eqNum a b, σ =>
    Subtype.ext_iff.trans (iff_of_eq (congrArg₂ Eq (cut_eval2 M ρ a σ) (cut_eval2 M ρ b σ)))
  | _, .eqStr _ _, _ => Subtype.ext_iff
  | _, .leNum a b, σ => iff_of_eq (congrArg₂ M.le (cut_eval2 M ρ a σ) (cut_eval2 M ρ b σ))
  | _, .bit _ a, σ => iff_of_eq (congrArg (M.bit _) (cut_eval2 M ρ a σ))
  | _, .not φ, σ => not_congr (realize_cL2 φ σ)
  | _, .and φ ψ, σ => and_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .or φ ψ, σ => or_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .imp φ ψ, σ => imp_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .bAllNum t φ, σ => (cut_bQuant (cut_numQ M ρ t σ).1 (cut_numQ M ρ t σ).2 fun z =>
      (realize_cL2 φ (ScopedEnv.cons z σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .num) z σ)))).1
  | _, .bExNum t φ, σ => (cut_bQuant (cut_numQ M ρ t σ).1 (cut_numQ M ρ t σ).2 fun z =>
      (realize_cL2 φ (ScopedEnv.cons z σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .num) z σ)))).2
  | _, .bAllStr t φ, σ => (cut_bQuant (cut_strQ M ρ t σ).1 (cut_strQ M ρ t σ).2 fun X =>
      (realize_cL2 φ (ScopedEnv.cons X σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .str) X σ)))).1
  | _, .bExStr t φ, σ => (cut_bQuant (cut_strQ M ρ t σ).1 (cut_strQ M ρ t σ).2 fun X =>
      (realize_cL2 φ (ScopedEnv.cons X σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .str) X σ)))).2
def cutViModel : ViModel.{0} i where
  toL2Interp := cL2 M ρ
  b1 x h := M.b1 x.val (congrArg Subtype.val h)
  b2 x y h := Subtype.ext (M.b2 x.val y.val (congrArg Subtype.val h))
  b3 x := Subtype.ext (M.b3 x.val)
  b4 x y := Subtype.ext (M.b4 x.val y.val)
  b5 x := Subtype.ext (M.b5 x.val)
  b6 x y := Subtype.ext (M.b6 x.val y.val)
  b7 x y h1 h2 := Subtype.ext (M.b7 x.val y.val h1 h2)
  b8 x y := M.b8 x.val y.val
  b9 x := M.b9 x.val
  b10 x y := M.b10 x.val y.val
  b11 x y := (M.b11 x.val y.val).trans
    (cut_lt_iff M ρ x ((cL2 M ρ).add y (cL2 M ρ).one)).symm
  b12 {x} hx :=
    let ⟨y, hyx, hy⟩ := M.b12 (fun e => hx (Subtype.ext e))
    let ⟨t, ht⟩ := x.property
    ⟨⟨y, t, M.le_trans hyx ht⟩, hyx, Subtype.ext hy⟩
  l1 X y h := (cut_lt_iff M ρ y _).mpr (M.l1 X.val y.val h)
  l2 X y h := M.l2 X.val y.val (congrArg Subtype.val h)
  se X Y hlen hbits := Subtype.ext (M.se X.val Y.val (congrArg Subtype.val hlen) fun k hk =>
    let ⟨t, ht⟩ := X.property
    hbits ⟨k, t, M.le_trans hk.1 ht⟩ ((cut_lt_iff M ρ _ _).mpr hk))
  comp {Δ} φ hφ σ y :=
    let ⟨X, hXlen, hXbit⟩ := M.comp φ hφ (cEnv M ρ σ) y.val
    let ⟨ty, hty⟩ := y.property
    ⟨⟨X, ty, M.le_trans hXlen hty⟩, hXlen, fun z => by
      change M.bit X z.val ↔ _
      rw [hXbit z.val, realize_cL2 M ρ φ (ScopedEnv.cons z σ), cut_lt_iff]
      exact and_congr_right fun _ => iff_of_eq (congrArg _ (cEnv_cons (s := .num) M ρ z σ).symm)⟩
def cDiag : Env (cL2 M ρ).Num (cL2 M ρ).Str Γ :=
  ⟨fun {s0} v => match s0 with
    | .num => ⟨ρ v, .var v, M.le_refl _⟩ | .str => ⟨ρ v, .len v, M.le_refl _⟩⟩
end CutVi
def sortBound {M : L2Interp.{0}} : (s : Sort2) → SortCarrier M.Num M.Str s → M.Num
  | .num, x => x | .str, X => M.len X
lemma parikh_twoSorted_aux {i} {Γ : List Sort2} {s : Sort2} (φ : BoundedFormula2 (s :: Γ))
    (hAll : ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ w : SortCarrier M.Num M.Str s, φ.Realize M.toL2Interp (ScopedEnv.cons w ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ w : SortCarrier M.Num M.Str s,
        M.le (sortBound (M := M.toL2Interp) s w) (t.eval2 M.toL2Interp ρ) ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons w ρ) := by
  classical
  by_contra hno
  push Not at hno
  let sumTerm (F : Finset (L2NumTerm Γ)) := F.toList.foldr L2NumTerm.add L2NumTerm.zero
  have hLeSum (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ) (l : List (L2NumTerm Γ))
      (t : L2NumTerm Γ) : t ∈ l → M.le (t.eval2 M.toL2Interp ρ)
        ((l.foldr L2NumTerm.add L2NumTerm.zero).eval2 M.toL2Interp ρ) := by
    induction l with
    | nil => exact fun h => absurd h List.not_mem_nil
    | cons _ _ ih =>
      exact fun hl => (List.mem_cons.mp hl).elim (fun h => h ▸ M.le_add_right _ _)
        (fun h => M.le_trans (ih h) (M.le_add_left _ _))
  let Mf (F : Finset (L2NumTerm Γ)) := Classical.choose (hno (sumTerm F))
  let ρf F := Classical.choose (Classical.choose_spec (hno (sumTerm F)))
  have hFail F := Classical.choose_spec (Classical.choose_spec (hno (sumTerm F)))
  let u : Ultrafilter (Finset (L2NumTerm Γ)) := Ultrafilter.of Filter.atTop
  have hEvMem (t : L2NumTerm Γ) : ∀ᶠ F in (u : Filter (Finset (L2NumTerm Γ))), t ∈ F :=
    Ultrafilter.of_le Filter.atTop
      (Filter.eventually_atTop.mpr ⟨{t}, fun _ hF => Finset.singleton_subset_iff.mp hF⟩)
  have : ∀ F, Nonempty (Mf F).Num := fun F => ⟨(Mf F).zero⟩
  have : ∀ F, Nonempty (Mf F).Str := fun F => ⟨Classical.choose (Mf F).exists_emptyStr⟩
  let MI : Finset (L2NumTerm Γ) → L2Interp.{0} := fun F => (Mf F).toL2Interp
  let M := ultraViModel u Mf
  let ρ : Env M.Num M.Str Γ := envMk u MI ρf
  obtain ⟨w, hφw⟩ := hAll (cutViModel M ρ) (cDiag M ρ)
  have hφM : φ.Realize (uL2 u MI) (ScopedEnv.cons (cVal M ρ w) ρ) := by
    have heq : cEnv M ρ (ScopedEnv.cons w (cDiag M ρ)) =
        (ScopedEnv.cons (cVal M ρ w) ρ : Env M.Num M.Str (s :: Γ)) := by
      ext s0 v
      cases v with | here => rfl | there _ => cases s0 <;> rfl
    exact heq ▸ (realize_cL2 M ρ φ (ScopedEnv.cons w (cDiag M ρ))).mp hφw
  have hEv (t : L2NumTerm Γ) (fw : ∀ F, SortCarrier (Mf F).Num (Mf F).Str s)
      (h1 : (uL2 u MI).le (uMk u fun F => sortBound (M := MI F) s (fw F)) (t.eval2 (uL2 u MI) ρ))
      (h2 : φ.Realize (uL2 u MI) (ScopedEnv.cons (uSortMk u MI fw) ρ)) : False := by
    rw [envMk_eval2] at h1
    rw [envMk_cons u MI fw ρf, realize_uL2] at h2
    exact ((h1.and (h2.and (hEvMem t))).mono fun F ⟨ha, hb, hc⟩ => hFail F (fw F)
      ((Mf F).le_trans ha (hLeSum (Mf F) (ρf F) F.toList t (Finset.mem_toList.mpr hc)))
        hb).exists.elim fun _ h => h
  cases s with
  | num =>
    rcases w with ⟨wv, t, hwt⟩
    exact uInd u wv (hEv t) hwt hφM
  | str =>
    rcases w with ⟨wv, t, hwt⟩
    exact uInd u wv (hEv t) hwt hφM
/-- **Two-Sorted Parikh's Theorem (string witness)** ([CookNguyen2010], §5C Theorem 5.24). -/
public theorem parikh_twoSorted_str {i} {Γ : List Sort2} (φ : BoundedFormula2 (.str :: Γ))
    (hAll : ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ X : M.Str, φ.Realize M.toL2Interp (ScopedEnv.cons X ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ X : M.Str, M.le (M.len X) (t.eval2 M.toL2Interp ρ) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) := parikh_twoSorted_aux φ hAll
/-- **Two-Sorted Parikh's Theorem (number witness)** ([CookNguyen2010], §5C Theorem 5.24). -/
public theorem parikh_twoSorted_num {i} {Γ : List Sort2} (φ : BoundedFormula2 (.num :: Γ))
    (hAll : ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ y : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons y ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{0} i) (ρ : Env M.Num M.Str Γ),
      ∃ y : M.Num, M.le y (t.eval2 M.toL2Interp ρ) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) := parikh_twoSorted_aux φ hAll
end TwoSortedParikh

end Cslib.Logic.BoundedArithmetic.SingleSorted
