/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Map
public import CslibFrontier.Logics.SecondOrder.TreeMSO.Basic

/-!
# MSO-Definable Ranked-Tree Languages are Regular

The direction "MSO-definable ⇒ regular" of the Thatcher–Wright / Doner theorem for finite ranked
trees [Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997], [ThatcherWright1968],
[ComonEtAl2008].

Mirroring the finite-word construction in `Cslib.Logic.WordMSO.ToRegular`, a formula
`φ : Formula A m n` with `m` free first-order (position) variables and `n` free monadic
second-order (set) variables is interpreted over the extended ranked alphabet `extAlphabet A m n`,
whose symbols pair a symbol of `A` (preserving its rank) with `m` position-variable bits and `n`
set-variable bits. An extended tree `u : RTree (extAlphabet A m n)` belongs to
`Formula.extLanguage φ` when every first-order variable is marked at a unique position and the
underlying `A`-tree satisfies `φ` under the encoded assignments.

Regularity of `φ.extLanguage` follows by structural induction on `φ`:
* validity and atomic formulas (`symbol`, `child`, `eq`, `mem`) use the small bottom-up
  deterministic tree automata from `Cslib.Automata.Tree.Map`;
* `falsum` and `imp` use Boolean closure of regular tree languages (`IsRegular.empty`,
  `IsRegular.compl`, `IsRegular.union`, `IsRegular.inter`);
* `ex` and `exSet` use projection closure (`IsRegular.image_map`) along the rank-preserving maps
  `ExtSymbol.dropVar` and `ExtSymbol.dropSet`.

For a sentence (`m = n = 0`), projecting along `ExtSymbol.forget` yields regularity of
`Sentence.language`.

## Main definitions

* `Cslib.Logic.TreeMSO.ExtSymbol`, `Cslib.Logic.TreeMSO.extAlphabet`: extended symbols and ranked
  alphabet carrying free-variable indicator bits.
* `Cslib.Logic.TreeMSO.ExtSymbol.dropVar`, `Cslib.Logic.TreeMSO.ExtSymbol.dropSet`,
  `Cslib.Logic.TreeMSO.ExtSymbol.forget`: rank-preserving projection maps forgetting bound
  variables.
* `Cslib.Logic.TreeMSO.Formula.extLanguage`: the tree language of a formula over the extended
  ranked alphabet.

## Main results

* `Cslib.Logic.TreeMSO.Formula.isRegular_extLanguage`: the extended tree language of every tree
  MSO formula is regular.
* `Cslib.Logic.TreeMSO.Sentence.isRegular_language`,
  `Cslib.Logic.TreeMSO.Definable.isRegular`: every MSO-definable ranked-tree language is regular.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

public section

universe u

namespace Cslib.Logic.TreeMSO

open Cslib.Automata.Tree

/-! ### Extended Ranked Alphabet -/

/-- A symbol of the extended ranked alphabet for tree MSO formulas with `m` free position variables
and `n` free set variables: a symbol of `A` paired with one bit per free variable
[Thomas, §3.2][Thomas1997]. -/
@[ext] structure ExtSymbol (A : RankedAlphabet.{u}) (m n : ℕ) : Type u where
  /-- The underlying ranked symbol. -/
  symbol : A.Symbol
  /-- Indicator bits for the `m` free first-order (position) variables. -/
  vars : Fin m → Bool
  /-- Indicator bits for the `n` free monadic second-order (set) variables. -/
  sets : Fin n → Bool

namespace ExtSymbol

variable {A : RankedAlphabet.{u}} {m n : ℕ}

instance : Fintype (ExtSymbol A m n) :=
  Fintype.ofEquiv (A.Symbol × (Fin m → Bool) × (Fin n → Bool))
    { toFun := fun (s, v, st) => ⟨s, v, st⟩
      invFun := fun e => (e.symbol, e.vars, e.sets)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : DecidableEq (ExtSymbol A m n) :=
  Equiv.decidableEq
    { toFun := fun e => (e.symbol, e.vars, e.sets)
      invFun := fun (s, v, st) => ⟨s, v, st⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ExtSymbol

/-- The extended ranked alphabet carrying indicator bits for `m` free position variables and `n`
free set variables, with each extended symbol keeping the rank of its underlying `A`-symbol. -/
@[expose] def extAlphabet (A : RankedAlphabet.{u}) (m n : ℕ) : RankedAlphabet.{u} where
  Symbol := ExtSymbol A m n
  rank e := A.rank e.symbol

namespace ExtSymbol

variable (A : RankedAlphabet.{u})

/-- Forget the bit of the last first-order variable. -/
@[expose] def dropVar (m n : ℕ) : RankedMap (extAlphabet A (m + 1) n) (extAlphabet A m n) where
  toFun e := ⟨e.symbol, Fin.init e.vars, e.sets⟩
  rank_toFun _ := rfl

/-- Forget the bit of the last set variable. -/
@[expose] def dropSet (m n : ℕ) : RankedMap (extAlphabet A m (n + 1)) (extAlphabet A m n) where
  toFun e := ⟨e.symbol, e.vars, Fin.init e.sets⟩
  rank_toFun _ := rfl

/-- Forget all variable bits, retaining only the underlying ranked symbol. -/
@[expose] def forget (m n : ℕ) : RankedMap (extAlphabet A m n) A where
  toFun e := e.symbol
  rank_toFun _ := rfl

end ExtSymbol

namespace Formula

variable {A : RankedAlphabet.{u}} {m n : ℕ}

private theorem realize_of_eq {t₁ t₂ : RTree A} (h : t₁ = t₂)
    {v₁ : Fin m → t₁.Pos} {v₂ : Fin m → t₂.Pos}
    {V₁ : Fin n → Set t₁.Pos} {V₂ : Fin n → Set t₂.Pos}
    (hv : ∀ x, (v₁ x).val = (v₂ x).val)
    (hV : ∀ X p₁ p₂, p₁.val = p₂.val → (p₁ ∈ V₁ X ↔ p₂ ∈ V₂ X))
    (φ : Formula A m n) :
    φ.Realize t₁ v₁ V₁ ↔ φ.Realize t₂ v₂ V₂ := by
  subst h
  rw [show v₁ = v₂ from funext fun x => Subtype.ext (hv x),
    show V₁ = V₂ from funext fun X => Set.ext fun p => hV X p p rfl]

/-- The tree language of `φ` over `extAlphabet A m n`: extended trees in which every first-order
variable `x` is marked at a unique position `v x` and whose underlying `A`-tree satisfies `φ` under
`v` and the sets of marked positions [Thomas, §3.2][Thomas1997]. -/
def extLanguage (φ : Formula A m n) : Set (RTree (extAlphabet A m n)) :=
  {u | ∃ v : Fin m → u.Pos,
    (∀ (p : u.Pos) (x : Fin m), (u.label p).vars x = true ↔ v x = p) ∧
    φ.Realize (u.map (ExtSymbol.forget A m n))
      (u.posEquivMap (ExtSymbol.forget A m n) ∘ v)
      (fun X => u.posEquivMap (ExtSymbol.forget A m n) '' {p | (u.label p).sets X = true})}

/-- Membership characterization for `Formula.extLanguage`. -/
theorem mem_extLanguage {φ : Formula A m n} {u : RTree (extAlphabet A m n)} :
    u ∈ φ.extLanguage ↔
      ∃ v : Fin m → u.Pos,
        (∀ (p : u.Pos) (x : Fin m), (u.label p).vars x = true ↔ v x = p) ∧
        φ.Realize (u.map (ExtSymbol.forget A m n))
          (u.posEquivMap (ExtSymbol.forget A m n) ∘ v)
          (fun X => u.posEquivMap (ExtSymbol.forget A m n) '' {p | (u.label p).sets X = true}) :=
  Iff.rfl

private def Marks (u : RTree (extAlphabet A m n)) (v : Fin m → u.Pos) : Prop :=
  ∀ (p : u.Pos) (x : Fin m), (u.label p).vars x = true ↔ v x = p

private def Valid (u : RTree (extAlphabet A m n)) : Prop :=
  ∃ v : Fin m → u.Pos, Marks u v

private theorem Marks.unique {u : RTree (extAlphabet A m n)} {v v' : Fin m → u.Pos}
    (hv : Marks u v) (hv' : Marks u v') : v = v' :=
  funext fun x => ((hv' (v x) x).mp ((hv (v x) x).mpr rfl)).symm

private theorem isRegular_of_iff {B : RankedAlphabet.{u}} {P Q : RTree B → Prop}
    (h : IsRegular {u | P u}) (hPQ : ∀ u, P u ↔ Q u) : IsRegular {u | Q u} :=
  Set.ext hPQ ▸ h

private theorem valid_iff (u : RTree (extAlphabet A m n)) :
    Valid u ↔ ∀ x : Fin m, ∃! p : u.Pos, (u.label p).vars x = true := by
  constructor
  · rintro ⟨v, hv⟩ x
    exact ⟨v x, (hv (v x) x).mpr rfl, fun p hp => ((hv p x).mp hp).symm⟩
  · intro h
    choose v hv huniq using h
    exact ⟨v, fun p x => ⟨fun hp => (huniq x p hp).symm, fun hp => hp ▸ hv x⟩⟩

private theorem isRegular_valid : IsRegular {u : RTree (extAlphabet A m n) | Valid u} :=
  isRegular_of_iff (IsRegular.setOf_forall fun x : Fin m =>
    IsRegular.setOf_existsUnique_label fun e : ExtSymbol A m n => e.vars x = true)
    fun u => (valid_iff u).symm

private theorem mem_extLanguage_iff_of_marks {φ : Formula A m n}
    {u : RTree (extAlphabet A m n)} {Q : Prop}
    (hQ : ∀ v, Marks u v →
      (φ.Realize (u.map (ExtSymbol.forget A m n))
        (u.posEquivMap (ExtSymbol.forget A m n) ∘ v)
        (fun X => u.posEquivMap (ExtSymbol.forget A m n) '' {p | (u.label p).sets X = true}) ↔
      Q)) :
    u ∈ φ.extLanguage ↔ Valid u ∧ Q :=
  ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, (hQ v hv).mp h⟩,
    fun ⟨⟨v, hv⟩, h⟩ => ⟨v, hv, (hQ v hv).mpr h⟩⟩

private theorem mem_extLanguage_symbol (u : RTree (extAlphabet A m n)) (f : A.Symbol) (x : Fin m) :
    u ∈ (symbol f x : Formula A m n).extLanguage ↔
      Valid u ∧ ∀ p : u.Pos, (u.label p).vars x = true → (u.label p).symbol = f :=
  mem_extLanguage_iff_of_marks fun v hv => by
    simp only [Realize, Function.comp_apply]
    rw [RTree.label_posEquivMap]
    exact ⟨fun h p hp => (hv p x).mp hp ▸ h, fun h => h (v x) ((hv _ x).mpr rfl)⟩

private theorem mem_extLanguage_child (u : RTree (extAlphabet A m n)) (k : Fin A.maxRank)
    (x y : Fin m) :
    u ∈ (child k x y : Formula A m n).extLanguage ↔
      Valid u ∧ ∃ p q : u.Pos, q.val = p.val ++ [k.val] ∧
        (u.label p).vars x = true ∧ (u.label q).vars y = true :=
  mem_extLanguage_iff_of_marks fun v hv => by
    simp only [Realize, Function.comp_apply, RTree.val_posEquivMap]
    refine ⟨fun h => ⟨v x, v y, h, (hv _ x).mpr rfl, (hv _ y).mpr rfl⟩,
      fun ⟨p, q, hxy, hp, hq⟩ => ?_⟩
    rw [(hv p x).mp hp, (hv q y).mp hq]
    exact hxy

private theorem mem_extLanguage_eq (u : RTree (extAlphabet A m n)) (x y : Fin m) :
    u ∈ (eq x y : Formula A m n).extLanguage ↔
      Valid u ∧ ∀ p : u.Pos, (u.label p).vars x = true ↔ (u.label p).vars y = true :=
  mem_extLanguage_iff_of_marks fun v hv => by
    simp only [Realize, Function.comp_apply, Equiv.apply_eq_iff_eq]
    refine ⟨fun h p => by rw [hv p x, hv p y, h], fun h => ?_⟩
    exact ((hv (v x) y).mp ((h (v x)).mp ((hv (v x) x).mpr rfl))).symm

private theorem mem_extLanguage_mem (u : RTree (extAlphabet A m n)) (x : Fin m) (X : Fin n) :
    u ∈ (mem x X : Formula A m n).extLanguage ↔
      Valid u ∧ ∀ p : u.Pos, (u.label p).vars x = true → (u.label p).sets X = true :=
  mem_extLanguage_iff_of_marks fun v hv => by
    simp only [Realize, Function.comp_apply, Equiv.injective, Function.Injective.mem_set_image,
      Set.mem_ofPred_eq]
    exact ⟨fun h p hp => (hv p x).mp hp ▸ h, fun h => h (v x) ((hv _ x).mpr rfl)⟩

private theorem mem_extLanguage_imp (u : RTree (extAlphabet A m n)) (φ ψ : Formula A m n) :
    u ∈ (imp φ ψ).extLanguage ↔ Valid u ∧ (u ∉ φ.extLanguage ∨ u ∈ ψ.extLanguage) := by
  classical
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    by_cases hφ : u ∈ φ.extLanguage
    · obtain ⟨v', hv', hφ'⟩ := hφ
      exact Or.inr ⟨v, hv, h ((Marks.unique hv hv').symm ▸ hφ')⟩
    · exact Or.inl hφ
  · rintro ⟨⟨v, hv⟩, h | ⟨v', hv', hψ⟩⟩
    · exact ⟨v, hv, fun hφ => absurd ⟨v, hv, hφ⟩ h⟩
    · exact ⟨v, hv, fun _ => (Marks.unique hv hv').symm ▸ hψ⟩

private theorem mem_image_extLanguage_iff {B : RankedAlphabet.{u}}
    (ψ : RankedMap (extAlphabet A m n) B) (ρ : RankedMap B A)
    (hρψ : ρ.comp ψ = ExtSymbol.forget A m n) (φ : Formula A m n) (t' : RTree B) :
    t' ∈ (RTree.map ψ) '' φ.extLanguage ↔
      ∃ (g : t'.Pos → (extAlphabet A m n).Symbol),
        (∀ p, ψ.toFun (g p) = t'.label p) ∧
        ∃ (v : Fin m → t'.Pos),
          (∀ p x, (g p).vars x = true ↔ v x = p) ∧
          φ.Realize (t'.map ρ) (t'.posEquivMap ρ ∘ v)
            (fun X => t'.posEquivMap ρ '' {p | (g p).sets X = true}) := by
  constructor
  · rintro ⟨u, ⟨v, hv, hφ⟩, rfl⟩
    let e := u.posEquivMap ψ
    have hmap : u.map (ExtSymbol.forget A m n) = (u.map ψ).map ρ := by
      rw [RTree.map_map, hρψ]
    refine ⟨fun p => u.label (e.symm p),
      fun p => by
        conv_rhs => rw [← e.apply_symm_apply p]
        exact (RTree.label_posEquivMap ψ u (e.symm p)).symm,
      e ∘ v, fun p x => by simpa [e.eq_symm_apply] using hv (e.symm p) x, ?_⟩
    refine (realize_of_eq hmap (fun _ => rfl) (fun X q₁ q₂ hq => ?_) φ).mp hφ
    rw [Set.mem_image_equiv, Set.mem_image_equiv]
    exact (congrArg (fun r => (u.label r).sets X = true) (Subtype.ext hq)).to_iff
  · rintro ⟨g, hψ, v, hv, hφ⟩
    have hrank : ∀ p : t'.Pos, (extAlphabet A m n).rank (g p) = B.rank (t'.label p) :=
      fun p => (ψ.rank_toFun (g p)).symm.trans (congrArg B.rank (hψ p))
    let u := t'.mapWithPos g hrank
    let ew := t'.posEquivMapWithPos g hrank
    have hmapψ : u.map ψ = t' := t'.map_mapWithPos ψ g hrank hψ
    have hmap : u.map (ExtSymbol.forget A m n) = t'.map ρ := by
      rw [← hmapψ, RTree.map_map, hρψ]
    have hlab : ∀ p : u.Pos, u.label p = g (ew.symm p) := fun p => by
      conv_lhs => rw [← ew.apply_symm_apply p]
      exact RTree.label_posEquivMapWithPos t' g hrank (ew.symm p)
    refine ⟨u, ⟨ew ∘ v, fun p x => ?_, ?_⟩, hmapψ⟩
    · rw [hlab]
      simpa [ew.eq_symm_apply] using hv (ew.symm p) x
    · refine (realize_of_eq hmap (fun _ => rfl) (fun X q₁ q₂ hq => ?_) φ).mpr hφ
      rw [Set.mem_image_equiv, Set.mem_image_equiv]
      change (u.label _).sets X = true ↔ _
      rw [hlab]
      exact (congrArg (fun r => (g r).sets X = true) (Subtype.ext hq)).to_iff

private theorem extLanguage_ex (φ : Formula A (m + 1) n) :
    (ex φ).extLanguage = (RTree.map (ExtSymbol.dropVar A m n)) '' φ.extLanguage := by
  classical
  ext u'
  let pf := u'.posEquivMap (ExtSymbol.forget A m n)
  rw [mem_image_extLanguage_iff (ExtSymbol.dropVar A m n) (ExtSymbol.forget A m n) rfl,
    mem_extLanguage]
  refine ⟨fun ⟨v', hv', q, hφ⟩ => ⟨fun p => ⟨(u'.label p).symbol,
      Fin.snoc (u'.label p).vars (decide (p = pf.symm q)), (u'.label p).sets⟩,
    fun _ => by apply ExtSymbol.ext <;> simp [ExtSymbol.dropVar], Fin.snoc v' (pf.symm q),
    fun p => Fin.lastCases (by simp [eq_comm]) fun i => by simpa using hv' p i,
    by simpa only [pf, Fin.comp_snoc, Equiv.apply_symm_apply] using hφ⟩,
    fun ⟨g, hg, v, hv, hφ⟩ => ⟨Fin.init v,
    fun p x => by simpa only [← hg p, ExtSymbol.dropVar, Fin.init] using hv p x.castSucc,
    pf (v (Fin.last m)), by
      simpa only [pf, ← Fin.comp_snoc, Fin.snoc_init_self, ← hg, ExtSymbol.dropVar] using hφ⟩⟩

private theorem extLanguage_exSet (φ : Formula A m (n + 1)) :
    (exSet φ).extLanguage = (RTree.map (ExtSymbol.dropSet A m n)) '' φ.extLanguage := by
  classical
  ext u'
  let pf := u'.posEquivMap (ExtSymbol.forget A m n)
  rw [mem_image_extLanguage_iff (ExtSymbol.dropSet A m n) (ExtSymbol.forget A m n) rfl,
    mem_extLanguage]
  refine ⟨fun ⟨v', hv', S, hφ⟩ => ⟨fun p => ⟨(u'.label p).symbol, (u'.label p).vars,
      Fin.snoc (u'.label p).sets (decide (pf p ∈ S))⟩,
    fun _ => by apply ExtSymbol.ext <;> simp [ExtSymbol.dropSet], v', hv', ?_⟩,
    fun ⟨g, hg, v, hv, hφ⟩ => ⟨v,
      fun p x => by simpa only [← hg p, ExtSymbol.dropSet] using hv p x,
      pf '' {p | (g p).sets (Fin.last n) = true}, ?_⟩⟩
  · refine (congrArg (φ.Realize _ _) (funext (Fin.lastCases
      (Set.ext fun _ => by simp [pf, Set.mem_image_equiv]) (fun _ => by simp)))).mpr hφ
  · let V (X : Fin (n + 1)) := pf '' {p | (g p).sets X = true}
    simpa only [pf, V, ← hg, ExtSymbol.dropSet, Fin.init] using (Fin.snoc_init_self V).symm ▸ hφ

/-- **MSO ⇒ regular, with free variables.** The extended tree language of every tree MSO formula
is regular [Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997],
[ThatcherWright1968]. -/
theorem isRegular_extLanguage : ∀ {m n : ℕ} (φ : Formula A m n), IsRegular φ.extLanguage
  | _, _, symbol f x => isRegular_of_iff
      (isRegular_valid.inter
        (IsRegular.setOf_forall_label fun e : ExtSymbol A _ _ => e.vars x = true → e.symbol = f))
      fun u => (mem_extLanguage_symbol u f x).symm
  | _, _, child k x y => isRegular_of_iff
      (isRegular_valid.inter (IsRegular.setOf_exists_child k.val
        (fun e : ExtSymbol A _ _ => e.vars x = true)
        (fun e : ExtSymbol A _ _ => e.vars y = true)))
      fun u => (mem_extLanguage_child u k x y).symm
  | _, _, eq x y => isRegular_of_iff
      (isRegular_valid.inter
        (IsRegular.setOf_forall_label fun e : ExtSymbol A _ _ =>
          e.vars x = true ↔ e.vars y = true))
      fun u => (mem_extLanguage_eq u x y).symm
  | _, _, mem x X => isRegular_of_iff
      (isRegular_valid.inter
        (IsRegular.setOf_forall_label fun e : ExtSymbol A _ _ =>
          e.vars x = true → e.sets X = true))
      fun u => (mem_extLanguage_mem u x X).symm
  | _, _, falsum => isRegular_of_iff IsRegular.empty fun u => by
      simp [Realize]
  | _, _, imp φ ψ => isRegular_of_iff
      (isRegular_valid.inter ((isRegular_extLanguage φ).compl.union (isRegular_extLanguage ψ)))
      fun u => (mem_extLanguage_imp u φ ψ).symm
  | _, _, ex φ => extLanguage_ex φ ▸ (isRegular_extLanguage φ).image_map (ExtSymbol.dropVar A _ _)
  | _, _, exSet φ =>
      extLanguage_exSet φ ▸ (isRegular_extLanguage φ).image_map (ExtSymbol.dropSet A _ _)

end Formula

/-- **MSO ⇒ regular.** Every tree MSO sentence defines a regular ranked-tree language
[Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997], [ThatcherWright1968]. -/
theorem Sentence.isRegular_language {A : RankedAlphabet.{u}} (φ : Sentence A) :
    IsRegular φ.language := by
  have heq : φ.language = (RTree.map (ExtSymbol.forget A 0 0)) '' φ.extLanguage := by
    ext t
    rw [Formula.mem_image_extLanguage_iff (ExtSymbol.forget A 0 0) (RankedMap.id A) rfl]
    simp only [Sentence.language, Set.mem_ofPred_eq]
    constructor
    · intro ht
      refine ⟨fun p => ⟨t.label p, Fin.elim0, Fin.elim0⟩, fun _ => rfl, Fin.elim0,
        fun _ x => x.elim0, ?_⟩
      exact (Formula.realize_of_eq (RTree.map_id t) (fun x => x.elim0) (fun X => X.elim0) φ).mpr ht
    · rintro ⟨_, _, _, _, hφ⟩
      exact (Formula.realize_of_eq (RTree.map_id t) (fun x => x.elim0) (fun X => X.elim0) φ).mp hφ
  exact heq ▸ φ.isRegular_extLanguage.image_map (ExtSymbol.forget A 0 0)

/-- **MSO-definable ranked-tree languages are regular**
[Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997], [ThatcherWright1968]. -/
theorem Definable.isRegular {A : RankedAlphabet.{u}} {L : Set (RTree A)} (h : Definable L) :
    IsRegular L := by
  obtain ⟨φ, rfl⟩ := h
  exact φ.isRegular_language

end Cslib.Logic.TreeMSO
