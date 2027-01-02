/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import CslibFrontier.Logics.FirstOrder.Operator.FixedPointCounting
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Fixed-point logic with counting inside infinitary counting logic

Every formula of fixed-point logic with counting (FPC) whose free variables are elements is
equivalent, on all nonempty finite structures, to one formula of the infinitary counting logic
`C^k_{∞ω}`, where `k` depends only on the formula. Grädel and Otto [GradelOtto1993], Lemma 3.2,
state this inclusion for the logic with two sorts of variables and attribute it to Immerman. For the
difference see `CslibFrontier.Logics.FirstOrder.Operator.FixedPointCounting`.

## Proof

The logic `C^k_{∞ω}` has no variables for numbers. So the formula is translated for one size `n` of
the structure at a time. Then a number variable has only the values `0, …, n`, and its value can be
written into the formula. Every variable in scope gets a *name*, which is a variable of `C^k_{∞ω}`
or one of these numbers. "Some `x`" becomes "some element, or one of the numbers", and "at least `i`
elements" becomes the counting quantifier for the number that is the name of `i`. The formulas for
all sizes are joined by "there are exactly `n` elements, and …". Grädel and Otto expand the numbers
in the same way in their proof of Lemma 3.2, and so do Cai, Fürer and Immerman
[CaiFurerImmerman1992] in their proof of Remark 7.2.

An inflationary fixed point becomes the disjunction over `t` of formulas for stage `t`. For each `t`
there is one formula for every tuple of names: "the tuple with the names `c` is in stage `t`". It
replaces the atom `R(y)` inside the fixed point when the variables `y` have the names `c`. So no
value is copied into another variable, and a quantifier can take any variable that is not the name
of a variable in scope. This is why the number of variables does not grow with `t`.

`CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding` translates the logics with
partial and least fixed points and with transitive closure into `L^k_{∞ω}`. There each stage has one
formula, and an atom `R(y)` copies its arguments into the variables of that formula. For an `m`-ary
fixed point this takes `m` additional variables.

## Main definitions

* `Cslib.Logic.FO.FPC.pebbleBound`: a number of variables that suffices for a formula.

## Main results

* `Cslib.Logic.FO.FPC.exists_infinitaryCountingFormula`: **FPC is contained in `C^ω_{∞ω}`**.
* `Cslib.Logic.FO.BijPebbleWinsForever.holds_iff`: winning positions of the infinite bijective game
  satisfy the same formulas of FPC.

## References

* [E. Grädel, M. Otto, *Inductive definability with counting on finite
  structures*][GradelOtto1993], Lemma 3.2.
* [A. Dawar, *The nature and power of fixed-point logic with counting*][Dawar2015], Theorem 2.3.
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Remark 7.2.
-/

public section

universe u v w z z'

open FirstOrder Language Structure

namespace Cslib.Logic.FO

namespace FPC

/-- A number of variables of `C^k_{∞ω}` that suffices for the formula `φ`: the largest number of
variables in scope at one place of `φ`, and at least one. In scope are all variables in the type `α`
of free variables, also those that do not occur in `φ`, and the variables bound by the enclosing
quantifiers, counting operators and fixed points. A first-order subformula adds its quantifier rank.

This is an upper bound from the nesting of the binders, not the least number of distinct variables:
a formula that uses two variables again and again can have a large `pebbleBound`. Number variables
count too. The bound is at least one because the translation uses a variable to count the elements
of the structure. The value has this meaning only for a finite type `α`. -/
@[expose] noncomputable def pebbleBound {L : Language.{u, v}} :
    {Γ : List ℕ} → {α : Type w} → Formula L Γ α → ℕ
  | _, α, .ofFO ψ => max 1 (Nat.card α + quantifierRank ψ)
  | _, α, .rel _ _ => max 1 (Nat.card α)
  | _, _, .neg φ => pebbleBound φ
  | _, _, .conj φ ψ => max (pebbleBound φ) (pebbleBound ψ)
  | _, _, .ex φ => pebbleBound φ
  | _, _, .op (.ifp _) body _ => pebbleBound (body (0 : Fin 1))
  | _, _, .op .atLeast body _ => pebbleBound (body (0 : Fin 1))

/-- The bound is positive, and at least the number of free variables. -/
private theorem le_pebbleBound {L : Language.{u, v}} : {Γ : List ℕ} → {α : Type w} →
    (φ : Formula L Γ α) → max 1 (Nat.card α) ≤ pebbleBound φ
  | _, _, .ofFO _ => max_le_max_left 1 (Nat.le_add_right _ _)
  | _, _, .rel _ _ => le_rfl
  | _, _, .neg φ => le_pebbleBound φ
  | _, _, .conj φ _ => (le_pebbleBound φ).trans (le_max_left _ _)
  | _, α, .ex φ => by
    have h := le_pebbleBound φ
    rcases finite_or_infinite α <;> simp [Finite.card_option, pebbleBound] at h ⊢ <;> omega
  | _, α, .op (.ifp _) body _ => by
    have h := le_pebbleBound (body (0 : Fin 1))
    rcases finite_or_infinite α <;> simp [Nat.card_sum, pebbleBound] at h ⊢ <;> omega
  | _, α, .op .atLeast body _ => by
    have h := le_pebbleBound (body (0 : Fin 1))
    rcases finite_or_infinite α <;> simp [Nat.card_sum, pebbleBound] at h ⊢ <;> omega

/-! ### Names of variables -/

section Translation

open FiniteVariable InfinitaryGenFormula InfinitaryCountingFormula

/-- The formulas of `C^k_{∞ω}` in which the index types of all disjunctions are in `Type`. -/
private abbrev Target (L : Language.{u, v}) (k : ℕ) := InfinitaryCountingFormula.{0, u, v} L k

/-- What stands for a variable of FPC in the translation: a variable of `C^k_{∞ω}`, or a number. -/
private abbrev Name (k n : ℕ) := Fin k ⊕ Fin (n + 1)

variable {L : Language.{u, v}} {M : Type z} {k n : ℕ} {α : Type w}

/-- The value of a name when the variables of `C^k_{∞ω}` have the values `a`. -/
private abbrev value (a : Fin k → M) : Name k n → Dom M n := Sum.elim (.elt ∘ a) .num

/-- A variable of `C^k_{∞ω}` that is not among the names `e`, if there is one. -/
private noncomputable def spare [NeZero k] (e : α → Name k n) : Fin k :=
  Classical.epsilon fun p => ∀ x, e x ≠ .inl p

/-- Fewer than `k` names leave a variable unused. -/
private theorem ne_spare [NeZero k] [Finite α] (hα : Nat.card α < k) (e : α → Name k n) (x : α) :
    e x ≠ .inl (spare e) := by
  refine Classical.epsilon_spec (p := fun p => ∀ x, e x ≠ .inl p) ?_ x
  by_contra! hc
  choose g hg using hc
  have := Nat.card_le_card_of_injective g fun p q h => Sum.inl.inj (by rw [← hg p, h, hg q])
  rw [Nat.card_fin] at this
  omega

/-- A new value for the unused variable does not change the values of the names. -/
private theorem value_update_spare [NeZero k] [Finite α] (hα : Nat.card α < k) (e : α → Name k n)
    (a : Fin k → M) (c : M) : value (Function.update a (spare e) c) ∘ e = value a ∘ e := by
  funext x
  have h := ne_spare hα e x
  rcases hx : e x with p | i <;> simp_all [Function.update_of_ne]

/-- "Some element or number has the property", if `χ c` says that the value of `c` has it. The
variable `p` runs over the elements. -/
private def exDom (p : Fin k) (χ : Name k n → Target L k) : Target L k :=
  .ex p (χ (.inl p)) ⊔ .iSup fun i : Fin (n + 1) => χ (.inr i)

private theorem realize_exDom [L.Structure M] [NeZero k] [Finite α] (hα : Nat.card α < k)
    {e : α → Name k n} {v : α → Dom M n} {χ : Name k n → Target L k} {P : Dom M n → Prop}
    (h : ∀ c a, value a ∘ e = v → ((χ c).Realize a ↔ P (value a c))) {a : Fin k → M}
    (ha : value a ∘ e = v) : (exDom (spare e) χ).Realize a ↔ ∃ x, P x := by
  have hp (c : M) := h (.inl (spare e)) _ ((value_update_spare hα e a c).trans ha)
  simp only [exDom, realize_max, realize_ex, realize_iSup, hp, h _ a ha, Sum.elim_inl,
    Sum.elim_inr, Function.comp, Function.update_self]
  exact ⟨fun h => h.elim (fun ⟨c, hc⟩ => ⟨_, hc⟩) fun ⟨i, hi⟩ => ⟨_, hi⟩, fun
    | ⟨.elt c, hc⟩ => .inl ⟨c, hc⟩
    | ⟨.num i, hi⟩ => .inr ⟨i, hi⟩⟩

/-! ### Fixed points -/

/-- "The tuple with the names `c` is in stage `t`", for an inflationary fixed point. If `χ` has a
formula for each tuple of names, saying that the tuple is in `R`, then `T χ c` says that the tuple
with the names `c` is in the set that the body defines from `R`. -/
private def stageFormula {m : ℕ} (T : ((Fin m → Name k n) → Target L k) → (Fin m → Name k n) →
    Target L k) : ℕ → (Fin m → Name k n) → Target L k
  | 0, _ => ⊥
  | t + 1, c => stageFormula T t c ⊔ T (stageFormula T t) c

/-- If `T` is correct for one step, on a set `A` of assignments, then all stages are correct. -/
private theorem realize_stageFormula [L.Structure M] {m : ℕ}
    {T : ((Fin m → Name k n) → Target L k) → (Fin m → Name k n) → Target L k}
    {F : Set (Fin m → Dom M n) → Set (Fin m → Dom M n)} {A : Set (Fin k → M)}
    (hT : ∀ χ R, (∀ a ∈ A, ∀ c, (χ c).Realize a ↔ value a ∘ c ∈ R) →
      ∀ a ∈ A, ∀ c, (T χ c).Realize a ↔ value a ∘ c ∈ F R) (t : ℕ) :
    ∀ a ∈ A, ∀ c, (stageFormula T t c).Realize a ↔ value a ∘ c ∈ IFP.stage F t := by
  induction t with
  | zero => simp [stageFormula, IFP.stage]
  | succ t ih =>
    intro a ha c
    rw [stageFormula, realize_max, IFP.stage_succ, ih a ha, hT _ _ ih a ha, Set.mem_union]

/-! ### Free variables and sizes -/

/-- If a formula has the truth value `P` however the variables in `l` are changed, then `P` is also
the truth value after quantifying them. -/
private theorem realize_foldr_ex [L.Structure M] {χ : Target L k} {P : Prop} (l : List (Fin k))
    {a : Fin k → M} (h : ∀ b, (∀ p ∉ l, b p = a p) → (χ.Realize b ↔ P)) :
    (l.foldr .ex χ).Realize a ↔ P := by
  induction l generalizing a with
  | nil => exact h a fun _ _ => rfl
  | cons p l ih =>
    have : Nonempty M := ⟨a p⟩
    rw [List.foldr_cons, realize_ex]
    refine (exists_congr fun c => ih fun b hb => h b fun q hq => ?_).trans (exists_const M)
    obtain ⟨hqp, hql⟩ := not_or.1 (List.mem_cons.not.1 hq)
    rw [hb q hql, Function.update_of_ne hqp]

/-- Quantified variables are not free. -/
private theorem freeVars_foldr_ex (χ : Target L k) (l : List (Fin k)) :
    (l.foldr .ex χ).freeVars ⊆ {p | p ∉ l} := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, freeVars_ex]
    exact fun q hq => by simpa using ⟨hq.2, ih hq.1⟩

/-- "`Nat.card M = n`". For a nonempty `M` and `n = 0` this says that `M` is infinite. -/
private def cardFormula (p : Fin k) : ℕ → Target L k
  | 0 => .not (.iSup fun m : ℕ => exactly m p ⊤)
  | n + 1 => exactly (n + 1) p ⊤

private theorem realize_cardFormula [L.Structure M] (p : Fin k) (n : ℕ) (a : Fin k → M) :
    (cardFormula p n : Target L k).Realize a ↔ Nat.card M = n := by
  have : Nonempty M := ⟨a p⟩
  have h (m : ℕ) : (exactly m p ⊤ : Target L k).Realize a ↔ ENat.card M = m := by
    simp [Set.encard_univ]
  rcases finite_or_infinite M with hM | hM
  · rcases n with - | n <;> simp only [cardFormula, realize_not, realize_iSup, h,
      ENat.card_eq_coe_natCard, Nat.cast_inj]
    simp [Nat.card_pos.ne']
  · rcases n with - | n <;> simp only [cardFormula, realize_not, realize_iSup, h,
      ENat.card_eq_top_of_infinite, Nat.card_eq_zero_of_infinite, ENat.top_ne_natCast] <;> simp

/-! ### First-order formulas -/

/-- "The values of `c` and `d` are equal." -/
private def equalFormula : Name k n → Name k n → Target L k
  | .inl p, .inl q => .equal p q
  | c, d => if c = d then ⊤ else ⊥

private theorem realize_equalFormula [L.Structure M] (c d : Name k n) (a : Fin k → M) :
    (equalFormula c d : Target L k).Realize a ↔ value a c = value a d := by
  rcases c with p | i <;> rcases d with q | j <;> simp only [equalFormula]
  case inl.inl => simp
  all_goals split_ifs <;> simp_all

variable [L.IsRelational]

/-- "The values of `c` are in the relation `R`." A relation of `L` holds only between elements, so
all names must be variables. The order holds only between numbers, so it is decided here. -/
private def relFormula : {l : ℕ} → (language L).Relations l → (Fin l → Name k n) → Target L k
  | _, .inl R, c => .iSup fun g : {g // c = .inl ∘ g} => .rel R g
  | _, .inr .le, c => match c 0, c 1 with
    | .inr i, .inr j => if i ≤ j then ⊤ else ⊥
    | _, _ => ⊥

private theorem realize_relFormula [L.Structure M] {l : ℕ} (R : (language L).Relations l)
    (c : Fin l → Name k n) (a : Fin k → M) :
    (relFormula R c).Realize a ↔ RelMap R (value a ∘ c) := by
  rcases R with R | R
  · change _ ↔ ∃ ys, value a ∘ c = Dom.elt ∘ ys ∧ RelMap R ys
    simp only [relFormula, realize_iSup, realize_rel]
    refine ⟨fun ⟨⟨g, hg⟩, h⟩ => ⟨a ∘ g, congrArg (value a ∘ ·) hg, h⟩, fun ⟨ys, hys, h⟩ => ?_⟩
    have hc (t : Fin l) : ∃ p, c t = .inl p ∧ a p = ys t := by
      have := congrFun hys t
      rcases ht : c t with p | i <;> simp_all
    choose g hg hga using hc
    exact ⟨⟨g, funext hg⟩, by rwa [show a ∘ g = ys from funext hga]⟩
  · cases R
    change _ ↔ ∃ i j, value a (c 0) = .num i ∧ value a (c 1) = .num j ∧ i ≤ j
    rcases h0 : c 0 with p | i <;> rcases h1 : c 1 with q | j <;> simp only [relFormula, h0, h1]
    case inr.inr => split_ifs <;> simp_all
    all_goals simp

/-- The translation of a first-order formula whose variables have the names `e`. -/
private noncomputable def translateFO [NeZero k] : {j : ℕ} →
    (language L).BoundedFormula α j → (α ⊕ Fin j → Name k n) → Target L k
  | _, .falsum, _ => ⊥
  | _, .equal s t, e => equalFormula (e (termVar s)) (e (termVar t))
  | _, .rel R ts, e => relFormula R fun i => e (termVar (ts i))
  | _, .imp φ ψ, e => (translateFO φ e).imp (translateFO ψ e)
  | j, .all φ, e => (exDom (spare e) fun c =>
      (translateFO φ (Sum.elim (e ∘ .inl) (Fin.snoc (e ∘ .inr) c : Fin (j + 1) → _))).not).not

private theorem realize_translateFO [L.Structure M] [NeZero k] [Finite α] {j : ℕ}
    (φ : (language L).BoundedFormula α j) (hφ : Nat.card (α ⊕ Fin j) + quantifierRank φ ≤ k)
    {e : α ⊕ Fin j → Name k n} {v : α → Dom M n} {xs : Fin j → Dom M n} {a : Fin k → M}
    (ha : value a ∘ e = Sum.elim v xs) : (translateFO φ e).Realize a ↔ φ.Realize v xs := by
  induction φ generalizing a with
  | falsum => simp [translateFO, BoundedFormula.Realize]
  | equal s t =>
    simp only [translateFO, realize_equalFormula, BoundedFormula.Realize, realize_termVar, ← ha,
      Function.comp]
  | rel R ts =>
    simp only [translateFO, realize_relFormula, BoundedFormula.Realize, realize_termVar, ← ha]
    rfl
  | imp φ ψ ihφ ihψ =>
    rw [quantifierRank_imp] at hφ
    simp only [translateFO, realize_imp, BoundedFormula.realize_imp, ihφ (by omega) ha,
      ihψ (by omega) ha]
  | @all j φ ih =>
    rw [quantifierRank_all] at hφ
    have hj : Nat.card (α ⊕ Fin (j + 1)) + quantifierRank φ ≤ k := by
      simp only [Nat.card_sum, Nat.card_fin] at hφ ⊢
      omega
    rw [translateFO, realize_not, realize_exDom (P := fun x => ¬ φ.Realize v (Fin.snoc xs x))
      (by omega) (fun c b hb => ?_) ha, not_exists_not, BoundedFormula.realize_all]
    rw [realize_not, ih hj (xs := Fin.snoc xs (value b c)) (funext <| Sum.rec
      (fun x => congrFun hb (.inl x)) (Fin.lastCases (by simp) fun i => ?_))]
    simpa using congrFun hb (.inr i)

/-! ### The translation for one size -/

/-- The translation of `φ` for numbers up to `n`. The free variables have the names `e`. For each
relation variable and each tuple of names, `env` has the formula that replaces the atom. -/
private noncomputable def translate [NeZero k] : {Γ : List ℕ} → {α : Type w} → Formula L Γ α →
    (α → Name k n) → ScopedEnv (fun l => (Fin l → Name k n) → Target L k) Γ → Target L k
  | _, _, .ofFO φ, e, _ => translateFO φ (Sum.elim e Fin.elim0)
  | _, _, .rel r ts, e, env => env r fun i => e (termVar (ts i))
  | _, _, .neg φ, e, env => (translate φ e env).not
  | _, _, .conj φ ψ, e, env => translate φ e env ⊓ translate ψ e env
  | _, _, .ex φ, e, env => exDom (spare e) fun c => translate φ (Option.elim · c e) env
  | _, _, .op .atLeast body args, e, env => match e (termVar (args (0 : Fin 1))) with
    | .inl _ => ⊥
    | .inr i => .atLeast i (spare e)
      (translate (body (0 : Fin 1)) (Sum.elim e fun _ => .inl (spare e)) env)
  | _, _, .op (.ifp _) body args, e, env =>
    .iSup fun t : ℕ => stageFormula (fun χ c => translate (body (0 : Fin 1)) (Sum.elim e c)
      (ScopedEnv.cons χ env)) t fun i => e (termVar (args i))

/-- The translation is correct for every assignment `a` that gives the names `e` the values `v`, if
the formulas in `env` are correct for all such assignments. -/
private theorem realize_translate [L.Structure M] [NeZero k] {Γ : List ℕ} (φ : Formula L Γ α)
    (hα : Finite α) (hφ : pebbleBound φ ≤ k) {e : α → Name k n} {v : α → Dom M n}
    {env : ScopedEnv (fun l => (Fin l → Name k n) → Target L k) Γ}
    {ρ : Operator.RelEnv Γ (Dom M n)}
    (hρ : ∀ a, value a ∘ e = v → ∀ {l} (r : Operator.RelVar Γ l) c,
      (env r c).Realize a ↔ value a ∘ c ∈ ρ r)
    {a : Fin k → M} (ha : value a ∘ e = v) :
    (translate φ e env).Realize a ↔ φ.Realize (interpretation M n) ρ v := by
  induction φ generalizing a with
  | ofFO φ =>
    refine realize_translateFO φ ?_ (funext <| Sum.rec (congrFun ha) (Fin.elim0 ·))
    simp only [pebbleBound, Nat.card_sum, Nat.card_fin] at hφ ⊢
    omega
  | rel r ts =>
    simp only [translate, hρ a ha, Operator.Formula.realize_rel, realize_termVar, ← ha]
    rfl
  | neg φ ih =>
    rw [translate, realize_not, ih hα hφ hρ ha, Operator.Formula.realize_neg]
  | conj φ ψ ihφ ihψ =>
    obtain ⟨h₁, h₂⟩ := max_le_iff.1 hφ
    rw [translate, realize_min, ihφ hα h₁ hρ ha, ihψ hα h₂ hρ ha, Operator.Formula.realize_conj]
  | ex φ ih =>
    have hk := (le_pebbleBound φ).trans hφ
    rw [Finite.card_option] at hk
    refine realize_exDom (by omega) (fun c b hb => ?_) ha
    exact ih inferInstance hφ (fun b hb => hρ b (funext fun x => congrFun hb (some x)))
      (funext <| Option.rec rfl (congrFun hb))
  | @op Γ α o body args ih =>
    have hbody {m : ℕ} {b : Fin k → M} {c : Fin m → Name k n} {xs : Fin m → Dom M n}
        (hb : value b ∘ Sum.elim e c = Sum.elim v xs) : value b ∘ e = v :=
      funext fun x => congrFun hb (.inl x)
    cases o with
    | atLeast =>
      have hk : max 1 (Nat.card (α ⊕ Fin 1)) ≤ k := (le_pebbleBound (body (0 : Fin 1))).trans hφ
      rw [Nat.card_sum, Nat.card_fin] at hk
      have h (c : M) := ih (0 : Fin 1) inferInstance hφ (e := Sum.elim e fun _ => .inl (spare e))
        (v := Sum.elim v fun _ => .elt c) (fun b hb => hρ b (hbody hb))
        (a := Function.update a (spare e) c) (funext <| Sum.rec
          (congrFun ((value_update_spare (by omega) e a c).trans ha)) fun _ => by simp)
      have hx := congrFun ha (termVar (args (0 : Fin 1)))
      simp only [translate, Operator.Formula.Realize, interpretation, realize_termVar, ← hx,
        Function.comp, ScopedEnv.append_empty]
      rcases e (termVar (args (0 : Fin 1))) with p | i <;> simp [h]
    | ifp m =>
      simp only [translate, realize_iSup, Operator.Formula.Realize, interpretation,
        IFP.interpretation, ScopedEnv.append_cons, ScopedEnv.append_empty, IFP.mem_ifpVal,
        realize_termVar]
      rw [show (fun i => v (termVar (args i))) = value a ∘ fun i => e (termVar (args i)) from
        funext fun i => (congrFun ha _).symm]
      refine exists_congr fun t => realize_stageFormula (A := {a | value a ∘ e = v})
        (fun χ R hχ b hb c => ?_) t a ha _
      refine ih (0 : Fin 1) inferInstance hφ (fun a' ha' l r c' => ?_) (by rw [Sum.comp_elim, hb])
      cases r with
      | here => exact hχ a' (hbody ha') c'
      | there r => exact hρ a' (hbody ha') r c'

/-! ### The translation for all sizes -/

open Classical in
/-- The formula of `C^k_{∞ω}` for an FPC formula whose free variable `x` has the name `f x`. The
quantifiers in front remove the other free variables, on which the truth value does not depend. -/
private noncomputable def toCounting [NeZero k] (φ : Formula L [] α) (f : α → Fin k) :
    Target L k :=
  ((List.finRange k).filter (· ∉ Set.range f)).foldr .ex (.iSup fun n : ℕ =>
    cardFormula 0 n ⊓ translate (n := n) φ (fun x => .inl (f x)) ScopedEnv.empty)

private theorem realize_toCounting [L.Structure M] [NeZero k] [Finite α] (φ : Formula L [] α)
    (hφ : pebbleBound φ ≤ k) (f : α → Fin k) (a : Fin k → M) :
    (toCounting φ f).Realize a ↔ Holds φ (a ∘ f) := by
  refine realize_foldr_ex _ fun b hb => ?_
  have hf : b ∘ f = a ∘ f := funext fun x => hb _ (by simp)
  simp only [realize_iSup, realize_min, realize_cardFormula, exists_eq_left']
  rw [Holds, ← hf]
  exact realize_translate φ ‹_› hφ (fun _ _ _ r => nomatch r) rfl

private theorem freeVars_toCounting [NeZero k] (φ : Formula L [] α) (f : α → Fin k) :
    (toCounting φ f).freeVars ⊆ Set.range f :=
  (freeVars_foldr_ex _ _).trans fun p hp => by simpa using hp

end Translation

/-- **Fixed-point logic with counting is contained in infinitary counting logic with finitely many
variables.** Let `φ` be a formula of FPC without free number variables: its free variables, in the
finite type `α`, are elements. Let `k ≥ pebbleBound φ`, and let `f` name the free variables among
the `k` variables of `C^k_{∞ω}`. Then one formula `ψ` of `C^k_{∞ω}`, with free variables in the
range of `f`, is equivalent to `φ` in every structure with an element, of any size. In particular
`k = pebbleBound φ` works, and a sentence `φ` gives a sentence `ψ`. The vocabulary may be infinite.
All index types of disjunctions in `ψ` are in `Type`. On an infinite structure the equivalence holds
too, but `Holds` has no meaning in the cited papers there.

For the logic of this library, this is the inclusion in Lemma 3.2 of Grädel and Otto
[GradelOtto1993], who treat the formulas without free number variables. Three things differ. Their
logic has two sorts of variables, and a translation of it into the logic here is not proved. They
state that the inclusion is strict, which is not proved here. And since `k ≥ 1`, an assignment
`Fin k → M` needs an element, so the statement says nothing about the empty structure, which they do
not discuss. -/
theorem exists_infinitaryCountingFormula {L : Language.{u, v}} [L.IsRelational] {α : Type w}
    [Finite α] {k : ℕ} (φ : Formula L [] α) (hφ : pebbleBound φ ≤ k) (f : α → Fin k) :
    ∃ ψ : FiniteVariable.InfinitaryCountingFormula.{0, u, v} L k, ψ.freeVars ⊆ Set.range f ∧
      ∀ (M : Type z) [L.Structure M] (a : Fin k → M), ψ.Realize a ↔ Holds φ (a ∘ f) := by
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 (le_of_max_le_left ((le_pebbleBound φ).trans hφ))⟩
  exact ⟨toCounting φ f, freeVars_toCounting φ f, fun M _ a => realize_toCounting φ hφ f a⟩

end FPC

open FPC

/-- **Fixed-point logic with counting is invariant under the infinite bijective game.** If
Duplicator wins the infinite bijective `k`-pebble game from `(S, a, b)`, then `a` and `b` satisfy
the same formulas `φ` with `pebbleBound φ ≤ k` whose free variables are placed pebbles. The free
variables are elements; `φ` may bind number variables, but it has no free ones.

Dawar [Dawar2015], Theorem 2.3, has the corresponding statement for sentences, finite structures and
equivalence in `C^k`, without an explicit `k`, and credits it to Immerman and Lander. That logic has
two sorts of variables. The number variables range over `ℕ`, and a term bounds each number
quantifier. Since an assignment of `k ≥ 1` pebbles needs an element, the statement here says nothing
about empty structures. -/
theorem BijPebbleWinsForever.holds_iff {L : Language.{u, v}} [L.IsRelational] {M : Type z}
    {N : Type z'} [L.Structure M] [L.Structure N] {k : ℕ} {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} (h : BijPebbleWinsForever L S a b) {α : Type w} [Finite α]
    {φ : Formula L [] α} (hφ : pebbleBound φ ≤ k) {f : α → Fin k} (hf : ∀ x, f x ∈ S) :
    Holds φ (a ∘ f) ↔ Holds φ (b ∘ f) := by
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 (le_of_max_le_left ((le_pebbleBound φ).trans hφ))⟩
  rw [← realize_toCounting φ hφ f a, ← realize_toCounting φ hφ f b]
  exact h.realize_infinitaryGenFormula_iff
    ((freeVars_toCounting φ f).trans (Set.range_subset_iff.2 hf))

end Cslib.Logic.FO
