/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.ImageCollision
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared symbolic-table, affine-form, and oracle-tabulation helpers for generic-group proofs

This module factors the low-level symbolic-table, affine-form, oracle-tabulation, and pairwise
collision union-bound helpers shared between `GenericGroup.LinearGame` and the adaptive one-more
GGM lower bounds in `Crypto.Models.GGMOneMore`.

## Main definitions

* `Cslib.Crypto.GenericGroup.AffForm`, `Cslib.Crypto.GenericGroup.affEval`,
  `Cslib.Crypto.GenericGroup.affComb`, `Cslib.Crypto.GenericGroup.affStartKey`,
  `Cslib.Crypto.GenericGroup.affStartVal`: affine forms `sum_i coeff_i * X_i + const` over
  `ZMod q`.
* `Cslib.Crypto.GenericGroup.draw`, `Cslib.Crypto.GenericGroup.tabulateM`: uniform finset draw
  with fallback and list-indexed oracle tabulation.
* `Cslib.Crypto.GenericGroup.tableRep`, `Cslib.Crypto.GenericGroup.tableKeyOf`,
  `Cslib.Crypto.GenericGroup.tableFreshLabels`, `Cslib.Crypto.GenericGroup.tableFreshValues`,
  `Cslib.Crypto.GenericGroup.tableFreshConsts`, `Cslib.Crypto.GenericGroup.TableClash`:
  polymorphic symbolic key-table operations bridging to `RandomPermutation`.

## Main results

* `Cslib.Crypto.GenericGroup.isCostBounded_tabulateM`,
  `Cslib.Crypto.GenericGroup.interpret_tabulateM_pure`,
  `Cslib.Crypto.GenericGroup.map_bind_eq_of_step`,
  `Cslib.Crypto.GenericGroup.map_run_tabulateM`: cost, pure-interpretation, and stateful-simulation
  lemmas for `tabulateM`.
* `Cslib.Crypto.GenericGroup.invLookup_tableRep`,
  `Cslib.Crypto.GenericGroup.lookup_tableRep_of_mem`,
  `Cslib.Crypto.GenericGroup.unusedRange_tableRep`,
  `Cslib.Crypto.GenericGroup.unusedDomain_tableRep`: lazy-permutation representation lemmas for
  symbolic key tables.
* `Cslib.Crypto.GenericGroup.Internal.toOuterMeasure_pairs_le_of_bound`,
  `Cslib.Crypto.GenericGroup.Internal.toOuterMeasure_hasImageCollision_le_of_bound`: generic
  `C(n, 2) * eps` pairwise collision union bounds.
-/

public section

namespace Cslib.Crypto.GenericGroup

open Probability OracleComp RandomOracle
open scoped BigOperators ENNReal

/-! ### Affine forms over `ZMod q` -/

section AffineForms

variable {ι : Type} {q : ℕ}

/-- An affine form `sum_i coeff i * X_i + const` in `iota`-indexed variables over `ZMod q`. -/
@[ext]
structure AffForm (ι : Type) (q : ℕ) where
  /-- Linear coefficients of the variables. -/
  coeff : ι → ZMod q
  /-- Constant term. -/
  const : ZMod q

instance [DecidableEq (ι → ZMod q)] : DecidableEq (AffForm ι q) :=
  fun a b => decidable_of_iff (a.coeff = b.coeff ∧ a.const = b.const)
    ⟨fun ⟨h1, h2⟩ => AffForm.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance : Zero (AffForm ι q) := ⟨⟨0, 0⟩⟩

/-- Evaluate the affine form `K` at `x : iota -> ZMod q`. -/
@[expose] def affEval [Fintype ι] (x : ι → ZMod q) (K : AffForm ι q) : ZMod q :=
  ∑ i, K.coeff i * x i + K.const

/-- Linear combination `c1 * K1 + c2 * K2` of two affine forms. -/
@[expose] def affComb (c₁ : ZMod q) (K₁ : AffForm ι q) (c₂ : ZMod q) (K₂ : AffForm ι q) :
    AffForm ι q :=
  ⟨c₁ • K₁.coeff + c₂ • K₂.coeff, c₁ * K₁.const + c₂ * K₂.const⟩

@[simp] theorem affEval_zero_left [Fintype ι] (x : ι → ZMod q) (b : ZMod q) :
    affEval x (⟨0, b⟩ : AffForm ι q) = b := by
  simp [affEval]

@[simp] theorem affEval_zero [Fintype ι] (x : ι → ZMod q) :
    affEval x (0 : AffForm ι q) = 0 :=
  affEval_zero_left x 0

theorem affEval_comb [Fintype ι] (x : ι → ZMod q) (c₁ c₂ : ZMod q) (K₁ K₂ : AffForm ι q) :
    affEval x (affComb c₁ K₁ c₂ K₂) = c₁ * affEval x K₁ + c₂ * affEval x K₂ := by
  simp only [affEval, affComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The affine form of an input: `1` for the generator (`none`), and `X_i` for input `some i`. -/
@[expose] def affStartKey [DecidableEq ι] : Option ι → AffForm ι q
  | none => ⟨0, 1⟩
  | some i => ⟨Pi.single i 1, 0⟩

/-- The scalar value of an input at `x`: `1` for `none`, and `x i` for `some i`. -/
@[expose] def affStartVal (x : ι → ZMod q) : Option ι → ZMod q
  | none => 1
  | some i => x i

theorem affEval_affStartKey [Fintype ι] [DecidableEq ι] (x : ι → ZMod q) (o : Option ι) :
    affEval x (affStartKey o) = affStartVal x o := by
  cases o <;> simp [affEval, affStartKey, affStartVal, Pi.single_apply]

end AffineForms

/-! ### Uniform draw fallback and oracle tabulation -/

section Tabulation

/-- Draw uniformly from a finset `s : Finset (ZMod q)`, or uniformly from `ZMod q` if `s` is empty.
-/
@[expose] noncomputable def draw {q : ℕ} [NeZero q] (s : Finset (ZMod q)) : PMF (ZMod q) :=
  if h : s.Nonempty then PMF.uniformOfFinset s h else PMF.uniformOfFintype (ZMod q)

/-- Run `act key` for each `key` in a list and return the resulting lookup table (`0` off-list). -/
@[expose] def tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    (act : K → OracleComp spec R) : List K → OracleComp spec (K → R)
  | [] => pure 0
  | key :: l => do
    let r ← act key
    let t ← tabulateM act l
    return Function.update t key r

/-- Cost bound for `tabulateM` when each entry action has cost at most `c`. -/
theorem isCostBounded_tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    {cost : I → ℕ} {c : ℕ} {act : K → OracleComp spec R}
    (hact : ∀ key, OracleComp.IsCostBounded cost (act key) c) (l : List K) :
    OracleComp.IsCostBounded cost (tabulateM act l) (l.length * c) := by
  induction l with
  | nil => simpa [tabulateM] using OracleComp.IsCostBounded.pure (cost := cost) (0 : K → R) 0
  | cons key l ih =>
    exact ((hact key).bind fun _ => ih.bind_pure).mono (by simp [Nat.succ_mul]; omega)

/-- Query bound for `tabulateM` when each entry action makes at most `1` query. -/
theorem isQueryBounded_tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    {act : K → OracleComp spec R} (hact : ∀ key, (act key).IsQueryBounded 1) (l : List K) :
    (tabulateM act l).IsQueryBounded l.length := by
  simpa using isCostBounded_tabulateM (cost := fun _ => 1) (c := 1) hact l

/-- Against deterministic answers, tabulation returns the table of answers on the list. -/
theorem interpret_tabulateM_pure {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    (h : (i : I) → PMF (spec i)) (act : K → OracleComp spec R) (g : K → R)
    (hact : ∀ key, OracleComp.interpret h (act key) = PMF.pure (g key)) (l : List K) :
    OracleComp.interpret h (tabulateM act l) =
      PMF.pure fun key => if key ∈ l then g key else 0 := by
  induction l with
  | nil => simp only [tabulateM, OracleComp.interpret_pure, List.not_mem_nil, ite_false]; rfl
  | cons key l ih =>
    simp only [tabulateM, interp_norm, pmf_norm, hact, ih]
    congr 1 with k' : 1
    by_cases hk : k' = key <;> simp [hk]

/-- One step of a sequential composition, read through `psi` and `r`, is a step of another when the
first stages correspond through `phi` and `r` and every continuation from a state satisfying `I`
does. -/
theorem map_bind_eq_of_step {A A' B B' σ σ' : Type} (φ : A → A') (ψ : B → B')
    (r : σ → σ') (I : σ → Prop) {m : PMF (A × σ)} {m' : PMF (A' × σ')}
    (hm : m.map (fun x => (φ x.1, r x.2)) = m') (hI : ∀ a s, (a, s) ∈ m.support → I s)
    (f : A × σ → PMF (B × σ)) (f' : A' × σ' → PMF (B' × σ'))
    (hf : ∀ a s, I s → (f (a, s)).map (fun x => (ψ x.1, r x.2)) = f' (φ a, r s)) :
    (m.bind f).map (fun x => (ψ x.1, r x.2)) = m'.bind f' := by
  rw [PMF.map_bind, ← hm, PMF.bind_map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => hf x.1 x.2 (hI x.1 x.2 hx)

/-- Tabulation under a stateful handler, read through `phi` entrywise and `r` on states, is
tabulation under another handler when each entry is. -/
theorem map_run_tabulateM {I I' K R R' Q Q' : Type} {spec : OracleSpec I}
    {spec' : OracleSpec I'} [DecidableEq K] [Zero R] [Zero R']
    (h : (i : I) → StateT Q PMF (spec i)) (h' : (i : I') → StateT Q' PMF (spec' i))
    (act : K → OracleComp spec R) (act' : K → OracleComp spec' R') (φ : R → R') (hφ : φ 0 = 0)
    (r : Q → Q') (I : Q → Prop)
    (hpres : ∀ i s, I s → ∀ a s', (a, s') ∈ (h i s).support → I s')
    (hstep : ∀ key s, I s → ((OracleComp.interpret h (act key)).run s).map
      (fun x => (φ x.1, r x.2)) = (OracleComp.interpret h' (act' key)).run (r s))
    (l : List K) (s : Q) (hs : I s) :
    ((OracleComp.interpret h (tabulateM act l)).run s).map (fun x => (fun k => φ (x.1 k), r x.2)) =
      (OracleComp.interpret h' (tabulateM act' l)).run (r s) := by
  induction l generalizing s with
  | nil => simp [tabulateM, interp_norm, pmf_norm, Pi.zero_def, hφ]
  | cons key l ih =>
    simp only [tabulateM, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact map_bind_eq_of_step φ (fun (t : K → R) k => φ (t k)) r I (hstep key s hs)
      (OracleComp.run_interpret_invariant h I hpres (act key) s hs) _ _
      fun a s₁ hs₁ => map_bind_eq_of_step (fun (t : K → R) k => φ (t k))
        (fun (t : K → R) k => φ (t k)) r I (ih s₁ hs₁)
        (OracleComp.run_interpret_invariant h I hpres _ s₁ hs₁) _ _ fun t s₂ _ => by
          rw [PMF.pure_map]
          congr 2 with k'
          by_cases hk : k' = key <;> simp [hk]

/-- Projecting away the bad flag on `withBadFlag step` agrees with projecting `step` directly. -/
theorem withBadFlag_map_state {I Q Q' B : Type} {spec : I → Type}
    (step : (i : I) → Q → PMF (spec i × (Q × Bool))) (i : I) (s : Q × Bool) (φ : spec i → B)
    (r : Q → Q') {m : PMF (B × Q')}
    (h : ((step i s.1).map fun ⟨a, q, _⟩ => (φ a, r q)) = m) :
    ((withBadFlag step i).run s).map (fun ⟨a, q, _⟩ => (φ a, r q)) = m := by
  simpa only [StateT.run, withBadFlag, PMF.map_comp, Function.comp_def, Prod.map_fst,
    Prod.map_snd, id_eq] using h

end Tabulation

/-! ### Symbolic key tables and lazy-permutation bridge -/

section KeyTable

variable {K : Type} {q : ℕ}

/-- Evaluate a symbolic key table at `eval : K -> ZMod q` to obtain a lazy-permutation cache. -/
@[expose] def tableRep (eval : K → ZMod q) (tab : List (K × ZMod q)) :
    RandomPermutation.Cache (ZMod q) :=
  tab.map fun e => (eval e.1, e.2)

/-- Look up the symbolic key associated with handle `ell` in `tab`. -/
@[expose] def tableKeyOf (tab : List (K × ZMod q)) (ℓ : ZMod q) : Option K :=
  (tab.map Prod.swap).lookup ℓ

/-- Unused `ZMod q` handles not yet present in `tab`. -/
@[expose] def tableFreshLabels [NeZero q] (tab : List (K × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun ℓ => ℓ ∉ tab.map Prod.snd

/-- Scalar values in `ZMod q` not yet taken under `eval` by any key in `tab`. -/
@[expose] def tableFreshValues [NeZero q] (eval : K → ZMod q) (tab : List (K × ZMod q)) :
    Finset (ZMod q) :=
  Finset.univ.filter fun y => y ∉ tab.map fun e => eval e.1

/-- Constant scalars `b` whose constant key `constKey b` is not yet a key of `tab`. -/
@[expose] def tableFreshConsts [DecidableEq K] [NeZero q] (constKey : ZMod q → K)
    (tab : List (K × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun b => constKey b ∉ tab.map Prod.fst

/-- Some key of `tab` other than `key` agrees with `key` under `eval`. -/
@[expose] def TableClash (eval : K → ZMod q) (tab : List (K × ZMod q)) (key : K) : Prop :=
  ∃ e ∈ tab, e.1 ≠ key ∧ eval e.1 = eval key

instance [DecidableEq K] (eval : K → ZMod q) (tab : List (K × ZMod q)) (key : K) :
    Decidable (TableClash eval tab key) := by
  unfold TableClash; infer_instance

/-- Inverse lookup in `tableRep eval tab` equals evaluating `tableKeyOf tab ell`. -/
theorem invLookup_tableRep (eval : K → ZMod q) (tab : List (K × ZMod q)) (ℓ : ZMod q) :
    RandomPermutation.invLookup (tableRep eval tab) ℓ = (tableKeyOf tab ℓ).map eval := by
  unfold RandomPermutation.invLookup tableRep tableKeyOf
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨key, m⟩ := e
    simp only [List.map_cons, Prod.swap_prod_mk, List.lookup_cons]
    cases ℓ == m <;> simp only [ih, Option.map_some]

/-- In a table whose representation is a partial bijection, looking up `eval key` for any table
entry `(key, ell)` returns `some ell`. -/
theorem lookup_tableRep_of_mem {eval : K → ZMod q} {tab : List (K × ZMod q)}
    (hpb : RandomPermutation.IsPartialBijection (tableRep eval tab)) {key : K} {ℓ : ZMod q}
    (hmem : (key, ℓ) ∈ tab) : (tableRep eval tab).lookup (eval key) = some ℓ := by
  obtain ⟨π, hπ⟩ := hpb
  have hm : (eval key, ℓ) ∈ tableRep eval tab := List.mem_map.mpr ⟨(key, ℓ), hmem, rfl⟩
  cases hlu : (tableRep eval tab).lookup (eval key) with
  | none => exact absurd rfl (RandomPermutation.lookup_eq_none_iff.mp hlu _ hm)
  | some m => exact congrArg some ((hπ.apply_of_lookup_eq_some hlu).symm.trans (hπ _ hm))

/-- In a table whose representation is a partial bijection, a successful key lookup determines the
corresponding lookup in `tableRep`. -/
theorem lookup_tableRep_of_lookup [BEq K] [LawfulBEq K] {eval : K → ZMod q}
    {tab : List (K × ZMod q)} (hpb : RandomPermutation.IsPartialBijection (tableRep eval tab))
    {key : K} {ℓ : ZMod q} (h : tab.lookup key = some ℓ) :
    (tableRep eval tab).lookup (eval key) = some ℓ :=
  lookup_tableRep_of_mem hpb (List.mem_of_lookup_eq_some h)

/-- Unused range values of `tableRep eval tab` are exactly `tableFreshLabels tab`. -/
theorem unusedRange_tableRep [NeZero q] (eval : K → ZMod q) (tab : List (K × ZMod q)) :
    RandomPermutation.unusedRange (tableRep eval tab) = tableFreshLabels tab := by
  ext y
  simp only [RandomPermutation.unusedRange, tableFreshLabels, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.invLookup_eq_none_iff, tableRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

/-- Unused domain values of `tableRep eval tab` are exactly `tableFreshValues eval tab`. -/
theorem unusedDomain_tableRep [NeZero q] (eval : K → ZMod q) (tab : List (K × ZMod q)) :
    RandomPermutation.unusedDomain (tableRep eval tab) = tableFreshValues eval tab := by
  ext y
  simp only [RandomPermutation.unusedDomain, tableFreshValues, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.lookup_eq_none_iff, tableRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

/-- An unused value under `eval` is an unused constant whenever `eval (constKey b) = b`. -/
theorem tableFreshValues_subset_freshConsts [DecidableEq K] [NeZero q] {eval : K → ZMod q}
    {constKey : ZMod q → K} (hconst : ∀ b, eval (constKey b) = b) (tab : List (K × ZMod q)) :
    tableFreshValues eval tab ⊆ tableFreshConsts constKey tab := by
  intro y hy
  simp only [tableFreshValues, tableFreshConsts, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_map] at hy ⊢
  exact fun ⟨e, he, heq⟩ => hy ⟨e, he, by rw [heq, hconst]⟩

/-- For an unused constant `b`, `constKey b` clashes in `tab` iff `b` is not in
`tableFreshValues eval tab`. -/
theorem tableClash_iff_notMem_freshValues [DecidableEq K] [NeZero q] {eval : K → ZMod q}
    {constKey : ZMod q → K} (hconst : ∀ b, eval (constKey b) = b) {tab : List (K × ZMod q)}
    {b : ZMod q} (hb : b ∈ tableFreshConsts constKey tab) :
    TableClash eval tab (constKey b) ↔ b ∉ tableFreshValues eval tab := by
  simp only [TableClash, tableFreshConsts, tableFreshValues, Finset.mem_filter, Finset.mem_univ,
    true_and, not_not, List.mem_map] at hb ⊢
  exact ⟨fun ⟨e, he, _, heq⟩ => ⟨e, he, by rw [heq, hconst]⟩,
    fun ⟨e, he, heq⟩ => ⟨e, he, fun hK => hb ⟨e, he, hK⟩, by rw [heq, hconst]⟩⟩

end KeyTable

/-! ### Internal pairwise collision union bounds -/

namespace Internal

/-- Under any measure `mu : PMF alpha` whose pairwise collision probability between distinct keys of
`s` is at most `eps`, some two distinct keys of `s` collide with probability at most
`s.card.choose 2 * eps`. -/
theorem toOuterMeasure_pairs_le_of_bound {α K β : Type*} (μ : PMF α) (eval : α → K → β)
    {ε : ℝ≥0∞} (s : Finset K)
    (hε : ∀ K₁ ∈ s, ∀ K₂ ∈ s, K₁ ≠ K₂ → μ.toOuterMeasure {x | eval x K₁ = eval x K₂} ≤ ε) :
    μ.toOuterMeasure {x | ∃ K₁ ∈ s, ∃ K₂ ∈ s, K₁ ≠ K₂ ∧ eval x K₁ = eval x K₂} ≤
      (s.card.choose 2 : ℝ≥0∞) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert K s hK ih =>
    rw [Finset.card_insert_of_notMem hK, Nat.choose_succ_succ', Nat.choose_one_right,
      Nat.cast_add, add_mul, add_comm]
    have hsub : ∀ K₁ ∈ s, ∀ K₂ ∈ s, K₁ ≠ K₂ →
        μ.toOuterMeasure {x | eval x K₁ = eval x K₂} ≤ ε :=
      fun K₁ h₁ K₂ h₂ => hε K₁ (Finset.mem_insert_of_mem h₁) K₂ (Finset.mem_insert_of_mem h₂)
    refine (MeasureTheory.measure_mono (t := {x | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ eval x a = eval x b} ∪
      ⋃ K' ∈ s, {x | eval x K = eval x K'}) ?_).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add (ih hsub)
          ((MeasureTheory.measure_biUnion_finset_le _ _).trans
            ((Finset.sum_le_sum fun K' hK' =>
              hε K (Finset.mem_insert_self K s) K' (Finset.mem_insert_of_mem hK')
                (fun h => hK (h ▸ hK'))).trans_eq (by simp)))))
    rintro x ⟨a, ha, b, hb, hab, heq⟩
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_insert] at ha hb ⊢
    grind

/-- Under any measure `mu : PMF alpha` whose pairwise collision probability between distinct keys of
`tab` is at most `eps`, the table `tab` has an image collision with probability at most
`tab.length.choose 2 * eps`. -/
theorem toOuterMeasure_hasImageCollision_le_of_bound {α K V β : Type} (μ : PMF α)
    (eval : α → K → β) {ε : ℝ≥0∞} (tab : List (K × V))
    (hε : ∀ e₁ ∈ tab, ∀ e₂ ∈ tab, e₁.1 ≠ e₂.1 →
      μ.toOuterMeasure {x | eval x e₁.1 = eval x e₂.1} ≤ ε) :
    μ.toOuterMeasure {x | HasImageCollision (eval x) tab} ≤
      (tab.length.choose 2 : ℝ≥0∞) * ε := by
  classical
  refine (MeasureTheory.measure_mono
    (t := {x | ∃ K₁ ∈ (tab.map Prod.fst).toFinset, ∃ K₂ ∈ (tab.map Prod.fst).toFinset,
      K₁ ≠ K₂ ∧ eval x K₁ = eval x K₂}) fun x hx => by
    simpa only [Set.mem_ofPred_eq, List.mem_toFinset] using
      (hasImageCollision_iff (eval x) tab).mp hx).trans ?_
  refine (toOuterMeasure_pairs_le_of_bound (ε := ε) μ eval (tab.map Prod.fst).toFinset
    fun K₁ h₁ K₂ h₂ hne => ?_).trans ?_
  · rw [List.mem_toFinset, List.mem_map] at h₁ h₂
    obtain ⟨e₁, he₁, rfl⟩ := h₁
    obtain ⟨e₂, he₂, rfl⟩ := h₂
    exact hε e₁ he₁ e₂ he₂ hne
  · have := (List.toFinset_card_le (tab.map Prod.fst)).trans_eq (List.length_map _)
    gcongr

end Internal

end Cslib.Crypto.GenericGroup
