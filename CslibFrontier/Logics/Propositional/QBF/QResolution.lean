/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Logics.Propositional.QBF.Blocks
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.CNF.Tautology
public import CslibFrontier.Computability.DecisionTree.InnerProduct
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Logics.Propositional.CNF.Restrict
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Q-Resolution, QU-Resolution, Strategy Extraction, and Exponential QBF Lower Bounds

Formalizes proof complexity for quantified Boolean formulas in prenex conjunctive normal form
(`PCNF`) atop canonical `Cslib.Logic.PL.QBF` and `Cslib.Logic.PL.CNF`:

* **Q-Resolution** (`PCNF.IsProof false`, Kleine Büning–Karpinski–Flögel
  [KleineBuningKarpinskiFlogel1995]): non-tautological axioms, propositional resolution over
  existential pivots (`Clause.resolvent`), and universal reduction removing a universal literal when
  no existential literal in the clause lies at an inner quantifier block.
* **QU-Resolution** (`PCNF.IsProof true`, Van Gelder [VanGelder2012]): extends Q-Resolution by also
  permitting universal variables as resolution pivots (still rejecting tautological resolvents).
* **Soundness, strategy extraction, and completeness**: causal universal winning strategies
  (`evalPrefStrategy`, `PCNF.IsProof.exists_winningStrategy`), soundness of `QU-Resolution`
  (`PCNF.IsProof.soundness`), refutation completeness of `Q-Resolution` (`PCNF.completeness_qRes`),
  and `ClauseDecisionList` strategy extraction (`strategyExtraction_quRes_clauseDL`) following
  Beyersdorff–Chew–Janota [BeyersdorffChewJanota2019].
* **Unconditional `2 ^ Ω(n)` lower bounds and `Q-Res ⊊ QU-Res` separation**:
  - `qParity_quRes_lowerBound`: `2 ^ (n / 8) ≤ 9 * s` for `QU-Resolution` on `QParity_n`.
  - `qDotProduct_quRes_lowerBound`: `2 ^ n ≤ (s + 1) ^ 2` for `QU-Resolution` on `QDotProduct_n`
    via canonical `Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct`.
  - `kbkf_quRes_upperBound`, `kbkf_qRes_lowerBound`, `qRes_lt_quRes_kbkf`: `KBKF_n` has `O(n)`-size
    `QU-Resolution` refutations (`≤ 13 * n`) while every `Q-Resolution` refutation requires size
    at least `2 ^ (n - 1)`.

## References

* [H. Kleine Büning, M. Karpinski, A. Flögel, *Resolution for Quantified Boolean Formulas*]
  [KleineBuningKarpinskiFlogel1995]
* [A. Van Gelder, *Contributions to the Theory of Practical Quantified Boolean Formula Solving*]
  [VanGelder2012]
* [O. Beyersdorff, L. Chew, M. Janota, *New Resolution-Based QBF Calculi and Their Proof
  Complexity*][BeyersdorffChewJanota2019]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

/-! ### 1. Prenex CNF formulas and quantifier prefixes -/

/-- A quantified Boolean formula in prenex conjunctive normal form (`PCNF`): a list of quantifier
blocks `(isEx, vs)` ordered from outermost to innermost (`true` for `∃`, `false` for `∀`, matching
`QBF.blocks`) followed by a `CNF` matrix. -/
structure PCNF (V : Type*) where
  /-- Quantifier prefix blocks ordered from outermost to innermost (`true` = `∃`, `false` = `∀`). -/
  pref : List (Bool × List V)
  /-- Propositional matrix in conjunctive normal form. -/
  matrix : CNF V
  deriving DecidableEq

namespace PCNF

section Prefix

variable {V : Type*} [DecidableEq V]

/-- Flattened list of variables occurring in a quantifier prefix. -/
@[expose] def prefVarsList (pref : List (Bool × List V)) : List V :=
  (pref.map Prod.snd).flatten

/-- All bound variables occurring in `Φ.pref`. -/
@[expose] def prefVars (Φ : PCNF V) : List V :=
  prefVarsList Φ.pref

/-- Quantifier polarity (`true` = `∃`, `false` = `∀`) and 0-based block index of variable `v`
within prefix `pref`, returning the outermost occurrence if bound. -/
@[expose] def quantOf? : List (Bool × List V) → V → Option (Bool × ℕ)
  | [], _ => none
  | (q, vs) :: rest, v =>
      if v ∈ vs then some (q, 0)
      else (quantOf? rest v).map fun p => (p.1, p.2 + 1)

/-- Whether `v` is bound existentially in `Φ`. -/
@[expose] def isEx (Φ : PCNF V) (v : V) : Bool :=
  match quantOf? Φ.pref v with
  | some (true, _) => true
  | _ => false

/-- Whether `v` is bound universally in `Φ`. -/
@[expose] def isAll (Φ : PCNF V) (v : V) : Bool :=
  match quantOf? Φ.pref v with
  | some (false, _) => true
  | _ => false

/-- Block depth (0-based from outermost) of `v` in `Φ`, or `0` if unbound. -/
@[expose] def level (Φ : PCNF V) (v : V) : ℕ :=
  match quantOf? Φ.pref v with
  | some (_, k) => k
  | none => 0

/-- Embed a quantifier prefix around an arbitrary `QBF` body. -/
@[expose] def prefixQBF (pref : List (Bool × List V)) (ψ : QBF V) : QBF V :=
  pref.foldr (fun p acc => if p.1 then QBF.exs p.2 acc else QBF.alls p.2 acc) ψ

/-- Convert a prenex CNF `Φ` into a canonical `Cslib.Logic.PL.QBF`. -/
@[expose] def toQBF (Φ : PCNF V) : QBF V :=
  prefixQBF Φ.pref (QBF.ofCNF Φ.matrix)

/-- A `PCNF` is well-formed when all variables in its prefix are distinct and every matrix variable
is bound by the prefix. -/
@[expose] def WellFormed (Φ : PCNF V) : Prop :=
  Φ.prefVars.Nodup ∧ ∀ v ∈ Φ.matrix.vars, v ∈ Φ.prefVars

theorem mem_prefVarsList_iff_quantOf? {pref : List (Bool × List V)} {v : V} :
    v ∈ prefVarsList pref ↔ (quantOf? pref v).isSome := by
  induction pref with
  | nil => simp [prefVarsList, quantOf?]
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    have hmem : v ∈ prefVarsList ((q, vs) :: rest) ↔ v ∈ vs ∨ v ∈ prefVarsList rest := by
      simp [prefVarsList]
    rw [hmem]
    by_cases hv : v ∈ vs
    · simp [quantOf?, hv]
    · simp [quantOf?, hv, ih]

theorem isEx_or_isAll_of_mem_prefVars {Φ : PCNF V} {v : V} (hv : v ∈ Φ.prefVars) :
    Φ.isEx v = true ∨ Φ.isAll v = true := by
  have hsome : (quantOf? Φ.pref v).isSome := mem_prefVarsList_iff_quantOf?.1 hv
  rcases hq : quantOf? Φ.pref v with _ | ⟨q, k⟩
  · simp [hq] at hsome
  · cases q
    · exact Or.inr (by simp [isAll, hq])
    · exact Or.inl (by simp [isEx, hq])

theorem not_isAll_of_isEx {Φ : PCNF V} {v : V} (h : Φ.isEx v = true) : Φ.isAll v = false := by
  unfold isEx isAll at *
  cases hq : quantOf? Φ.pref v with
  | none => simp [hq] at h
  | some p =>
    rcases p with ⟨b, k⟩
    cases b <;> simp_all

theorem freeVars_prefixQBF (pref : List (Bool × List V)) (ψ : QBF V) :
    (prefixQBF pref ψ).freeVars = ψ.freeVars \ (prefVarsList pref).toFinset := by
  induction pref with
  | nil => simp [prefixQBF, prefVarsList]
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    have hp : prefixQBF ((q, vs) :: rest) ψ =
        if q then QBF.exs vs (prefixQBF rest ψ) else QBF.alls vs (prefixQBF rest ψ) := rfl
    have hvars : (prefVarsList ((q, vs) :: rest)).toFinset =
        vs.toFinset ∪ (prefVarsList rest).toFinset := by
      simp [prefVarsList]
    rw [hp, hvars]
    cases q <;> simp only [↓reduceIte, Bool.false_eq_true, QBF.freeVars_exs, QBF.freeVars_alls] <;>
      rw [ih] <;> ext v <;> simp <;> tauto

/-- Every well-formed `PCNF` represents a closed `QBF`. -/
theorem WellFormed.closed_toQBF {Φ : PCNF V} (hwf : Φ.WellFormed) : Φ.toQBF.Closed := by
  unfold QBF.Closed toQBF
  rw [freeVars_prefixQBF]
  ext v
  simp only [Finset.mem_sdiff, List.mem_toFinset, QBF.mem_freeVars_ofCNF, Finset.notMem_empty,
    iff_false, not_and]
  exact fun hv => not_not.2 (hwf.2 v hv)

theorem quantOf?_cons_peel {q : Bool} {v : V} {vs : List V} {rest : List (Bool × List V)}
    (_hnd : (prefVarsList ((q, v :: vs) :: rest)).Nodup) {w : V} (hwv : w ≠ v) :
    quantOf? ((q, vs) :: rest) w = quantOf? ((q, v :: vs) :: rest) w := by
  simp only [quantOf?, List.mem_cons, hwv, false_or]

theorem quantOf?_drop_empty {q : Bool} {rest : List (Bool × List V)} (w : V) :
    quantOf? ((q, []) :: rest) w = (quantOf? rest w).map fun p => (p.1, p.2 + 1) := by
  simp [quantOf?]

end Prefix

end PCNF

/-! ### 2. Q-Resolution and QU-Resolution proofs -/

section Proofs

variable {V : Type*} [DecidableEq V]

/-- A **Q-Resolution** (`allowUniv = false`, [KleineBuningKarpinskiFlogel1995]) or
**QU-Resolution** (`allowUniv = true`, [VanGelder2012]) derivation from `Φ`, listed from last line
to first. Tautological axioms and tautological resolvents are disallowed. -/
inductive PCNF.IsProof (allowUniv : Bool) (Φ : PCNF V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : PCNF.IsProof allowUniv Φ []
  /-- A non-tautological clause of `Φ.matrix`. -/
  | axiom_ {ls : List (Clause V)} {c : Clause V} (h : PCNF.IsProof allowUniv Φ ls)
      (hc : c ∈ Φ.matrix) (hnt : CNF.isTautClause c = false) :
      PCNF.IsProof allowUniv Φ (c :: ls)
  /-- Resolving two earlier clauses on `v` (existential in Q-Res; existential or universal in
  QU-Res), provided the resolvent is not tautological. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V)
      (h : PCNF.IsProof allowUniv Φ ls) (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
      (hv : Φ.isEx v = true ∨ (allowUniv = true ∧ Φ.isAll v = true))
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hnt : CNF.isTautClause (c₁.resolvent c₂ v) = false) :
      PCNF.IsProof allowUniv Φ (c₁.resolvent c₂ v :: ls)
  /-- Universal reduction: remove literals of a universal variable `u` provided every existential
  variable occurring in `c` lies strictly outside `u` in `Φ.pref`. -/
  | univRed {ls : List (Clause V)} {c : Clause V} (u : V)
      (h : PCNF.IsProof allowUniv Φ ls) (hc : c ∈ ls) (hu : Φ.isAll u = true)
      (hred : ∀ l ∈ c, Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u) :
      PCNF.IsProof allowUniv Φ (c.filter (fun l => decide (l.1 ≠ u)) :: ls)

/-- `Φ` has a `Q-Resolution` (`allowUniv = false`) or `QU-Resolution` (`allowUniv = true`)
refutation with at most `s` lines. -/
@[expose] def PCNF.RefutableInSize (allowUniv : Bool) (Φ : PCNF V) (s : ℕ) : Prop :=
  ∃ ls, Φ.IsProof allowUniv ls ∧ [] ∈ ls ∧ ls.length ≤ s

namespace PCNF

/-- Every `Q-Resolution` derivation is also a `QU-Resolution` derivation (`Q-Res ≤_p QU-Res`). -/
theorem IsProof.mono_allowUniv {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof false ls) : Φ.IsProof true ls := by
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    exact .resolvent v ih h₁ h₂ (hv.elim Or.inl fun ⟨habs, _⟩ => Bool.noConfusion habs) hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih => exact .univRed u ih hc hu hred

/-- `RefutableInSize` weakens monotonically from `Q-Resolution` to `QU-Resolution`. -/
theorem RefutableInSize.of_qRes {Φ : PCNF V} {s : ℕ} (h : Φ.RefutableInSize false s) :
    Φ.RefutableInSize true s :=
  let ⟨ls, hpf, hnil, hlen⟩ := h
  ⟨ls, hpf.mono_allowUniv, hnil, hlen⟩

/-- `RefutableInSize` is monotone in the size bound `s`. -/
theorem RefutableInSize.mono {allowUniv : Bool} {Φ : PCNF V} {s t : ℕ}
    (h : Φ.RefutableInSize allowUniv s) (hst : s ≤ t) : Φ.RefutableInSize allowUniv t :=
  let ⟨ls, hpf, hnil, hlen⟩ := h
  ⟨ls, hpf, hnil, hlen.trans hst⟩

private theorem isTautClause_eq_false_of_subset {c d : Clause V} (hsub : ∀ l ∈ c, l ∈ d)
    (hnt : CNF.isTautClause d = false) : CNF.isTautClause c = false := by
  by_contra h
  have ht : CNF.isTautClause c = true := Bool.eq_true_of_not_eq_false h
  obtain ⟨l, hl, hneg⟩ := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using ht
  have hdt : CNF.isTautClause d = true := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using
      ⟨l, hsub l hl, hsub _ hneg⟩
  rw [hnt] at hdt
  exact Bool.noConfusion hdt

/-- Every line of a `Q-Resolution` or `QU-Resolution` derivation is non-tautological. -/
theorem IsProof.isTautClause_eq_false {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) {c : Clause V} (hc : c ∈ ls) : CNF.isTautClause c = false := by
  induction h generalizing c with
  | nil => simp at hc
  | axiom_ _ _ hnt ih =>
    rcases List.mem_cons.1 hc with rfl | hc'
    exacts [hnt, ih hc']
  | resolvent _ _ _ _ _ _ _ hnt ih =>
    rcases List.mem_cons.1 hc with rfl | hc'
    exacts [hnt, ih hc']
  | univRed u _ hcin _ _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact isTautClause_eq_false_of_subset (fun _ hl => (List.mem_filter.1 hl).1) (ih hcin)
    · exact ih hc'

/-- Every variable occurring in any line of `ls` occurs in `Φ.matrix`. -/
theorem IsProof.fst_mem_vars {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) {c : Clause V} (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ Φ.matrix.vars := by
  induction h generalizing c with
  | nil => simp at hc
  | axiom_ _ hc' _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc''
    · exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc', hl⟩, rfl⟩
    · exact ih hc'' hl
  | resolvent v _ h₁ h₂ _ _ _ _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc''
    · rcases Clause.mem_resolvent.1 hl with ⟨hl, -⟩ | ⟨hl, -⟩
      exacts [ih h₁ hl, ih h₂ hl]
    · exact ih hc'' hl
  | univRed _ _ hcin _ _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc''
    · exact ih hcin (List.mem_filter.1 hl).1
    · exact ih hc'' hl

/-- Placing one proof on top of another from the same formula yields a proof. -/
theorem IsProof.append {allowUniv : Bool} {Φ : PCNF V} {ls ls' : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) (h' : Φ.IsProof allowUniv ls') :
    Φ.IsProof allowUniv (ls ++ ls') := by
  induction h with
  | nil => exact h'
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    exact .resolvent v ih (List.mem_append_left _ h₁) (List.mem_append_left _ h₂) hv hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih =>
    exact .univRed u ih (List.mem_append_left _ hc) hu hred

end PCNF

end Proofs

/-! ### 3. Causal strategies, soundness, and completeness -/

section SoundnessCompleteness

variable {V : Type*} [DecidableEq V]

/-- Evaluate a quantifier prefix with existential choices given by `α` and universal choices given
by a causal strategy `S : V → (V → Bool) → Bool` (whose decision at universal `u` only observes
the assignment `σ` accumulated from outer blocks). -/
@[expose] def PCNF.evalPrefStrategy :
    List (Bool × List V) → (V → (V → Bool) → Bool) → (V → Bool) → (V → Bool) → V → Bool
  | [], _, _, σ => σ
  | (true, vs) :: rest, S, α, σ =>
      PCNF.evalPrefStrategy rest S α (QBF.updates σ vs (vs.map α))
  | (false, vs) :: rest, S, α, σ =>
      PCNF.evalPrefStrategy rest S α (QBF.updates σ vs (vs.map fun u => S u σ))

private theorem evalPrefStrategy_eq_of_eqOn {pref : List (Bool × List V)}
    {S : V → (V → Bool) → Bool} {α₁ α₂ σ : V → Bool}
    (h : ∀ v ∈ PCNF.prefVarsList pref, α₁ v = α₂ v) :
    PCNF.evalPrefStrategy pref S α₁ σ = PCNF.evalPrefStrategy pref S α₂ σ := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append] at h
    cases q
    · exact ih fun v hv => h v (Or.inr hv)
    · have hmap : vs.map α₁ = vs.map α₂ :=
        List.map_congr_left fun v hv => h v (Or.inl hv)
      simpa only [PCNF.evalPrefStrategy, hmap] using ih fun v hv => h v (Or.inr hv)

private theorem evalPrefStrategy_of_notMem {pref : List (Bool × List V)}
    {S : V → (V → Bool) → Bool} {α σ : V → Bool} {x : V}
    (hx : x ∉ PCNF.prefVarsList pref) :
    PCNF.evalPrefStrategy pref S α σ x = σ x := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append,
      not_or] at hx
    cases q
    · rw [PCNF.evalPrefStrategy, ih hx.2, QBF.updates_of_notMem hx.1]
    · rw [PCNF.evalPrefStrategy, ih hx.2, QBF.updates_of_notMem hx.1]

private theorem evalPrefStrategy_congr_strategy {pref : List (Bool × List V)}
    {S₁ S₂ : V → (V → Bool) → Bool} {α σ : V → Bool}
    (h : ∀ u ∈ PCNF.prefVarsList pref, ∀ τ : V → Bool,
      (∀ x, x ∉ PCNF.prefVarsList pref → τ x = σ x) → S₁ u τ = S₂ u τ) :
    PCNF.evalPrefStrategy pref S₁ α σ = PCNF.evalPrefStrategy pref S₂ α σ := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append] at h
    cases q
    · have hmap : (vs.map fun u => S₁ u σ) = (vs.map fun u => S₂ u σ) :=
        List.map_congr_left fun u hu => h u (Or.inl hu) σ fun _ _ => rfl
      simp only [PCNF.evalPrefStrategy, hmap]
      refine ih fun u hu τ hτ => h u (Or.inr hu) τ fun x hx => ?_
      rw [hτ x (fun hx' => hx (Or.inr hx'))]
      exact QBF.updates_of_notMem (fun hx' => hx (Or.inl hx')) _
    · simp only [PCNF.evalPrefStrategy]
      refine ih fun u hu τ hτ => h u (Or.inr hu) τ fun x hx => ?_
      rw [hτ x (fun hx' => hx (Or.inr hx'))]
      exact QBF.updates_of_notMem (fun hx' => hx (Or.inl hx')) _

omit [DecidableEq V] in
private theorem nodup_prefVarsList_cons {q : Bool} {vs : List V} {rest : List (Bool × List V)}
    (h : (PCNF.prefVarsList ((q, vs) :: rest)).Nodup) :
    vs.Nodup ∧ (PCNF.prefVarsList rest).Nodup ∧ ∀ v ∈ vs, v ∉ PCNF.prefVarsList rest := by
  simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons] at h
  have h' := List.nodup_append.1 h
  exact ⟨h'.1, h'.2.1, fun v hv hmem => h'.2.2 v hv v hmem rfl⟩

private theorem prefixQBF_eval_eq_false_iff_exists_winningStrategy :
    ∀ (pref : List (Bool × List V)) (_ : (PCNF.prefVarsList pref).Nodup)
      (ψ : QBF V) (σ : V → Bool),
      ((PCNF.prefixQBF pref ψ).eval σ = false ↔
        ∃ S : V → (V → Bool) → Bool,
          ∀ α : V → Bool, ψ.eval (PCNF.evalPrefStrategy pref S α σ) = false)
  | [], _, ψ, σ =>
    ⟨fun h => ⟨fun _ _ => false, fun _ => h⟩, fun ⟨_, hS⟩ => hS σ⟩
  | (true, vs) :: rest, hnd, ψ, σ => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    have ih := prefixQBF_eval_eq_false_iff_exists_winningStrategy rest hrest_nd ψ
    constructor
    · intro hfalse
      have hw : ∀ w : List Bool, w.length = vs.length →
          ∃ S_w : V → (V → Bool) → Bool,
            ∀ α, ψ.eval (PCNF.evalPrefStrategy rest S_w α (QBF.updates σ vs w)) = false := by
        intro w hwlen
        refine (ih (QBF.updates σ vs w)).1 (Bool.eq_false_iff.2 fun ht => ?_)
        have hex : (PCNF.prefixQBF ((true, vs) :: rest) ψ).eval σ = true := by
          simpa only [PCNF.prefixQBF, List.foldr_cons, ↓reduceIte] using
            (QBF.eval_exs_iff_word vs (PCNF.prefixQBF rest ψ) σ).2 ⟨w, hwlen, ht⟩
        rw [hex] at hfalse
        exact Bool.noConfusion hfalse
      let chooseS : (w : List Bool) → V → (V → Bool) → Bool := fun w =>
        if hlen : w.length = vs.length then Classical.choose (hw w hlen) else fun _ _ => false
      refine ⟨fun u τ => chooseS (vs.map τ) u τ, fun α => ?_⟩
      let σ' := QBF.updates σ vs (vs.map α)
      have hmapσ' : vs.map σ' = vs.map α := QBF.map_updates hvs_nd (List.length_map α)
      have hcongr : PCNF.evalPrefStrategy rest (fun u τ => chooseS (vs.map τ) u τ) α σ' =
          PCNF.evalPrefStrategy rest (chooseS (vs.map α)) α σ' :=
        evalPrefStrategy_congr_strategy fun u _ τ hτ => by
          rw [show vs.map τ = vs.map α from
            hmapσ' ▸ List.map_congr_left fun x hx => hτ x (hdisj x hx)]
      rw [PCNF.evalPrefStrategy, hcongr]
      simpa [chooseS] using Classical.choose_spec (hw (vs.map α) (List.length_map α)) α
    · rintro ⟨S, hS⟩
      refine Bool.eq_false_iff.2 fun htrue => ?_
      have ht : (QBF.exs vs (PCNF.prefixQBF rest ψ)).eval σ = true := by
        simpa only [PCNF.prefixQBF, List.foldr_cons, ↓reduceIte] using htrue
      obtain ⟨w, hwlen, hbody⟩ := (QBF.eval_exs_iff_word vs (PCNF.prefixQBF rest ψ) σ).1 ht
      let β : V → Bool := QBF.updates σ vs w
      have hmapβ : vs.map β = w := QBF.map_updates hvs_nd hwlen
      have hrest_false : (PCNF.prefixQBF rest ψ).eval β = false := by
        refine (ih β).2 ⟨S, fun α' => ?_⟩
        let α'' : V → Bool := fun x => if x ∈ vs then β x else α' x
        have hmapα'' : vs.map α'' = w :=
          hmapβ ▸ List.map_congr_left fun x hx => by simp [α'', hx]
        rw [evalPrefStrategy_eq_of_eqOn (pref := rest) (S := S) (σ := β) (α₁ := α')
          (α₂ := α'') fun x hx => by
            have hxvs : x ∉ vs := fun h => hdisj x h hx
            simp [α'', hxvs]]
        simpa only [PCNF.evalPrefStrategy, hmapα''] using hS α''
      rw [hrest_false] at hbody
      exact Bool.noConfusion hbody
  | (false, vs) :: rest, hnd, ψ, σ => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    have ih := prefixQBF_eval_eq_false_iff_exists_winningStrategy rest hrest_nd ψ
    constructor
    · intro hfalse
      have hex : ∃ w : List Bool, w.length = vs.length ∧
          (PCNF.prefixQBF rest ψ).eval (QBF.updates σ vs w) = false := by
        by_contra hnot
        push Not at hnot
        have hall : (PCNF.prefixQBF ((false, vs) :: rest) ψ).eval σ = true := by
          simpa only [PCNF.prefixQBF, List.foldr_cons, Bool.false_eq_true, ↓reduceIte] using
            (QBF.eval_alls_iff_word vs (PCNF.prefixQBF rest ψ) σ).2 fun w hwlen =>
              Bool.eq_true_of_not_eq_false (hnot w hwlen)
        rw [hall] at hfalse
        exact Bool.noConfusion hfalse
      obtain ⟨w, hwlen, hbody⟩ := hex
      obtain ⟨S_rest, hS_rest⟩ := (ih (QBF.updates σ vs w)).1 hbody
      let β : V → Bool := QBF.updates σ vs w
      refine ⟨fun u τ => if u ∈ vs then β u else S_rest u τ, fun α => ?_⟩
      have hmap : (vs.map fun u => if u ∈ vs then β u else S_rest u σ) = w :=
        (QBF.map_updates hvs_nd hwlen (σ := σ)) ▸
          List.map_congr_left fun u hu => by simp [hu, β]
      have hcongr : PCNF.evalPrefStrategy rest (fun u τ => if u ∈ vs then β u else S_rest u τ) α
          (QBF.updates σ vs w) = PCNF.evalPrefStrategy rest S_rest α (QBF.updates σ vs w) :=
        evalPrefStrategy_congr_strategy fun u hu _ _ => by
          have hun : u ∉ vs := fun h => hdisj u h hu
          simp [hun]
      change ψ.eval (PCNF.evalPrefStrategy rest (fun u τ => if u ∈ vs then β u else S_rest u τ) α
        (QBF.updates σ vs (vs.map fun u => if u ∈ vs then β u else S_rest u σ))) = false
      rw [hmap, hcongr]
      exact hS_rest α
    · rintro ⟨S, hS⟩
      let w : List Bool := vs.map fun u => S u σ
      have hrest_false : (PCNF.prefixQBF rest ψ).eval (QBF.updates σ vs w) = false :=
        (ih (QBF.updates σ vs w)).2 ⟨S, fun α => by simpa only [PCNF.evalPrefStrategy] using hS α⟩
      refine Bool.eq_false_iff.2 fun htrue => ?_
      have ht : (QBF.alls vs (PCNF.prefixQBF rest ψ)).eval σ = true := by
        simpa only [PCNF.prefixQBF, List.foldr_cons, Bool.false_eq_true, ↓reduceIte] using htrue
      have hw := (QBF.eval_alls_iff_word vs (PCNF.prefixQBF rest ψ) σ).1 ht w (List.length_map _)
      rw [hrest_false] at hw
      exact Bool.noConfusion hw

/-- If a causal universal strategy falsifies `Φ.matrix` for every existential assignment `α`, then
`Φ.toQBF` evaluates to `false`. -/
theorem PCNF.eval_toQBF_eq_false_of_winningStrategy {Φ : PCNF V} (hnd : Φ.prefVars.Nodup)
    (S : V → (V → Bool) → Bool)
    (hwin : ∀ α : V → Bool,
      Φ.matrix.eval (PCNF.evalPrefStrategy Φ.pref S α (fun _ => false)) = false) :
    Φ.toQBF.eval (fun _ => false) = false :=
  (prefixQBF_eval_eq_false_iff_exists_winningStrategy Φ.pref hnd (QBF.ofCNF Φ.matrix)
    (fun _ => false)).2 ⟨S, fun α => by rw [QBF.eval_ofCNF]; exact hwin α⟩

private def prefDual (pref : List (Bool × List V)) : List (Bool × List V) :=
  pref.map fun p => (!p.1, p.2)

omit [DecidableEq V] in
private theorem prefVarsList_prefDual (pref : List (Bool × List V)) :
    PCNF.prefVarsList (prefDual pref) = PCNF.prefVarsList pref := by
  simp [PCNF.prefVarsList, prefDual, List.map_map, Function.comp_def]

private theorem eval_prefixQBF_prefDual (pref : List (Bool × List V)) (ψ : QBF V) (σ : V → Bool) :
    (PCNF.prefixQBF (prefDual pref) (.not ψ)).eval σ = !(PCNF.prefixQBF pref ψ).eval σ := by
  induction pref generalizing σ with
  | nil => simp [prefDual, PCNF.prefixQBF]
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    cases q
    · have lhs_eq : PCNF.prefixQBF (prefDual ((false, vs) :: rest)) (.not ψ) =
          QBF.exs vs (PCNF.prefixQBF (prefDual rest) (.not ψ)) := rfl
      have rhs_eq : PCNF.prefixQBF ((false, vs) :: rest) ψ =
          QBF.alls vs (PCNF.prefixQBF rest ψ) := rfl
      rw [lhs_eq, rhs_eq]
      cases h : (QBF.exs vs (PCNF.prefixQBF (prefDual rest) (.not ψ))).eval σ
      · symm
        rw [Bool.not_eq_false']
        refine (QBF.eval_alls_iff_word vs (PCNF.prefixQBF rest ψ) σ).2 fun w hwlen => ?_
        have hbody : (PCNF.prefixQBF (prefDual rest) (.not ψ)).eval (QBF.updates σ vs w) =
            false := by
          by_contra ht
          have htrue := (QBF.eval_exs_iff_word vs _ σ).2 ⟨w, hwlen, Bool.eq_true_of_not_eq_false ht⟩
          rw [htrue] at h
          exact Bool.noConfusion h
        rw [ih] at hbody
        simpa using hbody
      · symm
        rw [Bool.not_eq_true']
        obtain ⟨w, hwlen, hbody⟩ := (QBF.eval_exs_iff_word vs _ σ).1 h
        by_contra ht
        have hall := (QBF.eval_alls_iff_word vs (PCNF.prefixQBF rest ψ) σ).1
          (Bool.eq_true_of_not_eq_false ht) w hwlen
        rw [ih, hall] at hbody
        exact Bool.noConfusion hbody
    · have lhs_eq : PCNF.prefixQBF (prefDual ((true, vs) :: rest)) (.not ψ) =
          QBF.alls vs (PCNF.prefixQBF (prefDual rest) (.not ψ)) := rfl
      have rhs_eq : PCNF.prefixQBF ((true, vs) :: rest) ψ =
          QBF.exs vs (PCNF.prefixQBF rest ψ) := rfl
      rw [lhs_eq, rhs_eq]
      cases h : (QBF.alls vs (PCNF.prefixQBF (prefDual rest) (.not ψ))).eval σ
      · symm
        rw [Bool.not_eq_false']
        refine (QBF.eval_exs_iff_word vs (PCNF.prefixQBF rest ψ) σ).2 ?_
        by_contra hnot
        push Not at hnot
        have hall : (QBF.alls vs (PCNF.prefixQBF (prefDual rest) (.not ψ))).eval σ = true := by
          refine (QBF.eval_alls_iff_word vs _ σ).2 fun w hwlen => ?_
          rw [ih]
          have hfalse : (PCNF.prefixQBF rest ψ).eval (QBF.updates σ vs w) = false :=
            Bool.eq_false_iff.2 (hnot w hwlen)
          rw [hfalse]
          rfl
        rw [hall] at h
        exact Bool.noConfusion h
      · symm
        rw [Bool.not_eq_true']
        by_contra ht
        obtain ⟨w, hwlen, hw⟩ :=
          (QBF.eval_exs_iff_word vs (PCNF.prefixQBF rest ψ) σ).1 (Bool.eq_true_of_not_eq_false ht)
        have hbody := (QBF.eval_alls_iff_word vs _ σ).1 h w hwlen
        rw [ih, hw] at hbody
        exact Bool.noConfusion hbody

private theorem evalPrefStrategy_prefDual_eq_of_nonEx :
    ∀ (rest : List (Bool × List V)) (_ : (PCNF.prefVarsList rest).Nodup)
      (E : V → (V → Bool) → Bool) (β₁ β₂ σ₁ σ₂ : V → Bool) (w : V),
      (∀ ke, PCNF.quantOf? rest w ≠ some (true, ke)) →
      (w ∉ PCNF.prefVarsList rest → σ₁ w = σ₂ w) →
      β₁ w = β₂ w →
      PCNF.evalPrefStrategy (prefDual rest) E β₁ σ₁ w =
        PCNF.evalPrefStrategy (prefDual rest) E β₂ σ₂ w
  | [], _, _, _, _, σ₁, σ₂, w, _, hσ, _ => hσ (by simp [PCNF.prefVarsList])
  | (q, vs) :: rest, hnd, E, β₁, β₂, σ₁, σ₂, w, hne, hσ, hβ => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append, not_or] at hσ
    have hne_rest : ∀ ke, PCNF.quantOf? rest w ≠ some (true, ke) := by
      intro ke hk
      by_cases hwvs : w ∈ vs
      · have hnot : w ∉ PCNF.prefVarsList rest := hdisj w hwvs
        have hnone : PCNF.quantOf? rest w = none := by
          by_contra hsome
          have hs : (PCNF.quantOf? rest w).isSome := Option.isSome_iff_ne_none.2 hsome
          exact hnot (PCNF.mem_prefVarsList_iff_quantOf?.2 hs)
        rw [hnone] at hk
        cases hk
      · exact (hne (ke + 1)) (by simp [PCNF.quantOf?, hwvs, hk])
    cases q
    · have step_eq : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E β₁ σ₁ w =
          PCNF.evalPrefStrategy (prefDual rest) E β₁ (QBF.updates σ₁ vs (vs.map β₁)) w := rfl
      have step_eq2 : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E β₂ σ₂ w =
          PCNF.evalPrefStrategy (prefDual rest) E β₂ (QBF.updates σ₂ vs (vs.map β₂)) w := rfl
      rw [step_eq, step_eq2]
      by_cases hwvs : w ∈ vs
      · have hw_not : w ∉ PCNF.prefVarsList (prefDual rest) := by
          rw [prefVarsList_prefDual]; exact hdisj w hwvs
        rw [evalPrefStrategy_of_notMem hw_not, evalPrefStrategy_of_notMem hw_not]
        obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hwvs
        have hm1 := congrArg (fun l => l[i]?)
          (QBF.map_updates hvs_nd (σ := σ₁) (List.length_map β₁))
        have hm2 := congrArg (fun l => l[i]?)
          (QBF.map_updates hvs_nd (σ := σ₂) (List.length_map β₂))
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, hix] at hm1 hm2
        simp only [Option.map_some, Option.some.injEq] at hm1 hm2
        rw [hm1, hm2, hβ]
      · refine evalPrefStrategy_prefDual_eq_of_nonEx rest hrest_nd E β₁ β₂ _ _ w hne_rest
          (fun hnot => ?_) hβ
        rw [QBF.updates_of_notMem hwvs, QBF.updates_of_notMem hwvs]
        exact hσ ⟨hwvs, hnot⟩
    · have step_eq : PCNF.evalPrefStrategy (prefDual ((true, vs) :: rest)) E β₁ σ₁ w =
          PCNF.evalPrefStrategy (prefDual rest) E β₁
            (QBF.updates σ₁ vs (vs.map fun u => E u σ₁)) w := rfl
      have step_eq2 : PCNF.evalPrefStrategy (prefDual ((true, vs) :: rest)) E β₂ σ₂ w =
          PCNF.evalPrefStrategy (prefDual rest) E β₂
            (QBF.updates σ₂ vs (vs.map fun u => E u σ₂)) w := rfl
      rw [step_eq, step_eq2]
      refine evalPrefStrategy_prefDual_eq_of_nonEx rest hrest_nd E β₁ β₂ _ _ w hne_rest
        (fun hnot => ?_) hβ
      have hwvs : w ∉ vs := fun h => hne 0 (by simp [PCNF.quantOf?, h])
      rw [QBF.updates_of_notMem hwvs, QBF.updates_of_notMem hwvs]
      exact hσ ⟨hwvs, hnot⟩

private theorem evalPrefStrategy_prefDual_update_agree :
    ∀ (pref : List (Bool × List V)) (_ : (PCNF.prefVarsList pref).Nodup)
      (E : V → (V → Bool) → Bool) (β σ : V → Bool) (u : V) (b₀ : Bool) (k : ℕ),
      PCNF.quantOf? pref u = some (false, k) →
      (PCNF.evalPrefStrategy (prefDual pref) E (Function.update β u b₀) σ u = b₀) ∧
      (∀ w : V, w ≠ u →
        (∀ ke, PCNF.quantOf? pref w = some (true, ke) → ke < k) →
        PCNF.evalPrefStrategy (prefDual pref) E (Function.update β u b₀) σ w =
          PCNF.evalPrefStrategy (prefDual pref) E β σ w)
  | [], _, _, _, _, u, _, _, hq => by simp [PCNF.quantOf?] at hq
  | (q, vs) :: rest, hnd, E, β, σ, u, b₀, k, hq => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    by_cases huvs : u ∈ vs
    · have hq' : q = false ∧ 0 = k := by simpa [PCNF.quantOf?, huvs] using hq
      rcases hq' with ⟨rfl, hk0⟩
      subst hk0
      have hu_not : u ∉ PCNF.prefVarsList (prefDual rest) := by
        rw [prefVarsList_prefDual]; exact hdisj u huvs
      constructor
      · have step_eq : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E
            (Function.update β u b₀) σ u =
            PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
              (QBF.updates σ vs (vs.map (Function.update β u b₀))) u := rfl
        rw [step_eq, evalPrefStrategy_of_notMem hu_not]
        obtain ⟨i, hi, hix⟩ := List.getElem_of_mem huvs
        have hm := congrArg (fun l => l[i]?)
          (QBF.map_updates hvs_nd (σ := σ) (List.length_map (Function.update β u b₀)))
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, hix] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        rw [hm]
        simp
      · intro w hwu hwlt
        refine evalPrefStrategy_prefDual_eq_of_nonEx ((false, vs) :: rest) hnd E
          (Function.update β u b₀) β σ σ w ?_ (fun _ => rfl) (Function.update_of_ne hwu b₀ β)
        intro ke hk
        have : ke < 0 := hwlt ke hk
        omega
    · simp only [PCNF.quantOf?, huvs, ↓reduceIte, Option.map_eq_some_iff] at hq
      rcases hq with ⟨⟨q', k'⟩, hqrest, hpair⟩
      have hk0 : q' = false ∧ k' + 1 = k := by
        simpa [Prod.mk.injEq] using hpair
      rcases hk0 with ⟨rfl, rfl⟩
      have ih := evalPrefStrategy_prefDual_update_agree rest hrest_nd E β
        (match q with
        | false => QBF.updates σ vs (vs.map β)
        | true => QBF.updates σ vs (vs.map fun e => E e σ))
        u b₀ k' hqrest
      have hmap_upd : vs.map (Function.update β u b₀) = vs.map β :=
        List.map_congr_left fun x hx => Function.update_of_ne (by rintro rfl; exact huvs hx) b₀ β
      cases q
      · have step_eq1 : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E
            (Function.update β u b₀) σ u =
            PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
              (QBF.updates σ vs (vs.map β)) u := by
          change PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
            (QBF.updates σ vs (vs.map (Function.update β u b₀))) u = _
          rw [hmap_upd]
        refine ⟨step_eq1.trans ih.1, fun w hwu hwlt => ?_⟩
        have step_w1 : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E
            (Function.update β u b₀) σ w =
            PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
              (QBF.updates σ vs (vs.map β)) w := by
          change PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
            (QBF.updates σ vs (vs.map (Function.update β u b₀))) w = _
          rw [hmap_upd]
        have step_w2 : PCNF.evalPrefStrategy (prefDual ((false, vs) :: rest)) E β σ w =
            PCNF.evalPrefStrategy (prefDual rest) E β (QBF.updates σ vs (vs.map β)) w := rfl
        rw [step_w1, step_w2]
        by_cases hwvs : w ∈ vs
        · have hwnot : w ∉ PCNF.prefVarsList (prefDual rest) := by
            rw [prefVarsList_prefDual]; exact hdisj w hwvs
          rw [evalPrefStrategy_of_notMem hwnot, evalPrefStrategy_of_notMem hwnot]
        · refine ih.2 w hwu fun ke hke => ?_
          have hk' : ke + 1 < k' + 1 := hwlt (ke + 1) (by simp [PCNF.quantOf?, hwvs, hke])
          omega
      · have step_eq1 : PCNF.evalPrefStrategy (prefDual ((true, vs) :: rest)) E
            (Function.update β u b₀) σ u =
            PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
              (QBF.updates σ vs (vs.map fun e => E e σ)) u := rfl
        refine ⟨step_eq1.trans ih.1, fun w hwu hwlt => ?_⟩
        have step_w1 : PCNF.evalPrefStrategy (prefDual ((true, vs) :: rest)) E
            (Function.update β u b₀) σ w =
            PCNF.evalPrefStrategy (prefDual rest) E (Function.update β u b₀)
              (QBF.updates σ vs (vs.map fun e => E e σ)) w := rfl
        have step_w2 : PCNF.evalPrefStrategy (prefDual ((true, vs) :: rest)) E β σ w =
            PCNF.evalPrefStrategy (prefDual rest) E β
              (QBF.updates σ vs (vs.map fun e => E e σ)) w := rfl
        rw [step_w1, step_w2]
        by_cases hwvs : w ∈ vs
        · have hwnot : w ∉ PCNF.prefVarsList (prefDual rest) := by
            rw [prefVarsList_prefDual]; exact hdisj w hwvs
          rw [evalPrefStrategy_of_notMem hwnot, evalPrefStrategy_of_notMem hwnot]
        · refine ih.2 w hwu fun ke hke => ?_
          have hk' : ke + 1 < k' + 1 := hwlt (ke + 1) (by simp [PCNF.quantOf?, hwvs, hke])
          omega

private theorem PCNF.exists_quantOf?_of_isAll {Φ : PCNF V} {u : V} (hu : Φ.isAll u = true) :
    ∃ ku, PCNF.quantOf? Φ.pref u = some (false, ku) := by
  unfold PCNF.isAll at hu
  rcases hq : PCNF.quantOf? Φ.pref u with _ | ⟨qu, ku⟩
  · simp [hq] at hu
  · cases qu
    · exact ⟨ku, rfl⟩
    · simp [hq] at hu

/-- **Soundness of Q-Resolution and QU-Resolution**: any well-formed `PCNF` refutable in
`QU-Resolution` (and hence in `Q-Resolution`) evaluates to `false`. -/
theorem PCNF.IsProof.soundness {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (hwf : Φ.WellFormed) (hpf : Φ.IsProof allowUniv ls) (hnil : [] ∈ ls) :
    Φ.toQBF.eval (fun _ => false) = false := by
  refine Bool.eq_false_iff.2 fun htrue => ?_
  have ht : (PCNF.prefixQBF (prefDual Φ.pref) (.not (QBF.ofCNF Φ.matrix))).eval (fun _ => false) =
      false := by
    rw [eval_prefixQBF_prefDual, show (PCNF.prefixQBF Φ.pref (QBF.ofCNF Φ.matrix)).eval
      (fun _ => false) = true from htrue]
    rfl
  obtain ⟨E, hE⟩ := (prefixQBF_eval_eq_false_iff_exists_winningStrategy (prefDual Φ.pref)
    (prefVarsList_prefDual Φ.pref ▸ hwf.1) (.not (QBF.ofCNF Φ.matrix)) (fun _ => false)).1 ht
  have hE_mat : ∀ β : V → Bool,
      Φ.matrix.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = true :=
    fun β => by simpa only [QBF.eval, QBF.eval_ofCNF, Bool.not_eq_false'] using hE β
  have hclause : ∀ {ls' : List (Clause V)}, Φ.IsProof allowUniv ls' → ∀ c ∈ ls', ∀ β : V → Bool,
      c.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = true := by
    intro ls' hpf'
    induction hpf' with
    | nil => intro c hc; simp at hc
    | axiom_ _ hcm _ ih =>
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact fun β => (CNF.eval_eq_true_iff _ _).1 (hE_mat β) _ hcm
      · exact ih _ hc'
    | resolvent v _ h₁ h₂ _ _ _ _ ih =>
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact fun β => Clause.eval_resolvent v (ih _ h₁ β) (ih _ h₂ β)
      · exact ih _ hc'
    | @univRed _ c u h hcin hu hred ih =>
      intro c_out hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · intro β
        by_contra hfalse
        let c_filt : Clause V := c.filter fun l => decide (l.1 ≠ u)
        have hf : c_filt.eval
            (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = false :=
          Bool.eq_false_iff.2 hfalse
        have hnt : CNF.isTautClause c = false := h.isTautClause_eq_false hcin
        let b₀ : Bool := !decide ((u, true) ∈ c)
        obtain ⟨ku, hqu⟩ := Φ.exists_quantOf?_of_isAll hu
        have hagr := evalPrefStrategy_prefDual_update_agree Φ.pref hwf.1 E β (fun _ => false)
          u b₀ ku hqu
        have hct_ih := ih _ hcin (Function.update β u b₀)
        rw [Clause.eval] at hct_ih
        obtain ⟨l, hl, hleval⟩ := List.any_eq_true.1 hct_ih
        by_cases hlu : l.1 = u
        · rcases l with ⟨v, pol⟩
          dsimp only at hlu
          subst hlu
          rw [Literal.eval, hagr.1] at hleval
          cases pol
          · cases hmem : decide ((v, true) ∈ c)
            · simp [b₀, hmem] at hleval
            · have htaut : CNF.isTautClause c = true := by
                simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using
                  ⟨(v, false), hl, by simpa [Std.Sat.Literal.negate] using hmem⟩
              rw [hnt] at htaut
              exact Bool.noConfusion htaut
          · simp [b₀, hl] at hleval
        · have hmem_filt : l ∈ c_filt := List.mem_filter.2 ⟨hl, decide_eq_true hlu⟩
          have hweq := hagr.2 l.1 hlu fun ke hqle => by
            simpa [PCNF.level, hqu, hqle] using hred l hl (by simp [PCNF.isEx, hqle])
          have hfl : Literal.eval
              (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) l = false :=
            Bool.eq_false_iff.2 (List.any_eq_false.1 hf l hmem_filt)
          cases pol : l.2 <;> simp only [Literal.eval, hweq] at hleval hfl <;>
            rw [hleval] at hfl <;> cases hfl
      · exact ih _ hc'
  have he := hclause hpf [] hnil (fun _ => false)
  simp [Clause.eval] at he

/-- Every well-formed `PCNF` refutable in `QU-Resolution` admits a causal universal winning
strategy falsifying `Φ.matrix`. -/
theorem PCNF.IsProof.exists_winningStrategy {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (hwf : Φ.WellFormed) (hpf : Φ.IsProof allowUniv ls) (hnil : [] ∈ ls) :
    ∃ S : V → (V → Bool) → Bool,
      ∀ α : V → Bool,
        Φ.matrix.eval (PCNF.evalPrefStrategy Φ.pref S α (fun _ => false)) = false := by
  have hfalse := hpf.soundness hwf hnil
  obtain ⟨S, hS⟩ := (prefixQBF_eval_eq_false_iff_exists_winningStrategy Φ.pref hwf.1
    (QBF.ofCNF Φ.matrix) (fun _ => false)).1 hfalse
  refine ⟨S, fun α => ?_⟩
  have h := hS α
  rw [QBF.eval_ofCNF] at h
  exact h

private theorem eval_prefixQBF_eq_of_body {pref : List (Bool × List V)} {ψ₁ ψ₂ : QBF V}
    {σ : V → Bool} {v : V} {b : Bool} (hvnot : v ∉ PCNF.prefVarsList pref)
    (hσv : σ v = b)
    (hbody : ∀ τ : V → Bool, τ v = b → ψ₁.eval τ = ψ₂.eval τ) :
    (PCNF.prefixQBF pref ψ₁).eval σ = (PCNF.prefixQBF pref ψ₂).eval σ := by
  induction pref generalizing σ with
  | nil => exact hbody σ hσv
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append,
      not_or] at hvnot
    have ih' : ∀ w : List Bool,
        (PCNF.prefixQBF rest ψ₁).eval (QBF.updates σ vs w) =
          (PCNF.prefixQBF rest ψ₂).eval (QBF.updates σ vs w) := by
      intro w
      refine ih hvnot.2 ?_
      rw [QBF.updates_of_notMem hvnot.1]
      exact hσv
    cases q
    · have lhs_eq : PCNF.prefixQBF ((false, vs) :: rest) ψ₁ =
          QBF.alls vs (PCNF.prefixQBF rest ψ₁) := rfl
      have rhs_eq : PCNF.prefixQBF ((false, vs) :: rest) ψ₂ =
          QBF.alls vs (PCNF.prefixQBF rest ψ₂) := rfl
      rw [lhs_eq, rhs_eq]
      apply Bool.eq_iff_iff.2
      rw [QBF.eval_alls_iff_word, QBF.eval_alls_iff_word]
      constructor
      · intro h w hw
        rw [← ih' w]
        exact h w hw
      · intro h w hw
        rw [ih' w]
        exact h w hw
    · have lhs_eq : PCNF.prefixQBF ((true, vs) :: rest) ψ₁ =
          QBF.exs vs (PCNF.prefixQBF rest ψ₁) := rfl
      have rhs_eq : PCNF.prefixQBF ((true, vs) :: rest) ψ₂ =
          QBF.exs vs (PCNF.prefixQBF rest ψ₂) := rfl
      rw [lhs_eq, rhs_eq]
      apply Bool.eq_iff_iff.2
      rw [QBF.eval_exs_iff_word, QBF.eval_exs_iff_word]
      constructor
      · rintro ⟨w, hw, ht⟩
        exact ⟨w, hw, by rw [← ih' w]; exact ht⟩
      · rintro ⟨w, hw, ht⟩
        exact ⟨w, hw, by rw [ih' w]; exact ht⟩

private theorem isProof_lift_cons_nil {allowUniv : Bool} {q : Bool} {rest : List (Bool × List V)}
    {mat : CNF V} {ls : List (Clause V)}
    (h : (PCNF.mk rest mat).IsProof allowUniv ls) :
    (PCNF.mk ((q, []) :: rest) mat).IsProof allowUniv ls := by
  have hqnil : ∀ w : V, PCNF.quantOf? ((q, []) :: rest) w =
      (PCNF.quantOf? rest w).map fun p => (p.1, p.2 + 1) := fun w => by simp [PCNF.quantOf?]
  have hisEx_iff : ∀ w : V,
      (PCNF.mk ((q, []) :: rest) mat).isEx w = (PCNF.mk rest mat).isEx w := fun w => by
    dsimp only [PCNF.isEx]; rw [hqnil]
    rcases PCNF.quantOf? rest w with _ | ⟨b, _⟩ <;> [rfl; cases b <;> rfl]
  have hisAll_iff : ∀ w : V,
      (PCNF.mk ((q, []) :: rest) mat).isAll w = (PCNF.mk rest mat).isAll w := fun w => by
    dsimp only [PCNF.isAll]; rw [hqnil]
    rcases PCNF.quantOf? rest w with _ | ⟨b, _⟩ <;> [rfl; cases b <;> rfl]
  have hlevel_some : ∀ (w : V) (b : Bool) (k : ℕ), PCNF.quantOf? rest w = some (b, k) →
      (PCNF.mk ((q, []) :: rest) mat).level w = (PCNF.mk rest mat).level w + 1 := by
    intro w b k hw
    dsimp only [PCNF.level]
    rw [hqnil, hw]
    rfl
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    have hv' : (PCNF.mk ((q, []) :: rest) mat).isEx v = true ∨
        (allowUniv = true ∧ (PCNF.mk ((q, []) :: rest) mat).isAll v = true) := by
      rcases hv with hex | ⟨rfl, hall⟩
      · left; exact (hisEx_iff v).trans hex
      · right; exact ⟨rfl, (hisAll_iff v).trans hall⟩
    exact .resolvent v ih h₁ h₂ hv' hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih =>
    have hu' : (PCNF.mk ((q, []) :: rest) mat).isAll u = true := (hisAll_iff u).trans hu
    refine .univRed u ih hc hu' fun l hl hex => ?_
    have hex' : (PCNF.mk rest mat).isEx l.1 = true := (hisEx_iff l.1).symm.trans hex
    have hisEx' : ∀ w : V,
        (PCNF.mk rest mat).isEx w = (PCNF.mk ((q, []) :: rest) mat).isEx w :=
      fun w => (hisEx_iff w).symm
    have hlv := hred l hl hex'
    rcases hql : PCNF.quantOf? rest l.1 with _ | ⟨bl, kl⟩
    · change (match PCNF.quantOf? rest l.1 with | some (true, _) => true | _ => false) =
        true at hex'
      rw [hql] at hex'; simp at hex'
    · rcases hqu : PCNF.quantOf? rest u with _ | ⟨bu, ku⟩
      · change (match PCNF.quantOf? rest u with | some (false, _) => true | _ => false) =
          true at hu
        rw [hqu] at hu; simp at hu
      · rw [hlevel_some l.1 bl kl hql, hlevel_some u bu ku hqu]
        omega

private theorem isTautClause_eq_false_of_subset_insert {c c' : Clause V} {v : V} {b : Bool}
    (hnt : CNF.isTautClause c = false) (hvb : (v, b) ∉ c')
    (hsup : ∀ l ∈ c', l ∈ c ∨ l = (v, !b)) : CNF.isTautClause c' = false := by
  refine Bool.eq_false_iff.2 fun htd => ?_
  obtain ⟨l, hl, hneg⟩ := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using htd
  have hl_c : l ∈ c := (hsup l hl).resolve_right fun h =>
    hvb (by subst h; simpa [Std.Sat.Literal.negate] using hneg)
  have hneg_c : Std.Sat.Literal.negate l ∈ c := (hsup _ hneg).resolve_right fun h => by
    rcases l with ⟨lv, lb⟩
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at h
    have hlb : lb = b := by cases lb <;> cases b <;> simp_all
    have hEq : (lv, lb) = (v, b) := Prod.ext h.1 hlb
    exact hvb (hEq ▸ hl)
  have ht_c : CNF.isTautClause c = true := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using ⟨l, hl_c, hneg_c⟩
  rw [ht_c] at hnt
  exact Bool.noConfusion hnt

private theorem isProof_lift_head_restrict {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V} {b : Bool} {ls_b : List (Clause V)}
    (hnd : (PCNF.prefVarsList ((q, v :: vs) :: rest)).Nodup)
    (h : (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).IsProof false ls_b) :
    ∃ ls' : List (Clause V), (PCNF.mk ((q, v :: vs) :: rest) mat).IsProof false ls' ∧
      ∀ c ∈ ls_b, ∃ c' ∈ ls', (∀ l ∈ c, l ∈ c') ∧ (∀ l ∈ c', l ∈ c ∨ l = (v, !b)) := by
  let Φ : PCNF V := ⟨(q, v :: vs) :: rest, mat⟩
  let Φ_b : PCNF V := ⟨(q, vs) :: rest, mat.restrict v b⟩
  have hnot_v_of_vars : ∀ {ls_cur : List (Clause V)} (_ : Φ_b.IsProof false ls_cur)
      {c : Clause V} (_ : c ∈ ls_cur) {l : Literal V} (_ : l ∈ c), l.1 ≠ v :=
    fun {_} hp {_} hc {_} hl => Finset.ne_of_mem_erase
      (CNF.vars_restrict_subset (φ := mat) (v := v) (b := b)
        (List.mem_toFinset.2 (hp.fst_mem_vars hc hl)))
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | axiom_ _ hc hnt ih =>
    obtain ⟨ls', hpf', hlifting⟩ := ih
    obtain ⟨d, hd_filt, rfl⟩ := List.mem_map.1 hc
    have ⟨hd_mem, hvb_dec⟩ := List.mem_filter.1 hd_filt
    have hsup : ∀ l ∈ d, l ∈ d.filter (fun x => decide (x ≠ (v, !b))) ∨ l = (v, !b) := fun l hl =>
      if heq : l = (v, !b) then Or.inr heq else Or.inl (List.mem_filter.2 ⟨hl, decide_eq_true heq⟩)
    have hnt_d := isTautClause_eq_false_of_subset_insert hnt (of_decide_eq_true hvb_dec) hsup
    refine ⟨d :: ls', .axiom_ hpf' hd_mem hnt_d, fun c' hc' => (List.mem_cons.1 hc').elim
      (fun h => h ▸ ⟨d, List.mem_cons_self, fun _ hl => (List.mem_filter.1 hl).1, hsup⟩)
      fun hc'' => let ⟨e, he, h1, h2⟩ := hlifting c' hc''; ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩⟩
  | @resolvent _ c₁ c₂ w h_prev h₁ h₂ hw hv₁ hv₂ hnt_res ih =>
    obtain ⟨ls', hpf', hlifting⟩ := ih
    obtain ⟨c₁', hc₁', h1_sub, h1_sup⟩ := hlifting _ h₁
    obtain ⟨c₂', hc₂', h2_sub, h2_sup⟩ := hlifting _ h₂
    have hq_w : PCNF.quantOf? Φ.pref w = PCNF.quantOf? Φ_b.pref w :=
      (PCNF.quantOf?_cons_peel hnd (hnot_v_of_vars h_prev h₁ hv₁)).symm
    have hw_ex : Φ.isEx w = true := by
      rcases hw with hex | ⟨habs, _⟩
      · simpa [PCNF.isEx, hq_w] using hex
      · exact Bool.noConfusion habs
    have hvb_not : ∀ {c c' : Clause V}, c ∈ _ → (∀ l ∈ c', l ∈ c ∨ l = (v, !b)) → (v, b) ∉ c' :=
      fun hc hsup hm => (hsup _ hm).elim (fun hcm => hnot_v_of_vars h_prev hc hcm rfl)
        (fun heq => by cases b <;> simp at heq)
    have hres_sub : ∀ l ∈ c₁.resolvent c₂ w, l ∈ c₁'.resolvent c₂' w := fun l hl =>
      Clause.mem_resolvent.2 ((Clause.mem_resolvent.1 hl).elim
        (fun ⟨h1, hne⟩ => Or.inl ⟨h1_sub l h1, hne⟩) (fun ⟨h2, hne⟩ => Or.inr ⟨h2_sub l h2, hne⟩))
    have hres_sup : ∀ l ∈ c₁'.resolvent c₂' w, l ∈ c₁.resolvent c₂ w ∨ l = (v, !b) := fun l hl =>
      (Clause.mem_resolvent.1 hl).elim
        (fun ⟨hl1', hne⟩ => (h1_sup l hl1').imp_left fun hl1 =>
          Clause.mem_resolvent.2 (Or.inl ⟨hl1, hne⟩))
        (fun ⟨hl2', hne⟩ => (h2_sup l hl2').imp_left fun hl2 =>
          Clause.mem_resolvent.2 (Or.inr ⟨hl2, hne⟩))
    have hvb_res : (v, b) ∉ c₁'.resolvent c₂' w := fun hm =>
      (Clause.mem_resolvent.1 hm).elim (fun ⟨h, _⟩ => hvb_not h₁ h1_sup h)
        (fun ⟨h, _⟩ => hvb_not h₂ h2_sup h)
    have hnt_res' := isTautClause_eq_false_of_subset_insert hnt_res hvb_res hres_sup
    refine ⟨c₁'.resolvent c₂' w :: ls', .resolvent w hpf' hc₁' hc₂' (Or.inl hw_ex)
      (h1_sub _ hv₁) (h2_sub _ hv₂) hnt_res', fun c' hc' => (List.mem_cons.1 hc').elim
      (fun h => h ▸ ⟨c₁'.resolvent c₂' w, List.mem_cons_self, hres_sub, hres_sup⟩)
      fun hc'' => let ⟨e, he, h1, h2⟩ := hlifting c' hc''; ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩⟩
  | univRed u h_prev hc hu hred ih =>
    obtain ⟨ls', hpf', hlifting⟩ := ih
    obtain ⟨c', hc', hsub, hsup⟩ := hlifting _ hc
    obtain ⟨ku, hqu_b⟩ := Φ_b.exists_quantOf?_of_isAll hu
    have hu_not_v : u ≠ v := fun heq => (List.nodup_cons.1 hnd).1
      (heq ▸ PCNF.mem_prefVarsList_iff_quantOf?.2 (by rw [hqu_b]; rfl))
    have hq_u : PCNF.quantOf? Φ.pref u = PCNF.quantOf? Φ_b.pref u :=
      (PCNF.quantOf?_cons_peel hnd hu_not_v).symm
    have hred' : ∀ l ∈ c', Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u := fun l hl hex_l => by
      rcases hsup l hl with hlc | rfl
      · have hq_l : PCNF.quantOf? Φ.pref l.1 = PCNF.quantOf? Φ_b.pref l.1 :=
          (PCNF.quantOf?_cons_peel hnd (hnot_v_of_vars h_prev hc hlc)).symm
        simpa [PCNF.level, hq_l, hq_u] using hred l hlc (by simpa [PCNF.isEx, hq_l] using hex_l)
      · cases hq_val : q
        · have hf : Φ.isEx v = false := by simp [Φ, hq_val, PCNF.isEx, PCNF.quantOf?]
          rw [hf] at hex_l
          exact Bool.noConfusion hex_l
        · have hu_not_vs : u ∉ vs := fun huvs => by
            rw [PCNF.not_isAll_of_isEx (by simp [hq_val, PCNF.isEx, PCNF.quantOf?, huvs])] at hu
            exact Bool.noConfusion hu
          have hku_pos : 0 < ku := by
            simp only [Φ_b, PCNF.quantOf?, hu_not_vs, ↓reduceIte, Option.map_eq_some_iff] at hqu_b
            rcases hqu_b with ⟨⟨_, k_rest⟩, _, hpair⟩
            have hk_eq := congrArg Prod.snd hpair
            dsimp at hk_eq
            omega
          have hv_lv : Φ.level v = 0 := by simp [Φ, hq_val, PCNF.level, PCNF.quantOf?]
          have hu_lv : Φ.level u = ku := by simp [PCNF.level, hq_u, hqu_b]
          exact hv_lv.symm ▸ hu_lv.symm ▸ hku_pos
    have hu_all : Φ.isAll u = true := by simpa [PCNF.isAll, hq_u] using hu
    refine ⟨c'.filter (fun l => decide (l.1 ≠ u)) :: ls', .univRed u hpf' hc' hu_all hred',
      fun d hd => (List.mem_cons.1 hd).elim
        (fun h => h ▸ ⟨c'.filter fun l => decide (l.1 ≠ u), List.mem_cons_self,
          fun l hl => let ⟨h1, h2⟩ := List.mem_filter.1 hl; List.mem_filter.2 ⟨hsub l h1, h2⟩,
          fun l hl => let ⟨h1, h2⟩ := List.mem_filter.1 hl
            (hsup l h1).imp_left fun hlc => List.mem_filter.2 ⟨hlc, h2⟩⟩)
        fun hd' => let ⟨e, he, h1, h2⟩ := hlifting d hd'; ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩⟩

private theorem PCNF.wellFormed_restrict_head {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V}
    (hwf : (PCNF.mk ((q, v :: vs) :: rest) mat).WellFormed) (b : Bool) :
    (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).WellFormed := by
  refine ⟨(List.nodup_cons.1 hwf.1).2, fun w hw => ?_⟩
  have hwe := CNF.vars_restrict_subset (φ := mat) (v := v) (b := b) (List.mem_toFinset.2 hw)
  have hw_mem := hwf.2 w (List.mem_toFinset.1 (Finset.mem_of_mem_erase hwe))
  simp only [PCNF.prefVars, PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_cons,
    List.mem_append] at hw_mem ⊢
  rcases hw_mem with (rfl | hwvs) | hrest
  · exact absurd rfl (Finset.ne_of_mem_erase hwe)
  · exact Or.inl hwvs
  · exact Or.inr hrest

private theorem PCNF.eval_toQBF_restrict_head_eq_false {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V} {b : Bool}
    (hwf : (PCNF.mk ((q, v :: vs) :: rest) mat).WellFormed)
    (hb : (PCNF.prefixQBF ((q, vs) :: rest) (QBF.ofCNF mat)).eval
      (Function.update (fun _ => false) v b) = false) :
    (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).toQBF.eval (fun _ => false) = false := by
  rw [QBF.eval_eq_of_closed (PCNF.wellFormed_restrict_head hwf b).closed_toQBF _
    (Function.update (fun _ => false) v b)]
  have heq := eval_prefixQBF_eq_of_body (pref := (q, vs) :: rest)
    (ψ₁ := QBF.ofCNF (mat.restrict v b)) (ψ₂ := QBF.ofCNF mat)
    (σ := Function.update (fun _ => false) v b) (v := v) (b := b)
    (List.nodup_cons.1 hwf.1).1 (by simp)
    fun τ hτv => by rw [QBF.eval_ofCNF, QBF.eval_ofCNF, CNF.eval_restrict_of_eq hτv]
  exact heq.trans hb

/-- **Refutation completeness of Q-Resolution** ([KleineBuningKarpinskiFlogel1995]):
every false well-formed `PCNF` admits a `Q-Resolution` (`allowUniv = false`) refutation. -/
theorem PCNF.completeness_qRes {Φ : PCNF V} (hwf : Φ.WellFormed)
    (hfalse : Φ.toQBF.eval (fun _ => false) = false) :
    ∃ ls : List (Clause V), Φ.IsProof false ls ∧ [] ∈ ls := by
  suffices ∀ m : ℕ, ∀ Ψ : PCNF V, Ψ.pref.length + Ψ.prefVars.length = m → Ψ.WellFormed →
      Ψ.toQBF.eval (fun _ => false) = false → ∃ ls : List (Clause V), Ψ.IsProof false ls ∧ [] ∈ ls
    from this _ Φ rfl hwf hfalse
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro ⟨pref, mat⟩ hm hwfΨ hfalseΨ
    cases pref with
    | nil =>
      have hnil_mem : [] ∈ mat := by
        by_contra hnot
        have hall : mat.eval (fun _ => false) = true :=
          (CNF.eval_eq_true_iff (fun _ => false) mat).2 fun c hcm => by
            cases hc : c with
            | nil => exact absurd (hc ▸ hcm) hnot
            | cons l _ =>
              have hmem := hwfΨ.2 l.1 (List.mem_map.2
                ⟨l, List.mem_flatten.2 ⟨c, hcm, hc ▸ List.mem_cons_self⟩, rfl⟩)
              simp [PCNF.prefVars, PCNF.prefVarsList] at hmem
        simp [PCNF.toQBF, PCNF.prefixQBF, QBF.eval_ofCNF, hall] at hfalseΨ
      exact ⟨[[]], .axiom_ .nil hnil_mem (by simp [CNF.isTautClause]), List.mem_cons_self⟩
    | cons hd rest =>
      rcases hd with ⟨q, vs⟩
      cases vs with
      | nil =>
        have hfalse' : (PCNF.mk rest mat).toQBF.eval (fun _ => false) = false := by
          unfold PCNF.toQBF PCNF.prefixQBF at hfalseΨ ⊢
          cases q <;> simpa [QBF.exs, QBF.alls] using hfalseΨ
        obtain ⟨ls, hpf', hnil'⟩ := ih _ (by simp [PCNF.prefVars, PCNF.prefVarsList] at hm ⊢; omega)
          ⟨rest, mat⟩ rfl (by simpa [PCNF.WellFormed, PCNF.prefVars, PCNF.prefVarsList] using hwfΨ)
          hfalse'
        exact ⟨ls, isProof_lift_cons_nil hpf', hnil'⟩
      | cons v vs' =>
        have hlift_b : ∀ b : Bool,
            (PCNF.prefixQBF ((q, vs') :: rest) (QBF.ofCNF mat)).eval
              (Function.update (fun _ => false) v b) = false →
            ∃ ls' : List (Clause V), (PCNF.mk ((q, v :: vs') :: rest) mat).IsProof false ls' ∧
              ∃ c' ∈ ls', ∀ l ∈ c', l = (v, !b) := fun b hb => by
          obtain ⟨ls_b, hpf_b, hnil_b⟩ := ih _
            (by simp [PCNF.prefVars, PCNF.prefVarsList] at hm ⊢; omega) _ rfl
            (PCNF.wellFormed_restrict_head hwfΨ b) (PCNF.eval_toQBF_restrict_head_eq_false hwfΨ hb)
          obtain ⟨ls', hpf', hlift⟩ := isProof_lift_head_restrict hwfΨ.1 hpf_b
          obtain ⟨c', hc', _, hsup⟩ := hlift [] hnil_b
          exact ⟨ls', hpf', c', hc', fun l hl => (hsup l hl).resolve_left (by simp)⟩
        cases q
        · have hex_b : ∃ b : Bool, (PCNF.prefixQBF ((false, vs') :: rest) (QBF.ofCNF mat)).eval
              (Function.update (fun _ => false) v b) = false := by
            by_contra hnot
            push Not at hnot
            have htrue := (QBF.eval_all_eq_true_iff (fun _ => false) v
              (PCNF.prefixQBF ((false, vs') :: rest) (QBF.ofCNF mat))).2 fun b =>
              Bool.eq_true_of_not_eq_false (hnot b)
            change QBF.eval (fun _ => false)
              (QBF.all v (PCNF.prefixQBF ((false, vs') :: rest) (QBF.ofCNF mat))) = false at hfalseΨ
            rw [htrue] at hfalseΨ
            exact Bool.noConfusion hfalseΨ
          obtain ⟨b, hb⟩ := hex_b
          obtain ⟨ls', hpf', c', hc', honly⟩ := hlift_b b hb
          have hfilt : c'.filter (fun l => decide (l.1 ≠ v)) = [] :=
            List.filter_eq_nil_iff.2 fun l hl => by simp [honly l hl]
          exact ⟨[] :: ls', hfilt ▸ .univRed v hpf' hc' (by simp [PCNF.isAll, PCNF.quantOf?])
            (fun l hl hex_l => by simp [honly l hl, PCNF.isEx, PCNF.quantOf?] at hex_l),
            List.mem_cons_self⟩
        · have hall_b : ∀ b : Bool, (PCNF.prefixQBF ((true, vs') :: rest) (QBF.ofCNF mat)).eval
              (Function.update (fun _ => false) v b) = false := fun b =>
            Bool.eq_false_iff.2 fun ht => by
              have hex := (QBF.eval_ex_eq_true_iff (fun _ => false) v
                (PCNF.prefixQBF ((true, vs') :: rest) (QBF.ofCNF mat))).2 ⟨b, ht⟩
              change QBF.eval (fun _ => false)
                (QBF.ex v (PCNF.prefixQBF ((true, vs') :: rest) (QBF.ofCNF mat))) = false at hfalseΨ
              rw [hex] at hfalseΨ
              exact Bool.noConfusion hfalseΨ
          obtain ⟨ls0, hpf0, c0, hc0, honly0⟩ := hlift_b false (hall_b false)
          obtain ⟨ls1, hpf1, c1, hc1, honly1⟩ := hlift_b true (hall_b true)
          by_cases hc0nil : c0 = []
          · exact ⟨ls0, hpf0, hc0nil ▸ hc0⟩
          by_cases hc1nil : c1 = []
          · exact ⟨ls1, hpf1, hc1nil ▸ hc1⟩
          obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil c0 hc0nil
          obtain ⟨l1, hl1⟩ := List.exists_mem_of_ne_nil c1 hc1nil
          have hres_nil : c0.resolvent c1 v = [] := by
            rw [Clause.resolvent, List.append_eq_nil_iff, List.filter_eq_nil_iff,
              List.filter_eq_nil_iff]
            exact ⟨fun l hl => by simp [honly0 l hl], fun l hl => by simp [honly1 l hl]⟩
          exact ⟨[] :: (ls0 ++ ls1), hres_nil ▸ .resolvent v (hpf0.append hpf1)
            (List.mem_append_left _ hc0) (List.mem_append_right _ hc1)
            (Or.inl (by simp [PCNF.isEx, PCNF.quantOf?])) (honly0 l0 hl0 ▸ hl0)
            (honly1 l1 hl1 ▸ hl1) (by rw [hres_nil]; simp [CNF.isTautClause]), List.mem_cons_self⟩

/-- A well-formed `PCNF` evaluates to `false` if and only if it is refutable in `Q-Resolution`
(and equivalently in `QU-Resolution`). -/
theorem PCNF.refutable_iff_eval_false {Φ : PCNF V} (hwf : Φ.WellFormed) :
    (∃ ls : List (Clause V), Φ.IsProof false ls ∧ [] ∈ ls) ↔
      Φ.toQBF.eval (fun _ => false) = false :=
  ⟨fun ⟨_, hpf, hnil⟩ => hpf.soundness hwf hnil, PCNF.completeness_qRes hwf⟩

end SoundnessCompleteness

/-! ### 4. Strategy extraction to Clause Decision Lists (`BeyersdorffChewJanota2019`) -/

section StrategyExtraction

variable {V : Type*} [DecidableEq V]

/-- A decision list ordered as `(clause, output)` rules followed by a `default` output:
returns `rule.2` at the earliest rule whose clause evaluates to `false` under `α`. -/
structure ClauseDecisionList (V : Type*) where
  /-- Sequence of condition-output rules checked in order (`condition = clause falsified`). -/
  rules : List (Clause V × Bool)
  /-- Fallback output when no rule clause is falsified. -/
  default : Bool
  deriving DecidableEq

/-- Evaluate a `ClauseDecisionList` on assignment `α`: outputs `b` at the first `(c, b) ∈ dl.rules`
with `c.eval α = false`, or `dl.default` otherwise. -/
@[expose] def evalClauseDL (dl : ClauseDecisionList V) (α : V → Bool) : Bool :=
  dl.rules.foldr (fun r acc => if r.1.eval α = false then r.2 else acc) dl.default

omit [DecidableEq V] in
private theorem evalClauseDL_append_singleton (rs : List (Clause V × Bool))
    (acc : Clause V × Bool) (d : Bool) (α : V → Bool) :
    evalClauseDL ⟨rs ++ [acc], d⟩ α =
      if (∃ r ∈ rs, r.1.eval α = false) then evalClauseDL ⟨rs, d⟩ α
      else if acc.1.eval α = false then acc.2 else d := by
  induction rs with
  | nil => simp [evalClauseDL]
  | cons r rs ih =>
    cases hre : r.1.eval α
    · simp [evalClauseDL, hre]
    · simp only [evalClauseDL, List.cons_append, List.foldr_cons, hre, Bool.true_eq_false,
        ↓reduceIte, List.mem_cons, exists_eq_or_imp, false_or] at ih ⊢
      exact ih

private theorem univRed_rule_ne_val {c : Clause V} {z : V} {τ : V → Bool}
    (hnt : CNF.isTautClause c = false) (hc_t : c.eval τ = true)
    (hfilt_f : Clause.eval τ (c.filter fun l => decide (l.1 ≠ z)) = false) :
    decide ((z, false) ∈ c) ≠ τ z := by
  obtain ⟨⟨lv, pol⟩, hl_prem, hl_true⟩ := List.any_eq_true.1 hc_t
  have hlz : lv = z := by_contra fun hne =>
    List.any_eq_false.1 hfilt_f (lv, pol) (List.mem_filter.2 ⟨hl_prem, decide_eq_true hne⟩) hl_true
  subst hlz
  have hzmem : (lv, τ lv) ∈ c := by
    have hpol : pol = τ lv := by cases pol <;> simp [Literal.eval] at hl_true ⊢ <;> simp [hl_true]
    exact hpol ▸ hl_prem
  cases htz : τ lv
  · rw [htz] at hzmem; simp [hzmem]
  · rw [htz] at hzmem
    have hnf : (lv, false) ∉ c := fun hf => by
      have ht : CNF.isTautClause c = true := by
        simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using
          ⟨(lv, false), hf, by simpa [Std.Sat.Literal.negate] using hzmem⟩
      rw [hnt] at ht
      exact Bool.noConfusion ht
    simp [hnf]

/-- **Strategy Extraction for `QU-Resolution`** ([BeyersdorffChewJanota2019]):
from any `QU-Resolution` refutation of size `s` of a `∃ X ∀ z ∃ T` formula `Φ`, extract a
`ClauseDecisionList` of length `≤ ls.length` mentioning only outer existential variables `X` that
computes a winning response `z` falsifying `∃ T. Φ.matrix` on every assignment `α` to `X`. -/
theorem strategyExtraction_quRes_clauseDL {Φ : PCNF V} {xs ts : List V} {z : V}
    {ls : List (Clause V)}
    (hpref : Φ.pref = [(true, xs), (false, [z]), (true, ts)])
    (hwf : Φ.WellFormed) (hpf : Φ.IsProof true ls) (hnil : [] ∈ ls) :
    ∃ dl : ClauseDecisionList V,
      dl.rules.length ≤ ls.length ∧
      (∀ r ∈ dl.rules, ∀ l ∈ r.1, l.1 ∈ xs) ∧
      ∀ (α τ : V → Bool),
        (∀ x ∈ xs, τ x = α x) →
        Φ.matrix.eval τ = true →
        evalClauseDL dl α ≠ τ z := by
  have hnd : (xs ++ z :: ts).Nodup := by
    simpa [PCNF.prefVars, hpref, PCNF.prefVarsList] using hwf.1
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hz_ts : z ∉ ts := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hpref_mem : ∀ w, w ∈ Φ.prefVars → w ∈ xs ∨ w = z ∨ w ∈ ts := fun w hw => by
    simpa [PCNF.prefVars, hpref, PCNF.prefVarsList] using hw
  have hts_props : ∀ w ∈ ts, Φ.isEx w = true ∧ Φ.level w = 2 := fun w hw => by
    have hwx : w ∉ xs := fun hx => hdisj w hx w (List.mem_cons_of_mem z hw) rfl
    have hwz : w ≠ z := fun heq => hz_ts (heq ▸ hw)
    exact ⟨by simp [PCNF.isEx, hpref, PCNF.quantOf?, hwx, hwz, hw],
      by simp [PCNF.level, hpref, PCNF.quantOf?, hwx, hwz, hw]⟩
  have hlt_z : Φ.level z = 1 := by
    have hzx : z ∉ xs := fun h => hdisj z h z List.mem_cons_self rfl
    simp [PCNF.level, hpref, PCNF.quantOf?, hzx]
  have hu_eq_z : ∀ u, Φ.isAll u = true → u = z := fun u hu => by
    by_contra hne
    by_cases h1 : u ∈ xs <;> by_cases h3 : u ∈ ts <;>
      simp [PCNF.isAll, hpref, PCNF.quantOf?, h1, hne, h3] at hu
  have hmain : ∀ {ls' : List (Clause V)}, Φ.IsProof true ls' →
      ∃ rules : List (Clause V × Bool), rules.length ≤ ls'.length ∧
        (∀ r ∈ rules, ∀ l ∈ r.1, l.1 ∈ xs) ∧
        (∀ (α τ : V → Bool), (∀ x ∈ xs, τ x = α x) → Φ.matrix.eval τ = true →
          ((∃ r ∈ rules, r.1.eval α = false) → evalClauseDL ⟨rules, false⟩ α ≠ τ z) ∧
          ((∀ r ∈ rules, r.1.eval α = true) → ∀ c ∈ ls', c.eval τ = true)) := by
    intro ls' hpf'
    induction hpf' with
    | nil => exact ⟨[], by simp⟩
    | axiom_ _ hc _ ih =>
      obtain ⟨rules, hlen, hvars, hinv⟩ := ih
      exact ⟨rules, hlen.trans (Nat.le_succ _), hvars, fun α τ hα hmat =>
        let ⟨hA, hB⟩ := hinv α τ hα hmat
        ⟨hA, fun hall c' hc' => (List.mem_cons.1 hc').elim
          (fun h => h ▸ (CNF.eval_eq_true_iff _ _).1 hmat _ hc) (hB hall c')⟩⟩
    | resolvent v _ h₁ h₂ _ _ _ _ ih =>
      obtain ⟨rules, hlen, hvars, hinv⟩ := ih
      exact ⟨rules, hlen.trans (Nat.le_succ _), hvars, fun α τ hα hmat =>
        let ⟨hA, hB⟩ := hinv α τ hα hmat
        ⟨hA, fun hall c' hc' => (List.mem_cons.1 hc').elim
          (fun h => h ▸ Clause.eval_resolvent v (hB hall _ h₁) (hB hall _ h₂)) (hB hall c')⟩⟩
    | @univRed _ c_prem u hprev hcin hu hred ih =>
      obtain ⟨rules, hlen, hvars, hinv⟩ := ih
      have huz := hu_eq_z u hu
      subst u
      let c_out : Clause V := c_prem.filter fun l => decide (l.1 ≠ z)
      let b_rule := decide ((z, false) ∈ c_prem)
      have hcout_vars : ∀ l ∈ c_out, l.1 ∈ xs := fun l hl => by
        obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
        rcases hpref_mem l.1 (hwf.2 l.1 (hprev.fst_mem_vars hcin hl1)) with hx | rfl | ht
        · exact hx
        · exact absurd rfl (of_decide_eq_true hl2)
        · have := hred l hl1 (hts_props l.1 ht).1
          have := (hts_props l.1 ht).2
          omega
      refine ⟨rules ++ [(c_out, b_rule)], by simpa using Nat.succ_le_succ hlen,
        fun r hr l hl => (List.mem_append.1 hr).elim (fun h1 => hvars r h1 l hl) (fun h2 => by
          rcases List.mem_singleton.1 h2 with rfl
          exact hcout_vars l hl),
        fun α τ hα hmat => ?_⟩
      obtain ⟨hA, hB⟩ := hinv α τ hα hmat
      have hcout_eq : c_out.eval τ = c_out.eval α := Bool.eq_iff_iff.2 (by
        simp only [Clause.eval, List.any_eq_true]
        exact exists_congr fun l => and_congr_right fun hl => by
          simp [Literal.eval, hα l.1 (hcout_vars l hl)])
      refine ⟨fun hex_new => ?_, fun hall_new c' hc' => (List.mem_cons.1 hc').elim
        (fun h => h ▸ hcout_eq.trans (hall_new (c_out, b_rule) (by simp)))
        (hB (fun r hr => hall_new r (List.mem_append_left _ hr)) c')⟩
      rw [evalClauseDL_append_singleton]
      by_cases hprev_ex : ∃ r ∈ rules, r.1.eval α = false
      · simpa [hprev_ex] using hA hprev_ex
      · have hall_prev : ∀ r ∈ rules, r.1.eval α = true := fun r hr =>
          Bool.eq_true_of_not_eq_false fun hrf => hprev_ex ⟨r, hr, hrf⟩
        have hcout_false : c_out.eval α = false := by
          obtain ⟨r, hr, hrf⟩ := hex_new
          rcases List.mem_append.1 hr with hr1 | hr2
          · exact absurd ⟨r, hr1, hrf⟩ hprev_ex
          · rcases List.mem_singleton.1 hr2 with rfl
            exact hrf
        simp only [hprev_ex, hcout_false, ↓reduceIte]
        exact univRed_rule_ne_val (hprev.isTautClause_eq_false hcin)
          (hB hall_prev c_prem hcin) (hcout_eq.trans hcout_false)
  obtain ⟨rules, hlen, hvars, hinv⟩ := hmain hpf
  refine ⟨⟨rules, false⟩, hlen, hvars, fun α τ hα hmat => ?_⟩
  obtain ⟨hA, hB⟩ := hinv α τ hα hmat
  refine hA (by_contra fun hnot => ?_)
  have hall : ∀ r ∈ rules, r.1.eval α = true := fun r hr =>
    Bool.eq_true_of_not_eq_false fun hrf => hnot ⟨r, hr, hrf⟩
  have he := hB hall [] hnil
  simp [Clause.eval] at he

private def clauseSepComp {V X Y : Type*} (part : V → Option (X ⊕ Y)) (c : Clause V) :
    Cslib.SeparableComparison (X → Bool) (Y → Bool) where
  left x := -(c.map fun l =>
    match part l.1 with
    | some (Sum.inl i) => if x i == l.2 then (1 : ℝ) else 0
    | some (Sum.inr _) => 0
    | none => if !l.2 then (1 : ℝ) else 0).sum
  right y := -(c.map fun l =>
    match part l.1 with
    | some (Sum.inr j) => if y j == l.2 then (1 : ℝ) else 0
    | _ => 0).sum
  threshold := 0

private theorem list_sum_nonneg_of_nonneg : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => le_rfl
  | x :: xs, hx =>
    add_nonneg (hx x List.mem_cons_self)
      (list_sum_nonneg_of_nonneg xs fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem list_sum_eq_zero_iff_of_nonneg :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → (l.sum = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | x :: xs, hx => by
    have hxs_nonneg : ∀ y ∈ xs, 0 ≤ y := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hx0 : 0 ≤ x := hx x List.mem_cons_self
    have hsum0 : 0 ≤ xs.sum := list_sum_nonneg_of_nonneg xs hxs_nonneg
    simp only [List.sum_cons, List.mem_cons]
    constructor
    · intro hadd y hy
      have hx_eq : x = 0 := le_antisymm (by linarith) hx0
      have hxs_eq : xs.sum = 0 := by linarith
      rcases hy with rfl | hy'
      · exact hx_eq
      · exact (list_sum_eq_zero_iff_of_nonneg xs hxs_nonneg).1 hxs_eq y hy'
    · intro hall
      rw [hall x (Or.inl rfl), (list_sum_eq_zero_iff_of_nonneg xs hxs_nonneg).2
        (fun y hy => hall y (Or.inr hy)), add_zero]

/-- Variable assignment induced by a partition map `part : V → Option (X ⊕ Y)` on `(x, y)`. -/
@[expose] def partAssign {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (x : X → Bool) (y : Y → Bool) (v : V) : Bool :=
  match part v with
  | some (Sum.inl i) => x i
  | some (Sum.inr j) => y j
  | none => false

private theorem clauseSepComp_eval_iff {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (c : Clause V) (x : X → Bool) (y : Y → Bool) :
    (clauseSepComp part c).eval x y = true ↔ c.eval (partAssign part x y) = false := by
  have hsum : -(clauseSepComp part c).left x + -(clauseSepComp part c).right y =
      (c.map fun l => if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0).sum := by
    simp only [clauseSepComp, neg_neg]
    induction c with
    | nil => simp
    | cons l rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm :
          (match part l.1 with
            | some (Sum.inl i) => if (x i == l.2) = true then (1 : ℝ) else 0
            | some (Sum.inr _) => 0
            | none => if (!l.2) = true then (1 : ℝ) else 0) +
          (match part l.1 with
            | some (Sum.inr j) => if (y j == l.2) = true then (1 : ℝ) else 0
            | _ => 0) =
          if Literal.eval (partAssign part x y) l = true then (1 : ℝ) else 0 := by
        cases hp : part l.1 with
        | none =>
          cases pol : l.2 <;> simp [partAssign, hp, Literal.eval, pol]
        | some s =>
          cases s with
          | inl i =>
            cases pol : l.2 <;> cases hxi : x i <;> simp [partAssign, hp, Literal.eval, pol, hxi]
          | inr j =>
            cases pol : l.2 <;> cases hyj : y j <;> simp [partAssign, hp, Literal.eval, pol, hyj]
      linarith
  have hnonneg : ∀ r ∈ c.map (fun l => if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0),
      0 ≤ r := by
    intro r hr
    rcases List.mem_map.1 hr with ⟨l, _, rfl⟩
    split_ifs <;> norm_num
  have hle_zero : (0 : ℝ) ≤ (clauseSepComp part c).left x + (clauseSepComp part c).right y ↔
      ∀ l ∈ c, Literal.eval (partAssign part x y) l = false := by
    have heq : (clauseSepComp part c).left x + (clauseSepComp part c).right y =
        -(c.map fun l => if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0).sum := by
      linarith
    rw [heq, Left.nonneg_neg_iff]
    constructor
    · intro hle l hl
      have h0 := (list_sum_eq_zero_iff_of_nonneg _ hnonneg).1
        (le_antisymm hle (list_sum_nonneg_of_nonneg _ hnonneg))
        (if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0)
        (List.mem_map.2 ⟨l, hl, rfl⟩)
      by_contra hnt
      have ht := Bool.eq_true_of_not_eq_false hnt
      simp [ht] at h0
    · intro hall
      have hzero :
          (c.map fun l => if Literal.eval (partAssign part x y) l then (1 : ℝ) else 0).sum = 0 :=
        (list_sum_eq_zero_iff_of_nonneg _ hnonneg).2 fun r hr => by
          rcases List.mem_map.1 hr with ⟨l, hl, rfl⟩
          simp [hall l hl]
      exact hzero.le
  dsimp only [Cslib.SeparableComparison.eval]
  rw [show (clauseSepComp part c).threshold = 0 from rfl, decide_eq_true_eq, hle_zero]
  cases hc : c.eval (partAssign part x y)
  · simp only [iff_true]
    intro l hl
    by_contra hlt
    have hct : c.eval (partAssign part x y) = true := by
      rw [Clause.eval]
      exact List.any_eq_true.2 ⟨l, hl, Bool.eq_true_of_not_eq_false hlt⟩
    rw [hct] at hc
    exact Bool.noConfusion hc
  · simp only [Bool.true_eq_false, iff_false, not_forall]
    rw [Clause.eval] at hc
    obtain ⟨l, hl, hlt⟩ := List.any_eq_true.1 hc
    exact ⟨l, hl, by simp [hlt]⟩

private def clauseDLToSeparableTree {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (dl : ClauseDecisionList V) :
    Cslib.DecisionTree (Cslib.SeparableComparison (X → Bool) (Y → Bool)) Bool :=
  dl.rules.foldr (fun r acc => .node (clauseSepComp part r.1) acc (.leaf r.2)) (.leaf dl.default)

/-- Convert any `ClauseDecisionList` partitioned across two variable sets `X` and `Y` into a
canonical `Cslib.DecisionTree` over `Cslib.SeparableComparison (X → Bool) (Y → Bool)` satisfying
`IsDecisionList` with depth at most `dl.rules.length`. -/
theorem exists_isDecisionList_separable_of_clauseDL {V X Y : Type*} (part : V → Option (X ⊕ Y))
    (dl : ClauseDecisionList V) :
    ∃ t : Cslib.DecisionTree (Cslib.SeparableComparison (X → Bool) (Y → Bool)) Bool,
      t.IsDecisionList ∧ t.depth ≤ dl.rules.length ∧
      ∀ (x : X → Bool) (y : Y → Bool),
        (t.eval fun q => q.eval x y) = evalClauseDL dl (partAssign part x y) := by
  refine ⟨clauseDLToSeparableTree part dl, ?_, ?_, fun x y => ?_⟩
  · unfold clauseDLToSeparableTree
    induction dl.rules with
    | nil => simp [Cslib.DecisionTree.IsDecisionList]
    | cons r rs ih =>
      simp only [List.foldr_cons, Cslib.DecisionTree.IsDecisionList]
      exact Or.inr ⟨rfl, ih⟩
  · unfold clauseDLToSeparableTree
    induction dl.rules with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldr_cons, Cslib.DecisionTree.depth, List.length_cons]
      omega
  · unfold clauseDLToSeparableTree evalClauseDL
    induction dl.rules with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldr_cons, Cslib.DecisionTree.eval, ih]
      by_cases hrf : r.1.eval (partAssign part x y) = false
      · have hqt : (clauseSepComp part r.1).eval x y = true :=
          (clauseSepComp_eval_iff part r.1 x y).2 hrf
        simp [hrf, hqt]
      · have hqf : (clauseSepComp part r.1).eval x y = false :=
          Bool.eq_false_iff.2 fun qt => hrf ((clauseSepComp_eval_iff part r.1 x y).1 qt)
        simp [hrf, hqf]

end StrategyExtraction

/-! ### 5. Unconditional exponential QBF lower bounds and `Q-Res ⊊ QU-Res` separation -/

section LowerBounds

section QParity

/-- Variables of the `QParity_n` PCNF formula: inputs `x i`, universal bit `z`, and Tseitin parity
wires `t 0, ..., t n`. -/
inductive QParityVar (n : ℕ) : Type
  | x (i : Fin n)
  | z
  | t (i : Fin (n + 1))
  deriving DecidableEq

/-- Tseitin clauses enforcing `t (i + 1) = t i ^^ x i` and `t 0 = false`, `t n ≠ z`. -/
@[expose] def qParityMatrix (n : ℕ) : CNF (QParityVar n) :=
  [[(QParityVar.t 0, false)]] ++
    ((List.finRange n).flatMap fun i =>
    ( [ [(QParityVar.t i.castSucc, false), (QParityVar.x i, false), (QParityVar.t i.succ, false)],
        [(QParityVar.t i.castSucc, false), (QParityVar.x i, true), (QParityVar.t i.succ, true)],
        [(QParityVar.t i.castSucc, true), (QParityVar.x i, false), (QParityVar.t i.succ, true)],
        [(QParityVar.t i.castSucc, true), (QParityVar.x i, true), (QParityVar.t i.succ, false)] ] :
        CNF (QParityVar n))) ++
    [ [(QParityVar.t (Fin.last n), true), (QParityVar.z, true)],
      [(QParityVar.t (Fin.last n), false), (QParityVar.z, false)] ]

/-- `QParity_n`: `∃ x₁ ... xₙ ∀ z ∃ t₀ ... tₙ` asserting that `z ≠ ⨁ᵢ xᵢ`. False for every `n`,
yet requires `2 ^ Ω(n)` lines in `QU-Resolution`. -/
@[expose] def qParityPCNF (n : ℕ) : PCNF (QParityVar n) where
  pref := [(true, List.ofFn QParityVar.x), (false, [.z]), (true, List.ofFn QParityVar.t)]
  matrix := qParityMatrix n

/-- `qParityPCNF n` is well-formed for every `n`. -/
theorem qParityPCNF_wellFormed (n : ℕ) : (qParityPCNF n).WellFormed := by
  constructor
  · change (PCNF.prefVarsList
      [(true, List.ofFn QParityVar.x), (false, [.z]), (true, List.ofFn QParityVar.t)]).Nodup
    simp only [PCNF.prefVarsList, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    have hxnd : (List.ofFn (QParityVar.x (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    have htnd : (List.ofFn (QParityVar.t (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    refine List.Nodup.append hxnd (List.Nodup.cons ?_ htnd) ?_
    · simp [List.mem_ofFn]
    · intro a ha hb
      simp only [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      rcases List.mem_cons.1 hb with h | h
      · cases h
      · rcases List.mem_ofFn.1 h with ⟨j, hj⟩
        cases hj
  · intro v _
    have hv_or : (∃ i, v = QParityVar.x i) ∨ v = QParityVar.z ∨ (∃ j, v = QParityVar.t j) := by
      cases v with
      | x i => exact Or.inl ⟨i, rfl⟩
      | z => exact Or.inr (Or.inl rfl)
      | t j => exact Or.inr (Or.inr ⟨j, rfl⟩)
    change v ∈ PCNF.prefVarsList
      [(true, List.ofFn QParityVar.x), (false, [.z]), (true, List.ofFn QParityVar.t)]
    simp only [PCNF.prefVarsList, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_ofFn]
    rcases hv_or with ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)

private theorem xor_step_of_clauses {b0 bx b1 : Bool}
    (h1 : ([(b0, false), (bx, false), (b1, false)] : List (Bool × Bool)).any
      (fun l => l.1 == l.2) = true)
    (h2 : ([(b0, false), (bx, true), (b1, true)] : List (Bool × Bool)).any
      (fun l => l.1 == l.2) = true)
    (h3 : ([(b0, true), (bx, false), (b1, true)] : List (Bool × Bool)).any
      (fun l => l.1 == l.2) = true)
    (h4 : ([(b0, true), (bx, true), (b1, false)] : List (Bool × Bool)).any
      (fun l => l.1 == l.2) = true) :
    b1 = (b0 ^^ bx) := by
  cases b0 <;> cases bx <;> cases b1 <;> simp_all

private theorem clauses_of_xor_step {b0 bx b1 : Bool} (h : b1 = (b0 ^^ bx)) :
    ([(b0, false), (bx, false), (b1, false)] : List (Bool × Bool)).any
        (fun l => l.1 == l.2) = true ∧
      ([(b0, false), (bx, true), (b1, true)] : List (Bool × Bool)).any
        (fun l => l.1 == l.2) = true ∧
      ([(b0, true), (bx, false), (b1, true)] : List (Bool × Bool)).any
        (fun l => l.1 == l.2) = true ∧
      ([(b0, true), (bx, true), (b1, false)] : List (Bool × Bool)).any
        (fun l => l.1 == l.2) = true := by
  subst h
  cases b0 <;> cases bx <;> decide

private theorem prefixBitSum_zero {n : ℕ} (f : Fin n → Bool) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 0), f i) = false := by
  have hem : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
    ext i
    simp
  rw [hem]
  rfl

private theorem prefixBitSum_succ {n : ℕ} (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1), f i) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i) ^^ f ⟨k, hk⟩) := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hs : Finset.univ.filter (fun i : Fin n => i.val < k + 1) = insert ⟨k, hk⟩ s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s]
    omega
  have hnot : (⟨k, hk⟩ : Fin n) ∉ s := by
    simp [s]
  rw [hs, Finset.sum_insert hnot, Bool.add_eq_xor, Bool.xor_comm]

private theorem prefixBitSum_univ {n : ℕ} (f : Fin n → Bool) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n), f i) = ∑ i : Fin n, f i := by
  have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i
    simp
  rw [huniv]

private theorem updates_map_apply_of_mem {V : Type*} [DecidableEq V] {vs : List V}
    (hnd : vs.Nodup) (σ α : V → Bool) {v : V} (hv : v ∈ vs) :
    QBF.updates σ vs (vs.map α) v = α v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hm := congrArg (fun l => l[i]?) (QBF.map_updates hnd (σ := σ) (List.length_map α))
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi] at hm
  simp only [Option.map_some, Option.some.injEq] at hm
  exact hm

private theorem xorChain_clauses_eval_true {V : Type*} {n : ℕ} (τ : V → Bool)
    (t : Fin (n + 1) → V) (u : Fin n → V) (z : V) (f : Fin n → Bool)
    (ht : ∀ k : Fin (n + 1), τ (t k) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
        f i)
    (hu : ∀ i : Fin n, τ (u i) = f i)
    (hz : τ z = !(∑ i : Fin n, f i)) :
    Clause.eval τ [(t 0, false)] = true ∧
    (∀ i : Fin n, ∀ c ∈
      [ [(t i.castSucc, false), (u i, false), (t i.succ, false)],
        [(t i.castSucc, false), (u i, true), (t i.succ, true)],
        [(t i.castSucc, true), (u i, false), (t i.succ, true)],
        [(t i.castSucc, true), (u i, true), (t i.succ, false)] ],
      Clause.eval τ c = true) ∧
    Clause.eval τ [(t (Fin.last n), true), (z, true)] = true ∧
    Clause.eval τ [(t (Fin.last n), false), (z, false)] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht0 : τ (t 0) = false := by
      rw [ht 0]
      have hem : (Finset.univ.filter fun i : Fin n => i.val < ((0 : Fin (n + 1)) : ℕ)) = ∅ := by
        ext i; simp
      rw [hem]; rfl
    simp [Clause.eval, Literal.eval, ht0]
  · intro i c hc
    have hstep : τ (t i.succ) = (τ (t i.castSucc) ^^ τ (u i)) := by
      rw [ht i.succ, ht i.castSucc, hu i, Fin.val_succ, Fin.val_castSucc]
      exact prefixBitSum_succ f i.val i.isLt
    obtain ⟨h1, h2, h3, h4⟩ := clauses_of_xor_step hstep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp only [Clause.eval]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · have hlast : τ (t (Fin.last n)) = ∑ i : Fin n, f i := by
      rw [ht (Fin.last n), Fin.val_last]; exact prefixBitSum_univ f
    simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, hlast, hz]
    cases ∑ i : Fin n, f i <;> rfl
  · have hlast : τ (t (Fin.last n)) = ∑ i : Fin n, f i := by
      rw [ht (Fin.last n), Fin.val_last]; exact prefixBitSum_univ f
    simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, hlast, hz]
    cases ∑ i : Fin n, f i <;> rfl

private theorem qParityMatrix_eval_canonical (n : ℕ) (x : Fin n → Bool) :
    (qParityMatrix n).eval (fun v =>
      match v with
      | .x i => x i
      | .z => !(Cslib.parity n x)
      | .t k => Cslib.parityOn (Finset.univ.filter fun i : Fin n => i.val < k.val) x) = true := by
  let τ : QParityVar n → Bool := fun v =>
    match v with
    | .x i => x i
    | .z => !(Cslib.parity n x)
    | .t k => Cslib.parityOn (Finset.univ.filter fun i : Fin n => i.val < k.val) x
  obtain ⟨h0, hsteps, hlast1, hlast2⟩ := xorChain_clauses_eval_true τ QParityVar.t QParityVar.x
    QParityVar.z x (fun k => by simp only [τ, Cslib.parityOn_eq_sum]) (fun _ => rfl)
    (by simp only [τ, Cslib.parity, Cslib.parityOn_eq_sum])
  rw [CNF.eval_eq_true_iff]
  intro c hc
  simp only [qParityMatrix, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | ⟨i, -, hi⟩) | (rfl | rfl)
  · exact h0
  · exact hsteps i c (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hi)
  · exact hlast1
  · exact hlast2

private theorem qParityMatrix_eval_eq_true_iff_last (n : ℕ) (τ : QParityVar n → Bool) :
    (qParityMatrix n).eval τ = true →
    τ (QParityVar.t (Fin.last n)) = Cslib.parity n (fun i => τ (QParityVar.x i)) ∧
      τ (QParityVar.z) = !(Cslib.parity n (fun i => τ (QParityVar.x i))) := by
  intro heval
  rw [CNF.eval_eq_true_iff] at heval
  have ht0 : τ (QParityVar.t 0) = false := by
    have hmem : [(QParityVar.t 0, false)] ∈ qParityMatrix n := by
      simp [qParityMatrix]
    have hc := heval _ hmem
    simpa only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq] using hc
  have hstep : ∀ i : Fin n,
      τ (QParityVar.t i.succ) = (τ (QParityVar.t i.castSucc) ^^ τ (QParityVar.x i)) := by
    intro i
    have hmem : ∀ c ∈
        [ [(QParityVar.t i.castSucc, false), (QParityVar.x i, false), (QParityVar.t i.succ, false)],
          [(QParityVar.t i.castSucc, false), (QParityVar.x i, true), (QParityVar.t i.succ, true)],
          [(QParityVar.t i.castSucc, true), (QParityVar.x i, false), (QParityVar.t i.succ, true)],
          [(QParityVar.t i.castSucc, true), (QParityVar.x i, true), (QParityVar.t i.succ, false)] ],
        c ∈ qParityMatrix n := by
      intro c hc
      simp only [qParityMatrix, List.mem_append, List.mem_flatMap, List.mem_finRange]
      exact Or.inl (Or.inr ⟨i, trivial, hc⟩)
    apply xor_step_of_clauses
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem _ List.mem_cons_self)
    · simpa [Clause.eval, Literal.eval] using
        heval _ (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · simpa [Clause.eval, Literal.eval] using
        heval _ (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      τ (QParityVar.t ⟨k, Nat.lt_succ_of_le hk⟩) =
        Cslib.parityOn (Finset.univ.filter fun i : Fin n => i.val < k)
          (fun i => τ (QParityVar.x i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Cslib.parityOn_eq_sum]
      rw [prefixBitSum_zero]
      exact ht0
    | succ k ih =>
      intro hk
      have hk_lt : k < n := hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      have hsucc := hstep ⟨k, hk_lt⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hsucc
      rw [hsucc, ih', Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, prefixBitSum_succ]
  have hlast := hind n le_rfl
  have hlast_eq : τ (QParityVar.t (Fin.last n)) = Cslib.parity n (fun i => τ (QParityVar.x i)) := by
    simpa [Fin.last, Cslib.parityOn_eq_sum, Cslib.parity, prefixBitSum_univ] using hlast
  refine ⟨hlast_eq, ?_⟩
  have hz1 := heval _ (by simp [qParityMatrix] :
    [(QParityVar.t (Fin.last n), true), (QParityVar.z, true)] ∈ qParityMatrix n)
  have hz2 := heval _ (by simp [qParityMatrix] :
    [(QParityVar.t (Fin.last n), false), (QParityVar.z, false)] ∈ qParityMatrix n)
  simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq, hlast_eq] at hz1 hz2
  cases hp : Cslib.parity n (fun i => τ (QParityVar.x i)) <;>
    cases hz : τ QParityVar.z <;> simp_all

/-- `qParityPCNF n` evaluates to `false` for every `n`. -/
theorem qParityPCNF_eval_false (n : ℕ) : (qParityPCNF n).toQBF.eval (fun _ => false) = false := by
  let S : QParityVar n → (QParityVar n → Bool) → Bool := fun v σ =>
    if v = .z then Cslib.parity n (fun i => σ (.x i)) else false
  refine PCNF.eval_toQBF_eq_false_of_winningStrategy (qParityPCNF_wellFormed n).1 S ?_
  intro α
  by_contra hnt
  have hmat := Bool.eq_true_of_not_eq_false hnt
  let xs := List.ofFn (QParityVar.x (n := n))
  let ts := List.ofFn (QParityVar.t (n := n))
  let σ₁ := QBF.updates (fun _ => false) xs (xs.map α)
  let σ₂ := QBF.updates σ₁ [.z] ([.z].map fun u => S u σ₁)
  let τ := PCNF.evalPrefStrategy (qParityPCNF n).pref S α (fun _ => false)
  have hτ_def : τ = QBF.updates σ₂ ts (ts.map α) := rfl
  have hxs_nd : xs.Nodup := List.nodup_ofFn_ofInjective fun _ _ h => by injection h
  have hx_eq : ∀ i : Fin n, τ (.x i) = α (.x i) := fun i => by
    have hx_not_ts : QParityVar.x i ∉ ts := by simp [ts, List.mem_ofFn]
    have hx_not_z : QParityVar.x i ∉ [.z] := by simp
    rw [hτ_def, QBF.updates_of_notMem hx_not_ts]
    dsimp only [σ₂]
    rw [QBF.updates_of_notMem hx_not_z]
    exact updates_map_apply_of_mem hxs_nd (fun _ => false) α (by simp [xs, List.mem_ofFn])
  have hσ₁_eq : ∀ i : Fin n, σ₁ (.x i) = α (.x i) := fun i =>
    updates_map_apply_of_mem hxs_nd (fun _ => false) α (by simp [xs, List.mem_ofFn])
  have hz_eq : τ .z = Cslib.parity n (fun i => τ (.x i)) := by
    have hz_not_ts : QParityVar.z ∉ ts := by simp [ts, List.mem_ofFn]
    rw [hτ_def, QBF.updates_of_notMem hz_not_ts, ← hτ_def]
    have hz_σ₂ : σ₂ .z = S .z σ₁ :=
      updates_map_apply_of_mem (List.nodup_singleton _) σ₁ (fun u => S u σ₁) List.mem_cons_self
    rw [hz_σ₂]
    simp only [S, ↓reduceIte]
    congr 1
    funext i
    rw [hσ₁_eq i, ← hx_eq i]
  have ⟨_, hne⟩ := qParityMatrix_eval_eq_true_iff_last n τ hmat
  rw [hz_eq] at hne
  cases hp : Cslib.parity n (fun i => τ (.x i)) <;> simp [hp] at hne

private def rhoFree {n : ℕ} (ρ : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = 0

private def rhoFixed {n : ℕ} (ρ : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i ≠ 0

private def clauseXVars {n : ℕ} (c : Clause (QParityVar n)) : Finset (Fin n) :=
  (c.filterMap fun l => match l.1 with | .x i => some i | _ => none).toFinset

private def clauseKilledByRho {n : ℕ} (ρ : Fin n → Fin 3) (c : Clause (QParityVar n)) : Bool :=
  c.any fun l =>
    match l.1 with
    | .x i => ρ i == (if l.2 then 2 else 1)
    | _ => false

private theorem clauseKilledByRho_eq_true_iff {n : ℕ} (ρ : Fin n → Fin 3)
    (c : Clause (QParityVar n)) :
    clauseKilledByRho ρ c = true ↔
      ∃ (i : Fin n) (b : Bool), (QParityVar.x i, b) ∈ c ∧ ρ i = (if b then 2 else 1) := by
  simp only [clauseKilledByRho, List.any_eq_true]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hval⟩
    cases v with
    | x i => exact ⟨i, b, hmem, beq_iff_eq.1 hval⟩
    | z => simp at hval
    | t _ => simp at hval
  · rintro ⟨i, b, hmem, hval⟩
    exact ⟨(QParityVar.x i, b), hmem, beq_iff_eq.2 hval⟩

private def extendsRho {n : ℕ} (ρ : Fin n → Fin 3) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, (ρ i = 1 → x i = false) ∧ (ρ i = 2 → x i = true)

private theorem card_filter_eq_zero_coord {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i = 0).card = 3 ^ (n - 1) := by
  have heq : (Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i = 0).card =
      Fintype.card {ρ : Fin n → Fin 3 // ρ i = 0} := by
    rw [Fintype.card_subtype]
  let e : {ρ : Fin n → Fin 3 // ρ i = 0} ≃ ({j : Fin n // j ≠ i} → Fin 3) :=
    { toFun := fun ⟨ρ, _⟩ j => ρ j.val
      invFun := fun g => ⟨fun j => if h : j = i then 0 else g ⟨j, h⟩, by simp⟩
      left_inv := fun ⟨ρ, hρ⟩ => by
        ext j
        by_cases h : j = i
        · subst h; simp [hρ]
        · simp [h]
      right_inv := fun g => by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [heq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    have hsum := Fintype.card_subtype_compl (fun j : Fin n => j = i)
    have huniq : Fintype.card {j : Fin n // j = i} = 1 := Fintype.card_unique
    rw [Fintype.card_fin, huniq] at hsum
    exact hsum
  rw [hsub]

private theorem card_filter_ne_zero_coord {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i ≠ 0).card = 2 * 3 ^ (n - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (p := fun ρ => ρ i = 0)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_filter_eq_zero_coord i] at hpart
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hne : (Finset.univ.filter fun ρ : Fin n → Fin 3 => ¬ ρ i = 0) =
      Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i ≠ 0 := by
    ext ρ
    simp
  rw [hne] at hpart
  omega

private theorem three_mul_sum_rhoFixed (n : ℕ) (hn : 1 ≤ n) :
    3 * ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card = 2 * n * 3 ^ n := by
  have hsum : ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card = n * (2 * 3 ^ (n - 1)) := by
    calc ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card
        = ∑ ρ : Fin n → Fin 3, ∑ i : Fin n, if ρ i ≠ 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp [rhoFixed, Finset.card_filter]
      _ = ∑ i : Fin n, ∑ ρ : Fin n → Fin 3, if ρ i ≠ 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (Finset.univ.filter fun ρ : Fin n → Fin 3 => ρ i ≠ 0).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.card_filter]
      _ = ∑ _i : Fin n, 2 * 3 ^ (n - 1) := by
          refine Finset.sum_congr rfl fun i _ => card_filter_ne_zero_coord hn i
      _ = n * (2 * 3 ^ (n - 1)) := by simp
  rw [hsum]
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  calc 3 * (n * (2 * 3 ^ (n - 1))) = 2 * n * (3 * 3 ^ (n - 1)) := by ring
    _ = 2 * n * 3 ^ n := by rw [hpow]

private theorem rhoFree_add_rhoFixed {n : ℕ} (ρ : Fin n → Fin 3) :
    (rhoFree ρ).card + (rhoFixed ρ).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => ρ i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private theorem card_goodFree_bound {n : ℕ} (hn : 8 ≤ n) :
    3 ^ n ≤ 9 * (Finset.univ.filter fun ρ : Fin n → Fin 3 =>
      2 * (n / 8) < (rhoFree ρ).card).card := by
  let r := 2 * (n / 8)
  let goodFree := Finset.univ.filter fun ρ : Fin n → Fin 3 => r < (rhoFree ρ).card
  let badFree := Finset.univ \ goodFree
  have hsum_bad : (n - r) * badFree.card ≤ ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card := by
    have h1 : (n - r) * badFree.card = ∑ _ρ ∈ badFree, (n - r) := by
      simp [Nat.mul_comm]
    have h2 : ∑ _ρ ∈ badFree, (n - r) ≤ ∑ ρ ∈ badFree, (rhoFixed ρ).card := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      simp only [badFree, Finset.mem_sdiff, Finset.mem_univ, true_and, goodFree,
        Finset.mem_filter, not_lt] at hρ
      have htot := rhoFree_add_rhoFixed ρ
      omega
    have h3 : ∑ ρ ∈ badFree, (rhoFixed ρ).card ≤ ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact (le_of_eq h1).trans (h2.trans h3)
  have hbad_card : badFree.card = 3 ^ n - goodFree.card := by
    have hsub : goodFree ⊆ (Finset.univ : Finset (Fin n → Fin 3)) := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr_le : 4 * r ≤ n := by omega
  have hmark : 9 * n * badFree.card ≤ 8 * n * 3 ^ n := by
    have h3s := three_mul_sum_rhoFixed n (by omega)
    have h12 : 12 * (n - r) * badFree.card ≤ 8 * n * 3 ^ n := by
      calc 12 * (n - r) * badFree.card
          = 4 * (3 * ((n - r) * badFree.card)) := by ring
        _ ≤ 4 * (3 * ∑ ρ : Fin n → Fin 3, (rhoFixed ρ).card) := by
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 3 hsum_bad)
        _ = 8 * n * 3 ^ n := by rw [h3s]; ring
    have h9le12 : 9 * n ≤ 12 * (n - r) := by omega
    exact (Nat.mul_le_mul_right badFree.card h9le12).trans h12
  have h9bad : 9 * badFree.card ≤ 8 * 3 ^ n := by
    have hrew : 9 * badFree.card * n ≤ 8 * 3 ^ n * n := by nlinarith
    exact Nat.le_of_mul_le_mul_right hrew (by omega)
  rw [hbad_card] at h9bad
  have hgood_le : goodFree.card ≤ 3 ^ n := by
    have hsub : goodFree ⊆ (Finset.univ : Finset (Fin n → Fin 3)) := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hc
  have hmul9 : 9 * (3 ^ n - goodFree.card) = 9 * 3 ^ n - 9 * goodFree.card :=
    Nat.mul_sub_left_distrib 9 _ _
  rw [hmul9] at h9bad
  have h9le : 9 * goodFree.card ≤ 9 * 3 ^ n := Nat.mul_le_mul_left 9 hgood_le
  have hgoal : 3 ^ n ≤ 9 * goodFree.card := by omega
  exact hgoal

private theorem card_fin3_ne (a : Fin 3) : Fintype.card {v : Fin 3 // v ≠ a} = 2 := by
  fin_cases a <;> decide

private theorem card_not_killed_le {n r : ℕ} (c : Clause (QParityVar n))
    (hc : r ≤ (clauseXVars c).card) :
    (Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ c = false).card ≤
      2 ^ r * 3 ^ (n - r) := by
  classical
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hc
  let forbid : Fin n → Fin 3 := fun i =>
    if h : ∃ b : Bool, (QParityVar.x i, b) ∈ c then
      if Classical.choose h then 2 else 1
    else 0
  have hsub : (Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ c = false) ⊆
      (Finset.univ.filter fun ρ : Fin n → Fin 3 => ∀ i ∈ S, ρ i ≠ forbid i) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro i hiS heq
    have hi_c : i ∈ clauseXVars c := hS_sub hiS
    simp only [clauseXVars, List.mem_toFinset, List.mem_filterMap] at hi_c
    rcases hi_c with ⟨⟨v, b⟩, hmem, hsome⟩
    cases v with
    | x i' =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      have hex : ∃ b' : Bool, (QParityVar.x i', b') ∈ c := ⟨b, hmem⟩
      have hch := Classical.choose_spec hex
      have hforb : forbid i' = if Classical.choose hex then 2 else 1 := by
        dsimp only [forbid]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
      rw [hforb] at heq
      have hkt := (clauseKilledByRho_eq_true_iff ρ c).2 ⟨i', Classical.choose hex, hch, heq⟩
      rw [hkt] at hρ
      exact Bool.noConfusion hρ
    | z => simp at hsome
    | t _ => simp at hsome
  have hle := Finset.card_le_card hsub
  let e : {ρ : Fin n → Fin 3 // ∀ i ∈ S, ρ i ≠ forbid i} ≃
      ((i : S) → {v : Fin 3 // v ≠ forbid i.val}) × ((j : {j : Fin n // j ∉ S}) → Fin 3) :=
    { toFun := fun ⟨ρ, hρ⟩ =>
        (fun i => ⟨ρ i.val, hρ i.val i.property⟩, fun j => ρ j.val)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).val else g ⟨i, hi⟩,
          fun i hi => by
            simp only [hi, ↓reduceDIte]
            exact (f ⟨i, hi⟩).property⟩
      left_inv := fun ⟨ρ, _⟩ => by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f, g⟩ => by
        ext i
        · simp [i.property]
        · simp [i.property] }
  have hcard_eq : (Finset.univ.filter fun ρ : Fin n → Fin 3 => ∀ i ∈ S, ρ i ≠ forbid i).card =
      2 ^ r * 3 ^ (n - r) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
    have hprod1 : (∏ i : S, Fintype.card {v : Fin 3 // v ≠ forbid i.val}) = 2 ^ r := by
      simp only [card_fin3_ne, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS_card]
    have hcard_compl : Fintype.card {j : Fin n // j ∉ S} = n - r := by
      have h := Fintype.card_subtype_compl (fun j : Fin n => j ∈ S)
      rw [Fintype.card_fin, Fintype.card_coe, hS_card] at h
      exact h
    rw [hprod1, hcard_compl]
  exact hle.trans (le_of_eq hcard_eq)

private theorem extendsRho_update_free {n : ℕ} {ρ : Fin n → Fin 3} {x : Fin n → Bool}
    {j : Fin n} (hx : extendsRho ρ x) (hj : j ∈ rhoFree ρ) :
    extendsRho ρ (Function.update x j (!x j)) := fun i => by
  by_cases hij : i = j
  · subst hij
    simp only [rhoFree, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · simpa [hij] using hx i

/-- No `ClauseDecisionList` over `QParityVar.x` whose rules are each either shorter than
`|(rhoFree ρ)|` or killed by `ρ` can compute `parity n` on all extensions of a restriction `ρ`
with at least one free coordinate. -/
private theorem clauseDL_ne_parity_of_rho {n : ℕ} (ρ : Fin n → Fin 3)
    (hfree : 0 < (rhoFree ρ).card) :
    ∀ (rs : List (Clause (QParityVar n) × Bool)) (d₀ : Bool),
      (∀ rule ∈ rs,
        (clauseXVars rule.1).card < (rhoFree ρ).card ∨ clauseKilledByRho ρ rule.1 = true) →
      (∀ rule ∈ rs, ∀ l ∈ rule.1, ∃ i : Fin n, l.1 = QParityVar.x i) →
      (∀ x : Fin n → Bool, extendsRho ρ x →
        evalClauseDL ⟨rs, d₀⟩ (fun v => match v with | .x i => x i | _ => false) =
          Cslib.parity n x) →
      False
  | [], d₀, _, _, heq => by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hfree
    let x₀ : Fin n → Bool := fun i => decide (ρ i = 2)
    have hx₀ : extendsRho ρ x₀ := fun i =>
      ⟨fun h1 => by simp [x₀, h1], fun h2 => by simp [x₀, h2]⟩
    have h0 := heq x₀ hx₀
    have h1 := heq (Function.update x₀ j (!x₀ j)) (extendsRho_update_free hx₀ hj)
    simp only [evalClauseDL, List.foldr_nil] at h0 h1
    have hpar := Cslib.parity_update_not x₀ j
    rw [← h0, ← h1] at hpar
    cases d₀ <;> simp at hpar
  | rule :: rest, d₀, hprops, hxvars, heq => by
    have hdead : ∀ x : Fin n → Bool, extendsRho ρ x →
        rule.1.eval (fun v => match v with | .x i => x i | _ => false) = true := fun x hx =>
      by_contra fun hnf => by
        have hfalse := Bool.eq_false_of_not_eq_true hnf
        rcases hprops rule List.mem_cons_self with hlt_v | hkill
        · have hsdiff : (rhoFree ρ \ clauseXVars rule.1).Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            have := Finset.card_le_card hem
            omega
          obtain ⟨j, hj⟩ := hsdiff
          obtain ⟨hj_free, hj_not_in⟩ := Finset.mem_sdiff.1 hj
          let x' : Fin n → Bool := Function.update x j (!x j)
          have heval_x' :
              rule.1.eval (fun v => match v with | .x i => x' i | _ => false) = false :=
            Bool.eq_false_iff.2 fun htrue => by
              obtain ⟨l, hl_mem, hl_eval⟩ := List.any_eq_true.1 htrue
              obtain ⟨i, hi⟩ := hxvars rule List.mem_cons_self l hl_mem
              have hij : i ≠ j := fun h => hj_not_in (by
                subst h
                simp only [clauseXVars, List.mem_toFinset, List.mem_filterMap]
                exact ⟨l, hl_mem, by simp [hi]⟩)
              have hl_eq : Literal.eval (fun v => match v with | .x i => x' i | _ => false) l =
                  Literal.eval (fun v => match v with | .x i => x i | _ => false) l := by
                rcases l with ⟨lv, lb⟩; dsimp only at hi; subst hi; simp [Literal.eval, x', hij]
              have hrule_t :
                  rule.1.eval (fun v => match v with | .x i => x i | _ => false) = true :=
                List.any_eq_true.2 ⟨l, hl_mem, hl_eq ▸ hl_eval⟩
              rw [hrule_t] at hfalse
              exact Bool.noConfusion hfalse
          have h0 := heq x hx
          have h1 := heq x' (extendsRho_update_free hx hj_free)
          simp only [evalClauseDL, List.foldr_cons, hfalse, heval_x', ↓reduceIte] at h0 h1
          have hpar := Cslib.parity_update_not x j
          rw [← h0, ← h1] at hpar
          cases rule.2 <;> simp at hpar
        · obtain ⟨i, b, hmem, hρi⟩ := (clauseKilledByRho_eq_true_iff ρ rule.1).1 hkill
          have hxb : x i = b := by
            cases b
            · exact (hx i).1 (by simpa using hρi)
            · exact (hx i).2 (by simpa using hρi)
          have htrue : rule.1.eval (fun v => match v with | .x i => x i | _ => false) = true :=
            List.any_eq_true.2 ⟨(QParityVar.x i, b), hmem, by simp [Literal.eval, hxb]⟩
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
    exact clauseDL_ne_parity_of_rho ρ hfree rest d₀
      (fun r' hr' => hprops r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hxvars r' (List.mem_cons_of_mem _ hr'))
      fun x hx => by simpa [evalClauseDL, List.foldr_cons, hdead x hx] using heq x hx

/-- **Exponential `QU-Resolution` lower bound on `QParity_n`** ([BeyersdorffChewJanota2019]):
every `QU-Resolution` refutation of `qParityPCNF n` has size at least `2 ^ (n / 8) / 9`
(written division-free as `2 ^ (n / 8) ≤ 9 * s`). -/
theorem qParity_quRes_lowerBound (n s : ℕ) (h : (qParityPCNF n).RefutableInSize true s) :
    2 ^ (n / 8) ≤ 9 * s := by
  classical
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  by_cases hn8 : n < 8
  · have hls_pos : 1 ≤ ls.length := List.length_pos_of_mem hnil
    rw [Nat.div_eq_of_lt hn8, pow_zero]
    omega
  have hn : 8 ≤ n := Nat.le_of_not_lt hn8
  by_contra hlt
  have hlt' : 9 * s < 2 ^ (n / 8) := Nat.lt_of_not_le hlt
  obtain ⟨dl, hdl_len, hdl_vars, hdl_eval⟩ :=
    strategyExtraction_quRes_clauseDL (Φ := qParityPCNF n)
      (xs := List.ofFn QParityVar.x) (ts := List.ofFn QParityVar.t) (z := .z)
      rfl (qParityPCNF_wellFormed n) hpf hnil
  have hdl_x : ∀ r ∈ dl.rules, ∀ l ∈ r.1, ∃ i : Fin n, l.1 = QParityVar.x i := fun r hr l hl => by
    simpa [List.mem_ofFn, eq_comm] using hdl_vars r hr l hl
  have hdl_parity : ∀ x : Fin n → Bool,
      evalClauseDL dl (fun v => match v with | .x i => x i | _ => false) = Cslib.parity n x := by
    intro x
    let τ : QParityVar n → Bool := fun v =>
      match v with
      | .x i => x i
      | .z => !(Cslib.parity n x)
      | .t k => Cslib.parityOn (Finset.univ.filter fun i : Fin n => i.val < k.val) x
    have hne := hdl_eval (fun v => match v with | .x i => x i | _ => false) τ
      (fun v hv => by rcases List.mem_ofFn.1 hv with ⟨i, rfl⟩; rfl)
      (qParityMatrix_eval_canonical n x)
    change evalClauseDL dl (fun v => match v with | .x i => x i | _ => false) ≠
      !(Cslib.parity n x) at hne
    cases he : evalClauseDL dl (fun v => match v with | .x i => x i | _ => false) <;>
      cases hp : Cslib.parity n x <;> simp_all
  let k := n / 8
  let r := 2 * k
  let badUnion : List (Clause (QParityVar n) × Bool) → Finset (Fin n → Fin 3) := fun rules =>
    Finset.univ.filter fun ρ =>
      ∃ rule ∈ rules, r ≤ (clauseXVars rule.1).card ∧ clauseKilledByRho ρ rule.1 = false
  have hbad_card : ∀ rules : List (Clause (QParityVar n) × Bool),
      (badUnion rules).card ≤ rules.length * (2 ^ r * 3 ^ (n - r)) := by
    intro rules
    induction rules with
    | nil => simp [badUnion]
    | cons rule rest ih =>
      have hsub : badUnion (rule :: rest) ⊆
          (if r ≤ (clauseXVars rule.1).card then
            Finset.univ.filter (fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ rule.1 = false)
           else ∅) ∪ badUnion rest := fun ρ hρ => by
        simp only [badUnion, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hρ
        rcases hρ with ⟨r', rfl | hr', hc', hnk⟩
        · simp [hc', hnk]
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, r', hr', hc', hnk⟩)
      have hle_u := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hhead : (if r ≤ (clauseXVars rule.1).card then
            (Finset.univ.filter fun ρ : Fin n → Fin 3 => clauseKilledByRho ρ rule.1 = false)
           else ∅).card ≤ 2 ^ r * 3 ^ (n - r) := by
        split_ifs with hr
        · exact card_not_killed_le rule.1 hr
        · simp
      rw [List.length_cons, Nat.succ_mul]
      omega
  let goodFree := Finset.univ.filter fun ρ : Fin n → Fin 3 => r < (rhoFree ρ).card
  have h9bad : 9 * (badUnion dl.rules).card < 9 * goodFree.card := by
    have hr_le : r ≤ n := by omega
    have hpow2 : 2 ^ k * (2 ^ r * 3 ^ (n - r)) = 8 ^ k * 3 ^ (n - r) := by
      rw [show r = 2 * k from rfl, pow_mul, show (2 ^ 2 : ℕ) = 4 from rfl, ← Nat.mul_assoc,
        ← Nat.mul_pow]
    have hpow9 : 9 ^ k * 3 ^ (n - r) = 3 ^ n := by
      rw [show 9 ^ k = 3 ^ r from by rw [show r = 2 * k from rfl, pow_mul]; rfl, ← pow_add,
        Nat.add_sub_of_le hr_le]
    calc 9 * (badUnion dl.rules).card
        ≤ (9 * dl.rules.length) * (2 ^ r * 3 ^ (n - r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 9 (hbad_card dl.rules)
      _ ≤ (9 * s) * (2 ^ r * 3 ^ (n - r)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (hdl_len.trans hlen))
      _ < 2 ^ k * (2 ^ r * 3 ^ (n - r)) := Nat.mul_lt_mul_of_pos_right hlt' (by positivity)
      _ = 8 ^ k * 3 ^ (n - r) := hpow2
      _ ≤ 9 ^ k * 3 ^ (n - r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
      _ = 3 ^ n := hpow9
      _ ≤ 9 * goodFree.card := card_goodFree_bound hn
  have hsdiff_ne : (goodFree \ badUnion dl.rules).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    have := Finset.card_le_card hem
    have := Nat.lt_of_mul_lt_mul_left h9bad
    omega
  obtain ⟨ρ, hρ⟩ := hsdiff_ne
  obtain ⟨hρ_good, hρ_not_bad⟩ := Finset.mem_sdiff.1 hρ
  simp only [goodFree, badUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and] at hρ_good hρ_not_bad
  exact clauseDL_ne_parity_of_rho ρ (by omega) dl.rules dl.default
    (fun rule hrule => if hrc : r ≤ (clauseXVars rule.1).card then
      Or.inr (Bool.eq_true_of_not_eq_false (hρ_not_bad rule hrule hrc)) else Or.inl (by omega))
    hdl_x (fun x _ => hdl_parity x)

end QParity

section QDotProduct

/-- Variables of `QDotProduct_n`: input vectors `x, y`, universal bit `z`, AND-gate wires `a`, and
running XOR-prefix wires `p`. -/
inductive QDotVar (n : ℕ) : Type
  | x (i : Fin n)
  | y (i : Fin n)
  | z
  | a (i : Fin n)
  | p (i : Fin (n + 1))
  deriving DecidableEq

/-- Tseitin clauses encoding `a i = (x i && y i)`, `p 0 = false`, `p (i + 1) = p i ^^ a i`,
and `p n ≠ z`. -/
@[expose] def qDotProductMatrix (n : ℕ) : CNF (QDotVar n) :=
  [[(QDotVar.p 0, false)]] ++
    ((List.finRange n).flatMap fun i =>
      [ [(QDotVar.x i, false), (QDotVar.y i, false), (QDotVar.a i, true)],
        [(QDotVar.x i, true), (QDotVar.a i, false)],
        [(QDotVar.y i, true), (QDotVar.a i, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, false), (QDotVar.p i.succ, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, true), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, false), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, true), (QDotVar.p i.succ, false)] ]) ++
    [ [(QDotVar.p (Fin.last n), true), (QDotVar.z, true)],
      [(QDotVar.p (Fin.last n), false), (QDotVar.z, false)] ]

/-- `QDotProduct_n`: `∃ x₁..xₙ y₁..yₙ ∀ z ∃ a₁..aₙ p₀..pₙ` asserting `z ≠ x ⬝ᵥ y`. False for every
`n`, yet requires `QU-Resolution` size `2 ^ (n / 2) - 1`. -/
@[expose] def qDotProductPCNF (n : ℕ) : PCNF (QDotVar n) where
  pref := [(true, List.ofFn QDotVar.x ++ List.ofFn QDotVar.y), (false, [.z]),
    (true, List.ofFn QDotVar.a ++ List.ofFn QDotVar.p)]
  matrix := qDotProductMatrix n

/-- `qDotProductPCNF n` is well-formed for every `n`. -/
theorem qDotProductPCNF_wellFormed (n : ℕ) : (qDotProductPCNF n).WellFormed := by
  constructor
  · change (PCNF.prefVarsList [(true, List.ofFn QDotVar.x ++ List.ofFn QDotVar.y),
      (false, [.z]), (true, List.ofFn QDotVar.a ++ List.ofFn QDotVar.p)]).Nodup
    simp only [PCNF.prefVarsList, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    have hxnd : (List.ofFn (QDotVar.x (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    have hynd : (List.ofFn (QDotVar.y (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    have hand : (List.ofFn (QDotVar.a (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    have hpnd : (List.ofFn (QDotVar.p (n := n))).Nodup :=
      List.nodup_ofFn_ofInjective fun _ _ h => by injection h
    have hxy : (List.ofFn (QDotVar.x (n := n)) ++ List.ofFn QDotVar.y).Nodup := by
      refine List.Nodup.append hxnd hynd fun v hv1 hv2 => ?_
      simp only [List.mem_ofFn] at hv1 hv2
      rcases hv1 with ⟨i, rfl⟩
      rcases hv2 with ⟨j, hj⟩
      cases hj
    have hap : (List.ofFn (QDotVar.a (n := n)) ++ List.ofFn QDotVar.p).Nodup := by
      refine List.Nodup.append hand hpnd fun v hv1 hv2 => ?_
      simp only [List.mem_ofFn] at hv1 hv2
      rcases hv1 with ⟨i, rfl⟩
      rcases hv2 with ⟨j, hj⟩
      cases hj
    refine List.Nodup.append hxy (List.Nodup.cons ?_ hap) ?_
    · simp [List.mem_ofFn]
    · intro v hv1 hv2
      simp only [List.mem_append, List.mem_ofFn] at hv1
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        List.mem_ofFn] at hv2
      rcases hv1 with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rcases hv2 with h | ⟨j, h⟩ | ⟨j, h⟩ <;> cases h
      · rcases hv2 with h | ⟨j, h⟩ | ⟨j, h⟩ <;> cases h
  · intro v _
    change v ∈ PCNF.prefVarsList [(true, List.ofFn QDotVar.x ++ List.ofFn QDotVar.y),
      (false, [.z]), (true, List.ofFn QDotVar.a ++ List.ofFn QDotVar.p)]
    simp only [PCNF.prefVarsList, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_ofFn]
    cases v with
    | x i => exact Or.inl (Or.inl ⟨i, rfl⟩)
    | y i => exact Or.inl (Or.inr ⟨i, rfl⟩)
    | z => exact Or.inr (Or.inl rfl)
    | a i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    | p j => exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

private theorem dotProduct_eq_sum_and {n : ℕ} (x y : Fin n → Bool) :
    x ⬝ᵥ y = ∑ i : Fin n, (x i && y i) := rfl

private theorem qDotProductMatrix_eval_canonical (n : ℕ) (x y : Fin n → Bool) :
    (qDotProductMatrix n).eval (fun v =>
      match v with
      | .x i => x i
      | .y i => y i
      | .z => !(x ⬝ᵥ y)
      | .a i => x i && y i
      | .p k => ∑ j ∈ Finset.univ.filter fun i : Fin n => i.val < k.val, (x j && y j)) = true := by
  let τ : QDotVar n → Bool := fun v =>
    match v with
    | .x i => x i
    | .y i => y i
    | .z => !(x ⬝ᵥ y)
    | .a i => x i && y i
    | .p k => ∑ j ∈ Finset.univ.filter fun i : Fin n => i.val < k.val, (x j && y j)
  obtain ⟨h0, hsteps, hlast1, hlast2⟩ := xorChain_clauses_eval_true τ QDotVar.p QDotVar.a
    QDotVar.z (fun i => x i && y i) (fun _ => rfl) (fun _ => rfl) rfl
  rw [CNF.eval_eq_true_iff]
  intro c hc
  simp only [qDotProductMatrix, List.mem_append, List.mem_flatMap,
    List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | ⟨i, -, hi⟩) | (rfl | rfl)
  · exact h0
  · rcases hi with rfl | rfl | rfl | hi
    · dsimp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, τ]
      cases x i <;> cases y i <;> rfl
    · dsimp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, τ]
      cases x i <;> cases y i <;> rfl
    · dsimp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, τ]
      cases x i <;> cases y i <;> rfl
    · exact hsteps i c (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hi)
  · exact hlast1
  · exact hlast2

private theorem qDotProductMatrix_eval_eq_true_iff_last (n : ℕ) (τ : QDotVar n → Bool) :
    (qDotProductMatrix n).eval τ = true →
    τ (QDotVar.p (Fin.last n)) = ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) ∧
      τ (QDotVar.z) = !((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) := by
  intro heval
  rw [CNF.eval_eq_true_iff] at heval
  have hp0 : τ (QDotVar.p 0) = false := by
    have hc := heval _ (by simp [qDotProductMatrix] : [(QDotVar.p 0, false)] ∈ qDotProductMatrix n)
    simpa only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq] using hc
  have hmem_i : ∀ (i : Fin n), ∀ c ∈
      [ [(QDotVar.x i, false), (QDotVar.y i, false), (QDotVar.a i, true)],
        [(QDotVar.x i, true), (QDotVar.a i, false)],
        [(QDotVar.y i, true), (QDotVar.a i, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, false), (QDotVar.p i.succ, false)],
        [(QDotVar.p i.castSucc, false), (QDotVar.a i, true), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, false), (QDotVar.p i.succ, true)],
        [(QDotVar.p i.castSucc, true), (QDotVar.a i, true), (QDotVar.p i.succ, false)] ],
      c ∈ qDotProductMatrix n := by
    intro i c hc
    simp only [qDotProductMatrix, List.mem_append, List.mem_flatMap, List.mem_finRange]
    exact Or.inl (Or.inr ⟨i, trivial, hc⟩)
  have ha_eq : ∀ i : Fin n, τ (QDotVar.a i) = (τ (QDotVar.x i) && τ (QDotVar.y i)) := by
    intro i
    have ha1 := heval _ (hmem_i i _ List.mem_cons_self)
    have ha2 := heval _ (hmem_i i _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have ha3 := heval _ (hmem_i i _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at ha1 ha2 ha3
    cases hxi : τ (.x i) <;> cases hyi : τ (.y i) <;> cases hai : τ (.a i) <;> simp_all
  have hstep : ∀ i : Fin n,
      τ (QDotVar.p i.succ) = (τ (QDotVar.p i.castSucc) ^^ (τ (.x i) && τ (.y i))) := by
    intro i
    rw [← ha_eq i]
    apply xor_step_of_clauses
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem_i i _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem_i i _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem_i i _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · simpa [Clause.eval, Literal.eval] using heval _ (hmem_i i _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      τ (QDotVar.p ⟨k, Nat.lt_succ_of_le hk⟩) =
        ∑ j ∈ Finset.univ.filter fun i : Fin n => i.val < k, (τ (.x j) && τ (.y j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [prefixBitSum_zero]
      exact hp0
    | succ k ih =>
      intro hk
      have hk_lt : k < n := hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      have hsucc := hstep ⟨k, hk_lt⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hsucc
      rw [hsucc, ih', prefixBitSum_succ]
  have hlast_eq : τ (QDotVar.p (Fin.last n)) = ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) := by
    simpa [Fin.last, dotProduct_eq_sum_and, prefixBitSum_univ] using hind n le_rfl
  refine ⟨hlast_eq, ?_⟩
  have hz1 := heval _ (by simp [qDotProductMatrix] :
    [(QDotVar.p (Fin.last n), true), (QDotVar.z, true)] ∈ qDotProductMatrix n)
  have hz2 := heval _ (by simp [qDotProductMatrix] :
    [(QDotVar.p (Fin.last n), false), (QDotVar.z, false)] ∈ qDotProductMatrix n)
  simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq, hlast_eq] at hz1 hz2
  cases hd : ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) <;>
    cases hz : τ QDotVar.z <;> simp_all

/-- `qDotProductPCNF n` evaluates to `false` for every `n`. -/
theorem qDotProductPCNF_eval_false (n : ℕ) :
    (qDotProductPCNF n).toQBF.eval (fun _ => false) = false := by
  let S : QDotVar n → (QDotVar n → Bool) → Bool := fun v σ =>
    if v = .z then (fun i => σ (.x i)) ⬝ᵥ (fun i => σ (.y i)) else false
  refine PCNF.eval_toQBF_eq_false_of_winningStrategy (qDotProductPCNF_wellFormed n).1 S ?_
  intro α
  by_contra hnt
  have hmat := Bool.eq_true_of_not_eq_false hnt
  let xs := List.ofFn (QDotVar.x (n := n)) ++ List.ofFn (QDotVar.y (n := n))
  let ts := List.ofFn (QDotVar.a (n := n)) ++ List.ofFn (QDotVar.p (n := n))
  let σ₁ := QBF.updates (fun _ => false) xs (xs.map α)
  let σ₂ := QBF.updates σ₁ [.z] ([.z].map fun u => S u σ₁)
  let τ := PCNF.evalPrefStrategy (qDotProductPCNF n).pref S α (fun _ => false)
  have hτ_def : τ = QBF.updates σ₂ ts (ts.map α) := rfl
  have hxs_nd : xs.Nodup := by
    have hxnd := List.nodup_ofFn_ofInjective (f := QDotVar.x (n := n)) fun _ _ h => by injection h
    have hynd := List.nodup_ofFn_ofInjective (f := QDotVar.y (n := n)) fun _ _ h => by injection h
    refine List.Nodup.append hxnd hynd fun v hv1 hv2 => ?_
    simp only [List.mem_ofFn] at hv1 hv2
    rcases hv1 with ⟨i, rfl⟩
    rcases hv2 with ⟨j, hj⟩
    cases hj
  have hσ₁_x : ∀ i : Fin n, σ₁ (.x i) = α (.x i) := fun i =>
    updates_map_apply_of_mem hxs_nd (fun _ => false) α (by simp [xs, List.mem_ofFn])
  have hσ₁_y : ∀ i : Fin n, σ₁ (.y i) = α (.y i) := fun i =>
    updates_map_apply_of_mem hxs_nd (fun _ => false) α (by simp [xs, List.mem_ofFn])
  have hx_eq : ∀ i : Fin n, τ (.x i) = α (.x i) := fun i => by
    have hnot_ts : QDotVar.x i ∉ ts := by simp [ts, List.mem_ofFn]
    have hnot_z : QDotVar.x i ∉ [.z] := by simp
    rw [hτ_def, QBF.updates_of_notMem hnot_ts]
    dsimp only [σ₂]
    rw [QBF.updates_of_notMem hnot_z]
    exact hσ₁_x i
  have hy_eq : ∀ i : Fin n, τ (.y i) = α (.y i) := fun i => by
    have hnot_ts : QDotVar.y i ∉ ts := by simp [ts, List.mem_ofFn]
    have hnot_z : QDotVar.y i ∉ [.z] := by simp
    rw [hτ_def, QBF.updates_of_notMem hnot_ts]
    dsimp only [σ₂]
    rw [QBF.updates_of_notMem hnot_z]
    exact hσ₁_y i
  have hz_eq : τ .z = ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) := by
    have hz_not_ts : QDotVar.z ∉ ts := by simp [ts, List.mem_ofFn]
    rw [hτ_def, QBF.updates_of_notMem hz_not_ts, ← hτ_def]
    have hz_σ₂ : σ₂ .z = S .z σ₁ :=
      updates_map_apply_of_mem (List.nodup_singleton _) σ₁ (fun u => S u σ₁) List.mem_cons_self
    rw [hz_σ₂]
    simp only [S, ↓reduceIte]
    have hfx : (fun i => σ₁ (.x i)) = fun i => τ (.x i) := by
      funext i; rw [hσ₁_x i, ← hx_eq i]
    have hfy : (fun i => σ₁ (.y i)) = fun i => τ (.y i) := by
      funext i; rw [hσ₁_y i, ← hy_eq i]
    rw [hfx, hfy]
  have ⟨_, hne⟩ := qDotProductMatrix_eval_eq_true_iff_last n τ hmat
  rw [hz_eq] at hne
  cases hd : ((fun i => τ (.x i)) ⬝ᵥ (fun i => τ (.y i))) <;> simp [hd] at hne

/-- **Exponential `QU-Resolution` lower bound on `QDotProduct_n`** ([BeyersdorffChewJanota2019]):
every `QU-Resolution` refutation of `qDotProductPCNF n` has size `s` satisfying
`2 ^ n ≤ (s + 1) ^ 2` (i.e., `s ≥ 2 ^ (n / 2) - 1`), proven via canonical separable decision-list
reduction to `Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct`. -/
theorem qDotProduct_quRes_lowerBound (n s : ℕ) (h : (qDotProductPCNF n).RefutableInSize true s) :
    2 ^ n ≤ (s + 1) ^ 2 := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨dl, hdl_len, _, hdl_eval⟩ :=
    strategyExtraction_quRes_clauseDL (Φ := qDotProductPCNF n)
      (xs := List.ofFn QDotVar.x ++ List.ofFn QDotVar.y)
      (ts := List.ofFn QDotVar.a ++ List.ofFn QDotVar.p) (z := .z)
      rfl (qDotProductPCNF_wellFormed n) hpf hnil
  let part : QDotVar n → Option (Fin n ⊕ Fin n) := fun v =>
    match v with
    | .x i => some (.inl i)
    | .y i => some (.inr i)
    | _ => none
  obtain ⟨t, ht_dl, ht_depth, ht_eval⟩ := exists_isDecisionList_separable_of_clauseDL part dl
  have hdl_eq : ∀ x y : Fin n → Bool,
      (t.eval fun q => q.eval x y) = x ⬝ᵥ y := by
    intro x y
    rw [ht_eval x y]
    let τ : QDotVar n → Bool := fun v =>
      match v with
      | .x i => x i
      | .y i => y i
      | .z => !(x ⬝ᵥ y)
      | .a i => x i && y i
      | .p k => ∑ j ∈ Finset.univ.filter fun i : Fin n => i.val < k.val, (x j && y j)
    have hne := hdl_eval (partAssign part x y) τ
      (fun v hv => by
        simp only [List.mem_append, List.mem_ofFn] at hv
        rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [τ, partAssign, part])
      (qDotProductMatrix_eval_canonical n x y)
    have htz : τ QDotVar.z = !(x ⬝ᵥ y) := rfl
    rw [htz] at hne
    cases he : evalClauseDL dl (partAssign part x y) <;> cases hd : x ⬝ᵥ y <;> simp_all
  have hpow := Cslib.DecisionTree.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct
    t ht_dl hdl_eq
  rw [Fintype.card_fin] at hpow
  have hdepth_s : t.depth + 1 ≤ s + 1 := Nat.succ_le_succ (ht_depth.trans (hdl_len.trans hlen))
  exact hpow.trans (Nat.pow_le_pow_left hdepth_s 2)

end QDotProduct

/-! ### 5c. Exponential separation `Q-Res ⊊ QU-Res` on `KBKF_n` -/

section KBKF

/-- Variables of the Kleine Büning–Karpinski–Flögel formula `KBKF_n`: `d_i` and `e_i`
(existential at block `2 * i`), `x_i` (universal at block `2 * i + 1`), and `f_j` (existential in
the innermost block `2 * n`). -/
inductive KBKFVar (n : ℕ) : Type where
  | d (i : Fin n)
  | e (i : Fin n)
  | x (i : Fin n)
  | f (j : Fin n)
  deriving DecidableEq

/-- Unified constructor selecting `.d i` (`pol = true`) or `.e i` (`pol = false`). -/
@[expose] def kbkfDE {n : ℕ} (pol : Bool) (i : Fin n) : KBKFVar n :=
  if pol then .d i else .e i

private theorem kbkfDE_eq_iff {n : ℕ} {b₁ b₂ : Bool} {i₁ i₂ : Fin n} :
    kbkfDE b₁ i₁ = kbkfDE b₂ i₂ ↔ b₁ = b₂ ∧ i₁ = i₂ := by
  cases b₁ <;> cases b₂ <;> simp [kbkfDE]

private theorem kbkfDE_ne_x {n : ℕ} (pol : Bool) (i j : Fin n) :
    kbkfDE pol i ≠ KBKFVar.x j := by
  cases pol <;> simp [kbkfDE]

private theorem kbkfDE_ne_f {n : ℕ} (pol : Bool) (i j : Fin n) :
    kbkfDE pol i ≠ KBKFVar.f j := by
  cases pol <;> simp [kbkfDE]

private theorem kbkf_x_ne_de {n : ℕ} (pol : Bool) (i j : Fin n) :
    KBKFVar.x j ≠ kbkfDE pol i :=
  (kbkfDE_ne_x pol i j).symm

/-- Helper building the interleaved `∃ d_i e_i. ∀ x_i.` quantifier prefix blocks for `KBKF_n`. -/
@[expose] def kbkfBlocks {n : ℕ} (l : List (Fin n)) : List (Bool × List (KBKFVar n)) :=
  l.flatMap fun i => [(true, [.d i, .e i]), (false, [.x i])]

/-- Quantifier prefix `∃ d₀ e₀ ∀ x₀ ⋯ ∃ d_{n-1} e_{n-1} ∀ x_{n-1} ∃ f₀ ⋯ f_{n-1}` of `KBKF_n`. -/
@[expose] def kbkfPref (n : ℕ) : List (Bool × List (KBKFVar n)) :=
  kbkfBlocks (List.finRange n) ++ [(true, List.ofFn KBKFVar.f)]

/-- Root clause `¬d₀ ∨ ¬e₀` of `KBKF_n` (or empty clause when `n = 0`). -/
@[expose] def kbkfRoot (n : ℕ) : Clause (KBKFVar n) :=
  if hn : 0 < n then [(.d ⟨0, hn⟩, false), (.e ⟨0, hn⟩, false)] else []

/-- Transition clause for `d_i` (`d_i ∨ x_i ∨ ¬d_{i+1} ∨ ¬e_{i+1}`) or `e_i`
(`e_i ∨ ¬x_i ∨ ¬d_{i+1} ∨ ¬e_{i+1}`), indexed by `pol : Bool` and `i : Fin (n - 1)`. -/
@[expose] def kbkfTrans {n : ℕ} (pol : Bool) (i : Fin (n - 1)) : Clause (KBKFVar n) :=
  let i0 : Fin n := ⟨i.val, by omega⟩
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  [(kbkfDE pol i0, true), (.x i0, pol), (.d i1, false), (.e i1, false)]

/-- Bottom clause `d_{n-1} ∨ x_{n-1} ∨ ¬f₀ ∨ ⋯ ∨ ¬f_{n-1}` (`pol = true`) or
`e_{n-1} ∨ ¬x_{n-1} ∨ ¬f₀ ∨ ⋯ ∨ ¬f_{n-1}` (`pol = false`). -/
@[expose] def kbkfBottom {n : ℕ} (pol : Bool) (hn : 0 < n) : Clause (KBKFVar n) :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  [(kbkfDE pol last, true), (.x last, pol)] ++ (List.finRange n).map fun j => (.f j, false)

/-- Universal-extension `f`-clause `f_j ∨ x_j` (`pol = true`) or `f_j ∨ ¬x_j` (`pol = false`). -/
@[expose] def kbkfFClause {n : ℕ} (pol : Bool) (j : Fin n) : Clause (KBKFVar n) :=
  [(.f j, true), (.x j, pol)]

/-- CNF matrix of the Kleine Büning–Karpinski–Flögel formula `KBKF_n`. -/
@[expose] def kbkfMatrix (n : ℕ) : CNF (KBKFVar n) :=
  if hn : 0 < n then
    [kbkfRoot n] ++
      (List.finRange (n - 1)).flatMap (fun i => [kbkfTrans true i, kbkfTrans false i]) ++
      [kbkfBottom true hn, kbkfBottom false hn] ++
      (List.finRange n).flatMap fun j => [kbkfFClause true j, kbkfFClause false j]
  else
    [[]]

/-- The Kleine Büning–Karpinski–Flögel prenex CNF formula `KBKF_n`. -/
@[expose] def kbkfPCNF (n : ℕ) : PCNF (KBKFVar n) :=
  ⟨kbkfPref n, kbkfMatrix n⟩

private theorem mem_kbkfBlocks_prefVars {n : ℕ} {l : List (Fin n)} {v : KBKFVar n} :
    v ∈ PCNF.prefVarsList (kbkfBlocks l) ↔ ∃ i ∈ l, v = .d i ∨ v = .e i ∨ v = .x i := by
  induction l with
  | nil => simp [kbkfBlocks, PCNF.prefVarsList]
  | cons a rest ih =>
    have hstep : PCNF.prefVarsList (kbkfBlocks (a :: rest)) =
        .d a :: .e a :: .x a :: PCNF.prefVarsList (kbkfBlocks rest) := rfl
    rw [hstep, List.mem_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro (rfl | rfl | rfl | h)
      · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨a, List.mem_cons_self, Or.inr (Or.inl rfl)⟩
      · exact ⟨a, List.mem_cons_self, Or.inr (Or.inr rfl)⟩
      · obtain ⟨i, hi, hvi⟩ := ih.1 h
        exact ⟨i, List.mem_cons_of_mem _ hi, hvi⟩
    · rintro ⟨i, hi, h | h | h⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (ih.2 ⟨i, hi, Or.inl h⟩)))
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (ih.2 ⟨i, hi, Or.inr (Or.inl h)⟩)))
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (ih.2 ⟨i, hi, Or.inr (Or.inr h)⟩)))

private theorem mem_kbkfPref_vars {n : ℕ} (v : KBKFVar n) : v ∈ (kbkfPCNF n).prefVars := by
  rw [PCNF.prefVars, kbkfPCNF, kbkfPref]
  simp only [PCNF.prefVarsList, List.map_append, List.flatten_append, List.mem_append]
  cases v with
  | d i => exact Or.inl (mem_kbkfBlocks_prefVars.2 ⟨i, List.mem_finRange i, Or.inl rfl⟩)
  | e i => exact Or.inl (mem_kbkfBlocks_prefVars.2 ⟨i, List.mem_finRange i, Or.inr (Or.inl rfl)⟩)
  | x i => exact Or.inl (mem_kbkfBlocks_prefVars.2 ⟨i, List.mem_finRange i, Or.inr (Or.inr rfl)⟩)
  | f j =>
    right
    simp [List.mem_ofFn]

private theorem kbkfBlocks_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    (PCNF.prefVarsList (kbkfBlocks l)).Nodup := by
  induction l with
  | nil => simp [kbkfBlocks, PCNF.prefVarsList]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    have hsub : PCNF.prefVarsList (kbkfBlocks (a :: rest)) =
        .d a :: .e a :: .x a :: PCNF.prefVarsList (kbkfBlocks rest) := rfl
    rw [hsub]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ih hl.2⟩⟩⟩
    · simp only [List.mem_cons, mem_kbkfBlocks_prefVars]
      rintro (h | h | ⟨i, hi, h | h | h⟩)
      · cases h
      · cases h
      · cases h; exact hl.1 hi
      · cases h
      · cases h
    · simp only [List.mem_cons, mem_kbkfBlocks_prefVars]
      rintro (h | ⟨i, hi, h | h | h⟩)
      · cases h
      · cases h
      · cases h; exact hl.1 hi
      · cases h
    · simp only [mem_kbkfBlocks_prefVars]
      rintro ⟨i, hi, h | h | h⟩
      · cases h
      · cases h
      · cases h; exact hl.1 hi

/-- Every `KBKF_n` formula is well-formed. -/
theorem kbkfPCNF_wellFormed (n : ℕ) : (kbkfPCNF n).WellFormed := by
  refine ⟨?_, fun v _ => mem_kbkfPref_vars v⟩
  rw [PCNF.prefVars, kbkfPCNF, kbkfPref]
  simp only [PCNF.prefVarsList, List.map_append, List.flatten_append]
  refine List.nodup_append.2 ⟨kbkfBlocks_nodup (List.nodup_finRange n), ?_, ?_⟩
  · rw [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.nodup_ofFn_ofInjective fun _ _ h => KBKFVar.f.inj h
  · intro v hv1 w hw heq
    subst heq
    rw [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_ofFn] at hw
    obtain ⟨j, rfl⟩ := hw
    obtain ⟨i, _, hi⟩ := mem_kbkfBlocks_prefVars.1 hv1
    rcases hi with h | h | h <;> cases h

private theorem quantOf?_append_of_mem {V : Type*} [DecidableEq V]
    {pref₁ pref₂ : List (Bool × List V)} {v : V} {q : Bool} {k : ℕ}
    (h : PCNF.quantOf? pref₁ v = some (q, k)) :
    PCNF.quantOf? (pref₁ ++ pref₂) v = some (q, k) := by
  induction pref₁ generalizing k with
  | nil => simp [PCNF.quantOf?] at h
  | cons hd rest ih =>
    rcases hd with ⟨q', vs⟩
    simp only [List.cons_append, PCNF.quantOf?] at h ⊢
    by_cases hv : v ∈ vs
    · simp only [hv, ↓reduceIte] at h ⊢
      exact h
    · simp only [hv, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at h ⊢
      obtain ⟨q₀, k₀, hq, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨q₀, k₀, ih hq, rfl⟩

private theorem quantOf?_append_of_notMem {V : Type*} [DecidableEq V]
    {pref₁ pref₂ : List (Bool × List V)} {v : V} (h : v ∉ PCNF.prefVarsList pref₁) :
    PCNF.quantOf? (pref₁ ++ pref₂) v =
      (PCNF.quantOf? pref₂ v).map fun p => (p.1, pref₁.length + p.2) := by
  induction pref₁ with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨q', vs⟩
    simp only [PCNF.prefVarsList, List.map_cons, List.flatten_cons, List.mem_append, not_or] at h
    simp only [List.cons_append, PCNF.quantOf?, h.1, ↓reduceIte, ih h.2, Option.map_map,
      Function.comp_def, List.length_cons]
    cases hq : PCNF.quantOf? pref₂ v
    · simp
    · simp; omega

private theorem kbkfBlocks_length {n : ℕ} (l : List (Fin n)) :
    (kbkfBlocks l).length = 2 * l.length := by
  induction l with
  | nil => simp [kbkfBlocks]
  | cons a rest ih =>
    simp only [kbkfBlocks, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem kbkf_finRange_split {n : ℕ} (i : Fin n) :
    List.finRange n =
      (List.finRange n).take i.val ++ i :: (List.finRange n).drop (i.val + 1) := by
  have hi : i.val < (List.finRange n).length := by simp
  have htake := List.take_append_drop i.val (List.finRange n)
  have hdrop : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_finRange]
    simp
  rw [← hdrop]
  exact htake.symm

private theorem kbkf_notMem_blocks_take {n : ℕ} (i : Fin n) {v : KBKFVar n}
    (hv : v = .d i ∨ v = .e i ∨ v = .x i) :
    v ∉ PCNF.prefVarsList (kbkfBlocks ((List.finRange n).take i.val)) := by
  rw [mem_kbkfBlocks_prefVars]
  rintro ⟨j, hj, hjv⟩
  have hjlt : j.val < i.val := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hj
    simp only [List.length_take, List.length_finRange] at hk
    have hklen : k < (List.finRange n).length := by simp; omega
    have hkm : k < i.val := by omega
    rw [List.getElem_take, List.getElem_finRange] at hget
    subst hget
    exact hkm
  rcases hv with rfl | rfl | rfl <;> rcases hjv with h | h | h <;> cases h <;> omega

private theorem kbkf_quantOf?_dex {n : ℕ} (i : Fin n) :
    PCNF.quantOf? (kbkfPref n) (.d i) = some (true, 2 * i.val) ∧
    PCNF.quantOf? (kbkfPref n) (.e i) = some (true, 2 * i.val) ∧
    PCNF.quantOf? (kbkfPref n) (.x i) = some (false, 2 * i.val + 1) := by
  let l1 := (List.finRange n).take i.val
  let l2 := (List.finRange n).drop (i.val + 1)
  have hsplit : kbkfBlocks (List.finRange n) =
      kbkfBlocks l1 ++ [(true, [.d i, .e i]), (false, [.x i])] ++ kbkfBlocks l2 := by
    conv_lhs => rw [kbkfBlocks, kbkf_finRange_split i]
    simp only [kbkfBlocks, l1, l2, List.flatMap_append, List.flatMap_cons, List.cons_append,
      List.nil_append, List.append_assoc]
  have hl1 : (kbkfBlocks l1).length = 2 * i.val := by
    rw [kbkfBlocks_length, List.length_take_of_le (by simp [i.isLt.le])]
  have compute_hd : ∀ (v : KBKFVar n) (q : Bool) (k : ℕ),
      v ∉ PCNF.prefVarsList (kbkfBlocks l1) →
      PCNF.quantOf? [(true, [.d i, .e i]), (false, [.x i])] v = some (q, k) →
      PCNF.quantOf? (kbkfPref n) v = some (q, 2 * i.val + k) := by
    intro v q k hv hq
    rw [kbkfPref, hsplit, List.append_assoc]
    refine quantOf?_append_of_mem ?_
    rw [quantOf?_append_of_notMem hv, hl1, hq]
    rfl
  refine ⟨compute_hd (.d i) true 0 (kbkf_notMem_blocks_take i (Or.inl rfl))
      (by simp [PCNF.quantOf?]),
    compute_hd (.e i) true 0 (kbkf_notMem_blocks_take i (Or.inr (Or.inl rfl)))
      (by simp [PCNF.quantOf?]),
    compute_hd (.x i) false 1 (kbkf_notMem_blocks_take i (Or.inr (Or.inr rfl))) ?_⟩
  simp [PCNF.quantOf?]

private theorem kbkf_quantOf?_f {n : ℕ} (j : Fin n) :
    PCNF.quantOf? (kbkfPref n) (.f j) = some (true, 2 * n) := by
  have hnot : (.f j : KBKFVar n) ∉ PCNF.prefVarsList (kbkfBlocks (List.finRange n)) := by
    rw [mem_kbkfBlocks_prefVars]
    rintro ⟨i, _, h | h | h⟩ <;> cases h
  rw [kbkfPref, quantOf?_append_of_notMem hnot, kbkfBlocks_length, List.length_finRange]
  simp [PCNF.quantOf?, List.mem_ofFn]

private theorem kbkf_isEx_d {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.d i) = true := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).1]

private theorem kbkf_isEx_e {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.e i) = true := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).2.1]

private theorem kbkf_isEx_de {n : ℕ} (pol : Bool) (i : Fin n) :
    (kbkfPCNF n).isEx (kbkfDE pol i) = true := by
  cases pol <;> simp [kbkfDE, kbkf_isEx_d, kbkf_isEx_e]

private theorem kbkf_isEx_f {n : ℕ} (j : Fin n) : (kbkfPCNF n).isEx (.f j) = true := by
  simp [PCNF.isEx, kbkfPCNF, kbkf_quantOf?_f j]

private theorem kbkf_isEx_x {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.x i) = false := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

private theorem kbkf_isAll_x {n : ℕ} (i : Fin n) : (kbkfPCNF n).isAll (.x i) = true := by
  simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

private theorem kbkf_level_d {n : ℕ} (i : Fin n) :
    (kbkfPCNF n).level (.d i) = 2 * i.val := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).1]

private theorem kbkf_level_e {n : ℕ} (i : Fin n) :
    (kbkfPCNF n).level (.e i) = 2 * i.val := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).2.1]

private theorem kbkf_level_de {n : ℕ} (pol : Bool) (i : Fin n) :
    (kbkfPCNF n).level (kbkfDE pol i) = 2 * i.val := by
  cases pol <;> simp [kbkfDE, kbkf_level_d, kbkf_level_e]

private theorem kbkf_level_x {n : ℕ} (i : Fin n) :
    (kbkfPCNF n).level (.x i) = 2 * i.val + 1 := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

private theorem kbkf_level_f {n : ℕ} (j : Fin n) : (kbkfPCNF n).level (.f j) = 2 * n := by
  simp [PCNF.level, kbkfPCNF, kbkf_quantOf?_f j]

private theorem kbkf_mem_matrix_pos_iff {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)} :
    c ∈ kbkfMatrix n ↔
      c = kbkfRoot n ∨
      (∃ (pol : Bool) (i : Fin (n - 1)), c = kbkfTrans pol i) ∨
      (∃ pol : Bool, c = kbkfBottom pol hn) ∨
      (∃ (pol : Bool) (j : Fin n), c = kbkfFClause pol j) := by
  simp only [kbkfMatrix, hn, ↓reduceDIte, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((rfl | ⟨i, _, rfl | rfl⟩) | (rfl | rfl)) | ⟨j, _, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨true, i, rfl⟩)
    · exact Or.inr (Or.inl ⟨false, i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨true, j, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨false, j, rfl⟩))
  · rintro (rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, List.mem_finRange i, by cases pol <;> simp⟩))
    · exact Or.inl (Or.inr (by cases pol <;> simp))
    · exact Or.inr ⟨j, List.mem_finRange j, by cases pol <;> simp⟩

private def kbkfNoOpp {V : Type*} (c : Clause V) : Prop :=
  ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.1 = l₂.1 → l₁.2 = l₂.2

private theorem kbkf_isTautClause_eq_false_of_noOpp {V : Type*} [DecidableEq V]
    {c : Clause V} (h : kbkfNoOpp c) : CNF.isTautClause c = false := by
  by_contra hnt
  have ht : CNF.isTautClause c = true := Bool.eq_true_of_not_eq_false hnt
  obtain ⟨l, hl, hneg⟩ := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using ht
  have heq := h l hl (l.1, !l.2) hneg rfl
  cases hb : l.2 <;> simp [hb] at heq

private theorem kbkf_root_noOpp {n : ℕ} : kbkfNoOpp (kbkfRoot n) := by
  by_cases hn : 0 < n
  · intro l₁ hl₁ l₂ hl₂ hv
    simp only [kbkfRoot, hn, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
    rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;> rfl
  · simp [kbkfNoOpp, kbkfRoot, hn]

private theorem kbkf_trans_noOpp {n : ℕ} (pol : Bool) (i : Fin (n - 1)) :
    kbkfNoOpp (kbkfTrans pol i) := by
  intro l₁ hl₁ l₂ hl₂ hv
  simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
  rcases hl₁ with rfl | rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd hv (kbkfDE_ne_x _ _ _).symm
    | exact absurd hv (kbkfDE_ne_x _ _ _)
    | (cases pol <;> simp [kbkfDE] at hv)

private theorem kbkf_bottom_noOpp {n : ℕ} (pol : Bool) (hn : 0 < n) :
    kbkfNoOpp (kbkfBottom pol hn) := by
  intro l₁ hl₁ l₂ hl₂ hv
  simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hl₁ hl₂
  rcases hl₁ with (rfl | rfl) | ⟨j₁, _, rfl⟩ <;>
    rcases hl₂ with (rfl | rfl) | ⟨j₂, _, rfl⟩
  all_goals first
    | rfl
    | exact absurd hv (kbkfDE_ne_x _ _ _).symm
    | exact absurd hv (kbkfDE_ne_x _ _ _)
    | exact absurd hv (kbkfDE_ne_f _ _ _).symm
    | exact absurd hv (kbkfDE_ne_f _ _ _)
    | exact absurd hv (by simp)

private theorem kbkf_fClause_noOpp {n : ℕ} (pol : Bool) (j : Fin n) :
    kbkfNoOpp (kbkfFClause pol j) := by
  intro l₁ hl₁ l₂ hl₂ hv
  simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  all_goals first | rfl | exact absurd hv (by simp)

private def kbkfUnitPos {V : Type*} (v : V) (c : Clause V) : Prop :=
  (v, true) ∈ c ∧ ∀ l ∈ c, l = (v, true)

private theorem kbkf_resolve_unitPos {V : Type*} [DecidableEq V]
    {u c : Clause V} {v : V} (hu : kbkfUnitPos v u) :
    ∀ l ∈ u.resolvent c v, l ∈ c ∧ l ≠ (v, false) := by
  intro l hl
  rcases Clause.mem_resolvent.1 hl with ⟨hlu, hne⟩ | ⟨hlc, hne⟩
  · exact absurd (hu.2 l hlu) hne
  · exact ⟨hlc, hne⟩

private structure KBKFProofState (n : ℕ) where
  ls : List (Clause (KBKFVar n))
  hpf : (kbkfPCNF n).IsProof true ls

private theorem kbkf_deriveFUnits (n : ℕ) (hn : 0 < n) (js : List (Fin n)) :
    ∃ st : KBKFProofState n,
      st.ls.length = 3 * js.length ∧
      ∀ j ∈ js, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u := by
  induction js with
  | nil =>
    exact ⟨⟨[], .nil⟩, rfl, fun _ h => by simp at h⟩
  | cons j rest ih =>
    obtain ⟨st, hlen, hrest⟩ := ih
    let c1 := kbkfFClause true j
    let c2 := kbkfFClause false j
    let res := c1.resolvent c2 (.x j)
    have hc1_mem : c1 ∈ (kbkfPCNF n).matrix :=
      (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inr ⟨true, j, rfl⟩)))
    have hc2_mem : c2 ∈ (kbkfPCNF n).matrix :=
      (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inr ⟨false, j, rfl⟩)))
    have hc1_nt : CNF.isTautClause c1 = false :=
      kbkf_isTautClause_eq_false_of_noOpp (kbkf_fClause_noOpp true j)
    have hc2_nt : CNF.isTautClause c2 = false :=
      kbkf_isTautClause_eq_false_of_noOpp (kbkf_fClause_noOpp false j)
    have hpf1 : (kbkfPCNF n).IsProof true (c1 :: st.ls) := st.hpf.axiom_ hc1_mem hc1_nt
    have hpf2 : (kbkfPCNF n).IsProof true (c2 :: c1 :: st.ls) := hpf1.axiom_ hc2_mem hc2_nt
    have hres_sub : ∀ l ∈ res, l = (.f j, true) := by
      intro l hl
      rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
      · simp only [c1, kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hl1
        rcases hl1 with rfl | rfl
        · rfl
        · exact absurd rfl hne1
      · simp only [c2, kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hl2
        rcases hl2 with rfl | rfl
        · rfl
        · exact absurd rfl hne2
    have hres_noOpp : kbkfNoOpp res := fun l₁ hl₁ l₂ hl₂ _ => by
      rw [hres_sub l₁ hl₁, hres_sub l₂ hl₂]
    have hres_nt : CNF.isTautClause res = false :=
      kbkf_isTautClause_eq_false_of_noOpp hres_noOpp
    have hpf3 : (kbkfPCNF n).IsProof true (res :: c2 :: c1 :: st.ls) :=
      hpf2.resolvent (.x j) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (Or.inr ⟨rfl, kbkf_isAll_x j⟩) (by simp [c1, kbkfFClause]) (by simp [c2, kbkfFClause])
        hres_nt
    have hf_mem : (.f j, true) ∈ res :=
      Clause.mem_resolvent.2 (Or.inl ⟨by simp [c1, kbkfFClause], by simp⟩)
    refine ⟨⟨res :: c2 :: c1 :: st.ls, hpf3⟩, by simp [hlen]; omega, fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hjrest
    · exact ⟨res, List.mem_cons_self, hf_mem, hres_sub⟩
    · obtain ⟨u, hu_mem, hu_unit⟩ := hrest j' hjrest
      exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu_mem)),
        hu_unit⟩

private theorem kbkf_stripFUnits {n : ℕ} (st : KBKFProofState n)
    (hun : ∀ j : Fin n, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u)
    {pol : Bool} {hn : 0 < n} (js : List (Fin n)) :
    ∃ st' : KBKFProofState n,
      st'.ls.length ≤ st.ls.length + 1 + js.length ∧
      (∀ u ∈ st.ls, u ∈ st'.ls) ∧
      ∃ c ∈ st'.ls,
        (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true) ∈ c ∧
        (∀ l ∈ c, l ∈ kbkfBottom pol hn) ∧
        ∀ j ∈ js, (.f j, false) ∉ c := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  induction js with
  | nil =>
    let b0 := kbkfBottom pol hn
    have hb0_mem : b0 ∈ (kbkfPCNF n).matrix :=
      (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inl ⟨pol, rfl⟩)))
    have hb0_nt : CNF.isTautClause b0 = false :=
      kbkf_isTautClause_eq_false_of_noOpp (kbkf_bottom_noOpp pol hn)
    refine ⟨⟨b0 :: st.ls, st.hpf.axiom_ hb0_mem hb0_nt⟩, by simp,
      fun u hu => List.mem_cons_of_mem _ hu, b0, List.mem_cons_self,
      by simp [b0, kbkfBottom], fun _ hl => hl, fun _ h => by simp at h⟩
  | cons j rest ih =>
    obtain ⟨st1, hlen1, hsub1, c, hc_mem, hde_mem, hsub_bot, hnot_rest⟩ := ih
    by_cases hf_mem : (.f j, false) ∈ c
    · obtain ⟨u, hu_mem0, hu_unit⟩ := hun j
      have hu_mem : u ∈ st1.ls := hsub1 u hu_mem0
      let c' := u.resolvent c (.f j)
      have hc'_sub : ∀ l ∈ c', l ∈ c ∧ l ≠ (.f j, false) := kbkf_resolve_unitPos hu_unit
      have hc'_noOpp : kbkfNoOpp c' := fun l₁ hl₁ l₂ hl₂ hv =>
        kbkf_bottom_noOpp pol hn l₁ (hsub_bot l₁ (hc'_sub l₁ hl₁).1)
          l₂ (hsub_bot l₂ (hc'_sub l₂ hl₂).1) hv
      have hpf' : (kbkfPCNF n).IsProof true (c' :: st1.ls) :=
        st1.hpf.resolvent (.f j) hu_mem hc_mem (Or.inl (kbkf_isEx_f j)) hu_unit.1 hf_mem
          (kbkf_isTautClause_eq_false_of_noOpp hc'_noOpp)
      have hde_ne : (kbkfDE pol last, true) ≠ (.f j, false) := by
        intro h
        exact kbkfDE_ne_f pol last j (Prod.mk.inj h).1
      refine ⟨⟨c' :: st1.ls, hpf'⟩, by simp; omega,
        fun u' hu' => List.mem_cons_of_mem _ (hsub1 u' hu'),
        c', List.mem_cons_self,
        Clause.mem_resolvent.2 (Or.inr ⟨hde_mem, hde_ne⟩),
        fun l hl => hsub_bot l (hc'_sub l hl).1, fun j' hj' => ?_⟩
      rcases List.mem_cons.1 hj' with rfl | hjrest
      · exact fun h => (hc'_sub _ h).2 rfl
      · exact fun h => hnot_rest j' hjrest (hc'_sub _ h).1
    · refine ⟨st1, Nat.le_trans hlen1 (by simp), hsub1, c, hc_mem, hde_mem, hsub_bot,
        fun j' hj' => ?_⟩
      rcases List.mem_cons.1 hj' with rfl | hjrest
      · exact hf_mem
      · exact hnot_rest j' hjrest

private theorem kbkf_deriveBottomUnit {n : ℕ} (st : KBKFProofState n)
    (hun : ∀ j : Fin n, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u)
    (pol : Bool) (hn : 0 < n) :
    ∃ st' : KBKFProofState n,
      st'.ls.length ≤ st.ls.length + (n + 2) ∧
      (∀ u ∈ st.ls, u ∈ st'.ls) ∧
      ∃ u ∈ st'.ls, kbkfUnitPos (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) u := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  obtain ⟨st1, hlen1, hsub1, c, hc_mem, hde_mem, hsub_bot, hnot_all⟩ :=
    kbkf_stripFUnits st hun (pol := pol) (hn := hn) (List.finRange n)
  rw [List.length_finRange] at hlen1
  have hc_only : ∀ l ∈ c, l = (kbkfDE pol last, true) ∨ l = (.x last, pol) := by
    intro l hl
    have hlb := hsub_bot l hl
    simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hlb
    rcases hlb with (rfl | rfl) | ⟨j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hl (hnot_all j (List.mem_finRange j))
  have hred : ∀ l ∈ c, (kbkfPCNF n).isEx l.1 = true →
      (kbkfPCNF n).level l.1 < (kbkfPCNF n).level (.x last) := by
    intro l hl hlex
    rcases hc_only l hl with rfl | rfl
    · simp only [kbkf_level_de, kbkf_level_x]
      omega
    · simp [kbkf_isEx_x] at hlex
  let u := c.filter fun l => decide (l.1 ≠ .x last)
  have hpf' : (kbkfPCNF n).IsProof true (u :: st1.ls) :=
    st1.hpf.univRed (.x last) hc_mem (kbkf_isAll_x last) hred
  have hde_in_u : (kbkfDE pol last, true) ∈ u :=
    List.mem_filter.2 ⟨hde_mem, decide_eq_true (kbkfDE_ne_x pol last last)⟩
  have hu_only : ∀ l ∈ u, l = (kbkfDE pol last, true) := by
    intro l hl
    rcases List.mem_filter.1 hl with ⟨hlc, hne⟩
    rcases hc_only l hlc with rfl | rfl
    · rfl
    · simp at hne
  refine ⟨⟨u :: st1.ls, hpf'⟩, by simp; omega,
    fun w hw => List.mem_cons_of_mem _ (hsub1 w hw), u, List.mem_cons_self, hde_in_u, hu_only⟩

private theorem kbkf_deriveStepPair {n : ℕ} (hn : 0 < n) (st : KBKFProofState n)
    {k : ℕ} (hk : k < n - 1)
    {ud1 ue1 : Clause (KBKFVar n)} (hud1_mem : ud1 ∈ st.ls) (hue1_mem : ue1 ∈ st.ls)
    (hud1 : kbkfUnitPos (.d ⟨k + 1, by omega⟩) ud1)
    (hue1 : kbkfUnitPos (.e ⟨k + 1, by omega⟩) ue1)
    (pol : Bool) :
    ∃ st' : KBKFProofState n,
      st'.ls.length = st.ls.length + 4 ∧
      (∀ w ∈ st.ls, w ∈ st'.ls) ∧
      ∃ u ∈ st'.ls, kbkfUnitPos (kbkfDE pol ⟨k, by omega⟩) u := by
  let ik : Fin (n - 1) := ⟨k, hk⟩
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, by omega⟩
  let t0 := kbkfTrans pol ik
  have ht0_mem : t0 ∈ (kbkfPCNF n).matrix :=
    (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inl ⟨pol, ik, rfl⟩))
  have ht0_nt : CNF.isTautClause t0 = false :=
    kbkf_isTautClause_eq_false_of_noOpp (kbkf_trans_noOpp pol ik)
  have hpf1 : (kbkfPCNF n).IsProof true (t0 :: st.ls) := st.hpf.axiom_ ht0_mem ht0_nt
  let t1 := ud1.resolvent t0 (.d i1)
  have ht1_sub : ∀ l ∈ t1, l ∈ t0 ∧ l ≠ (.d i1, false) := kbkf_resolve_unitPos hud1
  have ht1_noOpp : kbkfNoOpp t1 := fun l₁ hl₁ l₂ hl₂ hv =>
    kbkf_trans_noOpp pol ik l₁ (ht1_sub l₁ hl₁).1 l₂ (ht1_sub l₂ hl₂).1 hv
  have hpf2 : (kbkfPCNF n).IsProof true (t1 :: t0 :: st.ls) :=
    hpf1.resolvent (.d i1) (List.mem_cons_of_mem _ hud1_mem) List.mem_cons_self
      (Or.inl (kbkf_isEx_de true i1)) hud1.1 (by simp [t0, kbkfTrans, i1, ik])
      (kbkf_isTautClause_eq_false_of_noOpp ht1_noOpp)
  let t2 := ue1.resolvent t1 (.e i1)
  have ht2_sub : ∀ l ∈ t2, l ∈ t1 ∧ l ≠ (.e i1, false) := kbkf_resolve_unitPos hue1
  have ht2_noOpp : kbkfNoOpp t2 := fun l₁ hl₁ l₂ hl₂ hv =>
    ht1_noOpp l₁ (ht2_sub l₁ hl₁).1 l₂ (ht2_sub l₂ hl₂).1 hv
  have he1_in_t1 : (.e i1, false) ∈ t1 :=
    Clause.mem_resolvent.2 (Or.inr ⟨by simp [t0, kbkfTrans, i1, ik], by simp⟩)
  have hpf3 : (kbkfPCNF n).IsProof true (t2 :: t1 :: t0 :: st.ls) :=
    hpf2.resolvent (.e i1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hue1_mem)) List.mem_cons_self
      (Or.inl (kbkf_isEx_de false i1)) hue1.1 he1_in_t1
      (kbkf_isTautClause_eq_false_of_noOpp ht2_noOpp)
  have ht2_only : ∀ l ∈ t2, l = (kbkfDE pol i0, true) ∨ l = (.x i0, pol) := by
    intro l hl
    have hlt1 := ht2_sub l hl
    have hlt0 := ht1_sub l hlt1.1
    simp only [t0, kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at hlt0
    rcases hlt0.1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hlt0.2
    · exact absurd rfl hlt1.2
  have hred : ∀ l ∈ t2, (kbkfPCNF n).isEx l.1 = true →
      (kbkfPCNF n).level l.1 < (kbkfPCNF n).level (.x i0) := by
    intro l hl hlex
    rcases ht2_only l hl with rfl | rfl
    · simp only [kbkf_level_de, kbkf_level_x]
      omega
    · simp [kbkf_isEx_x] at hlex
  let u := t2.filter fun l => decide (l.1 ≠ .x i0)
  have hpf4 : (kbkfPCNF n).IsProof true (u :: t2 :: t1 :: t0 :: st.ls) :=
    hpf3.univRed (.x i0) List.mem_cons_self (kbkf_isAll_x i0) hred
  have hde_in_t2 : (kbkfDE pol i0, true) ∈ t2 := by
    have hde_t0 : (kbkfDE pol i0, true) ∈ t0 := by simp [t0, kbkfTrans, i0, ik]
    have hde_ne_d : (kbkfDE pol i0, true) ≠ (.d i1, false) := by simp
    have hde_ne_e : (kbkfDE pol i0, true) ≠ (.e i1, false) := by simp
    exact Clause.mem_resolvent.2 (Or.inr ⟨Clause.mem_resolvent.2 (Or.inr ⟨hde_t0, hde_ne_d⟩),
      hde_ne_e⟩)
  have hde_in_u : (kbkfDE pol i0, true) ∈ u :=
    List.mem_filter.2 ⟨hde_in_t2, decide_eq_true (kbkfDE_ne_x pol i0 i0)⟩
  have hu_only : ∀ l ∈ u, l = (kbkfDE pol i0, true) := by
    intro l hl
    rcases List.mem_filter.1 hl with ⟨hlt2, hne⟩
    rcases ht2_only l hlt2 with rfl | rfl
    · rfl
    · simp at hne
  refine ⟨⟨u :: t2 :: t1 :: t0 :: st.ls, hpf4⟩, by simp, fun w hw =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hw))), u, List.mem_cons_self, hde_in_u, hu_only⟩

private theorem kbkf_deriveDescend {n : ℕ} (hn : 0 < n) (st0 : KBKFProofState n)
    {udLast ueLast : Clause (KBKFVar n)} (hud_mem : udLast ∈ st0.ls)
    (hue_mem : ueLast ∈ st0.ls)
    (hud : kbkfUnitPos (.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) udLast)
    (hue : kbkfUnitPos (.e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ueLast) :
    ∀ d : ℕ, d ≤ n - 1 →
      ∃ st : KBKFProofState n,
        st.ls.length = st0.ls.length + 8 * d ∧
        ∃ ud ue : Clause (KBKFVar n), ud ∈ st.ls ∧ ue ∈ st.ls ∧
          kbkfUnitPos (.d ⟨n - 1 - d, by omega⟩) ud ∧
          kbkfUnitPos (.e ⟨n - 1 - d, by omega⟩) ue := by
  intro d hd
  induction d with
  | zero =>
    exact ⟨st0, by simp, udLast, ueLast, hud_mem, hue_mem, hud, hue⟩
  | succ d ih =>
    obtain ⟨st1, hlen1, ud1, ue1, hud1_mem, hue1_mem, hud1, hue1⟩ := ih (Nat.le_of_succ_le hd)
    let k := n - 1 - (d + 1)
    have hk : k < n - 1 := by omega
    have hi1 : (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
      ext; dsimp [k]; omega
    rw [← hi1] at hud1 hue1
    obtain ⟨st2, hlen2, hsub2, ud0, hud0_mem, hud0⟩ :=
      kbkf_deriveStepPair hn st1 hk hud1_mem hue1_mem hud1 hue1 true
    obtain ⟨st3, hlen3, hsub3, ue0, hue0_mem, hue0⟩ :=
      kbkf_deriveStepPair hn st2 hk (hsub2 _ hud1_mem) (hsub2 _ hue1_mem) hud1 hue1 false
    refine ⟨st3, by omega, ud0, ue0, hsub3 _ hud0_mem, hue0_mem, ?_, ?_⟩
    · simpa only [kbkfDE, ↓reduceIte] using hud0
    · simpa only [kbkfDE, Bool.false_eq_true, ↓reduceIte] using hue0

/-- `KBKF_n` has linear-size `QU-Resolution` refutations (`≤ 13 * n`) for all `1 ≤ n`. -/
theorem kbkf_quRes_upperBound (n : ℕ) (hn : 1 ≤ n) :
    (kbkfPCNF n).RefutableInSize true (13 * n) := by
  have hn0 : 0 < n := hn
  obtain ⟨st1, hlen1, hF0⟩ := kbkf_deriveFUnits n hn0 (List.finRange n)
  rw [List.length_finRange] at hlen1
  have hF : ∀ j : Fin n, ∃ u ∈ st1.ls, kbkfUnitPos (.f j) u := fun j =>
    hF0 j (List.mem_finRange j)
  obtain ⟨st2, hlen2, hsub2, udLast, hudLast_mem, hudLast⟩ :=
    kbkf_deriveBottomUnit st1 hF true hn0
  have hF2 : ∀ j : Fin n, ∃ u ∈ st2.ls, kbkfUnitPos (.f j) u := fun j =>
    let ⟨u, hu, hunit⟩ := hF j
    ⟨u, hsub2 u hu, hunit⟩
  obtain ⟨st3, hlen3, hsub3, ueLast, hueLast_mem, hueLast⟩ :=
    kbkf_deriveBottomUnit st2 hF2 false hn0
  have hudLast' : kbkfUnitPos (.d ⟨n - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩) udLast := by
    simpa only [kbkfDE, ↓reduceIte] using hudLast
  have hueLast' : kbkfUnitPos (.e ⟨n - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩) ueLast := by
    simpa only [kbkfDE, Bool.false_eq_true, ↓reduceIte] using hueLast
  obtain ⟨st4, hlen4, ud0, ue0, hud0_mem, hue0_mem, hud0, hue0⟩ :=
    kbkf_deriveDescend hn0 st3 (hsub3 _ hudLast_mem) hueLast_mem hudLast' hueLast'
      (n - 1) le_rfl
  have hzero : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn0⟩ := by ext; dsimp; omega
  rw [hzero] at hud0 hue0
  let r0 := kbkfRoot n
  have hr0_mem : r0 ∈ (kbkfPCNF n).matrix := (kbkf_mem_matrix_pos_iff hn0).2 (Or.inl rfl)
  have hpf5 : (kbkfPCNF n).IsProof true (r0 :: st4.ls) :=
    st4.hpf.axiom_ hr0_mem (kbkf_isTautClause_eq_false_of_noOpp kbkf_root_noOpp)
  let r1 := ud0.resolvent r0 (.d ⟨0, hn0⟩)
  have hr1_sub : ∀ l ∈ r1, l ∈ r0 ∧ l ≠ (.d ⟨0, hn0⟩, false) := kbkf_resolve_unitPos hud0
  have hr1_noOpp : kbkfNoOpp r1 := fun l₁ hl₁ l₂ hl₂ hv =>
    kbkf_root_noOpp l₁ (hr1_sub l₁ hl₁).1 l₂ (hr1_sub l₂ hl₂).1 hv
  have hpf6 : (kbkfPCNF n).IsProof true (r1 :: r0 :: st4.ls) :=
    hpf5.resolvent (.d ⟨0, hn0⟩) (List.mem_cons_of_mem _ hud0_mem) List.mem_cons_self
      (Or.inl (kbkf_isEx_de true ⟨0, hn0⟩)) hud0.1 (by simp [r0, kbkfRoot, hn0])
      (kbkf_isTautClause_eq_false_of_noOpp hr1_noOpp)
  let r2 := ue0.resolvent r1 (.e ⟨0, hn0⟩)
  have hr2_sub : ∀ l ∈ r2, l ∈ r1 ∧ l ≠ (.e ⟨0, hn0⟩, false) := kbkf_resolve_unitPos hue0
  have hr2_nil : r2 = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
    have h1 := hr2_sub l hl
    have h0 := hr1_sub l h1.1
    simp only [r0, kbkfRoot, hn0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0.1 with h | h
    · exact h0.2 h
    · exact h1.2 h
  have he0_in_r1 : (.e ⟨0, hn0⟩, false) ∈ r1 :=
    Clause.mem_resolvent.2 (Or.inr ⟨by simp [r0, kbkfRoot, hn0], by simp⟩)
  have hpf7 : (kbkfPCNF n).IsProof true (r2 :: r1 :: r0 :: st4.ls) :=
    hpf6.resolvent (.e ⟨0, hn0⟩)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hue0_mem)) List.mem_cons_self
      (Or.inl (kbkf_isEx_de false ⟨0, hn0⟩)) hue0.1 he0_in_r1
      (by change CNF.isTautClause r2 = false; rw [hr2_nil]; simp [CNF.isTautClause])
  refine ⟨r2 :: r1 :: r0 :: st4.ls, hpf7, ?_, ?_⟩
  · rw [hr2_nil]
    exact List.mem_cons_self
  · simp only [List.length_cons]
    omega

/-- Every `KBKF_n` formula evaluates to `false`. -/
theorem kbkfPCNF_eval_false (n : ℕ) : (kbkfPCNF n).toQBF.eval (fun _ => false) = false := by
  by_cases hn : 1 ≤ n
  · obtain ⟨ls, hpf, hnil, _⟩ := kbkf_quRes_upperBound n hn
    exact PCNF.IsProof.soundness (kbkfPCNF_wellFormed n) hpf hnil
  · have hn0 : n = 0 := by omega
    subst hn0
    refine PCNF.eval_toQBF_eq_false_of_winningStrategy (kbkfPCNF_wellFormed 0).1
      (fun _ _ => false) fun _ => ?_
    have hmat0 : kbkfMatrix 0 = [[]] := by
      simp only [kbkfMatrix, Nat.not_lt_zero, ↓reduceDIte]
    simp [kbkfPCNF, hmat0, CNF.eval, Clause.eval]

private theorem kbkf_invA {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) :
    ∀ {c : Clause (KBKFVar n)}, c ∈ ls → ∀ (m : Fin n),
      (.f m, true) ∈ c → c = kbkfFClause true m ∨ c = kbkfFClause false m := by
  induction hpf with
  | nil => intro _ hc; simp at hc
  | axiom_ _ hc_mat _ ih =>
    intro c hc m hm
    rcases List.mem_cons.1 hc with rfl | hc'
    · rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
        ⟨pol, j, rfl⟩
      · simp [kbkfRoot, hn] at hm
      · simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_f pol _ _).symm
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hm
        rcases hm with (h | h) | ⟨j, _, h⟩
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_f pol _ _).symm
        · exact absurd h (by simp)
        · cases h
      · simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h
        · cases KBKFVar.f.inj (Prod.mk.inj h).1
          cases pol <;> simp
        · exact absurd h (by simp)
    · exact ih hc' m hm
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ _ ih =>
    intro c hc m hm
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hex : (kbkfPCNF n).isEx v = true := by
        rcases hv with h | ⟨h, -⟩
        · exact h
        · simp at h
      rcases Clause.mem_resolvent.1 hm with ⟨hm1, hne1⟩ | ⟨hm2, _⟩
      · rcases ih h₁ m hm1 with hF | hF <;> rw [hF] at hv₁ <;>
          simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hv₁
        · rcases hv₁ with h | h
          · cases Prod.mk.inj h |>.1; exact absurd rfl hne1
          · cases Prod.mk.inj h |>.1; simp [kbkf_isEx_x] at hex
        · rcases hv₁ with h | h
          · cases Prod.mk.inj h |>.1; exact absurd rfl hne1
          · cases h
      · rcases ih h₂ m hm2 with hF | hF <;> rw [hF] at hv₂ <;>
          simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hv₂
        · rcases hv₂ with h | h <;> cases h
        · rcases hv₂ with h | h
          · cases h
          · cases Prod.mk.inj h |>.1; simp [kbkf_isEx_x] at hex
    · exact ih hc' m hm
  | univRed u _ hc_in hu hred ih =>
    intro c hc m hm
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hm' := (List.mem_filter.1 hm).1
      rcases ih hc_in m hm' with hF | hF <;>
      · have hlev := hred (KBKFVar.f m, true) (by rw [hF]; simp [kbkfFClause]) (kbkf_isEx_f m)
        cases u with
        | d i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).1] at hu
        | e i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.1] at hu
        | x i =>
          simp only [kbkf_level_f, kbkf_level_x] at hlev
          omega
        | f j => simp [PCNF.isAll, kbkfPCNF, kbkf_quantOf?_f j] at hu
    · exact ih hc' m hm

private def kbkfExIdx {n : ℕ} : KBKFVar n → Option ℕ
  | .d i => some i.val
  | .e i => some i.val
  | .f _ => some n
  | .x _ => none

private theorem kbkfExIdx_de {n : ℕ} (pol : Bool) (i : Fin n) :
    kbkfExIdx (kbkfDE pol i) = some i.val := by
  cases pol <;> rfl

private theorem kbkfExIdx_eq_some_iff_isEx {n : ℕ} (v : KBKFVar n) :
    (kbkfExIdx v).isSome ↔ (kbkfPCNF n).isEx v = true := by
  cases v with
  | d i => simp [kbkfExIdx, kbkf_isEx_d i]
  | e i => simp [kbkfExIdx, kbkf_isEx_e i]
  | x i => simp [kbkfExIdx, kbkf_isEx_x i]
  | f j => simp [kbkfExIdx, kbkf_isEx_f j]

private theorem kbkf_uniquePosEx {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) :
    ∀ {c : Clause (KBKFVar n)}, c ∈ ls →
      (∀ v₁ v₂, (kbkfExIdx v₁).isSome → (kbkfExIdx v₂).isSome →
        (v₁, true) ∈ c → (v₂, true) ∈ c → v₁ = v₂) ∧
      (∀ v₁ v₂ a b, kbkfExIdx v₁ = some a → kbkfExIdx v₂ = some b →
        (v₁, true) ∈ c → (v₂, false) ∈ c → a < b) := by
  induction hpf with
  | nil => intro _ hc; simp at hc
  | axiom_ _ hc_mat _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
        ⟨pol, j, rfl⟩
      · exact ⟨fun _ _ _ _ h => by simp [kbkfRoot, hn] at h,
          fun _ _ _ _ _ _ h => by simp [kbkfRoot, hn] at h⟩
      · have hpos : ∀ v, (kbkfExIdx v).isSome → (v, true) ∈ kbkfTrans pol i →
            v = kbkfDE pol ⟨i.val, by omega⟩ := fun v hv hm => by
          simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            and_true, Bool.true_eq_false, and_false, or_false] at hm
          rcases hm with rfl | ⟨rfl, _⟩
          · rfl
          · simp [kbkfExIdx] at hv
        refine ⟨fun v₁ v₂ hv₁ hv₂ h₁ h₂ => (hpos v₁ hv₁ h₁).trans (hpos v₂ hv₂ h₂).symm,
          fun v₁ v₂ a b ha hb h₁ h₂ => ?_⟩
        have hv1 := hpos v₁ (by rw [ha]; rfl) h₁
        rw [hv1, kbkfExIdx_de] at ha
        simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.false_eq_true, and_false, false_or, and_true] at h₂
        rcases h₂ with ⟨rfl, _⟩ | rfl | rfl
        · simp [kbkfExIdx] at hb
        · simp only [kbkfExIdx, Option.some.injEq] at ha hb
          omega
        · simp only [kbkfExIdx, Option.some.injEq] at ha hb
          omega
      · have hpos : ∀ v, (kbkfExIdx v).isSome → (v, true) ∈ kbkfBottom pol hn →
            v = kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := fun v hv hm => by
          simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, Prod.mk.injEq, and_true] at hm
          rcases hm with (rfl | ⟨rfl, _⟩) | ⟨_, _, _, h⟩
          · rfl
          · simp [kbkfExIdx] at hv
          · exact Bool.noConfusion h
        refine ⟨fun v₁ v₂ hv₁ hv₂ h₁ h₂ => (hpos v₁ hv₁ h₁).trans (hpos v₂ hv₂ h₂).symm,
          fun v₁ v₂ a b ha hb h₁ h₂ => ?_⟩
        have hv1 := hpos v₁ (by rw [ha]; rfl) h₁
        rw [hv1, kbkfExIdx_de] at ha
        simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or, and_true] at h₂
        rcases h₂ with ⟨rfl, _⟩ | ⟨j, _, rfl⟩
        · simp [kbkfExIdx] at hb
        · simp only [kbkfExIdx, Option.some.injEq] at ha hb
          omega
      · have hpos : ∀ v, (kbkfExIdx v).isSome → (v, true) ∈ kbkfFClause pol j → v = .f j :=
          fun v hv hm => by
            simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              and_true] at hm
            rcases hm with rfl | ⟨rfl, _⟩
            · rfl
            · simp [kbkfExIdx] at hv
        refine ⟨fun v₁ v₂ hv₁ hv₂ h₁ h₂ => (hpos v₁ hv₁ h₁).trans (hpos v₂ hv₂ h₂).symm,
          fun _ v₂ _ _ _ hb _ h₂ => ?_⟩
        simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.false_eq_true, and_false, false_or] at h₂
        rcases h₂ with ⟨rfl, _⟩
        simp [kbkfExIdx] at hb
    · exact ih hc'
  | resolvent p _ h₁ h₂ hp hv₁ hv₂ _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · obtain ⟨ih1u, ih1lt⟩ := ih h₁
      obtain ⟨ih2u, ih2lt⟩ := ih h₂
      have hpex : (kbkfPCNF n).isEx p = true := hp.elim id fun ⟨h, _⟩ => by simp at h
      have hpsome : (kbkfExIdx p).isSome := (kbkfExIdx_eq_some_iff_isEx p).2 hpex
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.1 hpsome
      refine ⟨fun v₁ v₂ hv₁' hv₂' hm₁ hm₂ => ?_, fun v₁ v₂ a b ha hb hm₁ hm₂ => ?_⟩
      · rcases Clause.mem_resolvent.1 hm₁ with ⟨hw1, hne1⟩ | ⟨hm₁', _⟩
        · exact absurd (ih1u v₁ p hv₁' hpsome hw1 hv₁) (fun h => hne1 (by simp [h]))
        · rcases Clause.mem_resolvent.1 hm₂ with ⟨hw2, hne2⟩ | ⟨hm₂', _⟩
          · exact absurd (ih1u v₂ p hv₂' hpsome hw2 hv₁) (fun h => hne2 (by simp [h]))
          · exact ih2u v₁ v₂ hv₁' hv₂' hm₁' hm₂'
      · rcases Clause.mem_resolvent.1 hm₁ with ⟨hw1, hne1⟩ | ⟨hm₁', _⟩
        · exact absurd (ih1u v₁ p (by rw [ha]; rfl) hpsome hw1 hv₁) (fun h => hne1 (by simp [h]))
        · have h_lt_p : a < rp := ih2lt v₁ p a rp ha hrp hm₁' hv₂
          rcases Clause.mem_resolvent.1 hm₂ with ⟨hm₂1, _⟩ | ⟨hm₂2, _⟩
          · exact lt_trans h_lt_p (ih1lt p v₂ rp b hrp hb hv₁ hm₂1)
          · exact ih2lt v₁ v₂ a b ha hb hm₁' hm₂2
    · exact ih hc'
  | univRed _ _ hc_in _ _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · obtain ⟨ihu, ihlt⟩ := ih hc_in
      exact ⟨fun v₁ v₂ hv₁ hv₂ hm₁ hm₂ =>
          ihu v₁ v₂ hv₁ hv₂ (List.mem_filter.1 hm₁).1 (List.mem_filter.1 hm₂).1,
        fun v₁ v₂ a b ha hb hm₁ hm₂ =>
          ihlt v₁ v₂ a b ha hb (List.mem_filter.1 hm₁).1 (List.mem_filter.1 hm₂).1⟩
    · exact ih hc'

private theorem kbkf_hasX_of_posDE {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) :
    ∀ {c : Clause (KBKFVar n)}, c ∈ ls → ∀ (pol : Bool) (i : Fin n),
      (kbkfDE pol i, true) ∈ c →
      (∃ w b rw, (w, b) ∈ c ∧ kbkfExIdx w = some rw ∧ i.val < rw) →
      (.x i, pol) ∈ c := by
  induction hpf with
  | nil => intro _ hc; simp at hc
  | axiom_ _ hc_mat _ ih =>
    intro c hc pol i hde hex
    rcases List.mem_cons.1 hc with rfl | hc'
    · rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol', k, rfl⟩ | ⟨pol', rfl⟩ |
        ⟨pol', j, rfl⟩
      · simp [kbkfRoot, hn] at hde
      · simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at hde
        rcases hde with h | h | h | h
        · obtain ⟨rfl, hk⟩ := kbkfDE_eq_iff.1 (Prod.mk.inj h).1
          rw [hk]
          simp [kbkfTrans]
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_x pol _ _)
        · exact Bool.noConfusion (Prod.mk.inj h).2
        · exact Bool.noConfusion (Prod.mk.inj h).2
      · simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hde
        rcases hde with (h | h) | ⟨j, _, h⟩
        · obtain ⟨rfl, hlast⟩ := kbkfDE_eq_iff.1 (Prod.mk.inj h).1
          rw [hlast]
          simp [kbkfBottom]
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_x pol _ _)
        · exact Bool.noConfusion (Prod.mk.inj h).2
      · simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hde
        rcases hde with h | h
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_f pol _ _)
        · exact absurd (Prod.mk.inj h).1 (kbkfDE_ne_x pol _ _)
    · exact ih hc' pol i hde hex
  | resolvent p h0 h₁ h₂ hp hv₁ hv₂ _ ih =>
    intro c hc pol i hde hex
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hpex : (kbkfPCNF n).isEx p = true := by
        rcases hp with h | ⟨h, -⟩
        · exact h
        · simp at h
      have hpsome : (kbkfExIdx p).isSome := (kbkfExIdx_eq_some_iff_isEx p).2 hpex
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.1 hpsome
      have hde_val : kbkfExIdx (kbkfDE pol i) = some i.val := kbkfExIdx_de pol i
      have hde_some : (kbkfExIdx (kbkfDE pol i)).isSome := by simp [hde_val]
      rcases Clause.mem_resolvent.1 hde with ⟨hde1, hne1⟩ | ⟨hde2, _⟩
      · have heq := (kbkf_uniquePosEx hn h0 h₁).1 _ p hde_some hpsome hde1 hv₁
        rw [heq] at hne1
        exact absurd rfl hne1
      · have hlt : i.val < rp := (kbkf_uniquePosEx hn h0 h₂).2 _ p i.val rp hde_val hrp hde2 hv₂
        have hx2 : (KBKFVar.x i, pol) ∈ _ := ih h₂ pol i hde2 ⟨p, false, rp, hv₂, hrp, hlt⟩
        have hne : (KBKFVar.x i, pol) ≠ (p, false) := by
          intro h
          cases Prod.mk.inj h |>.1
          simp [kbkfExIdx] at hrp
        exact Clause.mem_resolvent.2 (Or.inr ⟨hx2, hne⟩)
    · exact ih hc' pol i hde hex
  | univRed u _ hc_in hu hred ih =>
    intro c hc pol i hde hex
    rcases List.mem_cons.1 hc with rfl | hc'
    · obtain ⟨w, b, rw, hw_mem, hrw, hlt⟩ := hex
      have hde' := (List.mem_filter.1 hde).1
      have hw' := (List.mem_filter.1 hw_mem).1
      have hx' : (KBKFVar.x i, pol) ∈ _ := ih hc_in pol i hde' ⟨w, b, rw, hw', hrw, hlt⟩
      refine List.mem_filter.2 ⟨hx', decide_eq_true ?_⟩
      intro hux
      dsimp at hux
      subst hux
      have hwex : (kbkfPCNF n).isEx w = true :=
        (kbkfExIdx_eq_some_iff_isEx w).1 (Option.isSome_iff_exists.2 ⟨rw, hrw⟩)
      have hlev := hred (w, b) hw' hwex
      rw [kbkf_level_x] at hlev
      cases w with
      | d j => have := Option.some.inj hrw; rw [kbkf_level_d] at hlev; omega
      | e j => have := Option.some.inj hrw; rw [kbkf_level_e] at hlev; omega
      | x j => simp [kbkfExIdx] at hrw
      | f j => have := Option.some.inj hrw; rw [kbkf_level_f] at hlev; omega
    · exact ih hc' pol i hde hex

private theorem kbkf_absurd_taut {V : Type*} [DecidableEq V] {c : Clause V}
    (hnt : CNF.isTautClause c = false) {v : V} {b : Bool}
    (h1 : (v, b) ∈ c) (h2 : (v, !b) ∈ c) : False := by
  have htaut : CNF.isTautClause c = true := by
    simpa only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] using ⟨(v, b), h1, h2⟩
  rw [hnt] at htaut
  exact Bool.noConfusion htaut

private def KBKFInvBCond {n : ℕ} (hn : 0 < n) (c : Clause (KBKFVar n)) : Prop :=
  (.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true) ∈ c ∨
  (.e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true) ∈ c ∨
  ∃ m : Fin n, (.f m, false) ∈ c

private def KBKFInvBOut {n : ℕ} (j : Fin (n - 1)) (c : Clause (KBKFVar n)) : Prop :=
  (.f ⟨j.val, by have := j.isLt; omega⟩, false) ∈ c ∨
  (.x ⟨j.val, by have := j.isLt; omega⟩, true) ∈ c ∨
  (.x ⟨j.val, by have := j.isLt; omega⟩, false) ∈ c

private theorem kbkf_invB_axiom {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)}
    (hc : c ∈ (kbkfPCNF n).matrix) (hcond : KBKFInvBCond hn c) (j : Fin (n - 1)) :
    KBKFInvBOut j c := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  rcases (kbkf_mem_matrix_pos_iff hn).1 hc with rfl | ⟨pol, k, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, m, rfl⟩
  · rcases hcond with h | h | ⟨m, h⟩ <;> simp [kbkfRoot, hn] at h
  · have hk := k.isLt
    have hde_ne (pol₀ : Bool) (h : (kbkfDE pol₀ last, true) ∈ kbkfTrans pol k) : False := by
      simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_true, Bool.true_eq_false, and_false, or_false] at h
      rcases h with h | ⟨h, _⟩
      · have hki := congrArg Fin.val (kbkfDE_eq_iff.1 h.symm).2
        dsimp [last] at hki
        omega
      · exact kbkfDE_ne_x pol₀ last _ h
    rcases hcond with h | h | ⟨m, h⟩
    · exact (hde_ne true h).elim
    · exact (hde_ne false h).elim
    · simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact absurd h.symm (kbkfDE_ne_f pol _ _) | cases h
  · exact Or.inl (by simp [kbkfBottom, List.mem_finRange])
  · rcases hcond with h | h | ⟨m', h⟩ <;>
      simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      (rcases h with h | h <;> cases h)

private theorem kbkf_invB {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    (hpf : (kbkfPCNF n).IsProof false ls) :
    ∀ {c : Clause (KBKFVar n)}, c ∈ ls → KBKFInvBCond hn c →
      (∀ m : Fin n, (.f m, true) ∉ c) → ∀ j : Fin (n - 1), KBKFInvBOut j c := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  induction hpf with
  | nil => intro _ hc; simp at hc
  | axiom_ _ hc_mat _ ih =>
    intro c hc hcond hnoF j
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact kbkf_invB_axiom hn hc_mat hcond j
    · exact ih hc' hcond hnoF j
  | @resolvent ls' c₁ c₂ p h0 h₁ h₂ hp hv₁ hv₂ _ ih =>
    intro c hc hcond hnoF j
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hpex : (kbkfPCNF n).isEx p = true := hp.elim id fun ⟨h, _⟩ => by simp at h
      have hpsome : (kbkfExIdx p).isSome := (kbkfExIdx_eq_some_iff_isEx p).2 hpex
      have hlift_de (hnotf : ∀ m : Fin n, p ≠ .f m) (hnotx : ∀ i : Fin n, p ≠ .x i) :
          KBKFInvBOut j (c₁.resolvent c₂ p) := by
        have lift {c' : Clause (KBKFVar n)} (hc' : c' ∈ ls')
            (hkeep : ∀ l ∈ c', l.1 ≠ p → l ∈ c₁.resolvent c₂ p) (hcond' : KBKFInvBCond hn c') :=
          (ih hc' hcond' (fun m hm => hnoF m (hkeep _ hm (hnotf m).symm)) j).imp
            (fun hf => hkeep _ hf (hnotf _).symm)
            (Or.imp (fun hxt => hkeep _ hxt (hnotx _).symm) (fun hxf => hkeep _ hxf (hnotx _).symm))
        have hk1 : ∀ l ∈ c₁, l.1 ≠ p → l ∈ c₁.resolvent c₂ p :=
          fun _ hl hne => Clause.mem_resolvent.2 (Or.inl ⟨hl, fun h => hne (Prod.mk.inj h).1⟩)
        have hk2 : ∀ l ∈ c₂, l.1 ≠ p → l ∈ c₁.resolvent c₂ p :=
          fun _ hl hne => Clause.mem_resolvent.2 (Or.inr ⟨hl, fun h => hne (Prod.mk.inj h).1⟩)
        rcases hcond with h | h | ⟨m, h⟩
        · rcases Clause.mem_resolvent.1 h with ⟨h1, hne1⟩ | ⟨h2, _⟩
          · exact absurd (congrArg (·, true) ((kbkf_uniquePosEx hn h0 h₁).1 (.d last) p
              (by simp [kbkfExIdx]) hpsome h1 hv₁)) hne1
          · exact lift h₂ hk2 (Or.inl h2)
        · rcases Clause.mem_resolvent.1 h with ⟨h1, hne1⟩ | ⟨h2, _⟩
          · exact absurd (congrArg (·, true) ((kbkf_uniquePosEx hn h0 h₁).1 (.e last) p
              (by simp [kbkfExIdx]) hpsome h1 hv₁)) hne1
          · exact lift h₂ hk2 (Or.inr (Or.inl h2))
        · rcases Clause.mem_resolvent.1 h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact lift h₁ hk1 (Or.inr (Or.inr ⟨m, h1⟩))
          · exact lift h₂ hk2 (Or.inr (Or.inr ⟨m, h2⟩))
      cases p with
      | f m₀ =>
        have hc1F := kbkf_invA hn h0 h₁ m₀ hv₁
        by_cases hjm : (⟨j.val, by have := j.isLt; omega⟩ : Fin n) = m₀
        · rcases hc1F with hF | hF
          · exact Or.inr (Or.inl (Clause.mem_resolvent.2
              (Or.inl ⟨by rw [hF, hjm]; simp [kbkfFClause], by simp⟩)))
          · exact Or.inr (Or.inr (Clause.mem_resolvent.2
              (Or.inl ⟨by rw [hF, hjm]; simp [kbkfFClause], by simp⟩)))
        · have hnot1 : ∀ {l : Literal (KBKFVar n)},
              (l = (.d last, true) ∨ l = (.e last, true) ∨ ∃ m, l = (.f m, false)) → l ∉ c₁ := by
            rintro l hl hm
            rcases hc1F with hF | hF <;> rw [hF] at hm <;>
              rcases hl with rfl | rfl | ⟨m, rfl⟩ <;> simp [kbkfFClause] at hm
          have hcond2 : KBKFInvBCond hn c₂ :=
            hcond.imp (fun h => (Clause.mem_resolvent.1 h).elim
                (fun ⟨h1, _⟩ => absurd h1 (hnot1 (Or.inl rfl))) And.left)
              (Or.imp (fun h => (Clause.mem_resolvent.1 h).elim
                  (fun ⟨h1, _⟩ => absurd h1 (hnot1 (Or.inr (Or.inl rfl)))) And.left)
                fun ⟨m, h⟩ => ⟨m, (Clause.mem_resolvent.1 h).elim
                  (fun ⟨h1, _⟩ => absurd h1 (hnot1 (Or.inr (Or.inr ⟨m, rfl⟩)))) And.left⟩)
          exact (ih h₂ hcond2
            (fun m hm => hnoF m (Clause.mem_resolvent.2 (Or.inr ⟨hm, by simp⟩))) j).imp
            (fun hf => Clause.mem_resolvent.2 (Or.inr ⟨hf, by simp [hjm]⟩))
            (Or.imp (fun hxt => Clause.mem_resolvent.2 (Or.inr ⟨hxt, by simp⟩))
              (fun hxf => Clause.mem_resolvent.2 (Or.inr ⟨hxf, by simp⟩)))
      | x r => simp [kbkf_isEx_x] at hpex
      | d r | e r => exact hlift_de (by simp) (by simp)
    · exact ih hc' hcond hnoF j
  | univRed u _ hc_in hu hred ih =>
    intro c hc hcond hnoF j
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hne_u : u ≠ KBKFVar.x ⟨j.val, by have := j.isLt; omega⟩ := fun hu_eq => by
        rw [hu_eq] at hred
        have hj_lt := j.isLt
        rcases hcond with h | h | ⟨m, h⟩
        · have hlev := hred (.d last, true) (List.mem_filter.1 h).1 (kbkf_isEx_d last)
          simp only [kbkf_level_d, kbkf_level_x, last] at hlev; omega
        · have hlev := hred (.e last, true) (List.mem_filter.1 h).1 (kbkf_isEx_e last)
          simp only [kbkf_level_e, kbkf_level_x, last] at hlev; omega
        · have hlev := hred (.f m, false) (List.mem_filter.1 h).1 (kbkf_isEx_f m)
          simp only [kbkf_level_f, kbkf_level_x] at hlev; omega
      have hnot_f : ∀ m : Fin n, KBKFVar.f m ≠ u := fun m h => by
        rw [← h] at hu; simp [PCNF.isAll, kbkfPCNF, kbkf_quantOf?_f m] at hu
      exact (ih hc_in (hcond.imp (fun h => (List.mem_filter.1 h).1)
          (Or.imp (fun h => (List.mem_filter.1 h).1) fun ⟨m, h⟩ => ⟨m, (List.mem_filter.1 h).1⟩))
          (fun m hm => hnoF m (List.mem_filter.2 ⟨hm, decide_eq_true (hnot_f m)⟩)) j).imp
        (fun hf => List.mem_filter.2 ⟨hf, decide_eq_true (hnot_f _)⟩)
        (Or.imp (fun hxt => List.mem_filter.2 ⟨hxt, decide_eq_true hne_u.symm⟩)
          (fun hxf => List.mem_filter.2 ⟨hxf, decide_eq_true hne_u.symm⟩))
    · exact ih hc' hcond hnoF j

private def kbkfGoodDE {n : ℕ} (w : Fin (n - 1) → Bool) (i : Fin (n - 1)) : KBKFVar n :=
  kbkfDE (w i) ⟨i.val, by omega⟩

private def kbkfSegGood {n : ℕ} (w : Fin (n - 1) → Bool) (a b : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  ∀ j : Fin (n - 1), a ≤ j.val → j.val < b → (.x ⟨j.val, by omega⟩, w j) ∈ c

private def kbkfHasBadLT {n : ℕ} (w : Fin (n - 1) → Bool) (k : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  ∃ j : Fin (n - 1), j.val < k ∧ (.x ⟨j.val, by omega⟩, !(w j)) ∈ c

private def kbkfFrontierTail {n : ℕ} (hn : 0 < n) (w : Fin (n - 1) → Bool) (start : ℕ)
    (c : Clause (KBKFVar n)) : Prop :=
  (∃ i : Fin (n - 1), start ≤ i.val ∧ (kbkfGoodDE w i, false) ∈ c ∧ kbkfSegGood w start i.val c) ∨
  ((.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) ∈ c ∧
    (.e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) ∈ c ∧ kbkfSegGood w start (n - 1) c) ∨
  (∃ pol : Bool,
    (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) ∈ c ∧
    (.x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, !pol) ∈ c ∧
    (∃ m : Fin n, (.f m, false) ∈ c) ∧ kbkfSegGood w start (n - 1) c)

private theorem kbkfFrontierTail_mono {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {a b : ℕ} {c : Clause (KBKFVar n)} (hab : a ≤ b) (hseg : kbkfSegGood w a b c)
    (htail : kbkfFrontierTail hn w b c) : kbkfFrontierTail hn w a c := by
  have combine : ∀ {m : ℕ}, b ≤ m → kbkfSegGood w b m c → kbkfSegGood w a m c :=
    fun _ hbm j haj hjm => if hjb : j.val < b then hseg j haj hjb else hbm j (by omega) hjm
  rcases htail with ⟨i, hbi, hgi, hsi⟩ | ⟨hd, he, hs⟩ | ⟨pol, hde, hx, hf, hs⟩
  · exact Or.inl ⟨i, Nat.le_trans hab hbi, hgi, combine hbi hsi⟩
  · by_cases hbn : b ≤ n - 1
    · exact Or.inr (Or.inl ⟨hd, he, combine hbn hs⟩)
    · exact Or.inr (Or.inl ⟨hd, he, fun j haj hjn => hseg j haj (by omega)⟩)
  · by_cases hbn : b ≤ n - 1
    · exact Or.inr (Or.inr ⟨pol, hde, hx, hf, combine hbn hs⟩)
    · exact Or.inr (Or.inr ⟨pol, hde, hx, hf, fun j haj hjn => hseg j haj (by omega)⟩)

private theorem kbkfFrontierTail_univRed {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {start : ℕ} {c : Clause (KBKFVar n)} {u : KBKFVar n}
    (hu : (kbkfPCNF n).isAll u = true)
    (hred : ∀ l ∈ c, (kbkfPCNF n).isEx l.1 = true →
      (kbkfPCNF n).level l.1 < (kbkfPCNF n).level u)
    (htail : kbkfFrontierTail hn w start c) :
    kbkfFrontierTail hn w start (c.filter fun l => decide (l.1 ≠ u)) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, u = .x k := by
    cases u with
    | d i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).1] at hu
    | e i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.1] at hu
    | x i => exact ⟨i, rfl⟩
    | f j => simp [PCNF.isAll, kbkfPCNF, kbkf_quantOf?_f j] at hu
  rcases htail with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨pol, hde, hx, ⟨m, hm⟩, hseg⟩
  · have hlev := hred (kbkfGoodDE w i, false) hgi (kbkf_isEx_de (w i) ⟨i.val, by omega⟩)
    simp only [kbkfGoodDE, kbkf_level_de, kbkf_level_x] at hlev
    refine Or.inl ⟨i, hsi, List.mem_filter.2 ⟨hgi, decide_eq_true (kbkfDE_ne_x (w i) _ k)⟩,
      fun j haj hji => List.mem_filter.2 ⟨hseg j haj hji, decide_eq_true ?_⟩⟩
    intro hjk
    have hjk' := congrArg Fin.val (KBKFVar.x.inj hjk)
    dsimp at hjk'
    omega
  · have hlev := hred (.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) hd
      (kbkf_isEx_d _)
    simp only [kbkf_level_d, kbkf_level_x] at hlev
    refine Or.inr (Or.inl ⟨List.mem_filter.2 ⟨hd, decide_eq_true (by simp)⟩,
      List.mem_filter.2 ⟨he, decide_eq_true (by simp)⟩,
      fun j haj hjn => List.mem_filter.2 ⟨hseg j haj hjn, decide_eq_true ?_⟩⟩)
    intro hjk
    have hjk' := congrArg Fin.val (KBKFVar.x.inj hjk)
    dsimp at hjk'
    omega
  · have hlev := hred (.f m, false) hm (kbkf_isEx_f m)
    simp only [kbkf_level_f, kbkf_level_x] at hlev
    omega

private theorem kbkf_exhaustX_resolvent {n : ℕ} (hn : 0 < n) {ls : List (Clause (KBKFVar n))}
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c : Clause (KBKFVar n)} (hc_mem : c ∈ ls)
    (hnt : CNF.isTautClause c = false)
    (hseg : kbkfSegGood w start (n - 1) c)
    (hallX : ∀ j : Fin (n - 1),
      (.x ⟨j.val, by omega⟩, true) ∈ c ∨ (.x ⟨j.val, by omega⟩, false) ∈ c) :
    kbkfHasBadLT w start c := by
  by_contra hnot
  apply hno
  refine ⟨c, hc_mem, fun j => ?_⟩
  rcases hallX j with hxt | hxf
  · cases hwj : w j
    · by_cases hjk : j.val < start
      · exact absurd ⟨j, hjk, by simpa [hwj] using hxt⟩ hnot
      · exact absurd (kbkf_absurd_taut hnt (hseg j (by omega) j.isLt) (by simpa [hwj] using hxt))
          False.elim
    · exact hxt
  · cases hwj : w j
    · exact hxf
    · by_cases hjk : j.val < start
      · exact absurd ⟨j, hjk, by simpa [hwj] using hxf⟩ hnot
      · exact absurd (kbkf_absurd_taut hnt (hseg j (by omega) j.isLt) (by simpa [hwj] using hxf))
          False.elim

private theorem kbkf_frontier_resolvent_lastDE {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} (h₁ : c₁ ∈ ls) (_h₂ : c₂ ∈ ls)
    (pol : Bool)
    (hv₁ : (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true) ∈ c₁)
    (hv₂ : (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, false) ∈ c₂)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))
      = false)
    (hmem : c₁.resolvent c₂ (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ∈ ls)
    (htail₂ : kbkfFrontierTail hn w start c₂) :
    kbkfFrontierTail hn w start
        (c₁.resolvent c₂ (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)) ∨
      kbkfHasBadLT w start
        (c₁.resolvent c₂ (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let p := kbkfDE pol last
  let c := c₁.resolvent c₂ p
  have hx_ne : ∀ (k : Fin n) (b₁ b₂ : Bool), (KBKFVar.x k, b₁) ≠ (p, b₂) :=
    fun k _ _ h => kbkf_x_ne_de pol last k (Prod.mk.inj h).1
  have hf_ne : ∀ (m : Fin n) (b₁ b₂ : Bool), (KBKFVar.f m, b₁) ≠ (p, b₂) :=
    fun m _ _ h => kbkfDE_ne_f pol last m (Prod.mk.inj h).1.symm
  have hnoF₁ : ∀ m : Fin n, (.f m, true) ∉ c₁ := fun m hm => by
    have hpsome : (kbkfExIdx p).isSome := by simp [p, kbkfExIdx_de]
    have hfm : (kbkfExIdx (.f m)).isSome := by simp [kbkfExIdx]
    have heq := (kbkf_uniquePosEx hn hpf h₁).1 p (.f m) hpsome hfm hv₁ hm
    exact kbkfDE_ne_f pol last m heq
  have seg_from_c2 : kbkfSegGood w start (n - 1) c₂ → kbkfSegGood w start (n - 1) c :=
    fun hs j haj hjn => Clause.mem_resolvent.2 (Or.inr ⟨hs j haj hjn, hx_ne _ _ _⟩)
  by_cases hexF : ∃ m : Fin n, (.f m, false) ∈ c₁
  · obtain ⟨m, hm⟩ := hexF
    have hx1 : (KBKFVar.x last, pol) ∈ c₁ :=
      kbkf_hasX_of_posDE hn hpf h₁ pol last hv₁ ⟨.f m, false, n, hm, rfl, Nat.sub_lt hn one_pos⟩
    have hx_c : (KBKFVar.x last, pol) ∈ c :=
      Clause.mem_resolvent.2 (Or.inl ⟨hx1, hx_ne _ _ _⟩)
    have hf_c : (KBKFVar.f m, false) ∈ c :=
      Clause.mem_resolvent.2 (Or.inl ⟨hm, hf_ne m false true⟩)
    rcases htail₂ with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨pol₂, hde₂, hx₂, _, hseg⟩
    · refine Or.inl (Or.inl ⟨i, hsi, Clause.mem_resolvent.2 (Or.inr ⟨hgi, fun h => ?_⟩),
        fun j haj hji => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hji, hx_ne _ _ _⟩)⟩)
      have heq := congrArg Fin.val (kbkfDE_eq_iff.1 (Prod.mk.inj h).1).2
      dsimp [last] at heq
      have hi := i.isLt
      omega
    · have hother : (kbkfDE (!pol) last, false) ∈ c₂ := by
        cases pol
        · exact hd
        · exact he
      have hother_c : (kbkfDE (!pol) last, false) ∈ c :=
        Clause.mem_resolvent.2 (Or.inr ⟨hother, fun h => by
          have hb := (kbkfDE_eq_iff.1 (Prod.mk.inj h).1).1
          cases pol <;> simp at hb⟩)
      have hx_c' : (KBKFVar.x last, !(!pol)) ∈ c := by cases pol <;> exact hx_c
      exact Or.inl (Or.inr (Or.inr ⟨!pol, hother_c, hx_c', ⟨m, hf_c⟩, seg_from_c2 hseg⟩))
    · by_cases hpol : pol₂ = pol
      · subst hpol
        have hx2_c : (KBKFVar.x last, !pol₂) ∈ c :=
          Clause.mem_resolvent.2 (Or.inr ⟨hx₂, hx_ne _ _ _⟩)
        exact absurd (kbkf_absurd_taut hnt hx_c hx2_c) False.elim
      · have hde2_c : (kbkfDE pol₂ last, false) ∈ c :=
          Clause.mem_resolvent.2 (Or.inr ⟨hde₂, fun h =>
            hpol (kbkfDE_eq_iff.1 (Prod.mk.inj h).1).1⟩)
        have hx2_c : (KBKFVar.x last, !pol₂) ∈ c :=
          Clause.mem_resolvent.2 (Or.inr ⟨hx₂, hx_ne _ _ _⟩)
        exact Or.inl (Or.inr (Or.inr ⟨pol₂, hde2_c, hx2_c, ⟨m, hf_c⟩, seg_from_c2 hseg⟩))
  · push Not at hexF
    have hcond1 : (.d last, true) ∈ c₁ ∨ (.e last, true) ∈ c₁ ∨
        ∃ m : Fin n, (.f m, false) ∈ c₁ := by
      cases pol
      · exact Or.inr (Or.inl hv₁)
      · exact Or.inl hv₁
    have hinv1 := kbkf_invB hn hpf h₁ hcond1 hnoF₁
    have hallX : ∀ j : Fin (n - 1),
        (.x ⟨j.val, by omega⟩, true) ∈ c ∨ (.x ⟨j.val, by omega⟩, false) ∈ c := by
      intro j
      rcases hinv1 j with hf | hxt | hxf
      · exact absurd hf (hexF ⟨j.val, by omega⟩)
      · exact Or.inl (Clause.mem_resolvent.2 (Or.inl ⟨hxt, hx_ne _ _ _⟩))
      · exact Or.inr (Clause.mem_resolvent.2 (Or.inl ⟨hxf, hx_ne _ _ _⟩))
    rcases htail₂ with ⟨i, hsi, hgi, hseg⟩ | ⟨_, _, hseg⟩ | ⟨_, _, _, _, hseg⟩
    · have hne_good : kbkfGoodDE w i ≠ p := fun h => by
        have heq := congrArg Fin.val (kbkfDE_eq_iff.1 h).2
        dsimp [last] at heq
        have hi := i.isLt
        omega
      exact Or.inl (Or.inl ⟨i, hsi, Clause.mem_resolvent.2 (Or.inr ⟨hgi, fun h =>
          hne_good (Prod.mk.inj h).1⟩),
        fun j haj hji => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hji, hx_ne _ _ _⟩)⟩)
    · exact Or.inr (kbkf_exhaustX_resolvent hn hno hmem hnt (seg_from_c2 hseg) hallX)
    · exact Or.inr (kbkf_exhaustX_resolvent hn hno hmem hnt (seg_from_c2 hseg) hallX)

private theorem kbkf_frontier_resolvent_f {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
    (m₀ : Fin n) (hv₁ : (.f m₀, true) ∈ c₁) (hv₂ : (.f m₀, false) ∈ c₂)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ (.f m₀)) = false)
    (hmem : c₁.resolvent c₂ (.f m₀) ∈ ls)
    (htail₂ : kbkfFrontierTail hn w start c₂) :
    kbkfFrontierTail hn w start (c₁.resolvent c₂ (.f m₀)) ∨
      kbkfHasBadLT w start (c₁.resolvent c₂ (.f m₀)) := by
  let c := c₁.resolvent c₂ (.f m₀)
  rcases htail₂ with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨pol, hde, hx, ⟨_, _⟩, hseg⟩
  · refine Or.inl (Or.inl ⟨i, hsi,
      Clause.mem_resolvent.2 (Or.inr ⟨hgi, fun h => kbkfDE_ne_f (w i) _ m₀ (Prod.mk.inj h).1⟩),
      fun j haj hji => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hji, by simp⟩)⟩)
  · refine Or.inl (Or.inr (Or.inl ⟨Clause.mem_resolvent.2 (Or.inr ⟨hd, by simp⟩),
      Clause.mem_resolvent.2 (Or.inr ⟨he, by simp⟩),
      fun j haj hjn => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hjn, by simp⟩)⟩))
  · by_cases hexOther : ∃ m' : Fin n, m' ≠ m₀ ∧ (.f m', false) ∈ c₂
    · obtain ⟨m', hm'ne, hm'⟩ := hexOther
      refine Or.inl (Or.inr (Or.inr ⟨pol,
        Clause.mem_resolvent.2 (Or.inr ⟨hde, fun h => kbkfDE_ne_f pol _ m₀ (Prod.mk.inj h).1⟩),
        Clause.mem_resolvent.2 (Or.inr ⟨hx, by simp⟩),
        ⟨m', Clause.mem_resolvent.2 (Or.inr ⟨hm', by simp [hm'ne]⟩)⟩,
        fun j haj hjn => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hjn, by simp⟩)⟩))
    · push Not at hexOther
      have hnoF₂ : ∀ m' : Fin n, (.f m', true) ∉ c₂ := fun m' hm' => by
        have hlt := (kbkf_uniquePosEx hn hpf h₂).2 (.f m') (.f m₀) n n rfl rfl hm' hv₂
        omega
      have hinv2 := kbkf_invB hn hpf h₂ (Or.inr (Or.inr ⟨m₀, hv₂⟩)) hnoF₂
      have hc1F := kbkf_invA hn hpf h₁ m₀ hv₁
      have hallX : ∀ j : Fin (n - 1),
          (.x ⟨j.val, by omega⟩, true) ∈ c ∨ (.x ⟨j.val, by omega⟩, false) ∈ c := by
        intro j
        by_cases hjm : (⟨j.val, by omega⟩ : Fin n) = m₀
        · rcases hc1F with hF | hF
          · left; refine Clause.mem_resolvent.2 (Or.inl ⟨?_, by simp⟩)
            rw [hF, hjm]; simp [kbkfFClause]
          · right; refine Clause.mem_resolvent.2 (Or.inl ⟨?_, by simp⟩)
            rw [hF, hjm]; simp [kbkfFClause]
        · rcases hinv2 j with hf | hxt | hxf
          · exact absurd hf (hexOther ⟨j.val, by omega⟩ hjm)
          · exact Or.inl (Clause.mem_resolvent.2 (Or.inr ⟨hxt, by simp⟩))
          · exact Or.inr (Clause.mem_resolvent.2 (Or.inr ⟨hxf, by simp⟩))
      have hseg_c : kbkfSegGood w start (n - 1) c :=
        fun j haj hjn => Clause.mem_resolvent.2 (Or.inr ⟨hseg j haj hjn, by simp⟩)
      exact Or.inr (kbkf_exhaustX_resolvent hn hno hmem hnt hseg_c hallX)

private theorem kbkfFrontierTail_resolvent_c1 {n : ℕ} {hn : 0 < n} {w : Fin (n - 1) → Bool}
    {t : ℕ} {c₁ c₂ : Clause (KBKFVar n)} {p : KBKFVar n}
    (hpex : (kbkfPCNF n).isEx p = true) (htail : kbkfFrontierTail hn w t c₁) :
    kbkfFrontierTail hn w t (c₁.resolvent c₂ p) := by
  have keepNeg : ∀ {v : KBKFVar n}, (v, false) ∈ c₁ → (v, false) ∈ c₁.resolvent c₂ p :=
    fun hv => Clause.mem_resolvent.2 (Or.inl ⟨hv, by simp⟩)
  have keepX : ∀ {v : KBKFVar n} {b : Bool} {k : Fin n}, v = .x k →
      (v, b) ∈ c₁ → (v, b) ∈ c₁.resolvent c₂ p := by
    intro v b k hvk hv
    refine Clause.mem_resolvent.2 (Or.inl ⟨hv, fun h => ?_⟩)
    rw [hvk] at h
    cases (Prod.mk.inj h).1
    simp [kbkf_isEx_x] at hpex
  rcases htail with ⟨i, hsi, hgi, hseg⟩ | ⟨hd, he, hseg⟩ | ⟨pol, hde, hx, ⟨m, hm⟩, hseg⟩
  · exact Or.inl ⟨i, hsi, keepNeg hgi, fun j haj hji => keepX rfl (hseg j haj hji)⟩
  · exact Or.inr (Or.inl ⟨keepNeg hd, keepNeg he, fun j haj hjn => keepX rfl (hseg j haj hjn)⟩)
  · exact Or.inr (Or.inr ⟨pol, keepNeg hde, keepX rfl hx, ⟨m, keepNeg hm⟩,
      fun j haj hjn => keepX rfl (hseg j haj hjn)⟩)

private theorem kbkf_frontier_resolvent_step {n : ℕ} (hn : 0 < n)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    {w : Fin (n - 1) → Bool}
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c)
    {start : ℕ} {c₁ c₂ : Clause (KBKFVar n)} {p : KBKFVar n}
    (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hpex : (kbkfPCNF n).isEx p = true)
    (hv₁ : (p, true) ∈ c₁) (hv₂ : (p, false) ∈ c₂)
    (hnt : CNF.isTautClause (c₁.resolvent c₂ p) = false)
    (hmem : c₁.resolvent c₂ p ∈ ls)
    (htail₂ : kbkfFrontierTail hn w start c₂)
    (ih_gt : ∀ i : Fin (n - 1), start ≤ i.val → p = kbkfGoodDE w i →
      kbkfFrontierTail hn w i.val c₁ ∨ kbkfHasBadLT w i.val c₁) :
    kbkfFrontierTail hn w start (c₁.resolvent c₂ p) ∨
      kbkfHasBadLT w start (c₁.resolvent c₂ p) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let c := c₁.resolvent c₂ p
  have keepX2 : ∀ {j : Fin (n - 1)} {b : Bool}, (.x ⟨j.val, by omega⟩, b) ∈ c₂ →
      (.x ⟨j.val, by omega⟩, b) ∈ c := by
    intro j b hj
    refine Clause.mem_resolvent.2 (Or.inr ⟨hj, fun h => ?_⟩)
    cases (Prod.mk.inj h).1
    simp [kbkf_isEx_x] at hpex
  have keepX1 : ∀ {j : Fin (n - 1)} {b : Bool}, (.x ⟨j.val, by omega⟩, b) ∈ c₁ →
      (.x ⟨j.val, by omega⟩, b) ∈ c := by
    intro j b hj
    refine Clause.mem_resolvent.2 (Or.inl ⟨hj, fun h => ?_⟩)
    cases (Prod.mk.inj h).1
    simp [kbkf_isEx_x] at hpex
  rcases htail₂ with ⟨i', hsi', hgi', hseg'⟩ | ⟨hd', he', hseg'⟩ |
      ⟨pol', hde', hx', ⟨m', hm'⟩, hseg'⟩
  · by_cases hpi : p = kbkfGoodDE w i'
    · rcases ih_gt i' hsi' hpi with htail1 | ⟨j, hji', hjbad1⟩
      · have hseg_c : kbkfSegGood w start i'.val c := fun j haj hji => keepX2 (hseg' j haj hji)
        exact Or.inl (kbkfFrontierTail_mono hsi' hseg_c
          (kbkfFrontierTail_resolvent_c1 hpex htail1))
      · have hjbad_c : (.x ⟨j.val, by omega⟩, !(w j)) ∈ c := keepX1 hjbad1
        by_cases hjk : j.val < start
        · exact Or.inr ⟨j, hjk, hjbad_c⟩
        · exact absurd (kbkf_absurd_taut hnt (keepX2 (hseg' j (by omega) hji')) hjbad_c) False.elim
    · refine Or.inl (Or.inl ⟨i', hsi', Clause.mem_resolvent.2 (Or.inr ⟨hgi', fun h =>
        hpi (Prod.mk.inj h).1.symm⟩), fun j haj hji => keepX2 (hseg' j haj hji)⟩)
  · by_cases hpd : p = .d last
    · subst hpd
      exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ h₂ true hv₁ hv₂ hnt hmem
        (Or.inr (Or.inl ⟨hd', he', hseg'⟩))
    · by_cases hpe : p = .e last
      · subst hpe
        exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ h₂ false hv₁ hv₂ hnt hmem
          (Or.inr (Or.inl ⟨hd', he', hseg'⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨
          Clause.mem_resolvent.2 (Or.inr ⟨hd', fun h => hpd (Prod.mk.inj h).1.symm⟩),
          Clause.mem_resolvent.2 (Or.inr ⟨he', fun h => hpe (Prod.mk.inj h).1.symm⟩),
          fun j haj hjn => keepX2 (hseg' j haj hjn)⟩))
  · by_cases hpde : p = kbkfDE pol' last
    · subst hpde
      exact kbkf_frontier_resolvent_lastDE hn hpf hno h₁ h₂ pol' hv₁ hv₂ hnt hmem
        (Or.inr (Or.inr ⟨pol', hde', hx', ⟨m', hm'⟩, hseg'⟩))
    · by_cases hpfm : p = .f m'
      · subst hpfm
        exact kbkf_frontier_resolvent_f hn hpf hno h₁ h₂ m' hv₁ hv₂ hnt hmem
          (Or.inr (Or.inr ⟨pol', hde', hx', ⟨m', hm'⟩, hseg'⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨pol',
          Clause.mem_resolvent.2 (Or.inr ⟨hde', fun h => hpde (Prod.mk.inj h).1.symm⟩),
          Clause.mem_resolvent.2 (Or.inr ⟨hx', fun h => by
            cases (Prod.mk.inj h).1; simp [kbkf_isEx_x] at hpex⟩),
          ⟨m', Clause.mem_resolvent.2 (Or.inr ⟨hm', fun h => hpfm (Prod.mk.inj h).1.symm⟩)⟩,
          fun j haj hjn => keepX2 (hseg' j haj hjn)⟩))

private theorem kbkf_strongGood_aux {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n - 1) → Bool) :
    ∀ d : ℕ, ∀ k : Fin (n - 1), n - 1 - k.val ≤ d →
      ∀ {ls : List (Clause (KBKFVar n))}, (kbkfPCNF n).IsProof false ls →
        (¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c) →
        ∀ c ∈ ls, (kbkfGoodDE w k, true) ∈ c →
          kbkfFrontierTail (Nat.lt_of_lt_of_le zero_lt_two hn2) w k.val c ∨
            kbkfHasBadLT w k.val c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le zero_lt_two hn2
  have hno_tail : ∀ {a : Clause (KBKFVar n)} {ls' : List (Clause (KBKFVar n))},
      (¬ ∃ c ∈ a :: ls', ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c) →
      ¬ ∃ c ∈ ls', ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c :=
    fun h ⟨x, hx, hall⟩ => h ⟨x, List.mem_cons_of_mem _ hx, hall⟩
  intro d
  induction d with
  | zero => exact fun k hk => by omega
  | succ d ih_d =>
    intro k hk ls hpf hno c hc hgk
    by_cases hkd : n - 1 - k.val ≤ d
    · exact ih_d k hkd hpf hno c hc hgk
    induction hpf generalizing c with
    | nil => simp at hc
    | axiom_ _ hc_mat _ ih_pf =>
      rcases List.mem_cons.1 hc with rfl | hc''
      · rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
          ⟨pol, j, rfl⟩
        · simp [kbkfRoot, hn] at hgk
        · simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            and_true, Bool.true_eq_false, and_false, or_false] at hgk
          rcases hgk with h | ⟨h, _⟩
          · obtain ⟨hpol, hi⟩ := kbkfDE_eq_iff.1 h
            have hik : i = k := Fin.ext (Fin.ext_iff.1 hi).symm
            rw [hik]
            have hxn : (.x ⟨k.val, by omega⟩, w k) ∈ kbkfTrans pol k := by
              simp [kbkfTrans, hpol]
            by_cases hlast : k.val + 1 = n - 1
            · have hi1 : (⟨k.val + 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
                Fin.ext hlast
              exact Or.inl (Or.inr (Or.inl ⟨
                hi1 ▸ (by simp [kbkfTrans] : (KBKFVar.d ⟨k.val + 1, by omega⟩, false) ∈ _),
                hi1 ▸ (by simp [kbkfTrans] : (KBKFVar.e ⟨k.val + 1, by omega⟩, false) ∈ _),
                fun j hkj hjn => (Fin.ext (by omega) : j = k) ▸ hxn⟩))
            · let k1 : Fin (n - 1) := ⟨k.val + 1, by omega⟩
              have hk1_mem : (kbkfGoodDE w k1, false) ∈ kbkfTrans pol k := by
                cases hw1 : w k1 <;> simp [kbkfGoodDE, kbkfDE, hw1, kbkfTrans, k1]
              exact Or.inl (Or.inl ⟨k1, by simp [k1], hk1_mem,
                fun j hkj hjk1 => (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hjk1) hkj) : j = k) ▸
                  hxn⟩)
          · exact absurd h (kbkfDE_ne_x (w k) _ _)
        · simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, Prod.mk.injEq, and_true] at hgk
          rcases hgk with (h | ⟨h, _⟩) | ⟨_, _, _, h⟩
          · have heq := congrArg Fin.val (kbkfDE_eq_iff.1 h).2
            have := k.isLt
            dsimp at heq
            omega
          · exact absurd h (kbkfDE_ne_x (w k) _ _)
          · exact Bool.noConfusion h
        · simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            and_true] at hgk
          rcases hgk with h | ⟨h, _⟩
          · exact absurd h (kbkfDE_ne_f (w k) _ _)
          · exact absurd h (kbkfDE_ne_x (w k) _ _)
      · exact ih_pf (hno_tail hno) c hc'' hgk
    | resolvent p h0 h₁ h₂ hp hv₁ hv₂ hnt ih_pf =>
      rcases List.mem_cons.1 hc with rfl | hc''
      · have hpex : (kbkfPCNF n).isEx p = true := hp.elim id fun ⟨h, _⟩ => by simp at h
        have hpsome : (kbkfExIdx p).isSome := (kbkfExIdx_eq_some_iff_isEx p).2 hpex
        have hg_val : kbkfExIdx (kbkfGoodDE w k) = some k.val :=
          kbkfExIdx_de (w k) ⟨k.val, by omega⟩
        rcases Clause.mem_resolvent.1 hgk with ⟨h1g, h1ne⟩ | ⟨hg2, _⟩
        · exact absurd rfl ((kbkf_uniquePosEx hn h0 h₁).1 _ p (by simp [hg_val]) hpsome h1g hv₁ ▸
            h1ne)
        · rcases ih_pf (hno_tail hno) _ h₂ hg2 with htail2 | ⟨j, hjk, hjbad⟩
          · refine kbkf_frontier_resolvent_step hn (h0.resolvent p h₁ h₂ hp hv₁ hv₂ hnt) hno
              (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂) hpex hv₁ hv₂ hnt
              List.mem_cons_self htail2 fun i _ hpi => ?_
            subst hpi
            have hlt : k.val < i.val := (kbkf_uniquePosEx hn h0 h₂).2 _ _ k.val i.val hg_val
              (kbkfExIdx_de (w i) ⟨i.val, by omega⟩) hg2 hv₂
            exact ih_d i (by omega) h0 (hno_tail hno) _ h₁ hv₁
          · refine Or.inr ⟨j, hjk, Clause.mem_resolvent.2 (Or.inr ⟨hjbad, fun h => ?_⟩)⟩
            cases (Prod.mk.inj h).1
            simp [kbkf_isEx_x] at hpex
      · exact ih_pf (hno_tail hno) c hc'' hgk
    | univRed u _ hc_in hu hred ih_pf =>
      rcases List.mem_cons.1 hc with rfl | hc''
      · have hgk_in := (List.mem_filter.1 hgk).1
        rcases ih_pf (hno_tail hno) _ hc_in hgk_in with htail | ⟨j, hjk, hjbad⟩
        · exact Or.inl (kbkfFrontierTail_univRed hu hred htail)
        · refine Or.inr ⟨j, hjk, List.mem_filter.2 ⟨hjbad, decide_eq_true fun hu_eq => ?_⟩⟩
          rw [← hu_eq] at hred
          have hlev := hred (kbkfGoodDE w k, true) hgk_in (kbkf_isEx_de (w k) ⟨k.val, by omega⟩)
          simp only [kbkfGoodDE, kbkf_level_de, kbkf_level_x] at hlev
          omega
      · exact ih_pf (hno_tail hno) c hc'' hgk

private theorem kbkf_rInv_aux {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n - 1) → Bool)
    {ls : List (Clause (KBKFVar n))} (hpf : (kbkfPCNF n).IsProof false ls)
    (hno : ¬ ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c) :
    ∀ c ∈ ls, (∀ v, (kbkfExIdx v).isSome → (v, true) ∉ c) →
      kbkfFrontierTail (Nat.lt_of_lt_of_le zero_lt_two hn2) w 0 c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le zero_lt_two hn2
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  induction hpf with
  | nil => intro _ hc; simp at hc
  | axiom_ _ hc_mat _ ih =>
    intro c hc hnopos
    rcases List.mem_cons.1 hc with rfl | hc'
    · rcases (kbkf_mem_matrix_pos_iff hn).1 hc_mat with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ |
        ⟨pol, j, rfl⟩
      · let i0 : Fin (n - 1) := ⟨0, by omega⟩
        have hmem0 : (kbkfGoodDE w i0, false) ∈ kbkfRoot n := by
          cases hw0 : w i0 <;> simp [kbkfGoodDE, kbkfDE, hw0, kbkfRoot, hn, i0]
        exact Or.inl ⟨i0, le_rfl, hmem0, fun j _ hj0 => by dsimp [i0] at hj0; omega⟩
      · exact absurd (hnopos (kbkfDE pol ⟨i.val, by omega⟩)
          (by simp [kbkfExIdx_de]) (by simp [kbkfTrans])) False.elim
      · exact absurd (hnopos (kbkfDE pol last)
          (by simp [kbkfExIdx_de]) (by simp [kbkfBottom, last])) False.elim
      · exact absurd (hnopos (.f j) (by simp [kbkfExIdx]) (by simp [kbkfFClause])) False.elim
    · exact ih (fun ⟨x, hx, hall⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) c hc' hnopos
  | resolvent p h0 h₁ h₂ hp hv₁ hv₂ hnt ih =>
    intro c hc hnopos
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hpex : (kbkfPCNF n).isEx p = true := by
        rcases hp with h | ⟨h, -⟩
        · exact h
        · simp at h
      have hpf_cur : (kbkfPCNF n).IsProof false (_ :: _) :=
        h0.resolvent p h₁ h₂ hp hv₁ hv₂ hnt
      have hres := kbkf_frontier_resolvent_step hn hpf_cur hno (List.mem_cons_of_mem _ h₁)
        (List.mem_cons_of_mem _ h₂) hpex hv₁ hv₂ hnt List.mem_cons_self
        (ih (fun ⟨x, hx, hall⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) _ h₂ fun v hv hv2 =>
          hnopos v hv (Clause.mem_resolvent.2 (Or.inr ⟨hv2, by simp⟩))) fun i _ hpi => by
            subst hpi
            exact kbkf_strongGood_aux hn2 w (n - 1) i (Nat.sub_le _ _) h0
              (fun ⟨x, hx, hall⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) _ h₁ hv₁
      rcases hres with htail | ⟨j, hj0, _⟩
      · exact htail
      · exact absurd hj0 (Nat.not_lt_zero _)
    · exact ih (fun ⟨x, hx, hall⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) c hc' hnopos
  | univRed u _ hc_in hu hred ih =>
    intro c hc hnopos
    rcases List.mem_cons.1 hc with rfl | hc'
    · refine kbkfFrontierTail_univRed hu hred (ih (fun ⟨x, hx, hall⟩ =>
          hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) _ hc_in fun v hv hvc => ?_)
      refine hnopos v hv (List.mem_filter.2 ⟨hvc, decide_eq_true ?_⟩)
      intro hvu
      change v = u at hvu
      rw [← hvu] at hu
      cases v with
      | d i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).1] at hu
      | e i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.1] at hu
      | x i => simp [kbkfExIdx] at hv
      | f j => simp [PCNF.isAll, kbkfPCNF, kbkf_quantOf?_f j] at hu
    · exact ih (fun ⟨x, hx, hall⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hall⟩) c hc' hnopos

/-- Every `Q-Resolution` refutation of `KBKF_n` has size at least `2 ^ (n - 1)` for `1 ≤ n`. -/
theorem kbkf_qRes_lowerBound (n s : ℕ) (hn : 1 ≤ n)
    (h : (kbkfPCNF n).RefutableInSize false s) : 2 ^ (n - 1) ≤ s := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  by_cases hn2 : 2 ≤ n
  · have hpick : ∀ w : Fin (n - 1) → Bool,
        ∃ c ∈ ls, ∀ j : Fin (n - 1), (.x ⟨j.val, by omega⟩, w j) ∈ c := by
      intro w
      by_contra hno
      have htail := kbkf_rInv_aux hn2 w hpf hno [] hnil (fun _ _ h => by simp at h)
      rcases htail with ⟨i, _, hmem, _⟩ | ⟨hd_mem, _, _⟩ | ⟨_, hde, _, _, _⟩
      · simp at hmem
      · simp at hd_mem
      · simp at hde
    classical
    let pick : (Fin (n - 1) → Bool) → Clause (KBKFVar n) := fun w =>
      Classical.choose (hpick w)
    have hcard : Fintype.card (Fin (n - 1) → Bool) ≤ ls.toFinset.card := by
      refine Finset.card_le_card_of_injOn pick (fun w _ => ?_) (fun w₁ _ w₂ _ heq => ?_)
      · exact List.mem_toFinset.2 (Classical.choose_spec (hpick w)).1
      · funext j
        have hw1 : (KBKFVar.x ⟨j.val, by omega⟩, w₁ j) ∈ pick w₁ :=
          (Classical.choose_spec (hpick w₁)).2 j
        have hw2 : (KBKFVar.x ⟨j.val, by omega⟩, w₂ j) ∈ pick w₂ :=
          (Classical.choose_spec (hpick w₂)).2 j
        rw [heq] at hw1
        by_contra hne
        have hopp : w₁ j = !(w₂ j) := by cases hb1 : w₁ j <;> cases hb2 : w₂ j <;> simp_all
        rw [hopp] at hw1
        exact kbkf_absurd_taut (hpf.isTautClause_eq_false
          (Classical.choose_spec (hpick w₂)).1) hw2 hw1
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact hcard.trans ((List.toFinset_card_le ls).trans hlen)
  · have hn1 : n = 1 := by omega
    subst hn1
    have hpos : 0 < ls.length := List.length_pos_of_ne_nil (by intro h0; subst h0; simp at hnil)
    exact (Nat.succ_le_of_lt hpos).trans hlen

/-- For every `n ≥ 8`, `KBKF_n` witnesses the strict separation `Q-Res ⊊ QU-Res`: `KBKF_n` has
`QU-Resolution` refutations of size at most `13 * n`, while every `Q-Resolution` refutation
requires size strictly greater than `13 * n` (at least `2 ^ (n - 1)`). -/
theorem qRes_lt_quRes_kbkf (n : ℕ) (hn : 8 ≤ n) :
    (kbkfPCNF n).RefutableInSize true (13 * n) ∧
    ∀ s, (kbkfPCNF n).RefutableInSize false s → 13 * n < s := by
  refine ⟨kbkf_quRes_upperBound n (by omega), fun s hs => ?_⟩
  have hlb := kbkf_qRes_lowerBound n s (by omega) hs
  have hgap : ∀ m : ℕ, 8 ≤ m → 13 * m < 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hpow : 128 ≤ 2 ^ (m - 1) := by
        calc 128 = 2 ^ (8 - 1) := by decide
          _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
  exact lt_of_lt_of_le (hgap n hn) hlb

end KBKF

end LowerBounds

end Cslib.Logic.PL.QBF
