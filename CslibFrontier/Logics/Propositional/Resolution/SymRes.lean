/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith

/-!
# Global Symmetry-Rule Resolution (`SymRes`) and Quadratic `PHP^{n+1}_n`

Propositional resolution augmented with Krishnamurthy's global variable-permutation symmetry rule
[Urquhart1999] [Krishnamurthy1985], defined directly as a `Cslib.Logic.PL.LineProof` system
extending `Cslib.Logic.PL.CNF.resolutionRules` with the unary symmetry rule
`Cslib.Logic.PL.CNF.symmetryRules`:

* A permutation `π : Equiv.Perm V` is a **global symmetry** of `φ` (`Cslib.Logic.PL.CNF.IsSymmetry`)
  when relabelling every clause of `φ` by `π` yields a clause of `φ` up to literal-set equality.
* `Cslib.Logic.PL.CNF.IsSymProof` is `LineProof (symResolutionRules φ) {c | c ∈ φ}`, so ordinary
  resolution proofs embed directly via `isProof_iff_lineProof` and `LineProof.mono_rules`
  (`Cslib.Logic.PL.CNF.IsProof.isSymProof`, `Cslib.Logic.PL.CNF.RefutableInSize.symRefutableInSize`)
  and soundness follows directly from `LineProof.holds` and `resolutionRules_sound`
  (`Cslib.Logic.PL.CNF.SymRefutableInSize.not_satisfiable`).
* **Support-rigid collapse** (`Cslib.Logic.PL.CNF.symRefutableInSize_iff_refutableInSize_of_rigid`):
  every line of a `SymRes` proof only mentions variables in `φ.vars`, so if every global symmetry
  of `φ` fixes all variables occurring in `φ.vars` (even if ambient unused variables can be
  permuted), every symmetry step is a no-op and `SymRes` refutation size coincides with ordinary
  resolution refutation size.
* **Quadratic upper bound on `PHP^{n+1}_n`**
  (`Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ`): this construction yields an explicit
  `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes` refutation of Lean's `CNF.pigeonhole (n + 1) n`
  (counting all proof lines, including axiom introductions, resolution steps, and symmetry
  applications, on the encoding with pigeon clauses and pairwise hole exclusions). Urquhart
  [Urquhart1999, §2 and §3 Theorem 3.2, pp. 178–180] formalizes the global variable-permutation
  symmetry rule and credits Krishnamurthy [Krishnamurthy1985] with the polynomial pigeonhole
  refutation, counting inferences on the bipartite perfect-matching CNF.

## Main definitions

* `Cslib.Logic.PL.CNF.IsSymmetry`: global variable-permutation symmetries of a CNF formula.
* `Cslib.Logic.PL.CNF.symmetryRules`, `Cslib.Logic.PL.CNF.symResolutionRules`: the unary
  global-symmetry rule set and the combined `SymRes` rule set.
* `Cslib.Logic.PL.CNF.IsSymProof`, `Cslib.Logic.PL.CNF.SymRefutableInSize`: `SymRes` proofs
  (as `LineProof` derivations) and line-bounded `SymRes` refutability.

## Main results

* `Cslib.Logic.PL.CNF.IsProof.isSymProof`,
  `Cslib.Logic.PL.CNF.RefutableInSize.symRefutableInSize`: ordinary resolution embeds into `SymRes`
  with identical line count.
* `Cslib.Logic.PL.CNF.SymRefutableInSize.not_satisfiable`: soundness of `SymRes`.
* `Cslib.Logic.PL.CNF.symRefutableInSize_iff_refutableInSize_of_rigid`: collapse of `SymRes` to
  ordinary resolution on formulas whose symmetries fix `φ.vars`.
* `Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ`: `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes`
  refutation upper bound for `CNF.pigeonhole (n + 1) n`.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [A. Urquhart, *The symmetry rule in propositional logic*][Urquhart1999]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-! ### Global symmetries and the `SymRes` proof system -/

/-- Global variable-permutation symmetry `π : Equiv.Perm V` preserving `φ` up to literal-set
equality on clauses. -/
@[expose] def IsSymmetry [DecidableEq V] (φ : CNF V) (π : Equiv.Perm V) : Prop :=
  ∀ c ∈ φ, ∃ d ∈ φ, (c.relabel π).toFinset = d.toFinset

/-- The unary global-symmetry inference rules for `φ`: from `c`, infer `c.relabel π` for any
global symmetry `π` of `φ`. -/
@[expose] def symmetryRules [DecidableEq V] (φ : CNF V) : Set (LineRule (Clause V)) :=
  {r | ∃ (c : Clause V) (π : Equiv.Perm V), φ.IsSymmetry π ∧ r = ⟨[c], c.relabel π⟩}

/-- The inference rules of global-symmetry resolution (`SymRes`) for `φ`: ordinary resolution
together with the unary global-symmetry rule. -/
@[expose] def symResolutionRules [DecidableEq V] (φ : CNF V) : Set (LineRule (Clause V)) :=
  resolutionRules V ∪ symmetryRules φ

/-- A global-symmetry resolution (`SymRes`) proof from `φ`, defined as a `LineProof` derivation over
`symResolutionRules φ`. -/
abbrev IsSymProof [DecidableEq V] (φ : CNF V) (ls : List (Clause V)) : Prop :=
  LineProof (symResolutionRules φ) {c | c ∈ φ} ls

/-- `φ` has a `SymRes` refutation of at most `s` lines (counting axiom introductions, resolution
steps, and global symmetry applications). -/
@[expose] def SymRefutableInSize [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, φ.IsSymProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-! ### Inclusion, soundness, and support-rigid collapse -/

/-- Ordinary resolution proofs are `SymRes` proofs. -/
theorem IsProof.isSymProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) : φ.IsSymProof ls :=
  (isProof_iff_lineProof.1 h).mono_rules Set.subset_union_left

/-- Ordinary resolution refutability within `s` lines implies `SymRes` refutability within `s`
lines. -/
theorem RefutableInSize.symRefutableInSize [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) : φ.SymRefutableInSize s :=
  let ⟨ls, hp, hnil, hlen⟩ := h
  ⟨ls, hp.isSymProof, hnil, hlen⟩

private theorem eval_comp_of_isSymmetry [DecidableEq V] {φ : CNF V} {π : Equiv.Perm V}
    (hπ : φ.IsSymmetry π) {σ : V → Bool} (hσ : φ.eval σ = true) :
    φ.eval (σ ∘ π) = true := by
  rw [eval_eq_true_iff] at hσ ⊢
  intro c hc
  obtain ⟨d, hd, hfin⟩ := hπ c hc
  rw [← Clause.eval_relabel, Clause.eval_eq_true_iff]
  obtain ⟨l, hld, hlσ⟩ := (Clause.eval_eq_true_iff σ d).1 (hσ d hd)
  exact ⟨l, List.mem_toFinset.1 (hfin ▸ List.mem_toFinset.2 hld), hlσ⟩

/-- **Soundness of `SymRes`**: a `SymRes`-refutable formula is unsatisfiable. -/
theorem SymRefutableInSize.not_satisfiable [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.SymRefutableInSize s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hp, hnil, -⟩ := h
  have hholds := hp.holds (Sem := fun c => ∀ τ, φ.eval τ = true → c.eval τ = true)
    (fun c hc τ hτ => (eval_eq_true_iff τ φ).1 hτ c hc)
    (fun r hr hp' τ hτ => by
      rcases hr with hr | ⟨c, π, hπ, rfl⟩
      · exact resolutionRules_sound hr fun p hp'' => hp' p hp'' τ hτ
      · rw [Clause.eval_relabel]
        exact hp' c List.mem_cons_self (τ ∘ π) (eval_comp_of_isSymmetry hπ hτ))
  simpa using hholds [] hnil σ hσ

private theorem IsSymmetry.map_mem_vars [DecidableEq V] {φ : CNF V} {π : Equiv.Perm V}
    (hπ : φ.IsSymmetry π) {v : V} (hv : v ∈ φ.vars) : π v ∈ φ.vars := by
  obtain ⟨c, hc, b, hvb⟩ := mem_vars.1 hv
  obtain ⟨d, hd, hfin⟩ := hπ c hc
  have hmem : (π v, b) ∈ c.relabel π := Clause.mem_relabel_iff.2 ⟨v, hvb, rfl⟩
  exact mem_vars.2 ⟨d, hd, b, List.mem_toFinset.1 (hfin ▸ List.mem_toFinset.2 hmem)⟩

private theorem IsSymProof.fst_mem_vars [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) {c : Clause V} (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ φ.vars := by
  have hholds := h.holds (Sem := fun d => ∀ x ∈ d, x.1 ∈ φ.vars)
    (fun d hd x hx => mem_vars.2 ⟨d, hd, x.2, hx⟩)
    (fun r hr hp' x hx => by
      rcases hr with ⟨c₁, c₂, v, -, -, rfl⟩ | ⟨c₀, π, hπ, rfl⟩
      · rcases Clause.mem_resolvent.1 hx with ⟨hx₁, -⟩ | ⟨hx₂, -⟩
        · exact hp' c₁ List.mem_cons_self x hx₁
        · exact hp' c₂ (List.mem_cons_of_mem _ List.mem_cons_self) x hx₂
      · obtain ⟨u, hu, heq⟩ := Clause.mem_relabel_iff.1 hx
        have hux : π u = x.1 := heq
        rw [← hux]
        exact hπ.map_mem_vars (hp' c₀ List.mem_cons_self (u, x.2) hu))
  exact hholds c hc l hl

/-- **Support-rigid collapse**: if every global symmetry of `φ` fixes all variables occurring in
`φ.vars`, then `SymRes` refutation size coincides with ordinary resolution refutation size. -/
theorem symRefutableInSize_iff_refutableInSize_of_rigid [DecidableEq V] {φ : CNF V} {s : ℕ}
    (hrigid : ∀ π : Equiv.Perm V, φ.IsSymmetry π → ∀ v ∈ φ.vars, π v = v) :
    φ.SymRefutableInSize s ↔ φ.RefutableInSize s := by
  refine ⟨?_, RefutableInSize.symRefutableInSize⟩
  have hstrip : ∀ {ls : List (Clause V)}, φ.IsSymProof ls →
      ∃ ls' : List (Clause V),
        φ.IsProof ls' ∧ ls'.length ≤ ls.length ∧ ∀ c ∈ ls, c ∈ ls' := by
    intro ls hp
    induction hp with
    | nil => exact ⟨[], .nil, le_rfl, by simp⟩
    | @hyp _ c _ hc ih =>
      obtain ⟨ls', hp', hlen', hsub⟩ := ih
      exact ⟨c :: ls', hp'.mem hc, Nat.succ_le_succ hlen',
        fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
          fun hx' => List.mem_cons_of_mem _ (hsub x hx')⟩
    | @step ls₀ r hp₀ hr hprem ih =>
      obtain ⟨ls', hp', hlen', hsub⟩ := ih
      rcases hr with ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ | ⟨c, π, hπ, rfl⟩
      · exact ⟨c₁.resolvent c₂ v :: ls',
          hp'.resolvent v (hsub c₁ (hprem c₁ List.mem_cons_self))
            (hsub c₂ (hprem c₂ (List.mem_cons_of_mem _ List.mem_cons_self))) hv₁ hv₂,
          Nat.succ_le_succ hlen',
          fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
            fun hx' => List.mem_cons_of_mem _ (hsub x hx')⟩
      · have hc : c ∈ ls₀ := hprem c List.mem_cons_self
        have hrel : c.relabel π = c := by
          unfold Clause.relabel
          rw [List.map_congr_left (g := id) fun l hl => ?_, List.map_id]
          rcases l with ⟨v, b⟩
          simp only [Prod.map_apply, id_eq, Prod.mk.injEq, and_true]
          exact hrigid π hπ v (IsSymProof.fst_mem_vars hp₀ hc hl)
        refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hrel]
          exact hsub c hc
        · exact hsub x hx
  rintro ⟨ls, hp, hnil, hlen⟩
  obtain ⟨ls', hp', hlen', hsub⟩ := hstrip hp
  exact ⟨ls', hp', hsub [] hnil, hlen'.trans hlen⟩

/-! ### Quadratic `SymRes` upper bound on `PHP^{n+1}_n` -/

private theorem symResolveStep [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) (v : V) {c₁ c₂ : Clause V} (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    φ.IsSymProof (c₁.resolvent c₂ v :: ls) :=
  h.step (Or.inl ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩) fun
    | _, .head _ => h₁
    | _, .tail _ (.head _) => h₂

private theorem symRuleStep [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) (π : Equiv.Perm V) (hπ : φ.IsSymmetry π) {c : Clause V} (hc : c ∈ ls) :
    φ.IsSymProof (c.relabel π :: ls) :=
  h.step (Or.inr ⟨c, π, hπ, rfl⟩) fun | _, .head _ => hc

private theorem isSymmetry_pigeonhole_prodCongr {m n : ℕ}
    (σP : Equiv.Perm (Fin m)) (σH : Equiv.Perm (Fin n)) :
    (pigeonhole m n).IsSymmetry (Equiv.prodCongr σP σH) := by
  intro c hc
  rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · refine ⟨pigeonClause n (σP i), mem_pigeonhole.2 (Or.inl ⟨σP i, rfl⟩), ?_⟩
    ext ⟨⟨p, h⟩, b⟩
    simp only [List.mem_toFinset, Clause.mem_relabel_iff, pigeonClause, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, Equiv.prodCongr_apply]
    constructor
    · rintro ⟨⟨p₀, h₀⟩, ⟨j₀, hij₀, rfl⟩, hmap⟩
      rcases Prod.mk.inj hij₀ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hmap with ⟨rfl, rfl⟩
      exact ⟨σH j₀, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨j₀, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨(i, σH.symm j₀), ⟨σH.symm j₀, rfl, rfl⟩,
        Prod.ext rfl (Equiv.apply_symm_apply σH j₀)⟩
  · have hne : σP i ≠ σP i' := fun h => hii'.ne (σP.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨holeClause (σP i) (σP i') (σH j),
        mem_pigeonhole.2 (Or.inr ⟨σP i, σP i', σH j, hlt, rfl⟩), ?_⟩
      ext l
      simp only [holeClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
        Equiv.prodCongr_apply, List.toFinset_cons, List.toFinset_nil]
    · refine ⟨holeClause (σP i') (σP i) (σH j),
        mem_pigeonhole.2 (Or.inr ⟨σP i', σP i, σH j, hgt, rfl⟩), ?_⟩
      ext l
      simp only [holeClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
        Equiv.prodCongr_apply, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert]
      tauto

private def IsPHPTailClause (n k : ℕ) (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k ≤ j.val ∧ l = ((i, j), true)

private def IsPHPHoleElim (n k : ℕ) (p₀ : Fin (n + 1)) (h : Fin n)
    (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, l = ((p₀, h), false) ∨
    ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)

private theorem php_sym_elim_hole (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {gk : Clause (Fin (n + 1) × Fin n)} (hgk_mem : gk ∈ ls) (hgk : IsPHPTailClause n k gk) :
    ∃ extA : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extA ++ ls) ∧ extA.length ≤ 2 * (k + 1) ∧
      ∃ hh₀ ∈ extA ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀ := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let h₀ : Fin n := ⟨k, hk⟩
  suffices ∀ r ≤ k + 1, ∃ extA : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extA ++ ls) ∧ extA.length ≤ 2 * r ∧
      ∃ d ∈ extA ++ ls, ∀ l ∈ d,
        l = ((p₀, h₀), false) ∨
        (∃ i : Fin (n + 1), r ≤ i.val ∧ i.val ≤ k ∧ l = ((i, h₀), true)) ∨
        (∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)) by
    obtain ⟨extA, hpA, hlenA, hh₀, hh₀_mem, hh₀_prop⟩ := this (k + 1) le_rfl
    refine ⟨extA, hpA, hlenA, hh₀, hh₀_mem, fun l hl => ?_⟩
    rcases hh₀_prop l hl with hneg | ⟨i, hri, hik, -⟩ | htail
    · exact Or.inl hneg
    · omega
    · exact Or.inr htail
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hp, Nat.zero_le _, gk, hgk_mem, fun l hl => ?_⟩
    obtain ⟨i, j, hik, hkj, rfl⟩ := hgk l hl
    by_cases hj : j.val = k
    · exact Or.inr (Or.inl ⟨i, Nat.zero_le _, hik, by rw [show j = h₀ from Fin.ext hj]⟩)
    · exact Or.inr (Or.inr ⟨i, j, hik, by omega, rfl⟩)
  | succ r ih =>
    obtain ⟨extA, hpA, hlenA, d, hd_mem, hd⟩ := ih (by omega)
    let i₀ : Fin (n + 1) := ⟨r, by omega⟩
    by_cases hmem : ((i₀, h₀), true) ∈ d
    · have hi₀_lt : i₀ < p₀ := by simp only [Fin.lt_def, i₀, p₀]; omega
      let ax := holeClause i₀ p₀ h₀
      have hax : ax ∈ pigeonhole (n + 1) n := mem_pigeonhole.2 (Or.inr ⟨i₀, p₀, h₀, hi₀_lt, rfl⟩)
      let d' := d.resolvent ax (i₀, h₀)
      refine ⟨d' :: ax :: extA,
        symResolveStep (hpA.hyp hax) (i₀, h₀) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self
          hmem List.mem_cons_self,
        by simp only [List.length_cons]; omega, d', List.mem_cons_self, fun l hl => ?_⟩
      rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
      · rcases hd l hld with rfl | ⟨i, hri, hik, rfl⟩ | htail
        · exact Or.inl rfl
        · have hir : i.val ≠ r := fun heq => hne (by rw [show i = i₀ from Fin.ext heq])
          exact Or.inr (Or.inl ⟨i, by omega, hik, rfl⟩)
        · exact Or.inr (Or.inr htail)
      · simp only [ax, holeClause, List.mem_cons, List.not_mem_nil, or_false] at hlax
        rcases hlax with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
    · refine ⟨extA, hpA, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with rfl | ⟨i, hri, hik, rfl⟩ | htail
      · exact Or.inl rfl
      · have hir : i.val ≠ r := fun heq => hmem (by rwa [← show i = i₀ from Fin.ext heq])
        exact Or.inr (Or.inl ⟨i, by omega, hik, rfl⟩)
      · exact Or.inr (Or.inr htail)

private theorem php_sym_mirror_holes (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {hh₀ : Clause (Fin (n + 1) × Fin n)} (hh₀_mem : hh₀ ∈ ls)
    (hh₀_elim : IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀) :
    ∃ extB : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ k ∧
      ∀ j : Fin n, j.val ≤ k →
        ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let h₀ : Fin n := ⟨k, hk⟩
  suffices ∀ r ≤ k, ∃ extB : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ r ∧
      ∀ j : Fin n, j.val < r → ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k p₀ j hj by
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := this k le_rfl
    refine ⟨extB, hpB, hlenB, fun j hj => ?_⟩
    by_cases hlt : j.val < k
    · exact hcovB j hlt
    · exact ⟨hh₀, List.mem_append_right _ hh₀_mem,
        (show j = h₀ from Fin.ext (by dsimp only [h₀]; omega)) ▸ hh₀_elim⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], hp, le_rfl, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    let π := Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (Equiv.swap j₀ h₀)
    refine ⟨hh₀.relabel π :: extB,
      symRuleStep hpB π (isSymmetry_pigeonhole_prodCongr _ _) (List.mem_append_right _ hh₀_mem),
      by simp only [List.length_cons]; omega, fun j hj => ?_⟩
    by_cases hjr : j.val < r
    · obtain ⟨c, hc_mem, hc⟩ := hcovB j hjr
      exact ⟨c, List.mem_cons_of_mem _ hc_mem, hc⟩
    · have hjeq : j = j₀ := Fin.ext (by dsimp only [j₀]; omega)
      subst hjeq
      refine ⟨hh₀.relabel π, List.mem_cons_self, fun ⟨⟨p, q⟩, b⟩ hl => ?_⟩
      obtain ⟨⟨p', q'⟩, hl₀, heq⟩ := Clause.mem_relabel_iff.1 hl
      simp only [π, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases hh₀_elim _ hl₀ with hneg | ⟨i, j', hik, hkj', heq'⟩
      · rcases Prod.mk.inj hneg with ⟨hpq, rfl⟩
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        exact Or.inl (by
          rw [show (⟨k, hk⟩ : Fin n) = h₀ from rfl, Equiv.swap_apply_right])
      · rcases Prod.mk.inj heq' with ⟨hpq, rfl⟩
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        have hqj₀ : q' ≠ j₀ := fun h => by
          have := congrArg Fin.val h; dsimp only [j₀] at this; omega
        have hqh₀ : q' ≠ h₀ := fun h => by
          have := congrArg Fin.val h; dsimp only [h₀] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hqj₀ hqh₀]
        exact Or.inr ⟨p', q', hik, hkj', rfl⟩

private theorem php_sym_resolve_pigeon (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    (hcov : ∀ j : Fin n, j.val ≤ k →
      ∃ hj ∈ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj) :
    ∃ extC : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extC ++ ls) ∧ extC.length ≤ k + 2 ∧
      ∃ gk' ∈ extC ++ ls, IsPHPTailClause n (k + 1) gk' := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let pc := pigeonClause n p₀
  have hpBase : (pigeonhole (n + 1) n).IsSymProof (pc :: ls) :=
    hp.hyp (mem_pigeonhole.2 (Or.inl ⟨p₀, rfl⟩))
  suffices ∀ r ≤ k + 1, ∃ extC : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extC ++ (pc :: ls)) ∧ extC.length ≤ r ∧
      ∃ d ∈ extC ++ (pc :: ls), ∀ l ∈ d,
        (∃ j : Fin n, r ≤ j.val ∧ j.val ≤ k ∧ l = ((p₀, j), true)) ∨
        (∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k + 1 ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)) by
    obtain ⟨extC, hpC, hlenC, gk', hgk'_mem, hgk'⟩ := this (k + 1) le_rfl
    refine ⟨extC ++ [pc], by simpa only [List.append_assoc, List.singleton_append] using hpC,
      by simp only [List.length_append, List.length_singleton]; omega,
      gk', by simpa only [List.append_assoc, List.singleton_append] using hgk'_mem, fun l hl => ?_⟩
    rcases hgk' l hl with ⟨j, hrj, hjk, -⟩ | htail
    · omega
    · exact htail
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hpBase, le_rfl, pc, List.mem_cons_self, fun l hl => ?_⟩
    simp only [pc, pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨j, rfl⟩ := hl
    by_cases hjk : j.val ≤ k
    · exact Or.inl ⟨j, Nat.zero_le _, hjk, rfl⟩
    · exact Or.inr ⟨p₀, j, le_rfl, by omega, rfl⟩
  | succ r ih =>
    obtain ⟨extC, hpC, hlenC, d, hd_mem, hd⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    by_cases hmem : ((p₀, j₀), true) ∈ d
    · obtain ⟨hj, hhj_mem, hhj⟩ := hcov j₀ (by dsimp only [j₀]; omega)
      have hhj_in : hj ∈ extC ++ (pc :: ls) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hhj_mem)
      by_cases hneg : ((p₀, j₀), false) ∈ hj
      · let d' := d.resolvent hj (p₀, j₀)
        refine ⟨d' :: extC, symResolveStep hpC (p₀, j₀) hd_mem hhj_in hmem hneg,
          by simp only [List.length_cons]; omega, d', List.mem_cons_self, fun l hl => ?_⟩
        rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlhj, hne⟩
        · rcases hd l hld with ⟨j, hrj, hjk, rfl⟩ | htail
          · have hjr : j.val ≠ r := fun heq => hne (by rw [show j = j₀ from Fin.ext heq])
            exact Or.inl ⟨j, by omega, hjk, rfl⟩
          · exact Or.inr htail
        · rcases hhj l hlhj with hfalse | ⟨i, j, hik, hkj, rfl⟩
          · exact absurd hfalse hne
          · exact Or.inr ⟨i, j, by omega, hkj, rfl⟩
      · refine ⟨extC, hpC, by omega, hj, hhj_in, fun l hl => ?_⟩
        rcases hhj l hl with hfalse | ⟨i, j, hik, hkj, rfl⟩
        · exact absurd (hfalse ▸ hl) hneg
        · exact Or.inr ⟨i, j, by omega, hkj, rfl⟩
    · refine ⟨extC, hpC, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with ⟨j, hrj, hjk, rfl⟩ | htail
      · have hjr : j.val ≠ r := fun heq => hmem (by rwa [← show j = j₀ from Fin.ext heq])
        exact Or.inl ⟨j, by omega, hjk, rfl⟩
      · exact Or.inr htail

private theorem php_sym_step (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {gk : Clause (Fin (n + 1) × Fin n)} (hgk_mem : gk ∈ ls) (hgk : IsPHPTailClause n k gk) :
    ∃ ext : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (ext ++ ls) ∧
      ext.length ≤ 4 * (k + 1) ∧
      ∃ gk' ∈ ext ++ ls, IsPHPTailClause n (k + 1) gk' := by
  obtain ⟨extA, hpA, hlenA, hh₀, hh₀_mem, hh₀_elim⟩ := php_sym_elim_hole n hk hp hgk_mem hgk
  obtain ⟨extB, hpB, hlenB, hcov⟩ := php_sym_mirror_holes n hk hpA hh₀_mem hh₀_elim
  obtain ⟨extC, hpC, hlenC, gk', hgk'_mem, hgk'⟩ := php_sym_resolve_pigeon n hk hpB hcov
  refine ⟨extC ++ (extB ++ extA), by simpa only [List.append_assoc] using hpC, ?_,
    gk', by simpa only [List.append_assoc] using hgk'_mem, hgk'⟩
  simp only [List.length_append]
  omega

/-- **Quadratic `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes` refutation upper bound for `PHP^{n+1}_n`**
[Urquhart1999, §2 and §3 Theorem 3.2, pp. 178–180] [Krishnamurthy1985]: this construction yields a
`SymRes` refutation of Lean's `CNF.pigeonhole (n + 1) n` (pigeon clauses and pairwise hole
exclusions) with at most `2 * n ^ 2 + 2 * n + 1` proof lines (including axiom introductions,
resolution steps, and symmetry applications). -/
theorem symRefutableInSize_pigeonhole_succ (n : ℕ) :
    (CNF.pigeonhole (n + 1) n).SymRefutableInSize (2 * n ^ 2 + 2 * n + 1) := by
  have hloop : ∀ k ≤ n, ∃ ls : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof ls ∧ ls.length ≤ 2 * k ^ 2 + 2 * k + 1 ∧
      ∃ gk ∈ ls, IsPHPTailClause n k gk := by
    intro k hk
    induction k with
    | zero =>
      let c₀ := pigeonClause n (0 : Fin (n + 1))
      refine ⟨[c₀], LineProof.nil.hyp (mem_pigeonhole.2 (Or.inl ⟨0, rfl⟩)), by simp,
        c₀, List.mem_cons_self, fun l hl => ?_⟩
      simp only [c₀, pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      exact ⟨0, j, le_rfl, Nat.zero_le _, rfl⟩
    | succ k ih =>
      obtain ⟨ls, hp, hlen, gk, hgk_mem, hgk⟩ := ih (by omega)
      obtain ⟨ext, hp', hlen_ext, gk', hgk'_mem, hgk'⟩ := php_sym_step n hk hp hgk_mem hgk
      refine ⟨ext ++ ls, hp', ?_, gk', hgk'_mem, hgk'⟩
      rw [List.length_append]
      nlinarith
  obtain ⟨ls, hp, hlen, gn, hgn_mem, hgn⟩ := hloop n le_rfl
  have hnil : gn = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    obtain ⟨_, j, -, hnj, -⟩ := hgn l hl
    exact absurd j.isLt (not_lt.2 hnj)
  exact ⟨ls, hp, hnil ▸ hgn_mem, hlen⟩

end Cslib.Logic.PL.CNF
