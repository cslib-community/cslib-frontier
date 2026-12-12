/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LineProof
public import CslibFrontier.Logics.Propositional.Resolution
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Resolution proofs

Derivability by resolution (`Cslib.Logic.PL.CNF.Derives`) records only that a clause can be
derived. Proof complexity measures derivations, so this file gives them their usual line-based
form: a *resolution proof* from a formula `φ` is a sequence of clauses, each of which is a clause of
`φ` or the resolvent (`Cslib.Logic.PL.Clause.resolvent`) of two earlier clauses on a variable
occurring positively in the first and negatively in the second (`Cslib.Logic.PL.CNF.IsProof`).
Proofs are listed from their last line to their first, so that a proof grows by adding a line in
front. A clause is derivable exactly when it is a line of some proof
(`Cslib.Logic.PL.CNF.derives_iff_exists_isProof`).

A *refutation* is a proof with the empty clause among its lines. Its *size* is its number of lines,
and its *width* the largest width of a line, where the width of a clause
(`Cslib.Logic.PL.Clause.width`) is its number of distinct literals [Ben-Sasson and Wigderson]
[BenSassonWigderson2001]. Clauses are lists, so a line may repeat a literal; repetitions do not
count towards its width.

Fixing a variable transforms proofs in both directions:

* a proof from `φ` becomes a proof from the restricted formula `φ.restrict v b`
  (`Cslib.Logic.PL.CNF.IsProof.restrict`). It has at most as many lines; every line of the original
  proof that `v = b` does not satisfy is replaced by a line with a subset of its literals, and a
  line of the new proof is wider than any given bound only if the line it replaces is;
* a proof from `φ.restrict v b` lifts to a proof from `φ` (`Cslib.Logic.PL.CNF.IsProof.lift`) whose
  lines contain the lines they lift and, besides their literals, at most the literal of `v` that
  `b` falsifies. This is `Cslib.Logic.PL.CNF.Derives.exists_of_restrict` for proofs, keeping
  track of the lines.

Proofs also compose: a proof from `ψ` replays on top of a proof from `φ` among whose lines are the
clauses of `ψ` (`Cslib.Logic.PL.CNF.IsProof.comp`).

## Main definitions

* `Cslib.Logic.PL.Clause.width`: the number of distinct literals of a clause.
* `Cslib.Logic.PL.CNF.IsProof`, `Cslib.Logic.PL.CNF.resolutionRules`: resolution proofs and
  inference rules.
* `Cslib.Logic.PL.CNF.RefutableInSize`, `Cslib.Logic.PL.CNF.RefutableInWidth`: refutability by a
  refutation with a bounded number of lines, or with lines of bounded width.
* `Cslib.Logic.PL.CNF.restrictBy`: restricting a formula by a partial assignment.
* `Cslib.Logic.PL.CNF.resolveOn`: the resolvent of two clauses oriented by a literal of the first.

## Main results

* `Cslib.Logic.PL.CNF.isProof_iff_lineProof`: resolution proofs as `Cslib.Logic.PL.LineProof`
  derivations.
* `Cslib.Logic.PL.CNF.derives_iff_exists_isProof`: derivable clauses are the lines of proofs.
* `Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable`: resolution refutes exactly the
  unsatisfiable formulas.
* `Cslib.Logic.PL.CNF.IsProof.restrict`, `Cslib.Logic.PL.CNF.IsProof.lift`,
  `Cslib.Logic.PL.CNF.IsProof.restrictBy`: restricting and lifting proofs along a fixed variable or
  a partial assignment.
* `Cslib.Logic.PL.CNF.IsProof.comp`: composing proofs.
* `Cslib.Logic.PL.CNF.IsProof.exists_chain`: unfolding a start/step/stop extension-variable chain
  in at most `2 * n + 3` lines and width `max 3 n`.
* `Cslib.Logic.PL.CNF.RefutableInSize.relabel`, `Cslib.Logic.PL.CNF.RefutableInWidth.relabel`:
  forward size and width refutation bounds along arbitrary variable maps.
* `Cslib.Logic.PL.Clause.width_relabel`, `Cslib.Logic.PL.CNF.IsProof.relabel`,
  `Cslib.Logic.PL.CNF.RefutableInSize.of_relabel`: exact width, exact proof transport, and reverse
  size transport along injective variable maps.
* `Cslib.Logic.PL.CNF.not_refutableInWidth_of_eval`: an assignment satisfying every clause of width
  at most `w` rules out width-`w` refutations.
* `Cslib.Logic.PL.CNF.IsProof.width_le`: the lines of a proof from `φ` have width at most twice
  the number of variables of `φ`.
* `Cslib.Logic.PL.CNF.IsProof.exists_subproof_width_le_add_length`: backwards reachability pruning
  of a resolution derivation to a subproof whose clause widths are bounded by target width plus
  subproof length minus one.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][Robinson1965]
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Width -/

/-- The **width** of a clause: its number of distinct literals. -/
def Clause.width (c : Clause V) : ℕ := c.toFinset.card

/-- The empty clause has width `0`. -/
@[simp] theorem Clause.width_nil : Clause.width ([] : Clause V) = 0 := rfl

/-- A clause whose literals occur in another clause is at most as wide. -/
theorem Clause.width_le_width {c d : Clause V} (h : ∀ l ∈ c, l ∈ d) : c.width ≤ d.width :=
  Finset.card_le_card fun l hl => List.mem_toFinset.2 (h l (List.mem_toFinset.1 hl))

/-- A clause whose literals occur in another clause, apart from the literal `x`, is at most one
wider. -/
theorem Clause.width_le_width_add_one {c d : Clause V} {x : Literal V}
    (h : ∀ l ∈ c, l ∈ d ∨ l = x) : c.width ≤ d.width + 1 := by
  refine (Finset.card_le_card (t := insert x d.toFinset) fun l hl => ?_).trans
    (Finset.card_insert_le _ _)
  rcases h l (List.mem_toFinset.1 hl) with h | rfl
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 h)
  · exact Finset.mem_insert_self _ _

/-- A clause of width zero is empty. -/
theorem Clause.eq_nil_of_width_eq_zero {c : Clause V} (h : c.width = 0) : c = [] := by
  rwa [Clause.width, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at h

/-- Relabelling a clause along an injective map preserves its width. -/
theorem Clause.width_relabel {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (c : Clause V) : (c.relabel f).width = c.width := by
  have hinj : Function.Injective (Prod.map f (id : Bool → Bool)) :=
    hf.prodMap Function.injective_id
  simp only [Clause.width, Clause.relabel, List.toFinset_map, Finset.card_image_of_injective _ hinj]

/-! ### Proofs -/

/-- A **resolution proof** from `φ`, listed from its last line to its first: every line is a
clause of `φ`, or the resolvent of two lines below it on a variable occurring positively in the
first and negatively in the second. -/
inductive CNF.IsProof (φ : CNF V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : CNF.IsProof φ []
  /-- A clause of `φ` is a new line. -/
  | mem {ls : List (Clause V)} {c : Clause V} (h : CNF.IsProof φ ls) (hc : c ∈ φ) :
      CNF.IsProof φ (c :: ls)
  /-- The resolvent of two lines, on a variable occurring positively in the first and negatively in
  the second, is a new line. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V) (h : CNF.IsProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      CNF.IsProof φ (c₁.resolvent c₂ v :: ls)

/-- `φ` has a resolution refutation with at most `s` lines. -/
def CNF.RefutableInSize (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-- `φ` has a resolution refutation all of whose lines have width at most `w`. -/
def CNF.RefutableInWidth (φ : CNF V) (w : ℕ) : Prop :=
  ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ∀ c ∈ ls, c.width ≤ w

namespace CNF

variable {φ ψ : CNF V} {ls ls' : List (Clause V)} {c : Clause V}

/-- The inference rules of propositional resolution: from `c₁` containing `(v, true)` and `c₂`
containing `(v, false)`, infer `c₁.resolvent c₂ v`. -/
def resolutionRules (V : Type*) [DecidableEq V] : Set (LineRule (Clause V)) :=
  {r | ∃ c₁ c₂ v, (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧ r = ⟨[c₁, c₂], c₁.resolvent c₂ v⟩}

/-- Every resolution rule has two premises. -/
theorem resolutionRules_premises_length_le {r : LineRule (Clause V)}
    (hr : r ∈ resolutionRules V) : r.premises.length ≤ 2 := by
  obtain ⟨_, _, _, -, -, rfl⟩ := hr
  simp

/-- Every resolution rule preserves clause satisfaction. -/
theorem resolutionRules_sound {r : LineRule (Clause V)} (hr : r ∈ resolutionRules V)
    {σ : V → Bool} (hp : ∀ c ∈ r.premises, c.eval σ = true) : r.concl.eval σ = true := by
  obtain ⟨c₁, c₂, v, -, -, rfl⟩ := hr
  exact Clause.eval_resolvent v (hp c₁ (by simp)) (hp c₂ (by simp))

/-- Every resolution rule preserves any variable-support predicate. -/
theorem resolutionRules_fst_mem {r : LineRule (Clause V)} (hr : r ∈ resolutionRules V)
    {P : V → Prop} (hp : ∀ c ∈ r.premises, ∀ l ∈ c, P l.1) {l : Literal V}
    (hl : l ∈ r.concl) : P l.1 := by
  obtain ⟨c₁, c₂, v, -, -, rfl⟩ := hr
  rcases Clause.mem_resolvent.1 hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
  · exact hp c₁ List.mem_cons_self l hl₁
  · exact hp c₂ (List.mem_cons_of_mem _ List.mem_cons_self) l hl₂

/-- A binary resolution inference step in any `LineProof` system extending `resolutionRules V`. -/
theorem lineProof_resolvent {R : Set (LineRule (Clause V))} {H : Set (Clause V)}
    (hsub : resolutionRules V ⊆ R) (h : LineProof R H ls) (v : V) {c₁ c₂ : Clause V}
    (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    LineProof R H (c₁.resolvent c₂ v :: ls) :=
  h.step (hsub ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩) fun
    | _, .head _ => h₁
    | _, .tail _ (.head _) => h₂

/-- **Resolution proofs as `LineProof` derivations.** -/
theorem isProof_iff_lineProof : φ.IsProof ls ↔ LineProof (resolutionRules V) {c | c ∈ φ} ls := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | mem _ hc ih => exact ih.hyp hc
    | @resolvent _ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      exact lineProof_resolvent Set.Subset.rfl ih v h₁ h₂ hv₁ hv₂
  · intro h
    induction h with
    | nil => exact .nil
    | hyp _ hc ih => exact ih.mem hc
    | step _ hr hp ih =>
      obtain ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ := hr
      exact ih.resolvent v (hp c₁ List.mem_cons_self)
        (hp c₂ (List.mem_cons_of_mem _ List.mem_cons_self)) hv₁ hv₂

namespace IsProof

/-- Every line of a proof is derivable. -/
theorem derives (h : φ.IsProof ls) (hc : c ∈ ls) : φ.Derives c := by
  induction h generalizing c with
  | nil => simp at hc
  | mem _ hc' ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [.mem hc', ih hc]
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [.resolvent v (ih h₁) (ih h₂) hv₁ hv₂, ih hc]

/-- A proof placed above another proof from the same formula gives a proof. -/
theorem append (h : φ.IsProof ls) (h' : φ.IsProof ls') : φ.IsProof (ls ++ ls') :=
  isProof_iff_lineProof.2 ((isProof_iff_lineProof.1 h).append (isProof_iff_lineProof.1 h'))

/-- Proofs survive adding clauses to the formula. -/
theorem mono (h : φ.IsProof ls) (hφψ : φ ⊆ ψ) : ψ.IsProof ls :=
  isProof_iff_lineProof.2 ((isProof_iff_lineProof.1 h).mono_hyp fun _ hc => hφψ hc)

/-- Clauses of a formula, listed in any order, form a proof from it. -/
theorem of_forall_mem {es : List (Clause V)} (hes : ∀ e ∈ es, e ∈ φ) : φ.IsProof es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    exact (ih fun x hx => hes x (List.mem_cons_of_mem _ hx)).mem (hes e List.mem_cons_self)

/-- Truncate any resolution proof containing `c` so that `c` is its last (head) line, without
increasing length. -/
theorem exists_cons_of_mem (h : φ.IsProof ls) (hc : c ∈ ls) :
    ∃ ls', φ.IsProof (c :: ls') ∧ ls'.length + 1 ≤ ls.length := by
  induction h with
  | nil => cases hc
  | mem hprev hm ih =>
    rcases List.mem_cons.1 hc with rfl | h'
    · exact ⟨_, hprev.mem hm, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩
  | resolvent v hprev h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hc with rfl | h'
    · exact ⟨_, hprev.resolvent v h₁ h₂ hv₁ hv₂, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩

/-- Every line `k` of the forward reversal `ls.reverse` of a resolution proof `φ.IsProof ls` is
either an input clause of `φ` or the resolvent of two strictly earlier lines `a, b < k`. -/
theorem forward_step (h : φ.IsProof ls) :
    ∀ k (hk : k < ls.reverse.length),
      ls.reverse[k] ∈ φ ∨
      ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : V),
        (v, true) ∈ ls.reverse[a]'(ha.trans hk) ∧
        (v, false) ∈ ls.reverse[b]'(hb.trans hk) ∧
        ls.reverse[k] = (ls.reverse[a]'(ha.trans hk)).resolvent
          (ls.reverse[b]'(hb.trans hk)) v := by
  have hlift : ∀ {ls₀ : List (Clause V)} {d : Clause V} {k : ℕ}
      (hlt : k < ls₀.reverse.length) (hk : k < (ls₀.reverse ++ [d]).length),
      (ls₀.reverse[k] ∈ φ ∨
        ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : V),
          (v, true) ∈ ls₀.reverse[a]'(ha.trans hlt) ∧
          (v, false) ∈ ls₀.reverse[b]'(hb.trans hlt) ∧
          ls₀.reverse[k] = (ls₀.reverse[a]'(ha.trans hlt)).resolvent
            (ls₀.reverse[b]'(hb.trans hlt)) v) →
      (ls₀.reverse ++ [d])[k] ∈ φ ∨
        ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : V),
          (v, true) ∈ (ls₀.reverse ++ [d])[a]'(ha.trans hk) ∧
          (v, false) ∈ (ls₀.reverse ++ [d])[b]'(hb.trans hk) ∧
          (ls₀.reverse ++ [d])[k] = ((ls₀.reverse ++ [d])[a]'(ha.trans hk)).resolvent
            ((ls₀.reverse ++ [d])[b]'(hb.trans hk)) v := fun hlt _ => by
    rw [List.getElem_append_left hlt]
    refine Or.imp_right fun ⟨a, b, ha, hb, v, hv₁, hv₂, hres⟩ => ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
    · simpa only [List.getElem_append_left (ha.trans hlt)] using hv₁
    · simpa only [List.getElem_append_left (hb.trans hlt)] using hv₂
    · simpa only [List.getElem_append_left (ha.trans hlt),
        List.getElem_append_left (hb.trans hlt)] using hres
  induction h with
  | nil => intro k hk; simp at hk
  | @mem ls₀ c _ hc ih =>
    intro k hk; revert hk; rw [List.reverse_cons]; intro hk
    by_cases hlt : k < ls₀.reverse.length
    · exact hlift hlt hk (ih k hlt)
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        using Or.inl hc
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    intro k hk; revert hk; rw [List.reverse_cons]; intro hk
    by_cases hlt : k < ls₀.reverse.length
    · exact hlift hlt hk (ih k hlt)
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
      obtain ⟨b, hb, hb_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
      refine Or.inr ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
      · simpa only [List.getElem_append_left ha, ha_eq] using hv₁
      · simpa only [List.getElem_append_left hb, hb_eq] using hv₂
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_left ha, List.getElem_append_left hb, ha_eq, hb_eq]

/-- The lines of a proof only mention variables of the formula. -/
theorem fst_mem_vars (h : φ.IsProof ls) (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ φ.vars :=
  (isProof_iff_lineProof.1 h).holds (Sem := fun d => ∀ x ∈ d, x.1 ∈ φ.vars)
    (fun d hd x hx => CNF.mem_vars.2 ⟨d, hd, x.2, hx⟩)
    (fun _ hr hp' _ hx => resolutionRules_fst_mem hr hp' hx) c hc l hl

/-- A line of a proof from `φ` is at most twice as wide as `φ` has variables. -/
theorem width_le (h : φ.IsProof ls) (hc : c ∈ ls) : c.width ≤ 2 * φ.vars.toFinset.card := by
  have hsub : c.toFinset ⊆ φ.vars.toFinset.image (·, true) ∪ φ.vars.toFinset.image (·, false) := by
    rintro ⟨v, b⟩ hl
    have hv := List.mem_toFinset.2 (h.fst_mem_vars hc (List.mem_toFinset.1 hl))
    cases b <;> simpa using hv
  calc c.width ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * φ.vars.toFinset.card := by
      rw [Nat.two_mul]
      exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Prune a resolution proof backwards from a target set of clauses `S`, keeping only ancestors
required to derive `S` and propagating a monotone width budget along active parent edges. -/
private theorem exists_subproof_width_le_add_length_of_finset (h : φ.IsProof ls)
    (S : Finset (Clause V)) (hS : ∀ x ∈ S, x ∈ ls) (M : ℕ) (hM : ∀ x ∈ S, x.width ≤ M) :
    ∃ ms : List (Clause V), φ.IsProof ms ∧ ms.Sublist ls ∧ (∀ x ∈ S, x ∈ ms) ∧
      ∀ y ∈ ms, y.width + 1 ≤ M + ms.length := by
  induction h generalizing S M with
  | nil => exact ⟨[], .nil, .slnil, fun x hx => (List.not_mem_nil (hS x hx)).elim, by simp⟩
  | @mem ls a _ hc ih =>
    by_cases ha : a ∈ S
    · obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih (S.erase a)
        (fun x hx => (List.mem_cons.1 (hS x (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx))
        M fun x hx => hM x (Finset.mem_of_mem_erase hx)
      exact ⟨a :: ms, hms.mem hc, hsub.cons_cons a,
        fun x hx => (eq_or_ne x a).elim (· ▸ List.mem_cons_self) fun hne =>
          List.mem_cons_of_mem _ (hmem x (Finset.mem_erase.2 ⟨hne, hx⟩)),
        List.forall_mem_cons.2 ⟨
          Nat.succ_le_succ ((hM a ha).trans (Nat.le_add_right M ms.length)),
          fun y hy => (hw y hy).trans (Nat.le_succ _)⟩⟩
    · obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih S
        (fun x hx => (List.mem_cons.1 (hS x hx)).resolve_left fun hxa => ha (hxa ▸ hx)) M hM
      exact ⟨ms, hms, hsub.cons a, hmem, hw⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    set d := c₁.resolvent c₂ v
    by_cases ha : d ∈ S
    · set S' := insert c₁ (insert c₂ (S.erase d))
      have hS' : ∀ x ∈ S', x ∈ ls := fun x hx =>
        (Finset.mem_insert.1 hx).elim (· ▸ h₁) fun hx => (Finset.mem_insert.1 hx).elim (· ▸ h₂)
          fun hx => (List.mem_cons.1 (hS x (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx)
      have hM' : ∀ x ∈ S', x.width ≤ M + 1 := fun x hx =>
        (Finset.mem_insert.1 hx).elim
          (fun hxc => (hxc ▸ Clause.width_le_width_add_one (c := c₁) (d := d) fun l hl =>
            by_cases Or.inl (fun hn => Or.inr (Clause.eq_of_mem_of_notMem_resolvent_left hl hn)))
            |>.trans (Nat.succ_le_succ (hM d ha)))
          fun hx => (Finset.mem_insert.1 hx).elim
            (fun hxc => (hxc ▸ Clause.width_le_width_add_one (c := c₂) (d := d) fun l hl =>
              by_cases Or.inl (fun hn => Or.inr (Clause.eq_of_mem_of_notMem_resolvent_right hl hn)))
              |>.trans (Nat.succ_le_succ (hM d ha)))
            fun hx => (hM x (Finset.mem_of_mem_erase hx)).trans (Nat.le_succ _)
      obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih S' hS' (M + 1) hM'
      exact ⟨d :: ms,
        hms.resolvent v (hmem c₁ (Finset.mem_insert_self _ _))
          (hmem c₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv₁ hv₂,
        hsub.cons_cons d,
        fun x hx => (eq_or_ne x d).elim (· ▸ List.mem_cons_self) fun hne => List.mem_cons_of_mem _
          (hmem x (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hx⟩)))),
        List.forall_mem_cons.2 ⟨
          Nat.succ_le_succ ((hM d ha).trans (Nat.le_add_right M ms.length)),
          fun y hy => Nat.add_right_comm M 1 ms.length ▸ hw y hy⟩⟩
    · obtain ⟨ms, hms, hsub, hmem, hw⟩ := ih S
        (fun x hx => (List.mem_cons.1 (hS x hx)).resolve_left fun hxd => ha (hxd ▸ hx)) M hM
      exact ⟨ms, hms, hsub.cons d, hmem, hw⟩

/-- Every derivable clause `c ∈ ls` in a resolution proof has a subproof `ms` (a sublist of `ls`,
hence of length at most `ls.length`) in which every clause has distinct-literal width at most
`c.width + ms.length - 1`. -/
theorem exists_subproof_width_le_add_length (h : φ.IsProof ls) (hc : c ∈ ls) :
    ∃ ms : List (Clause V), φ.IsProof ms ∧ ms.Sublist ls ∧ c ∈ ms ∧
      ∀ d ∈ ms, d.width + 1 ≤ c.width + ms.length := by
  obtain ⟨ms, hms, hsub, hmem, hw⟩ :=
    exists_subproof_width_le_add_length_of_finset h {c}
      (fun x hx => (Finset.mem_singleton.1 hx) ▸ hc) c.width
      (fun x hx => (Finset.mem_singleton.1 hx) ▸ le_rfl)
  exact ⟨ms, hms, hsub, hmem c (Finset.mem_singleton_self c), hw⟩

end IsProof

/-- The resolvent on the variable of `l` of a clause `d₀`, meant to contain `l`, and a clause `d₁`,
meant to contain its negation: the premise with the positive literal is taken first. -/
def resolveOn (l : Literal V) (d₀ d₁ : Clause V) : Clause V :=
  if l.2 then d₀.resolvent d₁ l.1 else d₁.resolvent d₀ l.1

/-- The literals of `resolveOn l d₀ d₁` are those of `d₀` other than `l` and those of `d₁` other
than the negation of `l`. -/
theorem mem_resolveOn {l m : Literal V} {d₀ d₁ : Clause V} :
    m ∈ resolveOn l d₀ d₁ ↔ (m ∈ d₀ ∧ m ≠ l) ∨ (m ∈ d₁ ∧ m ≠ l.negate) := by
  obtain ⟨v, _ | _⟩ := l
  · exact Clause.mem_resolvent.trans Or.comm
  · exact Clause.mem_resolvent

/-- Resolving a line containing `l` with a line containing its negation adds a line to a proof. -/
theorem IsProof.resolveOn (h : φ.IsProof ls) {l : Literal V} {d₀ d₁ : Clause V} (h₀ : d₀ ∈ ls)
    (h₁ : d₁ ∈ ls) (hl₀ : l ∈ d₀) (hl₁ : l.negate ∈ d₁) :
    φ.IsProof (CNF.resolveOn l d₀ d₁ :: ls) := by
  obtain ⟨v, _ | _⟩ := l
  · exact h.resolvent v h₁ h₀ hl₁ hl₀
  · exact h.resolvent v h₀ h₁ hl₀ hl₁

/-- A derivable clause is a line of some proof. -/
theorem Derives.exists_isProof (h : φ.Derives c) : ∃ ls, φ.IsProof ls ∧ c ∈ ls := by
  induction h with
  | mem hc => exact ⟨[_], IsProof.nil.mem hc, List.mem_singleton_self _⟩
  | resolvent v _ _ hv₁ hv₂ ih₁ ih₂ =>
    obtain ⟨ls₁, h₁, hc₁⟩ := ih₁
    obtain ⟨ls₂, h₂, hc₂⟩ := ih₂
    exact ⟨_, (h₁.append h₂).resolvent v (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂) hv₁ hv₂, List.mem_cons_self⟩

/-- **Derivable clauses are the lines of proofs.** -/
theorem derives_iff_exists_isProof : φ.Derives c ↔ ∃ ls, φ.IsProof ls ∧ c ∈ ls :=
  ⟨Derives.exists_isProof, fun ⟨_, h, hc⟩ => h.derives hc⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, by refutations of some size. -/
theorem exists_refutableInSize_iff_not_satisfiable :
    (∃ s, φ.RefutableInSize s) ↔ ¬ φ.Satisfiable := by
  rw [← derives_nil_iff_not_satisfiable, derives_iff_exists_isProof]
  exact ⟨fun ⟨_, ls, h, hnil, _⟩ => ⟨ls, h, hnil⟩, fun ⟨ls, h, hnil⟩ => ⟨_, ls, h, hnil, le_rfl⟩⟩

/-- A refutation within some width is a refutation of some size. -/
theorem RefutableInWidth.exists_refutableInSize {w : ℕ} (h : φ.RefutableInWidth w) :
    ∃ s, φ.RefutableInSize s :=
  let ⟨ls, h, hnil, _⟩ := h
  ⟨_, ls, h, hnil, le_rfl⟩

/-- `RefutableInSize` is monotone in the size bound. -/
theorem RefutableInSize.mono {s t : ℕ} (h : φ.RefutableInSize s) (hst : s ≤ t) :
    φ.RefutableInSize t :=
  let ⟨ls, h, hnil, hlen⟩ := h
  ⟨ls, h, hnil, hlen.trans hst⟩

/-- `RefutableInWidth` is monotone in the width bound. -/
theorem RefutableInWidth.mono {w w' : ℕ} (h : φ.RefutableInWidth w) (hww' : w ≤ w') :
    φ.RefutableInWidth w' :=
  let ⟨ls, h, hnil, hw⟩ := h
  ⟨ls, h, hnil, fun c hc => (hw c hc).trans hww'⟩

/-- An assignment satisfying every clause of `φ` of width at most `w` rules out refutations of
width `w`. -/
theorem not_refutableInWidth_of_eval {w : ℕ} {σ : V → Bool}
    (hσ : ∀ c ∈ φ, c.width ≤ w → c.eval σ = true) : ¬ φ.RefutableInWidth w := by
  rintro ⟨ls, hp, hnil, hw⟩
  have hholds := (isProof_iff_lineProof.1 hp).restrict.holds
    (Sem := fun c => c.eval σ = true)
    (fun c ⟨hcφ, hcls⟩ => hσ c hcφ (hw c hcls))
    (fun r hr hp' => resolutionRules_sound hr hp')
  simpa using hholds [] hnil

/-- Helper: lines of `ls'` with literals in `c₁` and in `c₂` give a line of `ls'`, or a resolvent
of two lines of `ls'` on `u`, with literals in `c₁.resolvent c₂ u`. -/
private theorem exists_subset_resolvent {ls' : List (Clause V)} {c₁ c₂ c₁' c₂' : Clause V}
    {u : V} (hc₁' : c₁' ∈ ls') (hc₂' : c₂' ∈ ls') (hsub₁ : ∀ l ∈ c₁', l ∈ c₁)
    (hsub₂ : ∀ l ∈ c₂', l ∈ c₂) :
    ∃ c', (c' ∈ ls' ∨ ∃ c₁' c₂', c₁' ∈ ls' ∧ c₂' ∈ ls' ∧ (u, true) ∈ c₁' ∧
      (u, false) ∈ c₂' ∧ c' = c₁'.resolvent c₂' u) ∧ ∀ l ∈ c', l ∈ c₁.resolvent c₂ u := by
  by_cases hu₁' : (u, true) ∈ c₁'
  · by_cases hu₂' : (u, false) ∈ c₂'
    · exact ⟨_, Or.inr ⟨c₁', c₂', hc₁', hc₂', hu₁', hu₂', rfl⟩,
        Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩
    · exact ⟨c₂', Or.inl hc₂', Clause.subset_resolvent_right hsub₂ hu₂'⟩
  · exact ⟨c₁', Or.inl hc₁', Clause.subset_resolvent_left hsub₁ hu₁'⟩

/-- Along a map `f` injective on the variables of `φ`, relabelling every line of a proof from `φ`
yields a proof from `φ.relabel f`. -/
theorem IsProof.relabel_of_injOn {W : Type*} [DecidableEq W] {f : V → W}
    (hf : ∀ u ∈ φ.vars, ∀ v ∈ φ.vars, f u = f v → u = v) (h : φ.IsProof ls) :
    (φ.relabel f).IsProof (ls.map (Clause.relabel f)) := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem (List.mem_map_of_mem hc)
  | @resolvent ls₀ c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    have hv_mem : v ∈ φ.vars := hprev.fst_mem_vars h₁ hv₁
    rw [List.map_cons, Clause.relabel_resolvent_of_injOn
      (fun l hl hne heq => hne (hf l.1 (hprev.fst_mem_vars h₁ hl) v hv_mem heq))
      (fun l hl hne heq => hne (hf l.1 (hprev.fst_mem_vars h₂ hl) v hv_mem heq))]
    exact ih.resolvent (f v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (Clause.mem_relabel_iff.2 ⟨v, hv₁, rfl⟩) (Clause.mem_relabel_iff.2 ⟨v, hv₂, rfl⟩)

/-- Along an injective map `f`, relabelling every line of a proof from `φ` yields a proof from
`φ.relabel f`. -/
theorem IsProof.relabel {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (h : φ.IsProof ls) : (φ.relabel f).IsProof (ls.map (Clause.relabel f)) :=
  h.relabel_of_injOn fun _ _ _ _ h => hf h

/-- Along an arbitrary map `f`, a proof from `φ` maps to a proof from `φ.relabel f` of at most as
many lines whose clauses are subclauses of relabelled lines of `ls`, covering every line of `ls`. -/
private theorem IsProof.exists_relabel_subclause {W : Type*} [DecidableEq W] (f : V → W)
    (h : φ.IsProof ls) :
    ∃ ls' : List (Clause W), (φ.relabel f).IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c.relabel f) ∧
      ∀ c' ∈ ls', ∃ c ∈ ls, ∀ l ∈ c', l ∈ c.relabel f := by
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp, by simp⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih
    refine ⟨c.relabel f :: ls', h'.mem (List.mem_map_of_mem hc), Nat.succ_le_succ hlen,
      List.forall_mem_cons.2 ⟨⟨c.relabel f, List.mem_cons_self, fun _ hl => hl⟩,
        fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
      List.forall_mem_cons.2 ⟨⟨c, List.mem_cons_self, fun _ hl => hl⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih
    obtain ⟨c₁', hc₁', hsub₁⟩ := hup c₁ h₁
    obtain ⟨c₂', hc₂', hsub₂⟩ := hup c₂ h₂
    obtain ⟨d', hd', hd'_sub⟩ := exists_subset_resolvent (u := f v) hc₁' hc₂' hsub₁ hsub₂
    have hd'_rel : ∀ l ∈ d', l ∈ (c₁.resolvent c₂ v).relabel f := fun ⟨w, b⟩ hl => by
      rcases Clause.mem_resolvent.1 (hd'_sub _ hl) with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
      · obtain ⟨u, hu, rfl⟩ := Clause.mem_relabel_iff.1 hl₁
        exact Clause.mem_relabel_iff.2 ⟨u, Clause.mem_resolvent.2 (Or.inl ⟨hu, fun heq =>
          hne (congrArg (Prod.map f id) heq)⟩), rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Clause.mem_relabel_iff.1 hl₂
        exact Clause.mem_relabel_iff.2 ⟨u, Clause.mem_resolvent.2 (Or.inr ⟨hu, fun heq =>
          hne (congrArg (Prod.map f id) heq)⟩), rfl⟩
    rcases hd' with hd'_mem | ⟨a, b, ha, hb, hva, hvb, rfl⟩
    · exact ⟨ls', h', hlen.trans (Nat.le_succ _),
        List.forall_mem_cons.2 ⟨⟨d', hd'_mem, hd'_rel⟩, hup⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩
    · exact ⟨a.resolvent b (f v) :: ls', h'.resolvent (f v) ha hb hva hvb, Nat.succ_le_succ hlen,
        List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, hd'_rel⟩,
          fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
        List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, hd'_rel⟩,
          fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩

/-- **Relabelling forward a size-bounded refutation.** Along any map `f`, a refutation of `φ` gives
a refutation of `φ.relabel f` with at most as many lines. -/
theorem RefutableInSize.relabel {W : Type*} [DecidableEq W] (f : V → W)
    {s : ℕ} (h : φ.RefutableInSize s) :
    (φ.relabel f).RefutableInSize s := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', hp', hlen', hup, -⟩ := hp.exists_relabel_subclause f
  obtain ⟨c', hc', hsub⟩ := hup [] hnil
  have hnil' : c' = [] := List.eq_nil_of_subset_nil fun l hl => by
    simpa only [Clause.relabel, List.map_nil] using hsub l hl
  exact ⟨ls', hp', hnil' ▸ hc', hlen'.trans hlen⟩

/-- **Relabelling forward a width-bounded refutation.** Along any map `f`, a refutation of `φ` gives
a refutation of `φ.relabel f` with at most the same width bound. -/
theorem RefutableInWidth.relabel {W : Type*} [DecidableEq W] (f : V → W)
    {w : ℕ} (h : φ.RefutableInWidth w) :
    (φ.relabel f).RefutableInWidth w := by
  obtain ⟨ls, hp, hnil, hw⟩ := h
  obtain ⟨ls', hp', -, hup, hdown⟩ := hp.exists_relabel_subclause f
  obtain ⟨c', hc', hsub⟩ := hup [] hnil
  have hnil' : c' = [] := List.eq_nil_of_subset_nil fun l hl => by
    simpa only [Clause.relabel, List.map_nil] using hsub l hl
  refine ⟨ls', hp', hnil' ▸ hc', fun d hd => ?_⟩
  obtain ⟨c, hc, hd_sub⟩ := hdown d hd
  have hle : d.width ≤ (c.relabel f).width := Clause.width_le_width hd_sub
  have hrel : (c.relabel f).width ≤ c.width := by
    simp only [Clause.width, Clause.relabel, List.toFinset_map]
    exact Finset.card_image_le
  exact (hle.trans hrel).trans (hw c hc)

/-- Along an injective map `f`, a proof from `φ.relabel f` is a relabelled proof from `φ`. -/
private theorem IsProof.exists_of_relabel {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {ls : List (Clause W)} (h : (φ.relabel f).IsProof ls) :
    ∃ ls', φ.IsProof ls' ∧ ls'.map (Clause.relabel f) = ls := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | mem _ hc ih =>
    obtain ⟨ls', h', rfl⟩ := ih
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨c' :: ls', h'.mem hc', rfl⟩
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ls', h', rfl⟩ := ih
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 h₂
    obtain ⟨u, hu₁, rfl⟩ := Clause.mem_relabel_iff.1 hv₁
    obtain ⟨u', hu₂, hfu⟩ := Clause.mem_relabel_iff.1 hv₂
    obtain rfl : u = u' := (hf hfu).symm
    exact ⟨_ :: ls', h'.resolvent u hc₁ hc₂ hu₁ hu₂,
      by rw [List.map_cons, Clause.relabel_resolvent hf]⟩

/-- **Relabelling back a refutation.** Along an injective map `f`, a refutation of `φ.relabel f`
gives a refutation of `φ` with the same number of lines. -/
theorem RefutableInSize.of_relabel {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {s : ℕ} (h : (φ.relabel f).RefutableInSize s) :
    φ.RefutableInSize s := by
  obtain ⟨ls, h, hnil, hlen⟩ := h
  obtain ⟨ls', h', rfl⟩ := h.exists_of_relabel hf
  obtain ⟨c, hc, hc'⟩ := List.mem_map.1 hnil
  obtain rfl : c = [] := List.map_eq_nil_iff.1 hc'
  exact ⟨ls', h', hc, by simpa using hlen⟩

/-! ### Restricting and lifting proofs -/

/-- The lines of a proof from a formula with `v` fixed do not mention `v`. -/
theorem IsProof.fst_ne_of_restrict {v : V} {b : Bool} (h : (φ.restrict v b).IsProof ls)
    (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) : l.1 ≠ v :=
  (Finset.mem_erase.1 (vars_restrict_subset (List.mem_toFinset.2 (h.fst_mem_vars hc hl)))).1

/-- **Lifting a proof.** A proof from `φ` with `v` fixed to `b` lifts to a proof from `φ`. Every
line of the original proof is contained in a line of the lifted proof that has, besides its
literals, at most the literal `(v, !b)` falsified by `b`, and every line of the lifted proof has,
besides the literals of a line of the original proof, at most that literal. -/
theorem IsProof.lift {v : V} {b : Bool} (h : (φ.restrict v b).IsProof ls') :
    ∃ ls, φ.IsProof ls ∧
      (∀ c' ∈ ls', ∃ c ∈ ls, (∀ l ∈ c', l ∈ c) ∧ ∀ l ∈ c, l ∈ c' ∨ l = (v, !b)) ∧
      ∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c, l ∈ c' ∨ l = (v, !b) := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls' c' _ hc' ih =>
    obtain ⟨ls, h, hup, hdown⟩ := ih
    obtain ⟨d, hd, hsub, hd'⟩ := exists_of_mem_restrict hc'
    exact ⟨d :: ls, h.mem hd, List.forall_mem_cons.2 ⟨⟨d, List.mem_cons_self, hsub, hd'⟩,
        fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
      List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, hd'⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩
  | @resolvent ls' c₁' c₂' u _ h₁ h₂ hu₁ hu₂ ih =>
    obtain ⟨ls, h, hup, hdown⟩ := ih
    obtain ⟨d₁, hd₁, hsub₁, hsup₁⟩ := hup c₁' h₁
    obtain ⟨d₂, hd₂, hsub₂, hsup₂⟩ := hup c₂' h₂
    have hd : ∀ l ∈ d₁.resolvent d₂ u, l ∈ c₁'.resolvent c₂' u ∨ l = (v, !b) :=
      Clause.resolvent_subset_resolvent_or_eq hsup₁ hsup₂
    exact ⟨_ :: ls, h.resolvent u hd₁ hd₂ (hsub₁ _ hu₁) (hsub₂ _ hu₂),
      List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂,
        hd⟩, fun e he => List.exists_mem_cons_of_exists (hup e he)⟩,
      List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, hd⟩,
        fun e he => List.exists_mem_cons_of_exists (hdown e he)⟩⟩

/-- **Composing proofs.** A proof from `ψ` replays on top of a proof from `φ` among whose lines are
all clauses of `ψ`. The lines added are lines of the proof from `ψ`, and every line of the proof
from `ψ` is a line of the result. -/
theorem IsProof.comp (hψ : ψ.IsProof ls') (h : φ.IsProof ls) (hψφ : ∀ c ∈ ψ, c ∈ ls) :
    ∃ ls'', φ.IsProof (ls'' ++ ls) ∧ (∀ c ∈ ls', c ∈ ls'' ++ ls) ∧ ∀ c ∈ ls'', c ∈ ls' := by
  obtain ⟨ls'', h'', hup, hsub, -, -⟩ := (isProof_iff_lineProof.1 hψ).comp
    (isProof_iff_lineProof.1 h) fun c hc => Or.inr (hψφ c hc)
  exact ⟨ls'', isProof_iff_lineProof.2 h'', hup, fun _ hc => hsub.subset hc⟩

/-! ### Unfolding extension-variable chains -/

private theorem filter_chainPrefix {n : ℕ} {ext : Fin (n + 1) → V}
    {item : Fin n → Option (Literal V)} (hdisj : ∀ k r l, item k = some l → l.1 ≠ ext r)
    {r : ℕ} (hr : r < n) :
    (((List.finRange n).take r).filterMap item ++
        [(ext ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩, true)]).filter
        (· ≠ (ext (⟨r, hr⟩ : Fin n).castSucc, true)) =
      ((List.finRange n).take r).filterMap item := by
  rw [List.filter_append]
  have hleft :
      (((List.finRange n).take r).filterMap item).filter
          (· ≠ (ext (⟨r, hr⟩ : Fin n).castSucc, true)) =
        ((List.finRange n).take r).filterMap item :=
    List.filter_eq_self.2 fun l hl => by
      obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hl
      exact decide_eq_true fun heq => hdisj k _ l hk (congrArg Prod.fst heq)
  have hcast : (⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ : Fin (n + 1)) =
      (⟨r, hr⟩ : Fin n).castSucc := Fin.ext rfl
  rw [hleft, hcast]
  simp

private theorem exists_chain_prefix {n : ℕ} (ext : Fin (n + 1) → V)
    (item : Fin n → Option (Literal V))
    (hdisj : ∀ k r l, item k = some l → l.1 ≠ ext r)
    (hstart : [(ext 0, true)] ∈ φ)
    (hstep : ∀ k : Fin n,
      ((ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)]) ∈ φ) :
    ∀ r (hr : r ≤ n - 1),
      ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ 2 * r + 1 ∧
        (∀ c ∈ ls, c.width ≤ max 3 n) ∧
        (((List.finRange n).take r).filterMap item ++
          [(ext ⟨r, Nat.lt_succ_of_le (by omega)⟩, true)]) ∈ ls := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨[[(ext 0, true)]], IsProof.nil.mem hstart, le_rfl, fun c hc => ?_, List.mem_cons_self⟩
    rw [List.mem_singleton.1 hc]
    exact ((List.toFinset_card_le _).trans (by simp)).trans ((show 1 ≤ 3 by decide).trans
      (le_max_left 3 n))
  | succ r ih =>
    obtain ⟨ls₀, hp₀, hlen₀, hw₀, hmem₀⟩ := ih (by omega)
    let k : Fin n := ⟨r, by omega⟩
    let st : Clause V := (ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)]
    let pref : Clause V := ((List.finRange n).take r).filterMap item ++ [(ext ⟨r, by omega⟩, true)]
    let nxt : Clause V := Clause.resolvent pref st (ext k.castSucc)
    have hfilt2 : st.filter (· ≠ (ext k.castSucc, false)) =
        (item k).toList ++ [(ext k.succ, true)] := by
      simpa [st] using fun a ha => hdisj k k.castSucc (a, false) ha
    have htake : ((List.finRange n).take (r + 1)).filterMap item =
        ((List.finRange n).take r).filterMap item ++ (item k).toList := by
      have hlt_len : r < (List.finRange n).length := by simp only [List.length_finRange]; omega
      rw [List.take_succ_eq_append_getElem hlt_len, List.filterMap_append]
      congr 1
      rw [List.filterMap_eq_flatMap_toList]
      simp [k]
    have hnxt_eq : nxt = ((List.finRange n).take (r + 1)).filterMap item ++
        [(ext ⟨r + 1, by omega⟩, true)] := by
      dsimp only [nxt, Clause.resolvent]
      rw [filter_chainPrefix hdisj (by omega : r < n), hfilt2, htake, List.append_assoc]
      rfl
    refine ⟨nxt :: st :: ls₀,
      (hp₀.mem (hstep k)).resolvent (ext k.castSucc) (List.mem_cons_of_mem _ hmem₀)
        List.mem_cons_self (by simp [pref, k, Fin.castSucc]) (by simp [st]),
      by simp only [List.length_cons]; omega, fun c hc => ?_, hnxt_eq ▸ List.mem_cons_self⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [hnxt_eq]
      have hfm : (((List.finRange n).take (r + 1)).filterMap item).length ≤ r + 1 :=
        (List.length_filterMap_le _ _).trans (by simp)
      refine ((List.toFinset_card_le _).trans ?_).trans (le_max_right 3 n)
      simp only [List.length_append, List.length_singleton]
      omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · have hopt : (item k).toList.length ≤ 1 := Option.length_toList_le
        refine ((List.toFinset_card_le _).trans ?_).trans (le_max_left 3 n)
        simp only [st, List.cons_append, List.length_cons, List.length_append, List.length_nil]
        omega
      · exact hw₀ c hc

private theorem exists_chain_zero (ext : Fin 1 → V) (item : Fin 0 → Option (Literal V))
    (hstart : [(ext 0, true)] ∈ φ) (hstop : [(ext (Fin.last 0), false)] ∈ φ) :
    ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ 3 ∧
      (∀ c ∈ ls, c.width ≤ max 3 0) ∧ (List.finRange 0).filterMap item ∈ ls := by
  let r : Clause V := Clause.resolvent [(ext 0, true)] [(ext 0, false)] (ext 0)
  have hres : r = [] := by simp [r, Clause.resolvent]
  have hmem : (List.finRange 0).filterMap item ∈ [r, [(ext 0, false)], [(ext 0, true)]] := by
    rw [List.finRange_zero, List.filterMap_nil, ← hres]
    exact List.mem_cons_self
  refine ⟨[r, [(ext 0, false)], [(ext 0, true)]],
    ((IsProof.nil.mem hstart).mem hstop).resolvent (ext 0)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self,
    le_rfl, fun c hc => ?_, hmem⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · rw [hres]
    exact Nat.zero_le _
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact (List.toFinset_card_le _).trans (by simp)
    · rw [List.mem_singleton.1 hc]
      exact (List.toFinset_card_le _).trans (by simp)

/-- **Unfolding an extension-variable start/step/stop chain.** Given `n : ℕ`, an extension-variable
family `ext : Fin (n + 1) → V`, and optional item literals `item : Fin n → Option (Literal V)`
disjoint from `ext`, if `φ` contains the start clause `[(ext 0, true)]`, the stop clause
`[(ext (Fin.last n), false)]`, and every step clause
`((ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)])`, then `φ` has a resolution
proof of at most `2 * n + 3` lines, all of width at most `max 3 n`, deriving
`(List.finRange n).filterMap item`. Resolving the final step clause with the stop clause first
avoids overshooting width `n` on the last step. -/
theorem IsProof.exists_chain {n : ℕ} (ext : Fin (n + 1) → V)
    (item : Fin n → Option (Literal V))
    (hdisj : ∀ k r l, item k = some l → l.1 ≠ ext r)
    (hstart : [(ext 0, true)] ∈ φ) (hstop : [(ext (Fin.last n), false)] ∈ φ)
    (hstep : ∀ k : Fin n,
      ((ext k.castSucc, false) :: (item k).toList ++ [(ext k.succ, true)]) ∈ φ) :
    ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ 2 * n + 3 ∧
      (∀ c ∈ ls, c.width ≤ max 3 n) ∧ (List.finRange n).filterMap item ∈ ls := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact exists_chain_zero ext item hstart hstop
  obtain ⟨ls₀, hp₀, hlen₀, hw₀, hmem₀⟩ :=
    exists_chain_prefix ext item hdisj hstart hstep (n - 1) le_rfl
  let kLast : Fin n := ⟨n - 1, by omega⟩
  let st : Clause V :=
    (ext kLast.castSucc, false) :: (item kLast).toList ++ [(ext kLast.succ, true)]
  let sp : Clause V := [(ext (Fin.last n), false)]
  have hsucc : kLast.succ = Fin.last n :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last, kLast]; omega)
  let tail2 : Clause V := Clause.resolvent st sp (ext (Fin.last n))
  have htail2 : tail2 = (ext kLast.castSucc, false) :: (item kLast).toList := by
    simpa [tail2, Clause.resolvent, st, sp, hsucc] using
      fun a ha => hdisj kLast (Fin.last n) (a, true) ha
  have hp₂ : φ.IsProof (tail2 :: sp :: st :: ls₀) :=
    ((hp₀.mem (hstep kLast)).mem hstop).resolvent (ext (Fin.last n))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by simp [st, hsucc]) List.mem_cons_self
  let pref : Clause V :=
    ((List.finRange n).take (n - 1)).filterMap item ++ [(ext ⟨n - 1, by omega⟩, true)]
  let full : Clause V := Clause.resolvent pref tail2 (ext kLast.castSucc)
  have hfull : full = (List.finRange n).filterMap item := by
    have hfilt2 : tail2.filter (· ≠ (ext kLast.castSucc, false)) = (item kLast).toList := by
      simpa [htail2] using fun a ha => hdisj kLast kLast.castSucc (a, false) ha
    have htake : (List.finRange n).take (n - 1) ++ [kLast] = List.finRange n := by
      have hlt_len : n - 1 < (List.finRange n).length := by simp only [List.length_finRange]; omega
      have ht := List.take_succ_eq_append_getElem hlt_len
      rw [show n - 1 + 1 = n by omega, List.take_of_length_le (by simp)] at ht
      simpa [kLast] using ht.symm
    dsimp only [full, Clause.resolvent]
    rw [filter_chainPrefix hdisj (by omega : n - 1 < n), hfilt2, ← htake,
      List.filterMap_eq_flatMap_toList, List.filterMap_eq_flatMap_toList]
    simp
  have hp₃ := hp₂.resolvent (ext kLast.castSucc)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem₀)))
    List.mem_cons_self (by simp [kLast, Fin.castSucc]) (htail2 ▸ List.mem_cons_self)
  refine ⟨full :: tail2 :: sp :: st :: ls₀, hp₃, by simp only [List.length_cons]; omega,
    fun c hc => ?_, hfull ▸ List.mem_cons_self⟩
  have hopt : (item kLast).toList.length ≤ 1 := Option.length_toList_le
  rcases List.mem_cons.1 hc with rfl | hc
  · rw [hfull]
    exact ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
      (by simp))).trans (le_max_right 3 n)
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [htail2]
      exact ((List.toFinset_card_le _).trans (by simp; omega)).trans (le_max_left 3 n)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ((List.toFinset_card_le _).trans (by simp [sp])).trans
          ((show 1 ≤ 3 by decide).trans (le_max_left 3 n))
      · rcases List.mem_cons.1 hc with rfl | hc
        · refine ((List.toFinset_card_le _).trans ?_).trans (le_max_left 3 n)
          simp only [st, List.cons_append, List.length_cons, List.length_append, List.length_nil]
          omega
        · exact hw₀ c hc

/-! ### Restricting proofs by partial assignments -/

/-- `φ` restricted by the partial assignment `ρ`, which fixes every variable `v` with
`ρ v = some b` to `b`: the clauses that `ρ` satisfies are dropped, and the literals of fixed
variables are removed from the others. -/
def restrictBy (φ : CNF V) (ρ : V → Option Bool) : CNF V :=
  (φ.filter fun c => decide (∀ l ∈ c, ρ l.1 ≠ some l.2)).map
    (List.filter fun l => decide (ρ l.1 = none))

omit [DecidableEq V] in
/-- A clause belongs to `φ.restrictBy ρ` iff it is obtained from a clause of `φ` not satisfied by
`ρ` by keeping only the literals on variables where `ρ` is `none`. -/
@[simp] theorem mem_restrictBy {ρ : V → Option Bool} :
    c ∈ φ.restrictBy ρ ↔
      ∃ d ∈ φ, (∀ l ∈ d, ρ l.1 ≠ some l.2) ∧ d.filter (fun l => decide (ρ l.1 = none)) = c := by
  simp [restrictBy, and_assoc]

omit [DecidableEq V] in
/-- A formula restricted by `ρ` mentions only variables that `ρ` does not fix. -/
theorem eq_none_of_mem_restrictBy {ρ : V → Option Bool} (hc : c ∈ φ.restrictBy ρ)
    {l : Literal V} (hl : l ∈ c) : ρ l.1 = none := by
  obtain ⟨d, -, -, rfl⟩ := mem_restrictBy.1 hc
  exact of_decide_eq_true (List.mem_filter.1 hl).2

/-- The lines of a proof from a formula restricted by `ρ` mention only variables that `ρ` does not
fix. -/
theorem IsProof.eq_none_of_restrictBy {ρ : V → Option Bool} (h : (φ.restrictBy ρ).IsProof ls)
    (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) : ρ l.1 = none := by
  obtain ⟨d, hd, b, hb⟩ := mem_vars.1 (h.fst_mem_vars hc hl)
  exact eq_none_of_mem_restrictBy (l := (l.1, b)) hd hb

/-- Sublist-preserving variant of `Clause.subset_resolvent_left`. -/
private theorem sublist_resolvent_left {c c₁ c₂ : Clause V} {v : V} (h : c.Sublist c₁)
    (hv : (v, true) ∉ c) : c.Sublist (c₁.resolvent c₂ v) := by
  have hf : c.filter (· ≠ (v, true)) = c :=
    List.filter_eq_self.2 fun l hl => decide_eq_true fun he => hv (he ▸ hl)
  exact (hf ▸ h.filter _).trans (List.sublist_append_left _ _)

/-- Sublist-preserving variant of `Clause.subset_resolvent_right`. -/
private theorem sublist_resolvent_right {c c₁ c₂ : Clause V} {v : V} (h : c.Sublist c₂)
    (hv : (v, false) ∉ c) : c.Sublist (c₁.resolvent c₂ v) := by
  have hf : c.filter (· ≠ (v, false)) = c :=
    List.filter_eq_self.2 fun l hl => decide_eq_true fun he => hv (he ▸ hl)
  exact (hf ▸ h.filter _).trans (List.sublist_append_right _ _)

/-- Helper: sublist-preserving variant of `exists_subset_resolvent`. -/
private theorem exists_sublist_resolvent {ls' : List (Clause V)} {c₁ c₂ c₁' c₂' : Clause V}
    {u : V} (hc₁' : c₁' ∈ ls') (hc₂' : c₂' ∈ ls') (hsub₁ : c₁'.Sublist c₁)
    (hsub₂ : c₂'.Sublist c₂) :
    ∃ c', (c' ∈ ls' ∨ ∃ c₁' c₂', c₁' ∈ ls' ∧ c₂' ∈ ls' ∧ (u, true) ∈ c₁' ∧
      (u, false) ∈ c₂' ∧ c' = c₁'.resolvent c₂' u) ∧ c'.Sublist (c₁.resolvent c₂ u) := by
  by_cases hu₁' : (u, true) ∈ c₁'
  · by_cases hu₂' : (u, false) ∈ c₂'
    · exact ⟨_, Or.inr ⟨c₁', c₂', hc₁', hc₂', hu₁', hu₂', rfl⟩,
        (hsub₁.filter _).append (hsub₂.filter _)⟩
    · exact ⟨c₂', Or.inl hc₂', sublist_resolvent_right hsub₂ hu₂'⟩
  · exact ⟨c₁', Or.inl hc₁', sublist_resolvent_left hsub₁ hu₁'⟩

/-- **Restricting a proof by a partial assignment.** A proof from `φ` becomes a proof from `φ`
restricted by `ρ`. Every line of the original proof that `ρ` does not satisfy is replaced by a line
of the new proof that is a sublist of it, and the lines of the new proof are, in order, sublists of
distinct lines of the original proof that `ρ` does not satisfy. In particular the new proof has at
most as many lines with any property inherited by superlists (including width and encoded length)
as the original proof has unsatisfied lines with that property. -/
theorem IsProof.restrictBy (h : φ.IsProof ls) (ρ : V → Option Bool) :
    ∃ ls', (φ.restrictBy ρ).IsProof ls' ∧
      (∀ c ∈ ls, (∀ l ∈ c, ρ l.1 ≠ some l.2) → ∃ c' ∈ ls', c'.Sublist c) ∧
      ∃ ks, ks.Sublist ls ∧ (∀ c ∈ ks, ∀ l ∈ c, ρ l.1 ≠ some l.2) ∧
        List.Forall₂ (fun c' c : Clause V => c'.Sublist c) ls' ks := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, [], .slnil, by simp, .nil⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', h', hsub, ks, hks, hfree, hF⟩ := ih
    by_cases hsat : ∀ l ∈ c, ρ l.1 ≠ some l.2
    · exact ⟨c.filter (fun l => decide (ρ l.1 = none)) :: ls',
        h'.mem (mem_restrictBy.2 ⟨c, hc, hsat, rfl⟩), List.forall_mem_cons.2
          ⟨fun _ => ⟨_, List.mem_cons_self, List.filter_sublist⟩,
            fun e he hfe => List.exists_mem_cons_of_exists (hsub e he hfe)⟩,
        c :: ks, hks.cons_cons c, List.forall_mem_cons.2 ⟨hsat, hfree⟩,
        .cons List.filter_sublist hF⟩
    · exact ⟨ls', h', List.forall_mem_cons.2 ⟨fun hfe => absurd hfe hsat, hsub⟩, ks, hks.cons c,
        hfree, hF⟩
  | @resolvent ls c₁ c₂ u _ h₁ h₂ hu₁ hu₂ ih =>
    obtain ⟨ls', h', hsub, ks, hks, hfree, hF⟩ := ih
    by_cases hsat : ∀ l ∈ c₁.resolvent c₂ u, ρ l.1 ≠ some l.2
    swap
    · exact ⟨ls', h', List.forall_mem_cons.2 ⟨fun hfe => absurd hfe hsat, hsub⟩, ks, hks.cons _,
        hfree, hF⟩
    have hne (c' : Clause V) (hc' : c' ∈ ls') (l : Literal V) (hl : l ∈ c') : ρ l.1 = none :=
      h'.eq_none_of_restrictBy hc' hl
    -- the new line to add, if any: a sublist of the resolvent derivable from `ls'`
    have key : ∃ c', (c' ∈ ls' ∨ ∃ c₁' c₂', c₁' ∈ ls' ∧ c₂' ∈ ls' ∧ (u, true) ∈ c₁' ∧
        (u, false) ∈ c₂' ∧ c' = c₁'.resolvent c₂' u) ∧ c'.Sublist (c₁.resolvent c₂ u) := by
      by_cases hv₁ : ∀ l ∈ c₁, ρ l.1 ≠ some l.2
      swap
      · -- `ρ` satisfies the first premise only through `u = true`, so not the second premise
        push Not at hv₁
        obtain ⟨l, hl, hρl⟩ := hv₁
        obtain rfl := Clause.eq_of_mem_of_notMem_resolvent_left hl fun h => hsat _ h hρl
        obtain ⟨c₂', hc₂', hsub₂⟩ := hsub c₂ h₂ fun l hl hρ => by
          by_cases hl' : l = (u, false)
          · subst hl'
            exact absurd (hρl.symm.trans hρ) (by simp)
          · exact hsat l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hl'⟩)) hρ
        refine ⟨c₂', Or.inl hc₂', sublist_resolvent_right hsub₂ fun hu => ?_⟩
        exact absurd (hρl.symm.trans (hne _ hc₂' (u, false) hu)) (by simp)
      by_cases hv₂ : ∀ l ∈ c₂, ρ l.1 ≠ some l.2
      swap
      · -- `ρ` satisfies the second premise only through `u = false`
        push Not at hv₂
        obtain ⟨l, hl, hρl⟩ := hv₂
        obtain rfl := Clause.eq_of_mem_of_notMem_resolvent_right hl fun h => hsat _ h hρl
        obtain ⟨c₁', hc₁', hsub₁⟩ := hsub c₁ h₁ hv₁
        refine ⟨c₁', Or.inl hc₁', sublist_resolvent_left hsub₁ fun hu => ?_⟩
        exact absurd (hρl.symm.trans (hne _ hc₁' (u, true) hu)) (by simp)
      obtain ⟨c₁', hc₁', hsub₁⟩ := hsub c₁ h₁ hv₁
      obtain ⟨c₂', hc₂', hsub₂⟩ := hsub c₂ h₂ hv₂
      exact exists_sublist_resolvent hc₁' hc₂' hsub₁ hsub₂
    obtain ⟨c', hc' | ⟨c₁', c₂', hc₁', hc₂', hu₁', hu₂', rfl⟩, hsub'⟩ := key
    · exact ⟨ls', h', List.forall_mem_cons.2 ⟨fun _ => ⟨c', hc', hsub'⟩, hsub⟩, ks, hks.cons _,
        hfree, hF⟩
    · exact ⟨_ :: ls', h'.resolvent u hc₁' hc₂' hu₁' hu₂', List.forall_mem_cons.2
          ⟨fun _ => ⟨_, List.mem_cons_self, hsub'⟩,
            fun e he hfe => List.exists_mem_cons_of_exists (hsub e he hfe)⟩,
        _ :: ks, hks.cons_cons _, List.forall_mem_cons.2 ⟨hsat, hfree⟩, .cons hsub' hF⟩

private theorem countP_le_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} {p : α → Bool} {q : β → Bool} (h : List.Forall₂ R xs ys)
    (hpq : ∀ {x y}, R x y → p x → q y) : xs.countP p ≤ ys.countP q := by
  induction h with
  | nil => exact le_rfl
  | @cons x y xs ys hxy _ ih =>
    by_cases hx : p x
    · simpa only [List.countP_cons_of_pos hx, List.countP_cons_of_pos (hpq hxy hx)] using
        Nat.add_le_add_right ih 1
    · rw [List.countP_cons_of_neg hx]
      exact ih.trans ((List.sublist_cons_self y ys).countP_le)

/-- **Restricting a proof.** A proof from `φ` becomes a proof from `φ` with `v` fixed to `b`, with
at most as many lines. Every line of the original proof that does not contain the literal `(v, b)`
is replaced by a line of the new proof with a subset of its literals, and for every `w` the new
proof has at most as many lines wider than `w` as the original proof has lines without `(v, b)`
wider than `w`. -/
theorem IsProof.restrict (h : φ.IsProof ls) (v : V) (b : Bool) :
    ∃ ls', (φ.restrict v b).IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c ∈ ls, (v, b) ∉ c → ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c) ∧
      ∀ w, ls'.countP (fun c => w < c.width) ≤ ls.countP (fun c => (v, b) ∉ c ∧ w < c.width) := by
  let ρ : V → Option Bool := fun u => if u = v then some b else none
  have hfree {c : Clause V} : (∀ l ∈ c, ρ l.1 ≠ some l.2) ↔ (v, b) ∉ c := by
    constructor
    · exact fun h hc => h (v, b) hc (ite_eq_left rfl)
    · intro hc
      rintro ⟨u, a⟩ hl
      by_cases hu : u = v
      · subst u
        exact fun he => hc (Option.some.inj (by simpa only [ρ, ite_eq_left rfl] using he) ▸ hl)
      · simp [ρ, hu]
  -- On a clause that survives the restriction, any literal on `v` has sign `!b`.
  have hformula : φ.restrictBy ρ ⊆ φ.restrict v b := by
    intro c hc
    obtain ⟨d, hd, hdc, rfl⟩ := mem_restrictBy.1 hc
    have hvd := hfree.mp hdc
    refine mem_restrict.2 ⟨d, hd, hvd, List.filter_congr ?_⟩
    rintro ⟨u, a⟩ hl
    by_cases hu : u = v
    · subst u
      have ha : a = !b := Bool.eq_not_of_ne fun he => hvd (he ▸ hl)
      simp [ρ, ha]
    · simp [ρ, hu]
  obtain ⟨ls', h', hsub, ks, hks, hfreeks, hF⟩ := h.restrictBy ρ
  refine ⟨ls', h'.mono hformula, hF.length_eq.le.trans hks.length_le,
    fun c hc hvc =>
      let ⟨c', hc', hsl⟩ := hsub c hc (hfree.mpr hvc)
      ⟨c', hc', fun _ h => hsl.subset h⟩,
    fun w => ?_⟩
  calc
    ls'.countP (fun c => w < c.width) ≤ ks.countP (fun c => w < c.width) := by
      refine countP_le_of_forall₂ hF fun hsub hw => ?_
      exact decide_eq_true ((of_decide_eq_true hw).trans_le
        (Clause.width_le_width fun _ h => hsub.subset h))
    _ ≤ ks.countP (fun c => (v, b) ∉ c ∧ w < c.width) :=
      List.countP_mono_left fun c hc hw =>
        decide_eq_true ⟨hfree.mp (hfreeks c hc), of_decide_eq_true hw⟩
    _ ≤ _ := hks.countP_le

end CNF

end Cslib.Logic.PL
