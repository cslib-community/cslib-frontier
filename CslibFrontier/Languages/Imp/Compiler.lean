/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Imp.Shift
public import Mathlib.Computability.PartrecCode

/-!
# Compiling Partial Recursive Functions to IMP and IMP Quines

This module constructs a primitive-recursive compiler `compile : Nat.Partrec.Code → Stmt` from
Mathlib's partial recursive function codes into `IMP`, proves exact operational simulation in the
`Nat.Partrec.Code → IMP` direction (`compile_correct`, `compile_eval_iff`, `compile_halts_iff`),
and applies Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point`) with no-op padding to
construct `IMP` quines of arbitrarily large Gödel number (`exists_quine_ge`).

## Main definitions

* `Cslib.Languages.Imp.compile`: primitive-recursive compiler `Nat.Partrec.Code → Stmt`.
* `Cslib.Languages.Imp.IsQuine`: self-reproducing `IMP` statements outputting their own
  Gödel encoding on every input state.

## Main results

* `Cslib.Languages.Imp.compile_correct`, `compile_eval_iff`, `compile_halts_iff`:
  exact simulation of `Nat.Partrec.Code` by `compile` in `IMP`.
* `Cslib.Languages.Imp.primrec_compile`: primitive recursiveness of `compile`.
* `Cslib.Languages.Imp.exists_quine_ge`: existence of `IMP` quines with arbitrarily large
  Gödel encoding `encode q ≥ m`.
-/

public section

open Encodable Denumerable

namespace Cslib.Languages.Imp

/-! ### Primitive-recursive compiler from `Nat.Partrec.Code` to `IMP` -/

private def pairStmt (sf sg : Stmt) : Stmt :=
  .seq (.assign 1 (.var 0)) <|
  .seq (.assign 2 (.var 1)) <|
  .seq (shiftStmt 2 sf) <|
  .seq (.assign 3 (.var 1)) <|
  .seq (shiftStmt 3 sg) <|
  stmtPair 2 3 0

private def precLoopBody (sg : Stmt) : Stmt :=
  .seq (stmtPair 3 4 5) <|
  .seq (stmtPair 1 5 6) <|
  .seq (shiftStmt 6 sg) <|
  .seq (.assign 4 (.var 6)) <|
  .assign 3 (.add (.var 3) .one)

private def precStmt (sf sg : Stmt) : Stmt :=
  .seq (stmtUnpair 0 1 2 3) <|
  .seq (.assign 4 (.var 1)) <|
  .seq (shiftStmt 4 sf) <|
  .seq (.assign 3 .zero) <|
  .seq (.whileDo (.lt (.var 3) (.var 2)) (precLoopBody sg)) <|
  .assign 0 (.var 4)

private def rfindLoopBody (sf : Stmt) : Stmt :=
  .seq (stmtPair 1 2 4) <|
  .seq (shiftStmt 4 sf) <|
  .seq (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) <|
  .ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one))

private def rfindStmt (sf : Stmt) : Stmt :=
  .seq (stmtUnpair 0 1 2 3) <|
  .seq (.assign 3 .one) <|
  .seq (.whileDo (.eq (.var 3) .one) (rfindLoopBody sf)) <|
  .assign 0 (.var 2)

/-- Compile a `Nat.Partrec.Code` program to an `IMP` statement with input and output in
variable `0` (and scratch variables `≥ 1`). -/
def compile : Nat.Partrec.Code → Stmt
  | .zero => .assign 0 .zero
  | .succ => .assign 0 (.add (.var 0) .one)
  | .left => .seq (stmtUnpair 0 1 2 3) (.assign 0 (.var 1))
  | .right => .seq (stmtUnpair 0 1 2 3) (.assign 0 (.var 2))
  | .pair cf cg => pairStmt (compile cf) (compile cg)
  | .comp cf cg => .seq (compile cg) (compile cf)
  | .prec cf cg => precStmt (compile cf) (compile cg)
  | .rfind' cf => rfindStmt (compile cf)

private abbrev CompileSpec (c : Nat.Partrec.Code) : Prop :=
  ∀ (σ : State) (x : ℕ), σ.get 0 = x →
    (∀ y : ℕ, y ∈ c.eval x → ∃ π, EvalStmt (compile c) σ π ∧ π.get 0 = y) ∧
    (∀ π, EvalStmt (compile c) σ π → ∃ y ∈ c.eval x, π.get 0 = y)

private theorem evalStmt_assign_eq {v : ℕ} {e : AExp} {σ : State} {z : ℤ}
    (h : evalAExp σ e = z) : EvalStmt (.assign v e) σ (σ.set v z) :=
  h ▸ EvalStmt.assign v e σ

private theorem evalStmt_seq_of_eval {s₁ s₂ : Stmt} {σ τ π : State}
    (h₁ : EvalStmt s₁ σ τ) (h : EvalStmt (.seq s₁ s₂) σ π) : EvalStmt s₂ τ π := by
  cases h with
  | seq h₁' h₂ => exact evalStmt_deterministic h₁' h₁ ▸ h₂

private theorem evalStmt_seq_out {s : Stmt} {v : ℕ} {σ π : State}
    (h : EvalStmt (.seq s (.assign 0 (.var v))) σ π) :
    ∃ τ, EvalStmt s σ τ ∧ π.get 0 = τ.get v := by
  cases h with
  | seq hs ha =>
    cases ha
    exact ⟨_, hs, by simp [evalAExp]⟩

@[elab_as_elim]
private theorem evalStmt_while_ind {b : BExp} {s : Stmt} {motive : State → State → Prop}
    {τ ρ : State} (h : EvalStmt (.whileDo b s) τ ρ)
    (hfalse : ∀ {τ}, evalBExp τ b = false → motive τ τ)
    (htrue : ∀ {τ τ' ρ}, evalBExp τ b = true → EvalStmt s τ τ' →
      EvalStmt (.whileDo b s) τ' ρ → motive τ' ρ → motive τ ρ) :
    motive τ ρ := by
  generalize hw : Stmt.whileDo b s = w at h
  induction h with
  | whileFalse hb =>
    cases hw
    exact hfalse hb
  | whileTrue hb hs hr _ ih =>
    cases hw
    exact htrue hb hs hr (ih rfl)
  | _ => cases hw

private theorem shift_compile_fwd {c : Nat.Partrec.Code} (hc : CompileSpec c)
    (k : ℕ) {σ : State} {x y : ℕ} (hx : σ.get k = x) (hy : y ∈ c.eval x) :
    ∃ τ, EvalStmt (shiftStmt k (compile c)) σ τ ∧
      τ.get k = y ∧ ∀ v < k, τ.get v = σ.get v := by
  obtain ⟨ρ, hρ, hρ0⟩ := (hc (σ.dropVars k) x (by simpa using hx)).1 y hy
  refine ⟨State.splice k σ ρ,
    (evalStmt_shiftStmt_iff k).2 ⟨by simpa using hρ, fun v hv ↦ State.get_splice_lt hv σ ρ⟩,
    ?_, fun v hv ↦ State.get_splice_lt hv σ ρ⟩
  rw [State.get_splice_ge le_rfl]
  simpa using hρ0

private theorem shift_compile_bwd {c : Nat.Partrec.Code} (hc : CompileSpec c)
    (k : ℕ) {σ τ : State} {x : ℕ} (hx : σ.get k = x)
    (h : EvalStmt (shiftStmt k (compile c)) σ τ) :
    ∃ y ∈ c.eval x, τ.get k = y ∧ ∀ v < k, τ.get v = σ.get v := by
  obtain ⟨hsub, hpres⟩ := (evalStmt_shiftStmt_iff k).1 h
  obtain ⟨y, hy, hy0⟩ := (hc (σ.dropVars k) x (by simpa using hx)).2 _ hsub
  exact ⟨y, hy, by simpa using hy0, hpres⟩

private theorem evalStmt_unpair0123 {σ : State} {x : ℕ} (hσ : σ.get 0 = x) :
    ∃ σu, EvalStmt (stmtUnpair 0 1 2 3) σ σu ∧
      σu.get 1 = x.unpair.1 ∧ σu.get 2 = x.unpair.2 :=
  ⟨_, evalStmt_stmtUnpair (inVar := 0) (lVar := 1) (rVar := 2) (sVar := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) hσ,
    by rw [State.get_set_ne _ (by decide), State.get_set_self],
    State.get_set_self _ _ _⟩

private theorem compile_unpair_proj {c : Nat.Partrec.Code} {var : ℕ} {proj : ℕ → ℕ}
    (hc : compile c = .seq (stmtUnpair 0 1 2 3) (.assign 0 (.var var)))
    (heval : ∀ x, c.eval x = Part.some (proj x))
    (hvar : ∀ (σ : State) (x : ℕ),
      σ.get 1 = x.unpair.1 → σ.get 2 = x.unpair.2 → σ.get var = proj x) :
    CompileSpec c := by
  intro σ x hσ
  obtain ⟨τ, hunp, hτ1, hτ2⟩ := evalStmt_unpair0123 hσ
  have hass : EvalStmt (.assign 0 (.var var)) τ (τ.set 0 (proj x : ℤ)) :=
    evalStmt_assign_eq (hvar τ x hτ1 hτ2)
  have hev : EvalStmt (compile c) σ (τ.set 0 (proj x : ℤ)) := hc ▸ EvalStmt.seq hunp hass
  refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
  · rw [heval, Part.mem_some_iff] at hy
    subst hy
    exact ⟨τ.set 0 (proj x : ℤ), hev, by simp⟩
  · have hEq := evalStmt_deterministic hπ hev
    subst hEq
    exact ⟨proj x, (heval x).symm ▸ Part.mem_some _, by simp⟩

private theorem compile_pair {cf cg : Nat.Partrec.Code}
    (ihf : CompileSpec cf) (ihg : CompileSpec cg) : CompileSpec (.pair cf cg) := by
  intro σ x hσ
  set σ₁ := σ.set 1 (x : ℤ)
  have h1 : EvalStmt (.assign 1 (.var 0)) σ σ₁ := evalStmt_assign_eq hσ
  set σ₂ := σ₁.set 2 (x : ℤ)
  have h2 : EvalStmt (.assign 2 (.var 1)) σ₁ σ₂ := evalStmt_assign_eq (State.get_set_self σ 1 _)
  have hσ₂_1 : σ₂.get 1 = x := by rw [State.get_set_ne _ (by decide), State.get_set_self]
  have hσ₂_2 : σ₂.get 2 = x := State.get_set_self _ _ _
  have hpair_iff (y : ℕ) : y ∈ (Nat.Partrec.Code.pair cf cg).eval x ↔
      ∃ a ∈ cf.eval x, ∃ b ∈ cg.eval x, Nat.pair a b = y := by
    simp [Nat.Partrec.Code.eval, Seq.seq, Functor.map]
  have hfwd : ∀ y : ℕ, y ∈ (Nat.Partrec.Code.pair cf cg).eval x →
      ∃ π, EvalStmt (compile (.pair cf cg)) σ π ∧ π.get 0 = y := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := (hpair_iff y).1 hy
    obtain ⟨σ₃, h3, hσ₃_2, hpres3⟩ := shift_compile_fwd ihf 2 hσ₂_2 ha
    have h4 : EvalStmt (.assign 3 (.var 1)) σ₃ (σ₃.set 3 (x : ℤ)) :=
      evalStmt_assign_eq ((hpres3 1 (by decide)).trans hσ₂_1)
    obtain ⟨σ₅, h5, hσ₅_3, hpres5⟩ := shift_compile_fwd ihg 3 (State.get_set_self σ₃ 3 x) hb
    have hσ₅_2 : σ₅.get 2 = a := by
      rw [hpres5 2 (by decide), State.get_set_ne _ (by decide), hσ₃_2]
    have h6 := evalStmt_stmtPair (aVar := 2) (bVar := 3) (outVar := 0)
      (by decide) (by decide) hσ₅_2 hσ₅_3
    exact ⟨σ₅.set 0 (Nat.pair a b : ℤ),
      EvalStmt.seq h1 (EvalStmt.seq h2 (EvalStmt.seq h3
        (EvalStmt.seq h4 (EvalStmt.seq h5 h6)))), by simp⟩
  refine ⟨hfwd, fun π hπ ↦ ?_⟩
  cases evalStmt_seq_of_eval h2 (evalStmt_seq_of_eval h1 hπ) with
  | @seq _ _ _ τ₃ _ h3' hrest =>
    obtain ⟨a, ha, -, hpres3⟩ := shift_compile_bwd ihf 2 hσ₂_2 h3'
    have h4 : EvalStmt (.assign 3 (.var 1)) τ₃ (τ₃.set 3 (x : ℤ)) :=
      evalStmt_assign_eq ((hpres3 1 (by decide)).trans hσ₂_1)
    cases evalStmt_seq_of_eval h4 hrest with
    | seq h5' _ =>
      obtain ⟨b, hb, -, -⟩ := shift_compile_bwd ihg 3 (State.get_set_self τ₃ 3 x) h5'
      have hab : Nat.pair a b ∈ (Nat.Partrec.Code.pair cf cg).eval x :=
        (hpair_iff _).2 ⟨a, ha, b, hb, rfl⟩
      obtain ⟨π', hπ', hπ'0⟩ := hfwd _ hab
      exact ⟨Nat.pair a b, hab, evalStmt_deterministic hπ hπ' ▸ hπ'0⟩

private theorem evalStmt_precPair {a i acc : ℕ} {τ : State}
    (h1 : τ.get 1 = a) (h3 : τ.get 3 = i) (h4 : τ.get 4 = acc) :
    EvalStmt (stmtPair 3 4 5) τ (τ.set 5 (Nat.pair i acc : ℤ)) ∧
    EvalStmt (stmtPair 1 5 6) (τ.set 5 (Nat.pair i acc : ℤ))
      ((τ.set 5 (Nat.pair i acc : ℤ)).set 6 (Nat.pair a (Nat.pair i acc) : ℤ)) := by
  have hp1 := evalStmt_stmtPair (aVar := 3) (bVar := 4) (outVar := 5) (by decide) (by decide) h3 h4
  have hτ1_1 : (τ.set 5 (Nat.pair i acc : ℤ)).get 1 = a := by
    rw [State.get_set_ne _ (by decide), h1]
  have hp2 := evalStmt_stmtPair (aVar := 1) (bVar := 5) (outVar := 6) (by decide) (by decide)
    hτ1_1 (State.get_set_self _ _ _)
  exact ⟨hp1, hp2⟩

private theorem precBody_fwd {cg : Nat.Partrec.Code} (ihg : CompileSpec cg)
    {a n i acc acc' : ℕ} {τ : State}
    (h1 : τ.get 1 = a) (h2 : τ.get 2 = n) (h3 : τ.get 3 = i) (h4 : τ.get 4 = acc)
    (hmem : acc' ∈ cg.eval (Nat.pair a (Nat.pair i acc))) :
    ∃ τ', EvalStmt (precLoopBody (compile cg)) τ τ' ∧
      τ'.get 1 = a ∧ τ'.get 2 = n ∧ τ'.get 3 = (i + 1 : ℕ) ∧ τ'.get 4 = acc' := by
  obtain ⟨hp1, hp2⟩ := evalStmt_precPair h1 h3 h4
  set τ1 := τ.set 5 (Nat.pair i acc : ℤ)
  set τ2 := τ1.set 6 (Nat.pair a (Nat.pair i acc) : ℤ)
  obtain ⟨τ3, hcg, hτ3_6, hpres⟩ :=
    shift_compile_fwd ihg 6 (State.get_set_self τ1 6 (Nat.pair a (Nat.pair i acc) : ℤ)) hmem
  have hτ3_1 : τ3.get 1 = a := by
    rw [hpres 1 (by decide), State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), h1]
  have hτ3_2 : τ3.get 2 = n := by
    rw [hpres 2 (by decide), State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), h2]
  have hτ3_3 : τ3.get 3 = i := by
    rw [hpres 3 (by decide), State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), h3]
  set τ4 := τ3.set 4 (acc' : ℤ)
  have hset_acc : EvalStmt (.assign 4 (.var 6)) τ3 τ4 := evalStmt_assign_eq hτ3_6
  have hinc : EvalStmt (.assign 3 (.add (.var 3) .one)) τ4 (τ4.set 3 ((i + 1 : ℕ) : ℤ)) := by
    refine evalStmt_assign_eq ?_
    rw [evalAExp, evalAExp, evalAExp, State.get_set_ne _ (by decide), hτ3_3]
    simp
  refine ⟨τ4.set 3 ((i + 1 : ℕ) : ℤ), EvalStmt.seq hp1 (EvalStmt.seq hp2 (EvalStmt.seq hcg
    (EvalStmt.seq hset_acc hinc))), ?_, ?_, State.get_set_self _ _ _,
    by rw [State.get_set_ne _ (by decide), State.get_set_self]⟩
  · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), hτ3_1]
  · rw [State.get_set_ne _ (by decide), State.get_set_ne _ (by decide), hτ3_2]

private theorem precBody_bwd {cg : Nat.Partrec.Code} (ihg : CompileSpec cg)
    {a n i acc : ℕ} {τ τ' : State}
    (h1 : τ.get 1 = a) (h2 : τ.get 2 = n) (h3 : τ.get 3 = i) (h4 : τ.get 4 = acc)
    (hstep : EvalStmt (precLoopBody (compile cg)) τ τ') :
    ∃ acc' ∈ cg.eval (Nat.pair a (Nat.pair i acc)),
      τ'.get 1 = a ∧ τ'.get 2 = n ∧ τ'.get 3 = (i + 1 : ℕ) ∧ τ'.get 4 = acc' := by
  obtain ⟨hp1, hp2⟩ := evalStmt_precPair h1 h3 h4
  cases evalStmt_seq_of_eval hp2 (evalStmt_seq_of_eval hp1 hstep) with
  | seq hcg _ =>
    obtain ⟨acc', hacc', -, -⟩ := shift_compile_bwd ihg 6 (State.get_set_self _ _ _) hcg
    obtain ⟨τ'', hstep'', h1'', h2'', h3'', h4''⟩ := precBody_fwd ihg h1 h2 h3 h4 hacc'
    rw [evalStmt_deterministic hstep hstep'']
    exact ⟨acc', hacc', h1'', h2'', h3'', h4''⟩

private theorem compile_prec {cf cg : Nat.Partrec.Code}
    (ihf : CompileSpec cf) (ihg : CompileSpec cg) : CompileSpec (.prec cf cg) := by
  intro σ x hσ
  set a := x.unpair.1
  set n := x.unpair.2
  obtain ⟨σu, hunp, hσu_1, hσu_2⟩ := evalStmt_unpair0123 hσ
  set σa := σu.set 4 (a : ℤ)
  have hset4 : EvalStmt (.assign 4 (.var 1)) σu σa := evalStmt_assign_eq hσu_1
  let loop := Stmt.whileDo (.lt (.var 3) (.var 2)) (precLoopBody (compile cg))
  let recVal : ℕ → Part ℕ :=
    Nat.rec (cf.eval a) fun i IH ↦ IH.bind fun v ↦ cg.eval (Nat.pair a (Nat.pair i v))
  have hrec_eval : Nat.Partrec.Code.eval (.prec cf cg) x = recVal n := by
    simp [Nat.Partrec.Code.eval, Nat.unpaired, recVal, a, n, bind]
  have hinit {τ : State} (hp : ∀ v < 4, τ.get v = σa.get v) :
      (τ.set 3 0).get 1 = a ∧ (τ.set 3 0).get 2 = n := by
    simp [State.get_set_ne, hp 1 (by decide), hp 2 (by decide), σa, hσu_1, hσu_2, a, n]
  refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
  · rw [hrec_eval] at hy
    have hwalk (k : ℕ) : k ≤ n → ∀ v ∈ recVal k, ∃ σb τ, EvalStmt (shiftStmt 4 (compile cf)) σa σb ∧
        (∀ ρ, EvalStmt loop τ ρ → EvalStmt loop (σb.set 3 0) ρ) ∧
        τ.get 1 = a ∧ τ.get 2 = n ∧ τ.get 3 = (k : ℕ) ∧ τ.get 4 = v := by
      induction k with
      | zero =>
        intro _ v hv
        obtain ⟨σb, hcf, hσb_4, hpres4⟩ := shift_compile_fwd ihf 4 (State.get_set_self _ _ _) hv
        exact ⟨σb, σb.set 3 0, hcf, fun _ h ↦ h, (hinit hpres4).1, (hinit hpres4).2,
          by simp, by rw [State.get_set_ne _ (by decide), hσb_4]⟩
      | succ k ih =>
        intro hk v hv
        obtain ⟨u, hu, huv⟩ := Part.mem_bind_iff.1 hv
        obtain ⟨σb, τ, hcf, hpre, h1, h2, h3, h4⟩ := ih (by omega) u hu
        obtain ⟨τ', hstep, h1', h2', h3', h4'⟩ := precBody_fwd ihg h1 h2 h3 h4 huv
        exact ⟨σb, τ', hcf, fun ρ hρ ↦ hpre ρ (EvalStmt.whileTrue
          (by simpa [evalBExp, evalAExp, h2, h3] using (by omega : k < n)) hstep hρ),
          h1', h2', h3', h4'⟩
    obtain ⟨σb, ρ, hcf, hpre, -, h2, h3, h4⟩ := hwalk n le_rfl y hy
    exact ⟨ρ.set 0 (y : ℤ), EvalStmt.seq hunp (EvalStmt.seq hset4 (EvalStmt.seq hcf
      (EvalStmt.seq (EvalStmt.assign 3 .zero σb) (EvalStmt.seq
        (hpre ρ (EvalStmt.whileFalse (by simp [evalBExp, evalAExp, h2, h3])))
        (evalStmt_assign_eq h4))))), by simp⟩
  · cases evalStmt_seq_of_eval hset4 (evalStmt_seq_of_eval hunp hπ) with
    | @seq _ _ _ τcf _ hcf hrest =>
      obtain ⟨v₀, hv₀, hv₀4, hpres4⟩ := shift_compile_bwd ihf 4 (State.get_set_self _ _ _) hcf
      obtain ⟨τ', hloop, hπ0⟩ :=
        evalStmt_seq_out (evalStmt_seq_of_eval (EvalStmt.assign 3 .zero τcf) hrest)
      have hloop_bwd {τ ρ : State} (h : EvalStmt loop τ ρ) :
          ∀ i ≤ n, τ.get 1 = a → τ.get 2 = n → τ.get 3 = (i : ℕ) →
          ∀ v ∈ recVal i, τ.get 4 = v → ∃ y ∈ recVal n, ρ.get 4 = y := by
        refine evalStmt_while_ind h ?_ ?_
        · intro τ hb i hi _ h2 h3 v hv h4
          simp only [evalBExp, evalAExp, h2, h3, decide_eq_false_iff_not, not_lt] at hb
          exact ⟨v, (show i = n by omega) ▸ hv, h4⟩
        · intro τ τ' ρ hb hstep _ ih i hi h1 h2 h3 v hv h4
          simp only [evalBExp, evalAExp, h2, h3, decide_eq_true_eq] at hb
          obtain ⟨v', hv', h1', h2', h3', h4'⟩ := precBody_bwd ihg h1 h2 h3 h4 hstep
          exact ih (i + 1) (by omega) h1' h2' h3' v' (Part.mem_bind_iff.2 ⟨v, hv, hv'⟩) h4'
      obtain ⟨y, hy, h4k⟩ := hloop_bwd hloop 0 (Nat.zero_le n) (hinit hpres4).1 (hinit hpres4).2
        (by simp [evalAExp]) v₀ hv₀ (by rw [State.get_set_ne _ (by decide), hv₀4])
      exact ⟨y, hrec_eval.symm ▸ hy, hπ0.trans h4k⟩

private theorem rfindBody_fwd {cf : Nat.Partrec.Code} (ihf : CompileSpec cf)
    {a k r : ℕ} {τ : State}
    (h1 : τ.get 1 = a) (h2 : τ.get 2 = k) (h3 : τ.get 3 = 1) (hr : r ∈ cf.eval (Nat.pair a k)) :
    ∃ τ', EvalStmt (rfindLoopBody (compile cf)) τ τ' ∧
      τ'.get 1 = a ∧
      (r = 0 → τ'.get 2 = k ∧ τ'.get 3 = 0) ∧
      (r ≠ 0 → τ'.get 2 = (k + 1 : ℕ) ∧ τ'.get 3 = 1) := by
  have hp := evalStmt_stmtPair (aVar := 1) (bVar := 2) (outVar := 4)
    (by decide) (by decide) h1 h2
  set τ1 := τ.set 4 (Nat.pair a k : ℤ)
  obtain ⟨τ2, hcf, hτ2_4, hpres⟩ := shift_compile_fwd ihf 4 (State.get_set_self _ _ _) hr
  have hτ2_1 : τ2.get 1 = a := by rw [hpres 1 (by decide), State.get_set_ne _ (by decide), h1]
  have hτ2_2 : τ2.get 2 = k := by rw [hpres 2 (by decide), State.get_set_ne _ (by decide), h2]
  have hτ2_3 : τ2.get 3 = 1 := by rw [hpres 3 (by decide), State.get_set_ne _ (by decide), h3]
  by_cases hr0 : r = 0
  · subst hr0
    have hi1 : EvalStmt (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) τ2 (τ2.set 3 0) :=
      EvalStmt.ifTrue (by simp [evalBExp, evalAExp, hτ2_4]) (EvalStmt.assign 3 .zero τ2)
    have hi2 : EvalStmt (.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))
        (τ2.set 3 0) (τ2.set 3 0) :=
      EvalStmt.ifFalse (by simp [evalBExp, evalAExp])
    refine ⟨τ2.set 3 0, EvalStmt.seq hp (EvalStmt.seq hcf (EvalStmt.seq hi1 hi2)),
      by rw [State.get_set_ne _ (by decide), hτ2_1],
      fun _ ↦ ⟨by rw [State.get_set_ne _ (by decide), hτ2_2], by simp⟩,
      fun h ↦ absurd rfl h⟩
  · have hi1 : EvalStmt (.ifThen (.eq (.var 4) .zero) (.assign 3 .zero)) τ2 τ2 :=
      EvalStmt.ifFalse (by simp [evalBExp, evalAExp, hτ2_4, hr0])
    have hi2 : EvalStmt (.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one)))
        τ2 (τ2.set 2 ((k + 1 : ℕ) : ℤ)) :=
      EvalStmt.ifTrue (by simp [evalBExp, evalAExp, hτ2_3])
        (by simpa [evalAExp, hτ2_2] using EvalStmt.assign 2 (.add (.var 2) .one) τ2)
    refine ⟨τ2.set 2 ((k + 1 : ℕ) : ℤ),
      EvalStmt.seq hp (EvalStmt.seq hcf (EvalStmt.seq hi1 hi2)),
      by rw [State.get_set_ne _ (by decide), hτ2_1],
      fun h ↦ absurd h hr0,
      fun _ ↦ ⟨by simp, by rw [State.get_set_ne _ (by decide), hτ2_3]⟩⟩

private theorem rfindBody_bwd {cf : Nat.Partrec.Code} (ihf : CompileSpec cf)
    {a k : ℕ} {τ τ' : State}
    (h1 : τ.get 1 = a) (h2 : τ.get 2 = k) (h3 : τ.get 3 = 1)
    (hstep : EvalStmt (rfindLoopBody (compile cf)) τ τ') :
    ∃ r ∈ cf.eval (Nat.pair a k),
      τ'.get 1 = a ∧
      (r = 0 → τ'.get 2 = k ∧ τ'.get 3 = 0) ∧
      (r ≠ 0 → τ'.get 2 = (k + 1 : ℕ) ∧ τ'.get 3 = 1) := by
  have hp := evalStmt_stmtPair (aVar := 1) (bVar := 2) (outVar := 4)
    (by decide) (by decide) h1 h2
  cases evalStmt_seq_of_eval hp hstep with
  | seq hcf _ =>
    obtain ⟨r, hr, -, -⟩ := shift_compile_bwd ihf 4 (State.get_set_self _ _ _) hcf
    obtain ⟨τ'', hstep'', ht''1, ht''0, ht''ne⟩ := rfindBody_fwd ihf h1 h2 h3 hr
    rw [evalStmt_deterministic hstep hstep'']
    exact ⟨r, hr, ht''1, ht''0, ht''ne⟩

private theorem compile_rfind' {cf : Nat.Partrec.Code} (ihf : CompileSpec cf) :
    CompileSpec (.rfind' cf) := by
  intro σ x hσ
  set a := x.unpair.1
  set m := x.unpair.2
  obtain ⟨σu, hunp, hσu_1, hσu_2⟩ := evalStmt_unpair0123 hσ
  set σf := σu.set 3 1
  have hσf : σf.get 1 = a ∧ σf.get 2 = m := by simp [σf, State.get_set_ne, hσu_1, hσu_2, a, m]
  let loop := Stmt.whileDo (.eq (.var 3) .one) (rfindLoopBody (compile cf))
  let IsMin (k d : ℕ) : Prop :=
    0 ∈ cf.eval (Nat.pair a (d + k)) ∧ ∀ j < d, ∃ r ∈ cf.eval (Nat.pair a (j + k)), r ≠ 0
  have hrfind_iff (y : ℕ) : y ∈ (Nat.Partrec.Code.rfind' cf).eval x ↔
      ∃ d, IsMin m d ∧ d + m = y := by
    simp only [Nat.Partrec.Code.eval, Nat.unpaired, Part.mem_map_iff, IsMin, a, m]
    exact exists_congr fun d ↦ and_congr_left fun _ ↦
      Nat.mem_rfind.trans (by simp [Part.mem_map_iff])
  refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
  · obtain ⟨d, hmin, rfl⟩ := (hrfind_iff y).1 hy
    have hloop_fwd (d' : ℕ) : ∀ (k : ℕ) (τ : State), IsMin k d' →
        τ.get 1 = a → τ.get 2 = k → τ.get 3 = 1 →
        ∃ ρ, EvalStmt loop τ ρ ∧ ρ.get 2 = ((d' + k : ℕ) : ℤ) := by
      induction d' with
      | zero =>
        rintro k τ ⟨hz, _⟩ h1 h2 h3
        obtain ⟨τ', hstep, _, h0, _⟩ := rfindBody_fwd ihf h1 h2 h3 (by simpa using hz)
        exact ⟨τ', EvalStmt.whileTrue (by simp [evalBExp, evalAExp, h3]) hstep
          (EvalStmt.whileFalse (by simp [evalBExp, evalAExp, (h0 rfl).2])),
          by simpa using (h0 rfl).1⟩
      | succ d' ih =>
        rintro k τ ⟨hz, hp⟩ h1 h2 h3
        obtain ⟨r, hr, hr0⟩ := hp 0 (Nat.zero_lt_succ d')
        obtain ⟨τ', hstep, h1', _, hne⟩ := rfindBody_fwd ihf h1 h2 h3 (by simpa using hr)
        obtain ⟨ρ, hρ, hρ2⟩ := ih (k + 1) τ' ⟨Nat.succ_add_eq_add_succ d' k ▸ hz,
          fun j hj ↦ Nat.succ_add_eq_add_succ j k ▸ hp (j + 1) (Nat.succ_lt_succ hj)⟩
          h1' (hne hr0).1 (hne hr0).2
        exact ⟨ρ, EvalStmt.whileTrue (by simp [evalBExp, evalAExp, h3]) hstep hρ,
          Nat.succ_add_eq_add_succ d' k ▸ hρ2⟩
    obtain ⟨ρ, hρ, hρ2⟩ := hloop_fwd d m σf hmin hσf.1 hσf.2 (State.get_set_self _ _ _)
    exact ⟨ρ.set 0 ((d + m : ℕ) : ℤ), EvalStmt.seq hunp (EvalStmt.seq (EvalStmt.assign 3 .one σu)
      (EvalStmt.seq hρ (evalStmt_assign_eq hρ2))), by simp⟩
  · obtain ⟨τ', hlp, hπ0⟩ := evalStmt_seq_out
      (evalStmt_seq_of_eval (EvalStmt.assign 3 .one σu) (evalStmt_seq_of_eval hunp hπ))
    have hloop_bwd {τ ρ : State} (h : EvalStmt loop τ ρ) :
        ∀ k : ℕ, τ.get 1 = a → τ.get 2 = k → τ.get 3 = 1 →
        ∃ d, IsMin k d ∧ ρ.get 2 = ((d + k : ℕ) : ℤ) := by
      refine evalStmt_while_ind h (fun hb _ _ _ h3 ↦ by simp [evalBExp, evalAExp, h3] at hb) ?_
      intro τ τ' ρ _ hstep hrest ih k h1 h2 h3
      obtain ⟨r, hr, h1', h0, hne⟩ := rfindBody_bwd ihf h1 h2 h3 hstep
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ⟨0, ⟨by simpa using hr, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩, by
          simpa [evalStmt_deterministic hrest
            (EvalStmt.whileFalse (by simp [evalBExp, evalAExp, (h0 rfl).2]))] using (h0 rfl).1⟩
      · obtain ⟨d', ⟨hd0, hdprev⟩, hd2⟩ := ih (k + 1) h1' (hne hr0).1 (hne hr0).2
        exact ⟨d' + 1, ⟨Nat.succ_add_eq_add_succ d' k ▸ hd0, fun
          | 0, _ => ⟨r, by simpa using hr, hr0⟩
          | j' + 1, hj => Nat.succ_add_eq_add_succ j' k ▸ hdprev j' (by omega)⟩,
          Nat.succ_add_eq_add_succ d' k ▸ hd2⟩
    obtain ⟨d, hmin, hd2⟩ := hloop_bwd hlp m hσf.1 hσf.2 (State.get_set_self _ _ _)
    exact ⟨d + m, (hrfind_iff _).2 ⟨d, hmin, rfl⟩, hπ0.trans hd2⟩

/-- Correctness of `compile`: on any state `σ` with `σ.get 0 = (x : ℤ)`, `compile c` halts with
`var 0 = y` iff `y ∈ c.eval x`. -/
theorem compile_correct (c : Nat.Partrec.Code) :
    ∀ (σ : State) (x : ℕ), σ.get 0 = x →
      (∀ y : ℕ, y ∈ c.eval x → ∃ π, EvalStmt (compile c) σ π ∧ π.get 0 = y) ∧
      (∀ π, EvalStmt (compile c) σ π → ∃ y ∈ c.eval x, π.get 0 = y) := by
  induction c with
  | zero =>
    intro σ x _
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, pure, PFun.pure, Part.mem_some_iff] at hy
      subst hy
      exact ⟨σ.set 0 0, EvalStmt.assign 0 .zero σ, by simp⟩
    · cases hπ
      exact ⟨0, by simp [Nat.Partrec.Code.eval, pure, PFun.pure], by simp [evalAExp]⟩
  | succ =>
    intro σ x hσ
    refine ⟨fun y hy ↦ ?_, fun π hπ ↦ ?_⟩
    · simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
      subst hy
      refine ⟨σ.set 0 ((x + 1 : ℕ) : ℤ), ?_, by simp⟩
      simpa [compile, evalAExp, hσ] using EvalStmt.assign 0 (.add (.var 0) .one) σ
    · cases hπ
      exact ⟨x + 1, by simp [Nat.Partrec.Code.eval], by simp [evalAExp, hσ]⟩
  | left =>
    exact compile_unpair_proj rfl (fun _ ↦ rfl) fun _ _ h1 _ ↦ h1
  | right =>
    exact compile_unpair_proj rfl (fun _ ↦ rfl) fun _ _ _ h2 ↦ h2
  | pair _ _ ihf ihg => exact compile_pair ihf ihg
  | comp _ _ ihf ihg =>
    intro σ x hσ
    constructor
    · intro y hy
      obtain ⟨z, hz, hyz⟩ := Part.mem_bind_iff.1 hy
      obtain ⟨τ, hτ, hτ0⟩ := (ihg σ x hσ).1 z hz
      obtain ⟨π, hπ, hπ0⟩ := (ihf τ z hτ0).1 y hyz
      exact ⟨π, EvalStmt.seq hτ hπ, hπ0⟩
    · intro π hπ
      cases hπ with
      | seq h1 h2 =>
        obtain ⟨z, hz, hτ0⟩ := (ihg σ x hσ).2 _ h1
        obtain ⟨y, hy, hπ0⟩ := (ihf _ z hτ0).2 π h2
        exact ⟨y, Part.mem_bind_iff.2 ⟨z, hz, hy⟩, hπ0⟩
  | prec _ _ ihf ihg => exact compile_prec ihf ihg
  | rfind' _ ihf => exact compile_rfind' ihf

/-- Halting equivalence for `compile c` on `State.initNat x`. -/
theorem compile_halts_iff (c : Nat.Partrec.Code) (x : ℕ) :
    (∃ π, EvalStmt (compile c) (State.initNat x) π) ↔ (c.eval x).Dom := by
  have h0 : (State.initNat x).get 0 = (x : ℤ) := State.get_set_self _ _ _
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨y, hy, -⟩ := (compile_correct c (State.initNat x) x h0).2 π hπ
    exact Part.dom_iff_mem.2 ⟨y, hy⟩
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨π, hπ, -⟩ := (compile_correct c (State.initNat x) x h0).1 y hy
    exact ⟨π, hπ⟩

/-- Input-output equivalence for `compile c` on `State.initNat x`. -/
theorem compile_eval_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    (∃ π, EvalStmt (compile c) (State.initNat x) π ∧ π.get 0 = y) ↔ y ∈ c.eval x := by
  have h0 : (State.initNat x).get 0 = (x : ℤ) := State.get_set_self _ _ _
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := (compile_correct c (State.initNat x) x h0).2 π hπ
    have hEq : y = y' := by omega
    subst hEq
    exact hy'
  · exact (compile_correct c (State.initNat x) x h0).1 y

private theorem primrec_pairStmt : Primrec₂ pairStmt :=
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 1 (.var 0))) <|
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 2 (.var 1))) <|
  primrec_stmt_seq.comp (primrec_shiftStmt.comp (Primrec.const 2) Primrec.fst) <|
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 (.var 1))) <|
  primrec_stmt_seq.comp (primrec_shiftStmt.comp (Primrec.const 3) Primrec.snd) <|
  Primrec.const (stmtPair 2 3 0)

private theorem primrec_precStmt : Primrec₂ precStmt :=
  primrec_stmt_seq.comp (Primrec.const (stmtUnpair 0 1 2 3)) <|
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 4 (.var 1))) <|
  primrec_stmt_seq.comp (primrec_shiftStmt.comp (Primrec.const 4) Primrec.fst) <|
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 .zero)) <|
  primrec_stmt_seq.comp
    (primrec_stmt_whileDo.comp (Primrec.const (BExp.lt (.var 3) (.var 2)))
      (primrec_stmt_seq.comp (Primrec.const (stmtPair 3 4 5)) <|
       primrec_stmt_seq.comp (Primrec.const (stmtPair 1 5 6)) <|
       primrec_stmt_seq.comp (primrec_shiftStmt.comp (Primrec.const 6) Primrec.snd) <|
       primrec_stmt_seq.comp (Primrec.const (Stmt.assign 4 (.var 6))) <|
       Primrec.const (Stmt.assign 3 (.add (.var 3) .one)))) <|
  Primrec.const (Stmt.assign 0 (.var 4))

private theorem primrec_rfindStmt : Primrec rfindStmt :=
  primrec_stmt_seq.comp (Primrec.const (stmtUnpair 0 1 2 3)) <|
  primrec_stmt_seq.comp (Primrec.const (Stmt.assign 3 .one)) <|
  primrec_stmt_seq.comp
    (primrec_stmt_whileDo.comp (Primrec.const (BExp.eq (.var 3) .one))
      (primrec_stmt_seq.comp (Primrec.const (stmtPair 1 2 4)) <|
       primrec_stmt_seq.comp (primrec_shiftStmt.comp (Primrec.const 4) Primrec.id) <|
       primrec_stmt_seq.comp
         (Primrec.const (Stmt.ifThen (.eq (.var 4) .zero) (.assign 3 .zero))) <|
       Primrec.const (Stmt.ifThen (.eq (.var 3) .one) (.assign 2 (.add (.var 2) .one))))) <|
  Primrec.const (Stmt.assign 0 (.var 2))

/-- Primitive recursiveness of the compiler `compile : Nat.Partrec.Code → Stmt`. -/
theorem primrec_compile : Primrec compile := by
  have hsf : Primrec
      (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Stmt × Stmt ↦
        a.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hsg : Primrec
      (fun a : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Stmt × Stmt ↦
        a.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrec := Nat.Partrec.Code.primrec_recOn
    (c := id) Primrec.id
    (z := fun _ ↦ compile .zero) (Primrec.const _)
    (s := fun _ ↦ compile .succ) (Primrec.const _)
    (l := fun _ ↦ compile .left) (Primrec.const _)
    (r := fun _ ↦ compile .right) (Primrec.const _)
    (pr := fun _ _ _ sf sg ↦ pairStmt sf sg) (primrec_pairStmt.comp hsf hsg)
    (co := fun _ _ _ sf sg ↦ Stmt.seq sg sf) (primrec_stmt_seq.comp hsg hsf)
    (pc := fun _ _ _ sf sg ↦ precStmt sf sg) (primrec_precStmt.comp hsf hsg)
    (rf := fun _ _ sf ↦ rfindStmt sf) (primrec_rfindStmt.comp (Primrec.snd.comp Primrec.snd))
  refine hrec.of_eq fun c ↦ ?_
  dsimp only [id]
  induction c with
  | zero | succ | left | right => rfl
  | pair _ _ ihf ihg => exact congrArg₂ pairStmt ihf ihg
  | comp _ _ ihf ihg => exact congrArg₂ Stmt.seq ihg ihf
  | prec _ _ ihf ihg => exact congrArg₂ precStmt ihf ihg
  | rfind' _ ihf => exact congrArg rfindStmt ihf

/-! ### Padding and infinitely many IMP quines -/

private def padStmt : ℕ → Stmt → Stmt
  | 0, s => s
  | k + 1, s => .seq (padStmt k s) Stmt.noop

private theorem evalStmt_padStmt_iff (k : ℕ) (s : Stmt) (σ π : State) :
    EvalStmt (padStmt k s) σ π ↔ EvalStmt s σ π := by
  induction k generalizing π with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | seq h1 h2 =>
        have hEq := evalStmt_deterministic h2 (evalStmt_noop _)
        subst hEq
        exact (ih _).1 h1
    · intro h
      exact EvalStmt.seq ((ih π).2 h) (evalStmt_noop π)

private theorem le_encode_padStmt (k : ℕ) (s : Stmt) : k ≤ encode (padStmt k s) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hgt : encode (padStmt k s) < encode (padStmt (k + 1) s) := by
      change encodeStmt (padStmt k s) <
        4 * Nat.pair (encodeStmt (padStmt k s)) (encodeStmt Stmt.noop) + 1
      have hle : encodeStmt (padStmt k s) ≤
          Nat.pair (encodeStmt (padStmt k s)) (encodeStmt Stmt.noop) :=
        Nat.left_le_pair _ _
      omega
    omega

private theorem primrec_padStmt : Primrec₂ padStmt := by
  have hstep : Primrec₂ (fun (_ : Stmt) (p : ℕ × Stmt) ↦ Stmt.seq p.2 Stmt.noop) :=
    primrec_stmt_seq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const Stmt.noop)
  exact ((Primrec.nat_rec Primrec.id hstep).comp Primrec.snd Primrec.fst).of_eq fun ⟨k, s⟩ ↦ by
    induction k with
    | zero => rfl
    | succ _ ih => exact congrArg (fun t ↦ Stmt.seq t Stmt.noop) ih

/-- An `IMP` program `q` is a **quine** if on every input state `σ` it terminates and outputs
its own Gödel encoding `encode q` in variable `0`. -/
@[expose]
def IsQuine (q : Stmt) : Prop :=
  ∀ σ : State, ∃ π : State, EvalStmt q σ π ∧ π.get 0 = encode q

/-- **Existence of arbitrarily large `IMP` quines**: via Kleene's
recursion theorem (`Nat.Partrec.Code.fixed_point`) and no-op padding, there exist quines with
arbitrarily large Gödel number `encode q ≥ m`. -/
theorem exists_quine_ge (m : ℕ) : ∃ q : Stmt, IsQuine q ∧ m ≤ encode q := by
  let wrap : Nat.Partrec.Code → Stmt := fun c ↦ padStmt m (.seq (.assign 0 .zero) (compile c))
  have hwrap : Primrec wrap :=
    primrec_padStmt.comp (Primrec.const m)
      (primrec_stmt_seq.comp (Primrec.const (Stmt.assign 0 .zero)) primrec_compile)
  let F : Nat.Partrec.Code → Nat.Partrec.Code := fun c ↦ Nat.Partrec.Code.const (encode (wrap c))
  have hF : Computable F :=
    (Nat.Partrec.Code.primrec_const.comp (Primrec.encode.comp hwrap)).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point hF
  refine ⟨wrap c, ?_, le_encode_padStmt m _⟩
  intro σ
  have h0 : (σ.set 0 0).get 0 = ((0 : ℕ) : ℤ) := State.get_set_self σ 0 0
  have hmem : encode (wrap c) ∈ c.eval 0 := by
    rw [← hc]
    simp [F, Nat.Partrec.Code.eval_const]
  obtain ⟨π, hπ, hπ0⟩ := (compile_correct c (σ.set 0 0) 0 h0).1 (encode (wrap c)) hmem
  refine ⟨π, (evalStmt_padStmt_iff m _ σ π).2 (EvalStmt.seq (EvalStmt.assign 0 .zero σ) hπ), hπ0⟩

end Cslib.Languages.Imp
