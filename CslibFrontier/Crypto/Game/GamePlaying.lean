/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Unified game-playing bridge

This module unifies the library's four core game-hopping engines behind the `Adv[G₀, G₁]` /
`Pr[e]` / `$ᵗ α` / `do`-block surface with nonnegative-real (`ℝ≥0`) and real (`ℝ`) bounds and zero
`ENNReal` leakage, ready to discharge steps inside `game_trans` and `calc` chains:

1. **Fundamental Lemma of Game-Playing** (bridging `CslibFrontier.Crypto.Game.UntilBad`,
   [BonehShoup2023], Theorem 4.7): `advantage_runWith_bind_le_bad`,
   `advantage_runWith_bind_le_bad_right`, `advantage_runState_bind_le_bad`,
   `advantage_runState'_le_bad`, and `advantage_run_bind_le_of_stateless_prob`.
2. **PRP/PRF Switching Lemma** (bridging `CslibFrontier.Crypto.Primitives.PRP.Finite` and
   `CslibFrontier.Crypto.Primitives.PRP.StrongSwitching`, [BonehShoup2023], Theorems 4.4 and 4.6):
   `advantage_prp_prf_switching`, `advantage_prp_to_prf_le`, `advantage_prf_to_prp_le`, and
   `advantage_strongPRP_forgetful_switching`.
3. **Lazy Random-Oracle Resampling and Adaptive Programming** (bridging
   `CslibFrontier.Crypto.Game.CloseTo.RandomOracle`, [BonehShoup2023], Sections 19.6.1 and
   20.3.5): `advantage_ro_resample_of_hit_le`, `advantage_memoize_cons_le`, and
   `advantage_ro_programming_le`.
4. **Hybrid Telescoping for Programs** (bridging `CslibFrontier.Crypto.Game.Hybrid`,
   [AroraBarak09], Section 9.3): `advantage_hybrid_le_sum_prob`, `advantage_hybrid_le_prob`,
   `advantage_hybrid_average_prob`, and `advantage_coord_hybrid_le_prob`.

All theorems are thin bridges delegating directly to the underlying proved engines without
duplicating their proofs.

## Main results

* `Cslib.Crypto.Game.advantage_runWith_bind_le_bad`,
  `Cslib.Crypto.Game.advantage_runWith_bind_le_bad_right`,
  `Cslib.Crypto.Game.advantage_runState_bind_le_bad`,
  `Cslib.Crypto.Game.advantage_runState'_le_bad`,
  `Cslib.Crypto.Game.advantage_run_bind_le_of_stateless_prob`: Fundamental Lemma of Game-Playing
  in `Adv[...]` / `Pr[...]` / `do`-block form.
* `Cslib.Crypto.Game.advantage_prp_prf_switching`,
  `Cslib.Crypto.Game.advantage_prp_to_prf_le`,
  `Cslib.Crypto.Game.advantage_prf_to_prp_le`,
  `Cslib.Crypto.Game.advantage_strongPRP_forgetful_switching`: `ℝ≥0` PRP/PRF and bidirectional
  switching bounds in `Adv[...]` form.
* `Cslib.Crypto.Game.advantage_ro_resample_of_hit_le`,
  `Cslib.Crypto.Game.advantage_memoize_cons_le`,
  `Cslib.Crypto.Game.advantage_ro_programming_le`: `Adv[...]` / `Pr[...]` random-oracle resampling
  and adaptive programming bounds without `ENNReal` or `CloseTo` plumbing.
* `Cslib.Crypto.Game.advantage_hybrid_le_sum_prob`,
  `Cslib.Crypto.Game.advantage_hybrid_le_prob`,
  `Cslib.Crypto.Game.advantage_hybrid_average_prob`,
  `Cslib.Crypto.Game.advantage_coord_hybrid_le_prob`: `ProbComp Bool` hybrid telescoping and
  uniform-hop averaging lemmas.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorems 4.4, 4.6, 4.7, Sections 19.6.1 and 20.3.5.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Crypto Probability
open scoped NNReal

/-! ### 1. Fundamental Lemma of Game-Playing (`UntilBad`) -/

section UntilBad

variable {Query State α : Type} {spec : Query → Type}

/-- **Fundamental Lemma of Game-Playing** ([BonehShoup2023], Theorem 4.7) in `Adv[...]` / `Pr[...]`
form: two `ProbOracleComp.runWith` executions against handlers identical until `bad` differ in
distinguishing advantage by at most the probability of reaching `bad` under the first handler. -/
theorem advantage_runWith_bind_le_bad
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Adv[(ProbOracleComp.runWith first program s).bind next,
         (ProbOracleComp.runWith second program s).bind next] : ℝ) ≤
      Pr[ProbOracleComp.runWith first program s, {x | bad x.2}] :=
  ProbOracleComp.IdenticalUntilBad.advantage_le h program s next

/-- **Fundamental Lemma of Game-Playing** bounded by the bad-event probability under the second
handler (`h.bad_eq`). -/
theorem advantage_runWith_bind_le_bad_right
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Adv[(ProbOracleComp.runWith first program s).bind next,
         (ProbOracleComp.runWith second program s).bind next] : ℝ) ≤
      Pr[ProbOracleComp.runWith second program s, {x | bad x.2}] := by
  rw [← h.bad_eq program s]
  exact advantage_runWith_bind_le_bad h program s next

/-- **Program-level Fundamental Lemma of Game-Playing** for `ProbOracleComp.runState` with a
Boolean bad-state predicate `bad : State → Bool`: completely eliminates `PMF`, `Set`, and `ENNReal`
from the statement. -/
theorem advantage_runState_bind_le_bad
    {O₁ O₂ : (q : Query) → StateT State ProbComp (spec q)} {bad : State → Bool}
    (h : ProbOracleComp.IdenticalUntilBad
      (fun q st => ProbComp.eval (O₁ q st))
      (fun q st => ProbComp.eval (O₂ q st)) (fun st => bad st = true))
    (program : ProbOracleComp spec α) (s : State) (next : α × State → ProbComp Bool) :
    (Adv[(program.runState O₁).run s >>= next,
         (program.runState O₂).run s >>= next] : ℝ) ≤
      Pr[do let x ← (program.runState O₁).run s; pure (bad x.2)] := by
  have hbad : Pr[do let x ← (program.runState O₁).run s; pure (bad x.2)] =
      Pr[ProbOracleComp.runWith (fun q st => ProbComp.eval (O₁ q st)) program s,
        {x | bad x.2 = true}] := by
    have hbind : (do let x ← (program.runState O₁).run s; pure (bad x.2)) =
        (fun x : α × State => decide (x ∈ {y : α × State | bad y.2 = true})) <$>
          (program.runState O₁).run s := by
      rw [bind_pure_comp]
      congr 1
    rw [hbind, ProbComp.probability_map_decide_mem, ProbOracleComp.eval_runState]
  rw [hbad]
  simpa only [ProbComp.eval_bind, ProbOracleComp.eval_runState] using
    advantage_runWith_bind_le_bad h program s (fun x => ProbComp.eval (next x))

/-- **Output-only program-level Fundamental Lemma of Game-Playing** for `ProbOracleComp.runState'`.
-/
theorem advantage_runState'_le_bad
    {O₁ O₂ : (q : Query) → StateT State ProbComp (spec q)} {bad : State → Bool}
    (h : ProbOracleComp.IdenticalUntilBad
      (fun q st => ProbComp.eval (O₁ q st))
      (fun q st => ProbComp.eval (O₂ q st)) (fun st => bad st = true))
    (program : ProbOracleComp spec Bool) (s : State) :
    (Adv[program.runState' O₁ s, program.runState' O₂ s] : ℝ) ≤
      Pr[do let x ← (program.runState O₁).run s; pure (bad x.2)] := by
  simpa only [ProbOracleComp.runState', bind_pure_comp] using
    advantage_runState_bind_le_bad h program s (fun x => pure x.1)

/-- **Stateless oracle until-bad bound in `do`-block / `Adv[...]` / `Pr[...]` form**: if `prog`
makes at most `Q` oracle queries, `o₁ τ req = o₂ req` whenever `isBad τ req = false`, and each
query hits `isBad` with probability at most `ε : ℝ≥0` under `τ ← μ`, then swapping `o₁ τ` for `o₂`
costs advantage at most `Q * ε`. -/
theorem advantage_run_bind_le_of_stateless_prob {Query R T α : Type} (μ : ProbComp T)
    (o₁ : T → Query → R) (o₂ : Query → R)
    (isBad : T → Query → Bool) (next : T → α → ProbComp Bool)
    {Q : ℕ} {ε : ℝ≥0}
    {prog : ProbOracleComp (fun _ : Query => R) α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, Pr[do let τ ← μ; pure (isBad τ req)] ≤ ε) :
    Adv[do let τ ← μ; let a ← prog.run fun req => pure (o₁ τ req); next τ a,
        do let τ ← μ; let a ← prog.run fun req => pure (o₂ req); next τ a] ≤
      (Q : ℝ≥0) * ε := by
  have hbadENN : ∀ req,
      (∑' τ, (ProbComp.eval μ) τ * if isBad τ req then (1 : ENNReal) else 0) ≤ (ε : ENNReal) := by
    intro req
    have hsum :
        (∑' τ, (ProbComp.eval μ) τ * if isBad τ req then (1 : ENNReal) else 0) =
          (ProbComp.eval (do let τ ← μ; pure (isBad τ req))) true := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
        eq_comm (a := true)]
    rw [hsum]
    ennreal_to_real
    exact hbad req
  have h := run_bind_le_of_stateless (ProbComp.eval μ) o₁ o₂ isBad
    (fun τ a => ProbComp.eval (next τ a)) hq hagree hbadENN true
  have hne : (Q : ENNReal) * (ε : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q) ENNReal.coe_ne_top
  have hadv := advantage_le_of_apply_le hne h.1 h.2
  ennreal_to_real at hadv
  have heval :
      ProbComp.eval (do let τ ← μ; let a ← prog.run fun req => pure (o₁ τ req); next τ a) =
        (ProbComp.eval μ).bind fun τ =>
          (ProbComp.eval (prog.run fun req => pure (o₁ τ req))).bind fun a =>
            ProbComp.eval (next τ a) := by
    simp only [ProbComp.eval_bind]
  have heval₂ :
      ProbComp.eval (do let τ ← μ; let a ← prog.run fun req => pure (o₂ req); next τ a) =
        (ProbComp.eval μ).bind fun τ =>
          (ProbComp.eval (prog.run fun req => pure (o₂ req))).bind fun a =>
            ProbComp.eval (next τ a) := by
    simp only [ProbComp.eval_bind]
  rw [heval, heval₂]
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hadv)

end UntilBad

/-! ### 2. PRP/PRF Switching Lemma (`PRP.Finite`, `PRP.StrongSwitching`) -/

section Switching

variable {Key D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- **Ideal-experiment PRP/PRF switching lemma** ([BonehShoup2023], Theorem 4.6) in `ℝ≥0`
`Adv[...]` form. -/
theorem advantage_prp_prf_switching {A : PRF.Adversary D D} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Adv[PRP.idealExperiment A, PRF.idealExperiment A] ≤ (Q.choose 2 : ℝ≥0) / Fintype.card D := by
  exact NNReal.coe_le_coe.mp <| by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      PRP.advantage_idealExperiment_prfIdealExperiment_le hQ

/-- **PRP implies PRF** ([BonehShoup2023], Theorem 4.4) in `ℝ≥0` `Adv[...]` form, ready for
`game_trans`. -/
theorem advantage_prp_to_prf_le [Fintype Key] [Nonempty Key] (E : Key → Equiv.Perm D)
    {A : PRF.Adversary D D} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Adv[PRF.realExperiment (fun k => ⇑(E k)) A, PRF.idealExperiment A] ≤
      Adv[PRP.realExperiment E A, PRP.idealExperiment A] +
        (Q.choose 2 : ℝ≥0) / Fintype.card D :=
  advantage_triangle_add le_rfl (advantage_prp_prf_switching hQ)

/-- **PRF implies PRP** ([BonehShoup2023], Theorem 4.4, reverse direction) in `ℝ≥0` `Adv[...]`
form. -/
theorem advantage_prf_to_prp_le [Fintype Key] [Nonempty Key] (E : Key → Equiv.Perm D)
    {A : PRF.Adversary D D} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Adv[PRP.realExperiment E A, PRP.idealExperiment A] ≤
      Adv[PRF.realExperiment (fun k => ⇑(E k)) A, PRF.idealExperiment A] +
        (Q.choose 2 : ℝ≥0) / Fintype.card D :=
  advantage_triangle_add le_rfl ((advantage_comm _ _).trans_le (advantage_prp_prf_switching hQ))

/-- **Bidirectional PRP switching lemma against the forgetful lazy sampler** ([BonehShoup2023],
Section 4.1.3 and Theorem 4.6) in `ℝ≥0` `Adv[...]` form. -/
theorem advantage_strongPRP_forgetful_switching {A : PRP.StrongAdversary D} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Adv[PRP.strongIdealExperiment A,
        (ProbOracleComp.runWith RandomPermutation.forgetfulAnswer A []).map Prod.fst] ≤
      (Q.choose 2 : ℝ≥0) / Fintype.card D := by
  exact NNReal.coe_le_coe.mp <| by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      PRP.advantage_strongIdealExperiment_forgetful_le hQ

end Switching

/-! ### 3. Lazy-RO Resampling and Adaptive Programming (`CloseTo.RandomOracle`) -/

section RandomOracleBridge

/-- **Hidden-set random-oracle resampling bound** in `ℝ≥0` `Adv[...]` / `Pr[...]` form: if a random
initial cache `base₁ a` (`a ← μ`) agrees with `base₂` off a hidden set `S a` whose per-query
hitting probability is at most `ε : ℝ≥0`, then any `qMax`-query program followed by `next` shifts
advantage by at most `qMax * ε`. -/
theorem advantage_ro_resample_of_hit_le {Query Value α β : Type} [DecidableEq Query]
    (distribution : Query → PMF Value) (μ : PMF β)
    (base₁ : β → RandomOracle.Cache (fun _ : Query => Value))
    (base₂ : RandomOracle.Cache (fun _ : Query => Value))
    (S : β → Set Query) (ε : ℝ≥0)
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ ε)
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) α)
    (hq : program.IsQueryBounded qMax) (next : α → Game) :
    Adv[μ.bind fun a =>
          ((ProbOracleComp.runWith (RandomOracle.answer distribution) program
            (base₁ a)).map Prod.fst).bind next,
        ((ProbOracleComp.runWith (RandomOracle.answer distribution) program
          base₂).map Prod.fst).bind next] ≤
      (qMax : ℝ≥0) * ε := by
  have hhitENN : ∀ q, μ.toOuterMeasure {a | q ∈ S a} ≤ (ε : ENNReal) := by
    intro q
    ennreal_to_real
    exact hhit q
  have hclose := RandomOracle.closeTo_runWith_answer_of_hit_le distribution μ base₁ base₂ S
    (ε : ENNReal) hagree hhitENN program hq
  have hcast : ((qMax : ENNReal) * (ε : ENNReal)) = (((qMax : ℝ≥0) * ε : ℝ≥0) : ENNReal) := by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [hcast] at hclose
  simpa only [PMF.bind_bind] using advantage_bind_le_of_closeTo hclose next

/-- **Single-entry lazy-RO programming bound** in `Adv[...]` / `Pr[...]` form: prepending
`(target, value)` to a memoized list cache shifts advantage by at most the probability that the
unmodified run queries `target`. -/
theorem advantage_memoize_cons_le {Query Value α : Type} [DecidableEq Query]
    (distribution : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α)
    (cache : List (Query × Value)) (next : α → Game) :
    (Adv[(((OracleComp.interpret (memoize distribution) program).run
            ((target, value) :: cache)).map Prod.fst).bind next,
          (((OracleComp.interpret (memoize distribution) program).run cache).map
            Prod.fst).bind next] : ℝ) ≤
      Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize distribution))
          program).run (cache, []),
        {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] := by
  have hcoe := coe_advantage_bind_le_of_closeTo
    (RandomOracle.closeTo_run_interpret_memoize_cons distribution target value program cache) next
  ennreal_to_real using hcoe

/-- **Adaptive min-entropy RO programming bound** ([BonehShoup2023], Sections 19.6.1 and 20.3.5) in
`ℝ≥0` `Adv[...]` / `Pr[...]` form with zero `ENNReal` leakage. -/
theorem advantage_ro_programming_le {Req Query Digest Log α : Type}
    {Reply : Req → Type} {Coins : Req → Type} [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, Pr[(samplePre req).map (point req), {q}] ≤ δ)
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Adv[(ProbOracleComp.runWith
          (RandomOracle.lazyProgramHandler dist active inactive samplePre point finish)
            program (cache, log)).bind next,
        (ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler dist active inactive samplePre point finish)
            program (cache, log)).bind next] ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ := by
  have hminEntENN : ∀ req, active req = true → ∀ q,
      ((samplePre req).map (point req)) q ≤ (δ : ENNReal) := by
    intro req hact q
    have hq := hminEnt req hact q
    rw [PMF.toOuterMeasure_apply_singleton] at hq
    ennreal_to_real
    exact hq
  exact RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    dist active inactive samplePre point finish hminEntENN hqS hqH cache log next

end RandomOracleBridge

/-! ### 4. Hybrid Telescoping for Programs (`Game.Hybrid`) -/

section HybridBridge

/-- **Program-level hybrid triangle inequality**: endpoint advantage is at most the sum of adjacent
hop advantages across `games : ℕ → ProbComp Bool`. -/
theorem advantage_hybrid_le_sum_prob (games : ℕ → ProbComp Bool) (hops : ℕ) :
    Adv[games 0, games hops] ≤ ∑ i ∈ Finset.range hops, Adv[games i, games (i + 1)] :=
  advantage_hybrid_le_sum (fun i => ProbComp.eval (games i)) hops

/-- **Program-level uniform hybrid bound**: `hops` adjacent hops each bounded by `ε` give total
advantage at most `hops * ε`. -/
theorem advantage_hybrid_le_prob (games : ℕ → ProbComp Bool) (hops : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < hops, Adv[games i, games (i + 1)] ≤ ε) :
    Adv[games 0, games hops] ≤ hops * ε :=
  advantage_hybrid_le (fun i => ProbComp.eval (games i)) hops ε hstep

/-- **Program-level padded random-hop averaging** ([AroraBarak09], Section 9.3) using `$ᵗ Fin
capacity` and `do`-blocks. -/
theorem advantage_hybrid_average_prob (games : ℕ → ProbComp Bool) (hops capacity : ℕ)
    [NeZero capacity] (hle : hops ≤ capacity) :
    Adv[games 0, games hops] = capacity *
      Adv[do let i ← $ᵗ Fin capacity; if i.val < hops then games i.val else pure false,
          do let i ← $ᵗ Fin capacity; if i.val < hops then games (i.val + 1) else pure false] := by
  have h := advantage_hybrid_average (fun i => ProbComp.eval (games i)) hops capacity hle
  have heval (g : ℕ → ProbComp Bool) :
      ProbComp.eval (do let i ← $ᵗ Fin capacity; if i.val < hops then g i.val else pure false) =
        (PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then ProbComp.eval (g i.val) else PMF.pure false) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    congr 1
    funext i
    split_ifs <;> simp
  change Game.advantage (ProbComp.eval (games 0)) (ProbComp.eval (games hops)) =
    capacity * Game.advantage _ _
  rw [heval games, heval (fun k => games (k + 1))]
  exact h

/-- **Program-level coordinate-wise hybrid telescope**: switching `d₁` to `d₂` across `m`
coordinates of `run : (Fin m → ProbComp R) → ProbComp Bool` costs advantage at most `m * ε` when
each coordinate factors through a residual `g : R → ProbComp Bool`. -/
theorem advantage_coord_hybrid_le_prob {R : Type} {m : ℕ}
    (run : (Fin m → ProbComp R) → ProbComp Bool) (d₁ d₂ : ProbComp R) (ε : ℝ≥0)
    (hpresample : ∀ (j₀ : Fin m) (ds : Fin m → ProbComp R),
      ∃ g : R → ProbComp Bool, ∀ d : ProbComp R,
        ProbComp.eval (run (Function.update ds j₀ d)) = ProbComp.eval (d >>= g))
    (hstep : ∀ g : R → ProbComp Bool, Adv[d₁ >>= g, d₂ >>= g] ≤ ε) :
    Adv[run (fun _ => d₁), run (fun _ => d₂)] ≤ m * ε := by
  let games (k : ℕ) : ProbComp Bool := run (hybridFamily (fun _ => d₁) (fun _ => d₂) k)
  have h := advantage_hybrid_le_prob games m ε fun k hk => by
    let j₀ : Fin m := ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hpresample j₀ (hybridFamily (fun _ => d₁) (fun _ => d₂) j₀.val)
    have hL : ProbComp.eval (games k) = ProbComp.eval (d₁ >>= g) := by
      have h1 := hg d₁
      rwa [update_hybridFamily_real (fun _ => d₁) (fun _ => d₂) j₀] at h1
    have hR : ProbComp.eval (games (k + 1)) = ProbComp.eval (d₂ >>= g) := by
      have h2 := hg d₂
      rwa [update_hybridFamily_ideal (fun _ => d₁) (fun _ => d₂) j₀] at h2
    change Game.advantage (ProbComp.eval (games k)) (ProbComp.eval (games (k + 1))) ≤ ε
    rw [hL, hR]
    exact hstep g
  simpa only [games, hybridFamily_zero, hybridFamily_self] using h

end HybridBridge

end Cslib.Crypto.Game
