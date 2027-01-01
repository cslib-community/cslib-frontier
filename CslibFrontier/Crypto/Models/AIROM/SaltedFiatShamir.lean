/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Fiat-Shamir Soundness in `BF-ROM` and `AI-ROM`

This module formalizes adaptive soundness of the salted random-oracle Fiat-Shamir transform
`H(a, stmt, com) -> ch` for Sigma protocols with bounded bad challenges per `(stmt, com)` pair
(generalizing 2-special soundness, where `m = 1`) in the bit-fixing (`BF-ROM`) and auxiliary-input
(`AI-ROM`) random oracle models, reusing the presampling engine of
`CslibFrontier.Crypto.Models.AIROM.Core`.

In the salted Fiat-Shamir soundness experiment `saltedFSSoundExp`, a uniformly random public salt
`a <- K` is drawn, the online adversary outputs a triple `(stmt, com, resp)` (choosing the false
statement `stmt notin L` adaptively), and the verifier checks `stmt notin L` and
`verify stmt com (H (a, stmt, com)) resp = true`. We also construct a zero-query preprocessing
attack against the unsalted transform (`K = Unit`) and a concrete separation witness for a
complete 2-special-sound Sigma protocol.

## Main definitions

* `Cslib.Crypto.AIROM.BoundedBadChallenges`: for every `stmt notin L` and `com`, at most `m`
  challenges admit an accepting response (for `m = 1`, unique bad challenge / 2-special soundness).
* `Cslib.Crypto.AIROM.saltedFSCheck`, `Cslib.Crypto.AIROM.saltedFSSoundExp`,
  `Cslib.Crypto.AIROM.saltedFSSoundGame`: the adaptive salted Fiat-Shamir soundness check,
  experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.unsaltedFSAdversary`: zero-query preprocessing adversary storing a valid
  cheating proof `(stmt, com, resp)` for the unsalted (`K = Unit`) Fiat-Shamir transform.
* `Cslib.Crypto.AIROM.sepSigmaProtocol`: concrete complete 2-special-sound Sigma protocol on
  `Stmt = Bool`, `Com = Fin 32`, `Ch = Fin 16`, `Resp = Unit` witnessing the salted vs. unsalted
  separation.

## Main results

* `Cslib.Crypto.AIROM.boundedBadChallenges_one_of_unique`,
  `Cslib.Crypto.AIROM.boundedBadChallenges_one_of_specialSoundness`: bridge from unique bad
  challenges and `Cslib.Crypto.Protocols.SigmaProtocol.SpecialSoundness` to
  `BoundedBadChallenges ... 1`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedFSSoundExp`: the experiment adds one oracle query.
* `Cslib.Crypto.AIROM.bfrom_saltedFS_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedFS_twoSpecialSound_le`: sharp concrete `(P, T)`-`BF-ROM`
  adaptive soundness bounds `P / |K| + (T + 1) * m / |Ch|` and `P / |K| + (T + 1) / |Ch|`.
* `Cslib.Crypto.AIROM.airom_saltedFS_le`, `Cslib.Crypto.AIROM.airom_saltedFS_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedFS_twoSpecialSound_le_two`: concrete `(S, T)`-`AI-ROM` lifts
  via bit-fixing presampling (holding for all real `slack`).
* `Cslib.Crypto.AIROM.negligible_airom_saltedFS`: asymptotic `Negligible` soundness for
  polynomially bounded `(S, T)` whenever eventually `2 ^ n <= |K n|` and
  `2 ^ n * m n <= |Ch n|`.
* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedFSAdversary`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedFSAdversary_eq`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedFSAdversary_ge`: exact success probability and
  `1 - (1 - 1 / |Ch|) ^ |Com|` lower bound for the zero-query unsalted adversary.
* `Cslib.Crypto.AIROM.sepSigmaProtocol_complete`,
  `Cslib.Crypto.AIROM.sepSigmaProtocol_specialSound`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_fs_separation`: concrete separation witness
  (`>= 3 / 4` unsalted vs. `< 1 / 4` with `K = BitString 10`, `S = 6`, `T = 0`).

## Implementation notes

The `BF-ROM` bound is proved directly at the `cylinderAcc` level by induction on the query tree
(private lemma `cylinderAcc_saltedFSCheck_le`), tracking the invariant `NoBadHit` that no
queried salt-`a` false-statement coordinate has landed on an accepting challenge; salts carrying
a fixed oracle coordinate are charged `P / |K|`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open scoped NNReal ENNReal Probability

/-! ### Bounded Bad Challenges and Special-Soundness Bridge -/

/-- A verifier `verify` for language `L` has at most `m` bad challenges per commitment when, for
every false statement `stmt notin L` and commitment `com`, every finite set of challenges admitting
an accepting response has cardinality at most `m`. For `m = 1`, this is the unique-bad-challenge
property implied by 2-special soundness. -/
@[expose] public def BoundedBadChallenges {Stmt Com Ch Resp : Type}
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) (m : ℕ) : Prop :=
  ∀ stmt, stmt ∉ L → ∀ com : Com, ∀ s : Finset Ch,
    (∀ ch ∈ s, ∃ resp : Resp, verify stmt com ch resp = true) → s.card ≤ m

/-- Construct `BoundedBadChallenges verify L 1` from the unique-bad-challenge property on false
statements. -/
public theorem boundedBadChallenges_one_of_unique {Stmt Com Ch Resp : Type}
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt}
    (huniq : ∀ stmt, stmt ∉ L → ∀ com c₁ z₁ c₂ z₂,
      verify stmt com c₁ z₁ = true → verify stmt com c₂ z₂ = true → c₁ = c₂) :
    BoundedBadChallenges verify L 1 := by
  intro stmt hstmt com s hs
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
  obtain ⟨z₁, hz₁⟩ := hs c₁ hc₁
  obtain ⟨z₂, hz₂⟩ := hs c₂ hc₂
  exact huniq stmt hstmt com c₁ z₁ c₂ z₂ hz₁ hz₂

/-- Every 2-special-sound `SigmaProtocol` satisfies `BoundedBadChallenges P.verify L 1` for its
witness language `L = {stmt | exists w, R w stmt}`. -/
public theorem boundedBadChallenges_one_of_specialSoundness {X W Stmt Com Ch Resp : Type}
    {P : SigmaProtocol X Stmt Com Ch Resp} {R : W → Stmt → Prop}
    {extract : Stmt → Com → Ch → Resp → Ch → Resp → W}
    (hsound : P.SpecialSoundness R extract) :
    BoundedBadChallenges P.verify {stmt | ∃ w, R w stmt} 1 :=
  boundedBadChallenges_one_of_unique fun _ hstmt _ _ _ _ _ h1 h2 =>
    by_contra fun hne => hstmt (hsound.exists_witness hne h1 h2)

/-! ### Salted Fiat-Shamir Soundness Experiment -/

/-- Salted Fiat-Shamir soundness check for salt `a`: run `p` to obtain `(stmt, com, resp)`, query
`H (a, stmt, com)` for the challenge `ch`, and accept iff `stmt notin L` and
`verify stmt com ch resp = true`. -/
@[expose] public noncomputable def saltedFSCheck {K Stmt Com Ch Resp : Type}
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) (a : K)
    (p : ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)) :
    ProbOracleComp (fun _ : K × Stmt × Com => Ch) Bool := do
  let (stmt, com, resp) ← p
  let ch ← ProbOracleComp.query (a, stmt, com)
  return open scoped Classical in decide (stmt ∉ L) && verify stmt com ch resp

/-- Adaptive salted Fiat-Shamir soundness experiment: sample a uniform salt `a <- K`, run `B a` to
obtain `(stmt, com, resp)`, and check `saltedFSCheck`. -/
@[expose] public noncomputable def saltedFSSoundExp {K Stmt Com Ch Resp : Type}
    [Fintype K] [Nonempty K]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt)
    (B : K → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)) :
    ProbOracleComp (fun _ : K × Stmt × Com => Ch) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  saltedFSCheck verify L a (B a)

/-- The `AI-ROM` adaptive salted Fiat-Shamir soundness game. -/
@[expose] public noncomputable def saltedFSSoundGame {K Stmt Com Ch Resp : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] {S : ℕ}
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt)
    (A : AIROMAdversary (K × Stmt × Com) Ch S K (Stmt × Com × Resp)) : Game :=
  airomGame (saltedFSSoundExp verify L) A

/-- `saltedFSSoundExp` turns a `T`-query adversary into a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedFSSoundExp {K Stmt Com Ch Resp : Type}
    [Fintype K] [Nonempty K]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) {T : ℕ}
    {B : K → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedFSSoundExp verify L B).IsQueryBounded (T + 1) := by
  unfold saltedFSSoundExp saltedFSCheck
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (hB a).bind fun ⟨stmt, com, _⟩ =>
      (IsQueryBounded.query (a, stmt, com)).bind fun _ => .pure _ 0).mono (by omega)

/-! ### `BF-ROM` Adaptive Soundness Bound -/

section BFROM

variable {K Stmt Com Ch Resp : Type}

private theorem saltedFSCheck_bind {α : Type}
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) (a : K)
    (p : ProbOracleComp (fun _ : K × Stmt × Com => Ch) α)
    (cont : α → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)) :
    saltedFSCheck verify L a (p >>= cont) = p >>= fun b => saltedFSCheck verify L a (cont b) := by
  simp [saltedFSCheck, bind_assoc]

/-- No queried salt-`a` false-statement point in the cylinder `(J, z)` has an accepting response. -/
private def NoBadHit (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) (a : K)
    (J : Finset (K × Stmt × Com)) (z : K × Stmt × Com → Ch) : Prop :=
  ∀ u ∈ J, u.1 = a → u.2.1 ∉ L → ∀ resp : Resp, verify u.2.1 u.2.2 (z u) resp = false

private theorem noBadHit_insert [DecidableEq K] [DecidableEq Stmt] [DecidableEq Com]
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt} {a : K}
    {J : Finset (K × Stmt × Com)} {z : K × Stmt × Com → Ch}
    (hz : NoBadHit verify L a J z) {q : K × Stmt × Com} (hqJ : q ∉ J) {r : Ch}
    (hr : q.1 = a → q.2.1 ∉ L → ∀ resp : Resp, verify q.2.1 q.2.2 r resp = false) :
    NoBadHit verify L a (insert q J) (Function.update z q r) := by
  intro u hu hua huL resp
  rcases Finset.mem_insert.mp hu with rfl | huJ
  · simpa using hr hua huL resp
  · have hne : u ≠ q := fun h => hqJ (h ▸ huJ)
    simpa [Function.update_of_ne hne] using hz u huJ hua huL resp

private theorem cylinderAcc_query_noBadHit_le
    [Fintype K] [DecidableEq K] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt} {m P k : ℕ}
    (hbad : BoundedBadChallenges verify L m)
    (O : BitFixingOracle (K × Stmt × Com) Ch P) {a : K}
    {J : Finset (K × Stmt × Com)} (hJI : Disjoint J O.fixed)
    {z : K × Stmt × Com → Ch} (hz : NoBadHit verify L a J z)
    {q : K × Stmt × Com} (hqI : q ∉ O.fixed)
    (f : Ch → ProbOracleComp (fun _ : K × Stmt × Com => Ch) Bool)
    (ih : ∀ r, ∀ J' : Finset (K × Stmt × Com), Disjoint J' O.fixed →
      ∀ z', NoBadHit verify L a J' z' → q ∈ J' → z' q = r →
        cylinderAcc O.toPMF J' z' (f r) ≤
          ((k : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      (((k + 1 : ℕ) : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J.card + 1) := by
  classical
  have hC : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos (α := Ch)
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (ih (z q) J hJI z hz hqJ rfl).trans
      (div_le_div_of_nonneg_right (by cast_nlinarith) (by positivity))
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  let Bad : Finset Ch :=
    if q.1 = a ∧ q.2.1 ∉ L then
      Finset.univ.filter fun ch : Ch => ∃ resp : Resp, verify q.2.1 q.2.2 ch resp = true
    else ∅
  have hBad : (Bad.card : ℝ) ≤ (m : ℝ) := by
    by_cases hq : q.1 = a ∧ q.2.1 ∉ L
    · have hc : Bad.card ≤ m := by
        simp only [Bad, ite_eq_left hq]
        exact hbad q.2.1 hq.2 q.2.2 _ fun ch hch => (Finset.mem_filter.mp hch).2
      exact_mod_cast hc
    · simp [Bad, hq]
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (r : Ch) : cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r) ≤
      (if r ∈ Bad then 1 / (Fintype.card Ch : ℝ) ^ (J.card + 1) else 0) +
        ((k : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J.card + 1 + 1) := by
    by_cases hr : r ∈ Bad
    · have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q r) (f r)
      rw [O.toPMF_cylinder_toReal hJI', hcard] at h
      exact (ite_eq_left hr).symm ▸ le_add_of_le_of_nonneg h (by positivity)
    · rw [ite_eq_right hr, zero_add]
      have hnb : NoBadHit verify L a (insert q J) (Function.update z q r) :=
        noBadHit_insert hz hqJ fun ha hL resp => by
          by_contra hne
          have ht : verify q.2.1 q.2.2 r resp = true := Bool.eq_true_of_not_eq_false hne
          exact hr (by
            dsimp only [Bad]
            rw [ite_eq_left ⟨ha, hL⟩]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, resp, ht⟩)
      simpa only [hcard] using ih r (insert q J) hJI' _ hnb
        (Finset.mem_insert_self _ _) (Function.update_self _ _ _)
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    show (Bad.card : ℝ) * (1 / (Fintype.card Ch : ℝ) ^ (J.card + 1)) +
      (Fintype.card Ch : ℝ) * (((k : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J.card + 1 + 1)) =
      ((Bad.card : ℝ) + (k : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J.card + 1) by
        rw [pow_succ _ (J.card + 1)]
        field_simp]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  cast_linarith

private theorem cylinderAcc_saltedFSCheck_le
    [Fintype K] [DecidableEq K] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt} {m P k : ℕ}
    (hbad : BoundedBadChallenges verify L m)
    (O : BitFixingOracle (K × Stmt × Com) Ch P) {a : K}
    (hfa : ∀ u ∈ O.fixed, u.1 ≠ a)
    {p : ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)}
    (hp : p.IsQueryBounded k) :
    ∀ J : Finset (K × Stmt × Com), Disjoint J O.fixed →
      ∀ z : K × Stmt × Com → Ch, NoBadHit verify L a J z →
        cylinderAcc O.toPMF J z (saltedFSCheck verify L a p) ≤
          (((k + 1 : ℕ) : ℝ) * (m : ℝ)) / (Fintype.card Ch : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure res n =>
    rcases res with ⟨stmt, com, resp⟩
    intro J hJI z hz
    have hrew : saltedFSCheck verify L a (pure (stmt, com, resp)) =
        OracleComp.query (Sum.inr (a, stmt, com)) >>= fun ch =>
          pure (open scoped Classical in decide (stmt ∉ L) && verify stmt com ch resp) := by
      simp [saltedFSCheck, ProbOracleComp.query]
    rw [hrew]
    refine (cylinderAcc_query_noBadHit_le (k := 0) hbad O hJI hz (fun h => hfa _ h rfl) _
      fun ch J' _ z' hz' hmem hzq => by
        by_cases hL : stmt ∈ L
        · simp [hL, cylinderAcc_pure_false]
        · have hf : verify stmt com ch resp = false := by
            simpa only [hzq] using hz' (a, stmt, com) hmem rfl hL resp
          simp [hL, hf, cylinderAcc_pure_false]).trans
      (div_le_div_of_nonneg_right (by cast_nlinarith) (by positivity))
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    rw [saltedFSCheck_bind]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        rw [cylinderAcc_query_inr_fixed O.toPMF J z hs hqI]
        exact (ih _ J hJI z hz).trans
          (div_le_div_of_nonneg_right (by cast_nlinarith) (by positivity))
      · exact cylinderAcc_query_noBadHit_le hbad O hJI hz hqI _
          fun r J' hJ' z' hz' _ _ => ih r J' hJ' z' hz'

private theorem bfrom_saltedFS_eq_avg
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] {P : ℕ}
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt)
    (O : BitFixingOracle (K × Stmt × Com) Ch P)
    (B : K → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp)) :
    (Game.succProbability (bfromGame O (saltedFSSoundExp verify L) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ *
        ∑ a : K, Pr[evalAgainstOracle O.toPMF (saltedFSCheck verify L a (B a))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × Stmt × Com → Ch) :
      Pr[(saltedFSSoundExp verify L B).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ *
          ∑ a : K, Pr[(saltedFSCheck verify L a (B a)).run fun x => pure (H x)] := by
    unfold saltedFSSoundExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring

/-- **BF-ROM Adaptive Salted Fiat-Shamir Soundness Bound.** Against any `P`-bit-fixing oracle `O`
on `K x Stmt x Com -> Ch`, every `T`-query online adversary given a uniform salt `a <- K` forges
an accepting proof for any adaptively chosen false statement `stmt notin L` with probability at
most `P / |K| + (T + 1) * m / |Ch|`. -/
public theorem bfrom_saltedFS_le
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] {m P T : ℕ}
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt}
    (hbad : BoundedBadChallenges verify L m)
    (O : BitFixingOracle (K × Stmt × Com) Ch P)
    (B : K → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedFSSoundExp verify L) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ) := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [bfrom_saltedFS_eq_avg]
  let img : Finset K := O.fixed.image Prod.fst
  calc (Fintype.card K : ℝ)⁻¹ *
        ∑ a : K, Pr[evalAgainstOracle O.toPMF (saltedFSCheck verify L a (B a))]
      ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
          ((if a ∈ img then (1 : ℝ) else 0) +
            ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ)) := by
        gcongr with a
        by_cases ha : a ∈ img
        · rw [ite_eq_left ha]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right ha, zero_add]
          have hfa : ∀ u ∈ O.fixed, u.1 ≠ a := fun u hu h =>
            ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
          have h0 := cylinderAcc_saltedFSCheck_le hbad O hfa (hB a) ∅
            (Finset.disjoint_empty_left _) O.vals (fun u hu => absurd hu (Finset.notMem_empty _))
          simpa only [cylinderAcc_empty, Finset.card_empty, zero_add, pow_one] using h0
    _ = (img.card : ℝ) / (Fintype.card K : ℝ) +
          ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul, inv_mul_eq_div]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

/-- **BF-ROM Salted Fiat-Shamir Soundness for 2-Special-Sound Sigma Protocols.** Specializes
`bfrom_saltedFS_le` to `m = 1` for any `SigmaProtocol` satisfying `SpecialSoundness`. -/
public theorem bfrom_saltedFS_twoSpecialSound_le {X W : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] {P_bf T : ℕ}
    {P : SigmaProtocol X Stmt Com Ch Resp} {R : W → Stmt → Prop}
    {extract : Stmt → Com → Ch → Resp → Ch → Resp → W}
    (hsound : P.SpecialSoundness R extract)
    (O : BitFixingOracle (K × Stmt × Com) Ch P_bf)
    (B : K → ProbOracleComp (fun _ : K × Stmt × Com => Ch) (Stmt × Com × Resp))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability
        (bfromGame O (saltedFSSoundExp P.verify {stmt | ∃ w, R w stmt}) B) : ℝ) ≤
      (P_bf : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  simpa using bfrom_saltedFS_le (boundedBadChallenges_one_of_specialSoundness hsound) O B hB

end BFROM

/-! ### `AI-ROM` Presampling Lifts and Asymptotic Soundness -/

section AIROM

variable {K Stmt Com Ch Resp : Type}
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
  [Fintype Ch] [Nonempty Ch]

/-- **AI-ROM Adaptive Salted Fiat-Shamir Soundness Bound.** For any `P >= 1` and any real `slack`,
every `(S, T)`-`AI-ROM` adversary breaks adaptive salted Fiat-Shamir soundness with probability at
most `exp(log 2 * (S + slack) * (T + 1) / P) * (P / |K| + (T + 1) * m / |Ch|) + 2 ^ (-slack)`. -/
public theorem airom_saltedFS_le {m S T P : ℕ}
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt}
    (hbad : BoundedBadChallenges verify L m)
    (A : AIROMAdversary (K × Stmt × Com) Ch S K (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedFSSoundGame verify L A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · unfold saltedFSSoundGame
    exact airom_to_bfrom_search_of_le (saltedFSSoundExp verify L)
      (fun _ hB => isQueryBounded_saltedFSSoundExp verify L hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedFS_le hbad O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedFSSoundGame verify L A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card K : ℝ) +
          ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ)) := by
      positivity
    linarith

/-- **AI-ROM Adaptive Salted Fiat-Shamir Soundness in the Standard Regime
`(S + slack) * (T + 1) <= P`.** Holds for every real `slack`, giving
`2 * (P / |K| + (T + 1) * m / |Ch|) + 2 ^ (-slack)`. -/
public theorem airom_saltedFS_le_two {m S T P : ℕ}
    {verify : Stmt → Com → Ch → Resp → Bool} {L : Set Stmt}
    (hbad : BoundedBadChallenges verify L m)
    (A : AIROMAdversary (K × Stmt × Com) Ch S K (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedFSSoundGame verify L A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le :
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_saltedFS_le hbad A hA hP slack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (Game.succProbability (saltedFSSoundGame verify L A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ 2 * ((P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card Ch : ℝ)) := by
      positivity
    linarith

/-- **AI-ROM Salted Fiat-Shamir Soundness for 2-Special-Sound Sigma Protocols.** Specializes
`airom_saltedFS_le_two` to `m = 1` for any `SigmaProtocol` satisfying `SpecialSoundness`. -/
public theorem airom_saltedFS_twoSpecialSound_le_two {X W : Type} {S T P_bf : ℕ}
    {P : SigmaProtocol X Stmt Com Ch Resp} {R : W → Stmt → Prop}
    {extract : Stmt → Com → Ch → Resp → Ch → Resp → W}
    (hsound : P.SpecialSoundness R extract)
    (A : AIROMAdversary (K × Stmt × Com) Ch S K (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P_bf : ℝ)) :
    (Game.succProbability
        (saltedFSSoundGame P.verify {stmt | ∃ w, R w stmt} A) : ℝ) ≤
      2 * ((P_bf : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card Ch : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  simpa using airom_saltedFS_le_two (boundedBadChallenges_one_of_specialSoundness hsound)
    A hA hregime

end AIROM

/-- **Asymptotic `AI-ROM` Salted Fiat-Shamir Soundness.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded advice and queries has negligible adaptive soundness error
whenever eventually `2 ^ n <= |K n|` and `2 ^ n * m n <= |Ch n|`. -/
public theorem negligible_airom_saltedFS
    {K Stmt Com Ch Resp : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Stmt n)] [∀ n, DecidableEq (Stmt n)]
    [∀ n, Fintype (Com n)] [∀ n, DecidableEq (Com n)]
    [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)]
    {verify : ∀ n, Stmt n → Com n → Ch n → Resp n → Bool}
    {L : ∀ n, Set (Stmt n)} {m S T : ℕ → ℕ}
    (hbad : ∀ n, BoundedBadChallenges (verify n) (L n) (m n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hcardCh : ∀ᶠ n in Filter.atTop, 2 ^ n * m n ≤ Fintype.card (Ch n))
    (A : ∀ n, AIROMAdversary (K n × Stmt n × Com n) (Ch n) (S n) (K n)
      (Stmt n × Com n × Resp n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedFSSoundGame (verify n) (L n) (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * ((S n + (n + 1)) * (T n + 1) + (T n + 1))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const 1))).add
        (hT.add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedFSSoundGame (verify n) (L n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hcardK, hcardCh] with n hKn hChn
    set P : ℕ := (S n + (n + 1)) * (T n + 1)
    have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      cast_linarith
    have hb := airom_saltedFS_le_two (hbad n) (A n) (hA n) hregime
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hCh' : (2 : ℝ) ^ n * (m n : ℝ) ≤ (Fintype.card (Ch n) : ℝ) := by exact_mod_cast hChn
    have ht1 : (P : ℝ) / (Fintype.card (K n) : ℝ) ≤ (P : ℝ) / (2 : ℝ) ^ n := by gcongr
    have ht2 : ((T n + 1 : ℕ) : ℝ) * (m n : ℝ) / (Fintype.card (Ch n) : ℝ) ≤
        ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ch n)) (by positivity)]
      calc ((T n + 1 : ℕ) : ℝ) * (m n : ℝ) * (2 : ℝ) ^ n
          = ((T n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (m n : ℝ)) := by ring
        _ ≤ ((T n + 1 : ℕ) : ℝ) * (Fintype.card (Ch n) : ℝ) := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hrhs : 2 * ((P : ℝ) / (2 : ℝ) ^ n + ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly, P]
      push_cast
      ring
    linarith
  negligible eventually hle

/-! ### Unsalted Zero-Query Preprocessing Attack and Separation -/

private noncomputable def unsaltedFSEmb {Stmt Com Resp : Type}
    [Fintype Stmt] [Fintype Com] [Fintype Resp] {S : ℕ}
    (hS : Fintype.card (Stmt × Com × Resp) ≤ 2 ^ S) :
    (Stmt × Com × Resp) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedFSWitness {Stmt Com Ch Resp : Type}
    [Nonempty Stmt] [Nonempty Com] [Nonempty Resp]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt)
    (H : Unit × Stmt × Com → Ch) : Stmt × Com × Resp :=
  open scoped Classical in
  if h : ∃ p : Stmt × Com × Resp, p.1 ∉ L ∧ verify p.1 p.2.1 (H ((), p.1, p.2.1)) p.2.2 = true
  then Classical.choose h
  else Classical.arbitrary _

/-- Zero-query preprocessing adversary against the unsalted (`K = Unit`) Fiat-Shamir transform:
when `|Stmt x Com x Resp| <= 2 ^ S`, `preprocess H` stores an accepting false proof
`(stmt, com, resp)` whenever one exists for `H ((), _, _)`, and `online` outputs it without any
oracle query. -/
public noncomputable def unsaltedFSAdversary {Stmt Com Ch Resp : Type}
    [Fintype Stmt] [Nonempty Stmt] [Fintype Com] [Nonempty Com] [Fintype Resp] [Nonempty Resp]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) {S : ℕ}
    (hS : Fintype.card (Stmt × Com × Resp) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Stmt × Com) Ch S Unit (Stmt × Com × Resp) where
  preprocess H := unsaltedFSEmb hS (unsaltedFSWitness verify L H)
  online σ _ := pure (Function.invFun (unsaltedFSEmb hS) σ)

/-- `unsaltedFSAdversary` makes zero online oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFSAdversary {Stmt Com Ch Resp : Type}
    [Fintype Stmt] [Nonempty Stmt] [Fintype Com] [Nonempty Com] [Fintype Resp] [Nonempty Resp]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) {S : ℕ}
    (hS : Fintype.card (Stmt × Com × Resp) ≤ 2 ^ S) :
    (unsaltedFSAdversary (Ch := Ch) verify L hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Exact Unsalted Attack Characterization.** The zero-query `unsaltedFSAdversary` succeeds iff
the unsalted oracle `H ((), _, _)` admits some accepting proof for a false statement. -/
public theorem succProbability_unsaltedFSAdversary_eq {Stmt Com Ch Resp : Type}
    [Fintype Stmt] [Nonempty Stmt] [DecidableEq Stmt]
    [Fintype Com] [Nonempty Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] [Fintype Resp] [Nonempty Resp]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) {S : ℕ}
    (hS : Fintype.card (Stmt × Com × Resp) ≤ 2 ^ S) :
    (Game.succProbability (saltedFSSoundGame (K := Unit) verify L
      (unsaltedFSAdversary verify L hS)) : ℝ) =
      Pr[uniformOracle (Unit × Stmt × Com) Ch,
        {H | ∃ stmt, stmt ∉ L ∧ ∃ com resp, verify stmt com (H ((), stmt, com)) resp = true}] := by
  classical
  let E : Set (Unit × Stmt × Com → Ch) :=
    {H | ∃ stmt, stmt ∉ L ∧ ∃ com resp, verify stmt com (H ((), stmt, com)) resp = true}
  have hrun (H : Unit × Stmt × Com → Ch) :
      Pr[(saltedFSSoundExp verify L ((unsaltedFSAdversary verify L hS).online
        ((unsaltedFSAdversary verify L hS).preprocess H))).run fun x => pure (H x)] =
        if H ∈ E then (1 : ℝ) else 0 := by
    unfold saltedFSSoundExp saltedFSCheck unsaltedFSAdversary
    dsimp only
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    rw [Function.leftInverse_invFun (unsaltedFSEmb hS).injective (unsaltedFSWitness verify L H)]
    by_cases hE : H ∈ E
    · obtain ⟨stmt, hL, com, resp, hv⟩ := hE
      have hex : ∃ p : Stmt × Com × Resp,
          p.1 ∉ L ∧ verify p.1 p.2.1 (H ((), p.1, p.2.1)) p.2.2 = true :=
        ⟨(stmt, com, resp), hL, hv⟩
      have hspec := Classical.choose_spec hex
      rw [ite_eq_left ⟨stmt, hL, com, resp, hv⟩, unsaltedFSWitness, dite_eq_left hex]
      simp [hspec.1, hspec.2]
    · have hnex : ¬ ∃ p : Stmt × Com × Resp,
          p.1 ∉ L ∧ verify p.1 p.2.1 (H ((), p.1, p.2.1)) p.2.2 = true := fun ⟨p, hL, hv⟩ =>
        hE ⟨p.1, hL, p.2.1, p.2.2, hv⟩
      rw [ite_eq_right hE]
      by_cases h1 : (unsaltedFSWitness verify L H).1 ∈ L
      · simp [h1]
      · have h2 : verify (unsaltedFSWitness verify L H).1 (unsaltedFSWitness verify L H).2.1
            (H ((), (unsaltedFSWitness verify L H).1, (unsaltedFSWitness verify L H).2.1))
            (unsaltedFSWitness verify L H).2.2 = false := by
          by_contra hne
          exact hnex ⟨unsaltedFSWitness verify L H, h1, Bool.eq_true_of_not_eq_false hne⟩
        simp [h1, h2]
  rw [Game.coe_succProbability, saltedFSSoundGame, airomGame, Probability.PMF.bind_apply_toReal,
    Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [hrun H]
  by_cases hE : H ∈ E
  · rw [ite_eq_left hE, ite_eq_left hE, mul_one]
  · rw [ite_eq_right hE, ite_eq_right hE, mul_zero]

private theorem prob_exists_hit_target_eq {Stmt Com Ch : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch]
    (stmt₀ : Stmt) (target : Com → Ch) :
    Pr[uniformOracle (Unit × Stmt × Com) Ch,
        {H | ∃ com : Com, H ((), stmt₀, com) = target com}] =
      1 - (1 - 1 / (Fintype.card Ch : ℝ)) ^ Fintype.card Com := by
  classical
  let e : Fin (Fintype.card Com) ↪ Unit × Stmt × Com :=
    ⟨fun i => ((), stmt₀, (Fintype.equivFin Com).symm i), fun i j hij => by simpa using hij⟩
  let E : Fin (Fintype.card Com) → Set Ch := fun i => {target ((Fintype.equivFin Com).symm i)}ᶜ
  have hcomp : {H : Unit × Stmt × Com → Ch | ∃ com : Com, H ((), stmt₀, com) = target com} =
      ((fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ E i})ᶜ := by
    ext H
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, not_forall,
      not_not]
    exact ⟨fun ⟨com, hcom⟩ => ⟨Fintype.equivFin Com com, by
        change H ((), stmt₀, (Fintype.equivFin Com).symm (Fintype.equivFin Com com)) =
          target ((Fintype.equivFin Com).symm (Fintype.equivFin Com com))
        simpa using hcom⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin Com).symm i, hi⟩⟩
  have hcompl_prob : (uniformOracle (Unit × Stmt × Com) Ch).toOuterMeasure
      ((fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ E i}) =
      (1 - (Fintype.card Ch : ℝ≥0∞)⁻¹) ^ Fintype.card Com := by
    rw [← PMF.toOuterMeasure_map_apply, uniformOracle,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
      ← Probability.PMF.iid_uniformOfFintype, ← Probability.PMF.piFin_const,
      Probability.PMF.toOuterMeasure_piFin_forall]
    have hfactor (i : Fin (Fintype.card Com)) :
        (PMF.uniformOfFintype Ch).toOuterMeasure (E i) = 1 - (Fintype.card Ch : ℝ≥0∞)⁻¹ := by
      have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (PMF.uniformOfFintype Ch)
        {target ((Fintype.equivFin Com).symm i)}
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at hsum
      exact ENNReal.eq_sub_of_add_eq (by simp) ((add_comm _ _).trans hsum)
    simp_rw [hfactor]
    simp
  have hsum_compl := Probability.PMF.toOuterMeasure_toReal_add_compl
    (uniformOracle (Unit × Stmt × Com) Ch) ((fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ E i})
  have hle : (Fintype.card Ch : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := Ch))
  have hcompl_real : Pr[uniformOracle (Unit × Stmt × Com) Ch,
      (fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ E i}] =
      (1 - 1 / (Fintype.card Ch : ℝ)) ^ Fintype.card Com := by
    rw [one_div]
    ennreal_to_real using hcompl_prob
  rw [hcomp]
  linarith

/-- **Unsalted Fiat-Shamir Break.** Whenever there is a false statement `stmt0 notin L` such that
every commitment `com` accepts at least one challenge, the zero-query `unsaltedFSAdversary` breaks
unsalted (`K = Unit`) Fiat-Shamir with probability at least `1 - (1 - 1 / |Ch|) ^ |Com|`. -/
public theorem succProbability_unsaltedFSAdversary_ge {Stmt Com Ch Resp : Type}
    [Fintype Stmt] [Nonempty Stmt] [DecidableEq Stmt]
    [Fintype Com] [Nonempty Com] [DecidableEq Com]
    [Fintype Ch] [Nonempty Ch] [Fintype Resp] [Nonempty Resp]
    (verify : Stmt → Com → Ch → Resp → Bool) (L : Set Stmt) {S : ℕ}
    (hS : Fintype.card (Stmt × Com × Resp) ≤ 2 ^ S)
    {stmt0 : Stmt} (hstmt0 : stmt0 ∉ L)
    (hcheat : ∀ com : Com, ∃ ch : Ch, ∃ resp : Resp, verify stmt0 com ch resp = true) :
    1 - (1 - 1 / (Fintype.card Ch : ℝ)) ^ Fintype.card Com ≤
      (Game.succProbability (saltedFSSoundGame (K := Unit) verify L
        (unsaltedFSAdversary verify L hS)) : ℝ) := by
  classical
  let target : Com → Ch := fun com => Classical.choose (hcheat com)
  rw [succProbability_unsaltedFSAdversary_eq, ← prob_exists_hit_target_eq stmt0 target]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun H ⟨com, hcom⟩ => ?_)
  obtain ⟨resp, hresp⟩ := Classical.choose_spec (hcheat com)
  exact ⟨stmt0, hstmt0, com, resp, by rwa [hcom]⟩

/-- Concrete complete 2-special-sound Sigma protocol for the language `{true} : Set Bool`, with
`Com = Fin 32`, `Ch = Fin 16`, `Resp = Unit`: true statements always verify, while on `false` each
commitment `com` accepts the unique bad challenge `com.val mod 16`. -/
@[expose] public noncomputable def sepSigmaProtocol :
    SigmaProtocol Unit Bool (Fin 32) (Fin 16) Unit where
  State := Unit
  commit _ _ := PMF.pure (0, ())
  respond _ _ _ _ := ()
  verify stmt com ch _ := stmt || decide (ch.val = com.val % 16)

/-- `sepSigmaProtocol` is complete for the relation `fun _ stmt => stmt = true`. -/
public theorem sepSigmaProtocol_complete :
    sepSigmaProtocol.Complete (fun _ stmt => stmt = true) := by
  intro _ stmt hstmt _ _ _
  simp [SigmaProtocol.Accepts, sepSigmaProtocol, hstmt]

/-- `sepSigmaProtocol` is 2-special-sound for the relation `fun _ stmt => stmt = true`. -/
public theorem sepSigmaProtocol_specialSound :
    sepSigmaProtocol.SpecialSoundness (fun (_ : Unit) stmt => stmt = true)
      (fun _ _ _ _ _ _ => ()) := by
  intro stmt com c₁ _ c₂ _ hne h1 h2
  cases stmt with
  | true => rfl
  | false =>
    simp only [SigmaProtocol.Accepts, sepSigmaProtocol, Bool.false_or, decide_eq_true_eq] at h1 h2
    exact absurd (Fin.ext (h1.trans h2.symm)) hne

/-- **Salted vs. Unsalted Fiat-Shamir Separation.** For `sepSigmaProtocol` with `S = 6` bits of
advice and `T = 0` online queries: there is a zero-query preprocessing adversary breaking unsalted
(`K = Unit`) Fiat-Shamir with probability at least `3 / 4`, whereas every `(6, 0)`-`AI-ROM`
adversary against salted Fiat-Shamir with `K = BitString 10` succeeds with probability strictly
below `1 / 4`. -/
public theorem salted_vs_unsalted_fs_separation :
    (∃ A : AIROMAdversary (Unit × Bool × Fin 32) (Fin 16) 6 Unit (Bool × Fin 32 × Unit),
      A.IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤ (Game.succProbability
        (saltedFSSoundGame sepSigmaProtocol.verify {stmt | ∃ _ : Unit, stmt = true} A) : ℝ)) ∧
    (∀ A : AIROMAdversary (BitString 10 × Bool × Fin 32) (Fin 16) 6 (BitString 10)
        (Bool × Fin 32 × Unit),
      A.IsQueryBounded 0 →
      (Game.succProbability
        (saltedFSSoundGame sepSigmaProtocol.verify {stmt | ∃ _ : Unit, stmt = true} A) : ℝ) <
          1 / 4) := by
  constructor
  · have hS : Fintype.card (Bool × Fin 32 × Unit) ≤ 2 ^ 6 := by decide
    refine ⟨unsaltedFSAdversary sepSigmaProtocol.verify {stmt | ∃ _ : Unit, stmt = true} hS,
      isQueryBounded_unsaltedFSAdversary _ _ hS, ?_⟩
    have hge := succProbability_unsaltedFSAdversary_ge sepSigmaProtocol.verify
      {stmt | ∃ _ : Unit, stmt = true} hS (stmt0 := false) (by simp)
      fun com => ⟨⟨com.val % 16, Nat.mod_lt _ (by decide)⟩, (), by simp [sepSigmaProtocol]⟩
    simp only [Fintype.card_fin] at hge
    exact le_trans (by norm_num) hge
  · intro A hA
    have h := airom_saltedFS_twoSpecialSound_le_two sepSigmaProtocol_specialSound
      (P_bf := 10) (slack := 4) A hA (by norm_num)
    have hK_card : Fintype.card (BitString 10) = 1024 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, Fintype.card_fin, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-Vacuity Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => (0 : Fin 16) } :
        BitFixingOracle (Fin 8 × Unit × Unit) (Fin 16) 2)
      (saltedFSSoundExp (fun (_ : Unit) (_ : Unit) (ch : Fin 16) (_ : Unit) =>
        decide (ch.val < 2)) ∅)
      fun _ => pure ((), (), ())) : ℝ) ≤ 1 / 2 := by
  have hbad : BoundedBadChallenges
      (fun (_ : Unit) (_ : Unit) (ch : Fin 16) (_ : Unit) => decide (ch.val < 2)) ∅ 2 := by
    intro _ _ _ s hs
    have hsub : s ⊆ Finset.univ.filter (fun ch : Fin 16 => ch.val < 2) := fun ch hch => by
      obtain ⟨_, hv⟩ := hs ch hch
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hv⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  refine (bfrom_saltedFS_le hbad _ _ fun _ => .pure _ 1).trans_eq ?_
  simp only [Fintype.card_fin]
  norm_num

private example :
    (Game.succProbability (saltedFSSoundGame sepSigmaProtocol.verify
      {stmt | ∃ _ : Unit, stmt = true}
      ({ preprocess := fun _ => fun _ => false
         online := fun _ _ => pure (false, 0, ()) } :
        AIROMAdversary (BitString 10 × Bool × Fin 32) (Fin 16) 6 (BitString 10)
          (Bool × Fin 32 × Unit))) : ℝ) < 1 / 4 :=
  salted_vs_unsalted_fs_separation.2 _
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)

end Cslib.Crypto.AIROM
