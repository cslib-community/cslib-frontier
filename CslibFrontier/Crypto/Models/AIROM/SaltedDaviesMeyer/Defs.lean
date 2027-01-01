/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Salted Davies-Meyer Compression Function: Definitions and XOR-Shift Reduction

This module defines the salted Davies-Meyer compression function
`dmCompress H a (h, m) = H (a, m, h) + h` over `Cslib.BitString n`, reusing `+` (coordinatewise
XOR) from `CslibFrontier.Foundations.Data.BitString.Basic`, together with its iterated
Merkle-Damgard evaluation `dmIter` and oracle-program counterpart `dmIterM`.

It also establishes the exact XOR-mask involution `dmShift H (a, m, h) = H (a, m, h) + h` on
oracles `Salt x Msg x BitString n -> BitString n`, its pushforward `dmShiftOracle` on
`BitFixingOracle`, and the query-preserving oracle substitution `dmSim` built directly on
`ProbOracleComp.simulate`. Together these reduce any `BF-ROM` experiment against `dmCompress`
to a plain salted random-oracle experiment with zero loss in query or bit-fixing budget.

## Model Scope

Here `H` is modeled as a forward-only random function `Salt x Msg x BitString n -> BitString n`
in the `BF-ROM` / `AI-ROM` (with no inverse block-cipher oracle `E^-1`, distinct from ideal-cipher /
`AI-ICM` Davies-Meyer such as `CslibFrontier.Crypto.Primitives.IdealCipher.Compression`).
In this forward-only model, `+ h` acts as an involutive relabeling (`dmShift`) of a salted
random oracle rather than an inverse-query defense.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress`: salted Davies-Meyer compression
  `H (a, m, h) + h` over `BitString n`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShift`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShiftOracle`: XOR-mask involution on random oracles
  and its pushforward on bit-fixing oracles.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmSim`: query-preserving oracle substitution translating
  between `H` and `dmShift H` via `ProbOracleComp.simulate`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmIter`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmIterM`: deterministic and oracle-program Merkle-Damgard
  iteration over `dmCompress`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress_eq_iff`: feed-forward cancellation
  `dmCompress H a (h, m) = y <-> H (a, m, h) = y + h`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShift_involutive`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.toPMF_map_dmShift`: `dmShift` is an involution preserving
  bit-fixing oracle laws.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_dmSim`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.run_dmSim`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.evalAgainstOracle_dmShift`: exact query-preserving
  transport of `BF-ROM` experiments across `dmShift`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_dmIterM`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.run_dmIterM`: query bound and evaluation law for
  `dmIterM`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airomGame_zero_eq_bfromGame`: reduces zero-advice
  `airomGame` to `bfromGame` on the empty `0`-bit-fixing oracle.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDaviesMeyer

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

variable {Salt Msg : Type} {n : ℕ}

/-! ### Salted Davies-Meyer Compression and Feed-Forward Algebra -/

/-- Salted Davies-Meyer compression function `dmCompress H a (h, m) = H (a, m, h) + h` over
`BitString n`, where `+` is coordinatewise XOR from `Cslib.BitString`. -/
@[expose] def dmCompress (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (p : BitString n × Msg) : BitString n :=
  H (a, p.2, p.1) + p.1

/-- Feed-forward XOR cancellation: `dmCompress H a (h, m) = y` iff `H (a, m, h) = y + h`. -/
theorem dmCompress_eq_iff (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h y : BitString n) (m : Msg) :
    dmCompress H a (h, m) = y ↔ H (a, m, h) = y + h := by
  unfold dmCompress
  constructor
  · intro heq
    simpa only [BitString.add_cancel_right] using congrArg (· + h) heq
  · intro heq
    simp [heq]

/-! ### Oracle XOR-Shift Involution and Substitution -/

/-- Pointwise feed-forward XOR mask turning a Davies-Meyer oracle `H` into the plain random oracle
`(a, m, h) |-> H (a, m, h) + h`. -/
@[expose] def dmShift (H : Salt × Msg × BitString n → BitString n) :
    Salt × Msg × BitString n → BitString n :=
  fun (a, m, h) => H (a, m, h) + h

/-- `dmShift` is an involution since every `BitString n` is its own additive inverse. -/
theorem dmShift_involutive : Function.Involutive (dmShift (Salt := Salt) (Msg := Msg) (n := n)) :=
  fun H => funext fun (_, _, h) => BitString.add_cancel_right (H (_, _, h)) h

/-- `dmCompress` reads `dmShift H` directly. -/
@[simp]
theorem dmShift_dmCompress (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h : BitString n) (m : Msg) :
    dmCompress H a (h, m) = dmShift H (a, m, h) :=
  rfl

/-- Push a `BitFixingOracle` forward along `dmShift`, preserving the exact fixed set and bound. -/
@[expose] def dmShiftOracle {P : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P) :
    BitFixingOracle (Salt × Msg × BitString n) (BitString n) P where
  fixed := O.fixed
  card_le := O.card_le
  vals := dmShift O.vals

private theorem toPMF_apply_toReal_of_mem {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (G : D → R)
    (hG : ∀ x ∈ O.fixed, G x = O.vals x) :
    (O.toPMF G).toReal = 1 / (Fintype.card R : ℝ) ^ O.fixedᶜ.card := by
  have hle : O.toPMF.toOuterMeasure {G} =
      O.toPMF.toOuterMeasure {H | ∀ x ∈ O.fixedᶜ, H x = G x} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun H => ?_
    by_cases hHs : H ∈ O.toPMF.support
    · have hfix := (O.mem_support_toPMF_iff H).mp hHs
      have heq : H ∈ ({G} : Set (D → R)) ↔ H ∈ {H | ∀ x ∈ O.fixedᶜ, H x = G x} :=
        ⟨fun h x _ => h ▸ rfl, fun h => funext fun x =>
          if hx : x ∈ O.fixed then (hfix x hx).trans (hG x hx).symm else h x (by simpa using hx)⟩
      by_cases hm : H ∈ ({G} : Set (D → R))
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (heq.mp hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt heq.mpr hm)]
    · simp [Set.indicator, (O.toPMF.apply_eq_zero_iff H).mpr hHs]
  have hcyl := O.toPMF_cylinder_toReal disjoint_compl_left G
  rwa [← hle, PMF.toOuterMeasure_apply_singleton] at hcyl

/-- Mapping `O.toPMF` through `dmShift` yields `(dmShiftOracle O).toPMF` identically. -/
theorem toPMF_map_dmShift [Fintype Salt] [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg]
    {P : ℕ} (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P) :
    O.toPMF.map dmShift = (dmShiftOracle O).toPMF := by
  ext G
  have hmap : O.toPMF.map dmShift G = O.toPMF (dmShift G) := by
    rw [PMF.map_apply, tsum_eq_single (dmShift G)]
    · simp [dmShift_involutive G]
    · intro H hne
      have : G ≠ dmShift H := fun h => hne (by rw [h, dmShift_involutive H])
      simp [this]
  rw [hmap]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  have hiff : (∀ x ∈ O.fixed, dmShift G x = O.vals x) ↔
      ∀ x ∈ (dmShiftOracle O).fixed, G x = (dmShiftOracle O).vals x := by
    refine forall₂_congr fun (a, m, h) _ => ?_
    change G (a, m, h) + h = O.vals (a, m, h) ↔ G (a, m, h) = O.vals (a, m, h) + h
    exact ⟨fun heq => by simpa only [BitString.add_cancel_right] using congrArg (· + h) heq,
      fun heq => by simp [heq]⟩
  by_cases hG : ∀ x ∈ O.fixed, dmShift G x = O.vals x
  · rw [toPMF_apply_toReal_of_mem O (dmShift G) hG,
      toPMF_apply_toReal_of_mem (dmShiftOracle O) G (hiff.mp hG)]
    rfl
  · have h1 : O.toPMF (dmShift G) = 0 :=
      (O.toPMF.apply_eq_zero_iff _).mpr (mt (O.mem_support_toPMF_iff _).mp hG)
    have h2 : (dmShiftOracle O).toPMF G = 0 :=
      ((dmShiftOracle O).toPMF.apply_eq_zero_iff _).mpr
        (mt ((dmShiftOracle O).mem_support_toPMF_iff _).mp (mt hiff.mpr hG))
    simp [h1, h2]

/-- Oracle substitution that answers each query `q = (a, m, h)` by querying `q` and XORing `h`
back in, built directly on `ProbOracleComp.simulate`. -/
@[expose] noncomputable def dmSim {α : Type}
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α :=
  ProbOracleComp.simulate (fun (a, m, h) => (· + h) <$> ProbOracleComp.query (a, m, h)) p

/-- `dmSim` preserves online query bounds exactly. -/
theorem isQueryBounded_dmSim {α : Type} {k : ℕ}
    {p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α}
    (hp : p.IsQueryBounded k) :
    (dmSim p).IsQueryBounded k := by
  rw [dmSim, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hp.interpret fun
    | .inl d => by
      change (ProbOracleComp.sample (ProbComp.unifFin d)).IsQueryBounded 0
      exact IsQueryBounded.sample (ProbComp.unifFin d)
    | .inr (a, m, h) =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsQueryBounded.query (a, m, h))

/-- Running `dmSim p` against `dmShift H` agrees identically with running `p` against `H`. -/
@[simp]
theorem run_dmSim {α : Type} (H : Salt × Msg × BitString n → BitString n)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    (dmSim p).run (fun q => pure (dmShift H q)) = p.run (fun q => pure (H q)) := by
  rw [dmSim, ProbOracleComp.run_simulate]
  congr 1
  funext (a, m, h)
  simp [dmShift, BitString.add_cancel_right]

/-- Evaluating any Boolean oracle program against `O.toPMF` equals evaluating `dmSim prog`
against `(dmShiftOracle O).toPMF`. -/
theorem evalAgainstOracle_dmShift [Fintype Salt] [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg]
    {P : ℕ} (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (prog : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool) :
    evalAgainstOracle O.toPMF prog = evalAgainstOracle (dmShiftOracle O).toPMF (dmSim prog) := by
  rw [← toPMF_map_dmShift, evalAgainstOracle, evalAgainstOracle, PMF.bind_map]
  exact congrArg (O.toPMF.bind ·) (funext fun H => by simp only [Function.comp_def, run_dmSim])

/-! ### Iterated Merkle-Damgard over Salted Davies-Meyer -/

/-- Deterministic Merkle-Damgard iteration of `dmCompress` from chaining value `iv` over `ms`. -/
@[expose] def dmIter (H : Salt × Msg × BitString n → BitString n) (a : Salt) (iv : BitString n)
    (ms : List Msg) : BitString n :=
  ms.foldl (fun h m => dmCompress H a (h, m)) iv

@[simp] theorem dmIter_nil (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) : dmIter H a iv [] = iv := rfl

@[simp] theorem dmIter_cons (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (m : Msg) (ms : List Msg) :
    dmIter H a iv (m :: ms) = dmIter H a (dmCompress H a (iv, m)) ms := rfl

theorem dmIter_append (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (ms₁ ms₂ : List Msg) :
    dmIter H a iv (ms₁ ++ ms₂) = dmIter H a (dmIter H a iv ms₁) ms₂ :=
  List.foldl_append

/-- Oracle-program Merkle-Damgard iteration of `dmCompress` from `iv` over `ms`. -/
@[expose] noncomputable def dmIterM (a : Salt) (iv : BitString n) :
    List Msg → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n)
  | [] => pure iv
  | m :: ms => do
    let z ← ProbOracleComp.query (a, m, iv)
    dmIterM a (z + iv) ms

/-- `dmIterM a iv ms` makes at most `ms.length` oracle queries. -/
theorem isQueryBounded_dmIterM (a : Salt) (iv : BitString n) (ms : List Msg) :
    (dmIterM a iv ms).IsQueryBounded ms.length := by
  induction ms generalizing iv with
  | nil => exact .pure iv 0
  | cons m ms ih =>
    unfold dmIterM
    simpa [Nat.add_comm] using (IsQueryBounded.query (a, m, iv)).bind fun z => ih (z + iv)

/-- Running `dmIterM a iv ms` against a fixed oracle `H` returns `dmIter H a iv ms`. -/
@[simp] theorem run_dmIterM (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (ms : List Msg) :
    (dmIterM a iv ms).run (fun q => pure (H q)) = pure (dmIter H a iv ms) := by
  induction ms generalizing iv with
  | nil => simp [dmIterM]
  | cons m ms ih => simp [dmIterM, dmCompress, ih]

/-- When `S = 0`, `airomGame exp A` equals `bfromGame` against the empty `0`-bit-fixing oracle at
the unique advice string `fun _ => false`. -/
theorem airomGame_zero_eq_bfromGame {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (hS : S = 0)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) (r₀ : R) :
    airomGame exp A =
      bfromGame (⟨∅, le_rfl, fun _ => r₀⟩ : BitFixingOracle D R 0) exp
        (A.online (fun _ => false)) := by
  let O₀ : BitFixingOracle D R 0 := ⟨∅, le_rfl, fun _ => r₀⟩
  have hO₀ : O₀.toPMF = uniformOracle D R := by
    ext H
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    have h := toPMF_apply_toReal_of_mem O₀ H (by simp [O₀])
    simpa [O₀, uniformOracle, PMF.uniformOfFintype_apply, Fintype.card_fun] using h
  have hsub : Subsingleton (BitString S) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp [hS])
  rw [bfromGame_eq, airomGame, evalAgainstOracle, hO₀]
  refine congrArg ((uniformOracle D R).bind ·) (funext fun H => ?_)
  rw [hsub.elim (A.preprocess H) (fun _ => false)]

end Cslib.Crypto.AIROM.SaltedDaviesMeyer
