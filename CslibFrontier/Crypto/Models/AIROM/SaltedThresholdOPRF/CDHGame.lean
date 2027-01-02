/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Protocols.ThresholdPRF
import CslibFrontier.Probability.PMF.Bind

/-!
# Trapdoor-Free Bellare-Rogaway Threshold OPRF CDH Target Game

Defines the trapdoor-free Bellare-Rogaway threshold CDH target game `saltedThreshOPRFCDHGame`
associated with adaptive salted `t`-out-of-`n` threshold OPRF pseudorandomness against a static
corrupt coalition `I subseteq J` (`J.card = params.threshold < t`).

The simulation loop `saltedThreshOPRFSimLoop` receives only the public key `pk = sk * g` and
uniform challenge group element `y : G` (never the secret key `sk`):
- It interpolates the Feldman commitment vector `C` from `(pk, sigma_J)` via
  `Shamir.Feldman.interpCoeffCommitOfShares`.
- It programs the domain-separated random oracle `H` via `saltedThreshOPRFPlantOracle`, answering
  salt-`a` `.hashIn x` queries with `r x * g` except at the `targetIdx`-th fresh salt-`a` `.hashIn`
  query where it plants `y`, answering all other `.hashIn`/`.hashOut` queries from the base oracle
  `H0`, and recording salt-`a` `.hashOut` queries `(x, N)` in `outLog`.
- It simulates honest partial evaluations `(blind : F) * share_server * H_in(a, x)` via
  `ThresholdPRF.simShareInExp` from `r x * pk` and `sigma_J`.
- After a valid `.challenge xStar`, it returns the `idxOut`-th recorded salt-`a` `.hashOut`
  group element `w` as a CDH candidate (`w = sk * y`).

**Scope disclosure:** `saltedThreshOPRFCDHGame` embeds `saltedThreshOPRFSimLoop` and
`saltedThreshOPRFPlantOracle` for a computationally unbounded online adversary without an adversary
efficiency class or reduction efficiency certificate. Bounding `saltedThreshOPRFCDHGame` directly
(and the resulting conditional `AI-ROM`, pure-ROM, and asymptotic bounds) is therefore an
intermediate reduction step rather than a standalone computational CDH hardness theorem; standalone
computational CDH hardness is tracked separately in `#25914`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFSimState`: joint FDH planting state and
  salt-`a` `.hashOut` query log.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFPlantOracle`: trapdoor-free stateful RO
  handler for domain-separated threshold OPRF queries.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFPostSimLoop`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFSimLoop`: trapdoor-free post-challenge
  and adaptive threshold OPRF CDH simulation loops.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFCDHGame`: trapdoor-free Bellare-Rogaway
  threshold OPRF CDH target game.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.constOutQueryOnline`: explicit `1`-query online
  adversary used for trapdoor-free sanity and `T = 1` non-vacuity checks.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.saltedThreshOPRFCDHGame_zero_queries`: `T = 0` yields
  `PMF.pure false`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_constOutQueryOnline`: `constOutQueryOnline`
  makes at most `1` RO query per round.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.succProbability_saltedThreshOPRFCDHGame_constOut`:
  trapdoor-free sanity witness proving `constOutQueryOnline` wins `saltedThreshOPRFCDHGame` with
  exact probability `1 / (((q + 2) * T) * |G|)` (strictly positive, `<= 1 / |G|`, never `1`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal

/-! ### Trapdoor-Free Simulation Oracle and Loops -/

section SimGame

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

/-- Joint simulation state for `saltedThreshOPRFPlantOracle`: tracks the salt-`a` `.hashIn`
Bellare-Rogaway planting state `fdh` and the chronological log `outLog` of salt-`a` `.hashOut`
queries `(x, N)` made by the adversary. -/
public structure SaltedThreshOPRFSimState (X G : Type) where
  /-- Bellare-Rogaway planting state for salt-`a` `.hashIn` queries. -/
  fdh : SaltedFdhSimState X
  /-- Salt-`a` `.hashOut` queries `(x, N)` issued so far, in query order. -/
  outLog : List (X × G)

/-- Trapdoor-free Bellare-Rogaway stateful RO handler for salted threshold OPRF: uses only `g`
(never `sk`), delegates salt-`a` `.hashIn` group outputs to `saltedFdhPlantOracle` with `r x * g`
and planted target `y` at `targetIdx`, answers all `.output` fields and non-`a` queries from `H0`,
and appends salt-`a` `.hashOut` queries `(x, N)` to `outLog`. -/
@[expose] public def saltedThreshOPRFPlantOracle [DecidableEq Salt] [DecidableEq X]
    (g : G) (a : Salt) (H0 : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (r : X → F) (y : G) (targetIdx : ℕ) :
    SaltedThreshOPRFDomain Salt X G →
      StateT (SaltedThreshOPRFSimState X G) ProbComp (OPRFOReply G Out)
  | (a', .hashIn x), st => do
    let (gVal, fdh') ←
      (saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a
        (fun p => (H0 (p.1, .hashIn p.2)).groupElem) (fun u => r u • g) y targetIdx
        (a', x)).run st.fdh
    return (⟨gVal, (H0 (a', .hashIn x)).output⟩, ⟨fdh', st.outLog⟩)
  | (a', .hashOut x N), st =>
    return (H0 (a', .hashOut x N),
      ⟨st.fdh, if a' = a then st.outLog ++ [(x, N)] else st.outLog⟩)

/-- Trapdoor-free post-challenge simulation loop after a valid `.challenge xStar`: answers up to
`rem` honest partial-evaluation queries on `x != xStar` using only `(pk, sigma_J, r)` via
`ThresholdPRF.simShareInExp`, and upon termination returns `(st'.outLog[idxOut]?.map Prod.snd)`. -/
@[expose] public noncomputable def saltedThreshOPRFPostSimLoop [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (σ_J : J → F) (r : X → F) (y : G) (targetIdx idxOut : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (xStar : X) :
    ℕ → Option (State × (G ⊕ Out)) → SaltedThreshOPRFSimState X G → ProbComp (Option G)
  | rem, st, sim => do
    let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
    let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨C, corruptShares, a, st⟩)
        (saltedThreshOPRFPlantOracle g a H0 r y targetIdx)).run sim
    match resp with
    | .eval server x blind st' =>
      match rem with
      | 0 => return sim'.outLog[idxOut]?.map Prod.snd
      | rem' + 1 =>
        if x = xStar then return sim'.outLog[idxOut]?.map Prod.snd
        else
          let h := if sim'.fdh.planted = some x then y else r x • g
          let shareH := simShareInExp params J (r x • pk) (fun l => σ_J l • h) server.val
          let partialEval := (blind : F) • shareH
          let fdh'' : SaltedFdhSimState X :=
            ⟨x :: sim'.fdh.seen, sim'.fdh.roCount, sim'.fdh.planted⟩
          saltedThreshOPRFPostSimLoop params I J hIJ g pk a H0 σ_J r y targetIdx idxOut B xStar
            rem' (some (st', .inl partialEval)) ⟨fdh'', sim'.outLog⟩
    | .guess _ => return sim'.outLog[idxOut]?.map Prod.snd
    | .challenge _ _ => return sim'.outLog[idxOut]?.map Prod.snd

/-- Trapdoor-free adaptive threshold OPRF CDH simulation loop: answers pre-challenge honest
partial-evaluation queries using only `(pk, sigma_J, r)`, transitions to
`saltedThreshOPRFPostSimLoop` with a uniform `yStar <- Out` on a valid `.challenge xStar`, and
returns `none` if `B` terminates before issuing a valid challenge. -/
@[expose] public noncomputable def saltedThreshOPRFSimLoop [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (σ_J : J → F) (r : X → F) (y : G) (targetIdx idxOut : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ℕ → List X → Option (State × (G ⊕ Out)) → SaltedThreshOPRFSimState X G → ProbComp (Option G)
  | rem, evalLog, st, sim => do
    let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
    let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨C, corruptShares, a, st⟩)
        (saltedThreshOPRFPlantOracle g a H0 r y targetIdx)).run sim
    match resp with
    | .guess _ => return none
    | .challenge xStar stStar =>
      if xStar ∈ evalLog then return none
      else
        let yStar ← ($ᵗ Out)
        saltedThreshOPRFPostSimLoop params I J hIJ g pk a H0 σ_J r y targetIdx idxOut B xStar
          rem (some (stStar, .inr yStar)) sim'
    | .eval server x blind st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let h := if sim'.fdh.planted = some x then y else r x • g
        let shareH := simShareInExp params J (r x • pk) (fun l => σ_J l • h) server.val
        let partialEval := (blind : F) • shareH
        let fdh'' : SaltedFdhSimState X :=
          ⟨x :: sim'.fdh.seen, sim'.fdh.roCount, sim'.fdh.planted⟩
        saltedThreshOPRFSimLoop params I J hIJ g pk a H0 σ_J r y targetIdx idxOut B
          rem' (x :: evalLog) (some (st', .inl partialEval)) ⟨fdh'', sim'.outLog⟩

/-- Trapdoor-free Bellare-Rogaway threshold OPRF CDH target game: samples uniform `sk <- F*`,
uniform target `y <- G`, public salt `a <- Salt`, base oracle `H0 <- O.toPMF`, simulated shares
`sigma_J <- (J -> F)`, scalar table `r <- uniformOracle X F`, planting index
`idx <- Fin ((q + 1) * (3 * T))`, and `.hashOut`-log index `idxOut <- Fin ((q + 2) * T)`, runs
`saltedThreshOPRFSimLoop` using only `(sk * g, y)` (never `sk`), and accepts iff the returned
candidate `some w` satisfies `w = sk * y`. Returns `PMF.pure false` when `T = 0`. Carries no
adversary efficiency class or reduction efficiency certificate, so bounding it directly is an
intermediate reduction step rather than a standalone computational CDH assumption. -/
@[expose] public noncomputable def saltedThreshOPRFCDHGame [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (q T : ℕ)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
              (uniformOracle X F).bind fun r =>
                (PMF.uniformOfFintype (Fin ((q + 1) * (3 * T)))).bind fun idx =>
                  (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
                    ProbComp.eval do
                      let out ← saltedThreshOPRFSimLoop params I J hIJ g ((sk : F) • g) a H0 σ_J
                        r y idx.val idxOut.val B q [] none ⟨⟨[], 0, none⟩, []⟩
                      return match out with
                        | none => false
                        | some w => decide (w = (sk : F) • y)
  else PMF.pure false

/-- When `T = 0`, `saltedThreshOPRFCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedThreshOPRFCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (q : ℕ)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    saltedThreshOPRFCDHGame params I J hIJ g q 0 O B = PMF.pure false := by
  simp [saltedThreshOPRFCDHGame]

end SimGame

/-! ### Trapdoor-Free `T = 1` Sanity Witness -/

section Sanity

variable {F Party G Salt X Out : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

/-- Explicit `1`-query online adversary for trapdoor-free sanity and `T = 1` non-vacuity checks:
issues `.challenge x0 ()` on round 0 (0 RO queries), then makes 1 `.hashOut x0 w0` RO query on
the post-challenge round and outputs `.guess false`. -/
@[expose] public noncomputable def constOutQueryOnline
    (params : Shamir.Params F Party) (I : Finset Party) (x₀ : X) (w₀ : G) :
    SaltedThreshOPRFOnline F Party G Salt X Out Unit params I :=
  fun c =>
    match c.reply with
    | none => pure (.challenge x₀ ())
    | some _ =>
      ProbOracleComp.query (c.salt, OPRFORequest.hashOut x₀ w₀) >>= fun _ => pure (.guess false)

omit [DecidableEq Party] [AddCommGroup G] [Module F G] in
/-- `constOutQueryOnline` makes at most `1` random-oracle query per round. -/
public theorem isQueryBounded_constOutQueryOnline (params : Shamir.Params F Party)
    (I : Finset Party) (x₀ : X) (w₀ : G) (c : SaltedThreshOPRFChallenge F Party G Salt Out Unit
      params I) :
    (constOutQueryOnline params I x₀ w₀ c).IsQueryBounded 1 := by
  unfold constOutQueryOnline
  cases c.reply with
  | none => exact .pure _ 1
  | some _ =>
    exact ((IsQueryBounded.query (c.salt, OPRFORequest.hashOut x₀ w₀)).bind (m := 0) fun _ =>
      .pure _ 0).mono (Nat.add_zero 1).le

private theorem eval_const_cdh_inner [Fintype G] [DecidableEq G] (sk : Fˣ) (w₀ : G) :
    ((PMF.uniformOfFintype G).bind fun y => PMF.pure (decide (w₀ = (sk : F) • y))) true =
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((sk : F)⁻¹ • w₀)]
  · simp [PMF.uniformOfFintype_apply, ← mul_smul]
  · intro y _ hne
    have hne' : w₀ ≠ (sk : F) • y := fun heq =>
      hne (by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul])
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Trapdoor-free sanity witness: the `1`-query adversary `constOutQueryOnline` wins
`saltedThreshOPRFCDHGame` with exact probability `1 / (((q + 2) * T) * |G|)` (never `1`). -/
public theorem succProbability_saltedThreshOPRFCDHGame_constOut [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] {P q T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (x₀ : X) (w₀ : G) :
    (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O
      (constOutQueryOnline params I x₀ w₀)) : ℝ) =
      1 / ((((q + 2) * T : ℕ) : ℝ) * (Fintype.card G : ℝ)) := by
  have hQ : 0 < (q + 1) * (3 * T) := Nat.mul_pos (Nat.succ_pos q) (by omega)
  have hOut : 0 < (q + 2) * T := Nat.mul_pos (Nat.succ_pos (q + 1)) hT
  have : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, hQ⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, hOut⟩⟩
  have hsim (sk : Fˣ) (y : G) (a : Salt) (H0 : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
      (σ_J : J → F) (r : X → F) (idx : ℕ) (idxOut : Fin ((q + 2) * T)) :
      ProbComp.eval (do
        let out ← saltedThreshOPRFSimLoop params I J hIJ g ((sk : F) • g) a H0 σ_J r y idx
          idxOut.val (constOutQueryOnline params I x₀ w₀) q [] none ⟨⟨[], 0, none⟩, []⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      if idxOut = ⟨0, hOut⟩ then PMF.pure (decide (w₀ = (sk : F) • y)) else PMF.pure false := by
    rw [saltedThreshOPRFSimLoop]
    simp only [constOutQueryOnline, runState_pure, StateT.run_pure, pure_bind, List.not_mem_nil,
      ↓reduceIte, bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _) fun yStar _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedThreshOPRFPostSimLoop]
    simp only [constOutQueryOnline, runState_bind, runState_query, runState_pure, StateT.run_bind,
      StateT.run_pure, ProbComp.eval_pure, bind_assoc, ProbComp.eval_bind]
    dsimp only [StateT.run, saltedThreshOPRFPlantOracle]
    simp only [↓reduceIte, List.nil_append, ProbComp.eval_pure, PMF.pure_bind]
    cases hval : idxOut.val with
    | zero =>
      have h0 : idxOut = ⟨0, hOut⟩ := Fin.ext hval
      simp [h0]
    | succ k =>
      have hne : idxOut ≠ ⟨0, hOut⟩ := fun h => by simp [h] at hval
      simp [hne]
  have hidx (sk : Fˣ) (y : G) :
      ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
        if idxOut = ⟨0, hOut⟩ then PMF.pure (decide (w₀ = (sk : F) • y)) else PMF.pure false)
        true = (((q + 2) * T : ℕ) : ℝ≥0∞)⁻¹ * PMF.pure (decide (w₀ = (sk : F) • y)) true := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ⟨0, hOut⟩]
    · simp [PMF.uniformOfFintype_apply]
    · intro i _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (saltedThreshOPRFCDHGame params I J hIJ g q T O
      (constOutQueryOnline params I x₀ w₀)) true =
      ((((q + 2) * T : ℕ) : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞))⁻¹ := by
    unfold saltedThreshOPRFCDHGame
    rw [dite_eq_left hT]
    simp_rw [hsim, PMF.bind_const]
    rw [PMF.bind_apply]
    have hinner (sk : Fˣ) :
        ((PMF.uniformOfFintype G).bind fun y =>
          (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
            if idxOut = ⟨0, hOut⟩ then PMF.pure (decide (w₀ = (sk : F) • y))
            else PMF.pure false) true =
        ((((q + 2) * T : ℕ) : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞))⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hidx, mul_comm ((((q + 2) * T : ℕ) : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.tsum_mul_right,
        ← PMF.bind_apply, eval_const_cdh_inner]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hOut.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, one_div]

/-- Negative witness: `constOutQueryOnline` wins `saltedThreshOPRFCDHGame` with strictly positive
probability (`0 < succProbability`). -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedThreshOPRFDomain Unit Unit (ZMod 5))
        (OPRFOReply (ZMod 5) Unit) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => ⟨0, ()⟩ }
    0 < (Game.succProbability (saltedThreshOPRFCDHGame params I I (Finset.Subset.refl I)
      (1 : ZMod 5) 0 1 O (constOutQueryOnline params I () (0 : ZMod 5))) : ℝ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I O
  rw [succProbability_saltedThreshOPRFCDHGame_constOut Nat.one_pos]
  rw [ZMod.card 5]
  norm_num

end Sanity

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
