/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Trapdoor-Free One-More Schnorr Target Game

Defines the trapdoor-free interactive one-more Schnorr target game `blindSchnorrOmGame` used in the
conditional `#25914` `BF-ROM` and `AI-ROM` reduction steps for salted Blind Schnorr signatures.

The reduction loop `blindSchnorrOmLoop` receives only the public key `pk = sk * g`, public salt
`a`, and off-slice table `H0` (never the secret key `sk` or any session nonce `k`). Queries to the
salt-`a` slice are routed to target-challenge queries `.inl (pk', R', m)`, and session opens /
closes are routed to the stateful Schnorr signing oracle `omSchnorrOracle g sk t`.

**Scope disclosure:** `blindSchnorrOmGame` carries no adversary efficiency class or reduction
efficiency certificate, so bounding it directly yields a conditional intermediate reduction step
rather than a standalone computational One-More DL / One-More Schnorr security theorem.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.OmSchnorrSignQuery`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.OmSchnorrReply`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.omSchnorrSpec`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.OmSchnorrState`: target oracle interface and state.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.omSchnorrOracle`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.omSchnorrWin`: target oracle and public-key winning check.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrRoHandler`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrOmLoop`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrOmGame`: trapdoor-free target loop and game.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_blindSchnorrOmLoop`: exact
  `(2 * remOpen + openCount + 1) * T + (2 * remOpen + openCount)` query bound.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_blindSchnorrOmGame_const`: exact
  `1 / |F|` winning probability of a constant single-forgery adversary (when `k |-> k * g` is
  surjective and `g != 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Target Oracle and Winning Predicate -/

/-- Signing query issued to the One-More Schnorr oracle. -/
public inductive OmSchnorrSignQuery (F : Type) where
  /-- Request a fresh session identifier and commitment `R = k * g`. -/
  | openSession
  /-- Request `k + c' * sk` for open session `sid`, consuming its one-time nonce. -/
  | closeSession (sid : ℕ) (c' : F)

/-- Reply type of `omSchnorrSpec`. -/
public abbrev omSchnorrSpec (G F M : Type) :
    ((G × G × M) ⊕ OmSchnorrSignQuery F) → Type
  | .inl _ => F
  | .inr .openSession => Option (ℕ × G)
  | .inr (.closeSession _ _) => Option F

/-- State of the One-More Schnorr target oracle: next session id, closed-session count, and
active nonce list. -/
public structure OmSchnorrState (F : Type) where
  /-- Next fresh session identifier. -/
  nextSid : ℕ
  /-- Number of closed signing sessions. -/
  closed : ℕ
  /-- Active `(sid, nonce)` pairs not yet consumed. -/
  sessions : List (ℕ × F)

/-- Stateful One-More Schnorr oracle for secret key `sk : F^*` and target challenges
`t : (G x G x M) -> F`: `.inl x` returns `t x`, `.inr .openSession` samples a fresh nonce `k`,
and `.inr (.closeSession sid c')` consumes `sid` and returns `k + c' * sk`. -/
@[expose] public noncomputable def omSchnorrOracle {F G M : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (g : G) (sk : Fˣ) (t : (G × G × M) → F) :
    (q : (G × G × M) ⊕ OmSchnorrSignQuery F) →
      StateT (OmSchnorrState F) ProbComp (omSchnorrSpec G F M q)
  | .inl x => pure (t x)
  | .inr .openSession => fun st => do
    let k ← $ᵗ F
    pure (some (st.nextSid, k • g),
      ⟨st.nextSid + 1, st.closed, (st.nextSid, k) :: st.sessions⟩)
  | .inr (.closeSession sid c') => fun st =>
    match lookupRemove sid st.sessions with
    | none => pure (none, st)
    | some (k, rest) =>
      pure (some (blindSchnorrSign sk k c'), ⟨st.nextSid, st.closed + 1, rest⟩)

/-- Public-key One-More Schnorr winning check: `out` has `closed + 1` pairwise distinct messages
and every `(m, sig)` satisfies `sig.s * g = sig.R + t (pk, sig.R, m) * pk`. -/
@[expose] public def omSchnorrWin {F G M : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq M] [DecidableEq G]
    (g pk : G) (t : (G × G × M) → F) (closed : ℕ) (out : List (M × Sig G F)) : Bool :=
  decide (out.length = closed + 1 ∧ (out.map Prod.fst).Nodup ∧
    ∀ i : Fin out.length,
      (out.get i).2.s • g = (out.get i).2.R + t (pk, (out.get i).2.R, (out.get i).1) • pk)

/-! ### Trapdoor-Free Target Loop and Game -/

/-- Random-oracle simulation handler routing salt-`a` queries to target queries `.inl x` and all
other salts to the fixed off-slice table `H0`. -/
@[expose] public def blindSchnorrRoHandler {Salt G M F : Type} [DecidableEq Salt]
    (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F) :
    BlindSchnorrDomain Salt G M → ProbOracleComp (omSchnorrSpec G F M) F :=
  fun (a', x) => if a' = a then ProbOracleComp.query (Sum.inl x) else pure (H0 (a', x))

/-- Trapdoor-free One-More Schnorr loop: receives only `pk` (never `sk` or any nonce `k`),
simulates the random oracle via `blindSchnorrRoHandler`, forwards opens and closes to
`omSchnorrOracle`, and returns the claimed forgery list. -/
@[expose] public def blindSchnorrOmLoop {F G Salt M State : Type} [DecidableEq Salt]
    (pk : G) (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F)
    (B : BlindSchnorrOnline G Salt M F State)
    (remOpen openCount : ℕ) (st : Option (State × BlindSchnorrReply G F)) :
    ProbOracleComp (omSchnorrSpec G F M) (List (M × Sig G F)) := do
  match ← (B ⟨pk, a, st⟩).simulate (blindSchnorrRoHandler a H0) with
  | .forge out => return out
  | .openSession st' =>
    match remOpen with
    | 0 => return []
    | rem' + 1 => do
      match ← ProbOracleComp.query (spec := omSchnorrSpec G F M) (.inr .openSession) with
      | none => return []
      | some (sid, R) =>
        blindSchnorrOmLoop pk a H0 B rem' (openCount + 1) (some (st', .opened sid R))
  | .closeSession sid c' st' =>
    match openCount with
    | 0 => return []
    | c + 1 => do
      match ← ProbOracleComp.query (spec := omSchnorrSpec G F M) (.inr (.closeSession sid c')) with
      | none => return []
      | some s' =>
        blindSchnorrOmLoop pk a H0 B remOpen c (some (st', .closed s'))
termination_by 2 * remOpen + openCount

/-- `blindSchnorrOmLoop` issues at most `(2 * remOpen + openCount + 1) * T +
(2 * remOpen + openCount)` oracle queries when `B` makes at most `T` random-oracle queries per
round. -/
public theorem isQueryBounded_blindSchnorrOmLoop {F G Salt M State : Type} [DecidableEq Salt]
    {T : ℕ} (pk : G) (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F)
    {B : BlindSchnorrOnline G Salt M F State} (hB : ∀ c, (B c).IsQueryBounded T)
    (remOpen openCount : ℕ) (st : Option (State × BlindSchnorrReply G F)) :
    (blindSchnorrOmLoop pk a H0 B remOpen openCount st).IsQueryBounded
      ((2 * remOpen + openCount + 1) * T + (2 * remOpen + openCount)) := by
  rw [blindSchnorrOmLoop]
  have hsim : ((B ⟨pk, a, st⟩).simulate (blindSchnorrRoHandler a H0)).IsQueryBounded T :=
    (hB ⟨pk, a, st⟩).simulate fun ⟨a', x⟩ => by
      by_cases ha : a' = a
      · simpa [blindSchnorrRoHandler, ha] using
          IsQueryBounded.query (spec := omSchnorrSpec G F M) (Sum.inl x)
      · simpa [blindSchnorrRoHandler, ha] using
          (OracleComp.IsCostBounded.pure (H0 (a', x)) 1 :
            (pure (H0 (a', x)) : ProbOracleComp (omSchnorrSpec G F M) F).IsQueryBounded 1)
  refine (hsim.bind
    (m := (2 * remOpen + openCount) * T + (2 * remOpen + openCount)) fun resp => ?_).mono (by
      ring_nf
      omega)
  cases resp with
  | forge _ => exact .pure _ _
  | openSession st' =>
    cases remOpen with
    | zero => exact .pure _ _
    | succ rem' =>
      refine ((IsQueryBounded.query (spec := omSchnorrSpec G F M) (.inr .openSession)).bind
        (m := (2 * rem' + (openCount + 1) + 1) * T + (2 * rem' + (openCount + 1))) fun ans =>
          ?_).mono (by
            ring_nf
            omega)
      cases ans with
      | none => exact .pure _ _
      | some p =>
        exact isQueryBounded_blindSchnorrOmLoop pk a H0 hB rem' (openCount + 1)
          (some (st', .opened p.1 p.2))
  | closeSession sid c' st' =>
    cases openCount with
    | zero => exact .pure _ _
    | succ c =>
      refine ((IsQueryBounded.query (spec := omSchnorrSpec G F M)
        (.inr (.closeSession sid c'))).bind
          (m := (2 * remOpen + c + 1) * T + (2 * remOpen + c)) fun ans => ?_).mono (by
            ring_nf
            omega)
      cases ans with
      | none => exact .pure _ _
      | some s' =>
        exact isQueryBounded_blindSchnorrOmLoop pk a H0 hB remOpen c (some (st', .closed s'))
termination_by 2 * remOpen + openCount

/-- Trapdoor-free One-More Schnorr target game for adaptive concurrent `q`-session salted Blind
Schnorr: samples `a <- Salt`, `H0 <- O.toPMF`, `sk <- F^*`, and uniform challenge table
`t <- (G x G x M) -> F`, runs `blindSchnorrOmLoop` with only `pk = sk * g` against
`omSchnorrOracle g sk t`, and checks `omSchnorrWin`. Carries no adversary efficiency class or
reduction efficiency certificate. -/
@[expose] public noncomputable def blindSchnorrOmGame (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {G Salt M State : Type} [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (g : G) (q : ℕ) (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (B : BlindSchnorrOnline G Salt M F State) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (uniformOracle (G × G × M) F).bind fun t =>
          ProbComp.eval
            (((blindSchnorrOmLoop ((sk : F) • g) a H0 B q 0 none).runState
              (omSchnorrOracle g sk t)).run ⟨0, 0, []⟩ >>= fun z =>
                pure (omSchnorrWin g ((sk : F) • g) t z.2.closed z.1))

/-! ### Constant-Adversary Exact Sanity Check -/

private theorem eval_const_schnorr_eq {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (hsurj : Function.Surjective fun k : F => k • g)
    (sk : Fˣ) (R₀ : G) (s₀ : F) :
    ((PMF.uniformOfFintype F).bind fun c =>
      PMF.pure (decide (s₀ • g = R₀ + c • ((sk : F) • g)))) true =
      (Fintype.card F : ENNReal)⁻¹ := by
  classical
  have hpk : (sk : F) • g ≠ 0 := smul_ne_zero sk.ne_zero hg
  obtain ⟨c₀, hc₀⟩ := hsurj (s₀ • g - R₀)
  let cStar : F := (sk : F)⁻¹ * c₀
  have hstar : cStar • ((sk : F) • g) = s₀ • g - R₀ := by
    rw [← mul_smul]
    dsimp only [cStar]
    rw [mul_right_comm, inv_mul_cancel₀ sk.ne_zero, one_mul]
    exact hc₀
  have heq (c : F) : (s₀ • g = R₀ + c • ((sk : F) • g)) ↔ c = cStar := by
    constructor
    · intro h
      have hsub : c • ((sk : F) • g) = cStar • ((sk : F) • g) := by
        rw [hstar, eq_sub_iff_add_eq', ← h]
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, hsub, sub_self])).resolve_right hpk)
    · rintro rfl
      rw [hstar, add_sub_cancel]
  simp_rw [heq]
  rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]

/-- Trapdoor-free sanity witness: when `g != 0` and `k |-> k * g` is surjective, a constant
adversary outputting `[(m0, (R0, s0))]` wins `blindSchnorrOmGame` with exact probability
`1 / |F|` for every `P`, `q`, `O`, `m0`, `R0`, and `s0`. -/
public theorem succProbability_blindSchnorrOmGame_const (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {G Salt M State : Type} [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P q : ℕ}
    (g : G) (hg : g ≠ 0) (hsurj : Function.Surjective fun k : F => k • g)
    (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (m₀ : M) (R₀ : G) (s₀ : F) :
    (Game.succProbability (blindSchnorrOmGame (State := State) F g q O
      fun _ => pure (.forge [(m₀, ⟨R₀, s₀⟩)])) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  have hinner (sk : Fˣ) :
      ((uniformOracle (G × G × M) F).bind fun t =>
        PMF.pure (decide (s₀ • g = R₀ + t ((sk : F) • g, R₀, m₀) • ((sk : F) • g)))) true =
        (Fintype.card F : ENNReal)⁻¹ := by
    let idx : G × G × M := ((sk : F) • g, R₀, m₀)
    have hmap : (uniformOracle (G × G × M) F).map (fun t => t idx) = PMF.uniformOfFintype F :=
      Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : G × G × M => F) idx
    have hrew : ((uniformOracle (G × G × M) F).bind fun t =>
        PMF.pure (decide (s₀ • g = R₀ + t idx • ((sk : F) • g)))) =
        ((uniformOracle (G × G × M) F).map (fun t => t idx)).bind fun c =>
          PMF.pure (decide (s₀ • g = R₀ + c • ((sk : F) • g))) := by
      rw [PMF.bind_map]
      rfl
    rw [hrew, hmap]
    exact eval_const_schnorr_eq g hg hsurj sk R₀ s₀
  have hloop (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F) (sk : Fˣ)
      (t : (G × G × M) → F) :
      ProbComp.eval (((blindSchnorrOmLoop ((sk : F) • g) a H0
          (fun _ => pure (BlindSchnorrQuery.forge (State := State) [(m₀, ⟨R₀, s₀⟩)]))
            q 0 none).runState
            (omSchnorrOracle g sk t)).run ⟨0, 0, []⟩ >>= fun z =>
              pure (omSchnorrWin g ((sk : F) • g) t z.2.closed z.1)) =
        PMF.pure (decide (s₀ • g = R₀ + t ((sk : F) • g, R₀, m₀) • ((sk : F) • g))) := by
    rw [blindSchnorrOmLoop]
    simp only [simulate_pure, runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure,
      omSchnorrWin, List.length_singleton, List.map_cons, List.map_nil, List.nodup_singleton,
      Fin.forall_fin_one, Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, true_and]
  have heq : (blindSchnorrOmGame (State := State) F g q O
      fun _ => pure (.forge [(m₀, ⟨R₀, s₀⟩)])) true = (Fintype.card F : ENNReal)⁻¹ := by
    unfold blindSchnorrOmGame
    simp_rw [hloop, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Closed positive sanity witness for `blindSchnorrOmGame` on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BlindSchnorrDomain (BitString 8) (ZMod 257) Unit) (ZMod 257) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    (0 : ℝ) < (Game.succProbability (blindSchnorrOmGame (State := Unit) (ZMod 257)
      (1 : ZMod 257) 1 O fun _ => pure (.forge [((), ⟨0, 0⟩)])) : ℝ) := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O
  rw [succProbability_blindSchnorrOmGame_const (ZMod 257) (1 : ZMod 257) one_ne_zero
    (fun y => ⟨y, by simp [smul_eq_mul]⟩) O () 0 0, ZMod.card 257]
  norm_num

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
