/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo

/-!
# Signer-Anonymity Interface, Signing Oracle, and Games for Salted RingCT

Defines the two-stage salted RingCT signer-anonymity request/challenge/adversary types, the
oracle-querying honest MLSAG signer (`mlsagSignOracle`, `2 * n` queries), the signer-anonymity
experiment and game (`ringCTAnonExp`, `ringCTAnonGame`), the zero-knowledge transcript simulator
(`programRing`, `simCtx`, `runSimAnon`), and the trapdoor-free `BF-ROM` DDH target game
(`ringCTDDHGame`, guarded to unfixed salts `a ∉ O.fixed.image Prod.fst`).
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Anonymity Interface, Honest Signing Oracle, and Games -/

/-- Signer-anonymity challenge request: two candidate signer indices `(i0, i1)`, committed ring
amounts, output commitments, fee, message, and balance blinding scalars `(z0, z1)`. -/
public structure RingCTAnonReq (G M : Type) (q n k : ℕ) where
  /-- First candidate signer index (`side = false`). -/
  i0 : Fin n
  /-- Second candidate signer index (`side = true`). -/
  i1 : Fin n
  /-- Input ring Pedersen commitments. -/
  comms : Fin n → G
  /-- Output Pedersen commitments. -/
  outs : Fin k → G
  /-- Public fee. -/
  fee : ZMod q
  /-- Transaction message. -/
  msg : M
  /-- Balance blinding scalar for candidate `i0`. -/
  z0 : ZMod q
  /-- Balance blinding scalar for candidate `i1`. -/
  z1 : ZMod q

/-- Per-stage challenge passed to a signer-anonymity adversary. -/
public structure RingCTAnonChallenge (Salt G : Type) (q n : ℕ) (State : Type) where
  /-- Public per-epoch salt. -/
  salt : Salt
  /-- Ring public keys `pks i = x i • g`. -/
  pks : Fin n → G
  /-- Saved state and challenge signature from stage 1, if any. -/
  reply : Option (State × RingCTSig Salt G q n)

/-- Signer-anonymity adversary action: request a challenge signature or output a guess bit. -/
public inductive RingCTAnonQuery (G M State : Type) (q n k : ℕ) where
  /-- Request a challenge signature on `req`, saving `st`. -/
  | sign (req : RingCTAnonReq G M q n k) (st : State)
  /-- Output distinguishing guess `b`. -/
  | guess (b : Bool)

/-- Online signer-anonymity adversary callback. -/
public abbrev RingCTAnonOnline (Salt G M State : Type) (q n k : ℕ) : Type :=
  RingCTAnonChallenge Salt G q n State →
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) (RingCTAnonQuery G M State q n k)

/-- `(S, T)`-`AI-ROM` signer-anonymity adversary type. -/
public abbrev RingCTAnonAdversary (Salt G M State : Type) (q n k S : ℕ) : Type :=
  AIROMAdversary (RingCTDomain Salt G M q n k) G S
    (RingCTAnonChallenge Salt G q n State) (RingCTAnonQuery G M State q n k)

section AnonDefs

variable {q n k : ℕ} {Salt G M State : Type} [Fact q.Prime]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

/-- Validity check on a signer-anonymity request: both candidate indices satisfy the Pedersen
balance equation with their supplied blinding scalars. -/
@[expose] public def ringCTAnonReqValid (g h : G) (req : RingCTAnonReq G M q n k) : Bool :=
  decide (req.comms req.i0 - totalOutComm g req.outs req.fee = req.z0 • h ∧
    req.comms req.i1 - totalOutComm g req.outs req.fee = req.z1 • h)

/-- Helper walking `steps` positions from `start`, recording `c0` (at `(0 - start).val`) and
`cPi` (at `(π - start).val`). -/
@[expose] public def mlsagSignWalk [NeZero n] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start π : Fin n)
    (cStart : ZMod q) :
    ℕ → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) (ZMod q × ZMod q × ZMod q)
  | 0 => pure (cStart, if (0 : Fin n) = start then cStart else 0, if π = start then cStart else 0)
  | j + 1 => do
    let (c, c0, cPi) ← mlsagSignWalk g h e a tx I sK sB start π cStart j
    let idx := start + Fin.ofNat n j
    let coin := tx.ring idx
    let hp ← ProbOracleComp.query (a, .inl coin.pk)
    let ctx : RingCTChalInput G M q n k :=
      ⟨tx, I, sK idx • g + c • coin.pk, sK idx • hp + c • I,
        sB idx • h + c • (coin.comm - totalOutComm g tx.outs tx.fee)⟩
    let raw ← ProbOracleComp.query (a, .inr ctx)
    let c' := e raw
    pure (c', if j + 1 = ((0 : Fin n) - start).val then c' else c0,
      if j + 1 = (π - start).val then c' else cPi)

/-- Honest oracle-querying salted MLSAG signer (`2 * n` random-oracle queries). -/
@[expose] public noncomputable def mlsagSignOracle [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (tx : RingCTTx G M q n k) (π : Fin n) (x z : ZMod q) :
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) (RingCTSig Salt G q n) := do
  let uK ← ProbOracleComp.sample ($ᵗ ZMod q)
  let uB ← ProbOracleComp.sample ($ᵗ ZMod q)
  let sK ← ProbOracleComp.sample ($ᵗ (Fin n → ZMod q))
  let sB ← ProbOracleComp.sample ($ᵗ (Fin n → ZMod q))
  let hpPi ← ProbOracleComp.query (a, .inl (tx.ring π).pk)
  let I := x • hpPi
  let rawStart ← ProbOracleComp.query (a, .inr ⟨tx, I, uK • g, uK • hpPi, uB • h⟩)
  let (_, c0, cPi) ← mlsagSignWalk g h e a tx I sK sB (π + 1) π (e rawStart) (n - 1)
  pure ⟨a, I, c0, Function.update sK π (uK - cPi * x), Function.update sB π (uB - cPi * z)⟩

omit [Fintype G] [DecidableEq G] in
private theorem run_mlsagSignWalk [NeZero n] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start π : Fin n)
    (cStart : ZMod q) (H : RingCTDomain Salt G M q n k → G) :
    ∀ j < n,
      (mlsagSignWalk g h e a tx I sK sB start π cStart j).run (fun d => pure (H d)) =
      pure
        (mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart j,
         if ((0 : Fin n) - start).val ≤ j then
           mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart
             ((0 : Fin n) - start).val
         else 0,
         if (π - start).val ≤ j then
           mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart
             (π - start).val
         else 0)
  | 0, _ => by
    by_cases h0 : (0 : Fin n) = start <;> by_cases hπ : π = start
    · subst h0; subst hπ; simp [mlsagSignWalk, mlsagWalk]
    · subst h0; simp [mlsagSignWalk, mlsagWalk, hπ]
    · subst hπ; simp [mlsagSignWalk, mlsagWalk, h0, Ne.symm h0]
    · simp [mlsagSignWalk, mlsagWalk, h0, hπ, sub_eq_zero, Ne.symm h0]
  | j + 1, hj => by
    simp only [mlsagSignWalk, run_bind, run_mlsagSignWalk g h e a tx I sK sB start π cStart H j
      (by omega), run_query, run_pure, pure_bind, mlsagWalk, mlsagStep, hashToPoint, hashToChal,
      Fin.ofNat_eq_cast]
    have hupd (m : ℕ) :
        (if j + 1 = m then
            e (H (a, .inr ⟨tx, I, sK (start + Fin.ofNat n j) • g +
                mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart j •
                  (tx.ring (start + Fin.ofNat n j)).pk,
              sK (start + Fin.ofNat n j) • H (a, .inl (tx.ring (start + Fin.ofNat n j)).pk) +
                mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart j • I,
              sB (start + Fin.ofNat n j) • h +
                mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart j •
                  ((tx.ring (start + Fin.ofNat n j)).comm - totalOutComm g tx.outs tx.fee)⟩))
          else if m ≤ j then
            mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart m
          else 0) =
        if m ≤ j + 1 then
          mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start cStart m
        else 0 := by
      by_cases heq : j + 1 = m
      · subst heq; simp [mlsagWalk, mlsagStep, hashToPoint, hashToChal]
      · by_cases hle : m ≤ j
        · simp [heq, hle, show m ≤ j + 1 by omega]
        · simp [heq, hle, show ¬ m ≤ j + 1 by omega]
    simp only [Fin.ofNat_eq_cast] at hupd
    rw [hupd ((0 : Fin n) - start).val, hupd (π - start).val]

namespace Internal

omit [Fintype G] [DecidableEq G] in
/-- Exact law of `mlsagSignOracle` under a fixed oracle `H`. -/
public theorem eval_mlsagSignOracle_eq [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (tx : RingCTTx G M q n k) (π : Fin n) (x z : ZMod q)
    (H : RingCTDomain Salt G M q n k → G) :
    ProbComp.eval ((mlsagSignOracle g h e a tx π x z).run (fun d => pure (H d))) =
    (PMF.uniformOfFintype (ZMod q)).bind fun uK =>
    (PMF.uniformOfFintype (ZMod q)).bind fun uB =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).map fun sB =>
      mlsagSign g h (hashToPoint H) (hashToChal e H) a tx π x z uK uB sK sB := by
  have hn : 0 < n := NeZero.pos n
  simp only [mlsagSignOracle, run_bind, run_sample, run_query, run_pure, pure_bind,
    run_mlsagSignWalk g h e a tx _ _ _ (π + 1) π _ H (n - 1) (by omega),
    show ((0 : Fin n) - (π + 1)).val ≤ n - 1 by omega,
    show (π - (π + 1)).val ≤ n - 1 by omega, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    mlsagSign, mlsagSignChal, hashToPoint, hashToChal, PMF.map, Function.comp_def]

end Internal

omit [Fintype G] [DecidableEq G] in
private theorem isQueryBounded_mlsagSignWalk [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start π : Fin n)
    (cStart : ZMod q) :
    ∀ j : ℕ, (mlsagSignWalk g h e a tx I sK sB start π cStart j).IsQueryBounded (2 * j)
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | j + 1 => by
    refine ((isQueryBounded_mlsagSignWalk g h e a tx I sK sB start π cStart j).bind (m := 2)
      fun _ => ?_).mono (by omega)
    refine ((IsQueryBounded.query _).bind (m := 1) fun _ => ?_).mono (by omega)
    exact (IsQueryBounded.query _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

omit [Fintype G] [DecidableEq G] in
private theorem isQueryBounded_mlsagSignOracle [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (tx : RingCTTx G M q n k) (π : Fin n) (x z : ZMod q) :
    (mlsagSignOracle g h e a tx π x z).IsQueryBounded (2 * n) := by
  have hn : 1 ≤ n := NeZero.pos n
  unfold mlsagSignOracle
  refine ((IsQueryBounded.sample _).bind (m := 2 * n) fun _ => ?_).mono (by omega)
  refine ((IsQueryBounded.sample _).bind (m := 2 * n) fun _ => ?_).mono (by omega)
  refine ((IsQueryBounded.sample _).bind (m := 2 * n) fun _ => ?_).mono (by omega)
  refine ((IsQueryBounded.sample _).bind (m := 2 * n) fun _ => ?_).mono (by omega)
  refine ((IsQueryBounded.query _).bind (m := 2 * n - 1) fun _ => ?_).mono (by omega)
  refine ((IsQueryBounded.query _).bind (m := 2 * (n - 1)) fun _ => ?_).mono (by omega)
  exact ((isQueryBounded_mlsagSignWalk g h e a tx _ _ _ (π + 1) π _ (n - 1)).bind (m := 0)
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Two-stage signer-anonymity experiment (`side = false` signs as `req.i0`, `side = true` signs
as `req.i1`). -/
@[expose] public noncomputable def ringCTAnonExp [Fintype Salt] [Nonempty Salt] [NeZero n]
    (g h : G) (e : G ≃ ZMod q) (side : Bool) (B : RingCTAnonOnline Salt G M State q n k) :
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (Fin n → ZMod q))
  let pks : Fin n → G := fun i => x i • g
  match ← B ⟨a, pks, none⟩ with
  | .guess b => pure b
  | .sign req st =>
    if ringCTAnonReqValid g h req then
      let π := if side then req.i1 else req.i0
      let z := if side then req.z1 else req.z0
      let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
      let σ ← mlsagSignOracle g h e a tx π (x π) z
      match ← B ⟨a, pks, some (st, σ)⟩ with
      | .guess b => pure b
      | .sign _ _ => pure false
    else pure false

/-- `AI-ROM` signer-anonymity game. -/
@[expose] public noncomputable def ringCTAnonGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [NeZero n] {S : ℕ}
    (g h : G) (e : G ≃ ZMod q) (side : Bool)
    (A : RingCTAnonAdversary Salt G M State q n k S) : Game :=
  airomGame (ringCTAnonExp g h e side) A

omit [Fintype G] in
/-- `ringCTAnonExp` makes at most `2 * T + 2 * n` random-oracle queries. -/
public theorem isQueryBounded_ringCTAnonExp [Fintype Salt] [Nonempty Salt] [NeZero n] {T : ℕ}
    (g h : G) (e : G ≃ ZMod q) (side : Bool)
    {B : RingCTAnonOnline Salt G M State q n k} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ringCTAnonExp g h e side B).IsQueryBounded (2 * T + 2 * n) := by
  unfold ringCTAnonExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 2 * n) fun a => ?_).mono (by omega)
  refine ((IsQueryBounded.sample ($ᵗ (Fin n → ZMod q))).bind (m := 2 * T + 2 * n) fun x =>
    ?_).mono (by omega)
  refine ((hB ⟨a, fun i => x i • g, none⟩).bind (m := T + 2 * n) fun resp => ?_).mono (by omega)
  cases resp with
  | guess b => exact OracleComp.IsCostBounded.pure b (T + 2 * n)
  | sign req st =>
    by_cases hv : ringCTAnonReqValid g h req
    · simp only [hv, ↓reduceIte]
      refine ((isQueryBounded_mlsagSignOracle g h e a _ _ _ _).bind (m := T) fun σ => ?_).mono
        (by omega)
      refine (hB ⟨a, fun i => x i • g, some (st, σ)⟩).bind (m := 0) fun r2 => by
        cases r2 <;> exact OracleComp.IsCostBounded.pure _ 0
    · simp only [hv]
      exact OracleComp.IsCostBounded.pure false (T + 2 * n)

/-- Cyclic challenge-oracle programming for zero-knowledge MLSAG simulation. -/
@[expose] public def programRing [DecidableEq M] [NeZero n]
    (ctx : Fin n → RingCTChalInput G M q n k) (c : Fin n → ZMod q)
    (hc : RingCTChalInput G M q n k → ZMod q) : RingCTChalInput G M q n k → ZMod q :=
  fun q0 =>
    match (List.finRange n).find? (fun i => decide (ctx i = q0)) with
    | some i => c (i + 1)
    | none => hc q0

/-- Simulated MLSAG challenge-query context at ring slot `i`. -/
@[expose] public def simCtx (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    (c sK sB : Fin n → ZMod q) (i : Fin n) : RingCTChalInput G M q n k :=
  ⟨tx, I, sK i • g + c i • (tx.ring i).pk, sK i • hp (tx.ring i).pk + c i • I,
    sB i • h + c i • balanceDiff g tx i⟩

namespace Internal

/-- Zero-knowledge cyclic MLSAG simulation of stage 2 on key image `I`. -/
@[expose] public noncomputable def runSimAnon [DecidableEq M] [NeZero n]
    (g h : G) (e : G ≃ ZMod q) (a : Salt) (pks : Fin n → G)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (I : G)
    (B : RingCTAnonOnline Salt G M State q n k) (st : State) (tx : RingCTTx G M q n k) : Game :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun c =>
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sB =>
  let hc' := programRing (simCtx g h hp tx I c sK sB) c hc
  let σ : RingCTSig Salt G q n := ⟨a, I, c 0, sK, sB⟩
  ProbComp.eval ((B ⟨a, pks, some (st, σ)⟩).run (fun d => pure (combineSlice e a H0 hp hc' d))) >>=
    fun r2 => match r2 with | .guess b => PMF.pure b | .sign _ _ => PMF.pure false

end Internal

/-- Trapdoor-free `BF-ROM` DDH target game for salted RingCT signer anonymity: returns `false` on
fixed salts `a ∈ O.fixed.image Prod.fst`, and on unfixed salts embeds a DDH challenge
`(x π* • g, bPt, C)` at a uniformly chosen ring slot `π*` (planting `H_p(a, pks π*) = bPt`) and
runs the ZK-simulated anonymity experiment with key image `C`. -/
@[expose] public noncomputable def ringCTDDHGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ}
    (g h : G) (e : G ≃ ZMod q) (selSide ddhSide : Bool)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
  if a ∈ O.fixed.image Prod.fst then PMF.pure false else
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
  let pks : Fin n → G := fun i => x i • g
  (PMF.uniformOfFintype (Fin n)).bind fun πStar =>
  O.toPMF.bind fun H0 =>
  (PMF.uniformOfFintype (G → G)).bind fun hp0 =>
  (PMF.uniformOfFintype G).bind fun bPt =>
  let hp := Function.update hp0 (pks πStar) bPt
  (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
  (if ddhSide then PMF.uniformOfFintype G else PMF.pure (x πStar • bPt)).bind fun C =>
  ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
    match r1 with
    | .guess _ => PMF.pure false
    | .sign req st =>
      if ringCTAnonReqValid g h req && decide ((if selSide then req.i1 else req.i0) = πStar) then
        let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
        Internal.runSimAnon g h e a pks H0 hp hc C B st tx
      else PMF.pure false

end AnonDefs

end Cslib.Crypto.AIROM.SaltedRingCT
