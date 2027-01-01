/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Defs
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.Product.Reindex

/-!
# Coin-Tree Sampling and `ROMSignature.Forger` Adapter for Salted Schnorr

Provides the `(a, pk)`-slice embedding `sliceHashPoint`, a closed `ProbComp` sampler `sampleCoins`
for `ProbOracleComp.Coins` (matching `ProbOracleComp.coinLaw`), and the adapter turning an adaptive
`q`-signing-query `SchnorrOnline` adversary into an explicit-coin `ROMSignature.Forger` on the
`(a, pk)`-slice against a fixed ambient oracle `H0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSchnorr.sliceHashPoint`: embedding `(m, R) |-> (R, m)` aligning
  `SigmaProtocol.fiatShamir` with the `(a, pk)`-slice of `SchnorrDomain`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.forgerSpecFintype`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.sampleCoins`: pointwise `Fintype` witness for `ForgerSpec` and
  closed `ProbComp` sampler for `ProbOracleComp.Coins`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.toForgerLoop`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.routeSlice`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.sliceForger`: adapter into `ROMSignature.Forger` on the
  `(a, pk)`-slice against a fixed ambient oracle `H0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.eval_sampleCoins`: `sampleCoins` implements `coinLaw`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.isCostBounded_toForgerLoop_hash`: hash-cost bound
  `(rem + 1) * T` for `toForgerLoop`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.callBounded_sliceForger`: `sliceForger` makes at most `q`
  signing calls and `(q + 1) * T` hash calls.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols

/-! ### Slice Embedding and Coin-Tree Sampling -/

/-- Embedding `(m, R) |-> (R, m)` matching `SigmaProtocol.fiatShamir` to the `(a, pk)`-slice
`G x M` of `SchnorrDomain Salt G M = Salt x G x (G x M)`. -/
@[expose] public def sliceHashPoint (M G : Type) : (M × G) ↪ (G × M) :=
  (Equiv.prodComm M G).toEmbedding

/-- Pointwise `Fintype` witness on the reply types of `ROMSignature.ForgerSpec` when both
signatures and digests are finite. -/
@[expose, instance_reducible] public def forgerSpecFintype {M Query Sig Digest : Type}
    [Fintype Sig] [Fintype Digest] :
    (r : M ⊕ Query) → Fintype (ROMSignature.ForgerSpec M Query Sig Digest r)
  | .inl _ => inferInstanceAs (Fintype Sig)
  | .inr _ => inferInstanceAs (Fintype Digest)

/-- Closed `ProbComp` sampler for the finite private coin tree `ProbOracleComp.Coins prog`. -/
@[expose] public noncomputable def sampleCoins {Query α : Type} {spec : Query → Type}
    [∀ q, Fintype (spec q)] :
    (prog : ProbOracleComp spec α) → ProbComp (ProbOracleComp.Coins prog)
  | .pure _ => pure PUnit.unit
  | .liftBind q cont =>
    match q with
    | .inl k => do
      let c ← ProbComp.unifFin k
      let ω ← sampleCoins (cont c)
      return ⟨c, ω⟩
    | .inr q =>
      (Equiv.piCongrLeft (fun y => ProbOracleComp.Coins (cont y))
        (Fintype.equivFin (spec q)).symm) <$>
        OracleComp.pi (fun i => sampleCoins (cont ((Fintype.equivFin (spec q)).symm i)))

/-- `sampleCoins prog` evaluates to `ProbOracleComp.coinLaw prog`. -/
public theorem eval_sampleCoins {Query α : Type} {spec : Query → Type}
    [∀ q, Fintype (spec q)] (prog : ProbOracleComp spec α) :
    ProbComp.eval (sampleCoins prog) = ProbOracleComp.coinLaw prog := by
  induction prog with
  | pure a =>
    change ProbComp.eval (pure PUnit.unit) = ProbOracleComp.coinLaw (pure a)
    simp
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      rw [ProbOracleComp.coinLaw_liftBind_inl]
      change ProbComp.eval (ProbComp.unifFin k >>= fun c =>
        sampleCoins (cont c) >>= fun ω =>
          pure (⟨c, ω⟩ : (c : Fin (k + 1)) × ProbOracleComp.Coins (cont c))) = _
      rw [ProbComp.eval_bind, ProbComp.eval_unifFin]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      rw [ProbComp.eval_bind, ih c, ← PMF.bind_pure_comp]
      simp only [ProbComp.eval_pure, Function.comp_def]
    | inr q =>
      let e := (Fintype.equivFin (spec q)).symm
      let P := fun y : spec q => ProbOracleComp.Coins (cont y)
      rw [ProbOracleComp.coinLaw_liftBind_inr]
      change ProbComp.eval ((⇑(Equiv.piCongrLeft P e)) <$>
        OracleComp.pi (fun i => sampleCoins (cont (e i)))) = _
      rw [ProbComp.eval_map, ProbComp.eval_pi]
      simp_rw [ih]
      have hre := Probability.PMF.pi_map_piCongrLeft_symm
        (fun y : spec q => ProbOracleComp.coinLaw (cont y)) e
      rw [← hre, PMF.map_comp]
      simpa only [P, Equiv.self_comp_symm] using PMF.map_id _

/-! ### Adapter to `ROMSignature.Forger` -/

section Adapter

variable {Salt G M State : Type} {p : ℕ}

/-- Convert the adaptive `rem`-signing-query loop of `B` into a `ProbOracleComp` over
`ROMSignature.ForgerSpec` on the full oracle domain `SchnorrDomain Salt G M`. If `B` requests an
extra signature once `rem = 0`, return the dummy candidate `(m, (0, 0))` so no `Nonempty M`
assumption is required. -/
@[expose] public def toForgerLoop [Zero G] (a : Salt) (pk : G)
    (B : SchnorrOnline Salt G M State p) :
    ℕ → Option (State × SchnorrSig G p) →
      ProbOracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
        (M × (G × ZMod p))
  | rem, st => do
    let resp ← ProbOracleComp.simulate
      (fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
        (.inr d))
      (B ⟨a, pk, st⟩)
    match resp with
    | .forge m sig => return (m, (sig.commit, sig.response))
    | .sign m st' =>
      match rem with
      | 0 => return (m, (0, 0))
      | rem' + 1 =>
        let (R, z) ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
          (.inl m)
        toForgerLoop a pk B rem' (some (st', ⟨R, z⟩))

private theorem isCostBounded_toForgerLoop_signing [Zero G] (a : Salt) (pk : G)
    (B : SchnorrOnline Salt G M State p) :
    ∀ (rem : ℕ) (st : Option (State × SchnorrSig G p)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.signingCost)
        (toForgerLoop a pk B rem st) rem
  | rem, st => by
    unfold toForgerLoop
    have hsim := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 0) (cost' := ROMSignature.signingCost)
      (handler := fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) (.inr d))
      (fun d => OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost) (.inr (.inr d)))
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero
        (fun | .inl _ => rfl | .inr _ => rfl) (B ⟨a, pk, st⟩))
    refine (hsim.bind (m := rem) fun resp => ?_).mono (by omega)
    cases resp with
    | forge _ _ => exact .pure _ rem
    | sign m st' =>
      cases rem with
      | zero => exact .pure _ 0
      | succ rem' =>
        have hq := OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost)
          (spec := probOracleSpec
            (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)))
          (.inr (.inl m))
        exact (hq.bind fun (R, z) =>
          isCostBounded_toForgerLoop_signing a pk B rem' (some (st', ⟨R, z⟩))).mono (by
            simp [ROMSignature.signingCost, Nat.add_comm])

/-- `toForgerLoop a pk B rem st` makes at most `(rem + 1) * T` hash calls whenever `B` makes at
most `T` oracle queries per round. -/
public theorem isCostBounded_toForgerLoop_hash [Zero G] {T : ℕ} (a : Salt) (pk : G)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × SchnorrSig G p)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost)
        (toForgerLoop a pk B rem st) ((rem + 1) * T)
  | rem, st => by
    unfold toForgerLoop
    have hsim := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 1) (cost' := ROMSignature.hashCost)
      (handler := fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) (.inr d))
      (fun d => OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost) (.inr (.inr d)))
      (hB ⟨a, pk, st⟩)
    refine (hsim.bind (m := rem * T) fun resp => ?_).mono (by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
    cases resp with
    | forge _ _ => exact .pure _ (rem * T)
    | sign m st' =>
      cases rem with
      | zero => exact .pure _ (0 * T)
      | succ rem' =>
        have hq := OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost)
          (spec := probOracleSpec
            (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)))
          (.inr (.inl m))
        exact (hq.bind fun (R, z) =>
          isCostBounded_toForgerLoop_hash a pk hB rem' (some (st', ⟨R, z⟩))).mono (by
            simp [ROMSignature.hashCost])

/-- Route full-domain `ForgerSpec` calls onto the `(a, pk)`-slice: signing calls pass through,
in-slice hash calls query the slice oracle `G x M`, and out-of-slice hash calls return `H0`. -/
@[expose] public def routeSlice [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p) :
    (r : M ⊕ SchnorrDomain Salt G M) →
      OracleComp (ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p))
        (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p) r)
  | .inl m =>
    OracleComp.query (spec := ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p)) (Sum.inl m)
  | .inr (a', pk', x) =>
    if a' = a ∧ pk' = pk then
      OracleComp.query (spec := ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p)) (Sum.inr x)
    else pure (H₀ (a', pk', x))

/-- Explicit-coin `ROMSignature.Forger` on the `(a, pk)`-slice obtained by fixing the private coins
of `toForgerLoop a pk B q none` and answering out-of-slice queries with `H0`. -/
@[expose] public noncomputable def sliceForger
    [Zero G] [Fintype G] [DecidableEq Salt] [DecidableEq G] [NeZero p]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p) (q : ℕ)
    (B : SchnorrOnline Salt G M State p) :
    ROMSignature.Forger G M (G × ZMod p) (G × M) (ZMod p) where
  Coins := ProbOracleComp.Coins (toForgerLoop a pk B q none)
  coins := @ProbOracleComp.coinLaw _ _ _ forgerSpecFintype (toForgerLoop a pk B q none)
  forge _ ω :=
    OracleComp.substitute (routeSlice a pk H₀)
      (ProbOracleComp.fixCoins (toForgerLoop a pk B q none) ω)

/-- `sliceForger` makes at most `q` signing calls and `(q + 1) * T` hash calls whenever `B` makes
at most `T` oracle queries per round. -/
public theorem callBounded_sliceForger
    [Zero G] [Fintype G] [DecidableEq Salt] [DecidableEq G] [NeZero p]
    {q T : ℕ} (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    (sliceForger a pk H₀ q B).CallBounded q ((q + 1) * T) := by
  intro _ ω
  dsimp only [sliceForger]
  rw [OracleComp.substitute_eq_interpret]
  refine ⟨?_, ?_⟩
  · refine (ProbOracleComp.isCostBounded_fixCoins
      (isCostBounded_toForgerLoop_signing a pk B q none) ω).interpret fun r => ?_
    rcases r with m | ⟨a', pk', x⟩
    · exact OracleComp.IsCostBounded.query (Sum.inl m)
    · dsimp only [routeSlice]
      split_ifs
      · exact OracleComp.IsCostBounded.query (Sum.inr x)
      · exact .pure _ 0
  · refine (ProbOracleComp.isCostBounded_fixCoins
      (isCostBounded_toForgerLoop_hash a pk hB q none) ω).interpret fun r => ?_
    rcases r with m | ⟨a', pk', x⟩
    · exact OracleComp.IsCostBounded.query (Sum.inl m)
    · dsimp only [routeSlice]
      split_ifs
      · exact OracleComp.IsCostBounded.query (Sum.inr x)
      · exact .pure _ 1

end Adapter

end Cslib.Crypto.AIROM.SaltedSchnorr
