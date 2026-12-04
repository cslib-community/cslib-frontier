/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Adaptive EUF-CMA security of word-level Camenisch–Lysyanskaya signatures (Scheme A)

Formalizes the interactive asymmetric bilinear LRSW assumption (`LRSWHard`, novel to this library)
over any `DecodablePairingGroupFamily`, the adaptive chosen-message unforgeability game
(`clEufCmaGame`, `CLEufCmaSecure`) for word-level Camenisch–Lysyanskaya Scheme A signatures,
a direct uniform strict-oracle-PPT reduction (`clToLrswAdversary`) proving `LRSWHard.clEufCmaSecure`
with quantitative loss `(Q + 2) / 2 ^ n`, and a direct uniform strict-oracle-PPT reduction
(`dlogToLrswAdversary`) proving that `LRSWHard` implies `PrimeOrderGroupFamily.DiscreteLog` on the
second source group `P.G₁.toFamily` (`LRSWHard.discreteLog`).

## Main definitions

* `Cslib.Crypto.CamenischLysyanskayaSig.LRSWInput`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encLRSWInput`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswOracle`,
  `Cslib.Crypto.CamenischLysyanskayaSig.lrswGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard`: interactive asymmetric bilinear LRSW assumption.
* `Cslib.Crypto.CamenischLysyanskayaSig.CLForger`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSigningOracle`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clEufCmaGame`,
  `Cslib.Crypto.CamenischLysyanskayaSig.CLEufCmaSecure`: adaptive EUF-CMA experiment and security
  predicate for word-level Scheme A.
* `Cslib.Crypto.CamenischLysyanskayaSig.clToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.dlogToLrswAdversary`: uniform strict-oracle-PPT reductions.

## Main results

* `Cslib.Crypto.CamenischLysyanskayaSig.isOraclePPT_clToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.succProbability_clEufCmaGame_le_lrsw`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard.clEufCmaSecure`: efficiency, concrete bound, and
  asymptotic EUF-CMA security under `LRSWHard`.
* `Cslib.Crypto.CamenischLysyanskayaSig.isOraclePPT_dlogToLrswAdversary`,
  `Cslib.Crypto.CamenischLysyanskayaSig.sq_succProbability_discreteLogGame_le_lrsw`,
  `Cslib.Crypto.CamenischLysyanskayaSig.LRSWHard.discreteLog`: `LRSWHard` implies `DiscreteLog`
  on `P.G₁.toFamily`.
-/

public section

namespace Cslib.Crypto.CamenischLysyanskayaSig

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Asymmetric bilinear LRSW interactive assumption -/

/-- Input to an asymmetric bilinear LRSW adversary: unary security parameter `n`, group
parameters `d`, and public key elements `X = x • g₁`, `Y = y • g₁` in `G₁`. -/
structure LRSWInput (P : PairingGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Public key element `X = x • g₁ ∈ G₁`. -/
  pubX : P.G₁.Carrier groupParameters
  /-- Public key element `Y = y • g₁ ∈ G₁`. -/
  pubY : P.G₁.Carrier groupParameters

/-- Encoding of `LRSWInput` as `(n, (d, encode X, encode Y))` via `encCLPK`. -/
@[expose] def encLRSWInput (P : PairingGroupFamily) : LRSWInput P ↪ List Bool where
  toFun inp :=
    encProd encUnary (encCLPK P)
      (inp.secParam, inp.groupParameters,
        P.G₁.encode inp.groupParameters inp.pubX,
        P.G₁.encode inp.groupParameters inp.pubY)
  inj' a b h := by
    have h1 := (encProd encUnary (encCLPK P)).injective h
    rcases a with ⟨na, da, xa, ya⟩
    rcases b with ⟨nb, db, xb, yb⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, hx, hy⟩
    have hxe := P.G₁.encode_injective da hx
    have hye := P.G₁.encode_injective da hy
    subst hxe hye; rfl

/-- Adaptive word-oracle adversary for the asymmetric bilinear LRSW problem. -/
abbrev LRSWAdversary (P : PairingGroupFamily) : Type :=
  LRSWInput P → WordOracleComp Unit (List Bool × List Bool)

/-- Uniform strict-oracle-PPT predicate on `LRSWAdversary`. -/
@[expose] def LRSWAdversary.IsOraclePPT {P : PairingGroupFamily}
    (adversary : LRSWAdversary P) : Prop :=
  IsOraclePPTOn (encLRSWInput P) (encProd encBits encBits) adversary

/-- Exact algebraic LRSW oracle: on canonical message word `msg` decoding to `m : ZMod q`, sample a
uniform unit `u : (ZMod q)ˣ`, return `encodeSig (sign sk m (u • g₀))`, and record `m`. Non-canonical
queries receive `[]` without updating the query log. -/
@[expose] noncomputable def lrswOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    match decodeMsg P.G₀ d req.2 with
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun (u : (ZMod (P.G₀.order d))ˣ) =>
        (encodeSig P d (sign sk m ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)), m :: queried)
    | none => PMF.pure ([], queried)

/-- Exact algebraic LRSW experiment: draw `d ← setup n` and independent uniform `x, y : ZMod q`, run
`adversary` with oracle access to `lrswOracle`, and accept when it outputs a canonical fresh message
`m` and a canonical signature `σ` with `σ.a ≠ 0` and `σ = sign ⟨x, y⟩ m σ.a`. -/
@[expose] noncomputable def lrswGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : LRSWAdversary P.toPairingGroupFamily)
    (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let y ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
  let inp : LRSWInput P.toPairingGroupFamily :=
    ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
  let ⟨⟨msg, sig⟩, queried⟩ ←
    ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk) (adversary inp) []
  match decodeMsg P.G₀ d msg, decodeSig P d sig with
  | some m, some σ =>
    return decide (m ∉ queried ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a)
  | _, _ => return false

/-- Asymmetric bilinear LRSW interactive hardness assumption over a `DecodablePairingGroupFamily`
and setup law `setup`: every uniform strict-oracle-PPT adversary has negligible winning probability
in `lrswGame`. This assumption is novel to this library; it implies `DiscreteLog` on
`P.G₁.toFamily` (`LRSWHard.discreteLog`). -/
def LRSWHard (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : LRSWAdversary P.toPairingGroupFamily, adversary.IsOraclePPT →
    Negligible fun n => Game.succProbability (lrswGame P setup adversary n)

/-! ### Word-level adaptive EUF-CMA experiment for Scheme A -/

/-- Adaptive chosen-message word forger for Camenisch–Lysyanskaya Scheme A. -/
abbrev CLForger (P : PairingGroupFamily) : Type :=
  ℕ → (P.G₀.Desc × List Bool × List Bool) → WordOracleComp Unit (List Bool × List Bool)

/-- Uniform strict-oracle-PPT predicate on `CLForger`. -/
@[expose] def CLForger.IsOraclePPT {P : PairingGroupFamily} (forger : CLForger P) : Prop :=
  IsOraclePPTOn (encProd encUnary (encCLPK P)) (encProd encBits encBits)
    (fun p => forger p.1 p.2)

/-- Stateful word-level signing oracle for Scheme A: signs canonical messages via `clSignWord` and
logs the queried message word; answers non-canonical queries with `[]` without logging. -/
@[expose] noncomputable def clSigningOracle (P : PairingGroupFamily) (n : ℕ)
    (sk : P.G₀.Desc × ℕ × ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queried =>
    if isValidMsg P.G₀ sk.1 req.2 then do
      let sig ← clSignWord P n sk req.2
      return (sig, req.2 :: queried)
    else
      return ([], queried)

/-- Adaptive EUF-CMA experiment for word-level Camenisch–Lysyanskaya Scheme A: sample
`d ← setupGen`, sample `(pk, sk) ← clKeyGenWord`, run `forger` with oracle access to
`clSigningOracle`, and accept when it outputs a valid forgery on an unqueried message. -/
@[expose] noncomputable def clEufCmaGame (P : DecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (n : ℕ) : Game := do
  let d ← ProbComp.eval (setupGen n)
  let ⟨pk, sk⟩ ← ProbComp.eval (clKeyGenWord P.toPairingGroupFamily n d)
  let ⟨⟨msg, sig⟩, queried⟩ ← ProbComp.eval
    ((ProbOracleComp.runState (forger n pk)
      (clSigningOracle P.toPairingGroupFamily n sk)).run [])
  return !queried.contains msg && clVerifyWord P pk msg sig

/-- Adaptive existential unforgeability under chosen-message attack (EUF-CMA) for word-level
Camenisch–Lysyanskaya Scheme A signatures. -/
@[expose] def CLEufCmaSecure (P : DecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) : Prop :=
  ∀ forger : CLForger P.toPairingGroupFamily, forger.IsOraclePPT →
    Negligible fun n => Game.succProbability (clEufCmaGame P setupGen forger n)

/-! ### Direct uniform strict-oracle-PPT reduction from EUF-CMA to LRSW -/

/-- Direct reduction turning a word-level Scheme A forger into an `LRSWAdversary`. -/
@[expose] def clToLrswAdversary (P : PairingGroupFamily) (forger : CLForger P) :
    LRSWAdversary P :=
  fun inp =>
    forger inp.secParam (inp.groupParameters,
      P.G₁.encode inp.groupParameters inp.pubX,
      P.G₁.encode inp.groupParameters inp.pubY)

/-- `clToLrswAdversary` preserves uniform strict-oracle-PPT efficiency. -/
theorem isOraclePPT_clToLrswAdversary (P : PairingGroupFamily) {forger : CLForger P}
    (hF : forger.IsOraclePPT) :
    (clToLrswAdversary P forger).IsOraclePPT := by
  have hprep : ComputableInPolyTime
      (fun inp : LRSWInput P =>
        (inp.secParam, inp.groupParameters,
          P.G₁.encode inp.groupParameters inp.pubX,
          P.G₁.encode inp.groupParameters inp.pubY))
      (encLRSWInput P) (encProd encUnary (encCLPK P)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact hF.preprocess hprep

/-! ### Adaptive oracle coupling and exact simulation hops -/

/-- Adaptive statistical-distance bound for replacing one stateful PMF oracle by another across a
`Q`-query-bounded `WordOracleComp`. -/
private theorem closeTo_runWith_oracle {β S : Type}
    {o₁ o₂ : Unit × List Bool → StateT S PMF (List Bool)} {ε : ℝ≥0∞}
    (hstep : ∀ req s, CloseTo (o₁ req s) (o₂ req s) ε)
    {comp : WordOracleComp Unit β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S) :
    CloseTo (ProbOracleComp.runWith o₁ comp s) (ProbOracleComp.runWith o₂ comp s) (Q * ε) := by
  induction hQ generalizing s with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    cases q with
    | inl k =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        Sum.elim_inl, add_zero]
      exact CloseTo.bind_right _ fun res _ => ih res.1 res.2
    | inr req =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        Sum.elim_inr]
      have hbind := (hstep req s).bind fun res _ => ih res.1 res.2
      have hadd : ε + (n : ℝ≥0∞) * ε = ((n + 1 : ℕ) : ℝ≥0∞) * ε := by
        push_cast; ring
      exact hadd ▸ hbind

/-- Exact-uniform version of `clSigningOracle` logging message words. -/
private noncomputable def clIdealWordOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (List Bool)) PMF (List Bool) :=
  fun queried =>
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    if isValidMsg P.G₀ d req.2 then
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun (u : (ZMod (P.G₀.order d))ˣ) =>
        (encodeSig P d (sign sk (ofBits req.2 : ZMod (P.G₀.order d))
          ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)), req.2 :: queried)
    else
      PMF.pure ([], queried)

/-- One step of `clSigningOracle` is within `1 / 2 ^ n` of `clIdealWordOracle`. -/
private theorem closeTo_clSigningOracle_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x y : ℕ) (req : Unit × List Bool) (queried : List (List Bool)) :
    CloseTo (ProbComp.eval (clSigningOracle P n (d, x, y) req queried))
      (clIdealWordOracle P d ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩ req queried)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold clSigningOracle clIdealWordOracle
  by_cases hv : isValidMsg P.G₀ d req.2 = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, eval_clSignWord_eq,
      PMF.bind_map]
    have h := (closeTo_sampleNonzeroExp_units P.G₀ n d).map
      (fun r => (encodeSig P d (sign ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩
        (ofBits req.2 : ZMod (P.G₀.order d)) (r • P.G₀.generator d)), req.2 :: queried))
    simp only [PMF.map_comp, Function.comp_def] at h
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using h
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Projecting the word query log of `clIdealWordOracle` via `filterMap (decodeMsg P.G₀ d)` yields
exact `lrswOracle` execution. -/
private theorem map_runWith_clIdeal_eq_lrsw (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) {β : Type} (comp : WordOracleComp Unit β)
    (queried : List (List Bool)) :
    (ProbOracleComp.runWith (clIdealWordOracle P d sk) comp queried).map
        (fun (a, s) => (a, s.filterMap (decodeMsg P.G₀ d))) =
      ProbOracleComp.runWith (lrswOracle P d sk) comp (queried.filterMap (decodeMsg P.G₀ d)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ProbOracleComp.runWith_map_state (clIdealWordOracle P d sk) (lrswOracle P d sk)
    (List.filterMap (decodeMsg P.G₀ d)) (fun req s => ?_) comp queried
  unfold clIdealWordOracle lrswOracle
  by_cases hv : isValidMsg P.G₀ d req.2 = true
  · have hdec : decodeMsg P.G₀ d req.2 = some (ofBits req.2 : ZMod (P.G₀.order d)) := by
      simp [decodeMsg, hv]
    simp only [hv, ↓reduceIte, hdec, PMF.map_comp, Function.comp_def, List.filterMap_cons]
  · have hdec : decodeMsg P.G₀ d req.2 = none := by simp [decodeMsg, hv]
    simp only [hv, Bool.false_eq_true, ↓reduceIte, hdec]
    simp [PMF.map]

/-- Acceptance predicate equivalence between word-level verification/log check and algebraic
LRSW winning condition. -/
private theorem clWin_iff_lrswWin (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (msg sig : List Bool) (queried : List (List Bool)) :
    (!queried.contains msg &&
        clVerifyWord P (encodePK P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig) =
      match decodeMsg P.G₀ d msg, decodeSig P d sig with
      | some m, some σ =>
        decide (m ∉ queried.filterMap (decodeMsg P.G₀ d) ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a)
      | _, _ => false := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnot, hver⟩ := h
    obtain ⟨m, σ, hm, hσ, hv⟩ := (clVerifyWord_iff_verify P d _ msg sig).mp hver
    obtain ⟨ha, hsign⟩ := ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
      (pair_nondegenerate P.toPairingGroupFamily d) sk m σ).mp hv
    rw [hm, hσ, decide_eq_true_iff]
    refine ⟨?_, ha, hsign⟩
    intro hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨msg', hmem', hm'⟩
    have heq := decodeMsg_injective P.G₀ d hm' hm
    subst heq
    exact absurd (List.contains_iff_mem.mpr hmem') (Bool.eq_false_iff.mp hnot)
  · intro h
    cases hm : decodeMsg P.G₀ d msg with
    | none => simp [hm] at h
    | some m =>
      cases hσ : decodeSig P d sig with
      | none => simp [hm, hσ] at h
      | some σ =>
        simp only [hm, hσ, decide_eq_true_eq] at h
        obtain ⟨hfresh, ha, hsign⟩ := h
        have hv : (toParams P.toPairingGroupFamily d).Verify
            ((toParams P.toPairingGroupFamily d).publicKey sk) m σ :=
          ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
            (pair_nondegenerate P.toPairingGroupFamily d) sk m σ).mpr ⟨ha, hsign⟩
        have hver : clVerifyWord P (encodePK P.toPairingGroupFamily d
            ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig = true :=
          (clVerifyWord_iff_verify P d _ msg sig).mpr ⟨m, σ, hm, hσ, hv⟩
        have hnot : msg ∉ queried := fun hmem =>
          hfresh (List.mem_filterMap.mpr ⟨msg, hmem, hm⟩)
        simp [hnot, hver]

/-- Intermediate game at fixed descriptor `d` and exact secret key `(x, y)` using
`clIdealWordOracle`. -/
private noncomputable def clIdealFixedGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (x y : ZMod (P.G₀.order d)) : Game := do
  let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
  let pk := encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey sk)
  let ⟨⟨msg, sig⟩, queried⟩ ←
    ProbOracleComp.runWith (clIdealWordOracle P.toPairingGroupFamily d sk) (forger n pk) []
  return !queried.contains msg && clVerifyWord P pk msg sig

/-- Replacing `clSigningOracle` by `clIdealWordOracle` at fixed `d` costs at most `Q / 2 ^ n`. -/
private theorem advantage_clReal_idealOracle_fixed (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ X Y : P.G₁.Carrier d,
      (forger n (d, P.G₁.encode d X, P.G₁.encode d Y)).IsQueryBounded Q) :
    Game.advantage
      (do
        let ⟨pk, sk⟩ ← ProbComp.eval (clKeyGenWord P.toPairingGroupFamily n d)
        let ⟨⟨msg, sig⟩, queried⟩ ← ProbComp.eval
          ((ProbOracleComp.runState (forger n pk)
            (clSigningOracle P.toPairingGroupFamily n sk)).run [])
        return !queried.contains msg && clVerifyWord P pk msg sig)
      (do
        let x ← ProbComp.eval (P.G₀.sampleExp n d)
        let y ← ProbComp.eval (P.G₀.sampleExp n d)
        clIdealFixedGame P n d forger (x : ZMod (P.G₀.order d)) (y : ZMod (P.G₀.order d))) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  change Game.advantage ((ProbComp.eval (clKeyGenWord P.toPairingGroupFamily n d)).bind _)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun x =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun y => _) ≤ _
  simp only [clKeyGenWord, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun x =>
    Game.advantage_bind_le_nnreal _ _ _ fun y => ?_
  have hpk : (d, P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)),
      P.G₁.smul (d, y, P.G₁.encode d (P.G₁.generator d))) =
      encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩) := by
    simp [encodePK, toParams, Params.publicKey, P.G₁.smul_encode]
  rw [hpk, ProbOracleComp.eval_runState]
  have hc := closeTo_runWith_oracle (closeTo_clSigningOracle_ideal P.toPairingGroupFamily n d x y)
    (hQ ((x : ZMod (P.G₀.order d)) • P.G₁.generator d)
      ((y : ZMod (P.G₀.order d)) • P.G₁.generator d)) []
  have hadv := Game.coe_advantage_map_le_of_closeTo hc
    (fun res => !res.2.contains res.1.1 && clVerifyWord P
      (encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩)) res.1.1 res.1.2)
  have hcast : (Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (((Q : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]
  rw [hcast] at hadv
  have hadv' := ENNReal.coe_le_coe.mp hadv
  change Game.advantage ((ProbOracleComp.runWith _ _ _).bind fun _ => PMF.pure _)
      ((ProbOracleComp.runWith _ _ _).bind fun _ => PMF.pure _) ≤ _
  simpa only [← PMF.bind_pure_comp, Function.comp_def, encodePK, toParams, Params.publicKey] using
    hadv'

/-- At fixed `d` and uniform `(x, y)`, `clIdealFixedGame` coincides exactly with `lrswGame` run on
`clToLrswAdversary`. -/
private theorem clIdealFixedGame_eq_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily)
    (x y : ZMod (P.G₀.order d)) :
    clIdealFixedGame P n d forger x y =
      (let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
       let inp : LRSWInput P.toPairingGroupFamily :=
         ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
       (ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
         (clToLrswAdversary P.toPairingGroupFamily forger inp) []).bind fun res =>
         match decodeMsg P.G₀ d res.1.1, decodeSig P d res.1.2 with
         | some m, some σ =>
           PMF.pure (decide (m ∉ res.2 ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a))
         | _, _ => PMF.pure false) := by
  dsimp only [clIdealFixedGame]
  have hproj := map_runWith_clIdeal_eq_lrsw P.toPairingGroupFamily d ⟨x, y⟩
    (forger n (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey ⟨x, y⟩))) []
  simp only [List.filterMap_nil] at hproj
  have hinp : clToLrswAdversary P.toPairingGroupFamily forger
      ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩ =
      forger n (encodePK P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).publicKey ⟨x, y⟩)) := rfl
  rw [hinp, ← hproj, PMF.bind_map]
  congr 1; funext ⟨⟨msg, sig⟩, queried⟩
  dsimp only [Function.comp_def]
  rw [clWin_iff_lrswWin P d ⟨x, y⟩ msg sig queried]
  cases decodeMsg P.G₀ d msg <;> cases decodeSig P d sig <;> rfl

/-- Fixed-descriptor comparison between `clEufCmaGame` and `lrswGame`: replacing `clKeyGenWord`
(`2 / 2 ^ n`) and `clSigningOracle` (`Q / 2 ^ n`) changes advantage by at most `(Q + 2) / 2 ^ n`. -/
private theorem advantage_clEufCma_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ X Y : P.G₁.Carrier d,
      (forger n (d, P.G₁.encode d X, P.G₁.encode d Y)).IsQueryBounded Q) :
    Game.advantage
      (do
        let ⟨pk, sk⟩ ← ProbComp.eval (clKeyGenWord P.toPairingGroupFamily n d)
        let ⟨⟨msg, sig⟩, queried⟩ ← ProbComp.eval
          ((ProbOracleComp.runState (forger n pk)
            (clSigningOracle P.toPairingGroupFamily n sk)).run [])
        return !queried.contains msg && clVerifyWord P pk msg sig)
      (do
        let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let y ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
        let inp : LRSWInput P.toPairingGroupFamily :=
          ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
        let ⟨⟨msg, sig⟩, queried⟩ ←
          ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
            (clToLrswAdversary P.toPairingGroupFamily forger inp) []
        match decodeMsg P.G₀ d msg, decodeSig P d sig with
        | some m, some σ =>
          return decide (m ∉ queried ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a)
        | _, _ => return false) ≤
      ((Q : ℝ≥0) + 2) / 2 ^ n := by
  have h1 := advantage_clReal_idealOracle_fixed P n d forger hQ
  have h2 := P.G₀.advantage_bind_sampleExp_pair_le n d (clIdealFixedGame P n d forger)
  have h3 : (do
        let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let y ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        clIdealFixedGame P n d forger x y) =
      (do
        let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let y ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
        let inp : LRSWInput P.toPairingGroupFamily :=
          ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
        let ⟨⟨msg, sig⟩, queried⟩ ←
          ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
            (clToLrswAdversary P.toPairingGroupFamily forger inp) []
        match decodeMsg P.G₀ d msg, decodeSig P d sig with
        | some m, some σ =>
          return decide (m ∉ queried ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a)
        | _, _ => return false) := by
    congr 1; funext x; congr 1; funext y
    exact clIdealFixedGame_eq_lrsw_fixed P n d forger x y
  rw [← h3]
  calc Game.advantage _ _
      ≤ (Q : ℝ≥0) / 2 ^ n + 2 / 2 ^ n := (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)
    _ = ((Q : ℝ≥0) + 2) / 2 ^ n := by rw [add_div]

/-- Support-restricted bind monotonicity for `Game.advantage`. -/
private theorem advantage_bind_le_on_support {α : Type} (μ : PMF α) (f g : α → Game) (ε : ℝ≥0)
    (h : ∀ a ∈ μ.support, Game.advantage (f a) (g a) ≤ ε) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ ε := by
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  exact CloseTo.bind_right μ fun a ha =>
    Game.closeTo_iff_coe_advantage_le.mpr (ENNReal.coe_le_coe.mpr (h a ha))

/-- Concrete adaptive EUF-CMA security bound reducing to `lrswGame`: for any `Q`-query-bounded
forger at parameter `n`, the EUF-CMA success probability exceeds the LRSW success probability of
`clToLrswAdversary` by at most `(Q + 2) / 2 ^ n`. -/
theorem succProbability_clEufCmaGame_le_lrsw (P : DecodablePairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (forger : CLForger P.toPairingGroupFamily) (n Q : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support, ∀ X Y : P.G₁.Carrier d,
      (forger n (d, P.G₁.encode d X, P.G₁.encode d Y)).IsQueryBounded Q) :
    Game.succProbability (clEufCmaGame P setupGen forger n) ≤
      Game.succProbability
        (lrswGame P (fun m => ProbComp.eval (setupGen m))
          (clToLrswAdversary P.toPairingGroupFamily forger) n) +
        ((Q : ℝ≥0) + 2) / 2 ^ n := by
  have hadv : Game.advantage (clEufCmaGame P setupGen forger n)
      (lrswGame P (fun m => ProbComp.eval (setupGen m))
        (clToLrswAdversary P.toPairingGroupFamily forger) n) ≤ ((Q : ℝ≥0) + 2) / 2 ^ n :=
    advantage_bind_le_on_support _ _ _ _ fun d hd =>
      advantage_clEufCma_lrsw_fixed P n d forger (hQ d hd)
  exact Game.succProbability_le_add_of_advantage_le hadv

/-- Uniform polynomial query-count bound for an oracle-PPT `CLForger` under a polynomially
length-bounded setup generator. -/
private theorem exists_poly_query_bound_cl (P : PairingGroupFamily)
    {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    {forger : CLForger P} (hF : forger.IsOraclePPT) :
    ∃ cq kq : ℕ, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ X Y : P.G₁.Carrier d,
        (forger n (d, P.G₁.encode d X, P.G₁.encode d Y)).IsQueryBounded
          (cq * (n + 1) ^ kq) := by
  obtain ⟨cd, kd, hdl⟩ := hdesc
  obtain ⟨cg, kg, hgl⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cf, kf, hfl⟩ := hF.query_bounds
  have hpoly : PolynomiallyBounded (fun n =>
      cf * (2 * n + 4 * (cd * (n + 1) ^ kd) +
        16 * (cg * (cd * (n + 1) ^ kd + 1) ^ kg) + 12) ^ kf) := by
    fun_prop
  obtain ⟨cq, kq, hck⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨cq, kq, fun n d hd X Y => ?_⟩
  have hdl' : (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd := hdl n d hd
  have hdl1 : (P.G₀.encDesc d).length + 1 ≤ cd * (n + 1) ^ kd + 1 := Nat.succ_le_succ hdl'
  have hx : (P.G₁.encode d X).length ≤ cg * (cd * (n + 1) ^ kd + 1) ^ kg :=
    (hgl d X).trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hdl1 kg))
  have hy : (P.G₁.encode d Y).length ≤ cg * (cd * (n + 1) ^ kd + 1) ^ kg :=
    (hgl d Y).trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hdl1 kg))
  have hin : (encProd encUnary (encCLPK P) (n, d, P.G₁.encode d X, P.G₁.encode d Y)).length + 1 ≤
      2 * n + 4 * (cd * (n + 1) ^ kd) + 16 * (cg * (cd * (n + 1) ^ kd + 1) ^ kg) + 12 := by
    enc_len
  exact (hfl (n, d, P.G₁.encode d X, P.G₁.encode d Y)).1.mono
    ((Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hin kf)).trans (hck n))

/-- Step toward adaptive EUF-CMA security of word-level Camenisch–Lysyanskaya Scheme A signatures:
for any `DecodablePairingGroupFamily` `P` and polynomially length-bounded setup generator
`setupGen`, `LRSWHard` implies `CLEufCmaSecure P setupGen`. -/
theorem LRSWHard.clEufCmaSecure (P : DecodablePairingGroupFamily)
    {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    (hLRSW : LRSWHard P fun n => ProbComp.eval (setupGen n)) :
    CLEufCmaSecure P setupGen := by
  intro forger hF
  obtain ⟨cq, kq, hQ⟩ := exists_poly_query_bound_cl P.toPairingGroupFamily hdesc hF
  have hred := hLRSW (clToLrswAdversary P.toPairingGroupFamily forger)
    (isOraclePPT_clToLrswAdversary P.toPairingGroupFamily hF)
  have hgeo : Negligible fun n => (1 / 2 : ℝ≥0) ^ n :=
    negligible_geometric (by norm_num)
  have hpow : Negligible fun n => (1 : ℝ≥0) / 2 ^ n :=
    negligible_of_le hgeo fun n => by rw [div_pow, one_pow]
  have hloss : Negligible fun n => (((cq * (n + 1) ^ kq : ℕ) : ℝ≥0) + 2) / 2 ^ n := by
    have h1 : Negligible fun n => ((cq * (n + 1) ^ kq : ℕ) : ℝ≥0) / 2 ^ n :=
      negligible_of_le (hpow.mul_polynomiallyBounded (p := fun n => cq * (n + 1) ^ kq)
        (by fun_prop)) fun n => by simp [div_eq_mul_inv, mul_comm]
    have h2 : Negligible fun n => (2 : ℝ≥0) / 2 ^ n :=
      negligible_of_le (hpow.const_mul 2) fun n => by simp [div_eq_mul_inv]
    exact negligible_of_le (h1.add h2) fun n => by rw [add_div]; rfl
  exact negligible_of_le (hred.add hloss) fun n =>
    succProbability_clEufCmaGame_le_lrsw P setupGen forger n (cq * (n + 1) ^ kq) (hQ n)

/-! ### Relation to standard DiscreteLog (`LRSWHard.discreteLog`) -/

/-- Direct zero-query reduction from `DiscreteLog` in `P.G₁.toFamily` to `LRSWHard`: run the
discrete-log solver independently on `X` and `Y` and forge a valid tuple on message `0`. -/
@[expose] noncomputable def dlogToLrswAdversary (P : PairingGroupFamily)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) : LRSWAdversary P :=
  fun inp => ProbOracleComp.sample do
    let xBits ← dlogAdv inp.secParam (inp.groupParameters,
      P.G₁.encode inp.groupParameters inp.pubX)
    let yBits ← dlogAdv inp.secParam (inp.groupParameters,
      P.G₁.encode inp.groupParameters inp.pubY)
    let g₀ := P.G₀.encode inp.groupParameters (P.G₀.generator inp.groupParameters)
    let bW := P.G₀.smul (inp.groupParameters, ofBits yBits, g₀)
    let cW := P.G₀.smul (inp.groupParameters, ofBits xBits, g₀)
    return (encNat 0, encCLSig (g₀, bW, cW))

/-- `dlogToLrswAdversary` preserves uniform strict-PPT efficiency. -/
theorem isOraclePPT_dlogToLrswAdversary (P : PairingGroupFamily)
    {dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun input => dlogAdv input.1 input.2)) :
    (dlogToLrswAdversary P dlogAdv).IsOraclePPT := by
  let E0 := encLRSWInput P
  let E1 := encProd E0 encBits
  let E2 := encProd E1 encBits
  have hflat : ComputableInPolyTime
      (fun inp : LRSWInput P =>
        (inp.secParam, inp.groupParameters,
          P.G₁.encode inp.groupParameters inp.pubX,
          P.G₁.encode inp.groupParameters inp.pubY))
      E0 (encProd encUnary (encCLPK P)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn := hflat.fst'
  have hd := hflat.snd'.fst'
  have hxW := hflat.snd'.snd'.fst'
  have hyW := hflat.snd'.snd'.snd'
  have h1 : IsPPTOn E0 encBits (fun inp => dlogAdv inp.secParam
      (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubX)) :=
    hA.preprocess (hn.prod (hd.prod hxW))
  have h1_0 := ComputableInPolyTime.fst E0 encBits
  have h2 : IsPPTOn E1 encBits (fun p => dlogAdv p.1.secParam
      (p.1.groupParameters, P.G₁.encode p.1.groupParameters p.1.pubY)) :=
    hA.preprocess ((hn.comp h1_0).prod ((hd.comp h1_0).prod (hyW.comp h1_0)))
  have h2_0 := (ComputableInPolyTime.fst E1 encBits).fst'
  have hd2 := hd.comp h2_0
  have hxBits := (ComputableInPolyTime.fst E1 encBits).snd'
  have hyBits := ComputableInPolyTime.snd E1 encBits
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd2
  have hb := P.G₀.computableInPolyTime_smul.comp
    (hd2.prod ((ComputableInPolyTime.bitsToNat.comp hyBits).prod hg₀))
  have hc := P.G₀.computableInPolyTime_smul.comp
    (hd2.prod ((ComputableInPolyTime.bitsToNat.comp hxBits).prod hg₀))
  let outFn (p : LRSWInput P × List Bool) (yBits : List Bool) : List Bool × List Bool :=
    let d := p.1.groupParameters
    let g₀ := P.G₀.encode d (P.G₀.generator d)
    (encNat 0, encCLSig (g₀, P.G₀.smul (d, ofBits yBits, g₀), P.G₀.smul (d, ofBits p.2, g₀)))
  have hout : ComputableInPolyTime (fun q => outFn q.1 q.2) E2 (encProd encBits encBits) :=
    (ComputableInPolyTime.const (encIn := E2) (encOut := encBits) (encNat 0)).prod
      (hg₀.prod (hb.prod hc)).encoding_comp
  have hppt := h1.bind_with (second := fun inp xBits => outFn (inp, xBits) <$>
      dlogAdv inp.secParam (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubY))
    (h2.map_with (f := outFn) hout)
  have hEq : (fun inp : LRSWInput P => do
        let xBits ← dlogAdv inp.secParam
          (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubX)
        outFn (inp, xBits) <$>
          dlogAdv inp.secParam (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubY)) =
      fun inp => do
        let xBits ← dlogAdv inp.secParam
          (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubX)
        let yBits ← dlogAdv inp.secParam
          (inp.groupParameters, P.G₁.encode inp.groupParameters inp.pubY)
        let g₀ := P.G₀.encode inp.groupParameters (P.G₀.generator inp.groupParameters)
        return (encNat 0, encCLSig (g₀,
          P.G₀.smul (inp.groupParameters, ofBits yBits, g₀),
          P.G₀.smul (inp.groupParameters, ofBits xBits, g₀))) := by
    funext inp; simp [outFn, bind_pure_comp]
  exact (hEq ▸ hppt).isOraclePPTOn

/-- Jensen's inequality `E[f]^2 ≤ E[f^2]` for a `[0, 1]`-valued function under any `PMF`. -/
private theorem sq_tsum_pmf_le {α : Type*} (μ : PMF α) (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (∑' a, (μ a).toReal * f a) ^ 2 ≤ ∑' a, (μ a).toReal * (f a) ^ 2 := by
  have hμ : Summable fun a => (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ1 : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a => μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  have hf_sum : Summable fun a => (μ a).toReal * f a :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a)) hμ
  have hf2_sum : Summable fun a => (μ a).toReal * (f a) ^ 2 :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by nlinarith [hf0 a, hf1 a])) hμ
  let m := ∑' a, (μ a).toReal * f a
  have hvar : 0 ≤ ∑' a, (μ a).toReal * (f a - m) ^ 2 :=
    tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hexp : (fun a => (μ a).toReal * (f a - m) ^ 2) =
      fun a => ((μ a).toReal * (f a) ^ 2 - 2 * m * ((μ a).toReal * f a)) +
        m ^ 2 * (μ a).toReal := by
    funext a; ring
  rw [hexp, Summable.tsum_add (hf2_sum.sub (hf_sum.mul_left (2 * m))) (hμ.mul_left (m ^ 2)),
    Summable.tsum_sub hf2_sum (hf_sum.mul_left (2 * m)), tsum_mul_left, tsum_mul_left, hμ1] at hvar
  linarith

/-- Per-pair winning bound for `dlogToLrswAdversary` at fixed `(d, x, y)`. -/
private theorem dlog_pair_le_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) (x y : ZMod (P.G₀.order d)) :
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (x • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = x))) true *
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (y • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = y))) true ≤
    (let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
     let inp : LRSWInput P.toPairingGroupFamily :=
       ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
     (ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
       (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv inp) []).bind fun res =>
       match decodeMsg P.G₀ d res.1.1, decodeSig P d res.1.2 with
       | some m, some σ =>
         PMF.pure (decide (m ∉ res.2 ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a))
       | _, _ => PMF.pure false) true := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  simp only [dlogToLrswAdversary, ProbOracleComp.runWith_sample, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum (α := ℝ≥0∞) fun gx => ?_
  rw [mul_assoc, ← ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (tsum_le_tsum (α := ℝ≥0∞) fun gy => ?_) zero_le
  by_cases hgx : (ofBits gx : ZMod (P.G₀.order d)) = x
  · by_cases hgy : (ofBits gy : ZMod (P.G₀.order d)) = y
    · have hsig :
          encCLSig (P.G₀.encode d (P.G₀.generator d),
            P.G₀.smul (d, ofBits gy, P.G₀.encode d (P.G₀.generator d)),
            P.G₀.smul (d, ofBits gx, P.G₀.encode d (P.G₀.generator d))) =
          encodeSig P.toPairingGroupFamily d (sign ⟨x, y⟩ 0 (P.G₀.generator d)) := by
        simp [encodeSig, sign, P.G₀.smul_encode, hgx, hgy]
      have hm0 : decodeMsg P.G₀ d [] = some (0 : ZMod (P.G₀.order d)) := by
        simpa using decodeMsg_encNat P.G₀ d hq
      simp [hgx, hgy, hsig, hm0, decodeSig_encodeSig, sign, P.G₀.generator_ne_zero d]
    · simp [hgy]
  · simp [hgx]

/-- Per-descriptor quadratic bound for `dlogToLrswAdversary`. -/
private theorem sq_dlog_fixed_le_lrsw_fixed (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) :
    let p := ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
        PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true
    p * p ≤
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
          let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
          let inp : LRSWInput P.toPairingGroupFamily :=
            ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
          (ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
            (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv inp) []).bind fun res =>
            match decodeMsg P.G₀ d res.1.1, decodeSig P d res.1.2 with
            | some m, some σ =>
              PMF.pure (decide (m ∉ res.2 ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a))
            | _, _ => PMF.pure false) true := by
  let q (α : ZMod (P.G₀.order d)) : ℝ≥0∞ :=
    ((ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
      PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true
  have hprod :
      (∑' x : ZMod (P.G₀.order d), PMF.uniformOfFintype (ZMod (P.G₀.order d)) x * q x) *
      (∑' y : ZMod (P.G₀.order d), PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * q y) =
      ∑' x, PMF.uniformOfFintype (ZMod (P.G₀.order d)) x *
        (∑' y, PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * (q x * q y)) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => by ring
  change (∑' x, PMF.uniformOfFintype (ZMod (P.G₀.order d)) x * q x) *
      (∑' y, PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * q y) ≤ _
  rw [hprod]
  simp only [PMF.bind_apply]
  exact tsum_le_tsum (α := ℝ≥0∞) fun x => mul_le_mul_of_nonneg_left
    (tsum_le_tsum (α := ℝ≥0∞) fun y => mul_le_mul_of_nonneg_left
      (dlog_pair_le_lrsw_fixed P n d dlogAdv x y) zero_le) zero_le

/-- Concrete quadratic reduction bound from `DiscreteLog` in `P.G₁.toFamily` to `LRSWHard`. -/
theorem sq_succProbability_discreteLogGame_le_lrsw (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (dlogAdv : ℕ → P.G₀.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (P.G₁.toFamily.discreteLogGame setup dlogAdv n)) ^ 2 ≤
      Game.succProbability
        (lrswGame P setup (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv) n) := by
  let p (d : P.G₀.Desc) : ℝ≥0∞ :=
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
        PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true
  have hp1 : ∀ d, (p d).toReal ≤ 1 := fun d =>
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)).trans_eq ENNReal.toReal_one
  have h1 : (Game.succProbability (P.G₁.toFamily.discreteLogGame setup dlogAdv n) : ℝ) =
      ∑' d, (setup n d).toReal * (p d).toReal := by
    change (((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (ProbComp.eval (dlogAdv n (d, P.G₁.encode d (α • P.G₁.generator d)))).bind fun g =>
          PMF.pure (decide ((ofBits g : ZMod (P.G₀.order d)) = α))) true).toReal = _
    rw [PMF.bind_apply,
      ENNReal.tsum_toReal_eq (fun d => ENNReal.mul_ne_top ((setup n).apply_ne_top d)
        (PMF.apply_ne_top _ true))]
    exact tsum_congr fun d => ENNReal.toReal_mul
  have h2 : ∑' d, (setup n d).toReal * ((p d).toReal) ^ 2 ≤
      (Game.succProbability
        (lrswGame P setup (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv) n) : ℝ) := by
    change _ ≤ (((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
          let sk : SecretKey (P.G₀.order d) := ⟨x, y⟩
          let inp : LRSWInput P.toPairingGroupFamily :=
            ⟨n, d, x • P.G₁.generator d, y • P.G₁.generator d⟩
          (ProbOracleComp.runWith (lrswOracle P.toPairingGroupFamily d sk)
            (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv inp) []).bind fun res =>
            match decodeMsg P.G₀ d res.1.1, decodeSig P d res.1.2 with
            | some m, some σ =>
              PMF.pure (decide (m ∉ res.2 ∧ σ.a ≠ 0 ∧ σ = sign sk m σ.a))
            | _, _ => PMF.pure false) true).toReal
    rw [PMF.bind_apply,
      ENNReal.tsum_toReal_eq (fun d => ENNReal.mul_ne_top ((setup n).apply_ne_top d)
        (PMF.apply_ne_top _ true))]
    refine Summable.tsum_le_tsum (fun d => ?_)
      (Summable.of_nonneg_of_le (fun d => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (fun d => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by nlinarith [ENNReal.toReal_nonneg (a := p d), hp1 d]))
        (ENNReal.summable_toReal (by rw [(setup n).tsum_coe]; exact ENNReal.one_ne_top)))
      (ENNReal.summable_toReal (by
        rw [← PMF.bind_apply]
        exact PMF.apply_ne_top _ true))
    rw [sq, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ((setup n).apply_ne_top d)
      (PMF.apply_ne_top _ true))
      (mul_le_mul_of_nonneg_left (sq_dlog_fixed_le_lrsw_fixed P n d dlogAdv) zero_le)
  have hreal :
      ((Game.succProbability (P.G₁.toFamily.discreteLogGame setup dlogAdv n) : ℝ)) ^ 2 ≤
        (Game.succProbability
          (lrswGame P setup (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv) n) : ℝ) := by
    rw [h1]
    exact (sq_tsum_pmf_le (setup n) (fun d => (p d).toReal) (fun _ => ENNReal.toReal_nonneg)
      hp1).trans h2
  exact_mod_cast hreal

/-- Step relating `LRSWHard` to the standard discrete-logarithm assumption: for every
`DecodablePairingGroupFamily` `P` and setup law `setup`, `LRSWHard P setup` implies
`P.G₁.toFamily.DiscreteLog setup`. -/
theorem LRSWHard.discreteLog (P : DecodablePairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    (hLRSW : LRSWHard P setup) :
    P.G₁.toFamily.DiscreteLog setup := by
  intro dlogAdv hA
  have hsq : Negligible fun n =>
      (Game.succProbability (P.G₁.toFamily.discreteLogGame setup dlogAdv n)) ^ 2 :=
    negligible_of_le (hLRSW (dlogToLrswAdversary P.toPairingGroupFamily dlogAdv)
      (isOraclePPT_dlogToLrswAdversary P.toPairingGroupFamily hA))
      (sq_succProbability_discreteLogGame_le_lrsw P setup dlogAdv)
  exact negligible_of_le hsq.sqrt fun n =>
    le_of_eq (by rw [NNReal.sqrt, OrderIso.eq_symm_apply]; rfl)

end Cslib.Crypto.CamenischLysyanskayaSig
