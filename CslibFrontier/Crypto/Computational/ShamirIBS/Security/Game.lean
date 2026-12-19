/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.ForkPass
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive EUF-ID-CMA Game, RSA Inverter, and Automation API for Shamir IBS

Defines the adaptive EUF-ID-CMA random-oracle security game (`shamirIBSEufIdCmaGame`, `EUFIDCMA`),
the strict-PPT RSA unit-inversion reduction (`shamirToRSAInverter`, `isPPT_shamirToRSAInverter`),
shared presampled bank and typed-execution abstractions (`banksOfVals`, `typedRun`, `typedEval`),
and a 4-tier `simp` / `scoped grind` automation layer for `shamirEnsureId`, `banksOfVals`, and
RSA unit arithmetic consumed by the game-hop proofs in `ShamirIBS/Security/`.
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Adaptive EUF-ID-CMA game and assumption -/

/-- Mutable oracle state for the real adaptive Shamir IBS EUF-ID-CMA game. -/
structure ShamirOracleState (N : ℕ) where
  /-- `H₁` cache mapping identity bitstrings to `(ZMod N)ˣ` elements. -/
  h1Table : List (List Bool × (ZMod N)ˣ)
  /-- `H₂` cache mapping encoded `(id, t, msg)` triples to challenge bitstrings. -/
  h2Table : List (List Bool × List Bool)
  /-- Identities queried to the `extract` oracle. -/
  extractLog : List (List Bool)
  /-- `(id, msg)` pairs queried to the `sign` oracle. -/
  signLog : List (List Bool × List Bool)

/-- Query the `H₁` lazy random oracle mapping `id` to a uniform unit modulo `N`. -/
@[expose] noncomputable def realH1Query (N : ℕ) [NeZero N] (id : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) : PMF ((ZMod N)ˣ × List (List Bool × (ZMod N)ˣ)) :=
  memoize (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) id h1

/-- Query the `H₂` lazy random oracle mapping `pt` to a uniform `w`-bit word. -/
@[expose] noncomputable def realH2Query (w : ℕ) (pt : List Bool)
    (h2 : List (List Bool × List Bool)) : PMF (List Bool × List (List Bool × List Bool)) :=
  memoize (fun _ => BitString.uniformList w) pt h2

/-- Real 4-channel oracle for the adaptive EUF-ID-CMA game of RSA Shamir IBS. -/
@[expose] noncomputable def realShamirOracle (n w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat u), { st with h1Table := h1' })
    | .hashMsg => do
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h2Table := h2' })
    | .extract => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      return (encNat sk, { st with h1Table := h1', extractLog := req.2 :: st.extractLog })
    | .sign => do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let sk := extractKeyWord desc (zmodUnitToNat u)
      let r ← ProbComp.eval (sampleNonceWord n desc.modulus)
      let t := commitWord desc.modulus desc.e r
      let pt := hashPoint im.1 t im.2
      let (chBits, h2') ← realH2Query w pt st.h2Table
      let sig := signCoreWord desc.modulus desc.e sk r (challengeVal chBits)
      return (sig, { st with h1Table := h1', h2Table := h2', signLog := im :: st.signLog })

/-- Final verification check in `shamirIBSEufIdCmaGame`. -/
@[expose] noncomputable def shamirFinishCheck (w : ℕ) (desc : RSADesc) :
    List Bool × List Bool × List Bool → ShamirOracleState desc.modulus → Game
  | (id, msg, sig), st => do
    let (u, _) ← realH1Query desc.modulus id st.h1Table
    let t := (decodeSig sig).1
    let pt := hashPoint id t msg
    let (chBits, _) ← realH2Query w pt st.h2Table
    return verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal chBits) sig &&
      !(st.extractLog.contains id) && !(st.signLog.contains (id, msg))

/-- Adaptive EUF-ID-CMA security game for word-level RSA Shamir IBS (`ShamirIBS`). -/
@[expose] noncomputable def shamirIBSEufIdCmaGame (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (n : ℕ) : Game := do
  let desc ← gen n
  let (out, st) ← ProbOracleComp.runWith (realShamirOracle n (challengeWidth n) desc)
    (program n (encRSAPublicKey desc.publicKey)) ⟨[], [], [], []⟩
  shamirFinishCheck (challengeWidth n) desc out st

/-- Adaptive chosen-identity chosen-message security (`EUF-ID-CMA`) in the random oracle model
for word-level RSA Shamir identity-based signatures (`ShamirIBS`). An oracle PPT forger
receives `(1ⁿ, (N, e))` with adaptive access to `hashId` (`H₁`), `hashMsg` (`H₂`),
`extract` (identity secret-key derivation), and `sign`, and must output `(id, msg, sig)`
verifying against `H₁(id)` and `H₂(id, t, msg)` without querying `extract(id)` or
`sign(id, msg)`.

Formalization note (novel to this library): this concrete word-level adaptive EUF-ID-CMA game for
RSA Shamir IBS follows Shamir (CRYPTO 1984) and the Bellare–Namprempre–Neven (J. Cryptology 2009)
identity-based framework combined with the forking lemma [PointchevalStern2000], and is reduced
to `RSAUnitOneWay` in `RSAUnitOneWay.shamirIBSEufIdCma`. See
`CslibFrontierTests.Crypto.ShamirIBSSecurity` for non-vacuity. -/
@[expose] def EUFIDCMA (gen : RSAGen) (challengeWidth : ℕ → ℕ) : Prop :=
  ∀ program : ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool),
    IsOraclePPT encShamirForgery program →
    Negligible fun n => Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n)

/-! ### RSA unit-inversion reduction and strict-PPT certificate -/

/-- Extract and unblind the candidate `e`-th root from two passes of `shamirForkPass`. -/
@[expose] def shamirForkExtractOut (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (first second : ShamirForkResult) : ℕ :=
  if (0 < first.forkTag) && (first.forkTag == second.forkTag) &&
      (challengeVal first.challenge != challengeVal second.challenge) &&
      (first.slot == banks.targetIdx) && (second.slot == banks.targetIdx) then
    let sk := forkExtractKeyWord pk.N pk.e (challengeVal first.challenge)
      (challengeVal second.challenge) (decodeSig first.sig).1 (decodeSig first.sig).2
      (decodeSig second.sig).2
    (sk * BinaryGcd.modInv (banks.uSlots.getD banks.targetIdx 1) pk.N) % pk.N
  else 0

/-- `shamirForkExtractOut` depends on `banks` only through `targetIdx` and `uSlots`. -/
theorem shamirForkExtractOut_banks_congr (pk : RSAPublicKey) {b₁ b₂ : ShamirForkBanks}
    (ht : b₁.targetIdx = b₂.targetIdx) (hu : b₁.uSlots = b₂.uSlots)
    (r₁ r₂ : ShamirForkResult) :
    shamirForkExtractOut pk b₁ r₁ r₂ = shamirForkExtractOut pk b₂ r₁ r₂ := by
  simp only [shamirForkExtractOut, ht, hu]

@[fun_prop]
private theorem computableInPolyTime_shamirForkExtractOut :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) × (ShamirForkResult × ShamirForkResult) =>
        shamirForkExtractOut x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd encShamirForkResult encShamirForkResult))
      encNat := by
  have _ := @ComputableInPolyTime.binary_modInv'
  realize_ppt [shamirForkExtractOut, bne]

/-- Sample the replay coin tape, target slot, unit slots, signing banks, and both `H₂` answer
banks for one execution of the RSA unit-inversion reduction. -/
@[expose] noncomputable def shamirSampleBanks (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ)
    (x : RSAInput) : ProbComp (ShamirForkPassInput × List (List Bool)) := do
  let budget := savedCoinBudget c d keyC keyD x.secParam
  let w := challengeWidth x.secParam
  let tape ← BitString.sampleList budget
  let targetIdx ← ProbComp.sampleDyadicIndex (budget + 1)
  let uSlots ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signNonces ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signChals ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let banks : ShamirForkBanks :=
    ⟨x.challenge.val, targetIdx, uSlots, signNonces, signChals, answers⟩
  return (⟨x.secParam, x.publicKey, tape, banks⟩, answers')

/-- Run the two passes of `shamirForkPass` on spliced `H₂` answer banks and extract modulo `N`. -/
@[expose] noncomputable def shamirRunFork {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (p : ShamirForkPassInput × List (List Bool)) : ProbComp ℕ := do
  let first ← shamirForkPass machine c d keyC keyD p.1
  let b1 := p.1.banks
  let b2 : ShamirForkBanks := ⟨b1.y, b1.targetIdx, b1.uSlots, b1.signNonces, b1.signChals,
    b1.answers.take (first.forkTag - 1) ++ p.2.drop (first.forkTag - 1)⟩
  let second ← shamirForkPass machine c d keyC keyD ⟨p.1.secParam, p.1.publicKey, p.1.tape, b2⟩
  return shamirForkExtractOut p.1.publicKey b1 first second % p.1.publicKey.N

/-- Strict-PPT RSA unit-inversion reduction from a Shamir IBS word forger. -/
@[expose] noncomputable def shamirToRSAInverter {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ) : RSAInverter :=
  fun n pk y => do
    let pair ← shamirSampleBanks c d keyC keyD challengeWidth ⟨n, pk, y⟩
    let out ← shamirRunFork machine c d keyC keyD pair
    return ⟨out % pk.N, Nat.mod_lt _ y.pos⟩

private theorem isPPTOn_shamirSampleBanks (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    IsPPTOn encRSAInput (encProd encShamirForkPassInput (encList encBits))
      (shamirSampleBanks c d keyC keyD challengeWidth) := by
  have _ := @ComputableInPolyTime.sampleList
  have _ := @isPPTOn_sampleDyadicIndex
  realize_ppt [shamirSampleBanks]

private theorem isPPTOn_shamirRunFork {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encShamirForkPassInput (encList encBits)) encNat
      (shamirRunFork machine c d keyC keyD) := by
  have _ := isPPTOn_shamirForkPass machine c d keyC keyD
  realize_ppt [shamirRunFork]

/-- **Strict-PPT witness for `shamirToRSAInverter`.** -/
theorem isPPT_shamirToRSAInverter {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    (shamirToRSAInverter machine c d keyC keyD challengeWidth).IsPPT := by
  have hcomb : IsPPTOn encRSAInput encNat (fun x => do
      let pair ← shamirSampleBanks c d keyC keyD challengeWidth x
      shamirRunFork machine c d keyC keyD pair) :=
    (isPPTOn_shamirSampleBanks c d keyC keyD hwidth).bind
      (isPPTOn_shamirRunFork machine c d keyC keyD)
  have hsupp : ∀ (x : RSAInput) (p : ShamirForkPassInput × List (List Bool)),
      (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p ≠ 0 →
        p.1.publicKey = x.publicKey := fun x p hp => by
    have hmem : p ∈ (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)).support := hp
    dsimp only [shamirSampleBanks] at hmem; supp_cases hmem; rfl
  refine hcomb.congr fun x => PMF.ext fun z => ?_
  simp only [shamirToRSAInverter, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind,
    shamirRunFork, bind_pure_comp, PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p = 0
  · simp [hp]
  · simp only [PMF.map_comp, Function.comp_def, ← hsupp x p hp, Nat.mod_mod]

/-! ### Shared RSA arithmetic and replay helpers -/

/-- Cardinality of `(ZMod desc.modulus)ˣ` equals `desc.totient`. -/
theorem rsadesc_card_units (desc : RSADesc) :
    Fintype.card (ZMod desc.modulus)ˣ = desc.totient := by
  rw [ZMod.card_units_eq_totient,
    Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
    Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]

/-- `zmodUnitToNat` commutes with raising to the RSA public exponent `desc.e`. -/
theorem zmodUnitToNat_pow_e (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    zmodUnitToNat (u ^ desc.e) = powMod desc.modulus (zmodUnitToNat u) desc.e := by
  simp only [zmodUnitToNat, powMod, desc.modulus_pos.ne', ↓reduceIte, Units.val_pow_eq_pow_val]
  rw [← ZMod.val_natCast desc.modulus, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Raising an RSA unit to `e` then `d` recovers the unit. -/
theorem pow_e_inv (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) : (u ^ desc.e) ^ desc.d = u := by
  have htot : u ^ desc.totient = 1 := by
    simpa only [← rsadesc_card_units desc, Fintype.card_eq_nat_card] using pow_card_eq_one (x := u)
  rw [← pow_mul, pow_eq_pow_of_modEq desc.hed htot, pow_one]

/-- Strict challenge-width bound `2 ^ w < desc.e.minFac` forces `2 ≤ desc.e`. -/
theorem minFac_lt_implies_two_le_e {w : ℕ} (desc : RSADesc) (hw : 2 ^ w < desc.e.minFac) :
    2 ≤ desc.e := by
  have h0 : desc.e ≠ 0 := fun hz => absurd (by simpa [hz] using desc.he) desc.totient_gt_one.ne'
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  exact (show 2 ≤ desc.e.minFac by omega).trans (Nat.minFac_le (Nat.pos_of_ne_zero h0))

/-- Query bound for `savedShamirReplay` against raw Shamir oracle queries. -/
theorem isQueryBounded_rawSavedShamirReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk coins : List Bool) :
    IsQueryBounded (savedShamirReplay machine
      (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
      c d keyC keyD (n, pk, coins)) (savedCoinBudget c d keyC keyD n) :=
  isQueryBounded_savedShamirReplay machine _ (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _)
    c d keyC keyD n pk coins

/-! ### Presampled banks, typed execution helpers, and 4-tier automation API -/

/-- Construct `ShamirForkBanks` from presampled unit vectors and challenge vectors. -/
@[expose] def banksOfVals {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool)) : ShamirForkBanks :=
  ⟨y, targetIdx, List.ofFn fun i => zmodUnitToNat (uVec i),
    List.ofFn fun i => zmodUnitToNat (rVec i), List.ofFn fun i => List.ofFn (cVec i), answers⟩

/-- Initial empty `ShamirForkState`. -/
@[expose] def initForkState : ShamirForkState := ⟨[], [], [], [], false, 0, 0⟩

/-- Run a raw Shamir oracle program through `shamirTypedStep` inside `OracleComp (ShamirH2Spec w)`.
-/
@[expose] def typedRun (w : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {α : Type} (prog : OracleComp RawShamirSpec α) (st : ShamirForkState) :
    OracleComp (ShamirH2Spec w) (α × ShamirForkState) :=
  (interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
    (fun req => shamirTypedStep (w := w) pk banks req) prog).run st

/-- Evaluate a single `shamirTypedStep` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def shamirStepPMF (w : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState) (cnt : ℕ) :
    PMF ((List Bool × ShamirForkState) × ℕ) :=
  (interpret OracleComp.countingUniform (shamirTypedStep (w := w) pk banks req st)).run cnt

/-- Evaluate `shamirTypedFinish` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def shamirFinishPMF (w len : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (out : List Bool × List Bool × List Bool)
    (st : ShamirForkState) (cnt : ℕ) : PMF ((Option ℕ × ShamirForkResult) × ℕ) :=
  (interpret OracleComp.countingUniform (shamirTypedFinish (w := w) len pk banks (out, st))).run cnt

/-- Evaluate a full typed run followed by `shamirTypedFinish` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def typedEval (w B : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirForkState) (cnt : ℕ) : PMF ((Option ℕ × ShamirForkResult) × ℕ) :=
  (interpret OracleComp.countingUniform
    ((typedRun w pk banks prog st).bind (shamirTypedFinish (w := w) (B + 1) pk banks))).run cnt

section BanksOfValsAPI
variable {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
  (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
  (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))

/-- `y` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_y :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).y = y := rfl

/-- `targetIdx` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_targetIdx :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).targetIdx = targetIdx := rfl

/-- `uSlots` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_uSlots :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).uSlots =
      List.ofFn fun i => zmodUnitToNat (uVec i) := rfl

/-- `signNonces` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_signNonces :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).signNonces =
      List.ofFn fun i => zmodUnitToNat (rVec i) := rfl

/-- `signChals` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_signChals :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).signChals =
      List.ofFn fun i => List.ofFn (cVec i) := rfl

/-- `answers` projection of `banksOfVals`. -/
@[simp, scoped grind =] theorem banksOfVals_answers :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).answers = answers := rfl

/-- In-bounds `getD` into `(banksOfVals ...).uSlots`. -/
@[scoped grind =] theorem banksOfVals_uSlots_getD {i : ℕ} (hi : i < B + 1) :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).uSlots.getD i 1 =
      zmodUnitToNat (uVec ⟨i, hi⟩) :=
  List.getD_ofFn_of_lt _ hi 1

/-- In-bounds `getD` into `(banksOfVals ...).signNonces`. -/
@[scoped grind =] theorem banksOfVals_signNonces_getD {i : ℕ} (hi : i < B + 1) :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).signNonces.getD i 1 =
      zmodUnitToNat (rVec ⟨i, hi⟩) :=
  List.getD_ofFn_of_lt _ hi 1

/-- In-bounds `getD` into `(banksOfVals ...).signChals`. -/
@[scoped grind =] theorem banksOfVals_signChals_getD {i : ℕ} (hi : i < B + 1) :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).signChals.getD i [] =
      List.ofFn (cVec ⟨i, hi⟩) :=
  List.getD_ofFn_of_lt _ hi []

end BanksOfValsAPI

section ShamirEnsureIdAPI
variable (pk : RSAPublicKey) (banks : ShamirForkBanks) (st : ShamirForkState) (id : List Bool)

/-- `shamirEnsureId` leaves `h2Table` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_h2Table :
    (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

/-- `shamirEnsureId` leaves `extractLog` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_extractLog :
    (shamirEnsureId pk banks st id).2.2.extractLog = st.extractLog := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

/-- `shamirEnsureId` leaves `signLog` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_signLog :
    (shamirEnsureId pk banks st id).2.2.signLog = st.signLog := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

/-- `shamirEnsureId` leaves `aborted` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_aborted :
    (shamirEnsureId pk banks st id).2.2.aborted = st.aborted := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

/-- `shamirEnsureId` leaves `count` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_count :
    (shamirEnsureId pk banks st id).2.2.count = st.count := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

/-- `shamirEnsureId` leaves `used` unchanged. -/
@[simp, scoped grind =] theorem shamirEnsureId_used :
    (shamirEnsureId pk banks st id).2.2.used = st.used := by
  unfold shamirEnsureId; cases st.h1Table.find? _ <;> [split_ifs <;> rfl; rfl]

end ShamirEnsureIdAPI

/-- Existing `h1Table` entries remain present after `shamirEnsureId`. -/
theorem shamirEnsureId_mem_h1Table {pk : RSAPublicKey} {banks : ShamirForkBanks}
    {st : ShamirForkState} {id : List Bool} {e : ShamirH1Entry} (he : e ∈ st.h1Table) :
    e ∈ (shamirEnsureId pk banks st id).2.2.h1Table := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | none => by_cases h : st.used < banks.uSlots.length <;> simp [h, he]
  | some _ => exact he

/-- `typedRun` on a pure program returns `(a, st)`. -/
@[simp, scoped grind =] theorem typedRun_pure (w : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {α : Type} (a : α) (st : ShamirForkState) :
    typedRun w pk banks (pure a) st = pure (a, st) := rfl

/-- `typedEval` on a pure program reduces directly to `shamirFinishPMF`. -/
@[simp, scoped grind =] theorem typedEval_pure (w B : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (a : List Bool × List Bool × List Bool) (st : ShamirForkState)
    (cnt : ℕ) :
    typedEval w B pk banks (pure a) st cnt = shamirFinishPMF w (B + 1) pk banks a st cnt := by
  simp only [typedEval, typedRun, shamirFinishPMF, interpret_pure, StateT.run_pure,
    PFunctor.FreeM.bind_eq_bind, pure_bind]

/-- `typedEval` on a query-bind program splits into `shamirStepPMF` followed by `typedEval`. -/
theorem typedEval_liftBind (w B : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (q : ShamirOracleOp × List Bool)
    (cont : List Bool → OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirForkState) (cnt : ℕ) :
    typedEval w B pk banks (OracleComp.query (spec := RawShamirSpec) q >>= cont) st cnt =
      (shamirStepPMF w pk banks q st cnt).bind fun p =>
        typedEval w B pk banks (cont p.1.1) p.1.2 p.2 := by
  simp only [typedEval, typedRun, shamirStepPMF, PFunctor.FreeM.bind_eq_bind, interp_norm,
    pmf_norm]
  rfl

/-- `zmodUnitToNat` on an `RSADesc` unit is strictly below `desc.modulus`. -/
theorem zmodUnitToNat_lt_modulus (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    zmodUnitToNat u < desc.modulus :=
  @zmodUnitToNat_lt desc.modulus ⟨desc.modulus_pos.ne'⟩ u

scoped grind_pattern zmodUnitToNat_lt_modulus => zmodUnitToNat u, desc.modulus

end Cslib.Crypto.ShamirIBS
