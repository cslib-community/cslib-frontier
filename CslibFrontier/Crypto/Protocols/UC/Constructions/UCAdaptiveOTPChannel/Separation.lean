/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.SeparationFsmt
import CslibFrontier.Probability.PMF.Bind

/-!
# Unconditional non-erasing separation for `bhOTPChannel.withWriteOnce .nonErasing`

Original result in this library's model (not a cited theorem): proves an unconditional `≥ 1 / 2`
adaptive distinguishing advantage separating `(bhOTPChannel F d).withWriteOnce .nonErasing`
(`UC.AdaptiveStorage`) from `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` in the call-bounded
snapshot adaptive UC model of `CslibFrontier.Crypto.Protocols.UC.Adaptive` (inspired by
[Canetti2020], Section 7.1.1; not Canetti's interactive Turing machine model).

Targeting `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` (rather than the bare erasing
`fsmtGroupAdaptive F d`) gives the ideal simulator access to every corrupted party's full
input/output tape and snapshot history, ruling out protocol-independent input-echo or history-count
attacks (in particular, `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` trivially emulates
itself by `AdaptiveEmulates.refl`).

`bhWriteOnceSepEnv` uses 1 coin draw and 10 oracle queries (budget `Polynomial.C 11`): it draws a
uniform `bit : Bool`, runs one honest session (`0 → A → 1 → B → 0 → c`) on
`m := if bit then g else 0`, checks `status = ∅`, corrupts receiver `1`, reads `1`'s first logged
`ProbComp.unifFin` draw `b`, and accepts iff `b • g = B ∧ m + b • A = c`. Under
`(bhOTPChannel F d).withWriteOnce .nonErasing`, `b` is logged on `tapes 1`, giving probability `1`.
Against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` and every simulator `S`, `(A, B, c)` is
independent of `bit` while `corrupted = ∅`, and `F.smul_generator_injective` with
`F.generator_ne_zero` bounds acceptance by `1 / 2`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhExtractFirstCoin`: extracts the first logged `ProbComp.unifFin`
  exponent draw from a write-once party tape.
* `Cslib.Crypto.Protocols.UC.bhSepCheck`: verification predicate checked by `bhWriteOnceSepEnv`.
* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv`: adaptive separating environment (`Polynomial.C 11`
  calls: 1 coin draw and 10 oracle queries).

## Main results

* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv_polyBounded`: constant call budget `Polynomial.C 11`.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnv_real`: real acceptance `= 1`.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnv_ideal_le`: ideal acceptance
  `≤ 1 / 2` against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` for every simulator `S`.
* `Cslib.Crypto.Protocols.UC.advantage_bhOTP_withWriteOnce_ge_half`: unconditional `≥ 1 / 2`
  adaptive distinguishing advantage.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_bhOTP_withWriteOnce`: concrete impossibility
  against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulates_bhOTP_withWriteOnce`: asymptotic impossibility
  against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing ephemeral
  Diffie–Hellman one-time-pad channel design.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing adaptive corruptions and write-once coin logs).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)
open scoped ENNReal NNReal

private abbrev BHWONetR : Type := AdaptiveNetR (List Bool) BHNetR BHWOView
private abbrev FsmtWOSim : Type 1 :=
  AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
    (AdaptiveNetQ 2 SmtInput BHNetQ) BHWONetR

private structure BHWordTriple : Type where
  wA : List Bool
  wB : List Bool
  wC : List Bool
  deriving DecidableEq, Repr

/-! ### Separating environment and call budget -/

/-- Extract the natural-number value of the first `ProbComp.unifFin` draw recorded in the first
activation record of a write-once party tape. -/
@[expose] def bhExtractFirstCoin
    (tape : Option (List (PartyActivationRecord SmtInput (List Bool) BHView))) : Option ℕ :=
  match tape with
  | some (rec_ :: _) =>
    match rec_.coins with
    | ⟨_, r⟩ :: _ => some r.val
    | [] => none
  | _ => none

/-- Verification predicate evaluated by `bhWriteOnceSepEnv` on pre-corruption words
`(wA, wB, wC)`, challenge bit `bit`, and receiver `1`'s write-once corruption report `rep`. -/
@[expose] def bhSepCheck (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool)
    (wA wB wC : List Bool)
    (rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView)) : Bool :=
  match F.decode desc wA, F.decode desc wB, F.decode desc wC,
      bhExtractFirstCoin rep.current.tape with
  | some aElem, some bElem, some cElem, some b =>
    let mG : F.Carrier desc := if bit then F.generator desc else 0
    let bZ : ZMod (F.order desc) := (b : ZMod (F.order desc))
    decide (bZ • F.generator desc = bElem ∧ mG + bZ • aElem = cElem)
  | _, _, _, _ => false

private def bhLeakWord : BHWONetR → Option (List Bool)
  | .net (.leak o) => o
  | _ => none

private def bhCorruptReport : BHWONetR → Option (CorruptionReport BHWOView)
  | .corrupt rep? => rep?
  | _ => none

private def isEmptyCorrupt (c : Finset (Fin 2)) : Bool := decide (c = ∅)

private def bhSepPhase1 : ProbOracleComp BHWriteOnceSpec (Option (List Bool × List Bool)) := do
  let rA ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakA))
  match bhLeakWord rA with
  | none => return none
  | some wA =>
    let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net (.deliverA wA)))
    let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 1 .recv))
    let rB ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakB))
    match bhLeakWord rB with
    | none => return none
    | some wB =>
      let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net (.deliverB wB)))
      return some (wA, wB)

private def bhSepPhase2Body (ab : List Bool × List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakC))
  return match bhLeakWord rC with
    | none => none
    | some wC => some ⟨ab.1, ab.2, wC⟩

private def bhSepPhase2 (ab : List Bool × List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  match ← bhSepPhase2Body ab with
  | none => return none
  | some t =>
    let cPre ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status)
    return if isEmptyCorrupt cPre then some t else none

private def bhSepPrefix (wM : List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 0 (.send wM)))
  match ← bhSepPhase1 with
  | none => return none
  | some ab => bhSepPhase2 ab

private def bhSepTailCheck (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool)
    (tri? : Option BHWordTriple) : ProbOracleComp BHWriteOnceSpec Bool :=
  match tri? with
  | none => return false
  | some t => do
    let rCor ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.corrupt 1))
    return match bhCorruptReport rCor with
      | some rep => bhSepCheck F desc bit t.wA t.wB t.wC rep
      | none => false

private def bhSepBitProg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool) :
    ProbOracleComp BHWriteOnceSpec Bool :=
  bhSepPrefix (F.encode desc (if bit then F.generator desc else 0)) >>= bhSepTailCheck F desc bit

/-- Explicit adaptive environment (1 coin draw and 10 oracle queries, budget `Polynomial.C 11`)
separating `(bhOTPChannel F d).withWriteOnce .nonErasing` from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`: runs one honest session on a uniform
`m ∈ {0, g}`, checks `status = ∅`, then corrupts receiver `1` and checks `1`'s logged
`ProbComp.unifFin` draw against `(A, B, c)`. -/
def bhWriteOnceSepEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)) :=
  fun κ _ => do
    let bitFin ← ProbOracleComp.sample (ProbComp.unifFin 1)
    bhSepBitProg F (d κ) (decide (bitFin.val = 1))

/-- Binding one external query `q` with continuations each bounded by `m` queries makes at most
`m + 1` queries. -/
theorem isQueryBounded_query_bind {ι : Type} {spec : ι → Type} {α : Type}
    (q : ι) (k : spec q → ProbOracleComp spec α) (m : ℕ)
    (hk : ∀ r, (k r).IsQueryBounded m) :
    (ProbOracleComp.query q >>= k).IsQueryBounded (m + 1) :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q)) hk).mono (by omega)

private theorem isQueryBounded_bhSepPrefix (wM : List Bool) :
    (bhSepPrefix wM).IsQueryBounded 9 := by
  have hp1 : bhSepPhase1.IsQueryBounded 5 := by
    refine isQueryBounded_query_bind _ _ 4 fun rA => ?_
    cases bhLeakWord rA with
    | none => exact OracleComp.IsCostBounded.pure _ 4
    | some _ =>
      refine isQueryBounded_query_bind _ _ 3 fun _ =>
        isQueryBounded_query_bind _ _ 2 fun _ => isQueryBounded_query_bind _ _ 1 fun rB => ?_
      cases bhLeakWord rB with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some _ => exact isQueryBounded_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  have hp2 (ab : List Bool × List Bool) : (bhSepPhase2 ab).IsQueryBounded 3 := by
    have hb : (bhSepPhase2Body ab).IsQueryBounded 2 :=
      isQueryBounded_query_bind _ _ 1 fun _ =>
        isQueryBounded_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
    have hk : ∀ t? : Option BHWordTriple,
        (match t? with
         | none => pure none
         | some t => ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status) >>= fun cPre =>
             pure (if isEmptyCorrupt cPre then some t else none)).IsQueryBounded 1
      | none => OracleComp.IsCostBounded.pure _ 1
      | some _ => isQueryBounded_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
    exact (OracleComp.IsCostBounded.bind hb hk).mono (by decide)
  refine isQueryBounded_query_bind _ _ 8 fun _ => ?_
  have h12 : ∀ ab? : Option (List Bool × List Bool),
      (match ab? with | none => pure none | some ab => bhSepPhase2 ab).IsQueryBounded 3
    | none => OracleComp.IsCostBounded.pure _ 3
    | some ab => hp2 ab
  exact (OracleComp.IsCostBounded.bind hp1 h12).mono (by decide)

/-- `bhWriteOnceSepEnv` makes at most `11` calls (1 coin draw and 10 oracle queries) at every
security parameter. -/
theorem bhWriteOnceSepEnv_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (bhWriteOnceSepEnv F d).PolyBounded (Polynomial.C 11) := fun κ _ => by
  rw [Polynomial.eval_C]
  have hbit : (ProbOracleComp.sample (spec := BHWriteOnceSpec) (ProbComp.unifFin 1)).IsQueryBounded
      1 := by
    rw [ProbOracleComp.sample_unifFin]; exact OracleComp.IsCostBounded.query (Sum.inl 1)
  have htail (bit : Bool) : (bhSepBitProg F (d κ) bit).IsQueryBounded 10 := by
    have hk : ∀ tri? : Option BHWordTriple, (bhSepTailCheck F (d κ) bit tri?).IsQueryBounded 1
      | none => OracleComp.IsCostBounded.pure _ 1
      | some _ => isQueryBounded_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
    exact (OracleComp.IsCostBounded.bind (isQueryBounded_bhSepPrefix _) hk).mono (by decide)
  exact (OracleComp.IsCostBounded.bind hbit fun bf => htail (decide (bf.val = 1))).mono (by decide)

/-! ### Real-world probability `1` under `withWriteOnce .nonErasing` -/

private theorem bhSepPhase2_real_pure (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (bit : Bool) (a b : ℕ)
    (tapes : Fin 2 → List (PartyActivationRecord SmtInput (List Bool) BHView))
    (ht1 : bhExtractFirstCoin (some (tapes 1)) = some b) (tr : Fin 2 → List BHWOView) :
    let m : F.Carrier (d κ) := if bit then F.generator (d κ) else 0
    let q := F.order (d κ); let g := F.generator (d κ)
    let wA := F.encode (d κ) ((a : ZMod q) • g)
    let wB := F.encode (d κ) ((b : ZMod q) • g)
    let R := adaptiveRouter .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing) κ ∅
    (closeEval (R.runFrom (bhSepPhase2 (wA, wB) >>= bhSepTailCheck F (d κ) bit)
      (AdaptiveRouterState.mk ⟨bhHonestStateBDel F (d κ) m a b, tapes⟩ ∅ tr))).map Prod.fst =
      PMF.pure true := by
  intro m q g wA wB R
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hpubC : (bhHonestStateC F (d κ) m a b).pubC =
      some (F.encode (d κ) (m + (a : ZMod q) • ((b : ZMod q) • g))) := rfl
  dsimp only [bhSepPhase2, bhSepPhase2Body]
  simp only [bind_assoc]
  refine (bhWriteOnce_step_party F d κ 0 .recv _ _ tr).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_finish, recordCoins, recordCoinsFrom_pure,
    closeEval_pure, PMF.pure_bind]
  generalize hT : (fun j : Fin 2 => if j = 0 then tapes 0 ++ _ else tapes j) = tapes₁
  have ht1' : bhExtractFirstCoin (some (tapes₁ 1)) = some b := by simpa [← hT, hne] using ht1
  clear hT
  refine (bhWriteOnce_step_net F d κ .leakC _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubC, bhLeakWord, pure_bind, bind_assoc]
  refine (bhWriteOnce_step_status F d κ _ _ _).trans ?_
  simp only [isEmptyCorrupt, decide_true, ↓reduceIte, bhSepTailCheck]
  refine (bhWriteOnce_step_corrupt1 F d κ _ _ _).trans ?_
  simp only [bhCorruptReport, bhSepCheck, ht1', wA, wB, m, q, g, F.decode_encode, smul_smul,
    mul_comm, and_self, decide_true]
  exact (congrArg (PMF.map Prod.fst) (closeEval_pure _)).trans (PMF.pure_bind _ _)

private theorem bhSepBitProg_real_pure (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (bit : Bool) (tr : Fin 2 → List BHWOView) :
    let R := adaptiveRouter .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing) κ ∅
    (closeEval (R.runFrom (bhSepBitProg F (d κ) bit)
      (AdaptiveRouterState.mk ⟨{}, fun _ => []⟩ ∅ tr))).map Prod.fst = PMF.pure true := by
  intro R
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hpubA (x : F.Carrier (d κ)) (a : ℕ) : (bhHonestStateA F (d κ) x a).pubA =
      some (F.encode (d κ) ((a : ZMod (F.order (d κ))) • F.generator (d κ))) := rfl
  have hpubB (x : F.Carrier (d κ)) (a b : ℕ) : (bhHonestStateB F (d κ) x a b).pubB =
      some (F.encode (d κ) ((b : ZMod (F.order (d κ))) • F.generator (d κ))) := rfl
  dsimp only [bhSepBitProg, bhSepPrefix, bhSepPhase1]
  simp only [bind_assoc]
  refine (bhWriteOnce_step_party F d κ 0 (.send _) _ _ _).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_fresh, recordCoins_map_unifFinVal, closeEval_bind,
    closeEval_sample, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun aFin _ => ?_).trans (PMF.bind_const _ _)
  rw [recordCoinsFrom_pure, closeEval_pure, PMF.pure_bind]; dsimp only
  generalize hT₁ : (fun j : Fin 2 => if j = 0 then _ else []) = tapes₁
  have ht1 : tapes₁ 1 = [] := by simp [← hT₁, hne]
  clear hT₁
  refine (bhWriteOnce_step_net F d κ .leakA _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubA, bhLeakWord, bind_assoc]
  refine (bhWriteOnce_step_net F d κ (.deliverA _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverA_honest_fresh, closeEval_pure, PMF.pure_bind]; dsimp only
  refine (bhWriteOnce_step_party F d κ 1 .recv _ _ _).trans ?_
  simp only [hne, ↓reduceIte, bhRecvStep_honest_afterA, recordCoins_map_unifFinVal, closeEval_bind,
    closeEval_sample, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun bFin _ => ?_).trans (PMF.bind_const _ _)
  rw [recordCoinsFrom_pure, closeEval_pure, PMF.pure_bind]; dsimp only
  generalize hT₂ : (fun j : Fin 2 => if j = 1 then tapes₁ 1 ++ _ else tapes₁ j) = tapes₂
  have ht1' : bhExtractFirstCoin (some (tapes₂ 1)) = some bFin.val := by
    simp [← hT₂, ht1, bhExtractFirstCoin]
  clear hT₂
  refine (bhWriteOnce_step_net F d κ .leakB _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubB, bind_assoc]
  refine (bhWriteOnce_step_net F d κ (.deliverB _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverB_honest_afterB, closeEval_pure, PMF.pure_bind]
  simp only [pure_bind]
  exact bhSepPhase2_real_pure F d κ bit aFin.val bFin.val tapes₂ ht1' _

/-- In the real execution on `(bhOTPChannel F d).withWriteOnce .nonErasing` against the adaptive
dummy adversary (`C₀ = ∅`), `bhWriteOnceSepEnv` outputs `true` with probability `1`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnv_real (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhWriteOnceSepEnv F d) κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary]
  let P := (bhOTPChannel F d).withWriteOnce .nonErasing
  let R := adaptiveRouter .adaptive P κ ∅
  change closeEval (R.link (bhWriteOnceSepEnv F d κ z)) = PMF.pure true
  dsimp only [Machine.link, bhWriteOnceSepEnv]
  rw [closeEval_bind, closeEval_sample]
  let ws₀ : BHWOState := ⟨{}, fun _ => []⟩
  let rs₀ : R.State := AdaptiveRouterState.mk ws₀ ∅ (fun i => [P.view κ i ws₀])
  have hfold : P.applyInitialCorruptions κ ∅ ws₀ = ws₀ :=
    (withWriteOnce_applyInitialCorruptions_eq (bhOTPChannel F d) .nonErasing κ ∅ ws₀).trans
      (by rw [applyInitialCorruptions_bhOTPChannel]; rfl)
  have hinit : R.init.eval = PMF.pure rs₀ := by
    change ProbComp.eval ((fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) <$> pure ({} : BHState) >>=
      fun s₀ => pure (AdaptiveRouterState.mk (P.applyInitialCorruptions κ ∅ s₀) ∅
        (fun i => [P.view κ i (P.applyInitialCorruptions κ ∅ s₀)]) : R.State)) = PMF.pure rs₀
    rw [map_pure, pure_bind]
    change ProbComp.eval (pure (AdaptiveRouterState.mk (P.applyInitialCorruptions κ ∅ ws₀) ∅
      (fun i => [P.view κ i (P.applyInitialCorruptions κ ∅ ws₀)]) : R.State)) = PMF.pure rs₀
    rw [hfold, ProbComp.eval_pure]; rfl
  rw [hinit, PMF.pure_bind, closeEval_map, Machine.runFrom_bind, closeEval_bind,
    Machine.runFrom_sample, closeEval_map, closeEval_sample, PMF.bind_map, PMF.map_bind]
  exact (PMF.bind_congr_on_support _ _ _ fun bf _ =>
    bhSepBitProg_real_pure F d κ (decide (bf.val = 1)) _).trans (PMF.bind_const _ _)

/-! ### Ideal-world probability `≤ 1 / 2` for every simulator `S` -/

private def bhSepGood (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool)
    (t : BHWordTriple) : Prop :=
  ∃ (aElem bElem cElem : F.Carrier desc) (b : ℕ),
    F.decode desc t.wA = some aElem ∧ F.decode desc t.wB = some bElem ∧
    F.decode desc t.wC = some cElem ∧
    (b : ZMod (F.order desc)) • F.generator desc = bElem ∧
    (if bit then F.generator desc else 0) + (b : ZMod (F.order desc)) • aElem = cElem

private def bhSepGoodOpt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool) :
    Option BHWordTriple → Prop
  | some t => bhSepGood F desc bit t
  | none => False

private theorem bhSepGood_of_check {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {bit : Bool} {t : BHWordTriple} {rep : CorruptionReport BHWOView}
    (h : bhSepCheck F desc bit t.wA t.wB t.wC rep = true) : bhSepGood F desc bit t := by
  dsimp only [bhSepCheck] at h
  cases hA : F.decode desc t.wA <;> simp only [hA, Bool.false_eq_true] at h
  cases hB : F.decode desc t.wB <;> simp only [hB, Bool.false_eq_true] at h
  cases hC : F.decode desc t.wC <;> simp only [hC, Bool.false_eq_true] at h
  cases hb : bhExtractFirstCoin rep.current.tape <;> simp only [hb, Bool.false_eq_true] at h
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  exact ⟨_, _, _, _, hA, hB, hC, h1, h2⟩

private theorem not_bhSepGoodOpt_both (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (o : Option BHWordTriple)
    (h0 : bhSepGoodOpt F desc false o) (h1 : bhSepGoodOpt F desc true o) : False := by
  cases o with
  | none => exact h0
  | some t =>
    obtain ⟨a₀, b₀, c₀, k₀, hA₀, hB₀, hC₀, hbg₀, hmc₀⟩ := h0
    obtain ⟨a₁, b₁, c₁, k₁, hA₁, hB₁, hC₁, hbg₁, hmc₁⟩ := h1
    obtain rfl : a₀ = a₁ := Option.some.inj (hA₀.symm.trans hA₁)
    obtain rfl : b₀ = b₁ := Option.some.inj (hB₀.symm.trans hB₁)
    obtain rfl : c₀ = c₁ := Option.some.inj (hC₀.symm.trans hC₁)
    have hk : (k₀ : ZMod (F.order desc)) = (k₁ : ZMod (F.order desc)) :=
      F.smul_generator_injective desc (hbg₀.trans hbg₁.symm)
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmc₀
    simp only [↓reduceIte] at hmc₁
    rw [hk] at hmc₀
    exact F.generator_ne_zero desc (add_right_cancel (hmc₁.trans (by rw [zero_add, hmc₀])))

private theorem pmf_bind_le_map_indicator {α β : Type} (ν : PMF (α × β)) (P : α → Prop)
    [DecidablePred P] (g : α × β → PMF Bool) (hg : ∀ a b, ¬P a → g (a, b) true = 0) :
    ν.bind g true ≤ ∑' a, (ν.map Prod.fst) a * if P a then (1 : ℝ≥0∞) else 0 := by
  rw [PMF.bind_apply]
  have hrhs : ∑' a, (ν.map Prod.fst) a * (if P a then (1 : ℝ≥0∞) else 0) =
      ∑' y, ν y * if P y.1 then (1 : ℝ≥0∞) else 0 := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_eq_single y.1 (fun o ho => by simp [ho])]
    simp only [↓reduceIte]
  rw [hrhs]
  refine tsum_le_tsum fun ⟨a, b⟩ => mul_le_mul' le_rfl ?_
  by_cases h : P a
  · simp [h, PMF.coe_le_one]
  · simp [h, hg a b h]

private theorem pmf_exclusive_indicator_sum_le_one {α : Type} (μ : PMF α) (P₀ P₁ : α → Prop)
    [DecidablePred P₀] [DecidablePred P₁] (hdisj : ∀ a, P₀ a → P₁ a → False) :
    (∑' a, μ a * if P₀ a then (1 : ℝ≥0∞) else 0) +
      (∑' a, μ a * if P₁ a then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  rw [← tsum_add]
  refine (tsum_le_tsum fun a => ?_).trans (PMF.tsum_coe μ).le
  by_cases h0 : P₀ a
  · have h1 : ¬P₁ a := hdisj a h0; simp [h0, h1]
  · by_cases h1 : P₁ a <;> simp [h0, h1]

private theorem fsmtWOExec_dead_runFrom {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (S : FsmtWOSim) (κ : ℕ) (prog : ProbOracleComp BHWriteOnceSpec α)
    (st : (S.machine κ).State × FsmtWORouterState) (hd : fsmtWODead st.2 = true)
    {x : α × ((S.machine κ).State × FsmtWORouterState)}
    (hx : x ∈ (closeEval ((adaptiveExecMachine .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ).runFrom prog st)).support) :
    fsmtWODead x.2.2 = true :=
  Machine.mem_support_closeEval_runFrom_invariant
    (adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ)
    (fun _ => True) (fun a b => fsmtWODead a.2 = true → fsmtWODead b.2 = true)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) st hx
    (fun q ⟨sA, r⟩ {y} _ hy hd' => fsmtWOExec_dead_keep F d S κ q sA r hd' hy) hd

private theorem bhSepPhase2_out_none {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {S : FsmtWOSim} {κ : ℕ} {ab : List Bool × List Bool}
    {st : (S.machine κ).State × FsmtWORouterState}
    {y : Option BHWordTriple × ((S.machine κ).State × FsmtWORouterState)}
    (hy : y ∈ (closeEval ((adaptiveExecMachine .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ).runFrom
      (bhSepPhase2 ab) st)).support) (hdy : fsmtWODead y.2.2 = true) : y.1 = none := by
  let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
  let M := adaptiveExecMachine .adaptive Fwo S κ
  dsimp only [bhSepPhase2] at hy
  let kStatus (t? : Option BHWordTriple) : ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) :=
    match t? with
    | none => pure none
    | some t => ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status) >>= fun cPre =>
        pure (if isEmptyCorrupt cPre then some t else none)
  have h1 : closeEval (M.runFrom (bhSepPhase2Body ab >>= kStatus) st) =
      (closeEval (M.runFrom (bhSepPhase2Body ab) st)).bind
        fun x => closeEval (M.runFrom (kStatus x.1) x.2) :=
    (congrArg closeEval (Machine.runFrom_bind M (bhSepPhase2Body ab) kStatus st)).trans
      (closeEval_bind _ _)
  obtain ⟨x, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp (congrArg PMF.support h1 ▸ hy)
  dsimp only [kStatus] at hy
  cases hx1 : x.1 with
  | none =>
    simp only [hx1] at hy
    exact congrArg Prod.fst (mem_support_closeEval_pure.mp hy)
  | some t =>
    simp only [hx1] at hy
    have h2 : closeEval (M.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status)
        >>= fun cPre => pure (if isEmptyCorrupt cPre then some t else none)) x.2) =
        (closeEval ((M.handle (.inl .status)).run x.2)).bind fun z =>
          closeEval (M.runFrom (pure (if isEmptyCorrupt z.1 then some t else none)) z.2) :=
      (congrArg closeEval ((Machine.runFrom_bind M _ _ x.2).trans
        (congrArg (· >>= _) (Machine.runFrom_query M (.inl .status) x.2)))).trans
        (closeEval_bind _ _)
    have hst : closeEval ((M.handle (.inl .status)).run x.2) = PMF.pure (x.2.2.corrupted, x.2) :=
      (congrArg closeEval (adaptiveExecMachine_handle_inl_status .adaptive Fwo S κ x.2.1 x.2.2)
        ).trans (closeEval_pure _)
    have h3 := h2.trans ((congrArg (fun μ => PMF.bind μ _) hst).trans
      ((PMF.pure_bind _ _).trans (closeEval_pure _)))
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp (congrArg PMF.support h3 ▸ hy)
    simp [isEmptyCorrupt, of_decide_eq_true hdy]

private theorem bhSepPhase2_dead_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (ab : List Bool × List Bool)
    (st : (S.machine κ).State × FsmtWORouterState) (hd : fsmtWODead st.2 = true) :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom (bhSepPhase2 ab) st)).map Prod.fst = PMF.pure none := by
  intro M
  refine (PMF.bind_congr_on_support _ _ _ fun y hy => ?_).trans (PMF.bind_const _ _)
  simp [bhSepPhase2_out_none hy (fsmtWOExec_dead_runFrom F d S κ (bhSepPhase2 ab) st hd hy)]

private theorem bhSepPrefix_dead_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (w : List Bool) (st : (S.machine κ).State × FsmtWORouterState)
    (hd : fsmtWODead st.2 = true) :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom (bhSepPrefix w) st)).map Prod.fst = PMF.pure none := by
  intro M
  dsimp only [bhSepPrefix]
  have hq : closeEval (M.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec)
      (.inl (.party 0 (.send w))) >>= fun _ => bhSepPhase1 >>= fun ab? =>
        match ab? with | none => pure none | some ab => bhSepPhase2 ab) st) =
      (closeEval ((M.handle (.inl (.party 0 (.send w)))).run st)).bind fun x1 =>
        closeEval (M.runFrom (bhSepPhase1 >>= fun ab? =>
          match ab? with | none => pure none | some ab => bhSepPhase2 ab) x1.2) :=
    (congrArg closeEval ((Machine.runFrom_bind M _ _ st).trans
      (congrArg (· >>= _) (Machine.runFrom_query M (.inl (.party 0 (.send w))) st)))).trans
      (closeEval_bind _ _)
  refine (congrArg (PMF.map Prod.fst) hq).trans ((PMF.map_bind _ _ _).trans ?_)
  refine (PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_).trans (PMF.bind_const _ _)
  have hd1 := fsmtWOExec_dead_keep F d S κ _ st.1 st.2 hd hx1
  have hb : closeEval (M.runFrom (bhSepPhase1 >>= fun ab? =>
      match ab? with | none => pure none | some ab => bhSepPhase2 ab) x1.2) =
      (closeEval (M.runFrom bhSepPhase1 x1.2)).bind fun x2 =>
        closeEval (M.runFrom (match x2.1 with | none => pure none | some ab => bhSepPhase2 ab)
          x2.2) :=
    (congrArg closeEval (Machine.runFrom_bind M bhSepPhase1 _ x1.2)).trans (closeEval_bind _ _)
  refine (congrArg (PMF.map Prod.fst) hb).trans ((PMF.map_bind _ _ _).trans ?_)
  refine (PMF.bind_congr_on_support _ _ _ fun x2 hx2 => ?_).trans (PMF.bind_const _ _)
  have hd2 := fsmtWOExec_dead_runFrom F d S κ bhSepPhase1 x1.2 hd1 hx2
  cases x2.1 with
  | none => exact (congrArg (PMF.map Prod.fst) (closeEval_pure _)).trans (PMF.pure_bind _ _)
  | some ab => exact bhSepPhase2_dead_none F d S κ ab x2.2 hd2

private theorem bhSepPrefix_step_honest (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (hc0 : S.initial κ = ∅) (sS : (S.machine κ).State)
    (w : List Bool) (hw : F.isElem (d κ, w) = true) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState := ⟨{ secParam := κ }, fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    let r0 : PartyActivationRecord SmtInput (List Bool) (Option (List Bool)) :=
      { input := .send w, output := none, coins := [], postView := some w }
    let ws₁ : FsmtWOState :=
      ⟨{ secParam := κ, msg := some w }, fun j => if j = 0 then [r0] else []⟩
    let rs₁ : FsmtWORouterState := Fwo.recordSnapshot κ ws₁ ∅ rs₀.trace
    (closeEval (M.runFrom (bhSepPrefix w) (sS, rs₀))).map Prod.fst =
      closeEval (M.runFrom bhSepPhase1 (sS, rs₁) >>= fun x =>
        match x.1 with
        | none => pure none
        | some ab => Prod.fst <$> M.runFrom (bhSepPhase2 ab) x.2) := by
  intro Fwo M ws₀ rs₀ r0 ws₁ rs₁
  dsimp only [bhSepPrefix]
  have hp1 : (M.handle (.inl (.party 0 (.send w)))).run (sS, rs₀) = pure (none, (sS, rs₁)) := by
    refine (adaptiveExecMachine_handle_inl_party .adaptive Fwo S κ 0 (.send w) sS rs₀).trans ?_
    simp only [rs₀, rs₁, ws₀, ws₁, r0, hc0, Finset.notMem_empty, ↓reduceIte, Fwo,
      AdaptiveProtocol.withWriteOnce, fsmtGroupAdaptive, IdealFunctionality.toAdaptive,
      fsmtGroupReveal, fsmt, SmtState.input, StateT.run, ProbOracleComp.sample_pure,
      recordCoins, recordCoinsFrom_pure, pure_bind, List.nil_append, hw, Option.isNone_none,
      Bool.and_self]
    rfl
  have h1 : M.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 0 (.send w)))
      >>= fun _ => bhSepPhase1 >>= fun ab? =>
        match ab? with | none => pure none | some ab => bhSepPhase2 ab) (sS, rs₀) =
      M.runFrom bhSepPhase1 (sS, rs₁) >>= fun x =>
        M.runFrom (match x.1 with | none => pure none | some ab => bhSepPhase2 ab) x.2 :=
    (Machine.runFrom_bind M _ _ _).trans ((congrArg (· >>= _) (Machine.runFrom_query M _ _)).trans
      ((congrArg (· >>= _) hp1).trans ((pure_bind _ _).trans (Machine.runFrom_bind M _ _ _))))
  refine (congrArg (PMF.map Prod.fst ∘ closeEval) h1).trans ?_
  rw [Function.comp_apply, closeEval_bind, PMF.map_bind, closeEval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  cases x.1 with
  | none =>
    exact (congrArg (PMF.map Prod.fst) (closeEval_pure _)).trans
      ((PMF.pure_bind _ _).trans (closeEval_pure _).symm)
  | some ab => exact (closeEval_map Prod.fst _).symm

private theorem queriesSatisfy_bhSepPhase1 :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ true) (fun _ => True))) bhSepPhase1 := by
  refine .bind (.query trivial) fun rA => ?_
  cases bhLeakWord rA with
  | none => exact .pure _
  | some _ =>
    refine .bind (.query trivial) fun _ => .bind (.query rfl) fun _ =>
      .bind (.query trivial) fun rB => ?_
    cases bhLeakWord rB with
    | none => exact .pure _
    | some _ => exact .bind (.query trivial) fun _ => .pure _

private theorem queriesSatisfy_bhSepPhase2 (ab : List Bool × List Bool) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ false) (fun _ => True)))
      (bhSepPhase2 ab) := by
  have hb : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ false) (fun _ => True)))
      (bhSepPhase2Body ab) :=
    .bind (.query rfl) fun _ => .bind (.query trivial) fun _ => .pure _
  refine .bind hb fun t? => ?_
  cases t? with
  | none => exact .pure _
  | some _ => exact .bind (.query trivial) fun _ => .pure _

private theorem bhSepPrefix_map_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (sS : (S.machine κ).State) (w₁ w₂ : List Bool)
    (hw₁ : F.isElem (d κ, w₁) = true) (hw₂ : F.isElem (d κ, w₂) = true) (t : BHWordTriple) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState := ⟨{ secParam := κ }, fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    (closeEval (M.runFrom (bhSepPrefix w₁) (sS, rs₀))).map Prod.fst (some t) ≤
      (closeEval (M.runFrom (bhSepPrefix w₂) (sS, rs₀))).map Prod.fst (some t) := by
  intro Fwo M ws₀ rs₀
  by_cases hc0 : S.initial κ = ∅
  · rw [bhSepPrefix_step_honest F d S κ hc0 sS w₁ hw₁,
        bhSepPrefix_step_honest F d S κ hc0 sS w₂ hw₂]
    let mkR (w : List Bool) : FsmtWORouterState :=
      let r0 : PartyActivationRecord SmtInput (List Bool) (Option (List Bool)) :=
        { input := .send w, output := none, coins := [], postView := some w }
      Fwo.recordSnapshot κ ⟨{ secParam := κ, msg := some w }, fun j => if j = 0 then [r0] else []⟩
        ∅ rs₀.trace
    let f (x : Option (List Bool × List Bool) × ((S.machine κ).State × FsmtWORouterState)) :
        ProbOracleComp OracleSpec.empty (Option BHWordTriple) :=
      match x.1 with
      | none => pure none
      | some ab => Prod.fst <$> M.runFrom (bhSepPhase2 ab) x.2
    have hzero : ∀ a sA r, fsmtWODead r = true → closeEval (f (a, sA, r)) (some t) = 0 :=
      fun a sA r hr => by
        cases a with
        | none => simp [f, closeEval_pure]
        | some ab =>
          exact (congrArg (fun μ : PMF _ => μ (some t)) ((closeEval_map _ _).trans
            (bhSepPhase2_dead_none F d S κ ab (sA, r) hr))).trans (by simp)
    refine fsmtWOExec_couple F d S κ true w₁ w₂ bhSepPhase1 queriesSatisfy_bhSepPhase1 sS
      (mkR w₁) (mkR w₂) ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ f f (some t)
      (fun ab? sA t₁ t₂ ht => ?_) hzero
    cases ab? with
    | none => exact le_rfl
    | some ab =>
      dsimp only [f]
      have hmask : closeEval (Prod.fst <$> M.runFrom (bhSepPhase2 ab) (sA, t₁)) (some t) =
          closeEval (M.runFrom (bhSepPhase2 ab) (sA, t₁) >>= fun x =>
            pure (if fsmtWODead x.2.2 then none else x.1)) (some t) := by
        rw [closeEval_map, closeEval_bind]
        refine congrArg (fun μ : PMF _ => μ (some t))
          (PMF.bind_congr_on_support _ _ _ fun x hx => ?_)
        rw [closeEval_pure]
        by_cases hd : fsmtWODead x.2.2 = true
        · simp [hd, bhSepPhase2_out_none hx hd]
        · simp [hd]
      have hg : closeEval (Prod.fst <$> M.runFrom (bhSepPhase2 ab) (sA, t₂)) (some t) =
          closeEval (M.runFrom (bhSepPhase2 ab) (sA, t₂) >>= fun x => pure x.1) (some t) := by
        rw [closeEval_map, closeEval_bind]
        exact congrArg (fun μ : PMF _ => μ (some t))
          (PMF.bind_congr_on_support _ _ _ fun _ _ => (closeEval_pure _).symm)
      refine le_trans (le_trans hmask.le ?_) hg.symm.le
      exact fsmtWOExec_couple F d S κ false w₁ w₂ (bhSepPhase2 ab) (queriesSatisfy_bhSepPhase2 ab)
        sA t₁ t₂ ⟨ht.cor1, ht.cor2, ht.msg1, ht.msg2, ht.fieldsEq, fun h => by cases h⟩ _ _
        (some t) (fun a _ _ _ h' => by simp [fsmtWODead, h'.cor1])
        (fun _ _ _ hx => by simp [hx, closeEval_pure])
  · exact (congrArg (fun μ : PMF _ => μ (some t))
      (bhSepPrefix_dead_none F d S κ w₁ (sS, rs₀) (decide_eq_true hc0))).le.trans (by simp)

private theorem bhSepBitProg_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (bit : Bool) (st : (S.machine κ).State × FsmtWORouterState)
    [DecidablePred (bhSepGoodOpt F (d κ) bit)] :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    let mG : F.Carrier (d κ) := if bit then F.generator (d κ) else 0
    (closeEval (M.runFrom (bhSepBitProg F (d κ) bit) st)).map Prod.fst true ≤
      ∑' o, ((closeEval (M.runFrom (bhSepPrefix (F.encode (d κ) mG)) st)).map Prod.fst) o *
        if bhSepGoodOpt F (d κ) bit o then (1 : ℝ≥0∞) else 0 := by
  intro M mG
  dsimp only [bhSepBitProg]
  have hb : closeEval (M.runFrom (bhSepPrefix (F.encode (d κ) mG) >>= bhSepTailCheck F (d κ) bit)
      st) = (closeEval (M.runFrom (bhSepPrefix (F.encode (d κ) mG)) st)).bind fun x =>
        closeEval (M.runFrom (bhSepTailCheck F (d κ) bit x.1) x.2) :=
    (congrArg closeEval (Machine.runFrom_bind M _ _ st)).trans (closeEval_bind _ _)
  refine (congrArg (fun p => (PMF.map Prod.fst p) true) hb).le.trans ?_
  rw [PMF.map_bind]
  refine pmf_bind_le_map_indicator _ (bhSepGoodOpt F (d κ) bit) _ fun o st' hng => ?_
  cases o with
  | none =>
    change (PMF.pure (false, st')).map Prod.fst true = 0
    simp [PMF.map, PMF.pure_apply]
  | some t =>
    dsimp only [bhSepTailCheck]
    have hq : closeEval (M.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec)
        (.inr (.corrupt 1)) >>= fun rCor => pure (match bhCorruptReport rCor with
          | some rep => bhSepCheck F (d κ) bit t.wA t.wB t.wC rep | none => false)) st') =
        (closeEval ((M.handle (.inr (.corrupt 1))).run st')).bind fun x =>
          closeEval (M.runFrom (pure (match bhCorruptReport x.1 with
            | some rep => bhSepCheck F (d κ) bit t.wA t.wB t.wC rep | none => false)) x.2) :=
      (congrArg closeEval ((Machine.runFrom_bind M _ _ st').trans
        (congrArg (· >>= _) (Machine.runFrom_query M (.inr (.corrupt 1)) st')))).trans
        (closeEval_bind _ _)
    refine (congrArg (fun p => (PMF.map Prod.fst p) true) hq).trans ?_
    rw [PMF.map_bind, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun x => mul_eq_zero_of_right _ ?_
    cases hrep : bhCorruptReport x.1 with
    | none => change (PMF.pure (false, x.2)).map Prod.fst true = 0; simp [PMF.map]
    | some rep =>
      have hchk : bhSepCheck F (d κ) bit t.wA t.wB t.wC rep = false :=
        Bool.eq_false_iff.mpr fun ht => hng (bhSepGood_of_check ht)
      change (PMF.pure (bhSepCheck F (d κ) bit t.wA t.wB t.wC rep, x.2)).map Prod.fst true = 0
      simp [hchk, PMF.map]

private theorem bhSepBit_ideal_le_half (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (sS : (S.machine κ).State) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState := ⟨{ secParam := κ }, fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    (closeEval (M.runFrom (ProbOracleComp.sample (spec := BHWriteOnceSpec) (ProbComp.unifFin 1) >>=
      fun bf => bhSepBitProg F (d κ) (decide (bf.val = 1))) (sS, rs₀))).map Prod.fst true ≤
      1 / 2 := by
  intro Fwo M ws₀ rs₀
  let _ : DecidablePred (bhSepGoodOpt F (d κ) false) := Classical.decPred _
  let _ : DecidablePred (bhSepGoodOpt F (d κ) true) := Classical.decPred _
  have hstep : closeEval (M.runFrom (ProbOracleComp.sample (spec := BHWriteOnceSpec)
      (ProbComp.unifFin 1) >>= fun bf => bhSepBitProg F (d κ) (decide (bf.val = 1))) (sS, rs₀)) =
      (ProbComp.unifFin 1).eval.bind fun bf =>
        closeEval (M.runFrom (bhSepBitProg F (d κ) (decide (bf.val = 1))) (sS, rs₀)) := by
    refine ((congrArg closeEval (Machine.runFrom_bind M _ _ (sS, rs₀))).trans
      (closeEval_bind _ _)).trans ?_
    have hcl : closeEval (M.runFrom (ProbOracleComp.sample (spec := BHWriteOnceSpec)
        (ProbComp.unifFin 1)) (sS, rs₀)) =
        (ProbComp.unifFin 1).eval.map fun bf => (bf, (sS, rs₀)) :=
      (congrArg closeEval (Machine.runFrom_sample M _ (sS, rs₀))).trans
        ((closeEval_map _ _).trans (congrArg (PMF.map _) (closeEval_sample _)))
    exact (congrArg (fun μ => PMF.bind μ _) hcl).trans (PMF.bind_map _ _ _)
  refine (congrArg (fun p => (PMF.map Prod.fst p) true) hstep).le.trans ?_
  rw [PMF.map_bind, PMF.bind_apply, ProbComp.eval_unifFin, tsum_fintype, Fin.sum_univ_two]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Fin.val_zero, Fin.val_one, decide_true,
    show decide ((0 : ℕ) = 1) = false by decide, ← mul_add]
  have h0 := bhSepBitProg_ideal_le F d S κ false (sS, rs₀)
  have h1 := bhSepBitProg_ideal_le F d S κ true (sS, rs₀)
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  have h1' : (closeEval (M.runFrom (bhSepBitProg F (d κ) true) (sS, rs₀))).map Prod.fst true ≤
      ∑' o, ((closeEval (M.runFrom (bhSepPrefix (F.encode (d κ) 0)) (sS, rs₀))).map Prod.fst) o *
        if bhSepGoodOpt F (d κ) true o then (1 : ℝ≥0∞) else 0 := by
    refine h1.trans (tsum_le_tsum fun o => ?_)
    cases o with
    | none => simp [bhSepGoodOpt]
    | some t =>
      exact mul_le_mul' (bhSepPrefix_map_le F d S κ sS (F.encode (d κ) (F.generator (d κ)))
        (F.encode (d κ) 0) (F.isElem_encode _ _) (F.isElem_encode _ _) t) le_rfl
  rw [one_div]
  refine (mul_le_mul' le_rfl ((add_le_add h0 h1').trans
    (pmf_exclusive_indicator_sum_le_one _ (bhSepGoodOpt F (d κ) false) (bhSepGoodOpt F (d κ) true)
      (not_bhSepGoodOpt_both F (d κ))))).trans (le_of_eq (mul_one _))

/-- For **every** adaptive simulator `S` (without complexity or call-budget restrictions), the
ideal execution of `bhWriteOnceSepEnv` against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`
outputs `true` with probability at most `1 / 2`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnv_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
      (bhWriteOnceSepEnv F d) κ z).eval true ≤ 1 / 2 := by
  let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
  let ws₀ : FsmtWOState := ⟨{ secParam := κ }, fun _ => []⟩
  have hfold : Fwo.applyInitialCorruptions κ (S.initial κ) ws₀ = ws₀ := by
    have hfin : List.finRange 2 = [0, 1] := by decide
    refine (withWriteOnce_applyInitialCorruptions_eq (fsmtGroupAdaptive F d) .nonErasing κ
      (S.initial κ) ws₀).trans ?_
    simp only [AdaptiveProtocol.applyInitialCorruptions, hfin, List.foldl_cons, List.foldl_nil,
      fsmtGroupAdaptive, IdealFunctionality.toAdaptive, ite_self]
    rfl
  change closeEval ((adaptiveExecMachine .adaptive Fwo S κ).link (bhWriteOnceSepEnv F d κ z))
    true ≤ 1 / 2
  dsimp only [Machine.link]
  refine (congrArg (fun p => closeEval p true)
    (sample_adaptiveExecMachine_init .adaptive Fwo S κ _)).le.trans ?_
  change closeEval (ProbOracleComp.sample ((fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) <$>
    pure ({ secParam := κ } : SmtState)) >>= fun _ => _) true ≤ 1 / 2
  rw [map_pure, ProbOracleComp.sample_pure, pure_bind, closeEval_bind, closeEval_sample,
    PMF.bind_apply]
  refine (tsum_le_tsum (g := fun sS => (S.machine κ).init.eval sS * (1 / 2)) fun sS =>
    mul_le_mul' le_rfl (by
      rw [closeEval_map, hfold]
      exact bhSepBit_ideal_le_half F d S κ sS)).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Headline separation theorems -/

/-- Original result in this library's model: unconditional `≥ 1 / 2` adaptive separation showing
that for every simulator `S`, `bhWriteOnceSepEnv` distinguishes
`(bhOTPChannel F d).withWriteOnce .nonErasing` (with the dummy adversary, `C₀ = ∅`) from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with advantage at least `1 / 2`. -/
theorem advantage_bhOTP_withWriteOnce_ge_half (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) (z : List Bool) :
    (1 / 2 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel F d).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S (bhWriteOnceSepEnv F d) κ z := by
  have hreal := eval_adaptiveExec_bhWriteOnceSepEnv_real F d κ z
  have hideal : Game.succProbability
      (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
        (bhWriteOnceSepEnv F d) κ z).eval ≤ (1 / 2 : ℝ≥0) := by
    have hnn := ENNReal.toNNReal_mono (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)
      (eval_adaptiveExec_bhWriteOnceSepEnv_ideal_le F d S κ z)
    rw [show (1 / 2 : ℝ≥0∞).toNNReal = (1 / 2 : ℝ≥0) by
      rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]] at hnn
    exact hnn
  rw [adaptiveAdvantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hle1 : Game.succProbability
      (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
        (bhWriteOnceSepEnv F d) κ z).eval ≤ 1 := Game.succProbability_le_one _
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sub hle1, NNReal.coe_one, one_div, NNReal.coe_inv, NNReal.coe_ofNat]
  have hi : (Game.succProbability
      (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
        (bhWriteOnceSepEnv F d) κ z).eval : ℝ) ≤
      (2 : ℝ)⁻¹ := by simpa [one_div] using NNReal.coe_le_coe.mpr hideal
  linarith

/-- Original result in this library's model: concrete impossibility showing
`(bhOTPChannel F d).withWriteOnce .nonErasing` cannot concretely adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with any error `ε` satisfying
`ε 1 (Polynomial.C 11) κ < 1 / 2`. -/
theorem not_adaptiveEmulatesWithin_bhOTP_withWriteOnce (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (κ : ℕ) (hε : ε 1 (Polynomial.C 11) κ < 1 / 2) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) BHNetQ BHNetR)
  exact absurd ((advantage_bhOTP_withWriteOnce_ge_half F d S κ []).trans
    (hadv (bhWriteOnceSepEnv F d) (Polynomial.C 11) (bhWriteOnceSepEnv_polyBounded F d) κ []))
    (not_le_of_gt hε)

/-- Original result in this library's model: asymptotic impossibility showing
`(bhOTPChannel F d).withWriteOnce .nonErasing` does not adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` in the call-bounded adaptive UC model. -/
theorem not_adaptiveEmulates_bhOTP_withWriteOnce (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) :
    ¬ AdaptiveEmulates .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) := by
  intro h
  obtain ⟨S, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) BHNetQ BHNetR)
  obtain ⟨ν, hν, hbound⟩ := hadv (Polynomial.C 11)
  obtain ⟨κ, hκ⟩ := ((hν 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
  simp only [pow_zero, one_mul] at hκ
  exact absurd ((advantage_bhOTP_withWriteOnce_ge_half F d S κ []).trans
    (hbound (bhWriteOnceSepEnv F d) (bhWriteOnceSepEnv_polyBounded F d) κ []))
    (not_le_of_gt hκ)

end Cslib.Crypto.Protocols.UC
