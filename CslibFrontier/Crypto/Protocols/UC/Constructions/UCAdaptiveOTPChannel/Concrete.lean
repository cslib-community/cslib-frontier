/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Call-Budgeted UC Security and Zero-Pad Lower Bounds for `UCAdaptiveOTPChannel`

Resource-indexed (`Game.IndistinguishableWithin` and `AdaptiveEnvironment.PolyBounded`) theorems
for the Beaver–Haber erasing DH-OTP channel (`bhOTPChannel`):

* `Cslib.Crypto.Protocols.UC.bhExecGame`, `Cslib.Crypto.Protocols.UC.bhMidGame`,
  `Cslib.Crypto.Protocols.UC.bhWithinCalls`: concrete adaptive game and query-budget adapters.
* `Cslib.Crypto.Protocols.UC.bhHonest_succProbability_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_bhReal_pure_false_unbounded_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_bhReal_pure_false_calls_of_lt`: honest completeness (`1`)
  and `8`-call non-triviality breaks.
* `Cslib.Crypto.Protocols.UC.bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty`: `0`-error
  concrete indistinguishability whenever `∀ κ, C₀ κ ≠ ∅`.
* `Cslib.Crypto.Protocols.UC.bhOTP_static_eq_adaptive_of_noNewCorrupt`,
  `Cslib.Crypto.Protocols.UC.bhOTP_adaptiveExec_ofStatic_eq`: static-corruption special cases
  with `0` error.
* `Cslib.Crypto.Protocols.UC.bhZeroPadEnv`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_ddh_lower_bound`,
  `Cslib.Crypto.Protocols.UC.not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt`: `8`-call
  zero-padding distinguisher yielding exact advantage `(q - 1) / q ^ 2 ∈ (0, 1)` (`q = F.order
  (d κ)`) and a matching concrete DDH lower bound.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Adaptive execution games and query budgets -/

section Games

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Concrete distinguishing game obtained by running an adaptive UC execution `(P, A)` at
security parameter `κ` and fixed auxiliary input `z`. -/
@[expose] noncomputable def bhExecGame
    (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (z : List Bool)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (adaptiveExec mode P A Z κ z).eval

/-- Concrete distinguishing game wrapper around `bhMidMachine` at fixed auxiliary input `z`. -/
@[expose] noncomputable def bhMidGame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (useRand : Bool) (z : List Bool)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) : Game :=
  ((bhMidMachine F (d κ) (C₀ κ) useRand).run (Z κ z)).eval

/-- Concrete query/coin budget predicate at parameter `κ` and auxiliary input `z`:
`OracleComp.IsQueryBounded (Z κ z) q`. -/
@[expose] def bhWithinCalls (z : List Bool) (κ q : ℕ)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (Z κ z) q

/-- `AdaptiveEnvironment.PolyBounded pZ` implies `bhWithinCalls z κ (pZ.eval κ) Z` for every
`z` and `κ`. -/
theorem AdaptiveEnvironment.PolyBounded.bhWithinCalls
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR} {pZ : Polynomial ℕ}
    (hZ : Z.PolyBounded pZ) (z : List Bool) (κ : ℕ) :
    UC.bhWithinCalls z κ (pZ.eval κ) Z :=
  hZ κ z

end Games

/-! ### Query-bound helper and honest completeness -/

private theorem isQueryBounded_query_bind {ι : Type} {spec : ι → Type} {α : Type}
    (q : ι) (k : spec q → ProbOracleComp spec α) (m : ℕ)
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q)) hk).mono (by omega)

/-- Exact `1`-completeness of `bhOTPChannel F d` on `bhHonestEnv` in `Game.succProbability`
form. -/
theorem bhHonest_succProbability_eq_one (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : (κ : ℕ) → F.Carrier (d κ)) (z : List Bool) (κ : ℕ) :
    Game.succProbability
      (bhExecGame .adaptive (bhOTPChannel F d)
        (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z (bhHonestEnv F d m) κ) = 1 := by
  rw [bhExecGame, eval_adaptiveExec_bhOTP_honest_complete]
  simp [Game.succProbability]

/-- Non-triviality of `bhOTPChannel`: for any `ε κ r < 1` against all environments
(`fun _ _ _ => True`), the real adaptive execution is not concretely indistinguishable from
`PMF.pure false`. -/
theorem not_bhReal_pure_false_unbounded_of_lt
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : (κ : ℕ) → F.Carrier (d κ)) (z : List Bool) {Resource : Type*}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (bhExecGame .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z)
        (fun _ _ => PMF.pure false) (fun _ _ _ => True) ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r (bhHonestEnv F d m) trivial ?_
  simpa [Game.advantage_pure_false, bhHonest_succProbability_eq_one] using hε

/-! ### Non-empty corruption regime and static-corruption special cases -/

/-- Whenever initial corruptions `C₀ κ` are non-empty, `bhOTPChannel F d` and `bhMidMachine ...
true` are concretely `(Within, 0)`-indistinguishable for every environment class `Within`. -/
theorem bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (hC₀ : ∀ κ, C₀ κ ≠ ∅) (z : List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      AdaptiveEnvironment 2 SmtInput (List Bool)
        (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) → Prop) :
    Game.IndistinguishableWithin
      (bhExecGame .adaptive (bhOTPChannel F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) z)
      (bhMidGame F d C₀ true z) Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only [bhExecGame, bhMidGame]
  rw [eval_bhReal_eq_bhMid_false F d C₀ Z κ z,
    bhMid_nonempty_eq F (d κ) (C₀ κ) (hC₀ κ) (Z κ z), Game.advantage_self]

/-- For any non-corrupting adversary (`A.NoNewCorrupt`), static and adaptive `bhOTPChannel`
advantages against `(Q, S)` agree identically. -/
theorem bhOTP_static_eq_adaptive_of_noNewCorrupt
    {NetQ₂ NetR₂ View₂ AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Q : AdaptiveProtocol 2 SmtInput (List Bool) NetQ₂ NetR₂ View₂)
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hA : A.NoNewCorrupt)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (hS : S.NoNewCorrupt)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannel F d) Q A S Z κ z =
      adaptiveAdvantage .static (bhOTPChannel F d) Q A S Z κ z := by
  simp only [adaptiveAdvantage,
    adaptiveExec_static_eq_adaptive_of_noCorrupt (bhOTPChannel F d) A hA Z κ z,
    adaptiveExec_static_eq_adaptive_of_noCorrupt Q S hS Z κ z]

/-- Specializing `bhOTPChannel F d` to a lifted static adversary `AdaptiveAdversary.ofStatic A C`
and static environment `Z.toAdaptive` collapses adaptive execution to static
`exec (bhOTPChannel F d).toStatic`. -/
theorem bhOTP_adaptiveExec_ofStatic_eq
    {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (A : ExecAdversary 2 SmtInput (List Bool) BHNetQ BHNetR AdvQ AdvR)
    (C : ℕ → Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive (bhOTPChannel F d) (AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ z =
      exec (bhOTPChannel F d).toStatic A (C κ) Z κ z :=
  adaptiveExec_adaptive_ofStatic (bhOTPChannel F d) A C Z κ z

/-! ### `8`-call zero-padding DDH lower bound (`(q - 1) / q ^ 2 ∈ (0, 1)`) -/

private def bhZeroPadPrefix (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Unit := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send (F.encode desc 0))))
  let rA ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakA))
  let wA := match rA with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverA wA)))
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
  let rB ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakB))
  let wB := match rB with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverB wB)))
  pure ()

private def bhZeroPadTail (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Bool := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
  return match rC with | .net (.leak (some wC)) => decide (wC = F.encode desc 0) | _ => false

/-- Explicit `8`-call zero-padding environment separating real `bhOTPChannel` (`(2q - 1) / q ^ 2`)
from the random-key hybrid `bhMidMachine ... true` (`1 / q`) with exact advantage `(q - 1) /
q ^ 2`. Unlike `Core.bhHonestEnv` (`10` calls completing `deliverC` and receiver `1` output
polling), `bhZeroPadEnv` submits plaintext `0` and terminates at `leakC` without delivering `c` or
polling `1`. -/
def bhZeroPadEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  fun κ _ => bhZeroPadPrefix F (d κ) >>= fun _ => bhZeroPadTail F (d κ)

/-- `bhZeroPadEnv F d` makes at most `8` oracle queries (`6` in the prefix, `2` in the tail)
at every `(κ, z)`. -/
theorem bhZeroPadEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (bhZeroPadEnv F d κ z) 8 := by
  have hp : OracleComp.IsQueryBounded (bhZeroPadPrefix F (d κ)) 6 :=
    (isQueryBounded_query_bind _ _ 5 fun _ =>
      isQueryBounded_query_bind _ _ 4 fun _ =>
      isQueryBounded_query_bind _ _ 3 fun _ =>
      isQueryBounded_query_bind _ _ 2 fun _ =>
      isQueryBounded_query_bind _ _ 1 fun _ =>
      isQueryBounded_query_bind _ _ 0 fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have ht : ∀ _ : Unit, OracleComp.IsQueryBounded (bhZeroPadTail F (d κ)) 2 := fun _ =>
    (isQueryBounded_query_bind _ _ 1 fun _ =>
      isQueryBounded_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  exact (OracleComp.IsCostBounded.bind hp ht).mono (by decide)

/-- Uniform polynomial call-budget certificate (`Polynomial.C 8`) for `bhZeroPadEnv`. -/
theorem bhZeroPadEnv_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (bhZeroPadEnv F d).PolyBounded (Polynomial.C 8) := fun κ z => by
  rw [Polynomial.eval_C]
  exact bhZeroPadEnv_isQueryBounded F d κ z

private theorem mid_step_map {α : Type} (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (k : BHDummySpec q → ProbOracleComp BHDummySpec α) (st : BHMidState) :
    let M := bhMidMachine F desc ∅ useRand
    (Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= k) st)).map Prod.fst =
      (Machine.closeEval (bhMidHandle F desc useRand q st)).bind fun x =>
        (Machine.closeEval (M.runFrom (k x.1) x.2)).map Prod.fst := by
  intro M
  refine (congrArg (PMF.map Prod.fst)
    ((congrArg Machine.closeEval ((Machine.runFrom_bind M (ProbOracleComp.query q) k st).trans
      (congrArg (· >>= _) (Machine.runFrom_query M q st)))).trans
      (Machine.closeEval_bind _ _))).trans (PMF.map_bind _ _ _)

private theorem encode_smul_eq_encode_zero (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (x : ZMod (F.order desc)) :
    decide (F.encode desc (0 + x • F.generator desc) = F.encode desc 0) = decide (x = 0) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : x • F.generator desc ≠ (0 : ZMod (F.order desc)) • F.generator desc :=
      fun h => hx ((F.smul_generator_injective desc) h)
    rw [zero_smul] at hne
    simp [hx, (F.encode_injective desc).ne hne]

private theorem bhZeroPadPrefix_mid_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (k : Unit → ProbOracleComp BHDummySpec Bool) :
    let M := bhMidMachine F desc ∅ useRand
    (Machine.closeEval (M.runFrom (bhZeroPadPrefix F desc >>= k) (bhMidInit ∅))).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          (Machine.closeEval (M.runFrom (k ())
            { inner := bhHonestStateBDel F desc 0 a.val b.val,
              earlyCorrupt := false, bothHonestAtSend := false })).map Prod.fst := by
  intro M
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [bhZeroPadPrefix]; simp only [bind_assoc]
  refine (mid_step_map F desc useRand (.inl (.party 0 (.send (F.encode desc 0)))) _ _).trans ?_
  simp only [bhMidHandle, bhMidInit, ne_self_iff_false, decide_false, Finset.notMem_empty,
    ↓reduceIte, Option.isNone_none, Bool.not_false, Bool.and_self, F.isElem_encode,
    Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_map_unifFinVal]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  simp only [bhMidFinishSender, bhFinishArgs, Bool.not_false, ↓reduceIte, Machine.closeEval_pure,
    PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net .leakA)) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net (.deliverA _))) _ _).trans ?_
  have hdelA : bhDeliverA F desc
      (F.encode desc ((a.val : ZMod (F.order desc)) • F.generator desc))
      (bhHonestStateA F desc 0 a.val) = pure (.ack, bhHonestStateADel F desc 0 a.val) :=
    bhDeliverA_honest_fresh F desc 0 a.val
  simp only [bhMidHandle, bhNetStep, show ({ pubA := some _, senderExp := some a.val,
                                             pendingMsg := some (F.encode desc 0),
                                             honestSubmitted := true } : BHState) =
    bhHonestStateA F desc 0 a.val from rfl, hdelA, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inl (.party 1 .recv)) _ _).trans ?_
  simp only [bhMidHandle, show (bhHonestStateADel F desc 0 a.val).corrupted = ∅ from rfl,
    Finset.notMem_empty, h10, ↓reduceIte, bhRecvStep_honest_afterA, Machine.closeEval_bind,
    Machine.closeEval_sample, ProbComp.eval_map_unifFinVal]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  simp only [Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net .leakB)) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, show (bhHonestStateB F desc 0 a.val b.val).pubB =
    some (F.encode desc ((b.val : ZMod (F.order desc)) • F.generator desc)) from rfl,
    Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net (.deliverB _))) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, bhDeliverB_honest_afterB, Machine.closeEval_pure,
    PMF.pure_bind, pure_bind]
  rfl

private theorem bhZeroPadEnv_mid_false_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (z : List Bool) :
    ((bhMidMachine F desc ∅ false).run (bhZeroPadEnv F (fun _ => desc) κ z)).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          PMF.pure (decide (a * b = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ false).link
    (bhZeroPadEnv F (fun _ => desc) κ z)) = _
  simp only [Machine.link, bhMidMachine, Machine.closeEval_bind, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, bhZeroPadEnv]
  refine (bhZeroPadPrefix_mid_eval F desc false (fun _ => bhZeroPadTail F desc)).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  dsimp only [bhZeroPadTail]
  refine (mid_step_map F desc false (.inl (.party 0 .recv)) _ _).trans ?_
  simp only [bhMidHandle, bhMidFinishSender, bhFinishArgs, bhHonestStateBDel, Finset.notMem_empty,
    F.decode_encode, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
    Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc false (.inr (.net .leakC)) _ _).trans ?_
  simp only [bhMidMachine, bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind, ZMod.natCast_zmod_val, smul_smul, encode_smul_eq_encode_zero,
    Machine.runFrom_pure, PMF.pure_map]

private theorem bhZeroPadEnv_mid_true_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (z : List Bool) :
    ((bhMidMachine F desc ∅ true).run (bhZeroPadEnv F (fun _ => desc) κ z)).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r => PMF.pure (decide (r = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ true).link
    (bhZeroPadEnv F (fun _ => desc) κ z)) = _
  simp only [Machine.link, bhMidMachine, Machine.closeEval_bind, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, bhZeroPadEnv]
  refine (bhZeroPadPrefix_mid_eval F desc true (fun _ => bhZeroPadTail F desc)).trans ?_
  refine (PMF.bind_congr_on_support _ _ _ fun a _ =>
    (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)
  dsimp only [bhZeroPadTail]
  refine (mid_step_map F desc true (.inl (.party 0 .recv)) _ _).trans ?_
  simp only [bhMidHandle, bhMidFinishSender, bhFinishArgs, bhHonestStateBDel, Finset.notMem_empty,
    F.decode_encode, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte,
    Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_map_unifFinVal]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  simp only [Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc true (.inr (.net .leakC)) _ _).trans ?_
  simp only [bhMidMachine, bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind, ZMod.natCast_zmod_val, encode_smul_eq_encode_zero, Machine.runFrom_pure,
    PMF.pure_map]

private theorem prob_unif_mul_eq_zero (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
      PMF.pure (decide ((0 : ZMod q) * b = 0))) true = 1 := by
    simp [PMF.bind_const]
  have hne : ∀ a ∈ Finset.univ.erase (0 : ZMod q),
      PMF.uniformOfFintype (ZMod q) a *
        ((PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hinner : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        PMF.pure (decide (a * b = 0))) true = (q : ℝ≥0∞)⁻¹ := by
      rw [show (fun b : ZMod q => PMF.pure (decide (a * b = 0))) =
          fun b => PMF.pure (decide ((0 : ZMod q) = b)) from
          funext fun b => by simp [mul_eq_zero, ha0, eq_comm]]
      simpa only [ZMod.card] using PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
    rw [hinner, PMF.uniformOfFintype_apply, ZMod.card]
  rw [h0, PMF.uniformOfFintype_apply, ZMod.card, mul_one, Finset.sum_congr rfl hne,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul]

/-- Exact real acceptance probability `(2 * q - 1) / q ^ 2` (`q = F.order (d κ)`) of
`bhZeroPadEnv F d` against `bhOTPChannel F d`. -/
theorem bhZeroPadEnv_real_succProbability (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.succProbability
        (bhExecGame .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z (bhZeroPadEnv F d) κ) =
      ((2 * F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 := by
  set q := F.order (d κ)
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hE : (bhExecGame .adaptive (bhOTPChannel F d)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z (bhZeroPadEnv F d) κ) true =
      ↑((q : ℝ≥0)⁻¹ + ((q - 1 : ℕ) : ℝ≥0) * ((q : ℝ≥0)⁻¹ * (q : ℝ≥0)⁻¹)) := by
    rw [bhExecGame, eval_bhReal_eq_bhMid_false F d (fun _ => ∅) (bhZeroPadEnv F d) κ z,
      show bhZeroPadEnv F d κ z = bhZeroPadEnv F (fun _ => d κ) κ z from rfl,
      bhZeroPadEnv_mid_false_eval F (d κ) κ z, prob_unif_mul_eq_zero q, ENNReal.coe_add,
      ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_inv (by exact_mod_cast (by omega : q ≠ 0) : (q : ℝ≥0) ≠ 0),
      ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [Game.succProbability, hE, ENNReal.toNNReal_coe]
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_natCast]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hq0]; ring

/-- Exact random-hybrid acceptance probability `1 / q` (`q = F.order (d κ)`) of `bhZeroPadEnv F d`
against `bhMidMachine ... true`. -/
theorem bhZeroPadEnv_mid_true_succProbability (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.succProbability (bhMidGame F d (fun _ => ∅) true z (bhZeroPadEnv F d) κ) =
      (F.order (d κ) : ℝ≥0)⁻¹ := by
  let q := F.order (d κ)
  have hE : bhMidGame F d (fun _ => ∅) true z (bhZeroPadEnv F d) κ true = (q : ℝ≥0∞)⁻¹ := by
    dsimp only [bhMidGame]
    have heq : bhZeroPadEnv F d κ z = bhZeroPadEnv F (fun _ => d κ) κ z := rfl
    rw [heq, bhZeroPadEnv_mid_true_eval F (d κ) κ z]
    have h0 := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
    simpa only [@eq_comm (ZMod q) 0 _, ZMod.card] using h0
  rw [Game.succProbability, hE, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Exact distinguishing advantage `(q - 1) / q ^ 2` (`q = F.order (d κ)`) achieved by
`bhZeroPadEnv F d` between `bhOTPChannel F d` and `bhMidMachine ... true`. -/
theorem bhZeroPadEnv_advantage_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.advantage
        (bhExecGame .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z (bhZeroPadEnv F d) κ)
        (bhMidGame F d (fun _ => ∅) true z (bhZeroPadEnv F d) κ) =
      ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 := by
  set q := F.order (d κ)
  have hq_eq : F.order (d κ) = q := rfl
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  apply NNReal.coe_injective
  rw [Game.coe_advantage, bhZeroPadEnv_real_succProbability F d z κ,
    bhZeroPadEnv_mid_true_succProbability F d z κ, hq_eq]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hdiff : (2 * (q : ℝ) - 1) / (q : ℝ) ^ 2 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    field_simp [hq0]; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q)))
    (sq_nonneg _))]

/-- The exact zero-padding gap `(q - 1) / q ^ 2` lies strictly in `(0, 1)` for every prime-order
group parameter `d κ`. -/
theorem bhZeroPadEnv_advantage_pos_and_lt_one (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) :
    (0 : ℝ≥0) < ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 ∧
      ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 < 1 := by
  let q := F.order (d κ)
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hden : (0 : ℝ≥0) < (q : ℝ≥0) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) hden, (div_lt_one hden).mpr ?_⟩
  have hq_sq : q ≤ q * q := Nat.le_mul_self q
  rw [sq]
  exact_mod_cast (by omega : q - 1 < q * q)

/-- `8`-call non-triviality break against `PMF.pure false`: at budget `q ≥ 8` and
`ε κ q < (2 * F.order (d κ) - 1) / (F.order (d κ)) ^ 2`, `bhOTPChannel` is not
`(bhWithinCalls z, ε)`-indistinguishable from `PMF.pure false`. -/
theorem not_bhReal_pure_false_calls_of_lt
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (z : List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ q : ℕ) (hq : 8 ≤ q)
    (hε : ε κ q < ((2 * F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin
        (bhExecGame .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z)
        (fun _ _ => PMF.pure false) (bhWithinCalls z) ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ q (bhZeroPadEnv F d)
    ((bhZeroPadEnv_isQueryBounded F d κ z).mono hq) ?_
  simpa [Game.advantage_pure_false, bhZeroPadEnv_real_succProbability] using hε

/-- Concrete DDH lower bound from `bhZeroPadEnv`: `bhDDHDistinguisher` achieves DDH distinguishing
advantage at least `(F.order (d κ) - 1) / (F.order (d κ)) ^ 2`. -/
theorem bhZeroPadEnv_ddh_lower_bound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F (fun _ => ∅) (bhZeroPadEnv F d) z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F (fun _ => ∅) (bhZeroPadEnv F d) z) κ) := by
  rw [← bhZeroPadEnv_advantage_eq F d z κ]
  exact advantage_bhReal_bhMid_true_le_ddh F d (fun _ => ∅) (bhZeroPadEnv F d) κ z

/-- Concrete call-bounded refutation: at any budget `q ≥ 8` and error threshold
`ε κ q < (F.order (d κ) - 1) / (F.order (d κ)) ^ 2`, `bhOTPChannel` is not concretely
`(bhWithinCalls z, ε)`-indistinguishable from `bhMidMachine ... true`. -/
theorem not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (z : List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ q : ℕ) (hq : 8 ≤ q)
    (hε : ε κ q < ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin
        (bhExecGame .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) z)
        (bhMidGame F d (fun _ => ∅) true z)
        (bhWithinCalls z) ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ q (bhZeroPadEnv F d)
    ((bhZeroPadEnv_isQueryBounded F d κ z).mono hq) ?_
  rwa [bhZeroPadEnv_advantage_eq]

end Cslib.Crypto.Protocols.UC
