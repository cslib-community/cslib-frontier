/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Lifting Plain-Model Unauthenticated PKE MITM Impossibility to `UC.TypedPush`

Lifts the concrete quantitative MITM trade-off of
`CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE` into the statically typed single-token
`UC.TypedPush` pull bridge (`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete` and
`PullBridgeConcrete`; original library infrastructure, no external theorem transcription).

Because `mitmEnv P m0 m1 b` issues at most `6` external queries (private coin draws inside
`P.keyGen` and `P.decrypt` do not consume extra scheduler steps), `ucTypedPushGame` matches
`ucGame` identically whenever:
* the real execution uses `fuel1` with `ucPullBridgeFuel 6 1 <= fuel1 kappa z`
  (i.e., `25 <= fuel1 kappa z`,
  since `dummyAdversary` has external-query bound `1`), and
* the ideal execution against simulator `S` with external-query bound `tS` on
  `(S kappa empty).handle` uses `fuel2` with `ucPullBridgeFuel 6 tS <= fuel2 kappa z`.

## Scope and caveats

* Applies strictly to embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) via
  `ucTypedPushGame`, not arbitrary native `PushComponent` adversaries or `EnvComponent`
  environments.
* Inherits `PlainUnauthPKE`'s unauthenticated network model (party `1` uses `netPK` delivered over
  the network, ignoring the untrusted `pk'` hint in `PKEInput.encrypt pk' m`), so it does not
  contradict `UCPKE.TypedPush` (where `Z` transports `pk` authentically).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.mitmEnv_isExtQueryBounded`: external-query bound `6` for
  `mitmEnv`, independent of `P`'s coin-draw cost.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_mitmEnv_real`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_mitmEnv_fpke`: exact pull-to-push
  game equalities for `mitmEnv` at sufficient scheduler fuel.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_decryptProb_add_le_of_indistinguishableWithin`:
  concrete `Game.IndistinguishableWithin` trade-off over `ucTypedPushGame` and arbitrary
  `{Resource : Type*}` / `Within`.
* `not_ucTypedPush_fpke_indistinguishableWithin_of_perfectlyCorrect`
  (in `Cslib.Crypto.Protocols.UC.TypedPush`): concrete refutation for any perfectly correct scheme
  when `eps < 1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- `mitmEnv P m0 m1 b kappa z` issues at most `6` external queries, regardless of the private coin
draws performed by `P.keyGen` and `P.decrypt`. -/
theorem mitmEnv_isExtQueryBounded {SK : Type} (P : PlainUnauthPKE SK)
    (m0 m1 : List Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmEnv P m0 m1 b κ z) 6 := by
  have hq {Q R : Type} (q : (Fin 2 × PKEInput) ⊕ Q) :
      ProbOracleComp.IsQueryBounded
        (OracleComp.query (spec := probOracleSpec (execSpec 2 PKEInput PKEOutput Q R))
          (Sum.inr q)) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr q)
  have hs (α) (m : ProbComp α) :=
    ProbOracleComp.IsQueryBounded.sample
      (spec := execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR)) m
  simp only [mitmEnv]
  have hbud : (6 : ℕ) = 1 + (1 + (1 + (0 + (1 + (1 + (1 + 0)))))) := by omega
  rw [hbud]
  refine (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun rpk => ?_
  rcases rpk with _ | ⟨pk0 | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (hs _ (P.keyGen κ)).bind fun ⟨pkA, skA⟩ =>
    (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun rc => ?_
  rcases rc with _ | ⟨_ | (_ | c) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  exact (hs _ (P.decrypt κ skA c)).bind_pure

/-- Exact pull-to-push equality for the real-world `mitmEnv` execution at `fuel >= 25`. -/
theorem eval_exec_ucTypedPushSystem_mitmEnv_real {SK : Type} (P : PlainUnauthPKE SK)
    (fuel : ℕ → List Bool → ℕ) {κ : ℕ} (m0 m1 : List Bool) (b : Bool) (z : List Bool)
    (hfuel : ucPullBridgeFuel 6 1 ≤ fuel κ z) :
    ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel
      ⟨∅, mitmEnv P m0 m1 b, z⟩ κ =
    (UC.exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmEnv P m0 m1 b) κ z).eval :=
  ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuel
    (mitmEnv_isExtQueryBounded P m0 m1 b κ z)
    (fun q _ => by
      dsimp only [dummyAdversary, StateT.run, liftAdversary, Machine.liftRight, Machine.id]
      exact (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure) hfuel

/-- Exact pull-to-push equality for the ideal-world `fpke` execution of `mitmEnv` when
`(S kappa empty).handle` has external-query bound `tS` and
`ucPullBridgeFuel 6 tS <= fuel kappa z`. -/
theorem eval_exec_ucTypedPushSystem_mitmEnv_fpke {SK : Type} (P : PlainUnauthPKE SK)
    (S : UnauthPKESim) (fuel : ℕ → List Bool → ℕ) {κ tS : ℕ}
    (m0 m1 : List Bool) (b : Bool) (z : List Bool)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuel : ucPullBridgeFuel 6 tS ≤ fuel κ z) :
    ucTypedPushGame (fpke P.validMsg P.dummy).toProtocol S fuel
      ⟨∅, mitmEnv P m0 m1 b, z⟩ κ =
    (UC.exec (fpke P.validMsg P.dummy).toProtocol S ∅ (mitmEnv P m0 m1 b) κ z).eval :=
  ucTypedPushGame_eq_ucGame (fpke P.validMsg P.dummy).toProtocol S fuel
    (mitmEnv_isExtQueryBounded P m0 m1 b κ z) hS hfuel

/-- Concrete `Game.IndistinguishableWithin` MITM trade-off lifted into `UC.TypedPush`: for any
`{Resource : Type*}`, admissibility predicate `Within` admitting `mitmEnv P m0 m1 false` and
`mitmEnv P m0 m1 true` at resource `r`, external-query-bounded simulator `S`, and sufficient fuel
schedules `fuel1` / `fuel2`,
`decryptProb kappa m0 + decryptProb kappa m1 <= 1 + 2 * eps kappa r`. -/
theorem typedPush_decryptProb_add_le_of_indistinguishableWithin {SK : Type}
    {Resource : Type*} (P : PlainUnauthPKE SK) (S : UnauthPKESim)
    (fuel1 fuel2 : ℕ → List Bool → ℕ)
    {κ tS : ℕ} {m0 m1 : List Bool} {r : Resource}
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1) (z : List Bool)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuel1 : ucPullBridgeFuel 6 1 ≤ fuel1 κ z)
    (hfuel2 : ucPullBridgeFuel 6 tS ≤ fuel2 κ z)
    {Within : ℕ → Resource →
      UCTest 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR) → Prop}
    (hWF : Within κ r ⟨∅, mitmEnv P m0 m1 false, z⟩)
    (hWT : Within κ r ⟨∅, mitmEnv P m0 m1 true, z⟩)
    {ε : ℕ → Resource → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel1)
      (ucTypedPushGame (fpke P.validMsg P.dummy).toProtocol S fuel2)
      Within ε) :
    P.decryptProb κ m0 + P.decryptProb κ m1 ≤ 1 + 2 * ε κ r := by
  have htr := decryptProb_add_le_one_add_advantage P S hm0 hm1 hne hd z
  have hF : advantage P.toProtocol (fpke P.validMsg P.dummy).toProtocol
      (dummyAdversary 2 _ _) S ∅ (mitmEnv P m0 m1 false) κ z ≤ ε κ r := by
    have h := hind κ r ⟨∅, mitmEnv P m0 m1 false, z⟩ hWF
    rwa [eval_exec_ucTypedPushSystem_mitmEnv_real P fuel1 m0 m1 false z hfuel1,
      eval_exec_ucTypedPushSystem_mitmEnv_fpke P S fuel2 m0 m1 false z hS hfuel2] at h
  have hT : advantage P.toProtocol (fpke P.validMsg P.dummy).toProtocol
      (dummyAdversary 2 _ _) S ∅ (mitmEnv P m0 m1 true) κ z ≤ ε κ r := by
    have h := hind κ r ⟨∅, mitmEnv P m0 m1 true, z⟩ hWT
    rwa [eval_exec_ucTypedPushSystem_mitmEnv_real P fuel1 m0 m1 true z hfuel1,
      eval_exec_ucTypedPushSystem_mitmEnv_fpke P S fuel2 m0 m1 true z hS hfuel2] at h
  calc P.decryptProb κ m0 + P.decryptProb κ m1
      ≤ 1 + ε κ r + ε κ r := htr.trans (add_le_add (add_le_add le_rfl hF) hT)
    _ = 1 + 2 * ε κ r := by ring

/-- Concrete `UC.TypedPush` refutation for any perfectly correct `PlainUnauthPKE`: no
external-query-bounded simulator achieves error `eps kappa r < 1 / 2` on admissible `mitmEnv` tests
at sufficient fuel. -/
theorem not_ucTypedPush_fpke_indistinguishableWithin_of_perfectlyCorrect {SK : Type}
    {Resource : Type*} (P : PlainUnauthPKE SK) (S : UnauthPKESim)
    (fuel1 fuel2 : ℕ → List Bool → ℕ)
    {κ tS : ℕ} {m0 m1 : List Bool} {r : Resource}
    (hcorr : P.PerfectlyCorrect)
    (hm0 : P.validMsg κ m0 = true) (hm1 : P.validMsg κ m1 = true)
    (hne : m0 ≠ m1) (hd : P.dummy κ m0 = P.dummy κ m1) (z : List Bool)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuel1 : ucPullBridgeFuel 6 1 ≤ fuel1 κ z)
    (hfuel2 : ucPullBridgeFuel 6 tS ≤ fuel2 κ z)
    {Within : ℕ → Resource →
      UCTest 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR) → Prop}
    (hWF : Within κ r ⟨∅, mitmEnv P m0 m1 false, z⟩)
    (hWT : Within κ r ⟨∅, mitmEnv P m0 m1 true, z⟩)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel1)
      (ucTypedPushGame (fpke P.validMsg P.dummy).toProtocol S fuel2)
      Within ε := by
  intro hind
  have h := typedPush_decryptProb_add_le_of_indistinguishableWithin P S fuel1 fuel2
    hm0 hm1 hne hd z hS hfuel1 hfuel2 hWF hWT hind
  rw [hcorr κ m0 hm0, hcorr κ m1 hm1] at h
  have hR : (1 : ℝ) + 1 ≤ 1 + 2 * (ε κ r : ℝ) := by exact_mod_cast h
  have hεR : (ε κ r : ℝ) < 1 / 2 := by exact_mod_cast hε
  linarith

/-! ### Closed non-vacuous witness -/

private def pushOtp1Bit : PlainUnauthPKE Bool where
  keyGen _ := do
    let k ← ProbComp.unifFin 1
    let b := decide (k = 1)
    return ([b], b)
  encrypt _ pk m :=
    match pk, m with
    | [k], [b] => pure [xor k b]
    | _, _ => pure []
  decrypt _ sk c :=
    match c with
    | [b] => pure (some [xor sk b])
    | _ => pure none
  validMsg _ m := m.length == 1
  dummy _ m := List.replicate m.length false

private theorem pushOtp1Bit_perfectlyCorrect : pushOtp1Bit.PerfectlyCorrect := by
  intro κ m hm
  rcases m with _ | ⟨b, _ | _⟩ <;> simp [pushOtp1Bit] at hm
  have heq : (pushOtp1Bit.decryptGame κ [b]).eval = PMF.pure true := by
    simp only [PlainUnauthPKE.decryptGame, pushOtp1Bit, ProbComp.eval_bind, ProbComp.eval_unifFin,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor, decide_true, PMF.bind_const]
  simp only [PlainUnauthPKE.decryptProb, heq, Game.succProbability_pure_true]

private example : 0 < (1 / 4 : ℝ≥0) ∧ (1 / 4 : ℝ≥0) < 1 := by norm_num

private example (S : UnauthPKESim)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 ∅).handle q).run s) 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame pushOtp1Bit.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
      (ucTypedPushGame (fpke pushOtp1Bit.validMsg pushOtp1Bit.dummy).toProtocol S
        (fun _ _ => 25))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_ucTypedPush_fpke_indistinguishableWithin_of_perfectlyCorrect
    pushOtp1Bit S (fun _ _ => 25) (fun _ _ => 25) (κ := 0) (tS := 1)
    (m0 := [false]) (m1 := [true]) (r := ())
    pushOtp1Bit_perfectlyCorrect rfl rfl (by decide) rfl [] hS
    (by decide) (by decide) trivial trivial (ε := fun _ _ => (1 / 4 : ℝ≥0)) (by norm_num)

end Cslib.Crypto.Protocols.UC.TypedPush
