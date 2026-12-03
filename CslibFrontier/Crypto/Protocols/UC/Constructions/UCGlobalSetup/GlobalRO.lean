/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared Non-Programmable Global Random Oracle Setup (`gRO`)

This module defines the shared non-programmable global random oracle setup `gRO` for the
global-setup UC execution model of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`, whose
externalized global-setup setting originates with [CanettiDPW2007] (the TCC 2007 / ePrint 2006/432
primary text was not inspected, and no theorem number is claimed from it).

Unlike the local random oracle `fro`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`), `gRO outLen` is a
`GlobalSetup` whose live lazy cache is shared across the protocol, the adversary or simulator, and
the environment. Because `GlobalSetup` already receives `κ : ℕ`, `gRO outLen κ` stores only its
association-list cache `List (List Bool × List Bool)` and draws fresh `outLen κ`-bit outputs using
`sampleWord (outLen κ)` via `Cslib.memoize`.

## Design notes

* **Single-call word sampling (`sampleWord`):** `BitString.sampleList n` draws `n` fair bits
  sequentially (`n` calls). `sampleWord n` draws an `n`-bit word in a single `ProbComp.unifFin`
  call via `dyadicSample` and `BitString.lowBits` (`sampleWord_isQueryBounded`), giving
  `gRO outLen` constant per-activation call budget `1` (`gRO_isBounded`) for every output-length
  function `outLen : ℕ → ℕ`, even unconstrained ones.
* **Function-table representation (`gROFn`):** `RandomOracle.ofList` maps the association-list
  cache of `gRO` to the partial-function cache `RandomOracle.Cache` of `gROFn`
  (`handle_gROFn_ofList`), giving identical execution distributions (`eval_gExec_gRO_eq_gROFn`)
  while exposing `Function.update` commutativity for disjoint keys.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalSetup.PolyBounded`: polynomial per-activation call budget for a
  global setup.
* `Cslib.Crypto.Protocols.UC.sampleWord`: single-call uniform `n`-bit word sampler.
* `Cslib.Crypto.Protocols.UC.gRO`: shared non-programmable global random oracle with list cache.
* `Cslib.Crypto.Protocols.UC.gROFn`: equivalent partial-function-table representation of `gRO`.
* `Cslib.Crypto.Protocols.UC.liftEmptyMachine`: embed a closed machine into an open global-setup
  interface without calling `GSpec`.

## Main results

* `Cslib.Crypto.Protocols.UC.sampleWord_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_sampleWord`: budget and uniform law of `sampleWord`.
* `Cslib.Crypto.Protocols.UC.gRO_isBounded`, `Cslib.Crypto.Protocols.UC.gRO_polyBounded`,
  `Cslib.Crypto.Protocols.UC.closeEval_gRO_handle`: call budget and memoized step law of `gRO`.
* `Cslib.Crypto.Protocols.UC.closeEval_gROFn_handle`,
  `Cslib.Crypto.Protocols.UC.eval_gRO_run_eq_gROFn`,
  `Cslib.Crypto.Protocols.UC.eval_gExec_gRO_eq_gROFn`: exact equivalence of `gRO` and `gROFn`.
* `Cslib.Crypto.Protocols.UC.isBounded_liftEmptyMachine`,
  `Cslib.Crypto.Protocols.UC.liftEmptyMachine_ideal_toProtocol`,
  `Cslib.Crypto.Protocols.UC.routeCorrupt_liftEmptyMachine`: lifting closed machines into `GSpec`.
* `Cslib.Crypto.Protocols.UC.runFrom_shareRight_liftRightProgram`,
  `Cslib.Crypto.Protocols.UC.runFrom_gLiftAdversary_liftRightProgram`,
  `Cslib.Crypto.Protocols.UC.shareRight_handle_inr`,
  `Cslib.Crypto.Protocols.UC.closeEval_comp_of_pure`: shared-port wiring helpers.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: setting of sessions sharing a global functionality queried directly by
  the environment (primary text not inspected; no theorem number claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: underlying UC execution framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open scoped ENNReal

/-! ### Global-setup polynomial call budgets -/

/-- A global setup `G` has polynomial call budget `p` when at every security parameter `κ`, its
initialization and every activation make at most `p.eval κ` calls. -/
def GlobalSetup.PolyBounded {ιG : Type} {GSpec : ιG → Type} (G : GlobalSetup GSpec)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (G κ).IsBounded (p.eval κ)

/-! ### Single-call uniform bit-string sampler -/

/-- Single-call uniform `len`-bit word sampler reusing `dyadicSample` and `BitString.lowBits`.
Unlike `BitString.sampleList len` (which makes `len` fair-bit draws), this uses `1` draw regardless
of `len`, so `gRO outLen` has constant call budget `1` for every `outLen : ℕ → ℕ`. -/
def sampleWord (len : ℕ) : ProbComp (List Bool) :=
  BitString.lowBits len <$> dyadicSample (fun _ => len) 0

/-- `sampleWord len` makes at most `1` uniform draw for every word length `len`. -/
theorem sampleWord_isQueryBounded (len : ℕ) : (sampleWord len).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (dyadicSample_isQueryBounded (fun _ => len) 0)

/-- `sampleWord len` has the exact uniform distribution `BitString.uniformList len` on `len`-bit
words. -/
@[simp] theorem eval_sampleWord (len : ℕ) : (sampleWord len).eval = BitString.uniformList len := by
  have hcard : 2 ^ len - 1 + 1 = 2 ^ len := Nat.sub_add_cancel Nat.one_le_two_pow
  let e : Fin (2 ^ len - 1 + 1) ≃ BitString len :=
    (finCongr hcard).trans (BitString.equivFin len).symm
  have hfun : (fun x : Fin (2 ^ len - 1 + 1) => BitString.lowBits len x.val) =
      List.ofFn ∘ e := by
    funext x
    exact BitString.lowBits_eq_ofFn_equivFin_symm len (finCongr hcard x)
  calc (sampleWord len).eval
      = (PMF.uniformOfFintype (Fin (2 ^ len - 1 + 1))).map
          (fun x => BitString.lowBits len x.val) := by
        simp only [sampleWord, dyadicSample, ProbComp.eval_map, ProbComp.eval_bind,
          ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rfl
    _ = ((PMF.uniformOfFintype (Fin (2 ^ len - 1 + 1))).map e).map List.ofFn := by
        rw [hfun, ← PMF.map_comp]
    _ = BitString.uniformList len := by
        rw [PMF.uniformOfFintype_map_equiv e]
        rfl

/-! ### Shared non-programmable global random oracle `gRO` -/

/-- Shared non-programmable global random oracle `gRO outLen` on arbitrary bitstring queries
returning uniform `outLen κ`-bit bitstrings via `Cslib.memoize`. The state holds only the lazy
association list `List (List Bool × List Bool)`. -/
def gRO (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := List (List Bool × List Bool)
    init := pure []
    handle := fun q cache =>
      ProbOracleComp.sample ((memoize (fun _ => sampleWord (outLen κ)) q).run cache) }

/-- `gRO outLen κ` makes at most `1` call per activation on every cache state. -/
theorem gRO_isBounded (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q cache => ?_⟩
  refine Machine.isQueryBounded_sample ?_
  change (memoize (fun _ => sampleWord (outLen κ)) q cache).IsQueryBounded 1
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    rw [memoize_of_none _ _ _ h]
    exact ((sampleWord_isQueryBounded (outLen κ)).bind fun v =>
      OracleComp.IsCostBounded.pure (v, (q, v) :: cache) 0).mono (by omega)

/-- `gRO outLen` has constant polynomial call budget `1`. -/
theorem gRO_polyBounded (outLen : ℕ → ℕ) : (gRO outLen).PolyBounded 1 := fun κ => by
  rw [Polynomial.eval_one]
  exact gRO_isBounded outLen κ

/-- Closed evaluation of one `gRO outLen κ` activation reduces directly to `Cslib.memoize` over
`BitString.uniformList (outLen κ)`. -/
theorem closeEval_gRO_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) =
      memoize (fun _ => BitString.uniformList (outLen κ)) q cache := by
  dsimp only [gRO, StateT.run]
  rw [Machine.closeEval_sample, ProbComp.eval_memoize]
  simp only [eval_sampleWord]

/-! ### Partial-function-table representation `gROFn` -/

/-- Equivalent partial-function-table representation of `gRO outLen`: stores a map
`RandomOracle.Cache (netSpec (List Bool) (List Bool))` updated via `Function.update`, avoiding
association-list ordering when reasoning about disjoint oracle queries. -/
def gROFn (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := RandomOracle.Cache (netSpec (List Bool) (List Bool))
    init := pure (fun _ => none)
    handle := fun q table =>
      match table q with
      | some v => pure (v, table)
      | none =>
        (fun v => (v, Function.update table q (some v))) <$>
          ProbOracleComp.sample (sampleWord (outLen κ)) }

/-- Closed evaluation of one `gROFn outLen κ` activation matches `RandomOracle.answer`. -/
theorem closeEval_gROFn_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (table : RandomOracle.Cache (netSpec (List Bool) (List Bool))) :
    Machine.closeEval (((gROFn outLen κ).handle q).run table) =
      RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) q table := by
  dsimp only [gROFn, StateT.run, RandomOracle.answer]
  cases h : table q with
  | some v => simp only [Machine.closeEval_pure]
  | none => simp only [Machine.closeEval_map, Machine.closeEval_sample, eval_sampleWord]

/-- `RandomOracle.ofList` intertwines each activation of `gRO` with `gROFn`. -/
theorem handle_gROFn_ofList (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    ((gROFn outLen κ).handle q).run (RandomOracle.ofList cache) =
      Prod.map _root_.id RandomOracle.ofList <$> ((gRO outLen κ).handle q).run cache := by
  dsimp only [gROFn, gRO, StateT.run, RandomOracle.ofList]
  cases h : cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    simp only [ProbOracleComp.sample_pure, map_pure, Prod.map_apply, _root_.id_eq]
  | none =>
    rw [memoize_of_none _ _ _ h]
    simp only [bind_pure_comp, ProbOracleComp.sample_map, Functor.map_map]
    congr 1
    funext v
    simp only [Prod.map_apply, _root_.id_eq, RandomOracle.ofList_cons]

/-- Running any program against `gRO outLen κ` yields the same output distribution as running it
against `gROFn outLen κ`. -/
theorem eval_gRO_run_eq_gROFn (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (program : ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    ((gRO outLen κ).run program).eval = ((gROFn outLen κ).run program).eval := by
  simp only [Machine.run, Machine.link, gRO, gROFn, ProbOracleComp.sample_pure, pure_bind]
  have h := Machine.runFrom_map_state (gROFn outLen κ) (gRO outLen κ) RandomOracle.ofList
    (handle_gROFn_ofList outLen κ) program []
  rw [RandomOracle.ofList_nil] at h
  dsimp only [gROFn, gRO] at h
  rw [h, Functor.map_map]
  rfl

/-- Any global-setup execution with `gRO outLen` has the exact same outcome distribution as the same
execution with the partial-function-table setup `gROFn outLen`. -/
theorem eval_gExec_gRO_eq_gROFn (outLen : ℕ → ℕ)
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : GlobalProtocol n In Out NetQ NetR (netSpec (List Bool) (List Bool)))
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (netSpec (List Bool) (List Bool)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) π A C Z κ z).eval =
      (GlobalExec (gROFn outLen) π A C Z κ z).eval := by
  simp only [GlobalExec, gExecMachine, Machine.run_comp]
  exact eval_gRO_run_eq_gROFn outLen κ _

/-! ### Shared-port wiring lemmas -/

/-- Querying the shared right port of `shareRight M` forwards directly to `I` without modifying
`M`'s state. -/
theorem shareRight_handle_inr {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (g : ιI) (s : M.State) :
    ((shareRight M).handle (.inr g)).run s = (fun a => (a, s)) <$> ProbOracleComp.query g := by
  dsimp only [shareRight]
  rw [StateT.run_lift, bind_pure_comp]

/-- Running a right-port program `Machine.liftRightProgram E prog` against `shareRight M` forwards
every query directly to `I` and leaves `M`'s state unchanged. -/
theorem runFrom_shareRight_liftRightProgram {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {α : Type} (M : Machine I E) (prog : ProbOracleComp I α) (s : M.State) :
    (shareRight M).runFrom (Machine.liftRightProgram E prog) s =
      (fun a => (a, s)) <$> prog := by
  have h := Machine.runFrom_interpret_of_forward (shareRight M)
    (OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (E ⊕ₒ I)) (.inl k))
      (fun q => ProbOracleComp.query (spec := E ⊕ₒ I) (.inr q)))
    (OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec I) (.inl k))
      (fun q => ProbOracleComp.query (spec := I) q))
    (fun q s' => by
      cases q with
      | inl k => exact (shareRight M).runFrom_sample (ProbComp.unifFin k) s'
      | inr g =>
        change (shareRight M).runFrom (ProbOracleComp.query (.inr g)) s' =
          (fun a => (a, s')) <$> ProbOracleComp.query g
        rw [Machine.runFrom_query]
        exact shareRight_handle_inr M g s')
    prog s
  have hid : OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec I) (.inl k))
        (fun q => ProbOracleComp.query (spec := I) q)) prog = prog := by
    have hq : OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec I) (.inl k))
        (fun q => ProbOracleComp.query (spec := I) q) =
        fun q => OracleComp.query (spec := probOracleSpec I) q := by
      funext q; cases q <;> rfl
    rw [hq, OracleComp.interpret_query_eq_self]
  rw [hid] at h
  exact h

/-- Running a direct `GSpec` program `Machine.liftRightProgram _ prog` against `gLiftAdversary A`
forwards every `GSpec` call unchanged and leaves `A`'s state unchanged. -/
theorem runFrom_gLiftAdversary_liftRightProgram {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {ιG : Type} {GSpec : ιG → Type} {α : Type}
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR))
    (prog : ProbOracleComp GSpec α) (s : A.State) :
    (gLiftAdversary (n := n) (In := In) (Out := Out) A).runFrom
        (Machine.liftRightProgram (execSpec n In Out AdvQ AdvR) prog) s =
      (fun a => (a, s)) <$>
        Machine.liftRightProgram (protocolSpec n In Out NetQ NetR) prog := by
  refine Machine.runFrom_interpret_of_forward (gLiftAdversary A) _ _ (fun q s' => ?_) prog s
  cases q with
  | inl k => exact (gLiftAdversary A).runFrom_sample (ProbComp.unifFin k) s'
  | inr g =>
    change (gLiftAdversary (n := n) (In := In) (Out := Out) A).runFrom
        (ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) (Sum.inr g)) s' =
      (fun a => (a, s')) <$>
        ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) (Sum.inr g)
    rw [Machine.runFrom_query]
    dsimp only [gLiftAdversary] at s' ⊢
    rw [StateT.run_lift, bind_pure_comp]

/-- When an activation of `M` is pure (`pure (r, sM')`), evaluating one activation of `M.comp P`
is `PMF.pure (r, (sM', sP))` without calling `P`. -/
theorem closeEval_comp_of_pure {ιJ ιE : Type} {J : ιJ → Type} {E : ιE → Type}
    (M : Machine J E) (P : Machine OracleSpec.empty J) (q : ιE)
    (sM sM' : M.State) (sP : P.State) (r : E q)
    (hpure : (M.handle q).run sM = pure (r, sM')) :
    Machine.closeEval (((M.comp P).handle q).run (sM, sP)) = PMF.pure (r, (sM', sP)) := by
  rw [Machine.closeEval_comp_handle, hpure, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  rfl

/-! ### Lifting closed machines to an open global-setup interface -/

/-- Embed a closed machine `M : Machine OracleSpec.empty E` into `Machine GSpec E` without making
any calls to `GSpec`. -/
def liftEmptyMachine {ιG ιE : Type} (GSpec : ιG → Type) {E : ιE → Type}
    (M : Machine OracleSpec.empty E) : Machine GSpec E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.sample (Machine.closeProgram ((M.handle q).run s))

/-- Lifting a closed machine preserves its per-activation call budget. -/
theorem isBounded_liftEmptyMachine {ιG ιE : Type} (GSpec : ιG → Type) {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {t : ℕ} (h : M.IsBounded t) :
    (liftEmptyMachine GSpec M).IsBounded t :=
  ⟨h.1, fun q s => Machine.isQueryBounded_sample (Machine.isQueryBounded_closeProgram (h.2 q s))⟩

/-- Lifting `F.toProtocol κ C` to `GSpec` equals `F.toGlobalProtocol κ C`. -/
theorem liftEmptyMachine_ideal_toProtocol {n : ℕ} {In Out BackQ BackR ιG : Type}
    (GSpec : ιG → Type) (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) :
    liftEmptyMachine GSpec (F.toProtocol κ C) = F.toGlobalProtocol κ C := by
  dsimp only [liftEmptyMachine, IdealFunctionality.toProtocol, IdealFunctionality.toGlobalProtocol]
  congr 1 with q s : 2
  rcases q with ⟨i, x⟩ | q <;> exact congrArg ProbOracleComp.sample (Machine.closeProgram_sample _)

/-- Activation-level commutation of `routeCorrupt` with `liftEmptyMachine GSpec`. -/
theorem handle_routeCorrupt_liftEmptyMachine {n : ℕ} {In Out NetQ NetR ιG : Type}
    (GSpec : ιG → Type) (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : P.State) :
    ((routeCorrupt C (liftEmptyMachine GSpec P)).handle q).run s =
      ProbOracleComp.sample (Machine.closeProgram (((corruptRouter C P).handle q).run s)) := by
  let s' : (liftEmptyMachine GSpec P).State := s
  change ((routeCorrupt C (liftEmptyMachine GSpec P)).handle q).run s' =
    ProbOracleComp.sample (Machine.closeProgram (((routeCorrupt C P).handle q).run s))
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | b
  · rw [routeCorrupt_handle_inl C (liftEmptyMachine GSpec P) i x s',
      routeCorrupt_handle_inl C P i x s]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact (ProbOracleComp.sample_pure _).symm.trans
        (congrArg ProbOracleComp.sample (Machine.closeProgram_pure _).symm)
    · simp only [hi, ↓reduceIte]; rfl
  · rw [routeCorrupt_handle_inr_inl C (liftEmptyMachine GSpec P) i x s',
      routeCorrupt_handle_inr_inl C P i x s]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact (ProbOracleComp.sample_map _ _).symm.trans
        (congrArg ProbOracleComp.sample (Machine.closeProgram_map _ _).symm)
    · simp only [hi, ↓reduceIte]
      exact (ProbOracleComp.sample_pure _).symm.trans
        (congrArg ProbOracleComp.sample (Machine.closeProgram_pure _).symm)
  · rw [routeCorrupt_handle_inr_inr C (liftEmptyMachine GSpec P) b s',
      routeCorrupt_handle_inr_inr C P b s]
    exact (ProbOracleComp.sample_map _ _).symm.trans
      (congrArg ProbOracleComp.sample (Machine.closeProgram_map _ _).symm)

/-- Static-corruption routing commutes with `liftEmptyMachine GSpec`. -/
theorem routeCorrupt_liftEmptyMachine {n : ℕ} {In Out NetQ NetR ιG : Type} (GSpec : ιG → Type)
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)) :
    routeCorrupt C (liftEmptyMachine GSpec P) = liftEmptyMachine GSpec (corruptRouter C P) := by
  dsimp only [routeCorrupt, corruptRouter, liftEmptyMachine]
  congr 1 with q s : 2
  exact handle_routeCorrupt_liftEmptyMachine GSpec C P q s

end Cslib.Crypto.Protocols.UC

end
