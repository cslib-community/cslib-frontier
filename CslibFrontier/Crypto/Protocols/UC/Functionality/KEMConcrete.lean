/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Information-Theoretic Secrecy and Key-Guessing Bounds for Ideal UC KEM (`fkem`)

This module proves **original library theorems** (no cited theorem) establishing multi-step
information-theoretic key secrecy and key unpredictability for `fkem` and `fkemUniform`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`) at `C = ∅` in the static-corruption,
pull-port UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`), with
unbounded local computation and no resource-budget hypotheses:

* **Adaptive-handle real-vs-fresh secrecy (`kemHiddenFunctionality`, `kemChallengeGame_eq`):**
  Wrapping party outputs of `fkem sampleKey` through `KEMOutput.mask` preserves public keys,
  ciphertext handles, and decapsulation presence while hiding session-key bits. At `C = ∅`,
  `kemChallengeGame_eq` proves that real (`b = false`) and fresh (`b = true`) challenge
  distributions coincide identically for every `sampleKey`, adversary `A`, and adaptive two-phase
  distinguisher `D : KEMChallengeEnv AdvQ AdvR`.
* **Key-guessing bounds and tightness (`kemGuessGame`, `succProbability_kemGuessGame_le`,
  `succProbability_kemGuessGame_uniform_le`, `succProbability_kemConstGuessAttack_eq`):** At
  `C = ∅`, whenever every key atom under `(sampleKey κ).eval` has probability at most `ε`, any
  guessing environment-adversary pair wins `kemGuessGame` with probability at most `ε` (and at
  most `((2 : ℝ≥0) ^ keyLen κ)⁻¹` for `fkemUniform keyLen`). `kemConstGuessAttack k₀` attains exact
  guessing probability `((sampleKey κ).eval k₀).toNNReal`, matching the uniform bound tightly.

## Scope and corrupt-party boundaries

* All results require honest parties (`C = ∅`): when `0 ∈ C`, `fkem`'s `deliverEncap` takes the
  adversary's `kAdv` rather than sampling from `sampleKey`; when `1 ∈ C`, `corruptRouter` allows
  the adversary to submit `.inl (1, .poll)` and receive `(c, k)` in clear under `fkem`, whereas
  `kemHiddenFunctionality` masks party outputs to model external views when both parties are honest.
* No running-time or query-budget restrictions are imposed (`Within`-free pointwise bounds).

## Main definitions

* `Cslib.Crypto.Protocols.UC.KEMHiddenOutput`, `Cslib.Crypto.Protocols.UC.KEMOutput.mask`,
  `Cslib.Crypto.Protocols.UC.kemHiddenFunctionality`: output-masked ideal KEM functionality.
* `Cslib.Crypto.Protocols.UC.KEMChallengeEnv`, `Cslib.Crypto.Protocols.UC.kemChallengeGame`,
  `Cslib.Crypto.Protocols.UC.kemGuessGame`: two-phase adaptive challenge and key-guessing games.
* `Cslib.Crypto.Protocols.UC.kemConstGuessAttack`: constant-key guessing environment.

## Main results

* `Cslib.Crypto.Protocols.UC.kemChallengeGame_eq`: unconditional `0`-advantage adaptive-handle
  real-vs-fresh challenge indistinguishability at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_kemGuessGame_le`,
  `Cslib.Crypto.Protocols.UC.succProbability_kemGuessGame_uniform_le`: information-theoretic
  key-guessing bounds for general `sampleKey` and `fkemUniform keyLen` at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_kemConstGuessAttack_eq`: exact baseline guessing
  probability establishing tightness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM security
  context; the pull-port UC characterizations below are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Masked-output KEM functionality, challenge game, and guessing game (`C = ∅`) -/

/-- Masked party output of `kemHiddenFunctionality`: preserves public keys, ciphertext handles,
and decapsulation presence while hiding session-key bits from party outputs. -/
inductive KEMHiddenOutput : Type
  | publicKey (pk : List Bool)
  | encapped (c : List Bool)
  | key (present : Bool)
  deriving DecidableEq, Repr

/-- Erase session-key contents from `KEMOutput`. -/
@[expose] def KEMOutput.mask : KEMOutput → KEMHiddenOutput
  | .publicKey pk => .publicKey pk
  | .encapped c _ => .encapped c
  | .key k? => .key k?.isSome

/-- `fkem sampleKey` with party outputs masked via `KEMOutput.mask`. Used at `C = ∅` (both parties
honest) to state external key secrecy and unpredictability without leaking `s.table` keys through
party `poll` ports. -/
@[expose] def kemHiddenFunctionality (sampleKey : ℕ → ProbComp (List Bool)) :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init := (fkem sampleKey).init
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor := (fkem sampleKey).onBackdoor

/-- Two-phase KEM distinguisher: `choose` drives `kemHiddenFunctionality` and picks a target
ciphertext handle `c`, and `distinguish` receives the challenge key option `kChal?` (real
`table.lookup c` vs. fresh draw) and continues interacting to output a bit. -/
structure KEMChallengeEnv (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with `kemHiddenFunctionality` and output a target handle `c`. -/
  choose : ℕ → List Bool →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool)
  /-- Phase 2: given `kChal? : Option (List Bool)`, output a distinguishing bit. -/
  distinguish : ℕ → List Bool → Option (List Bool) →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) Bool

/-- Real-vs-fresh challenge game for `kemHiddenFunctionality sampleKey` at `C = ∅`. When
`b = false`, `kChal?` is `s.table.lookup c`; when `b = true` and `c` is recorded in `s.table`,
`kChal?` is replaced by a fresh `sampleKey κ` draw. -/
@[expose] noncomputable def kemChallengeGame
    (sampleKey : ℕ → ProbComp (List Bool)) (b : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (D.choose κ z) st₀)).bind fun (c, (sA₁, s₁)) =>
      let kDist :=
        match s₁.table.lookup c with
        | none => PMF.pure none
        | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
      kDist.bind fun kChal? =>
        (Machine.closeEval (M.runFrom (D.distinguish κ z kChal?) (sA₁, s₁))).map Prod.fst

/-- Key-guessing game for `kemHiddenFunctionality sampleKey` at `C = ∅`: the adversary-environment
`G` outputs `(c, guess)` and wins iff `s.table.lookup c = some guess`. -/
@[expose] noncomputable def kemGuessGame
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) : Game :=
  let M := execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (G κ z) st₀)).map fun ((c, guess), (_, s₁)) =>
      decide (s₁.table.lookup c = some guess)

/-! ### Shadow-state decoupling for `kemChallengeGame` and `kemGuessGame` -/

private structure KEMShadowState : Type where
  kem : KEMState
  ready1FromTable : Bool := false

private noncomputable def resampleTable (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    List (List Bool × List Bool) → PMF (List (List Bool × List Bool))
  | [] => PMF.pure []
  | (c, _) :: rest =>
    (resampleTable sampleKey κ rest).bind fun tbl =>
      (sampleKey κ).eval.map fun k => (c, k) :: tbl

private noncomputable def kemStateDist (sampleKey : ℕ → ProbComp (List Bool))
    (sh : KEMShadowState) : PMF KEMState :=
  (resampleTable sampleKey sh.kem.secParam sh.kem.table).map fun tbl =>
    let r1' :=
      if sh.ready1FromTable then
        sh.kem.ready1.map fun (c, _) => (c, (tbl.lookup c).getD [])
      else sh.kem.ready1
    { sh.kem with table := tbl, ready1 := r1' }

private theorem resampleTable_isSome {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) (c : List Bool) :
    (tbl.lookup c).isSome = (sTbl.lookup c).isSome := by
  induction sTbl generalizing tbl with
  | nil =>
    supp_cases htbl [resampleTable]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k, _, rfl⟩
    rw [List.lookup_cons, List.lookup_cons]
    cases c == c₀ with
    | true => rfl
    | false => exact ih hrest

private theorem resampleTable_map_strip {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) :
    (tbl.map fun x => (x.1, ([] : List Bool))) = sTbl.map fun x => (x.1, []) := by
  induction sTbl generalizing tbl with
  | nil =>
    supp_cases htbl [resampleTable]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k, _, rfl⟩
    simp [ih hrest]

private theorem resampleTable_lookup_eq (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (sTbl : List (List Bool × List Bool)) (c : List Bool) :
    (resampleTable sampleKey κ sTbl).map (fun tbl => tbl.lookup c) =
      if (sTbl.lookup c).isSome then (sampleKey κ).eval.map some else PMF.pure none := by
  induction sTbl with
  | nil => simp [resampleTable]
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    rw [resampleTable, PMF.map_bind]
    by_cases hceq : c = c₀
    · subst hceq
      simp only [List.lookup_cons, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
      have hcongr : (fun tbl : List (List Bool × List Bool) =>
          ((sampleKey κ).eval.map fun k => (c, k) :: tbl).map (fun t => t.lookup c)) =
          fun _ => (sampleKey κ).eval.map some := by
        funext tbl; rw [PMF.map_comp]; simp [Function.comp_def]
      rw [hcongr, PMF.bind_const]
    · have hne : (c == c₀) = false := beq_false_of_ne hceq
      have hcongr : (fun tbl : List (List Bool × List Bool) =>
          ((sampleKey κ).eval.map fun k => (c₀, k) :: tbl).map (fun t => t.lookup c)) =
          fun tbl => PMF.pure (tbl.lookup c) := by
        funext tbl; rw [PMF.map_comp]
        simp only [Function.comp_def, List.lookup_cons, hne]
        exact PMF.map_const _ _
      rw [hcongr]
      change (resampleTable sampleKey κ rest).map (fun tbl => tbl.lookup c) = _
      rw [ih, List.lookup_cons, hne]

private def stripKEM (s : KEMState) : KEMState :=
  { s with
    ready1 := s.ready1.map fun x => (x.1, ([] : List Bool))
    table := s.table.map fun x => (x.1, ([] : List Bool)) }

private theorem stripKEM_lookup_isSome (tbl : List (List Bool × List Bool)) (c : List Bool) :
    ((tbl.map fun x => (x.1, ([] : List Bool))).lookup c).isSome = (tbl.lookup c).isSome := by
  induction tbl with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, _⟩
    simp only [List.map_cons, List.lookup_cons]
    cases c == c₀ <;> simp [ih]

private def KEMState.stripBackdoor (q : KEMBackQ) (s : KEMState) : KEMBackR × KEMState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then (.pending0 (some .decapRecorded), s)
      else (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncap c _ =>
    match s.pending1 with
    | none => (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then (.ack, s)
        else
          (.ack, { s with pending1 := none, ready1 := some (c, []), table := (c, []) :: s.table })
      else (.ack, { s with pending1 := none, ready1 := some (c, []) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private def kemStripFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init κ C := pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor q s := pure (s.stripBackdoor q)

private def KEMShadowState.stepBackdoor (q : KEMBackQ) (sh : KEMShadowState) :
    KEMBackR × KEMShadowState :=
  match q with
  | .deliverEncap c kAdv =>
    match sh.kem.pending1 with
    | none => (.ack, sh)
    | some pk' =>
      if !sh.kem.receiverCorrupt && sh.kem.pk == some pk' then
        if (sh.kem.table.lookup c).isSome then (.ack, sh)
        else
          (.ack,
            { kem := { sh.kem with pending1 := none, ready1 := some (c, []),
                                   table := (c, []) :: sh.kem.table }
              ready1FromTable := true })
      else
        (.ack,
          { kem := { sh.kem with pending1 := none, ready1 := some (c, kAdv) }
            ready1FromTable := false })
  | q =>
    let res := sh.kem.stripBackdoor q
    (res.1, { sh with kem := res.2 })

private def kemShadowFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMShadowState
  init κ C := pure { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x sh :=
    let (out, kem') := sh.kem.onInput i x
    pure (out.map KEMOutput.mask,
      { kem := kem'
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable })
  onBackdoor q sh := pure (sh.stepBackdoor q)

private noncomputable def execNetOracle {In Out BackQ BackR S : Type}
    (onBack : BackQ → StateT S ProbComp BackR)
    (nq : Fin 2 × In ⊕ BackQ) (s : S) : PMF (RoutedNetR Out BackR × S) :=
  match nq with
  | .inl _ => PMF.pure ((Sum.inl none : RoutedNetR Out BackR), s)
  | .inr bq => ((onBack bq).run s).eval.map fun p : BackR × S => (Sum.inr p.1, p.2)

private noncomputable def mkExecOracle {In Out BackQ BackR AdvQ AdvR S : Type}
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR) (κ : ℕ)
    (q : Fin 2 × In ⊕ AdvQ) (t : (A κ ∅).State × S) :
    PMF (execSpec 2 In Out AdvQ AdvR q × ((A κ ∅).State × S)) :=
  match q with
  | .inl (i, x) => ((onIn i x).run t.2).eval.map fun p => (p.1, (t.1, p.2))
  | .inr advQ =>
    (ProbOracleComp.runWith (execNetOracle onBack) (((A κ ∅).handle advQ).run t.1) t.2).map
      (fun ((r, sA'), sF') => (r, (sA', sF')))

private theorem closeEval_execMachine_mk_runFrom {In Out BackQ BackR AdvQ AdvR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 In Out AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sF : S) :
    Machine.closeEval ((execMachine (IdealFunctionality.mk S init onIn onBack).toProtocol
      A κ ∅).runFrom prog (sA, sF)) =
      ProbOracleComp.runWith (mkExecOracle onIn onBack A κ) prog (sA, sF) := by
  let F : IdealFunctionality 2 In Out BackQ BackR := IdealFunctionality.mk S init onIn onBack
  rw [Machine.closeEval_runFrom (execMachine F.toProtocol A κ ∅) prog (sA, sF)]
  refine congrFun (congrFun (congrArg ProbOracleComp.runWith ?_) prog) (sA, sF)
  funext q t
  rcases t with ⟨tA, tF⟩
  rcases q with ⟨i, x⟩ | advQ
  · exact closeEval_execMachine_ideal_inl_of_notMem F A κ (Finset.notMem_empty i) x (tA, tF)
  · refine (closeEval_execMachine_ideal_inr F A κ ∅ advQ tA tF).trans ?_
    dsimp only [mkExecOracle]
    refine congrArg (PMF.map _) (congrFun (congrFun (congrArg ProbOracleComp.runWith ?_) _) _)
    funext nq s
    rcases nq with ⟨i, x⟩ | bq
    · simp [execNetOracle, idealNetOracle_inl, Finset.notMem_empty]
    · simp [execNetOracle, idealNetOracle_inr, F]

private theorem runWith_mkExecOracle_party {In Out BackQ BackR AdvQ AdvR S α : Type}
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR) (κ : ℕ)
    (i : Fin 2) (x : In)
    (k : Option Out → ProbOracleComp (execSpec 2 In Out AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sF : S) :
    ProbOracleComp.runWith (mkExecOracle onIn onBack A κ) (queryParty i x >>= k) (sA, sF) =
      ((onIn i x).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (mkExecOracle onIn onBack A κ) (k p.1) (sA, p.2) := by
  dsimp only [queryParty]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [mkExecOracle, PMF.bind_map, Function.comp_def]

private theorem runWith_mkExecOracle_dummyBack {In Out BackQ BackR S α : Type}
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (bq : BackQ)
    (k : RoutedNetR Out BackR →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (sA : (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ ∅).State) (sF : S) :
    ProbOracleComp.runWith (mkExecOracle onIn onBack (dummyAdversary 2 _ _) κ)
        (queryAdv (.inr bq) >>= k) (sA, sF) =
      ((onBack bq).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (mkExecOracle onIn onBack (dummyAdversary 2 _ _) κ)
          (k (.inr p.1)) (sA, p.2) := by
  dsimp only [queryAdv]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  dsimp only [mkExecOracle]
  have hid : ((dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ ∅).handle
      (.inr bq)).run sA =
      (fun a => (a, sA)) <$> ProbOracleComp.query (Sum.inr bq) := rfl
  rw [hid, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  simp only [execNetOracle, PMF.map_comp, PMF.bind_map, Function.comp_def]
  rfl

private theorem kemStateDist_bind_deliverEncap (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (c kAdv : List Bool) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey
      (.deliverEncap c kAdv)).eval).map (fun (r, sR') =>
        ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      let res := sh.stepBackdoor (.deliverEncap c kAdv)
      (kemStateDist sampleKey res.2).map fun sR' => (Sum.inr res.1, sR') := by
  dsimp only [kemStateDist, KEMShadowState.stepBackdoor]
  cases hp : sh.kem.pending1 with
  | none =>
    rw [PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => by
      simp only [Function.comp_def, KEMState.onBackdoor, hp, ProbComp.eval_pure, PMF.pure_bind]
  | some pk' =>
    by_cases hH : !sh.kem.receiverCorrupt && sh.kem.pk == some pk'
    · by_cases hsome : (sh.kem.table.lookup c).isSome
      · simp only [hp, hH, ite_true, hsome, PMF.bind_map, PMF.map_comp]
        dsimp only [PMF.map]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => by
          simp only [Function.comp_def, KEMState.onBackdoor, hH, ite_true,
            resampleTable_isSome htbl c, hsome, ProbComp.eval_pure, PMF.pure_bind]
      · have hnone : (sh.kem.table.lookup c).isSome = false := Bool.eq_false_iff.mpr hsome
        simp only [hH, ite_true, hnone, Bool.false_eq_true, ite_false, resampleTable,
          PMF.bind_map, PMF.map_comp, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
        have htblNone : (tbl.lookup c).isSome = false :=
          (resampleTable_isSome htbl c).trans hnone
        dsimp only [Function.comp_def, PMF.map]
        simp only [KEMState.onBackdoor, hH, ite_true, htblNone, Bool.false_eq_true, ite_false,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.lookup_cons,
          beq_self_eq_true, Option.getD_some, Option.map_some]
    · simp only [hH, Bool.false_eq_true, ite_false, PMF.bind_map, PMF.map_comp]
      dsimp only [PMF.map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => by
        simp only [Function.comp_def, KEMState.onBackdoor, hH, Bool.false_eq_true, ite_false,
          ProbComp.eval_pure, PMF.pure_bind]

private theorem kemStateDist_bind_pure_backdoor (sampleKey : ℕ → ProbComp (List Bool))
    {sh sh' : KEMShadowState} {r : KEMBackR} (q : KEMBackQ)
    (hmeta : sh'.kem.secParam = sh.kem.secParam ∧ sh'.kem.table = sh.kem.table ∧
      sh'.ready1FromTable = sh.ready1FromTable ∧ sh'.kem.ready1 = sh.kem.ready1)
    (hpt : ∀ tbl ∈ (resampleTable sampleKey sh.kem.secParam sh.kem.table).support,
      let mk (k : KEMState) : KEMState :=
        { k with
          table := tbl
          ready1 := if sh.ready1FromTable then
            k.ready1.map fun (x : List Bool × List Bool) => (x.1, (tbl.lookup x.1).getD [])
          else k.ready1 }
      ((mk sh.kem).onBackdoor sampleKey q).eval.map (fun (p : KEMBackR × KEMState) =>
          ((Sum.inr p.1 : RoutedNetR KEMHiddenOutput KEMBackR), p.2)) =
        PMF.pure ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), mk sh'.kem)) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey q).eval).map
      (fun (r', sR') => ((Sum.inr r' : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      (kemStateDist sampleKey sh').map fun sR' => (Sum.inr r, sR') := by
  rcases hmeta with ⟨hsec, htbl, hrf, hr1⟩
  dsimp only [kemStateDist]
  rw [hsec, htbl, PMF.bind_map, PMF.map_comp]
  dsimp only [PMF.map] at hpt ⊢
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl hsupp => ?_
  simpa only [Function.comp_def, hsec, ← hrf, ← hr1] using hpt tbl hsupp

private theorem kemStateDist_bind_onBackdoor (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (q : KEMBackQ) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey q).eval).map
      (fun (r, sR') => ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      let res := sh.stepBackdoor q
      (kemStateDist sampleKey res.2).map fun sR' => (Sum.inr res.1, sR') := by
  cases q with
  | deliverEncap c kAdv => exact kemStateDist_bind_deliverEncap sampleKey c kAdv
  | readPending0 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · dsimp only; split_ifs with hrec <;>
        refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
          fun tbl htbl => by simp [KEMState.onBackdoor, hp, resampleTable_isSome htbl c, hrec]
  | readPending1 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl _ => ?_
    simp [KEMState.onBackdoor, ProbComp.eval_pure, PMF.pure_map]
  | deliverKeyGen pk =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    split_ifs with hcond <;>
      refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl _ => ?_ <;>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hcond <;>
      simp [KEMState.onBackdoor, hcond]
  | deliverDecap k? =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl htbl => ?_
      simp only [KEMState.onBackdoor, hp, ProbComp.eval_pure, PMF.pure_map]
      rw [resampleTable_isSome htbl c]

private theorem onInput_secParam_table (i : Fin 2) (x : KEMInput) (s : KEMState) :
    (s.onInput i x).2.secParam = s.secParam ∧ (s.onInput i x).2.table = s.table := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput] <;> split_ifs <;>
    first | exact ⟨rfl, rfl⟩ | (cases s.ready0 <;> exact ⟨rfl, rfl⟩) |
      (cases s.ready1 <;> exact ⟨rfl, rfl⟩)

private theorem kemStateDist_bind_onInput (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (i : Fin 2) (x : KEMInput) :
    (kemStateDist sampleKey sh).bind (fun sR =>
      PMF.pure ((sR.onInput i x).1.map KEMOutput.mask, (sR.onInput i x).2)) =
      let sh' : KEMShadowState :=
        { kem := (sh.kem.onInput i x).2
          ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable }
      (kemStateDist sampleKey sh').map
        fun sR' => ((sh.kem.onInput i x).1.map KEMOutput.mask, sR') := by
  obtain ⟨hsec, htbl⟩ := onInput_secParam_table i x sh.kem
  dsimp only [kemStateDist]
  rw [hsec, htbl, PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htblS => ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;> dsimp only [KEMState.onInput]
  · simp; split_ifs <;> simp
  · simp
  · simp; split_ifs <;> simp
  · cases hr0 : sh.kem.ready0 with
    | none => simp [hr0]
    | some r0 =>
      cases r0 with
      | publicKey pk => simp [KEMReady0.resolve, KEMOutput.mask]
      | key k? => simp [KEMReady0.resolve, KEMOutput.mask]
      | decapTable c =>
        simp [KEMReady0.resolve, KEMOutput.mask, resampleTable_isSome htblS c]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · cases hr1 : sh.kem.ready1 <;> cases hp1 : sh.kem.pending1 <;>
      by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hp1, hrf, show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    cases hr1 : sh.kem.ready1 <;> by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hrf, KEMOutput.mask]

private theorem kemStateDist_netOracle_sim (sampleKey : ℕ → ProbComp (List Bool))
    {AdvR β : Type} (prog : ProbOracleComp (netSpec (Fin 2 × KEMInput ⊕ KEMBackQ)
      (RoutedNetR KEMHiddenOutput KEMBackR)) (AdvR × β)) (sh : KEMShadowState) :
    (ProbOracleComp.runWith (execNetOracle (In := KEMInput) (Out := KEMHiddenOutput)
      (fun q sh => pure (sh.stepBackdoor q))) prog sh).bind
        (fun (a, sh') => (kemStateDist sampleKey sh').map fun sR' => (a, sR')) =
      (kemStateDist sampleKey sh).bind fun sR =>
        ProbOracleComp.runWith (execNetOracle (In := KEMInput) (Out := KEMHiddenOutput)
          (fun q s => s.onBackdoor sampleKey q)) prog sR := by
  refine ProbOracleComp.runWith_simulation _ _ (kemStateDist sampleKey)
    (fun nq s' => ?_) prog sh
  rcases nq with ⟨i, x⟩ | bq
  · dsimp only [execNetOracle]
    rw [PMF.pure_bind]
    rfl
  · dsimp only [execNetOracle, StateT.run]
    rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    exact (kemStateDist_bind_onBackdoor sampleKey bq).symm

private theorem runFrom_execMachine_kemStateDist (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {AdvQ AdvR α : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sh : KEMShadowState) :
    (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom prog (sA, sh))).bind
        (fun (a, (sA', sh')) =>
          (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR'))) =
      (kemStateDist sampleKey sh).bind fun sR =>
        Machine.closeEval
          ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom prog
            (sA, sR)) := by
  dsimp only [kemShadowFun, kemHiddenFunctionality, fkem]
  let onInS : Fin 2 → KEMInput → StateT KEMShadowState ProbComp (Option KEMHiddenOutput) :=
    fun i x sh => pure ((sh.kem.onInput i x).1.map KEMOutput.mask,
      { kem := (sh.kem.onInput i x).2
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable })
  let onBkS : KEMBackQ → StateT KEMShadowState ProbComp KEMBackR :=
    fun q sh => pure (sh.stepBackdoor q)
  let onInR : Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMHiddenOutput) :=
    fun i x s => pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  let onBkR : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => s.onBackdoor sampleKey q
  have hsim := ProbOracleComp.runWith_simulation (mkExecOracle onInS onBkS A κ)
    (mkExecOracle onInR onBkR A κ) (fun (sA', sh') => (kemStateDist sampleKey sh').map (sA', ·))
    (fun q ⟨sA', sh'⟩ => by
      rcases q with ⟨i, x⟩ | advQ
      · dsimp only [mkExecOracle, onInS, onInR, StateT.run]
        rw [PMF.bind_map, PMF.bind_map]
        have h := (congrArg (PMF.map fun (r, s') => (r, (sA', s')))
          (kemStateDist_bind_onInput sampleKey (sh := sh') i x)).symm
        simpa only [mkExecOracle, StateT.run, Function.comp_def, ProbComp.eval_pure,
          PMF.pure_map, PMF.pure_bind, PMF.map_comp, PMF.map_bind] using h
      · have hnet := kemStateDist_netOracle_sim sampleKey (((A κ ∅).handle advQ).run sA') sh'
        simpa only [mkExecOracle, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map (fun ((r, sA''), sR') => (r, (sA'', sR')))) hnet)
    prog (sA, sh)
  let initS : ℕ → Finset (Fin 2) → ProbComp KEMShadowState :=
    fun κ C => pure { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } }
  let initR : ℕ → Finset (Fin 2) → ProbComp KEMState :=
    fun κ C => pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  change (Machine.closeEval ((execMachine (IdealFunctionality.mk _ initS onInS onBkS).toProtocol
      A κ ∅).runFrom prog (sA, sh))).bind _ =
    (kemStateDist sampleKey sh).bind fun sR => Machine.closeEval
      ((execMachine (IdealFunctionality.mk _ initR onInR onBkR).toProtocol A κ ∅).runFrom
        prog (sA, sR))
  rw [closeEval_execMachine_mk_runFrom initS]
  simp_rw [closeEval_execMachine_mk_runFrom initR]
  change (ProbOracleComp.runWith (mkExecOracle onInS onBkS A κ) prog (sA, sh)).bind
      (fun p => (kemStateDist sampleKey p.2.2).map fun sR' => (p.1, (p.2.1, sR'))) =
    (kemStateDist sampleKey sh).bind fun sR =>
      ProbOracleComp.runWith (mkExecOracle onInR onBkR A κ) prog (sA, sR)
  simpa only [PMF.map_comp, PMF.bind_map, Function.comp_def] using hsim

private theorem stripKEM_onInput_comm (s : KEMState) (i : Fin 2) (x : KEMInput) :
    ((s.onInput i x).1.map KEMOutput.mask, stripKEM (s.onInput i x).2) =
      (((stripKEM s).onInput i x).1.map KEMOutput.mask, ((stripKEM s).onInput i x).2) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput, stripKEM, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_map]
  · split_ifs with hc <;> simp [hc]
  · split_ifs with hc <;> simp [hc]
  · cases hr0 : s.ready0 <;> simp only [hr0, Option.map_none, Prod.mk.injEq]
    next r0 => cases r0 <;> simp [KEMReady0.resolve, KEMOutput.mask, stripKEM_lookup_isSome]
  · split_ifs <;> simp
  · cases hr1 : s.ready1 <;> simp [hr1, KEMOutput.mask]

private theorem stripKEM_onBackdoor_comm (sampleKey : ℕ → ProbComp (List Bool)) {s : KEMState}
    (q : KEMBackQ) :
    (s.onBackdoor sampleKey q).eval.map (fun (r, s') => (r, stripKEM s')) =
      PMF.pure ((stripKEM s).stripBackdoor q) := by
  dsimp only [KEMState.onBackdoor, KEMState.stripBackdoor, stripKEM]
  cases q with
  | readPending0 =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [stripKEM_lookup_isSome]
    split_ifs <;> simp [hp]
  | readPending1 => simp
  | deliverKeyGen pk => split_ifs <;> simp
  | deliverDecap k? =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [stripKEM_lookup_isSome]
  | deliverEncap c kAdv =>
    rcases hp : s.pending1 with _ | pk' <;>
      simp only [hp, ProbComp.eval_pure, PMF.pure_map, stripKEM_lookup_isSome]
    have hmc (p : PMF (List Bool)) (a : KEMBackR × KEMState) :
        p.map (fun _ => a) = PMF.pure a := PMF.map_const p a
    split_ifs <;> simp [hp, ProbComp.eval_pure, PMF.map_comp, Function.comp_def, hmc]

private theorem closeEval_execMachine_real_map_fst_eq_strip
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (s : KEMState) :
    (Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom
        prog (sA, s))).map Prod.fst =
      (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom prog
        (sA, stripKEM s))).map Prod.fst := by
  dsimp only [kemHiddenFunctionality, kemStripFun, fkem]
  let onIn : Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMHiddenOutput) :=
    fun i x s => pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  let onBkR : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => s.onBackdoor sampleKey q
  let onBkS : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => pure (s.stripBackdoor q)
  change (Machine.closeEval ((execMachine (IdealFunctionality.mk _ _ onIn onBkR).toProtocol
    A κ ∅).runFrom prog (sA, s))).map Prod.fst =
      (Machine.closeEval ((execMachine (IdealFunctionality.mk _ _ onIn onBkS).toProtocol
        A κ ∅).runFrom prog (sA, stripKEM s))).map Prod.fst
  rw [closeEval_execMachine_mk_runFrom, closeEval_execMachine_mk_runFrom]
  have hst := ProbOracleComp.runWith_map_state
    (mkExecOracle onIn onBkR A κ) (mkExecOracle onIn onBkS A κ)
    (fun (sA', s') => (sA', stripKEM s'))
    (fun q ⟨sA', s'⟩ => by
      rcases q with ⟨i, x⟩ | advQ
      · simp only [mkExecOracle, onIn, StateT.run, ProbComp.eval_pure, PMF.pure_map]
        have hcomm := stripKEM_onInput_comm s' i x
        simp only [Prod.mk.injEq] at hcomm
        rw [hcomm.1, hcomm.2]
      · dsimp only [mkExecOracle]
        have hnet := ProbOracleComp.runWith_map_state (execNetOracle onBkR)
          (execNetOracle onBkS) stripKEM
          (fun nq s' => by
            rcases nq with ⟨i, x⟩ | bq
            · simp [execNetOracle, PMF.pure_map]
            · dsimp only [execNetOracle, onBkR, onBkS, StateT.run]
              simpa [PMF.map_comp, Function.comp_def, ProbComp.eval_pure, PMF.pure_map] using
                congrArg (PMF.map fun (r, s'') =>
                  ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), s''))
                  (stripKEM_onBackdoor_comm sampleKey (s := s') bq))
          (((A κ ∅).handle advQ).run sA') s'
        simpa [PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun ((r, sA''), s'') => (r, (sA'', s''))) hnet)
    prog (sA, s)
  have h' := congrArg (PMF.map Prod.fst) hst
  rw [PMF.map_comp] at h'
  exact h'

private theorem kemShadow_secParam_of_runFrom {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA₀ : (A κ ∅).State) {a : α} {sA₁ : (A κ ∅).State} {sh₁ : KEMShadowState}
    (hch : (a, (sA₁, sh₁)) ∈ (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
      prog (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).support) :
    sh₁.kem.secParam = κ := by
  refine (execMachine_invariant_of_mem_support_runFrom kemShadowFun.toProtocol A κ ∅
    (fun a b => a.kem.secParam = b.kem.secParam) (fun _ => rfl) (fun hab hbc => hab.trans hbc)
    (fun q₀ s' r hr => ?_) prog (sA₀, _) hch).symm
  rcases q₀ with ⟨i, x⟩ | bq <;>
    dsimp only [IdealFunctionality.toProtocol, kemShadowFun, StateT.run] at hr <;>
    uc_norm at hr <;> supp_cases hr
  · exact (onInput_secParam_table i x s'.kem).1.symm
  · cases bq with
    | deliverEncap c kAdv =>
      dsimp only [KEMShadowState.stepBackdoor]
      cases s'.kem.pending1 <;> [rfl; (dsimp only; split_ifs <;> rfl)]
    | readPending0 =>
      dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
      rcases s'.kem.pending0 with _ | (_ | c) <;> [rfl; rfl; (dsimp only; split_ifs <;> rfl)]
    | readPending1 => rfl
    | deliverKeyGen pk =>
      dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
      split_ifs <;> rfl
    | deliverDecap k? =>
      dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
      rcases s'.kem.pending0 with _ | (_ | c) <;> rfl

private theorem kemStateDist_stripKEM {sampleKey : ℕ → ProbComp (List Bool)}
    {sh : KEMShadowState} {s : KEMState} (hs : s ∈ (kemStateDist sampleKey sh).support) :
    stripKEM s = stripKEM sh.kem := by
  supp_cases hs [kemStateDist] with ⟨tbl, htbl, rfl⟩
  dsimp only [stripKEM]
  congr 1
  · split_ifs
    · cases sh.kem.ready1 <;> rfl
    · cases sh.kem.ready1 <;> rfl
  · exact resampleTable_map_strip htbl

private theorem bind_execMachine_kemHidden_init (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) {α : Type}
    (f : (execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).State → PMF α) :
    (execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).init.eval.bind f =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        f (sA₀, ({ secParam := κ, receiverCorrupt := false } : KEMState)) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, kemHiddenFunctionality, fkem, Machine.id]
  simp only [decide_false, Finset.notMem_empty]
  uc_norm [PMF.bind_bind]

private theorem closeEval_kemHidden_runFrom_eq_shadow
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA₀ : (A κ ∅).State) :
    Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom
        prog (sA₀, { secParam := κ, receiverCorrupt := false })) =
      (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom prog
        (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
        fun (a, (sA', sh')) => (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR')) := by
  let sh₀ : KEMShadowState := { kem := { secParam := κ, receiverCorrupt := false } }
  have hsh : kemStateDist sampleKey sh₀ = PMF.pure sh₀.kem := by
    simp [kemStateDist, resampleTable, sh₀]
  have h := (runFrom_execMachine_kemStateDist sampleKey A prog sA₀ sh₀).symm
  rwa [hsh, PMF.pure_bind] at h

private theorem kemChallengeGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) (b : Bool) :
    kemChallengeGame sampleKey b A z D κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (D.choose κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun (c, (sA₁, sh₁)) =>
            (if (sh₁.kem.table.lookup c).isSome then (sampleKey κ).eval.map some
             else PMF.pure none).bind fun kChal? =>
              (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
                (D.distinguish κ z kChal?) (sA₁, stripKEM sh₁.kem))).map Prod.fst := by
  dsimp only [kemChallengeGame]
  rw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  rw [closeEval_kemHidden_runFrom_eq_shadow sampleKey A (D.choose κ z) sA₀]
  uc_norm [PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c, sA₁, sh₁⟩ hch => ?_
  dsimp only
  have hsec := kemShadow_secParam_of_runFrom A (D.choose κ z) sA₀ hch
  uc_norm [PMF.bind_map]
  let stripRun : Option (List Bool) → PMF Bool := fun k? =>
    (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
      (D.distinguish κ z k?) (sA₁, stripKEM sh₁.kem))).map Prod.fst
  let kDist (s₁ : KEMState) : PMF (Option (List Bool)) :=
    match s₁.table.lookup c with
    | none => PMF.pure none
    | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
  trans (kemStateDist sampleKey sh₁).bind fun s₁ => (kDist s₁).bind stripRun
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun k? _ => ?_
    dsimp only [stripRun]
    rw [← kemStateDist_stripKEM hs₁]
    exact closeEval_execMachine_real_map_fst_eq_strip sampleKey A (D.distinguish κ z k?) sA₁ s₁
  · cases b
    · simp only [kDist, Bool.false_eq_true, ↓reduceIte, kemStateDist, PMF.bind_map]
      have hlk : ∀ (k? : Option (List Bool)),
          (match k? with | none => PMF.pure none | some k => PMF.pure (some k)).bind stripRun =
            stripRun k? := by rintro (_ | k) <;> exact PMF.pure_bind _ _
      simp only [hlk]
      change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).bind
        (stripRun ∘ fun tbl => tbl.lookup c) = _
      rw [← PMF.bind_map _ _ stripRun, hsec, resampleTable_lookup_eq]
    · simp only [kDist, ↓reduceIte, kemStateDist, PMF.bind_map]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_).trans
        (PMF.bind_const _ _)
      have hsome := resampleTable_isSome htbl c
      cases hlt : tbl.lookup c <;> simp [hlt, ← hsome, stripRun]

/-- **Information-theoretic adaptive-handle secrecy for `fkem`.** At `C = ∅`, for every
`sampleKey`, adversary `A`, two-phase distinguisher `D : KEMChallengeEnv AdvQ AdvR`, `κ`, and
`z`, real and fresh challenge executions of `kemHiddenFunctionality sampleKey` have identical
distributions. -/
theorem kemChallengeGame_eq (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) :
    kemChallengeGame sampleKey false A z D κ =
      kemChallengeGame sampleKey true A z D κ :=
  (kemChallengeGame_eq_shadow sampleKey A z D κ false).trans
    (kemChallengeGame_eq_shadow sampleKey A z D κ true).symm

private theorem kemGuessGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR) (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    kemGuessGame sampleKey A z G κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (G κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun ((c, guess), (_, sh₁)) =>
            if (sh₁.kem.table.lookup c).isSome then
              (sampleKey κ).eval.map fun k => decide (k = guess)
            else PMF.pure false := by
  dsimp only [kemGuessGame]
  rw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  rw [closeEval_kemHidden_runFrom_eq_shadow sampleKey A (G κ z) sA₀]
  uc_norm [PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _
    fun (p : (List Bool × List Bool) × ((A κ ∅).State × KEMShadowState)) hch => ?_
  rcases p with ⟨⟨c, guess⟩, sA₁, sh₁⟩
  dsimp only
  have hsec := kemShadow_secParam_of_runFrom A (G κ z) sA₀ hch
  dsimp only [kemStateDist]
  change PMF.map (fun (x : (List Bool × List Bool) × (A κ ∅).State × KEMState) =>
      match x with | ((c, guess), _, s₁) => decide (s₁.table.lookup c = some guess))
    (PMF.map (fun sR' => ((c, guess), sA₁, sR'))
      ((resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).map _)) = _
  rw [PMF.map_comp, PMF.map_comp]
  change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).map
    (fun tbl => decide (tbl.lookup c = some guess)) = _
  rw [hsec, show (fun tbl : List (List Bool × List Bool) => decide (tbl.lookup c = some guess)) =
      (fun k? => decide (k? = some guess)) ∘ (fun tbl => tbl.lookup c) from rfl,
    ← PMF.map_comp, resampleTable_lookup_eq]
  split_ifs <;> simp [PMF.map_comp, Function.comp_def]

/-- **Per-atom guessing bound for `kemGuessGame`.** At `C = ∅`, if every key `k` has probability
at most `ε` under `(sampleKey κ).eval`, then for any `A`, `G`, and `z`, the guessing success
probability is at most `ε`. -/
theorem succProbability_kemGuessGame_le (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) {ε : ℝ≥0} (hBound : ∀ k, (sampleKey κ).eval k ≤ (ε : ℝ≥0∞)) :
    Game.succProbability (kemGuessGame sampleKey A z G κ) ≤ ε := by
  refine ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)
  change (kemGuessGame sampleKey A z G κ) true ≤ (ε : ℝ≥0∞)
  rw [kemGuessGame_eq_shadow sampleKey A z G κ, ← PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨⟨c, guess⟩, _, sh₁⟩ _ => ?_
  dsimp only
  split_ifs
  · rw [Probability.PMF.map_decide_eq_apply_true]
    exact hBound guess
  · simp

/-- **Uniform key-guessing bound for `fkemUniform keyLen`.** At `C = ∅`, any environment and
adversary guessing a `keyLen κ`-bit session key under `kemGuessGame` succeeds with probability at
most `((2 : ℝ≥0) ^ keyLen κ)⁻¹`. -/
theorem succProbability_kemGuessGame_uniform_le (keyLen : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    Game.succProbability
        (kemGuessGame (fun κ => BitString.uniformBits (keyLen κ)) A z G κ) ≤
      ((2 : ℝ≥0) ^ keyLen κ)⁻¹ := by
  refine succProbability_kemGuessGame_le _ A z G κ fun k => ?_
  rw [BitString.eval_uniformBits]
  refine (BitString.uniformList_apply_le (keyLen κ) k).trans_eq ?_
  rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant-guess baseline strategy against `kemHiddenFunctionality`: establishes `pk`, triggers an
honest encapsulation on handle `[false]`, and outputs guess `([false], k₀)`. -/
@[expose] def kemConstGuessAttack (k₀ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR))
        (List Bool × List Bool) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    pure ([false], k₀)

/-- Tightness of the guessing bound: at `C = ∅`, `kemConstGuessAttack k₀` succeeds with probability
`((sampleKey κ).eval k₀).toNNReal`. -/
theorem succProbability_kemConstGuessAttack_eq (sampleKey : ℕ → ProbComp (List Bool))
    (k₀ : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (kemGuessGame sampleKey (dummyAdversary 2 _ _) z
        (kemConstGuessAttack k₀) κ) =
      ((sampleKey κ).eval k₀).toNNReal := by
  have hrun : kemGuessGame sampleKey (dummyAdversary 2 _ _) z (kemConstGuessAttack k₀) κ =
      (sampleKey κ).eval.map fun k => decide (k = k₀) := by
    let A :=
      dummyAdversary 2 (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR)
    let sA : (A κ ∅).State := PUnit.unit
    rw [kemGuessGame_eq_shadow]
    change (PMF.pure sA).bind _ = _
    rw [PMF.pure_bind]
    dsimp only [kemShadowFun, kemConstGuessAttack]
    rw [closeEval_execMachine_mk_runFrom]
    rw [runWith_mkExecOracle_party]
    simp only [StateT.run, ProbComp.eval_pure, PMF.pure_bind, KEMState.onInput, ↓reduceIte,
      Option.isNone_none, Bool.true_and]
    rw [runWith_mkExecOracle_dummyBack]
    simp only [StateT.run, ProbComp.eval_pure, PMF.pure_bind, KEMShadowState.stepBackdoor,
      KEMState.stripBackdoor, Option.isNone_none, Bool.true_and, BEq.refl, ↓reduceIte]
    rw [runWith_mkExecOracle_party]
    simp only [StateT.run, ProbComp.eval_pure, PMF.pure_bind,
      show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, Option.isNone_none, Bool.true_and]
    rw [runWith_mkExecOracle_dummyBack]
    simp only [StateT.run, ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind,
      Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte, List.lookup_nil,
      Option.isSome_none, Bool.false_eq_true]
    change (PMF.pure _).bind (fun p : (List Bool × List Bool) × (A κ ∅).State × KEMShadowState =>
      if (List.lookup p.1.1 p.2.2.kem.table).isSome then
        (sampleKey κ).eval.map fun k => decide (k = p.1.2)
      else PMF.pure false) = _
    rw [PMF.pure_bind]
    simp
  rw [hrun, Game.succProbability, Probability.PMF.map_decide_eq_apply_true]

end Cslib.Crypto.Protocols.UC
