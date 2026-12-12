/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete dummy-adversary security, call-budget equivalences, and sharpness

Concrete `Game.IndistinguishableWithin` infrastructure complementing
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`,
`CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`, and
`CslibFrontier.Crypto.Protocols.UC.DummyAdversary` in the statistical,
unbounded-local-computation, fixed-`n`-party, static-corruption, pull-only UC port model
(#6043, #11047):

* Pointwise fixed-`(κ, C)` call-budget certificates (`dummyAdversary_isBounded`,
  `compSim_isBounded_at`, `absorbAdversary_isQueryBounded_at`).
* Bidirectional `ucWithinCalls` completeness of the dummy adversary for polynomially bounded
  simulators (`general_indistinguishableWithin_polyBounded_iff_dummy`), and bridges connecting
  `EmulatesBlackBoxWithin` and asymptotic `EmulatesDummy` with concrete
  `Game.IndistinguishableWithin` (complementing `emulatesDummyWithin_to_game` /
  `emulatesDummyWithin_of_game` in `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls` and
  `emulatesWithin_to_game` / `emulatesWithin_of_game` / `emulates_of_game` in
  `CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`).
* Exact `= 1` quantitative sharpness of the multiplicative `qZ * qA` call-budget blowup: for all
  `m, k : ℕ`, `partyThreshProto (m * k)` has advantage `0` against `partyFalseFunc.toProtocol` for
  every dummy-adversary environment making `qD ≤ m * k` calls at `C = ∅`, whereas the `k`-bounded
  adversary `repeatQueryAdv k` and `(m + 1)`-call environment `stepAndPollEnv m` (hence
  `absorbAdversary ∅ (repeatQueryAdv k) (stepAndPollEnv m)` against `dummyAdversary`) achieve
  advantage `1` against every simulator.

## Main definitions

* `Cslib.Crypto.Protocols.UC.partyThreshProto`: single-party protocol whose party port outputs
  `true` once at least `N` network-backdoor calls have occurred.
* `Cslib.Crypto.Protocols.UC.partyFalseFunc`: single-party ideal functionality always returning
  `some false` on the party port.
* `Cslib.Crypto.Protocols.UC.repeatQueryAdv`: adversary performing `k` network-port queries per
  activation.
* `Cslib.Crypto.Protocols.UC.stepAndPollEnv`: environment making `m` adversary queries before
  polling party `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.dummyAdversary_isBounded`,
  `Cslib.Crypto.Protocols.UC.compSim_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.absorbAdversary_isQueryBounded_at`: pointwise fixed-`(κ, C)`
  call-budget certificates.
* `Cslib.Crypto.Protocols.UC.general_indistinguishableWithin_polyBounded_iff_dummy`: bidirectional
  `ucWithinCalls` completeness of the dummy adversary for polynomially bounded simulators.
* `Cslib.Crypto.Protocols.UC.emulatesBlackBoxWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesBlackBoxWithin_of_dummy_game`,
  `Cslib.Crypto.Protocols.UC.emulatesDummy_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesDummy_of_game`: bridges connecting `EmulatesBlackBoxWithin`
  and `EmulatesDummy` with concrete `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.repeatQueryAdv_isBounded`,
  `Cslib.Crypto.Protocols.UC.stepAndPollEnv_withinCalls`: exact call-budget certificates for the
  separation adversary and environment.
* `Cslib.Crypto.Protocols.UC.exec_partyThresh_dummy_eq_partyFalse_of_le`,
  `Cslib.Crypto.Protocols.UC.ucDummyGame_partyThresh_le_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_partyThresh_stepAndPoll_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_partyThresh_absorb_stepAndPoll_eq_one`: exact `0` vs `1`
  quantitative separation establishing sharpness of the multiplicative environment-times-adversary
  call-budget blowup.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Pointwise fixed-`(κ, C)` call budgets -/

section CallBudgets

/-- Pointwise fixed-`(κ, C)` call budget of `dummyAdversary`: one call per activation and zero at
initialization. -/
theorem dummyAdversary_isBounded (n : ℕ) (NetQ NetR : Type) (κ : ℕ) (C : Finset (Fin n)) :
    ((dummyAdversary n NetQ NetR) κ C).IsBounded 1 :=
  Machine.isBounded_id _

/-- Pointwise fixed-`(κ, C)` call budget of `compSim S_D A`: `ucCompSimBound qD qA` calls per
activation. -/
theorem compSim_isBounded_at {n κ qD qA : ℕ} {NetQ NetR BackQ BackR AdvQ AdvR : Type}
    {S_D : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    {C : Finset (Fin n)} (hS : (S_D κ C).IsBounded qD) (hA : (A κ C).IsBounded qA) :
    ((compSim S_D A) κ C).IsBounded (ucCompSimBound qD qA) :=
  hA.comp hS

/-- Pointwise fixed-`(κ, C, z)` call budget of `absorbAdversary C A Z`: `ucAbsorbBound qZ qA`
calls in total. -/
theorem absorbAdversary_isQueryBounded_at {n κ qA qZ : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR} {C : Finset (Fin n)} {z : List Bool}
    (hA : (A κ C).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (ucAbsorbBound qZ qA) :=
  Machine.isQueryBounded_link (Machine.isBounded_liftRight (partySpec n In Out) hA) hZ

end CallBudgets

/-! ### Concrete `Game.IndistinguishableWithin` equivalence and bridges -/

section ConcreteEquivalences

/-- Concrete completeness of the dummy adversary for polynomially bounded simulators and
`ucWithinCalls`-bounded environments at a given parameter-dependent error surface `ε : ℕ → ℝ≥0`. -/
theorem general_indistinguishableWithin_polyBounded_iff_dummy {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂) (ε : ℕ → ℝ≥0) :
    (∃ (S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
          (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)) (qD : ℕ → ℕ),
        PolynomiallyBounded qD ∧ (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
          Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls
            (fun κ _ => ε κ)) ↔
      ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (qA : ℕ → ℕ),
        PolynomiallyBounded qA → (∀ κ C, (A κ C).IsBounded (qA κ)) →
          ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (qS : ℕ → ℕ),
            PolynomiallyBounded qS ∧ (∀ κ C, (S κ C).IsBounded (qS κ)) ∧
              Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls
                (fun κ _ => ε κ) := by
  constructor
  · rintro ⟨S_D, qD, hqD, hSD, hInd⟩ AdvQ AdvR A qA hqA hA
    refine ⟨compSim S_D A, fun κ => ucCompSimBound (qD κ) (qA κ), ?_, ?_, ?_⟩
    · simp only [ucCompSimBound]
      exact (hqA.mul (hqD.add (.const 1))).add hqD
    · exact fun κ C => compSim_isBounded_at (hSD κ C) (hA κ C)
    · exact compSim_indistinguishableWithin_of_dummy hInd A hA
  · intro hGen
    exact hGen _ _ (dummyAdversary n _ _) (fun _ => 1) (.const 1)
      (dummyAdversary_isBounded n _ _)

/-- Every `EmulatesBlackBoxWithin` witness yields concrete `Game.IndistinguishableWithin`
security under `ucWithinCalls` for every call-bounded adversary. -/
theorem emulatesBlackBoxWithin_to_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesBlackBoxWithin π φ pD ε) :
    ∃ S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂),
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        ∀ {AdvQ AdvR : Type} (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
          {qA : ℕ → ℕ}, (∀ κ C, (A κ C).IsBounded (qA κ)) →
            Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A))
              ucWithinCalls (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨S_D, hSD, fun A qA hA κ qZ test hZ => ?_⟩
  let A_fix : ExecAdversary n In Out NetQ₁ NetR₁ _ _ := fun _ _ => A κ test.corrupted
  let Z_fix : Environment n In Out _ _ := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C (qA κ)) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hA κ test.corrupted
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv _ _ A_fix (Polynomial.C (qA κ)) hA_fix test.corrupted Z_fix (Polynomial.C qZ)
    hZ_fix κ test.aux

/-- Lift a concrete dummy-adversary `Game.IndistinguishableWithin` witness under `ucWithinCalls`
to polynomial black-box emulation `EmulatesBlackBoxWithin`, evaluating `ε` at `ucAbsorbBound`. -/
theorem emulatesBlackBoxWithin_of_dummy_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0} (hSD : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    EmulatesBlackBoxWithin π φ pD
      (fun pA pZ κ => ε κ (ucAbsorbBound (pZ.eval κ) (pA.eval κ))) := by
  refine ⟨S_D, hSD, fun _ _ A pA hA C Z pZ hZ κ z => ?_⟩
  rw [advantage_compSim]
  exact hInd κ (ucAbsorbBound (pZ.eval κ) (pA.eval κ))
    ⟨C, absorbAdversary C A Z, z⟩ (absorbAdversary_isQueryBounded_at (hA κ C) (hZ κ z))

/-- Unpack an asymptotic `EmulatesDummy` witness into a concrete polynomially bounded simulator
`S_D` with concrete negligible error for every polynomially bounded `ucWithinCalls` budget. -/
theorem emulatesDummy_to_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    (h : EmulatesDummy π φ) :
    ∃ (S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)) (qD : ℕ → ℕ),
      PolynomiallyBounded qD ∧ (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
        ∀ qZ : ℕ → ℕ, PolynomiallyBounded qZ → ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ (test : UCTest n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)),
            ucWithinCalls κ (qZ κ) test →
              Game.advantage (ucDummyGame π test κ) (ucGame φ S_D test κ) ≤ ν κ := by
  obtain ⟨S_D, pD, hSD, hadv⟩ := h
  refine ⟨S_D, fun κ => pD.eval κ, Cslib.PolynomiallyBounded.polynomial_eval pD,
    hSD, fun qZ hqZ => ?_⟩
  obtain ⟨pZ, hpZ⟩ := Cslib.PolynomiallyBounded.exists_polynomial_le hqZ
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun κ test htest => ?_⟩
  let Z_fix : Environment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) :=
    fun κ' _ => if κ' = κ then test.env κ test.aux else pure false
  have hZ_fix : Z_fix.PolyBounded pZ := fun κ' _ => by
    dsimp only [Z_fix]
    split_ifs with hκ
    · subst hκ
      exact htest.mono (hpZ κ').2
    · exact OracleComp.IsCostBounded.pure false (pZ.eval κ')
  have hZat : Z_fix κ test.aux = test.env κ test.aux := by simp [Z_fix]
  have hres := hbound test.corrupted Z_fix hZ_fix κ test.aux
  dsimp only [ucDummyGame, ucGame]
  rwa [advantage, exec, exec, hZat] at hres

/-- Lift concrete `ucWithinCalls` dummy-adversary indistinguishability with polynomially bounded
`S_D` and negligible error along every polynomial `qZ` to asymptotic `EmulatesDummy`. -/
theorem emulatesDummy_of_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hqD : PolynomiallyBounded qD) (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hNeg : ∀ qZ : ℕ → ℕ, PolynomiallyBounded qZ → Negligible (fun κ => ε κ (qZ κ))) :
    EmulatesDummy π φ := by
  obtain ⟨pD, hpD⟩ := Cslib.PolynomiallyBounded.exists_polynomial_le hqD
  refine ⟨S_D, pD, fun κ C => (hSD κ C).mono (hpD κ).2, fun pZ => ?_⟩
  refine ⟨fun κ => ε κ (pZ.eval κ),
    hNeg _ (Cslib.PolynomiallyBounded.polynomial_eval pZ), ?_⟩
  intro C Z hZ κ z
  exact hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)

end ConcreteEquivalences

/-! ### Quantitative sharpness of the multiplicative `qZ * qA` call-budget blowup -/

section Sharpness

/-- Single-party threshold protocol counting network-backdoor calls `.inr ()` in its state `s : ℕ`
and outputting `some (decide (N ≤ s))` on party queries. -/
def partyThreshProto (N : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ => {
    State := ℕ
    init := pure 0
    handle
      | .inl (_, ()) => fun s => pure (some (decide (N ≤ s)), s)
      | .inr () => fun s => pure ((), s + 1) }

/-- Single-party ideal functionality that always outputs `some false` on party queries and ignores
backdoor queries. -/
def partyFalseFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some false)
  onBackdoor _ := pure ()

private def repeatUnitNet :
    ℕ → ProbOracleComp (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) Unit
  | 0 => pure ()
  | k + 1 => do
      let _ ← queryNet (.inr ())
      repeatUnitNet k

/-- Adversary making exactly `k` network-port queries `.inr ()` on every activation. -/
def repeatQueryAdv (k : ℕ) : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun _ _ => do
      repeatUnitNet k
      pure ((), ()) }

private def repeatAdvUnit : ℕ → ProbOracleComp (execSpec 1 Unit Bool Unit Unit) Unit
  | 0 => pure ()
  | m + 1 => do
      let _ ← queryAdv ()
      repeatAdvUnit m

/-- Distinguishing environment that runs `repeatAdvUnit m`, polls party `0`, and accepts iff party
`0` outputs `some true`. -/
def stepAndPollEnv (m : ℕ) : Environment 1 Unit Bool Unit Unit :=
  fun _ _ => do
    repeatAdvUnit m
    let out ← queryParty 0 ()
    pure (decide (out = some true))

private theorem repeatUnitNet_isQueryBounded (k : ℕ) :
    OracleComp.IsQueryBounded (repeatUnitNet k) k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ k ih =>
    dsimp only [repeatUnitNet]
    rw [Nat.add_comm]
    exact (OracleComp.IsCostBounded.query (spec := probOracleSpec _) (.inr (.inr ()))).bind
      fun _ => ih

/-- Every activation of `repeatQueryAdv k` makes at most `k` calls. -/
theorem repeatQueryAdv_isBounded (k κ : ℕ) (C : Finset (Fin 1)) :
    ((repeatQueryAdv k) κ C).IsBounded k := by
  refine ⟨OracleComp.IsCostBounded.pure () k, fun q s => ?_⟩
  dsimp only [repeatQueryAdv, StateT.run]
  simpa using (repeatUnitNet_isQueryBounded k).bind fun _ =>
    OracleComp.IsCostBounded.pure ((), ()) 0

private theorem repeatAdvUnit_isQueryBounded (m : ℕ) :
    OracleComp.IsQueryBounded (repeatAdvUnit m) m := by
  induction m with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ m ih =>
    dsimp only [repeatAdvUnit]
    rw [Nat.add_comm]
    exact (OracleComp.IsCostBounded.query (spec := probOracleSpec _) (.inr (.inr ()))).bind
      fun _ => ih

/-- `stepAndPollEnv m` makes at most `m + 1` calls in total for every parameter and auxiliary
input. -/
theorem stepAndPollEnv_withinCalls (m κ : ℕ) (C : Finset (Fin 1)) (z : List Bool) :
    ucWithinCalls κ (m + 1) ⟨C, stepAndPollEnv m, z⟩ := by
  dsimp only [ucWithinCalls, stepAndPollEnv]
  refine (repeatAdvUnit_isQueryBounded m).bind fun _ => ?_
  exact (OracleComp.IsCostBounded.query
    (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
    (Sum.inr (Sum.inl (0, ())))).bind
    fun out => OracleComp.IsCostBounded.pure (decide (out = some true)) 0

private theorem partyThresh_handle_inl (N κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (s : ℕ) :
    ((partyThreshProto N κ C).handle (.inl (i, ()))).run s =
      pure (some (decide (N ≤ s)), s) := rfl

private theorem partyThresh_handle_inr (N κ : ℕ) (C : Finset (Fin 1)) (s : ℕ) :
    ((partyThreshProto N κ C).handle (.inr ())).run s = pure ((), s + 1) := rfl

private theorem partyFalse_handle_inl (κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (s : Unit) :
    ((partyFalseFunc.toProtocol κ C).handle (.inl (i, ()))).run s =
      ProbOracleComp.sample (pure (some false, s)) := rfl

private theorem partyFalse_handle_inr (κ : ℕ) (C : Finset (Fin 1)) (s : Unit) :
    ((partyFalseFunc.toProtocol κ C).handle (.inr ())).run s =
      ProbOracleComp.sample (pure ((), s)) := rfl

private theorem closeEval_runFrom_corruptRouter_partyThresh_eq_partyFalse
    {α : Type} (N κ q s : ℕ)
    (prog : ProbOracleComp
      (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) α)
    (hq : OracleComp.IsQueryBounded prog q) (hs : s + q ≤ N) :
    (Machine.closeEval
      ((corruptRouter ∅ (partyThreshProto N κ ∅)).runFrom prog s)).map Prod.fst =
    (Machine.closeEval
      ((corruptRouter ∅ (partyFalseFunc.toProtocol κ ∅)).runFrom prog ())).map Prod.fst := by
  induction prog using OracleComp.induction generalizing q s with
  | pure a => uc_norm
  | query_bind q_idx cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hq ⊢
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    have hcont' : ∀ a, OracleComp.IsQueryBounded (cont a) (q - 1) := by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hcont
    rcases q_idx with coin | ⟨⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩
    · erw [Machine.runFrom_bind, Machine.runFrom_bind,
        Machine.runFrom_query_inl, Machine.runFrom_query_inl, bind_map_left, bind_map_left]
      rw [Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample,
        PMF.map_bind, PMF.map_bind]
      congr 1; funext r
      exact ih r (q - 1) s (hcont' r) (by omega)
    · have hi : i ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty i
      have hlt : ¬ N ≤ s := by omega
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ∅ _ hi, corruptRouter_handle_inl_of_notMem ∅ _ hi,
        partyThresh_handle_inl, partyFalse_handle_inl]
      simp only [hlt, decide_false]
      uc_norm
      exact ih (some false) (q - 1) s (hcont' _) (by omega)
    · have hi : i ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty i
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
        corruptRouter_handle_inr_inl_of_notMem ∅ _ hi,
        corruptRouter_handle_inr_inl_of_notMem ∅ _ hi]
      uc_norm
      exact ih (.inl none) (q - 1) s (hcont' _) (by omega)
    · erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
        corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr, StateT.run_map,
        StateT.run_map, partyThresh_handle_inr, partyFalse_handle_inr]
      uc_norm
      exact ih (.inr ()) (q - 1) (s + 1) (hcont' _) (by omega)

/-- Every dummy-adversary environment making `qD ≤ N` total calls sees identical output
distributions between `partyThreshProto N` and `partyFalseFunc.toProtocol` at `C = ∅`. -/
theorem exec_partyThresh_dummy_eq_partyFalse_of_le (N qD : ℕ)
    (Z : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
    (κ : ℕ) (z : List Bool) (hZ : OracleComp.IsQueryBounded (Z κ z) qD) (hle : qD ≤ N) :
    (exec (partyThreshProto N) (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
        ∅ Z κ z).eval =
      (exec partyFalseFunc.toProtocol
        (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) ∅ Z κ z).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  dsimp only [corruptRouter, partyThreshProto, partyFalseFunc, IdealFunctionality.toProtocol]
  rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind]
  exact closeEval_runFrom_corruptRouter_partyThresh_eq_partyFalse N κ qD 0 (Z κ z) hZ
    (by simpa using hle)

/-- `partyThreshProto N` and `partyFalseFunc.toProtocol` are `0`-indistinguishable against all
dummy-adversary tests at `C = ∅` making at most `N` calls. -/
theorem ucDummyGame_partyThresh_le_indistinguishableWithin (N : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (partyThreshProto N))
      (ucDummyGame partyFalseFunc.toProtocol)
      (fun κ qD test => qD ≤ N ∧ test.corrupted = ∅ ∧ ucWithinCalls κ qD test)
      (fun _ _ => 0) := by
  intro κ qD test ⟨hle, hC, hZ⟩
  change Game.advantage (exec (partyThreshProto N)
      (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      test.corrupted test.env κ test.aux).eval
    (exec partyFalseFunc.toProtocol
      (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [hC, exec_partyThresh_dummy_eq_partyFalse_of_le N qD test.env κ test.aux hZ hle,
    Game.advantage_self]

private theorem runFrom_liftNet_repeatUnitNet (N κ k s : ℕ) :
    (corruptRouter ∅ (partyThreshProto N κ ∅)).runFrom (liftNet (repeatUnitNet k)) s =
      pure ((), (s + k : ℕ)) := by
  induction k generalizing s with
  | zero =>
    simp only [repeatUnitNet, liftNet, Machine.liftRightProgram_pure, Nat.add_zero]
    exact Machine.runFrom_pure _ _ _
  | succ k ih =>
    have hstep :
        (corruptRouter ∅ (partyThreshProto N κ ∅)).runFrom (liftNet (queryNet (.inr ()))) s =
          pure (.inr (), (s + 1 : ℕ)) := by
      change (corruptRouter ∅ (partyThreshProto N κ ∅)).runFrom
        (ProbOracleComp.query (.inr (.inr ()))) s = _
      uc_norm
    change (corruptRouter ∅ (partyThreshProto N κ ∅)).runFrom
      (liftNet (queryNet (.inr ()) >>= fun _ => repeatUnitNet k)) s = _
    rw [runFrom_liftNet_bind_of_pure _ _ hstep, ih (s + 1),
      show s + 1 + k = s + (k + 1) by omega]

private theorem runFrom_repeatAdvUnit_partyThresh (N m k κ s : ℕ) :
    (execMachine (partyThreshProto N) (repeatQueryAdv k) κ ∅).runFrom
      (repeatAdvUnit m) ((), (s : ℕ)) = pure ((), ((), (s + m * k : ℕ))) := by
  induction m generalizing s with
  | zero =>
    simp only [repeatAdvUnit, Nat.zero_mul, Nat.add_zero]
    exact Machine.runFrom_pure _ _ _
  | succ m ih =>
    have hstep :
        (execMachine (partyThreshProto N) (repeatQueryAdv k) κ ∅).runFrom
          (queryAdv ()) ((), (s : ℕ)) = pure ((), ((), (s + k : ℕ))) := by
      dsimp only [queryAdv]
      erw [Machine.runFrom_query, execMachine_handle_inr]
      dsimp only [repeatQueryAdv, liftNet]
      erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, runFrom_liftNet_repeatUnitNet,
        pure_bind, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
      rfl
    change (execMachine (partyThreshProto N) (repeatQueryAdv k) κ ∅).runFrom
      (queryAdv () >>= fun _ => repeatAdvUnit m) ((), (s : ℕ)) = _
    erw [Machine.runFrom_bind, hstep, pure_bind, ih (s + k)]
    rw [show s + k + m * k = s + (m + 1) * k by ring]

private theorem eval_exec_partyThresh_stepAndPoll (m k κ : ℕ) (z : List Bool) :
    (exec (partyThreshProto (m * k)) (repeatQueryAdv k) ∅ (stepAndPollEnv m) κ z).eval =
      PMF.pure true := by
  rw [exec, Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample]
  have hinit :
      (execMachine (partyThreshProto (m * k)) (repeatQueryAdv k) κ ∅).init =
        pure ((), (0 : ℕ)) := rfl
  have hrun :
      (execMachine (partyThreshProto (m * k)) (repeatQueryAdv k) κ ∅).runFrom
        (stepAndPollEnv m κ z) ((), (0 : ℕ)) = pure (true, ((), (m * k : ℕ))) := by
    dsimp only [stepAndPollEnv, queryParty]
    erw [Machine.runFrom_bind, runFrom_repeatAdvUnit_partyThresh, pure_bind, Nat.zero_add,
      Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0) (),
      partyThresh_handle_inl]
    simp only [Nat.le_refl, decide_true]
    erw [map_pure, pure_bind, Machine.runFrom_pure]
    rfl
  rw [hinit]
  erw [pure_bind, hrun, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]

private theorem eval_exec_partyFalse_stepAndPoll (m κ : ℕ) (z : List Bool)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) :
    (exec partyFalseFunc.toProtocol S ∅ (stepAndPollEnv m) κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  drop_uniform with s
  dsimp only [stepAndPollEnv, queryParty]
  uc_norm
  drop_uniform with x
  erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0) (), partyFalse_handle_inl]
  uc_norm

/-- Exact `= 1` multiplicative call-budget separation: for all `m, k : ℕ` and every simulator `S`,
the `k`-bounded adversary `repeatQueryAdv k` and `(m + 1)`-call environment `stepAndPollEnv m`
distinguish `partyThreshProto (m * k)` from `partyFalseFunc.toProtocol` with advantage `1` at
`C = ∅`, even though every `qD ≤ m * k`-call dummy-adversary test sees advantage `0`. -/
theorem advantage_partyThresh_stepAndPoll_eq_one (m k : ℕ)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ) (z : List Bool) :
    advantage (partyThreshProto (m * k)) partyFalseFunc.toProtocol
      (repeatQueryAdv k) S ∅ (stepAndPollEnv m) κ z = 1 := by
  rw [advantage, eval_exec_partyThresh_stepAndPoll, eval_exec_partyFalse_stepAndPoll,
    Game.advantage_pure_false, Game.succProbability]
  simp

/-- Same exact `= 1` separation expressed directly at `dummyAdversary` via
`absorbAdversary ∅ (repeatQueryAdv k) (stepAndPollEnv m)` for every dummy-adversary simulator `S_D`.
-/
theorem advantage_partyThresh_absorb_stepAndPoll_eq_one (m k : ℕ)
    (S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (κ : ℕ) (z : List Bool) :
    advantage (partyThreshProto (m * k)) partyFalseFunc.toProtocol
      (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) S_D ∅
      (absorbAdversary ∅ (repeatQueryAdv k) (stepAndPollEnv m)) κ z = 1 := by
  unfold advantage
  rw [← exec_eq_exec_dummy, eval_exec_partyThresh_stepAndPoll, ← exec_compSim,
    eval_exec_partyFalse_stepAndPoll, Game.advantage_pure_false, Game.succProbability]
  simp

end Sharpness

end Cslib.Crypto.Protocols.UC
