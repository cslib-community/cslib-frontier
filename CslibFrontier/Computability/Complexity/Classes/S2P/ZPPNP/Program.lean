/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Oracle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Cai's deterministic `WordQueryComp` algorithm, coin polynomial, and soundness invariant

This submodule defines the inner trial-sampling loop `buildTrialListProgram`, the outer
round-halving loop `caiRoundStepProgram`, the full zero-error `WordQueryComp` algorithm
`caiProgram`, its coin-length polynomial `caiCoinPoly`, and the round-state evolution
`caiStateAt` together with its zero-error soundness invariant `caiStateAt_soundness`.

## Main definitions

* `Cslib.Complexity.CaiTrialInput`, `Cslib.Complexity.CaiTrialState`,
  `Cslib.Complexity.buildTrialListProgram`: inner loop over `k = 16 * (m + mZ + 4)` independent
  affine hash trials building the sample list `T_t`.
* `Cslib.Complexity.CaiRoundInput`, `Cslib.Complexity.CaiRoundState`,
  `Cslib.Complexity.caiRoundStepProgram`, `Cslib.Complexity.caiProgram`: outer `m + 1` halving
  rounds and final Step 4 emptiness check.
* `Cslib.Complexity.caiCoinPoly`: polynomial bound on the total number of coin bits consumed.
* `Cslib.Complexity.caiStateAt`: state of `caiProgram` after `t` rounds under oracle `caiOracle`.

## Main results

* `Cslib.Complexity.isOraclePPTOn_caiProgram`: `caiProgram` is polynomial-time oracle-realizable.
* `Cslib.Complexity.caiStateAt_append_left`: round `t` state depends only on the first `t` round
  coin blocks.
* `Cslib.Complexity.caiStateAt_soundness`: every definitive output `some b` of `caiStateAt`
  correctly decides `a ∈ A`.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM BitString LinearHash

variable {α : Type} {A : Set α}

/-! ### Inner loop building the trial sample list `T_t` -/

/-- Input parameters to the inner hash-trial sampling loop `buildTrialListProgram`. -/
structure CaiTrialInput where
  /-- Encoded input instance bitstring. -/
  instWord : List Bool
  /-- Length `m` of YES witnesses. -/
  lenY : ℕ
  /-- Length `mZ` of NO witnesses. -/
  lenZ : ℕ
  /-- Affine hash output dimension `m - t + 1`. -/
  hashDim : ℕ
  /-- Bit stride allocated per trial in `roundCoins`. -/
  seedStride : ℕ
  /-- Total number of hash trials `k = 16 * (m + mZ + 4)`. -/
  numTrials : ℕ
  /-- Current counterexample list `S_t` of NO witnesses. -/
  sideList : List (List Bool)
  /-- Coin block for the current round. -/
  roundCoins : List Bool
  deriving DecidableEq

/-- Bitstring encoding for `CaiTrialInput`. -/
enc_structure encCaiTrialInput : CaiTrialInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary, hashDim : encUnary,
  seedStride : encUnary, numTrials : encUnary, sideList : (encList encBits),
  roundCoins : encBits

/-- Loop state maintained by `buildTrialListProgram`. -/
structure CaiTrialState where
  /-- Current trial index `0 ≤ trialIdx ≤ numTrials`. -/
  trialIdx : ℕ
  /-- Accumulated surviving witness samples `T_t`. -/
  found : List (List Bool)
  deriving DecidableEq

/-- Bitstring encoding for `CaiTrialState`. -/
enc_structure encCaiTrialState : CaiTrialState where
  trialIdx : encUnary, found : (encList encBits)

/-- Oracle query for the `i`-th hash trial in `buildTrialListProgram`. -/
@[expose] def trialSeedQuery (inp : CaiTrialInput) (i : ℕ) : CaiOracleQuery :=
  let seedSlice := (BitString.listBlock inp.seedStride inp.roundCoins i).take
    (inp.hashDim * inp.lenY + inp.hashDim)
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, inp.hashDim, seedSlice, inp.sideList, []⟩

/-- Single trial step of the inner hash-sampling loop. -/
@[expose] def caiTrialStepProgram (inp : CaiTrialInput) (st : CaiTrialState) :
    WordQueryComp Unit CaiTrialState := do
  let q := trialSeedQuery inp st.trialIdx
  let hit ← queryBit (encCaiOracleQuery q)
  if hit then
    (fun y => ⟨st.trialIdx + 1, st.found ++ [y]⟩) <$> extractBitsProgram q
  else
    pure ⟨st.trialIdx + 1, st.found⟩

/-- Inner loop running `inp.numTrials` independent hash trials to collect `T_t`. -/
@[expose] def buildTrialListProgram (inp : CaiTrialInput) : WordQueryComp Unit CaiTrialState :=
  OracleComp.iterate inp.numTrials (caiTrialStepProgram inp) ⟨0, []⟩

private theorem isOraclePPTOn_caiTrialStepProgram :
    IsOraclePPTOn (encProd encCaiTrialInput encCaiTrialState) encCaiTrialState
      (fun pair : CaiTrialInput × CaiTrialState =>
        OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_extractBitsProgram.1
  have hprog : IsOraclePPTOn (encProd encCaiTrialInput encCaiTrialState) encCaiTrialState
      (fun pair : CaiTrialInput × CaiTrialState => do
        let q := trialSeedQuery pair.1 pair.2.trialIdx
        let hit ← OracleComp.interpret ProbOracleComp.query (queryBit (encCaiOracleQuery q))
        if hit then
          (fun y => CaiTrialState.mk (pair.2.trialIdx + 1) (pair.2.found ++ [y])) <$>
            OracleComp.interpret ProbOracleComp.query (extractBitsProgram q)
        else
          pure ⟨pair.2.trialIdx + 1, pair.2.found⟩) := by
    realize_ppt [trialSeedQuery, BitString.listBlock]
  refine hprog.congr fun pair _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  simp only [caiTrialStepProgram, OracleComp.interpret_bind]
  congr 1
  funext b
  split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]

private theorem isOraclePPTOn_buildTrialListProgram :
    IsOraclePPTOn encCaiTrialInput encCaiTrialState
        (fun inp => OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) ∧
      ∀ inp st, st ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) →
        st.trialIdx = inp.numTrials ∧ st.found.length ≤ inp.numTrials ∧
          ∀ y ∈ st.found, y.length = inp.lenY := by
  have hcount : ComputableInPolyTime (fun inp : CaiTrialInput => inp.numTrials)
      encCaiTrialInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiTrialInput => CaiTrialState.mk 0 [])
      encCaiTrialInput encCaiTrialState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiTrialInput inp).length)
      (fun inp => 2 * (encCaiTrialInput inp).length + 10 +
        (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiTrialInput)
    (stateEncoding := encCaiTrialState)
    (count := fun inp => inp.numTrials)
    (initial := fun _ => ⟨0, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram inp st))
    hcount hinit isOraclePPTOn_caiTrialStepProgram
    (fun inp i st => st.trialIdx = i ∧ st.found.length ≤ i ∧ ∀ y ∈ st.found, y.length = inp.lenY)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hy => nomatch hy⟩)
    (fun inp i st _ ⟨hidx, hlen, hy⟩ next hnext => by
      supp_cases hnext [caiTrialStepProgram, OracleComp.interpret_bind] with ⟨b, -, hb⟩
      cases b
      · supp_cases hb [Bool.false_eq_true, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], by simpa only using hlen.trans (Nat.le_succ i), hy⟩
      · supp_cases hb [OracleComp.interpret_map] with ⟨y, hySup, rfl⟩
        have hyLen := isOraclePPTOn_extractBitsProgram.2 (trialSeedQuery inp st.trialIdx) y hySup
        simp only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyLen
        refine ⟨by simp only [hidx], ?_, fun w hw => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · rcases List.mem_append.mp hw with hw' | hw'
          · exact hy w hw'
          · rw [List.mem_singleton.mp hw']
            exact hyLen)
    hsize
    (fun inp i st hi ⟨hidx, hlen, hy⟩ => by
      have hnum_le : inp.numTrials ≤ (encCaiTrialInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiTrialInput_numTrials_length_le inp
      have hlenY_le : inp.lenY ≤ (encCaiTrialInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiTrialInput_lenY_length_le inp
      have hfound_len : (encList encBits st.found).length ≤
          (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1) := by
        have h1 := length_encList_le encBits st.found (b := inp.lenY) fun y hy' =>
          by simp only [encBits_apply, hy y hy', le_rfl]
        exact h1.trans (Nat.mul_le_mul (hlen.trans (hi.trans hnum_le)) (by omega))
      simp only [encCaiTrialState_apply, encCaiTrialStateFields, length_encProd,
        encUnary_apply, List.length_replicate, hidx]
      omega)
  refine ⟨?_, ?_⟩
  · simpa only [buildTrialListProgram, OracleComp.interpret_iterate] using hit.1
  · intro inp st hst
    rw [buildTrialListProgram, OracleComp.interpret_iterate] at hst
    exact hit.2 inp st hst

/-! ### Outer round loop and complete Cai program -/

/-- Input parameters to the outer `m + 1`-round Cai algorithm. -/
structure CaiRoundInput where
  /-- Encoded input instance bitstring. -/
  instWord : List Bool
  /-- Length `m` of YES witnesses. -/
  lenY : ℕ
  /-- Length `mZ` of NO witnesses. -/
  lenZ : ℕ
  /-- Trials per round `k = 16 * (m + mZ + 4)`. -/
  numTrials : ℕ
  /-- Coin stride per trial `(m + 1) * m + (m + 1)`. -/
  seedStride : ℕ
  /-- Full random coin string. -/
  coins : List Bool
  deriving DecidableEq

/-- Bitstring encoding for `CaiRoundInput`. -/
enc_structure encCaiRoundInput : CaiRoundInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary,
  numTrials : encUnary, seedStride : encUnary, coins : encBits

/-- State maintained across outer rounds of `caiProgram`. -/
structure CaiRoundState where
  /-- Current round index `0 ≤ roundIdx ≤ m + 1`. -/
  roundIdx : ℕ
  /-- Decided answer if halted early, or `none` if undecided. -/
  result : Option Bool
  /-- Accumulated counterexample list `S_t` of NO witnesses. -/
  sideZ : List (List Bool)
  deriving DecidableEq

/-- Bitstring encoding for `CaiRoundState`. -/
enc_structure encCaiRoundState : CaiRoundState where
  roundIdx : encUnary, result : (encOption encBool), sideZ : (encList encBits)

/-- YES survivability query `Q_Y(sideZ)` checking whether some `y` survives all `z ∈ sideZ`. -/
@[expose] def caiQueryY (inp : CaiRoundInput) (sideZ : List (List Bool)) : CaiOracleQuery :=
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideZ, []⟩

/-- NO killer query `Q_Z(sideY)` checking whether some `z` refutes all `y ∈ sideY`. -/
@[expose] def caiQueryZ (inp : CaiRoundInput) (sideY : List (List Bool)) : CaiOracleQuery :=
  ⟨true, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideY, []⟩

/-- Inner-loop input bundle constructed from outer round state `(inp, st)`. -/
@[expose] def caiRoundTrialInput (inp : CaiRoundInput) (st : CaiRoundState) : CaiTrialInput :=
  let roundLen := inp.numTrials * inp.seedStride
  let roundCoins := BitString.listBlock roundLen inp.coins st.roundIdx
  let hashDim := inp.lenY - st.roundIdx + 1
  ⟨inp.instWord, inp.lenY, inp.lenZ, hashDim, inp.seedStride, inp.numTrials, st.sideZ, roundCoins⟩

/-- One outer round step of Cai's algorithm: check `Q_Y`, sample `T_t`, and either halt with
`some true` or append a newly extracted counterexample `z` to `sideZ`. -/
@[expose] def caiRoundStepProgram (inp : CaiRoundInput) (st : CaiRoundState) :
    WordQueryComp Unit CaiRoundState := do
  if st.result.isSome then
    pure ⟨st.roundIdx + 1, st.result, st.sideZ⟩
  else
    let hasY ← queryBit (encCaiOracleQuery (caiQueryY inp st.sideZ))
    if !hasY then
      pure ⟨st.roundIdx + 1, some false, st.sideZ⟩
    else
      let trialSt ← buildTrialListProgram (caiRoundTrialInput inp st)
      let qZ := caiQueryZ inp trialSt.found
      let hasZ ← queryBit (encCaiOracleQuery qZ)
      if !hasZ then
        pure ⟨st.roundIdx + 1, some true, st.sideZ⟩
      else
        (fun z => ⟨st.roundIdx + 1, none, st.sideZ ++ [z]⟩) <$> extractBitsProgram qZ

private theorem isOraclePPTOn_caiRoundStepProgram :
    IsOraclePPTOn (encProd encCaiRoundInput encCaiRoundState) encCaiRoundState
      (fun pair : CaiRoundInput × CaiRoundState =>
        OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_extractBitsProgram.1
  have _ := isOraclePPTOn_buildTrialListProgram.1
  have hprog : IsOraclePPTOn (encProd encCaiRoundInput encCaiRoundState) encCaiRoundState
      (fun pair : CaiRoundInput × CaiRoundState =>
        if pair.2.result.isSome then
          pure ⟨pair.2.roundIdx + 1, pair.2.result, pair.2.sideZ⟩
        else do
          let hasY ← OracleComp.interpret ProbOracleComp.query
            (queryBit (encCaiOracleQuery (caiQueryY pair.1 pair.2.sideZ)))
          if !hasY then
            pure ⟨pair.2.roundIdx + 1, some false, pair.2.sideZ⟩
          else do
            let trialSt ← OracleComp.interpret ProbOracleComp.query
              (buildTrialListProgram (caiRoundTrialInput pair.1 pair.2))
            let hasZ ← OracleComp.interpret ProbOracleComp.query
              (queryBit (encCaiOracleQuery (caiQueryZ pair.1 trialSt.found)))
            if !hasZ then
              pure ⟨pair.2.roundIdx + 1, some true, pair.2.sideZ⟩
            else
              (fun z => CaiRoundState.mk (pair.2.roundIdx + 1) none (pair.2.sideZ ++ [z])) <$>
                OracleComp.interpret ProbOracleComp.query
                  (extractBitsProgram (caiQueryZ pair.1 trialSt.found))) := by
    realize_ppt [caiQueryY, caiQueryZ, caiRoundTrialInput, BitString.listBlock]
  refine hprog.congr fun pair _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  dsimp only [caiRoundStepProgram]
  split_ifs with h1
  · simp only [OracleComp.interpret_pure]
  · simp only [OracleComp.interpret_bind]
    congr 1
    funext hasY
    split_ifs with h2
    · simp only [OracleComp.interpret_pure]
    · simp only [OracleComp.interpret_bind]
      congr 1
      funext trialSt
      congr 1
      funext hasZ
      split_ifs <;> simp only [OracleComp.interpret_pure, OracleComp.interpret_map]

private theorem caiRoundLoop_step_inv (inp : CaiRoundInput) (i : ℕ) (st : CaiRoundState)
    (hinv : st.roundIdx = i ∧ st.sideZ.length ≤ i ∧ ∀ z ∈ st.sideZ, z.length = inp.lenZ)
    (next : CaiRoundState)
    (hnext : next ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query
      (caiRoundStepProgram inp st))) :
    next.roundIdx = i + 1 ∧ next.sideZ.length ≤ i + 1 ∧ ∀ z ∈ next.sideZ, z.length = inp.lenZ := by
  rcases hinv with ⟨hidx, hlen, hz⟩
  dsimp only [caiRoundStepProgram] at hnext
  by_cases hres : st.result.isSome
  · supp_cases hnext [ite_eq_left hres, OracleComp.interpret_pure]
    exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
  · supp_cases hnext [ite_eq_right hres, OracleComp.interpret_bind] with ⟨hasY, -, hnext₁⟩
    by_cases hY : !hasY
    · supp_cases hnext₁ [ite_eq_left hY, OracleComp.interpret_pure]
      exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
    · supp_cases hnext₁ [ite_eq_right hY, OracleComp.interpret_bind] with
        ⟨trialSt, -, hasZ, -, hnext₃⟩
      by_cases hZ : !hasZ
      · supp_cases hnext₃ [ite_eq_left hZ, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
      · supp_cases hnext₃ [ite_eq_right hZ, OracleComp.interpret_map] with ⟨z, hzSup, rfl⟩
        have hzLen := isOraclePPTOn_extractBitsProgram.2 (caiQueryZ inp trialSt.found) z hzSup
        simp only [caiQueryZ, ↓reduceIte] at hzLen
        refine ⟨by simp only [hidx], ?_, fun w hw => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · rcases List.mem_append.mp hw with hw' | hw'
          · exact hz w hw'
          · rw [List.mem_singleton.mp hw']
            exact hzLen

private theorem caiRoundLoop_state_size (inp : CaiRoundInput) (i : ℕ) (st : CaiRoundState)
    (hi : i ≤ inp.lenY + 1)
    (hinv : st.roundIdx = i ∧ st.sideZ.length ≤ i ∧ ∀ z ∈ st.sideZ, z.length = inp.lenZ) :
    (encCaiRoundState st).length ≤ 2 * (encCaiRoundInput inp).length + 12 +
      ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1) := by
  rcases hinv with ⟨hidx, hlen, hz⟩
  have hlenY_le : inp.lenY ≤ (encCaiRoundInput inp).length := by
    simpa only [encUnary_apply, List.length_replicate] using encCaiRoundInput_lenY_length_le inp
  have hlenZ_le : inp.lenZ ≤ (encCaiRoundInput inp).length := by
    simpa only [encUnary_apply, List.length_replicate] using encCaiRoundInput_lenZ_length_le inp
  have hres_le : (encOption encBool st.result).length ≤ 2 := by
    cases st.result with
    | none =>
      simp only [encOption_none, List.length_nil]
      decide
    | some b =>
      rw [encOption_some, encBool_apply]
      simp only [List.length_cons, List.length_nil]
      decide
  have hside_le : (encList encBits st.sideZ).length ≤
      ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1) := by
    have h1 := length_encList_le encBits st.sideZ (b := inp.lenZ) fun z hz' =>
      by simp only [encBits_apply, hz z hz', le_rfl]
    exact h1.trans (Nat.mul_le_mul (hlen.trans (hi.trans (Nat.add_le_add_right hlenY_le 1)))
      (by omega))
  simp only [encCaiRoundState_apply, encCaiRoundStateFields, length_encProd,
    encUnary_apply, List.length_replicate, hidx]
  omega

private theorem isOraclePPTOn_caiRoundLoop :
    IsOraclePPTOn encCaiRoundInput encCaiRoundState
        (fun inp => OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) ∧
      ∀ inp st, st ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) →
        st.roundIdx = inp.lenY + 1 ∧ st.sideZ.length ≤ inp.lenY + 1 ∧
          ∀ z ∈ st.sideZ, z.length = inp.lenZ := by
  have hcount : ComputableInPolyTime (fun inp : CaiRoundInput => inp.lenY + 1)
      encCaiRoundInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiRoundInput => CaiRoundState.mk 0 none [])
      encCaiRoundInput encCaiRoundState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiRoundInput inp).length)
      (fun inp => 2 * (encCaiRoundInput inp).length + 12 +
        ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiRoundInput)
    (stateEncoding := encCaiRoundState)
    (count := fun inp => inp.lenY + 1)
    (initial := fun _ => ⟨0, none, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram inp st))
    hcount hinit isOraclePPTOn_caiRoundStepProgram
    (fun inp i st => st.roundIdx = i ∧ st.sideZ.length ≤ i ∧ ∀ z ∈ st.sideZ, z.length = inp.lenZ)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hz => nomatch hz⟩)
    (fun inp i st _ hinv next hnext => caiRoundLoop_step_inv inp i st hinv next hnext)
    hsize
    (fun inp i st hi hinv => caiRoundLoop_state_size inp i st hi hinv)
  refine ⟨?_, ?_⟩
  · simpa only [OracleComp.interpret_iterate] using hit.1
  · intro inp st hst
    rw [OracleComp.interpret_iterate] at hst
    exact hit.2 inp st hst

/-- Constructs the `CaiRoundInput` parameters from an instance encoding `enc`, witness-length
polynomials `p`, `q`, and input/coin pair `x`. -/
@[expose] def caiRoundInputOf (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : CaiRoundInput :=
  let m := p.eval (enc x.1).length
  let mZ := q.eval (enc x.1).length
  let numTrials := 16 * (m + mZ + 4)
  let seedStride := (m + 1) * m + (m + 1)
  ⟨enc x.1, m, mZ, numTrials, seedStride, x.2⟩

/-- Complete Cai `WordQueryComp` oracle algorithm for an `S₂P` verifier `(p, q)`.
Runs `m + 1` rounds via `caiRoundStepProgram` and finishes with **Step 4**: if still
undecided (`finalSt.result = none`), queries `Q_Y(finalSt.sideZ)` one final time and outputs
`some false` when `false` (`none` when `true`). -/
@[expose] def caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : WordQueryComp Unit (Option Bool) := do
  let inp := caiRoundInputOf enc p q x
  let finalSt ← OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩
  if finalSt.result.isSome then
    pure finalSt.result
  else
    (fun hasY => if !hasY then some false else none) <$>
      queryBit (encCaiOracleQuery (caiQueryY inp finalSt.sideZ))

/-- `caiProgram` is polynomial-time oracle-realizable on `(encProd enc encBits)`. -/
theorem isOraclePPTOn_caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ) :
    IsOraclePPTOn (encProd enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (caiProgram enc p q x)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_caiRoundLoop.1
  have _ : ComputableInPolyTime (caiRoundInputOf enc p q) (encProd enc encBits)
      encCaiRoundInput := by
    realize_ppt [caiRoundInputOf]
  have hprog : IsOraclePPTOn (encProd enc encBits) (encOption encBool)
      (fun x : α × List Bool => do
        let inp := caiRoundInputOf enc p q x
        let finalSt ← OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)
        if finalSt.result.isSome then
          pure finalSt.result
        else
          (fun hasY => if !hasY then some false else none) <$>
            OracleComp.interpret ProbOracleComp.query
              (queryBit (encCaiOracleQuery (caiQueryY inp finalSt.sideZ)))) := by
    realize_ppt [caiQueryY]
  refine hprog.congr fun x _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  dsimp only [caiProgram]
  rw [OracleComp.interpret_bind]
  congr 1
  funext st
  split_ifs <;> simp only [OracleComp.interpret_pure, OracleComp.interpret_map]

/-- Polynomial bounding the total number of random coin bits consumed by `caiProgram`. -/
noncomputable def caiCoinPoly (p q : Polynomial ℕ) : Polynomial ℕ :=
  (p + 1) * ((Polynomial.C 16 * (p + q + Polynomial.C 4)) * ((p + 1) * p + (p + 1)))

/-- Explicit evaluation formula for `caiCoinPoly`. -/
theorem caiCoinPoly_eval (p q : Polynomial ℕ) (n : ℕ) :
    (caiCoinPoly p q).eval n =
      (p.eval n + 1) * ((16 * (p.eval n + q.eval n + 4)) *
        ((p.eval n + 1) * p.eval n + (p.eval n + 1))) := by
  simp only [caiCoinPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C]

/-! ### Round state evolution and zero-error soundness -/

/-- State of Cai's outer loop after `t` rounds on input `a` and coin string `coins`. -/
@[expose] noncomputable def caiStateAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    CaiRoundState :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (OracleComp.iterate t (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))) ⟨0, none, []⟩)

/-- Initial state at round `0`. -/
theorem caiStateAt_zero (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    caiStateAt enc p q V_raw a 0 coins = ⟨0, none, []⟩ := rfl

/-- One-step recurrence for `caiStateAt`. -/
theorem caiStateAt_succ (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    caiStateAt enc p q V_raw a (t + 1) coins =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a t coins)) := by
  unfold caiStateAt
  rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
    ← OracleComp.interpret_id_iterate]

private theorem caiRoundStepProgram_congr_coins {inp₁ inp₂ : CaiRoundInput}
    (h1 : inp₁.instWord = inp₂.instWord) (h2 : inp₁.lenY = inp₂.lenY)
    (h3 : inp₁.lenZ = inp₂.lenZ) (h4 : inp₁.numTrials = inp₂.numTrials)
    (h5 : inp₁.seedStride = inp₂.seedStride) (st : CaiRoundState)
    (hcoins :
      BitString.listBlock (inp₁.numTrials * inp₁.seedStride) inp₁.coins st.roundIdx =
        BitString.listBlock (inp₂.numTrials * inp₂.seedStride) inp₂.coins st.roundIdx) :
    caiRoundStepProgram inp₁ st = caiRoundStepProgram inp₂ st := by
  rcases inp₁ with ⟨iw₁, ly₁, lz₁, nt₁, ss₁, c₁⟩
  rcases inp₂ with ⟨iw₂, ly₂, lz₂, nt₂, ss₂, c₂⟩
  dsimp only at h1 h2 h3 h4 h5 hcoins
  subst h1 h2 h3 h4 h5
  simp only [caiRoundStepProgram, caiQueryY, caiQueryZ, caiRoundTrialInput, hcoins]

/-- `roundIdx` invariant of `caiStateAt`: after `t` rounds, `roundIdx = t`. -/
theorem caiStateAt_roundIdx (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    (caiStateAt enc p q V_raw a t coins).roundIdx = t := by
  induction t with
  | zero => rfl
  | succ k ihk =>
    rw [caiStateAt_succ]
    change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram _ _)).run.roundIdx = _
    dsimp only [caiRoundStepProgram]
    split_ifs
    · simp only [OracleComp.interpret_pure, Id.run_pure]
      exact congrArg (· + 1) ihk
    · simp only [OracleComp.interpret_bind, Id.run_bind]
      split_ifs
      · simp only [OracleComp.interpret_pure, Id.run_pure]
        exact congrArg (· + 1) ihk
      · simp only [OracleComp.interpret_bind, Id.run_bind]
        split_ifs
        · simp only [OracleComp.interpret_pure, Id.run_pure]
          exact congrArg (· + 1) ihk
        · simp only [OracleComp.interpret_map, Id.run_map]
          exact congrArg (· + 1) ihk

private theorem caiStateAt_take_eq (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins₁ coins₂ : List Bool) (t : ℕ)
    (htake : coins₁.take (t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1)))) =
      coins₂.take (t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))))) :
    ∀ j ≤ t, caiStateAt enc p q V_raw a j coins₁ = caiStateAt enc p q V_raw a j coins₂ := by
  intro j hj
  induction j with
  | zero => simp only [caiStateAt_zero]
  | succ j ih =>
    rw [caiStateAt_succ, caiStateAt_succ, ih (Nat.le_of_succ_le hj)]
    have hblock :
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₁)).numTrials *
            (caiRoundInputOf enc p q (a, coins₁)).seedStride)
          coins₁ (caiStateAt enc p q V_raw a j coins₂).roundIdx =
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₂)).numTrials *
            (caiRoundInputOf enc p q (a, coins₂)).seedStride)
          coins₂ (caiStateAt enc p q V_raw a j coins₂).roundIdx := by
      rw [caiStateAt_roundIdx]
      dsimp only [caiRoundInputOf, BitString.listBlock]
      set R := 16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))
      have hmul : (j + 1) * R ≤ t * R := Nat.mul_le_mul_right R hj
      have hle : R ≤ t * R - j * R := by
        rw [Nat.add_mul] at hmul
        omega
      have hsub1 : (coins₁.take (t * R)).drop (j * R) =
          (coins₁.drop (j * R)).take (t * R - j * R) := List.drop_take
      have hsub2 : (coins₂.take (t * R)).drop (j * R) =
          (coins₂.drop (j * R)).take (t * R - j * R) := List.drop_take
      have htake1 : ((coins₁.drop (j * R)).take (t * R - j * R)).take R =
          (coins₁.drop (j * R)).take R := by
        rw [List.take_take, Nat.min_eq_left hle]
      have htake2 : ((coins₂.drop (j * R)).take (t * R - j * R)).take R =
          (coins₂.drop (j * R)).take R := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [← htake1, ← htake2, ← hsub1, ← hsub2, htake]
    have hstepEq := caiRoundStepProgram_congr_coins (inp₁ := caiRoundInputOf enc p q (a, coins₁))
      (inp₂ := caiRoundInputOf enc p q (a, coins₂)) rfl rfl rfl rfl rfl
      (caiStateAt enc p q V_raw a j coins₂) hblock
    rw [hstepEq]

/-- `caiStateAt` at round `t` depends only on a coin prefix `u` covering the first `t` rounds. -/
theorem caiStateAt_append_left (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (u rest : List Bool)
    (hlen : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))) ≤
      u.length) :
    caiStateAt enc p q V_raw a t (u ++ rest) = caiStateAt enc p q V_raw a t u :=
  caiStateAt_take_eq enc p q V_raw a (u ++ rest) u t (List.take_append_of_le_length hlen) t le_rfl

private theorem length_mem_found_buildTrialListProgram {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) :
    ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram inp)).found, y.length = inp.lenY := by
  classical
  have hind : ∀ j : ℕ, ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)).found, y.length = inp.lenY := by
    intro j
    induction j with
    | zero =>
      rw [OracleComp.interpret_id_iterate, Function.iterate_zero_apply]
      intro y hy
      exact nomatch hy
    | succ j ih =>
      rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
        ← OracleComp.interpret_id_iterate]
      change ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp _)).run.found, y.length = inp.lenY
      dsimp only [caiTrialStepProgram]
      simp only [OracleComp.interpret_bind, Id.run_bind]
      set st := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)
      by_cases hhit : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (queryBit (encCaiOracleQuery (trialSeedQuery inp st.trialIdx)))).run = true
      · simp only [ite_eq_left hhit, OracleComp.interpret_map, Id.run_map]
        have hqMem : { trialSeedQuery inp st.trialIdx with prefixBits := [] } ∈
            encCaiOracleQuery ⁻¹' caiOracle V_raw := by
          dsimp only [Id.run] at hhit
          rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq] at hhit
          rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
          simpa only [trialSeedQuery] using hhit
        have hyLen := (interpret_extractBitsProgram hqMem).1
        simp only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyLen
        intro y hy
        rcases List.mem_append.mp hy with hy' | hy'
        · exact ih y hy'
        · rw [List.mem_singleton.mp hy']
          exact hyLen
      · simp only [ite_eq_right hhit, OracleComp.interpret_pure, Id.run_pure]
        exact ih
  exact hind inp.numTrials

/-- On any member `a ∈ A`, the YES survivability query `caiQueryY` holds against any list `sideZ`
of counterexamples of length `q(|enc a|)`. -/
theorem caiQueryY_holds_of_mem {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) {a : α} (ha : a ∈ A) (coins : List Bool)
    {sideZ : List (List Bool)} (hzLen : ∀ z ∈ sideZ, z.length = q.eval (enc a).length) :
    caiQueryY (caiRoundInputOf enc p q (a, coins)) sideZ ∈
      {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
  obtain ⟨yStar, hyStarLen, hyStar⟩ := (hS a).1 ha
  simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryY, caiRoundInputOf,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨yStar, hyStarLen, List.nil_prefix, ?_, fun z hz => ?_⟩
  · rw [hashZero_eq_true_iff]
    ext i
    exact Fin.elim0 i
  · rw [hagree]
    exact hyStar z (hzLen z hz)

private theorem caiQueryZ_holds_of_not_mem {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) {a : α} (ha : a ∉ A) (coins : List Bool)
    {sideY : List (List Bool)} (hyLen : ∀ y ∈ sideY, y.length = p.eval (enc a).length) :
    caiQueryZ (caiRoundInputOf enc p q (a, coins)) sideY ∈
      {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
  obtain ⟨zStar, hzStarLen, hzStar⟩ := (hS a).2 ha
  simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryZ, caiRoundInputOf, ↓reduceIte]
  refine ⟨zStar, hzStarLen, List.nil_prefix, fun y hy => ?_⟩
  rw [hagree]
  exact hzStar y (hyLen y hy)

open Classical in
private theorem caiStateAt_soundness_succ {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) (a : α) (coins : List Bool) (t : ℕ)
    (ih : let st := caiStateAt enc p q V_raw a t coins
      st.roundIdx = t ∧ (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
        (st.result = some true → a ∈ A) ∧ (st.result = some false → a ∉ A)) :
    let st := caiStateAt enc p q V_raw a (t + 1) coins
    st.roundIdx = t + 1 ∧ (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
      (st.result = some true → a ∈ A) ∧ (st.result = some false → a ∉ A) := by
  rcases ih with ⟨hidx, hzLen, htrue, hfalse⟩
  rw [caiStateAt_succ]
  change let st := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))
      (caiStateAt enc p q V_raw a t coins))).run
    st.roundIdx = t + 1 ∧ (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
      (st.result = some true → a ∈ A) ∧ (st.result = some false → a ∉ A)
  dsimp only [caiRoundStepProgram]
  by_cases hres : (caiStateAt enc p q V_raw a t coins).result.isSome
  · simp only [ite_eq_left hres, OracleComp.interpret_pure, Id.run_pure]
    exact ⟨congrArg (· + 1) hidx, hzLen, htrue, hfalse⟩
  · simp only [ite_eq_right hres, OracleComp.interpret_bind, Id.run_bind]
    set hasY := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (queryBit (encCaiOracleQuery (caiQueryY (caiRoundInputOf enc p q (a, coins))
        (caiStateAt enc p q V_raw a t coins).sideZ)))).run
    have hhasY : hasY = decide (caiQueryY (caiRoundInputOf enc p q (a, coins))
        (caiStateAt enc p q V_raw a t coins).sideZ ∈
        {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) :=
      interpret_queryBit_encCaiOracleQuery _
    by_cases hY : !hasY
    · simp only [ite_eq_left hY, OracleComp.interpret_pure, Id.run_pure]
      refine ⟨congrArg (· + 1) hidx, hzLen, fun h => by simp at h, fun _ ha => ?_⟩
      rw [hhasY, Bool.not_eq_true', decide_eq_false_iff_not] at hY
      exact hY (caiQueryY_holds_of_mem hagree hS ha coins hzLen)
    · simp only [ite_eq_right hY, OracleComp.interpret_bind, Id.run_bind]
      let trialInp := caiRoundTrialInput (caiRoundInputOf enc p q (a, coins))
        (caiStateAt enc p q V_raw a t coins)
      let trialSt := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (buildTrialListProgram trialInp)).run
      have hTlen : ∀ y ∈ trialSt.found, y.length = p.eval (enc a).length :=
        length_mem_found_buildTrialListProgram trialInp
      set hasZ := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (queryBit (encCaiOracleQuery (caiQueryZ (caiRoundInputOf enc p q (a, coins))
          trialSt.found)))).run
      have hhasZ : hasZ = decide (caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) :=
        interpret_queryBit_encCaiOracleQuery _
      by_cases hZ : !hasZ
      · simp only [ite_eq_left hZ, OracleComp.interpret_pure, Id.run_pure]
        refine ⟨congrArg (· + 1) hidx, hzLen, fun _ => by_contra fun ha => ?_,
          fun h => by simp at h⟩
        rw [hhasZ, Bool.not_eq_true', decide_eq_false_iff_not] at hZ
        exact hZ (caiQueryZ_holds_of_not_mem hagree hS ha coins hTlen)
      · simp only [ite_eq_right hZ, OracleComp.interpret_map, Id.run_map]
        have hqZmem : { caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found with
            prefixBits := [] } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
          rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
          rw [hhasZ, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hZ
          simpa only [caiQueryZ] using hZ
        have hextr := interpret_extractBitsProgram hqZmem
        refine ⟨congrArg (· + 1) hidx, fun w hw => ?_, fun h => by simp at h,
          fun h => by simp at h⟩
        rcases List.mem_append.mp hw with hw' | hw'
        · exact hzLen w hw'
        · rw [List.mem_singleton.mp hw']
          simpa only [caiQueryZ, caiRoundInputOf, trialSt, trialInp, Id.run, ↓reduceIte] using
            hextr.1

/-- Structural invariant on `caiStateAt` needed for zero-error soundness (`sideZ` always has words
of length `mZ`, and `result` never disagrees with `a ∈ A`). -/
theorem caiStateAt_soundness {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) (a : α) (coins : List Bool) (t : ℕ) :
    let st := caiStateAt enc p q V_raw a t coins
    st.roundIdx = t ∧
      (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
      (st.result = some true → a ∈ A) ∧
      (st.result = some false → a ∉ A) := by
  induction t with
  | zero =>
    rw [caiStateAt_zero]
    exact ⟨rfl, fun _ hz => (List.not_mem_nil hz).elim,
      fun h => by simp at h, fun h => by simp at h⟩
  | succ t ih => exact caiStateAt_soundness_succ hagree hS a coins t ih

end Cslib.Complexity
