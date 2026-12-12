/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter
import CslibFrontier.Computability.PolyTime.SparseMonomialJet

/-!
# Tests for sparse `𝔽₂` polynomial-system zero counter, CNF leaf counter, and monomial `z`-jets

Kernel-checked (`decide`, `rfl`, `fun_prop`) boundary and wire-layout regression tests for:
- `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter`
- `Cslib.Complexity.SparseCNFLeafCounter`
- `Cslib.SparseMonomialJet`
-/

namespace CslibFrontierTests.SparsePolyCounter

section PolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM
open Cslib.GenericRAM.HeavyBranchFold Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

/-- Poison branch oracle returning `999999` if invoked on `n' < 20`, verifying fallback guards. -/
private def poisonBranchEval (inp : BranchEvalInput) : ℕ :=
  if inp.numVars < 20 then 999999 else rootCount inp.numVars inp.equations

private theorem poisonBranchEval_exact (n' : ℕ) (eqs' : List (List (List ℕ)))
    (h : checkBranchFeasible 0 (n', eqs') = true) :
    poisonBranchEval (prepareBranchEvalInput (n', eqs')) = rootCount n' eqs' := by
  have h20 : 20 ≤ n' := (feasible_of_checkBranchFeasible h).2.2.2.twenty_le
  unfold poisonBranchEval prepareBranchEvalInput; simp only [Nat.not_lt.mpr h20, ↓reduceIte]

private def mkSys (n k_deg s_div b₀ : ℕ) (eqs : List (List (List ℕ))) : SparseSystemInput :=
  { numVars := n
    params := { degreeCap := k_deg, branchDiv := s_div, heavyThreshold := b₀ }
    equations := eqs }

-- Wire-layout preservation: `encBranchEvalInput` and `encSparseSystemInput` produce the exact
-- same encoded words as the former nested tuple encodings.
example (inp : BranchEvalInput) :
    encBranchEvalInput inp =
      let encQuad := encProd encNat (encProd encNat (encProd encNat encNat))
      encProd (encProd encUnary encUnary)
        (encProd encQuad (encProd encQuad encSparseSystem))
        ((inp.numVars, inp.maxDegree),
          (inp.factorIncidence, inp.factorWidth, inp.augmentedIncidence, inp.incidenceExponent),
          (inp.numGroups, inp.numNodes, inp.rowBound, inp.intervalStart), inp.equations) :=
  rfl

example (inp : SparseSystemInput) :
    encSparseSystemInput inp =
      encProd encUnary
        (encProd (encProd encUnary (encProd encNat encNat)) encSparseSystem)
        (inp.numVars, (inp.params.degreeCap, inp.params.branchDiv, inp.params.heavyThreshold),
          inp.equations) :=
  rfl

-- 1. Empty (`2 ^ n`, incl. `n = 0`), tautology `0 = 0` (`[[]]`), and `1 = 0` (`[[[]]]`).
example : countSparsePolySystem 0 0 poisonBranchEval (mkSys 0 0 1 1 []) = 1 ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 4 0 2 1 []) = 16 ∧
    countSparsePolySystem 10 0 poisonBranchEval (mkSys 4 0 2 1 []) = 16 ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 3 0 1 1 [[]]) = 8 ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 3 0 1 1 [[[]]]) = 0 ∧
    countSparsePolySystem 10 0 poisonBranchEval (mkSys 3 0 1 1 [[[]]]) = 0 := by decide

-- 2. Single-equation sparse `𝔽₂` system `x₀ ⊕ x₁ x₂ = 0` on `n = 4` (`S = [0, 1, 2]`, 8 branches).
private def singleEq4 : List (List (List ℕ)) := [[[0], [1, 2]]]
example : heavyVarList 4 0 singleEq4 = [0, 1, 2] ∧
    checkTopFeasible 0 (mkSys 4 2 1 0 singleEq4) = true ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 4 2 1 0 singleEq4) = 8 ∧
    rootCount 4 singleEq4 = 8 := by decide

-- 3. Multi-equation 4-variable system (`S = [1, 3]`, `.tautology`/`.contradiction`/`.reduced`).
private def multiSys4 : List (List (List ℕ)) := [[[1], [1, 3]], [[0, 3], [2, 3], [0, 1, 3]]]
example : heavyVarList 4 1 multiSys4 = [1, 3] ∧
    checkTopFeasible 0 (mkSys 4 3 2 1 multiSys4) = true ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 4 3 2 1 multiSys4) = 8 ∧
    commonZeroCount univ (fun i : Fin multiSys4.length => toFinsetEquation 4 multiSys4[i]) = 8 :=
  ⟨by decide, by decide, by decide, (countSparsePolySystem_eq_commonZeroCount (N₀_top := 0)
    poisonBranchEval_exact (mkSys 4 3 2 1 multiSys4)
    (checkCanonicalSystem_eq_true_iff.mp (by decide))
    (checkVarsLt_eq_true_iff.mp (by decide))).symm.trans (by decide)⟩

-- 4. Multi-equation 5-variable cubic system (`S = [4]`) + `mkPaperSparseInput` + scope metrics.
private def cubicSys5 : List (List (List ℕ)) :=
  [[[0, 1, 4], [1, 2], []], [[2, 3, 4]], [[0, 3], [3, 4]]]
example : heavyVarList 5 2 cubicSys5 = [4] ∧ checkTopFeasible 0 (mkSys 5 3 2 2 cubicSys5) = true ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 5 3 2 2 cubicSys5) = 6 ∧
    checkTopFeasible 2 (mkPaperSparseInput 4 3 multiSys4) = true ∧
    countSparsePolySystem 2 0 poisonBranchEval (mkPaperSparseInput 4 3 multiSys4) = 8 ∧
    scopeWidthOn 4 [[0, 3], [2, 3], [0, 1, 3]] = 4 ∧ sysMaxDegree multiSys4 = 3 ∧
    branchMaxFactorIncidence 4 multiSys4 = 3 ∧ branchMaxFactorWidth 4 multiSys4 = 4 ∧
    branchAugmentedIncidence 4 multiSys4 = 10 := by decide

-- 5. Fallback boundaries: small `n`, excess heavy variables, non-canonical / out-of-range inputs.
example : checkTopFeasible 5 (mkSys 4 3 2 1 multiSys4) = false ∧
    countSparsePolySystem 5 0 poisonBranchEval (mkSys 4 3 2 1 multiSys4) = 8 ∧
    checkTopFeasible 0 (mkSys 4 3 3 1 multiSys4) = false ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 4 3 3 1 multiSys4) = 8 ∧
    checkCanonicalSystem [[[1, 0]]] = false ∧ checkCanonicalSystem [[[0], [0]]] = false ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 2 2 1 1 [[[1, 0]]]) = 3 ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 2 1 1 1 [[[0], [0]]]) = 4 ∧
    checkVarsLt 2 [[[3]]] = false ∧
    countSparsePolySystem 0 0 poisonBranchEval (mkSys 2 1 1 1 [[[3]]]) = 4 := by decide

-- 6. Context-carrying §6.3 CNF parity-system wrapper (`countContextParity` = `numPassing`).
private def φ2Fin : Logic.PL.CNF (Fin 3) :=
  [[(⟨0, by decide⟩, true), (⟨1, by decide⟩, false)],
   [(⟨1, by decide⟩, true), (⟨2, by decide⟩, true)]]
private abbrev TestCtx := (ℕ × ℕ × ℕ) × Logic.PL.CNF ℕ
private def ctx2 : TestCtx := ((3, 1, 1), φ2Fin.map (List.map fun l => ((l.1 : ℕ), l.2)))
private def rows2 : List (List Bool) := [[true, false], [false, true]]
example : countContextParity 0 0 2 (fun c : TestCtx => c.1.1) (fun c => c.1.2.1) (fun c => c.1.2.2)
    Prod.snd poisonBranchEval (ctx2, rows2) =
      numPassing φ2Fin.violations (rows2.map (ofList φ2Fin.length)) ∧
    numPassing φ2Fin.violations (rows2.map (ofList φ2Fin.length)) = 4 :=
  ⟨countContextParity_eq_numPassing (nOf := fun c : TestCtx => c.1.1)
    (sDivOf := fun c => c.1.2.1) (b₀Of := fun c => c.1.2.2) (φOf := Prod.snd) (N₀_top := 0)
    (k_deg := 2) poisonBranchEval_exact ctx2 φ2Fin rows2 rfl (fun c hc => by
      rw [φ2Fin] at hc; cases hc with
      | head => decide
      | tail _ h => cases h with | head => decide | tail _ h => nomatch h), by decide⟩

-- 7. Compositional `fun_prop` checks.
example : ComputableInPolyTime prepareBranchEvalInput
    (encProd encUnary (encList (encList (encList encNat)))) encBranchEvalInput := by fun_prop
example : ComputableInPolyTime (checkTopFeasible 20) encSparseSystemInput encBool := by fun_prop

-- 8. Exposed `branchNeutralScope` evaluation across module boundaries.
example :
    (0 : Fin 4) ∉ branchNeutralScope 4 multiSys4 (Sum.inl ⟨0, by decide⟩) ∧
    (1 : Fin 4) ∈ branchNeutralScope 4 multiSys4 (Sum.inl ⟨0, by decide⟩) ∧
    (3 : Fin 4) ∈ branchNeutralScope 4 multiSys4 (Sum.inl ⟨0, by decide⟩) ∧
    (2 : Fin 4) ∈ branchNeutralScope 4 multiSys4 (Sum.inr ⟨2, by decide⟩) ∧
    (1 : Fin 4) ∉ branchNeutralScope 4 multiSys4 (Sum.inr ⟨2, by decide⟩) := by
  unfold branchNeutralScope
  simp only [withNeutralScope, mem_equationScope_toFinsetEquation]
  decide

end PolyCounter

section CNFLeafCounter

open Cslib.Complexity.InitialTestsSearch Cslib.Complexity.SparseCNFLeafCounter
open Cslib.GenericRAM.ExhaustiveCountFallback Cslib.Logic.PL Cslib.Logic.PL.CNF

private abbrev declExh (N₀ : ℕ) (x : (ℕ × ℕ) × CNF ℕ) : ℕ :=
  sparseCNFDeclaredCounter Prod.fst Prod.snd 3 N₀ countSystemExhaustive x

private abbrev leafExh (N₀ : ℕ) (x : (ℕ × ℕ) × CNF ℕ) : ℕ :=
  sparseCNFLeafCounter Prod.fst Prod.snd 3 N₀ countSystemExhaustive x

-- Degenerate, unit-clause, unused-variable, and guard boundary cases.
example :
    (declExh 2 ((0, 1), []) = 1 ∧ leafExh 2 ((0, 1), []) = 1) ∧
    (declExh 2 ((3, 1), []) = 8 ∧ leafExh 2 ((3, 1), []) = 1) ∧
    (declExh 4 ((1, 1), [[(0, true)]]) = 1 ∧ leafExh 4 ((1, 1), [[(0, true)]]) = 1) ∧
    (declExh 4 ((3, 1), [[(0, true)]]) = 4 ∧ leafExh 4 ((3, 1), [[(0, true)]]) = 1) ∧
    (declExh 2 ((0, 1), [[]]) = 0 ∧ leafExh 2 ((0, 1), [[]]) = 0) ∧
    (declExh 2 ((4, 1), [[(0, true)], []]) = 0 ∧
      leafExh 2 ((4, 1), [[(0, true)], []]) = 0) ∧
    declExh 2 ((5, 2), [[(0, true), (1, true), (2, true), (3, true)]]) = 0 ∧
    declExh 2 ((2, 2), [[(2, true)]]) = 0 ∧
    (declExh 2 ((2, 1), [[(0, true)], [(1, true)], [(0, false), (1, false)]]) = 0 ∧
      leafExh 2 ((2, 1), [[(0, true)], [(1, true)], [(0, false), (1, false)]]) = 0) ∧
    (declExh 2 ((2, 1), [[(0, true)], [(0, true)], [(0, true)]]) = 0 ∧
      leafExh 2 ((2, 1), [[(0, true)], [(0, true)], [(0, true)]]) = 0) ∧
    (declExh 3 ((2, 1), [[(0, true)], [(0, true)], [(0, true)]]) = 2 ∧
      leafExh 3 ((2, 1), [[(0, true)], [(0, true)], [(0, true)]]) = 1) := by
  decide

private def psi3 : CNF ℕ :=
  [[(0, true), (1, false), (2, true)], [(0, false), (2, true)], [(1, true), (2, false)]]

-- Multi-clause sparse `3`-CNF across fallback, pipeline primitives, and fast path.
example :
    psi3.modelCount = 3 ∧
    psi3.modelCountOn (Finset.range 4) = 6 ∧
    declExh 5 ((4, 1), psi3) = 6 ∧
    leafExh 5 ((4, 1), psi3) = 3 ∧
    entersSparseFastPath 3 2 4 1 psi3 = true ∧
    ((initialTestsRows 3 1).length ≤ 12 ∧ ∀ r ∈ initialTestsRows 3 1, r.length = 3) ∧
    (let initRows := initialTestsRows 3 1
      let rows := greedyParityRows
        (fun r => compiledRowCounter 3 countSystemExhaustive ((4, psi3), r)) 1 3 1 initRows
      compiledRowCounter 3 countSystemExhaustive ((4, psi3), rows) = 6) ∧
    declExh 2 ((4, 1), psi3) = 6 ∧
    leafExh 2 ((4, 1), psi3) = 3 := by
  have hw : ∀ c ∈ psi3, c.length ≤ 3 := by decide
  have hsub : psi3.vars.toFinset ⊆ Finset.range 4 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [declExh, sparseCNFDeclaredCounter_exhaustive_eq_modelCountOn (NOf := Prod.fst)
      (BOf := Prod.snd) (p := (4, 1)) hw hsub (Or.inl (by decide))]
    decide
  · rw [leafExh, sparseCNFLeafCounter_exhaustive_eq_modelCount (NOf := Prod.fst)
      (BOf := Prod.snd) (p := (4, 1)) hw hsub (Or.inl (by decide))]
    decide

end CNFLeafCounter

section MonomialJet

open Cslib Turing.MultiTapeTM

-- `taylorShiftZJet` boundary (`J = 0`, `[]`), truncation, padding, and `t < 0`.
example :
    taylorShiftZJet 0 4 [2, -3, 1] = [] ∧
      taylorShiftZJet 2 4 [2, -3, 1] = [6, 5] ∧
      taylorShiftZJet 4 4 [2, -3, 1] = [6, 5, 1, 0] ∧
      taylorShiftZJet 3 (-2) [2, -3, 1] = [12, -7, 1] ∧
      taylorShiftZJet 3 5 [] = [0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (Polynomial.taylor 4 (Polynomial.ofCoeffList [2, -3, 1])).coeff 1 = 5 :=
  (getD_taylorShiftZJet_of_lt (J := 3) (by decide) 4 [2, -3, 1]).symm

-- Affine-Taylor input `z`-jet (`evalAffineInputZJet` & `AffineTaylor.affineInput`).
example :
    let rowCoeffs : List (List ℤ) := [[1, 2], [-3, 0, 1], [4, -1]]
    let idRow0 : List (List ℤ) := [[6], [], []]
    let U := [false, true, true]; let x := [true, false, true]
    evalBaselineAt 2 rowCoeffs x = 7 ∧ evalTaylorCorrectionZJet 3 2 rowCoeffs U = [0, 3, 1] ∧
      evalAffineInputZJet 3 2 rowCoeffs U x = [7, 3, 1] ∧
      evalAffineInputZJet 0 2 rowCoeffs U x = [] ∧
      evalAffineInputZJet 3 0 idRow0 [false, false, false] [true, false, true] = [6, 0, 0] ∧
      evalAffineInputZJetTable 3 2 [rowCoeffs, idRow0] U x = [[7, 3, 1], [6, 0, 0]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let row : List (List ℤ) := [[1, 2], [-3, 0, 1], [4, -1]]
    let U := [false, true, true]; let x := [true, false, true]
    let p := (Cslib.AffineTaylor.affineInput (fun i : Fin row.length =>
        Polynomial.ofCoeffList (row.getD i [])) 2 (fun i : Fin row.length => x.getD i false)).map
      (MvPolynomial.eval fun i : Fin row.length => Cslib.BitString.bitVal ℤ (U.getD i false))
    p.coeff 0 = 7 ∧ p.coeff 1 = 3 ∧ p.coeff 2 = 1 :=
  ⟨(getD_evalAffineInputZJet_eq_coeff_affineInput (J := 3) (by decide) 2 _ _ _).symm,
    (getD_evalAffineInputZJet_eq_coeff_affineInput (J := 3) (by decide) 2 _ _ _).symm,
    (getD_evalAffineInputZJet_eq_coeff_affineInput (J := 3) (by decide) 2 _ _ _).symm⟩

-- Cleared monomial/equation jets and composite Stage-2 factor table.
example :
    let varJets : List (List ℤ) := [[2, 1, 0], [0, 3, 0], [2, -1, 0]]
    let eq : List (List ℕ) := [[], [0, 2], [1]]
    evalClearedMonomialJet 3 2 2 varJets [] = [4, 0, 0] ∧
      evalClearedMonomialJet 3 2 2 varJets [0, 2] = [4, 0, -1] ∧
      evalClearedMonomialJet 3 2 2 varJets [1] = [0, 6, 0] ∧
      evalClearedEquationJet 3 2 2 varJets eq = [8, 6, -1] ∧
      Cslib.Complexity.evalMonomialList eq (fun v => decide (v = 0 ∨ v = 2)) = false ∧
      evalEquationParityFactorJet 3 2 2 2 varJets eq = [[-64, 384], [-96, 1248], [16, 1088]] ∧
      ((evalEquationParityFactorJet 3 2 2 2 varJets eq).getD 0 []).sum =
        (2 ^ 2) ^ 3 * evalParityAmplifier 2 2 ∧
      Int.emod (evalParityAmplifier 2 2) 4 = 1 ∧
      jetL1Norm (evalEquationParityFactorJet 3 2 2 2 varJets eq) = 2896 ∧
      evalEquationParityFactorJet 1 1 1 0 [[1]] [[0]] = [[-1]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let rawCoeffs : List (List ℤ) := [[1, 1], [-3, 3], [3, -1]]
    let θ₀ : ℕ → Polynomial ℤ := fun v => Polynomial.ofCoeffList (rawCoeffs.getD v [])
    let eq : List (List ℕ) := [[], [0, 2], [1]]
    let P := Cslib.BitString.parityFactorCleared 2 (Polynomial.C ((2 : ℤ) ^ 2))
      (Cslib.BitString.clearedMonomialSumPoly 2 2 θ₀ (eq.map List.toFinset).toFinset)
    (Polynomial.taylor 1 (P.coeff 1)).coeff 1 = 1248 := by
  let rawCoeffs : List (List ℤ) := [[1, 1], [-3, 3], [3, -1]]
  let varJets := rawCoeffs.map (taylorShiftZJet 3 1)
  have heq : Cslib.Complexity.IsCanonicalEquation [[], [0, 2], [1]] :=
    ⟨by decide, fun m hm => by unfold Cslib.Complexity.IsCanonicalMonomial; decide +revert⟩
  have hdeg : ∀ mon ∈ ([[], [0, 2], [1]] : List (List ℕ)), mon.length ≤ 2 := by decide
  have hθ : ∀ mon ∈ ([[], [0, 2], [1]] : List (List ℕ)), ∀ v ∈ mon, ∀ i < 3,
      rowEntry varJets v i =
        (Polynomial.taylor 1 (Polynomial.ofCoeffList (rawCoeffs.getD v []))).coeff i := by
    intro mon hmon v hv i hi
    have hmap : varJets.getD v [] = taylorShiftZJet 3 1 (rawCoeffs.getD v []) := by decide +revert
    rw [rowEntry, hmap, getD_taylorShiftZJet_of_lt hi]
  exact (evalEquationParityFactorJet_entry_eq_taylor_parityFactorCleared
    (J := 3) (k := 2) (j := 1) (by decide) 2 1 1 2 heq hdeg hθ).symm.trans rfl

-- Compositional `fun_prop` synthesis (`encBits` and `encList encBool`) and unary-vs-binary guard.
example :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (ℤ × ℤ)) ×
          ((List Bool × List Bool) × (List (List (List ℤ)) × List (List ℕ))) =>
        let J := p.1.1.1.1 + 1; let ℓ := p.1.1.1.2 + 1; let k := p.1.1.2
        let varJets := evalAffineInputZJetTable J p.1.2.1 p.2.2.1 p.2.1.1 p.2.1.2
        evalEquationParityFactorJet J ℓ k p.1.2.2 varJets p.2.2.2)
      (encProd
        (encProd (encProd (encProd encUnary encUnary) encUnary) (encProd encIntBin encIntBin))
        (encProd (encProd encBits encBits)
          (encProd (encList (encList (encList encIntBin))) (encList (encList encNat)))))
      (encList (encList encIntBin)) := by fun_prop

example :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℤ × ℤ) ×
          ((List Bool × List Bool) × (List (List (List ℤ)) × List (List ℕ))) =>
        evalClearedEquationJet p.1.1 p.1.2 p.2.1.2
          (evalAffineInputZJetTable p.1.1 p.2.1.1 p.2.2.2.1 p.2.2.1.1 p.2.2.1.2) p.2.2.2.2)
      (encProd (encProd encUnary encUnary) (encProd (encProd encIntBin encIntBin)
        (encProd (encProd (encList encBool) (encList encBool))
          (encProd (encList (encList (encList encIntBin))) (encList (encList encNat))))))
      (encList encIntBin) := by fun_prop

example : True := by
  fail_if_success
    have : ComputableInPolyTime
        (fun p : ℕ × (ℤ × List ℤ) => taylorShiftZJet p.1 p.2.1 p.2.2)
        (encProd encNat (encProd encIntBin (encList encIntBin)))
        (encList encIntBin) := by fun_prop
  trivial

end MonomialJet

end CslibFrontierTests.SparsePolyCounter
