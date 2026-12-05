/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances.Concrete

/-!
# Concrete instantiation checks for Yao's protocol instances

Non-vacuous finite-parameter instantiations of `0`-error garbler security and the explicit
row-collision refutation against degenerate constant-PRF point-and-permute garbling in
`CslibFrontier/Crypto/Protocols/MPC/Yao/Instances/Concrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteMpcYaoInstances

open Cslib.Crypto
open Cslib.Crypto.YaoConcrete
open Cslib.Probability
open scoped NNReal

theorem yao_garbler_zero_error :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        (fun _ _ => []))).realGame (fun _ => PMF.pure (constZeroParams _)) {0} Z n)
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        (fun _ _ => []))).idealGame (fun _ => PMF.pure (constZeroParams _)) {0}
        (Protocols.MPC.Yao.oneSidedGarblerSim _) Z n)
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  indistinguishableWithin_oneSidedYao_garbler rfl
    (Garbling.PointPermute.scheme_isValid _).correct (fun _ => pure (constZeroParams _))

theorem yao_constZeroPRF_refutes :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).realGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} Z k)
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).idealGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
          (Protocols.MPC.Yao.oneSidedEvaluatorSim _ Garbling.phiTopo
            (Garbling.PointPermute.simWord (fun _ _ => []))) Z k)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_oneSidedYao_constZeroPRF (n := 1) (r := ()) (le_refl 1) trivial
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteMpcYaoInstances
