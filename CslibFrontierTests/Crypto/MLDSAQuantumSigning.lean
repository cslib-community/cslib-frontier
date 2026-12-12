/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.AdaptiveSigningSimulation
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofCoverage
import CslibFrontier.Crypto.Computational.MLDSA.SharedKeyGame
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMask
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Probability.PMF.Uniform
meta import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowPrediction
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowServices

/-!
# Quantum access and XOF wire-boundary tests for ML-DSA signing

Concrete bit-level checks for pure-mode formatting vs private nonce overlap, expansion-hit
filtering, terminal write replay, SHAKE128/SHAKE256 wire order, commitment-address collision with
mask seeds, query-cancellation invariance, independent SHAKE variants, and `MessagesFit` boundary.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204 Cslib.Quantum Cslib.Probability

-- FIPS 204 commitment address widths and little-endian byte/bit boundary.
example : [Level.mlDSA44, .mlDSA65, .mlDSA87].map Level.commitmentInputBits =
    [6656, 6656, 8704] := by decide

#guard Keccak.bytesToBitsLE [128, 1] ==
  List.ofFn (fun i : Fin 16 => decide (i.val = 7 ∨ i.val = 8))

-- Empty pure-mode formatting appends two zero bytes, matching the first private nonce when the
-- two 64-byte prefixes agree; changing any input breaks the equality.
private def keyRowMatches (tr r : FixedBytes 64) (ctx : List Byte) (m : List Bool)
    (j : ℕ) : Bool :=
  representativeInput tr.toList (formatMessage m ctx) ==
    Keccak.bytesToBitsLE (nonceInput r.toList j)

#guard keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 8) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 1
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [0] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [false] 0

-- Empty context and a 496-bit message give a 512-bit input colliding with `maskSeedInput`.
#guard (formatMessage (List.replicate 496 false) []).length == 512

example (key rnd : FixedBytes 32) :
    let m := formatMessage (List.replicate 496 false) []
    representativeInput (key.toList ++ rnd.toList) m = maskSeedInput key.toList rnd m := rfl

-- ML-DSA-44 reads four secret and four error polynomials (indices 0..7); index 8 is excluded.
private def expansionHit := hitsExpansionInput .mlDSA44 (fun _ => 1) (fun _ => 2)

#guard expansionHit (some (keySeedInput .mlDSA44 (fun _ => 1)))
#guard !expansionHit (some (keySeedInput .mlDSA65 (fun _ => 1)))
#guard expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 7)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 8)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 1) 7)))
#guard !expansionHit none

-- Replaying terminal writes at the same address overwrites only the digest prefix.
private def testWrite (d : Byte) (reply : Option (List Byte)) : TerminalSigningWrite .mlDSA44 :=
  ⟨⟨[], []⟩, fun _ _ => 0, [true], fun _ => d, reply⟩

private def replayed := TerminalSigningWrite.replay Xofs.shake [testWrite 13 (some [1]),
  testWrite 7 none]

#guard replayed.h256.read [true] 33 ==
  List.replicate 32 7 ++ (Xofs.shake.h256.read [true] 33).drop 32
#guard replayed.h256.read [false] 33 == Xofs.shake.h256.read [false] 33
#guard replayed.h128.read [true] 33 == Xofs.shake.h128.read [true] 33

-- First bytes of SHAKE128 and SHAKE256 on the empty string in wire order.
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 false [] (by decide))) ==
  [true, true, true, true, true, true, true, false]
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 true [] (by decide))) ==
  [false, true, true, false, false, false, true, false]

private theorem unquery {a b m : ℕ} (H : BitString a → BitString b)
    (st : DeviceState m Unit Unit) : (st.instruction H .query).instruction H .query = st := by
  let codes : OracleCircuit := [.query]
  let U := (OracleCircuit.toCircuit m H codes).matrix
  have cancel : U * U = 1 := by
    apply Subtype.ext
    ext i j
    have h := congrArg (fun ψ : Qubits m => ψ.ofLp i)
      (OracleCircuit.eval_toCircuit_replicate_query_pairs H 1 (ket j))
    change ((OracleCircuit.toCircuit m H (codes ++ codes)).eval (ket j)).ofLp i = _ at h
    simpa [Circuit.eval, OracleCircuit.toCircuit_append, Circuit.matrix_append, U, ket_apply,
      Matrix.one_apply, Matrix.mulVec, dotProduct, eq_comm] using h
  rw [DeviceState.instruction_eq_evolve, DeviceState.instruction_eq_evolve]
  change (st.evolve U).evolve U = st
  rw [← DeviceState.evolve_mul, cancel, DeviceState.evolve_one]

open QuantumSigningForger in
example (C : QuantumSigningForger) (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (st : C.State) :
    ((C.commands H s sk (.inl .query) st).bind fun p =>
      (C.commands H s sk (.inr q) p.2).bind fun r =>
        (C.commands H s sk (.inl .query) r.2).map (fun u => (r.1, u.2))) =
      (H.signingOracle s sk q st.2).map (fun r => (r.1, st.1, r.2)) := by
  simp [commands, statefulSigningCommands, deviceCommand, OracleComp.sumHandler,
    deviceHandler_query, Function.comp_def, unquery, PMF.map]

-- On the empty input, SHAKE128 and SHAKE256 draw independent uniform bytes.
example (base : Xofs) : ((base.uniformPrefixes 0 1).map fun H =>
    (H.h128.byteAt [] 0, H.h256.byteAt [] 0)) = PMF.uniformOfFintype (Byte × Byte) := by
  let empty := Xofs.rawWord (a := 0) [] (by decide)
  have unique (w : Xofs.RawWord 0) : w = empty := by
    obtain ⟨⟨n, hn⟩, bits⟩ := w
    obtain rfl : n = 0 := by lia
    have eq : bits = BitString.ofList 0 [] := Subsingleton.elim _ _
    cases eq
    rfl
  let e : Xofs.PrefixTable 0 1 ≃ Byte := {
    toFun := fun t => t (empty, 0)
    invFun := fun b _ => b
    left_inv := by
      intro t
      funext ⟨w, i⟩
      rw [unique w, Subsingleton.elim i 0]
    right_inv := fun _ => rfl }
  have eq := PMF.uniformOfFintype_map_equiv ((Equiv.prodCongr e e).trans (Equiv.prodComm _ _))
  rw [Xofs.uniformPrefixes_eq_independentTables, PMF.uniformOfFintype_bind_map, PMF.map_comp]
  refine Eq.trans ?_ eq
  congr 1
  funext ⟨t₂, t₁⟩
  simp [Xofs.byteAt_installPrefixTable, e, empty]

-- Tight `MessagesFit` boundary: 3-bit query fits at bound 3 and fails at bound 2.
private def switchMessage : QuantumSigningForger where
  addressBits := 2
  responseBytes := 1
  workQubits := 0
  program _ := .liftBind (.inr (.inr ⟨[], [true, false, true]⟩)) fun reply =>
    .pure ⟨[], [false], reply.getD []⟩

example : switchMessage.MessagesFit 3 ∧ ¬ switchMessage.MessagesFit 2 := by
  refine ⟨fun pk => ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨le_rfl, fun _ => OracleComp.QueriesSatisfy.pure _⟩, fun f hf => ?_⟩,
    fun fit => (by decide : ¬ 3 ≤ 2) (OracleComp.QueriesSatisfy.liftBind_iff.mp (fit []).1).1⟩
  simp only [switchMessage, OracleComp.support, OracleComp.supportWith, Set.mem_iUnion,
    Set.mem_univ, Set.mem_singleton_iff, exists_prop, true_and] at hf
  obtain ⟨_, rfl⟩ := hf
  exact (by decide : 1 ≤ 3)

-- Above-threshold signing-call budgets (`n = 2 ^ 512 + 1` and `n = 2 ^ 256 + 1`) apply directly
-- without any `n ≤ 2 ^ _` guard on `PrivateMaskExpansion` or `AdaptiveSigningSimulation`.
private def pureQuantumForger : QuantumSigningForger where
  addressBits := 0
  responseBytes := 1
  workQubits := 0
  program _ := .pure ⟨[], [], []⟩

example (base : Xofs) :
    let n : ℕ := 2 ^ 512 + 1
    (Game.succProbability (pureQuantumForger.privateMaskSeedGame .mlDSA44 base 528 640) : ℝ) ≤
      (√(Game.succProbability (pureQuantumForger.freshExpansionGame .mlDSA44 base 528 640) : ℝ) +
        2 * (0 : ℕ) * √((n : ℝ) / 2 ^ 512)) ^ 2 + 2 * (n : ℝ) / 2 ^ 512 +
        ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513 :=
  pureQuantumForger.privateMaskSeedGame_le_freshExpansionGame .mlDSA44 base le_rfl (by decide)
    (fun _ => OracleComp.IsCostBounded.pure _ _) (fun _ => OracleComp.IsCostBounded.pure _ _)

example (base : Xofs) :
    let n : ℕ := 2 ^ 256 + 1
    let R := base.uniformPrefixes 6656 894
    let trial := R.bind (pureQuantumForger.matrixTrial .mlDSA44)
    let expansion : ℝ :=
      (√(Game.succProbability (pureQuantumForger.freshExpansionGame .mlDSA44 base 6656 894) : ℝ) +
        2 * (0 : ℕ) * √((n : ℝ) / 2 ^ 512)) ^ 2 + 2 * (n : ℝ) / 2 ^ 512 +
        ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513
    let seedLoss : ℝ :=
      2 * (0 : ℕ) * √(2 * (n : ℝ) / 2 ^ 256) * (√(2 / 2 ^ 256) + (0 : ℕ) * (2 / 2 ^ 128))
    (Game.succProbability (pureQuantumForger.randomPrefixGame .mlDSA44 base 6656 894) : ℝ) ≤
      (√(expansion + (n : ℝ) / 2 ^ 256) + seedLoss) ^ 2 + ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 257 +
      Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
      Game.succProbability ((PMF.uniformOfFintype (PublicMatrix .mlDSA44)).bind fun A =>
        (R.bind fun H => pureQuantumForger.matrixSolver .mlDSA44 H A).map fun v =>
          decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A)
            (max (2 * (Level.mlDSA44.params.γ₁ - Level.mlDSA44.params.β))
              (4 * Level.mlDSA44.params.γ₂ + 2)) v)) :=
  pureQuantumForger.randomPrefixGame_forgery_le_freshExpansionGame .mlDSA44 base (by decide) le_rfl
    (fun _ => OracleComp.IsCostBounded.pure _ _) (fun _ => OracleComp.IsCostBounded.pure _ _)

example (base : Xofs) :
    let n : ℕ := 2 ^ 256 + 1
    let R := base.uniformPrefixes 6656 894
    let trial := R.bind (pureQuantumForger.matrixTrial .mlDSA44)
    let publicGame := R.bind fun H => H.fullPairExperiment .mlDSA44 fun rho pair =>
      (pureQuantumForger.publicPairSigning .mlDSA44 H rho pair).map (·.trial.newDigestWin)
    let fresh := (Game.succProbability publicGame : ℝ) +
      QuantumSigningForger.adaptiveSigningLoss .mlDSA44 base 6656 894 n 0
    let expansion := (√fresh + 2 * (0 : ℕ) * √((n : ℝ) / 2 ^ 512)) ^ 2 + 2 * (n : ℝ) / 2 ^ 512 +
      ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 513
    let seedLoss : ℝ :=
      2 * (0 : ℕ) * √(2 * (n : ℝ) / 2 ^ 256) * (√(2 / 2 ^ 256) + (0 : ℕ) * (2 / 2 ^ 128))
    (Game.succProbability (pureQuantumForger.randomPrefixGame .mlDSA44 base 6656 894) : ℝ) ≤
      (√(expansion + (n : ℝ) / 2 ^ 256) + seedLoss) ^ 2 + ((n * (n - 1) : ℕ) : ℝ) / 2 ^ 257 +
      Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
      Game.succProbability ((PMF.uniformOfFintype (PublicMatrix .mlDSA44)).bind fun A =>
        (R.bind fun H => pureQuantumForger.matrixSolver .mlDSA44 H A).map fun v =>
          decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A)
            (max (2 * (Level.mlDSA44.params.γ₁ - Level.mlDSA44.params.β))
              (4 * Level.mlDSA44.params.γ₂ + 2)) v)) :=
  pureQuantumForger.randomPrefixGame_forgery_le_publicPairSigning .mlDSA44 base
    (n := 2 ^ 256 + 1) (qH := 0) (by decide) le_rfl
    (fun _ => OracleComp.IsCostBounded.pure _ _) (fun _ => OracleComp.IsCostBounded.pure _ _)
