/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.HQC.DQCSD
public import CslibFrontier.Crypto.Computational.HQC.INDCPA
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete `(t, ε)` `Game.IndistinguishableWithin` Security Steps for HQC-PKE and DQCSD

This module packages the finite two-hop HQC-PKE IND-CPA step bound (`HQC.indCpaAdvantage_le`) and
native quantum DQCSD hardness interfaces (`HQC.NativeQuantumTwoDQCSDPWithin`,
`HQC.NativeQuantumThreeDQCSDPTWithin`) into `Game.IndistinguishableWithin` building blocks:

1. **Canonical HQC encodings (`enc_structure`):**
   `encPKEPublicKey` and `encPKECiphertext` declare bit-string encodings for expanded HQC-PKE public
   keys and ciphertexts via `enc_structure`, together with their exact word-length identities
   (`length_encPKEPublicKey_eq`, `length_encPKECiphertext_eq`).
2. **Step helpers for HQC-PKE IND-CPA reduction composition:**
   `indCpa_indistinguishableWithin_of_reduction_le` and parity-resolved
   `indCpa_indistinguishableWithin_of_parity_of_reduction_le`. These are conditional algebraic step
   lemmas taking `Game.IndistinguishableWithin` assumptions over the constructed reductions
   `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher` (mirroring
   `CslibFrontier/Crypto/Computational/HQC/INDCPA.lean`, they do not assert standalone DQCSD
   security or circuit/resource certificates for the reductions; any resource predicate used with
   them in computational instantiations must satisfy `#5285` description-size soundness).
3. **Native quantum DQCSD algebra and HQC v5.1 fixed parameter sets:**
   monotonicity/refinement combinators (`NativeQuantumTwoDQCSDPWithin.mono`, `.of_within`,
   `NativeQuantumThreeDQCSDPTWithin.mono`, `.of_within`) and constant parameter constructors
   (`hqc128DQCSDParams`, `hqc192DQCSDParams`, `hqc256DQCSDParams`).
4. **Non-vacuity refutation:** `not_hqcIndCpa_indistinguishableWithin_lt_half` witnesses
   `indCpaAdvantage = 1 / 2` on zero-noise `leakyHQCParams`, refuting every bound `< 1 / 2`.

## Main definitions

* `Cslib.Crypto.HQC.encPKEPublicKey`, `Cslib.Crypto.HQC.encPKECiphertext`: canonical bit-string
  encodings of expanded HQC public keys and ciphertexts.
* `Cslib.Crypto.HQC.hqcIndCpaGame`, `Cslib.Crypto.HQC.hqcTwoRealGame`,
  `Cslib.Crypto.HQC.hqcTwoUniformGame`, `Cslib.Crypto.HQC.hqcThreeRealGame`,
  `Cslib.Crypto.HQC.hqcThreeUniformGame`: parameterized game families for
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.HQC.hqc128DQCSDParams`, `Cslib.Crypto.HQC.hqc192DQCSDParams`,
  `Cslib.Crypto.HQC.hqc256DQCSDParams`: HQC v5.1 fixed 2-DQCSD-P concrete parameter sets.

## Main results

* `Cslib.Crypto.HQC.length_encPKEPublicKey_eq`, `Cslib.Crypto.HQC.length_encPKECiphertext_eq`:
  exact encoded word lengths for HQC public keys and ciphertexts.
* `Cslib.Crypto.HQC.indCpa_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.HQC.indCpa_indistinguishableWithin_of_parity_of_reduction_le`: step helpers
  composing reduction-level `Game.IndistinguishableWithin` hypotheses into HQC-PKE IND-CPA.
* `Cslib.Crypto.HQC.NativeQuantumTwoDQCSDPWithin.mono`,
  `Cslib.Crypto.HQC.NativeQuantumTwoDQCSDPWithin.of_within`,
  `Cslib.Crypto.HQC.NativeQuantumThreeDQCSDPTWithin.mono`,
  `Cslib.Crypto.HQC.NativeQuantumThreeDQCSDPTWithin.of_within`: concrete budget monotonicity and
  resource refinement for native quantum DQCSD.
* `Cslib.Crypto.HQC.not_hqcIndCpa_indistinguishableWithin_lt_half`: concrete non-vacuity
  refutation of HQC-PKE IND-CPA below `1 / 2`.
-/

public section

namespace Cslib.Crypto.HQC

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM Quantum
open scoped NNReal

/-! ### Canonical HQC encodings -/

/-- Canonical bit-string encoding of an expanded HQC public key `(h, s)`. -/
enc_structure encPKEPublicKey (P : PKEParams) : PKEPublicKey P where
  h : (encBitString P.n),
  s : (encBitString P.n)

/-- Canonical bit-string encoding of an expanded HQC ciphertext `(u, v)`. -/
enc_structure encPKECiphertext (P : PKEParams) : PKECiphertext P where
  u : (encBitString P.n),
  v : (encBitString P.codeLen)

/-- Exact length of an encoded HQC public key `(h, s)`. -/
theorem length_encPKEPublicKey_eq (P : PKEParams) (pk : PKEPublicKey P) :
    (encPKEPublicKey P pk).length = 3 * P.n + 1 := by
  simp only [encPKEPublicKey_apply, encProd_apply, List.length_append, length_delimit,
    encBitString_apply, List.length_ofFn]
  omega

/-- Exact length of an encoded HQC ciphertext `(u, v)`. -/
theorem length_encPKECiphertext_eq (P : PKEParams) (ct : PKECiphertext P) :
    (encPKECiphertext P ct).length = 2 * P.n + 1 + P.codeLen := by
  simp only [encPKECiphertext_apply, encProd_apply, List.length_append, length_delimit,
    encBitString_apply, List.length_ofFn]



/-! ### Concrete HQC-PKE IND-CPA Composition (`Game.IndistinguishableWithin`) -/

section INDCPAConcrete

/-- Parameterized ideal HQC-PKE IND-CPA game family indexed by adversary `A` and security
parameter `n`. -/
@[expose] noncomputable def hqcIndCpaGame {Adv : Type*}
    (P : ℕ → PKEParams)
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (A : Adv) (n : ℕ) : Game :=
  ProbComp.eval (indCpaGame (P n) (encode n) (extract n A))

/-- Parameterized 2-DQCSD-P real game family extracted from `twoRealGame`. -/
@[expose] noncomputable def hqcTwoRealGame {Adv : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (A : Adv) (n : ℕ) : Game :=
  twoRealGame (P n) (encode n) (extract n A)

/-- Parameterized 2-DQCSD-P comparison game family extracted from `twoUniformGame`. -/
@[expose] noncomputable def hqcTwoUniformGame {Adv : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (A : Adv) (n : ℕ) : Game :=
  twoUniformGame (P n) (encode n) (extract n A)

/-- Parameterized 3-DQCSD-PT real game family extracted from `threeRealGame`. -/
@[expose] noncomputable def hqcThreeRealGame {Adv : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (A : Adv) (n : ℕ) : Game :=
  threeRealGame (P n) (encode n) (extract n A)

/-- Parameterized 3-DQCSD-PT comparison game family extracted from `threeUniformGame`. -/
@[expose] noncomputable def hqcThreeUniformGame {Adv : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (A : Adv) (n : ℕ) : Game :=
  threeUniformGame (P n) (encode n) (extract n A)

/-- Helper step for HQC-PKE IND-CPA composition: combines `Game.IndistinguishableWithin` bounds
`ε₂` (under `Within₂`) and `ε₃` (under `Within₃`) assuming those bounds hold on the constructed
reductions `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher` inside `hqcTwo*`/`hqcThree*`.
Circuit/resource certificates bridging these reductions to standalone DQCSD hardness remain separate
from this algebraic step lemma (`CslibFrontier/Crypto/Computational/HQC/INDCPA.lean`); any
computational resource predicate used here must bound machine/circuit description size (#5285). -/
theorem indCpa_indistinguishableWithin_of_reduction_le {Adv EnvRes Res₂ Res₃ : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (hweight : ∀ n, (P n).omegaE = (P n).omegaR)
    {WithinEnv : ℕ → EnvRes → Adv → Prop}
    {Within₂ : ℕ → Res₂ → Adv → Prop} {Within₃ : ℕ → Res₃ → Adv → Prop}
    (map₂ : ℕ → EnvRes → Res₂) (map₃ : ℕ → EnvRes → Res₃)
    {ε₂ : ℕ → Res₂ → ℝ≥0} {ε₃ : ℕ → Res₃ → ℝ≥0}
    (h₂ : Game.IndistinguishableWithin (hqcTwoRealGame P encode extract)
      (hqcTwoUniformGame P encode extract) Within₂ ε₂)
    (h₃ : Game.IndistinguishableWithin (hqcThreeRealGame P encode extract)
      (hqcThreeUniformGame P encode extract) Within₃ ε₃)
    (hMap₂ : ∀ n r A, WithinEnv n r A → Within₂ n (map₂ n r) A)
    (hMap₃ : ∀ n r A, WithinEnv n r A → Within₃ n (map₃ n r) A) :
    Game.IndistinguishableWithin (hqcIndCpaGame P encode extract)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinEnv
      (fun n r => ε₂ n (map₂ n r) + ε₃ n (map₃ n r)) := by
  intro n r A hA
  have hle := indCpaAdvantage_le (P n) (encode n) (extract n A) (hweight n)
  have h2a := h₂ n (map₂ n r) A (hMap₂ n r A hA)
  have h3a := h₃ n (map₃ n r) A (hMap₃ n r A hA)
  exact hle.trans (add_le_add h2a h3a)

/-- Step lemma for parity-resolved HQC-PKE IND-CPA composition: decomposes `mixedTwoRealLaw`/
`mixedTwoUniformLaw` and `mixedThreeRealLaw`/`mixedThreeUniformLaw` over the fair parity bit
`b₁ : Bool`, averaging concrete branchwise `Game.IndistinguishableWithin` bounds `ε₂ b₁` and
`ε₃ b₁` assumed on the constructed reductions `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher`
(circuit/resource certificates for those reductions remain separate; computational resource
predicates used here must bound description size as in #5285). -/
theorem indCpa_indistinguishableWithin_of_parity_of_reduction_le
    {Adv EnvRes Res₂ Res₃ : Type*}
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n]
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (extract : ∀ n, Adv → TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
      (PKECiphertext (P n)) Bool (List Bool))
    (hweight : ∀ n, (P n).omegaE = (P n).omegaR)
    {WithinEnv : ℕ → EnvRes → Adv → Prop}
    {Within₂ : Bool → ℕ → Res₂ → Adv → Prop} {Within₃ : Bool → ℕ → Res₃ → Adv → Prop}
    (map₂ : Bool → ℕ → EnvRes → Res₂) (map₃ : Bool → ℕ → EnvRes → Res₃)
    {ε₂ : Bool → ℕ → Res₂ → ℝ≥0} {ε₃ : Bool → ℕ → Res₃ → ℝ≥0}
    (h₂ : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun A n => (realSyndromeLaw (P n).n (P n).omega (P n).omega_le_n b₁).bind
        (twoDQCSDDistinguisher (P n) (encode n) (extract n A)))
      (fun A n => (uniformSyndromeLaw (P n).n (P n).omega b₁).bind
        (twoDQCSDDistinguisher (P n) (encode n) (extract n A)))
      (Within₂ b₁) (ε₂ b₁))
    (h₃ : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun A n => (realTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
          (Nat.sub_le _ _) (P n).omegaR_le_n b₁ (syndromeParity (P n).omega b₁)).bind
        (threeDQCSDDistinguisher (P n) (encode n) (extract n A)))
      (fun A n => (uniformTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
          b₁ (syndromeParity (P n).omega b₁)).bind
        (threeDQCSDDistinguisher (P n) (encode n) (extract n A)))
      (Within₃ b₁) (ε₃ b₁))
    (hMap₂ : ∀ b₁ n r A, WithinEnv n r A → Within₂ b₁ n (map₂ b₁ n r) A)
    (hMap₃ : ∀ b₁ n r A, WithinEnv n r A → Within₃ b₁ n (map₃ b₁ n r) A) :
    Game.IndistinguishableWithin (hqcIndCpaGame P encode extract)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinEnv
      (fun n r =>
        ((1 : ℝ≥0) / 2 * ε₂ false n (map₂ false n r) +
          (1 : ℝ≥0) / 2 * ε₂ true n (map₂ true n r)) +
        ((1 : ℝ≥0) / 2 * ε₃ false n (map₃ false n r) +
          (1 : ℝ≥0) / 2 * ε₃ true n (map₃ true n r))) := by
  have hmix {α : Type} (f g : Bool → PMF α) (D : α → Game) {a b : ℝ≥0}
      (ha : Game.advantage ((f false).bind D) ((g false).bind D) ≤ a)
      (hb : Game.advantage ((f true).bind D) ((g true).bind D) ≤ b) :
      Game.advantage ((PMF.uniformOfFintype Bool).bind fun b₁ => (f b₁).bind D)
        ((PMF.uniformOfFintype Bool).bind fun b₁ => (g b₁).bind D) ≤
        ((1 : ℝ≥0) / 2) * a + ((1 : ℝ≥0) / 2) * b := by
    have htsum := Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype Bool)
      (fun b₁ => (f b₁).bind D) (fun b₁ => (g b₁).bind D)
    rw [tsum_bool] at htsum
    have hcoe : (Game.advantage ((PMF.uniformOfFintype Bool).bind fun b₁ => (f b₁).bind D)
        ((PMF.uniformOfFintype Bool).bind fun b₁ => (g b₁).bind D) : ENNReal) ≤
        (((1 : ℝ≥0) / 2 * Game.advantage ((f false).bind D) ((g false).bind D) +
          (1 : ℝ≥0) / 2 * Game.advantage ((f true).bind D) ((g true).bind D) : ℝ≥0) :
          ENNReal) := by
      refine htsum.trans_eq ?_
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.coe_add,
        ENNReal.coe_mul, one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
        ENNReal.coe_ofNat]
    exact (ENNReal.coe_le_coe.mp hcoe).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha zero_le) (mul_le_mul_of_nonneg_left hb zero_le))
  refine indCpa_indistinguishableWithin_of_reduction_le P encode extract hweight
    (fun n r => (map₂ false n r, map₂ true n r))
    (fun n r => (map₃ false n r, map₃ true n r))
    (Within₂ := fun n p A => Within₂ false n p.1 A ∧ Within₂ true n p.2 A)
    (Within₃ := fun n p A => Within₃ false n p.1 A ∧ Within₃ true n p.2 A)
    (ε₂ := fun n p => (1 : ℝ≥0) / 2 * ε₂ false n p.1 + (1 : ℝ≥0) / 2 * ε₂ true n p.2)
    (ε₃ := fun n p => (1 : ℝ≥0) / 2 * ε₃ false n p.1 + (1 : ℝ≥0) / 2 * ε₃ true n p.2)
    ?_ ?_ (fun n r A hA => ⟨hMap₂ false n r A hA, hMap₂ true n r A hA⟩)
    (fun n r A hA => ⟨hMap₃ false n r A hA, hMap₃ true n r A hA⟩)
  · intro n p A ⟨hf, ht⟩
    simp only [hqcTwoRealGame, hqcTwoUniformGame, twoRealGame, twoUniformGame,
      mixedTwoRealLaw, mixedTwoUniformLaw, PMF.bind_bind]
    exact hmix _ _ _ (h₂ false n p.1 A hf) (h₂ true n p.2 A ht)
  · intro n p A ⟨hf, ht⟩
    simp only [hqcThreeRealGame, hqcThreeUniformGame, threeRealGame, threeUniformGame,
      mixedThreeRealLaw, mixedThreeUniformLaw, PMF.bind_bind]
    exact hmix _ _ _ (h₃ false n p.1 A hf) (h₃ true n p.2 A ht)

end INDCPAConcrete

/-! ### Native Quantum DQCSD Concrete Combinators & HQC v5.1 Parameter Sets -/

section NativeDQCSD

private theorem indistinguishableWithin_of_resources {X Y : ℕ → PMF (List Bool)} {L : ℕ → ℕ}
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantum.IndistinguishableWithin X Y L ε)
    (mapRes : ℕ → OracleCircuit.Resources → OracleCircuit.Resources)
    (hq : ∀ n r, r.qubits ≤ (mapRes n r).qubits)
    (hg : ∀ n r, r.gates ≤ (mapRes n r).gates)
    (hqu : ∀ n r, r.queries ≤ (mapRes n r).queries)
    (hd : ∀ n r, r.descriptionBits ≤ (mapRes n r).descriptionBits) :
    NativeQuantum.IndistinguishableWithin X Y L (fun n r => ε n (mapRes n r)) := by
  refine Game.IndistinguishableWithin.of_within h mapRes fun n r family hw =>
    ⟨hw.1, hw.2.1, fun ℓ hℓ => ?_⟩
  have hwℓ := hw.2.2 ℓ hℓ
  exact ⟨hwℓ.1.trans (hq n r), hwℓ.2.1.trans (hg n r),
    hwℓ.2.2.1.trans (hqu n r), hwℓ.2.2.2.trans (hd n r)⟩

/-- Monotonicity of concrete native quantum 2-DQCSD-P security in the advantage budget `ε`. -/
theorem NativeQuantumTwoDQCSDPWithin.mono {params : DQCSDParameters} {publicParity : ℕ → Bool}
    {ε₁ ε₂ : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantumTwoDQCSDPWithin params publicParity ε₁)
    (hle : ∀ n r, ε₁ n r ≤ ε₂ n r) :
    NativeQuantumTwoDQCSDPWithin params publicParity ε₂ :=
  (nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity ε₂).mpr
    (Game.IndistinguishableWithin.mono
      ((nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity ε₁).mp h)
      hle)

/-- Contravariant budget transformation for concrete native quantum 2-DQCSD-P security. -/
theorem NativeQuantumTwoDQCSDPWithin.of_within {params : DQCSDParameters}
    {publicParity : ℕ → Bool} {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantumTwoDQCSDPWithin params publicParity ε)
    (mapRes : ℕ → OracleCircuit.Resources → OracleCircuit.Resources)
    (hq : ∀ n r, r.qubits ≤ (mapRes n r).qubits)
    (hg : ∀ n r, r.gates ≤ (mapRes n r).gates)
    (hqu : ∀ n r, r.queries ≤ (mapRes n r).queries)
    (hd : ∀ n r, r.descriptionBits ≤ (mapRes n r).descriptionBits) :
    NativeQuantumTwoDQCSDPWithin params publicParity (fun n r => ε n (mapRes n r)) :=
  (nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity _).mpr
    (indistinguishableWithin_of_resources
      ((nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity ε).mp h)
      mapRes hq hg hqu hd)

/-- Monotonicity of concrete native quantum 3-DQCSD-PT security in the advantage budget `ε`. -/
theorem NativeQuantumThreeDQCSDPTWithin.mono {params : DQCSDTruncatedParameters}
    {firstParity secondParity : ℕ → Bool} {ε₁ ε₂ : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantumThreeDQCSDPTWithin params firstParity secondParity ε₁)
    (hle : ∀ n r, ε₁ n r ≤ ε₂ n r) :
    NativeQuantumThreeDQCSDPTWithin params firstParity secondParity ε₂ :=
  (nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
    params firstParity secondParity ε₂).mpr
    (Game.IndistinguishableWithin.mono
      ((nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
        params firstParity secondParity ε₁).mp h)
      hle)

/-- Contravariant budget transformation for concrete native quantum 3-DQCSD-PT security. -/
theorem NativeQuantumThreeDQCSDPTWithin.of_within {params : DQCSDTruncatedParameters}
    {firstParity secondParity : ℕ → Bool} {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantumThreeDQCSDPTWithin params firstParity secondParity ε)
    (mapRes : ℕ → OracleCircuit.Resources → OracleCircuit.Resources)
    (hq : ∀ n r, r.qubits ≤ (mapRes n r).qubits)
    (hg : ∀ n r, r.gates ≤ (mapRes n r).gates)
    (hqu : ∀ n r, r.queries ≤ (mapRes n r).queries)
    (hd : ∀ n r, r.descriptionBits ≤ (mapRes n r).descriptionBits) :
    NativeQuantumThreeDQCSDPTWithin params firstParity secondParity
      (fun n r => ε n (mapRes n r)) :=
  (nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
    params firstParity secondParity _).mpr
    (indistinguishableWithin_of_resources
      ((nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
        params firstParity secondParity ε).mp h)
      mapRes hq hg hqu hd)

/-- HQC-128 fixed 2-DQCSD-P parameter set (`n = 17669, ω = 67`) from [HQC2026], Tables 8 & 17. -/
@[expose] def hqc128DQCSDParams : DQCSDParameters where
  blockLength := fun _ => 17669
  weight := fun _ => 67
  blockLength_pos := fun _ => by decide
  weight_pos := fun _ => by decide
  weight_le := fun _ => by decide

/-- HQC-192 fixed 2-DQCSD-P parameter set (`n = 35851, ω = 101`) from [HQC2026], Tables 8 & 17. -/
@[expose] def hqc192DQCSDParams : DQCSDParameters where
  blockLength := fun _ => 35851
  weight := fun _ => 101
  blockLength_pos := fun _ => by decide
  weight_pos := fun _ => by decide
  weight_le := fun _ => by decide

/-- HQC-256 fixed 2-DQCSD-P parameter set (`n = 57637, ω = 132`) from [HQC2026], Tables 8 & 17. -/
@[expose] def hqc256DQCSDParams : DQCSDParameters where
  blockLength := fun _ => 57637
  weight := fun _ => 132
  blockLength_pos := fun _ => by decide
  weight_pos := fun _ => by decide
  weight_le := fun _ => by decide

end NativeDQCSD

/-! ### Non-vacuity Refutation for HQC-PKE IND-CPA -/

section NonVacuity

/-- Zero-noise 1-bit HQC parameter set for non-vacuity separation. -/
@[expose] def leakyHQCParams : PKEParams where
  n := 1
  k := 1
  ell := 0
  omega := 0
  omegaR := 0
  omegaE := 0
  delta := 0
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

local instance : NeZero leakyHQCParams.n := ⟨by decide⟩
local instance : NeZero leakyHQCParams.k := ⟨by decide⟩
local instance : NeZero leakyHQCParams.codeLen := ⟨by decide⟩

/-- Identity message encoder for `leakyHQCParams`. -/
@[expose] def leakyHQCEncode (m : PKEMessage leakyHQCParams) : Codeword leakyHQCParams := m

private def leakyHQCAdversary :
    TwoStage (PKEPublicKey leakyHQCParams) (MessagePair (PKEMessage leakyHQCParams))
      (PKECiphertext leakyHQCParams) Bool (List Bool) where
  choose _ := pure (⟨fun _ => false, fun _ => true⟩, [])
  guess _ ct := pure (ct.v 0)

private theorem pkeEncrypt_leakyHQC (pk : PKEPublicKey leakyHQCParams)
    (msg : PKEMessage leakyHQCParams) (coins : PKECoins leakyHQCParams) :
    coins ∈ (ProbComp.eval (pkeSampleCoins leakyHQCParams)).support →
      (pkeEncrypt leakyHQCParams leakyHQCEncode pk msg coins).v 0 = msg 0 := by
  intro hsupp
  have hw := pkeSampleCoins_support leakyHQCParams hsupp
  have hr2 : coins.r2 = 0 :=
    hammingNorm_eq_zero.mp (BitString.weight_eq_hammingNorm coins.r2 ▸ hw.1)
  have he : coins.e = 0 :=
    hammingNorm_eq_zero.mp (BitString.weight_eq_hammingNorm coins.e ▸ hw.2.1)
  simp only [pkeEncrypt, hr2, he, leakyHQCEncode, Matrix.mulVec_zero, add_zero]
  change msg 0 + truncate leakyHQCParams 0 0 = msg 0
  simp [truncate]

private theorem eval_indCpaGame_leakyHQC :
    ProbComp.eval (indCpaGame leakyHQCParams leakyHQCEncode leakyHQCAdversary) = PMF.pure true := by
  simp only [indCpaGame, leakyHQCAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]
  refine (congrArg (ProbComp.eval (pkeKeyGen leakyHQCParams)).bind
    (funext fun ⟨pk, _⟩ => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.uniformOfFintype Bool).bind (funext fun bit => ?_)).trans
    (PMF.bind_const _ _)
  apply Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support
  intro coins hcoins
  dsimp only
  have hv := pkeEncrypt_leakyHQC pk (MessagePair.select ⟨fun _ => false, fun _ => true⟩ bit)
    coins hcoins
  rw [hv]
  cases bit <;> rfl

/-- Non-vacuity witness for HQC-PKE IND-CPA: on zero-noise `leakyHQCParams`, `leakyHQCAdversary`
achieves exact `indCpaAdvantage = 1 / 2`, refuting every `Game.IndistinguishableWithin` bound
`ε < 1 / 2`. -/
theorem not_hqcIndCpa_indistinguishableWithin_lt_half {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (hqcIndCpaGame (fun _ => leakyHQCParams) (fun _ => leakyHQCEncode)
        (fun _ A => A))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle : Game.advantage
      (hqcIndCpaGame (fun _ => leakyHQCParams) (fun _ => leakyHQCEncode)
        (fun _ A => A) leakyHQCAdversary 0)
      (PMF.uniformOfFintype Bool) ≤ ε :=
    h 0 () leakyHQCAdversary trivial
  rw [hqcIndCpaGame, eval_indCpaGame_leakyHQC] at hle
  have hr := NNReal.coe_le_coe.mpr hle
  have hpure : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.coe_succProbability]
  have hunif : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.coe_succProbability, PMF.uniformOfFintype_apply]
  rw [Game.coe_advantage, hpure, hunif] at hr
  have hhalf : (1 / 2 : ℝ) ≤ ε := by
    simpa only [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] using hr
  exact not_lt_of_ge hhalf (by exact_mod_cast hε)

end NonVacuity

end Cslib.Crypto.HQC
