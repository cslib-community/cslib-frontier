/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.HQC.DQCSD
public import CslibFrontier.Crypto.Computational.HQC.INDCPA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete `(t, ε)` `Game.IndistinguishableWithin` Security Steps for HQC-PKE and DQCSD

This module packages the finite two-hop HQC-PKE IND-CPA step bound (`HQC.indCpaAdvantage_le`) and
native quantum DQCSD hardness interfaces (`HQC.NativeQuantumTwoDQCSDPWithin`,
`HQC.NativeQuantumThreeDQCSDPTWithin`) into `Game.IndistinguishableWithin` building blocks:

1. **Canonical HQC encodings and `#11120`-sound `TwoStage` machine budgets:**
   `encPKEPublicKey`, `encPKECiphertext` (with exact length formulas `length_encPKEPublicKey_eq`,
   `length_encPKECiphertext_eq` and non-zero lower bounds `length_*_ge`), `TwoStageBudget`,
   `ComputesInControlAndTimeOn`, and `TwoStage.WithinTimeUpTo` (bounding both halting steps
   `T₁, T₂` over explicit input-length caps `L₁ n, L₂ n` and finite-control size `(tapes, states)`
   on the realizing `MultiTapePTM` machines), together with `TwoStage.IsPPT.withinTimeUpTo`.
2. **Step helpers for HQC-PKE IND-CPA reduction composition:**
   `indCpa_indistinguishableWithin_of_reduction_le` and parity-resolved
   `indCpa_indistinguishableWithin_of_parity_of_reduction_le`. These are conditional algebraic step
   lemmas taking `Game.IndistinguishableWithin` assumptions over the constructed reductions
   `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher` (mirroring
   `CslibFrontier/Crypto/Computational/HQC/INDCPA.lean`, they do not assert standalone DQCSD
   security or circuit/resource certificates for the reductions).
3. **Native quantum DQCSD algebra and HQC v5.1 parameter sets:**
   monotonicity/refinement combinators (`NativeQuantumTwoDQCSDPWithin.mono`, `.of_within`,
   `NativeQuantumThreeDQCSDPTWithin.mono`, `.of_within`), parameter constructors
   (`hqc128DQCSDParams`, `hqc192DQCSDParams`, `hqc256DQCSDParams`), and exact positive word-length
   theorems (`twoWordLength_pos`, `threeWordLength_pos`).
4. **Non-vacuity refutation:** `not_hqcIndCpa_indistinguishableWithin_lt_half` witnesses
   `indCpaAdvantage = 1 / 2` on zero-noise `leakyHQCParams`, refuting every bound `< 1 / 2`.

## Main definitions

* `Cslib.Crypto.HQC.encPKEPublicKey`, `Cslib.Crypto.HQC.encPKECiphertext`: canonical bit-string
  encodings of expanded HQC public keys and ciphertexts.
* `Cslib.Crypto.HQC.TwoStageBudget`, `Cslib.Crypto.HQC.ComputesInControlAndTimeOn`,
  `Cslib.Crypto.HQC.TwoStage.WithinTimeUpTo`: concrete finite-control `(tapes, states)` and
  halting-step `(time₁, time₂)` predicate for two-stage adversary families over explicit input
  length schedules `(L₁, L₂)`.
* `Cslib.Crypto.HQC.hqcIndCpaGame`, `Cslib.Crypto.HQC.hqcTwoRealGame`,
  `Cslib.Crypto.HQC.hqcTwoUniformGame`, `Cslib.Crypto.HQC.hqcThreeRealGame`,
  `Cslib.Crypto.HQC.hqcThreeUniformGame`: parameterized game families for
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.HQC.hqc128DQCSDParams`, `Cslib.Crypto.HQC.hqc192DQCSDParams`,
  `Cslib.Crypto.HQC.hqc256DQCSDParams`: HQC v5.1 2-DQCSD-P parameter schedules.

## Main results

* `Cslib.Crypto.HQC.TwoStage.IsPPT.withinTimeUpTo`: every `TwoStage.IsPPT` adversary satisfies
  `TwoStage.WithinTimeUpTo` with uniform constant `(tapes₁, states₁, tapes₂, states₂)` and
  polynomially bounded runtime schedules `(r₁, r₂)` for polynomially bounded `(L₁, L₂)`.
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

/-! ### Canonical HQC encodings and `TwoStage` concrete runtime schedules -/

/-- Canonical bit-string encoding of an expanded HQC public key `(h, s)`. -/
@[expose] def encPKEPublicKey (P : PKEParams) : PKEPublicKey P ↪ List Bool :=
  encOfEquiv
    { toFun := fun pk => (pk.h, pk.s)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (encProd (encBitString P.n) (encBitString P.n))

/-- Canonical bit-string encoding of an expanded HQC ciphertext `(u, v)`. -/
@[expose] def encPKECiphertext (P : PKEParams) : PKECiphertext P ↪ List Bool :=
  encOfEquiv
    { toFun := fun ct => (ct.u, ct.v)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (encProd (encBitString P.n) (encBitString P.codeLen))

/-- Exact length of an encoded HQC public key `(h, s)`. -/
theorem length_encPKEPublicKey_eq (P : PKEParams) (pk : PKEPublicKey P) :
    (encPKEPublicKey P pk).length = 3 * P.n + 1 := by
  change (encProd (encBitString P.n) (encBitString P.n) (pk.h, pk.s)).length = 3 * P.n + 1
  simp only [encProd_apply, List.length_append, length_delimit, encBitString_apply,
    List.length_ofFn]
  omega

/-- Every encoded HQC public key has length at least `P.n` (never `0` when `0 < P.n`). -/
theorem length_encPKEPublicKey_ge (P : PKEParams) (pk : PKEPublicKey P) :
    P.n ≤ (encPKEPublicKey P pk).length := by
  rw [length_encPKEPublicKey_eq]
  omega

/-- Exact length of an encoded HQC ciphertext `(u, v)`. -/
theorem length_encPKECiphertext_eq (P : PKEParams) (ct : PKECiphertext P) :
    (encPKECiphertext P ct).length = 2 * P.n + 1 + P.codeLen := by
  change (encProd (encBitString P.n) (encBitString P.codeLen) (ct.u, ct.v)).length =
    2 * P.n + 1 + P.codeLen
  simp only [encProd_apply, List.length_append, length_delimit, encBitString_apply,
    List.length_ofFn]

/-- Every encoded HQC ciphertext has length at least `P.codeLen`. -/
theorem length_encPKECiphertext_ge (P : PKEParams) (ct : PKECiphertext P) :
    P.codeLen ≤ (encPKECiphertext P ct).length := by
  rw [length_encPKECiphertext_eq]
  omega

/-- Concrete halting-step and finite-control machine budget for a `TwoStage` adversary family. -/
structure TwoStageBudget where
  /-- Stage-1 halting step bound. -/
  time₁ : ℕ
  /-- Stage-2 halting step bound. -/
  time₂ : ℕ
  /-- Stage-1 `MultiTapePTM` tape-count bound `k₁ ≤ tapes₁`. -/
  tapes₁ : ℕ
  /-- Stage-1 `MultiTapePTM` state-count bound `Nat.card State₁ ≤ states₁`. -/
  states₁ : ℕ
  /-- Stage-2 `MultiTapePTM` tape-count bound `k₂ ≤ tapes₂`. -/
  tapes₂ : ℕ
  /-- Stage-2 `MultiTapePTM` state-count bound `Nat.card State₂ ≤ states₂`. -/
  states₂ : ℕ

/-- Halting `MultiTapePTM` realization with explicit finite-control bounds `(tapes, states)` on
`(k, Nat.card State)` and step schedule `t`. -/
@[expose] def ComputesInControlAndTimeOn {α β : Type}
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (tapes states : ℕ) (t : α → ℕ) (program : α → ProbComp β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    k ≤ tapes ∧ Nat.card State ≤ states ∧
    ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (t a) (machine.initialConfig (input a)))).support,
        final.tapes.state = none

/-- Concrete finite-control and halting-step bound for a `TwoStage` adversary family over explicit
encoded input-length schedules `L₁` (for `I₁`) and `L₂` (for `σ × I₂`). -/
@[expose] def TwoStage.WithinTimeUpTo {I₁ O₁ I₂ O σ : Type}
    (encI₁ : I₁ ↪ List Bool) (encO₁ : O₁ ↪ List Bool)
    (encI₂ : I₂ ↪ List Bool) (encO : O ↪ List Bool) (encσ : σ ↪ List Bool)
    (L₁ L₂ : ℕ → ℕ) (n : ℕ) (r : TwoStageBudget)
    (A : ℕ → TwoStage I₁ O₁ I₂ O σ) : Prop :=
  (∃ T₁ : ℕ × I₁ → ℕ,
    (∀ x₁, (encI₁ x₁).length ≤ L₁ n → T₁ (n, x₁) ≤ r.time₁) ∧
    ComputesInControlAndTimeOn (encProd encUnary encI₁) (encProd encO₁ encσ)
      r.tapes₁ r.states₁ T₁ (fun (m, x₁) => (A m).choose x₁)) ∧
  (∃ T₂ : ℕ × σ × I₂ → ℕ,
    (∀ st x₂, (encProd encσ encI₂ (st, x₂)).length ≤ L₂ n → T₂ (n, st, x₂) ≤ r.time₂) ∧
    ComputesInControlAndTimeOn (encProd encUnary (encProd encσ encI₂)) encO
      r.tapes₂ r.states₂ T₂ (fun (m, st, x₂) => (A m).guess st x₂))

private theorem computesInControlAndTimeOn_mono {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tapes states tapes' states' : ℕ} {t : α → ℕ} {program : α → ProbComp β}
    (h : ComputesInControlAndTimeOn input output tapes states t program)
    (ht : tapes ≤ tapes') (hs : states ≤ states') :
    ComputesInControlAndTimeOn input output tapes' states' t program := by
  obtain ⟨k, State, hfin, machine, hk, hcard, hrun⟩ := h
  exact ⟨k, State, hfin, machine, hk.trans ht, hcard.trans hs, hrun⟩

/-- Monotonicity of `TwoStage.WithinTimeUpTo` in runtime steps `(time₁, time₂)` and finite-control
bounds `(tapes₁, states₁, tapes₂, states₂)`. -/
theorem TwoStage.WithinTimeUpTo.mono {I₁ O₁ I₂ O σ : Type}
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool}
    {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool} {encσ : σ ↪ List Bool}
    {L₁ L₂ : ℕ → ℕ} {n : ℕ} {r r' : TwoStageBudget} {A : ℕ → TwoStage I₁ O₁ I₂ O σ}
    (h : TwoStage.WithinTimeUpTo encI₁ encO₁ encI₂ encO encσ L₁ L₂ n r A)
    (h1 : r.time₁ ≤ r'.time₁) (h2 : r.time₂ ≤ r'.time₂)
    (ht1 : r.tapes₁ ≤ r'.tapes₁) (hs1 : r.states₁ ≤ r'.states₁)
    (ht2 : r.tapes₂ ≤ r'.tapes₂) (hs2 : r.states₂ ≤ r'.states₂) :
    TwoStage.WithinTimeUpTo encI₁ encO₁ encI₂ encO encσ L₁ L₂ n r' A :=
  ⟨⟨h.1.choose, fun x₁ hx => (h.1.choose_spec.1 x₁ hx).trans h1,
    computesInControlAndTimeOn_mono h.1.choose_spec.2 ht1 hs1⟩,
   ⟨h.2.choose, fun st x₂ hx => (h.2.choose_spec.1 st x₂ hx).trans h2,
    computesInControlAndTimeOn_mono h.2.choose_spec.2 ht2 hs2⟩⟩

private theorem isPPTOn_exists_polyBounded_within {α β : Type}
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (L : ℕ → ℕ)
    (hL : PolynomiallyBounded L) {f : ℕ × α → ProbComp β}
    (hf : IsPPTOn (encProd encUnary encIn) encOut f) :
    ∃ (tapes states : ℕ) (r : ℕ → ℕ), PolynomiallyBounded r ∧
      ∃ T : ℕ × α → ℕ, (∀ n a, (encIn a).length ≤ L n → T (n, a) ≤ r n) ∧
        ComputesInControlAndTimeOn (encProd encUnary encIn) encOut tapes states T f := by
  obtain ⟨k, State, hfinite, machine, c, d, hout, hhalt⟩ := IsPPTOn.exists_halting_machine hf
  let T : ℕ × α → ℕ := fun x => c * ((encProd encUnary encIn x).length + 1) ^ d
  let r : ℕ → ℕ := fun n => c * (2 * n + 2 + L n + 1) ^ d
  refine ⟨k, Nat.card State, r, (PolynomiallyBounded.const c).mul
    ((((((PolynomiallyBounded.const 2).mul .id).add (.const 2)).add hL).add (.const 1)).pow d),
    T, fun n a ha => ?_, k, State, hfinite, machine, le_rfl, le_rfl,
    fun x => ⟨hout x, hhalt (encProd encUnary encIn x)⟩⟩
  have hlen : (encProd encUnary encIn (n, a)).length ≤ 2 * n + 2 + L n := by
    simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply,
      List.length_replicate]
    omega
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- Any `TwoStage.IsPPT` family satisfies `TwoStage.WithinTimeUpTo` with uniform constant
machine bounds `(tapes₁, states₁, tapes₂, states₂)` and polynomially bounded step schedules
`(r₁, r₂)` whenever `(L₁, L₂)` are polynomially bounded. -/
theorem TwoStage.IsPPT.withinTimeUpTo {I₁ O₁ I₂ O σ : Type}
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool}
    {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool} {encσ : σ ↪ List Bool}
    {A : ℕ → TwoStage I₁ O₁ I₂ O σ}
    (hA : TwoStage.IsPPT encI₁ encO₁ encI₂ encO encσ A)
    (L₁ L₂ : ℕ → ℕ) (hL₁ : PolynomiallyBounded L₁) (hL₂ : PolynomiallyBounded L₂) :
    ∃ (tapes₁ states₁ tapes₂ states₂ : ℕ) (r₁ r₂ : ℕ → ℕ),
      PolynomiallyBounded r₁ ∧ PolynomiallyBounded r₂ ∧
      ∀ n, TwoStage.WithinTimeUpTo encI₁ encO₁ encI₂ encO encσ L₁ L₂ n
        ⟨r₁ n, r₂ n, tapes₁, states₁, tapes₂, states₂⟩ A := by
  obtain ⟨k₁, s₁, r₁, hr₁, T₁, hT₁, hcomp₁⟩ :=
    isPPTOn_exists_polyBounded_within encI₁ (encProd encO₁ encσ) L₁ hL₁ hA.choose
  obtain ⟨k₂, s₂, r₂, hr₂, T₂, hT₂, hcomp₂⟩ :=
    isPPTOn_exists_polyBounded_within (encProd encσ encI₂) encO L₂ hL₂ hA.guess
  refine ⟨k₁, s₁, k₂, s₂, r₁, r₂, hr₁, hr₂, fun n =>
    ⟨⟨T₁, hT₁ n, ?_⟩, ⟨T₂, fun st x₂ => hT₂ n (st, x₂), ?_⟩⟩⟩
  · convert hcomp₁ using 1
  · convert hcomp₂ using 1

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
from this algebraic step lemma (`CslibFrontier/Crypto/Computational/HQC/INDCPA.lean`). -/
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

private theorem eval_bind_uniform_bool_true {α : Type} (f : Bool → PMF α) (h : α → Game) :
    (((PMF.uniformOfFintype Bool).bind fun b => (f b).bind h) true).toReal =
      (1 / 2 : ℝ) * ((f false).bind h true).toReal +
        (1 / 2 : ℝ) * ((f true).bind h true).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Parity-branch average bound for a mixture over `Bool`: `(PMF.uniformOfFintype Bool).bind f` vs
`(PMF.uniformOfFintype Bool).bind g` has advantage at most `(adv false + adv true) / 2`. -/
private theorem advantage_bind_uniform_bool_le {α : Type} (f g : Bool → PMF α)
    (h : α → Game) :
    Game.advantage ((PMF.uniformOfFintype Bool).bind (fun b => (f b).bind h))
      ((PMF.uniformOfFintype Bool).bind (fun b => (g b).bind h)) ≤
      ((1 : ℝ≥0) / 2) * Game.advantage ((f false).bind h) ((g false).bind h) +
        ((1 : ℝ≥0) / 2) * Game.advantage ((f true).bind h) ((g true).bind h) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Game.coe_advantage, Game.coe_advantage, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
    eval_bind_uniform_bool_true, eval_bind_uniform_bool_true]
  push_cast
  calc |((1 / 2 : ℝ) * ((f false).bind h true).toReal +
          (1 / 2 : ℝ) * ((f true).bind h true).toReal) -
        ((1 / 2 : ℝ) * ((g false).bind h true).toReal +
          (1 / 2 : ℝ) * ((g true).bind h true).toReal)|
      = |(1 / 2 : ℝ) * (((f false).bind h true).toReal - ((g false).bind h true).toReal) +
          (1 / 2 : ℝ) * (((f true).bind h true).toReal - ((g true).bind h true).toReal)| := by
          ring_nf
    _ ≤ |(1 / 2 : ℝ) * (((f false).bind h true).toReal - ((g false).bind h true).toReal)| +
          |(1 / 2 : ℝ) * (((f true).bind h true).toReal - ((g true).bind h true).toReal)| :=
          abs_add_le _ _
    _ = (1 / 2 : ℝ) * |((f false).bind h true).toReal - ((g false).bind h true).toReal| +
          (1 / 2 : ℝ) * |((f true).bind h true).toReal - ((g true).bind h true).toReal| := by
          simp [abs_mul]

/-- Step lemma for parity-resolved HQC-PKE IND-CPA composition: decomposes `mixedTwoRealLaw`/
`mixedTwoUniformLaw` and `mixedThreeRealLaw`/`mixedThreeUniformLaw` over the fair parity bit
`b₁ : Bool`, averaging concrete branchwise `Game.IndistinguishableWithin` bounds `ε₂ b₁` and
`ε₃ b₁` assumed on the constructed reductions `twoDQCSDDistinguisher` and `threeDQCSDDistinguisher`
(circuit/resource certificates for those reductions remain separate). -/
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
    refine (advantage_bind_uniform_bool_le
      (fun b₁ => realSyndromeLaw (P n).n (P n).omega (P n).omega_le_n b₁)
      (fun b₁ => uniformSyndromeLaw (P n).n (P n).omega b₁)
      (twoDQCSDDistinguisher (P n) (encode n) (extract n A))).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (h₂ false n p.1 A hf) zero_le)
      (mul_le_mul_of_nonneg_left (h₂ true n p.2 A ht) zero_le)
  · intro n p A ⟨hf, ht⟩
    simp only [hqcThreeRealGame, hqcThreeUniformGame, threeRealGame, threeUniformGame,
      mixedThreeRealLaw, mixedThreeUniformLaw, PMF.bind_bind]
    refine (advantage_bind_uniform_bool_le
      (fun b₁ => realTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
        (Nat.sub_le _ _) (P n).omegaR_le_n b₁ (syndromeParity (P n).omega b₁))
      (fun b₁ => uniformTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
        b₁ (syndromeParity (P n).omega b₁))
      (threeDQCSDDistinguisher (P n) (encode n) (extract n A))).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (h₃ false n p.1 A hf) zero_le)
      (mul_le_mul_of_nonneg_left (h₃ true n p.2 A ht) zero_le)

end INDCPAConcrete

/-! ### Native Quantum DQCSD Concrete Combinators & HQC v5.1 Parameter Schedules -/

section NativeDQCSD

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
    NativeQuantumTwoDQCSDPWithin params publicParity (fun n r => ε n (mapRes n r)) := by
  refine (nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity _).mpr ?_
  refine Game.IndistinguishableWithin.of_within
    ((nativeQuantumTwoDQCSDPWithin_iff_indistinguishableWithin params publicParity ε).mp h)
    mapRes fun n r family hw => ⟨hw.1, hw.2.1, fun ℓ hℓ => ?_⟩
  have hwℓ := hw.2.2 ℓ hℓ
  exact ⟨hwℓ.1.trans (hq n r), hwℓ.2.1.trans (hg n r),
    hwℓ.2.2.1.trans (hqu n r), hwℓ.2.2.2.trans (hd n r)⟩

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
      (fun n r => ε n (mapRes n r)) := by
  refine (nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
    params firstParity secondParity _).mpr ?_
  refine Game.IndistinguishableWithin.of_within
    ((nativeQuantumThreeDQCSDPTWithin_iff_indistinguishableWithin
      params firstParity secondParity ε).mp h)
    mapRes fun n r family hw => ⟨hw.1, hw.2.1, fun ℓ hℓ => ?_⟩
  have hwℓ := hw.2.2 ℓ hℓ
  exact ⟨hwℓ.1.trans (hq n r), hwℓ.2.1.trans (hg n r),
    hwℓ.2.2.1.trans (hqu n r), hwℓ.2.2.2.trans (hd n r)⟩

/-- Every `DQCSDParameters` instance has strictly positive 2-DQCSD-P word length. -/
theorem twoWordLength_pos (params : DQCSDParameters) (κ : ℕ) :
    0 < twoWordLength params κ := by
  have h := params.blockLength_pos κ
  unfold twoWordLength
  omega

/-- Every `DQCSDTruncatedParameters` instance has strictly positive 3-DQCSD-PT word length. -/
theorem threeWordLength_pos (params : DQCSDTruncatedParameters) (κ : ℕ) :
    0 < threeWordLength params κ := by
  have h := params.blockLength_pos κ
  unfold threeWordLength
  omega

/-- HQC-128 2-DQCSD-P parameter set (`n = 17669, ω = 67`) from [HQC2026], Tables 8 & 17. -/
@[expose] def hqc128DQCSDParams : DQCSDParameters where
  blockLength := fun _ => 17669
  weight := fun _ => 67
  blockLength_pos := fun _ => by decide
  weight_pos := fun _ => by decide
  weight_le := fun _ => by decide

/-- HQC-192 2-DQCSD-P parameter set (`n = 35851, ω = 101`) from [HQC2026], Tables 8 & 17. -/
@[expose] def hqc192DQCSDParams : DQCSDParameters where
  blockLength := fun _ => 35851
  weight := fun _ => 101
  blockLength_pos := fun _ => by decide
  weight_pos := fun _ => by decide
  weight_le := fun _ => by decide

/-- HQC-256 2-DQCSD-P parameter set (`n = 57637, ω = 132`) from [HQC2026], Tables 8 & 17. -/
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
  have hr2w : weight coins.r2 = 0 := hw.1
  have hew : weight coins.e = 0 := hw.2.1
  have hr2 : coins.r2 = 0 := by
    ext i
    change coins.r2 i = false
    by_contra hfalse
    have hmem : i ∈ Finset.univ.filter (fun j => coins.r2 j = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hfalse⟩
    have hpos : 0 < weight coins.r2 := Finset.card_pos.mpr ⟨i, hmem⟩
    exact absurd hpos (by omega)
  have he : coins.e = 0 := by
    ext i
    change coins.e i = false
    by_contra hfalse
    have hmem : i ∈ Finset.univ.filter (fun j => coins.e j = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hfalse⟩
    have hpos : 0 < weight coins.e := Finset.card_pos.mpr ⟨i, hmem⟩
    exact absurd hpos (by omega)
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
