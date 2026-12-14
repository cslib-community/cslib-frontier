/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Call-Budget, Finite-Control, and `RuntimeBudget` Bounds for Dual-Mode DDH CRS

This module gives concrete call-budget, exact-uniform transfer, finite-control DDH transfer, and
separation/sharpness witnesses for the shared dual-mode DDH CRS samplers over `CRSTriple`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS.lean`, via `fcrs` in
`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`). These samplers live at the shared
`DualModeCRS` base layer below downstream constructions such as `CRSCommitment.Core` and
`UCObliviousTransfer.DualMode`.

## Scope and model boundary

* **Single-session local `fcrs` model**: static corruption `C : Finset (Fin n)`, eager single-shot
  CRS sampling in `init`, pullable party and backdoor ports, and approximate exponent sampling via
  `PrimeOrderGroupFamily.sampleExp` (`1 / 2 ^ κ` statistical error per draw).
* **No constructed-reduction premises**: the finite-control DDH transfer
  (`dualModeCRS_dummy_advantage_of_ddhControlWithin`, `dualModeCRS_advantage_of_ddhControlWithin`)
  takes only `PrimeOrderGroupFamily.WithinDDHControl` DDH security plus `Z.IsPPT` and
  `IsPPTOn encUnary encBits draw`, extracting a uniform `ControlProfile` `B` with
  `PolynomiallyBounded B.profile` directly from `isPPT_dualModeCRSDistinguisher`.
* **Sharpness and non-vacuity**:
  * `dualModeCRSSepEnv` is a `1`-call (`ucWithinCalls ... 1`) honest-party environment separating
    DDH and messy modes by `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` against every unbounded simulator
    `S`, showing that mode-switching cannot hold statistically under `ucWithinCalls`.
  * `dualModeZeroEnv` is a uniform strict-PPT environment witnessing `RuntimeBudget` separation on
    any constant prime-order group schedule `fun _ => desc` whenever an honest party `i ∉ C`
    exists, achieving advantage at least `((q - 1) : ℝ≥0) / q ^ 2 - 3 / 2 ^ κ` against every
    simulator `S` and refuting `ConcreteWitness`, `ConcreteEmulates`, `Witness`, `EmulatesOn`, and
    `F.DDH` on `fun _ => PMF.pure desc`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dualModeDDHSample`, `Cslib.Crypto.Protocols.UC.dualModeMessySample`:
  approximate exponent-sampled DDH (`(x • g, s • g, (x * s) • g)`) and messy
  (`(x • g, s • g, t • g)`) CRS samplers over `CRSTriple`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHUniform`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyUniform`: exact-uniform DDH and messy distributions over
  `CRSTriple`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSProtocol`: `fcrs` protocols in DDH and messy modes.
* `Cslib.Crypto.Protocols.UC.dualModeCRSRoutedNetPort`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSReplyCap`: routed network word port and reachable reply
  cap `5 * F.elemLenBound desc + 4`.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSource`, `Cslib.Crypto.Protocols.UC.dualModeCRSTarget`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSRuntimeTarget`: asymptotic and `RuntimeBudget`-indexed UC
  profiles for dual-mode `fcrs`.
* `Cslib.Crypto.Protocols.UC.fixedFcrsMachine`, `Cslib.Crypto.Protocols.UC.ddhCRS`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSDistinguisher`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSConcreteBound`: explicit fixed-CRS execution machine,
  clamped DDH-to-CRS converter, DDH distinguisher, and concrete error surface
  `εDDH κ B + 5 / 2 ^ κ`.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSepEnv`, `Cslib.Crypto.Protocols.UC.dualModeZeroEnv`:
  `1`-call statistical and uniform strict-PPT `RuntimeBudget` separation environments.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_dualModeDDHSample`,
  `Cslib.Crypto.Protocols.UC.closeTo_dualModeMessySample`: statistical closeness (`2 / 2 ^ κ` and
  `3 / 2 ^ κ`) to exact uniform distributions.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.dualModeDDHFcrs_isPPT`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyFcrs_isPPT`: concrete coin-query budgets and uniform
  strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_dualModeDDH_uniform_le`,
  `Cslib.Crypto.Protocols.UC.advantage_dualModeMessy_uniform_le`: exact-uniform execution transfer.
* `Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_le`,
  `Cslib.Crypto.Protocols.UC.isPPT_dualModeCRSDistinguisher`: pointwise DDH advantage reduction
  (`+ 5 / 2 ^ κ`) and uniform strict-PPT certificate for `dualModeCRSDistinguisher`.
* `Cslib.Crypto.Protocols.UC.dualModeCRS_dummy_advantage_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_advantage_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_of_ddhControlWithin`:
  finite-control DDH transfer and bidirectional asymptotic `Computational.EmulatesOn` recovery.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSep_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSSep_not_ucWithinCalls`: `1`-call statistical separation
  under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.isPPT_dualModeZeroEnv`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_runtime_separation`: polynomial-time `RuntimeBudget`
  separation and DDH-failure witness for any fixed prime-order group descriptor `desc : F.Desc`.

## References

* [PeikertVaikuntanathanWaters2008] C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for
  Efficient and Composable Oblivious Transfer*.
* [CanettiFischlin2001] R. Canetti, M. Fischlin, *Universally Composable Commitments*.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Dual-mode CRS samplers, protocols, call budgets, and strict-PPT certificates -/

/-- Decryption (DDH) mode CRS sampler over `CRSTriple`: draws `x, s ← F.sampleExp κ (d κ)` and
returns `(x • g, s • g, (x * s) • g)`. -/
@[expose] noncomputable def dualModeDDHSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) : ProbComp CRSTriple := do
  let x ← F.sampleExp κ (d κ)
  let s ← F.sampleExp κ (d κ)
  return crsOfExponents F (d κ) x s (x * s)

/-- Messy (random) mode CRS sampler over `CRSTriple`: draws independent exponents
`x, s, t ← F.sampleExp κ (d κ)` and returns `(x • g, s • g, t • g)`. -/
@[expose] noncomputable def dualModeMessySample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) : ProbComp CRSTriple := do
  let x ← F.sampleExp κ (d κ)
  let s ← F.sampleExp κ (d κ)
  let t ← F.sampleExp κ (d κ)
  return crsOfExponents F (d κ) x s t

/-- Exact-uniform decryption (DDH) mode CRS distribution over `CRSTriple`. -/
@[expose] noncomputable def dualModeDDHUniform (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    PMF CRSTriple :=
  (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
      PMF.pure (crsOfExponents F desc x s (x * s))

/-- Exact-uniform messy (random) mode CRS distribution over `CRSTriple`. -/
@[expose] noncomputable def dualModeMessyUniform (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    PMF CRSTriple :=
  (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t =>
        PMF.pure (crsOfExponents F desc x s t)

/-- `fcrs` protocol in DDH mode (`dualModeDDHSample`). -/
noncomputable abbrev dualModeDDHCRSProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : Protocol n Unit CRSTriple Unit CRSTriple :=
  (fcrs n (dualModeDDHSample F d)).toProtocol

/-- `fcrs` protocol in messy mode (`dualModeMessySample`). -/
noncomputable abbrev dualModeMessyCRSProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : Protocol n Unit CRSTriple Unit CRSTriple :=
  (fcrs n (dualModeMessySample F d)).toProtocol

/-- Standard routed control word port for `fcrs` over `CRSTriple` with `n ≥ 1` parties. -/
abbrev dualModeCRSRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  WordPort.sum (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)

private abbrev dualModeCRSWire (n : ℕ) [NeZero n] :
    WordInterface (execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit)
      (RoutedNetR CRSTriple CRSTriple)) :=
  WordInterface.exec (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)

/-- Reachable reply length cap for `fcrs` over canonical `CRSTriple` values at `desc`. -/
@[expose] noncomputable def dualModeCRSReplyCap (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  5 * F.elemLenBound desc + 4

private theorem length_encCRSTriple_clampCRS_le (bound : ℕ) (crs : CRSTriple) :
    (encCRSTriple (clampCRS bound crs)).length ≤ 5 * bound + 2 := by
  have hlen := length_clampCRS_le bound crs
  rw [length_encCRSTriple]
  omega

/-- Every canonical exponent CRS triple `crsOfExponents F desc x s t` has encoded length at most
`5 * F.elemLenBound desc + 2`. -/
theorem length_encCRSTriple_crsOfExponents_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) :
    (encCRSTriple (crsOfExponents F desc x s t)).length ≤ 5 * F.elemLenBound desc + 2 := by
  simpa only [clampCRS_crsOfExponents] using
    length_encCRSTriple_clampCRS_le (F.elemLenBound desc) (crsOfExponents F desc x s t)

/-- When `d` is computable in polynomial time from the unary security parameter,
`fun κ => dualModeCRSReplyCap F (d κ)` is polynomially bounded. -/
theorem polynomiallyBounded_dualModeCRSReplyCap (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolynomiallyBounded fun κ => dualModeCRSReplyCap F (d κ) := by
  obtain ⟨c, e, hle⟩ := (F.computableInPolyTime_elemLenBound hd).polyBounded_length.exists_le
  have hel : PolynomiallyBounded fun κ => F.elemLenBound (d κ) :=
    PolynomiallyBounded.of_forall_le c e fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using hle κ
  exact ((PolynomiallyBounded.const 5).mul hel).add (.const 4)

/-- `dualModeDDHSample F d κ` is within statistical distance `2 / 2 ^ κ` of
`dualModeDDHUniform`. -/
theorem closeTo_dualModeDDHSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    CloseTo (dualModeDDHUniform F (d κ)) (dualModeDDHSample F d κ).eval (2 / 2 ^ κ : ℝ≥0) := by
  refine (Game.closeTo_iff_forall_advantage_bind_le.2 fun test => ?_).symm
  simpa only [dualModeDDHSample, dualModeDDHUniform, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_pure, PMF.bind_bind, PMF.pure_bind, Nat.cast_mul] using
    F.advantage_bind_sampleExp_pair_le κ (d κ) fun x s =>
      test (crsOfExponents F (d κ) x s (x * s))

/-- `dualModeMessySample F d κ` is within statistical distance `3 / 2 ^ κ` of
`dualModeMessyUniform`. -/
theorem closeTo_dualModeMessySample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    CloseTo (dualModeMessyUniform F (d κ)) (dualModeMessySample F d κ).eval (3 / 2 ^ κ : ℝ≥0) := by
  refine (Game.closeTo_iff_forall_advantage_bind_le.2 fun test => ?_).symm
  simpa only [dualModeMessySample, dualModeMessyUniform, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_pure, PMF.bind_bind, PMF.pure_bind] using
    F.advantage_bind_sampleExp_triple_le κ (d κ) fun x s t =>
      test (crsOfExponents F (d κ) x s t)

/-- `dualModeDDHSample F d κ` uses at most `2 * (κ + |encNat (F.order (d κ))|)` coin queries. -/
theorem dualModeDDHSample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (dualModeDDHSample F d κ).IsQueryBounded (2 * (κ + (encNat (F.order (d κ))).length)) := by
  let q := κ + (encNat (F.order (d κ))).length
  have h1 := F.sampleExp_isQueryBounded κ (d κ)
  have h2 : (dualModeDDHSample F d κ).IsQueryBounded (q + (q + 0)) :=
    h1.bind fun _ => h1.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact h2.mono (by dsimp only [q]; omega)

/-- `dualModeMessySample F d κ` uses at most `3 * (κ + |encNat (F.order (d κ))|)` coin
queries. -/
theorem dualModeMessySample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (dualModeMessySample F d κ).IsQueryBounded (3 * (κ + (encNat (F.order (d κ))).length)) := by
  let q := κ + (encNat (F.order (d κ))).length
  have h1 := F.sampleExp_isQueryBounded κ (d κ)
  have h3 : (dualModeMessySample F d κ).IsQueryBounded (q + (q + (q + 0))) :=
    h1.bind fun _ => h1.bind fun _ => h1.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact h3.mono (by dsimp only [q]; omega)

/-- `dualModeDDHCRSProtocol F d n` is `IsBounded` at `κ` with call budget
`2 * (κ + |encNat (F.order (d κ))|)`. -/
theorem dualModeDDHCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n κ : ℕ) (C : Finset (Fin n)) :
    (dualModeDDHCRSProtocol F d n κ C).IsBounded
      (2 * (κ + (encNat (F.order (d κ))).length)) :=
  fcrs_isBounded (dualModeDDHSample_isQueryBounded F d κ) C

/-- `dualModeMessyCRSProtocol F d n` is `IsBounded` at `κ` with call budget
`3 * (κ + |encNat (F.order (d κ))|)`. -/
theorem dualModeMessyCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n κ : ℕ) (C : Finset (Fin n)) :
    (dualModeMessyCRSProtocol F d n κ C).IsBounded
      (3 * (κ + (encNat (F.order (d κ))).length)) :=
  fcrs_isBounded (dualModeMessySample_isQueryBounded F d κ) C

private theorem computableInPolyTime_crsOfExponents_nat (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {x s t : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (hs : ComputableInPolyTime s enc encNat)
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => crsOfExponents F (d a) (x a) (s a) (t a)) enc
      encCRSTriple := by
  have hgen := F.computableInPolyTime_encode_generator hd
  have h1 := F.computableInPolyTime_encode_natCast_smul hd hx hgen
  have h2 := F.computableInPolyTime_encode_natCast_smul hd hs hgen
  have h3 := F.computableInPolyTime_encode_natCast_smul hd ht hgen
  exact (encCRSTriple_mk_polyTime h1 h2 h3).of_enc_eq fun a => by
    simp only [crsOfExponents]

/-- `dualModeDDHSample F d` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_dualModeDDHSample (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary encCRSTriple (dualModeDDHSample F d) := by
  have hs : IsPPTOn encUnary encNat (fun κ => F.sampleExp κ (d κ)) :=
    F.isPPTOn_sampleExp .id' hd
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => crsOfExponents F (d p.1.1) p.1.2 p.2 (p.1.2 * p.2))
      (encProd (encProd encUnary encNat) encNat) encCRSTriple := by
    have hmul : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 * p.2)
        (encProd (encProd encUnary encNat) encNat) encNat :=
      (by fun_prop : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) _ encNat).binary_mul'
        (by fun_prop)
    exact (computableInPolyTime_crsOfExponents_nat F (d := fun p : (ℕ × ℕ) × ℕ => d p.1.1)
      (x := fun p => p.1.2) (s := fun p => p.2) (t := fun p => p.1.2 * p.2)
      (by fun_prop) (by fun_prop) (by fun_prop) hmul).of_enc_eq fun p => by
        simp only [Nat.cast_mul]
  unfold dualModeDDHSample
  realize_ppt

/-- `dualModeMessySample F d` is uniform strict PPT whenever `d` is computable in polynomial
time. -/
theorem isPPTOn_dualModeMessySample (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary encCRSTriple (dualModeMessySample F d) := by
  have hs : IsPPTOn encUnary encNat (fun κ => F.sampleExp κ (d κ)) :=
    F.isPPTOn_sampleExp .id' hd
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => crsOfExponents F (d p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encNat) encNat) encNat) encCRSTriple :=
    computableInPolyTime_crsOfExponents_nat F (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  unfold dualModeMessySample
  realize_ppt

/-- DDH-mode `fcrs` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem dualModeDDHFcrs_isPPT (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n] {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (fcrs n (dualModeDDHSample F d)).IsPPT (crsPartyPort n crsTripleDecoder)
      (crsBackPort crsTripleDecoder) :=
  fcrs_isPPT crsTripleDecoder (isPPTOn_dualModeDDHSample F hd)

/-- Messy-mode `fcrs` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem dualModeMessyFcrs_isPPT (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n] {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (fcrs n (dualModeMessySample F d)).IsPPT (crsPartyPort n crsTripleDecoder)
      (crsBackPort crsTripleDecoder) :=
  fcrs_isPPT crsTripleDecoder (isPPTOn_dualModeMessySample F hd)

/-! ### 2. Computational UC profiles and exact-uniform transfer -/

/-- Source computational UC profile for dual-mode `fcrs` over `CRSTriple` with control port
`control`. -/
@[expose] def dualModeCRSSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  (Computational.Profile.all (dualModeCRSRoutedNetPort n)).withAdversaryCap
    (crsPartyPort n crsTripleDecoder) control

/-- Target computational UC profile for `fcrs` over arbitrary control port types. -/
@[expose] def dualModeCRSTarget (n : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  Computational.Profile.all (dualModeCRSRoutedNetPort n)

/-- Concrete `RuntimeBudget`-indexed source profile for dual-mode `fcrs` with minimum reply-cap
schedule `fun κ => dualModeCRSReplyCap F (d κ)`. -/
@[expose] noncomputable def dualModeCRSRuntimeSource (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n Unit CRSTriple Unit CRSTriple AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (crsPartyPort n crsTripleDecoder) control
    (dualModeCRSSource n control) (fun κ => dualModeCRSReplyCap F (d κ))

/-- Concrete `RuntimeBudget`-indexed target profile for `fcrs` over `control`. -/
@[expose] noncomputable def dualModeCRSRuntimeTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n Unit CRSTriple Unit CRSTriple AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (crsPartyPort n crsTripleDecoder) control
    (dualModeCRSTarget n AdvQ AdvR) (fun _ => 0)

/-- The dummy adversary is unconditionally eligible under `dualModeCRSSource`. -/
theorem dualModeCRSSource_eligible_dummy (n : ℕ) [NeZero n] :
    (dualModeCRSSource n (dualModeCRSRoutedNetPort n)).Eligible (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) :=
  ⟨Adversary.isPPT_dummyAdversary n (dualModeCRSRoutedNetPort n), trivial⟩

private theorem dualModeCRSSource_adversaryCap_dummy (n : ℕ) [NeZero n] (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) :
    Computational.AdversaryCap (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
      (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := n) (dualModeCRSWire n)

/-- Every strict-PPT environment is admitted by `dualModeCRSSource` against `dummyAdversary`. -/
theorem dualModeCRSSource_tests_dummy (n : ℕ) [NeZero n] (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)}
    (hZ : Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)) :
    (dualModeCRSSource n (dualModeCRSRoutedNetPort n)).Tests (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) C Z :=
  ⟨hZ, trivial, dualModeCRSSource_adversaryCap_dummy n C Z⟩

/-- Closed pure `fcrs` execution machine for a fixed `CRSTriple`. -/
@[expose] def fixedFcrsMachine (n : ℕ) (crs : CRSTriple) (C : Finset (Fin n)) :
    Machine OracleSpec.empty
      (execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) where
  State := Unit
  init := pure ()
  handle q _ :=
    match q with
    | .inl (i, ()) => pure (if i ∈ C then none else some crs, ())
    | .inr (.inl (i, ())) => pure (.inl (if i ∈ C then some crs else none), ())
    | .inr (.inr ()) => pure (.inr crs, ())

private theorem closeEval_fcrs_handle {n : ℕ} {CRS : Type} (sample : ℕ → ProbComp CRS)
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) (crs : CRS) :
    Machine.closeEval
        (((corruptRouter C ((fcrs n sample).toProtocol κ C)).handle q).run crs) =
      PMF.pure (match q with
        | .inl (i, ()) => (if i ∈ C then none else some crs, crs)
        | .inr (.inl (i, ())) => (.inl (if i ∈ C then some crs else none), crs)
        | .inr (.inr ()) => (.inr crs, crs)) := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]
    · erw [corruptRouter_handle_inl_of_notMem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fcrs, hi, ↓reduceIte]
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fcrs, hi, ↓reduceIte]
      uc_norm [StateT.run]
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem _ _ hi, hi, ↓reduceIte]
  · uc_norm [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fcrs]
    uc_norm [StateT.run]

private theorem eval_exec_fcrs_dummy {n : ℕ} (sample : ℕ → ProbComp CRSTriple)
    (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) C Z κ z).eval =
      (sample κ).eval.bind fun crs => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change (sample κ).eval.bind _ = _
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  rw [SSP.eval_run_eq_runWith_of_pure_init (fixedFcrsMachine n crs C) () (ProbComp.eval_pure _)]
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (fun q c => Machine.closeEval
      (((corruptRouter C ((fcrs n sample).toProtocol κ C)).handle q).run c))
    (fun q u => Machine.closeEval (((fixedFcrsMachine n crs C).handle q).run u))
    (fun _ => ()) (fun c => c = crs)
    (fun q c hc a c' ha => by
      rw [hc] at ha
      erw [closeEval_fcrs_handle, PMF.mem_support_pure_iff] at ha
      rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;> exact (Prod.mk.inj ha).2)
    (fun q c hc => by
      rw [hc]
      erw [closeEval_fcrs_handle]
      rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;>
        uc_norm [fixedFcrsMachine, StateT.run])
    (Z κ z) crs rfl

/-- Exact-uniform `dualModeDDHUniform` transfer: replacing `dualModeDDHSample F d` by
`dualModeDDHUniform F (d κ)` changes any UC execution by at most `2 / 2 ^ κ`. -/
theorem advantage_dualModeDDH_uniform_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    Game.advantage (exec (dualModeDDHCRSProtocol F d n) A C Z κ z).eval
      ((dualModeDDHUniform F (d κ)).bind fun crs =>
        ((fixedFcrsMachine n crs C).run (absorbAdversary C A Z κ z)).eval) ≤
      2 / (2 : ℝ≥0) ^ κ := by
  rw [exec_eq_exec_dummy, eval_exec_fcrs_dummy]
  exact ENNReal.coe_le_coe.mp
    (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeDDHSample F d κ).symm _)

/-- Exact-uniform `dualModeMessyUniform` transfer: replacing `dualModeMessySample F d` by
`dualModeMessyUniform F (d κ)` changes any UC execution by at most `3 / 2 ^ κ`. -/
theorem advantage_dualModeMessy_uniform_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    Game.advantage (exec (dualModeMessyCRSProtocol F d n) A C Z κ z).eval
      ((dualModeMessyUniform F (d κ)).bind fun crs =>
        ((fixedFcrsMachine n crs C).run (absorbAdversary C A Z κ z)).eval) ≤
      3 / (2 : ℝ≥0) ^ κ := by
  rw [exec_eq_exec_dummy, eval_exec_fcrs_dummy]
  exact ENNReal.coe_le_coe.mp
    (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeMessySample F d κ).symm _)

/-! ### 3. Explicit finite-control DDH reduction and transfer (no constructed premises) -/

/-- Clamped `CRSTriple` built from a DDH challenge `x : F.DDHInput`. -/
@[expose] noncomputable def ddhCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) : CRSTriple :=
  clampCRS (F.elemLenBound x.groupParameters)
    { h := F.encode x.groupParameters x.leftPublic
      u := F.encode x.groupParameters x.rightPublic
      v := F.encode x.groupParameters x.candidateShared }

/-- Explicit DDH distinguisher running `Z` against `fixedFcrsMachine` with `ddhCRS` and
auxiliary-input sampler `draw`. -/
@[expose] noncomputable def dualModeCRSDistinguisher (F : PrimeOrderGroupFamily) {n : ℕ}
    (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) : F.DDHDistinguisher :=
  fun κ desc h u v => do
    let z ← draw κ
    (fixedFcrsMachine n (ddhCRS F ⟨⟨κ, desc, h, u⟩, v⟩) C).run (Z κ z)

private theorem ddhCRS_exponents (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (a b c : ZMod (F.order desc)) :
    ddhCRS F ⟨⟨κ, desc, a • F.generator desc, b • F.generator desc⟩, c • F.generator desc⟩ =
      crsOfExponents F desc a b c :=
  clampCRS_crsOfExponents F desc a b c

private theorem eval_dualModeCRSDistinguisher_ddhReal (F : PrimeOrderGroupFamily) {n : ℕ}
    (d : ℕ → F.Desc) (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    F.ddhRealGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ =
      (dualModeDDHUniform F (d κ)).bind fun crs =>
        (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
    dualModeCRSDistinguisher, ProbComp.eval_bind, dualModeDDHUniform, PMF.bind_bind,
    PMF.pure_bind, ddhCRS_exponents]

private theorem eval_dualModeCRSDistinguisher_ddhRandom (F : PrimeOrderGroupFamily) {n : ℕ}
    (d : ℕ → F.Desc) (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    F.ddhRandomGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ =
      (dualModeMessyUniform F (d κ)).bind fun crs =>
        (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure, eval_ddhRandomExperiment,
    dualModeCRSDistinguisher, ProbComp.eval_bind, dualModeMessyUniform, PMF.bind_bind,
    PMF.pure_bind, ddhCRS_exponents]

/-- **Concrete DDH advantage reduction (dummy adversary, arbitrary environment)**: bounds the mode
switching advantage between `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol` by the DDH
advantage of `dualModeCRSDistinguisher` plus `5 / 2 ^ κ`. -/
theorem advantage_dualModeCRS_dummy_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (dualModeDDHCRSProtocol F d n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec (dualModeMessyCRSProtocol F d n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ)
        (F.ddhRandomGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ) +
      5 / (2 : ℝ≥0) ^ κ := by
  let gReal : Game := (draw κ).eval.bind fun z =>
    (exec (dualModeDDHCRSProtocol F d n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
      C Z κ z).eval
  let gDDH : Game := (dualModeDDHUniform F (d κ)).bind fun crs =>
    (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval
  let gMessy : Game := (dualModeMessyUniform F (d κ)).bind fun crs =>
    (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval
  let gIdeal : Game := (draw κ).eval.bind fun z =>
    (exec (dualModeMessyCRSProtocol F d n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
      C Z κ z).eval
  have hgReal_eq : gReal = (dualModeDDHSample F d κ).eval.bind fun crs =>
      (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
    dsimp only [gReal]
    simp only [eval_exec_fcrs_dummy]
    rw [PMF.bind_comm ((draw κ).eval)]
  have hgIdeal_eq : gIdeal = (dualModeMessySample F d κ).eval.bind fun crs =>
      (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
    dsimp only [gIdeal]
    simp only [eval_exec_fcrs_dummy]
    rw [PMF.bind_comm ((draw κ).eval)]
  have h1 : Game.advantage gReal gDDH ≤ 2 / (2 : ℝ≥0) ^ κ := by
    rw [hgReal_eq]
    exact ENNReal.coe_le_coe.mp
      (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeDDHSample F d κ).symm _)
  have h2 : Game.advantage gMessy gIdeal ≤ 3 / (2 : ℝ≥0) ^ κ := by
    rw [hgIdeal_eq]
    exact ENNReal.coe_le_coe.mp
      (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeMessySample F d κ) _)
  rw [eval_dualModeCRSDistinguisher_ddhReal, eval_dualModeCRSDistinguisher_ddhRandom]
  change Game.advantage gReal gIdeal ≤ Game.advantage gDDH gMessy + 5 / (2 : ℝ≥0) ^ κ
  game_trans [gDDH, gMessy] using [h1, le_rfl, h2]

/-- **Concrete DDH advantage reduction (arbitrary adversary `A`)**: absorbs `A` into `Z` via
`absorbAdversary C A Z` and transfers the mode-switch advantage directly with `S = A`. -/
theorem advantage_dualModeCRS_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z => (exec (dualModeDDHCRSProtocol F d n) A C Z κ z).eval)
        ((draw κ).eval.bind fun z => (exec (dualModeMessyCRSProtocol F d n) A C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ) +
      5 / (2 : ℝ≥0) ^ κ := by
  have hL : ∀ z, (exec (dualModeDDHCRSProtocol F d n) A C Z κ z).eval =
      (exec (dualModeDDHCRSProtocol F d n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (absorbAdversary C A Z) κ z).eval := fun z =>
    congrArg ProbComp.eval (exec_eq_exec_dummy (dualModeDDHCRSProtocol F d n) A C Z κ z)
  have hR : ∀ z, (exec (dualModeMessyCRSProtocol F d n) A C Z κ z).eval =
      (exec (dualModeMessyCRSProtocol F d n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (absorbAdversary C A Z) κ z).eval := fun z =>
    congrArg ProbComp.eval (exec_eq_exec_dummy (dualModeMessyCRSProtocol F d n) A C Z κ z)
  simpa only [hL, hR] using
    advantage_dualModeCRS_dummy_le F d C (absorbAdversary C A Z) draw κ

private noncomputable def dualModeCRSOracle (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (a : F.DDHInput × List Bool)
    (req : (dualModeCRSWire n).Channel × List Bool) (_ : Unit) :
    ProbComp (List Bool × Unit) :=
  let crs := ddhCRS F a.1
  let rep := match (dualModeCRSWire n).decodeQuery req.1 req.2 with
    | .inl (i, ()) => (dualModeCRSWire n).reply (.inl (i, ())) (if i ∈ C then none else some crs)
    | .inr (.inl (i, ())) =>
        (dualModeCRSWire n).reply (.inr (.inl (i, ()))) (.inl (if i ∈ C then some crs else none))
    | .inr (.inr ()) =>
        (dualModeCRSWire n).reply (.inr (.inr ())) (.inr crs)
  pure (rep, ())

private theorem length_dualModeCRSOracle_le (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (a : F.DDHInput × List Bool)
    (req : (dualModeCRSWire n).Channel × List Bool) :
    ((match (dualModeCRSWire n).decodeQuery req.1 req.2 with
      | .inl (i, ()) =>
          (dualModeCRSWire n).reply (.inl (i, ())) (if i ∈ C then none else some (ddhCRS F a.1))
      | .inr (.inl (i, ())) =>
          (dualModeCRSWire n).reply (.inr (.inl (i, ())))
            (.inl (if i ∈ C then some (ddhCRS F a.1) else none))
      | .inr (.inr ()) =>
          (dualModeCRSWire n).reply (.inr (.inr ())) (.inr (ddhCRS F a.1)))).length ≤
      dualModeCRSReplyCap F a.1.groupParameters := by
  have hcrs : (encCRSTriple (ddhCRS F a.1)).length ≤
      5 * F.elemLenBound a.1.groupParameters + 2 :=
    length_encCRSTriple_clampCRS_le (F.elemLenBound a.1.groupParameters) _
  rcases (dualModeCRSWire n).decodeQuery req.1 req.2 with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · by_cases hi : i ∈ C <;>
      · simp only [hi, ↓reduceIte]
        change (encSilentOption encCRSTriple _).length ≤ _
        dsimp only [dualModeCRSReplyCap]
        enc_len
  · by_cases hi : i ∈ C <;>
      · simp only [hi, ↓reduceIte]
        change (encSum (encSilentOption encCRSTriple) encCRSTriple _).length ≤ _
        dsimp only [dualModeCRSReplyCap]
        enc_len
  · change (encSum (encSilentOption encCRSTriple) encCRSTriple (Sum.inr (ddhCRS F a.1))).length ≤ _
    dsimp only [dualModeCRSReplyCap]
    enc_len

private theorem computableInPolyTime_dualModeCRSOracle_party (F : PrimeOrderGroupFamily)
    {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (hcrs : ComputableInPolyTime (fun p : (F.DDHInput × List Bool) ×
        ((dualModeCRSWire n).Channel × List Bool) × Unit => ddhCRS F p.1.1)
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite (dualModeCRSWire n).Channel)
        encUnit) encCRSTriple) :
    ComputableInPolyTime (fun p : (F.DDHInput × List Bool) ×
        ((dualModeCRSWire n).Channel × List Bool) × Unit =>
      (match (dualModeCRSWire n).decodeQuery (.inl ()) p.2.1.2 with
      | .inl (i, ()) =>
          (dualModeCRSWire n).reply (.inl (i, ())) (if i ∈ C then none else some (ddhCRS F p.1.1))
      | .inr (.inl (i, ())) =>
          (dualModeCRSWire n).reply (.inr (.inl (i, ())))
            (.inl (if i ∈ C then some (ddhCRS F p.1.1) else none))
      | .inr (.inr ()) =>
          (dualModeCRSWire n).reply (.inr (.inr ())) (.inr (ddhCRS F p.1.1)), ()))
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite (dualModeCRSWire n).Channel)
        encUnit) (encProd encBits encUnit) := by
  let eH := encHandlerCall (encProd F.encDDHInput encBits)
    (encFinite (dualModeCRSWire n).Channel) encUnit
  have hi : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        ((crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2).1)
      eH (encFinite (Fin n)) :=
    (WordPort.computable_partyIndex (crsIOPort crsTripleDecoder)).comp (by polytime)
  have hcond : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        decide (((crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2).1 ∈ C))
      eH encBool :=
    (ComputableInPolyTime.of_finite (encOut := encBool) (fun i : Fin n => decide (i ∈ C))).comp hi
  have hval : ComputableInPolyTime
      (fun p => if decide (((crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2).1 ∈ C)
        then (none : Option CRSTriple) else some (ddhCRS F p.1.1))
      eH (encSilentOption encCRSTriple) := by
    polytime
  have hrep : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        (crsPartyPort n crsTripleDecoder).reply
          (if ((crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2).1 ∈ C then
            none else some (ddhCRS F p.1.1)))
      eH encBits :=
    ((ComputableInPolyTime.id' (encIn := encSilentOption encCRSTriple)).encoding_comp.comp
      hval).of_enc_eq fun p => by
        simp only [Function.comp_apply, crsPartyPort, WordPort.party, crsIOPort]
        by_cases h : (((WordPort.finDecoder n).pair Decoder.unit).decode p.2.1.2).1 ∈ C <;>
          simp [h]
  exact (by polytime : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        ((crsPartyPort n crsTripleDecoder).reply
          (if ((crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2).1 ∈ C then
            none else some (ddhCRS F p.1.1)), ()))
      eH (encProd encBits encUnit)).of_enc_eq fun p => by
    rcases hdec : (crsPartyPort n crsTripleDecoder).queryDecoder.decode p.2.1.2 with ⟨i, ⟨⟩⟩
    simp [dualModeCRSWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      encProd_apply, encBits_apply, encUnit_apply, hdec]

private theorem computableInPolyTime_dualModeCRSOracle_net (F : PrimeOrderGroupFamily)
    {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (hcrs : ComputableInPolyTime (fun p : (F.DDHInput × List Bool) ×
        ((dualModeCRSWire n).Channel × List Bool) × Unit => ddhCRS F p.1.1)
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite (dualModeCRSWire n).Channel)
        encUnit) encCRSTriple) :
    ComputableInPolyTime (fun p : (F.DDHInput × List Bool) ×
        ((dualModeCRSWire n).Channel × List Bool) × Unit =>
      (match (dualModeCRSWire n).decodeQuery (.inr ()) p.2.1.2 with
      | .inl (i, ()) =>
          (dualModeCRSWire n).reply (.inl (i, ())) (if i ∈ C then none else some (ddhCRS F p.1.1))
      | .inr (.inl (i, ())) =>
          (dualModeCRSWire n).reply (.inr (.inl (i, ())))
            (.inl (if i ∈ C then some (ddhCRS F p.1.1) else none))
      | .inr (.inr ()) =>
          (dualModeCRSWire n).reply (.inr (.inr ())) (.inr (ddhCRS F p.1.1)), ()))
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite (dualModeCRSWire n).Channel)
        encUnit) (encProd encBits encUnit) := by
  let E := (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit
  let eH := encHandlerCall (encProd F.encDDHInput encBits)
    (encFinite (dualModeCRSWire n).Channel) encUnit
  let encOut := encSum (encSilentOption encCRSTriple) encCRSTriple
  have hq : ComputableInPolyTime
      (fun p : E => (dualModeCRSRoutedNetPort n).queryDecoder.decode p.2.1.2)
      eH (encSum (encProd (encFinEnum (Fin n)) encUnit) encUnit) :=
    ((dualModeCRSRoutedNetPort n).queryDecoder.computableInPolyTime.comp
      (by polytime)).of_enc_eq fun _ => rfl
  have hcond : ComputableInPolyTime (fun p : E × (Fin n × Unit) => decide (p.2.1 ∈ C))
      (encProd eH (encProd (encFinEnum (Fin n)) encUnit)) encBool :=
    (ComputableInPolyTime.of_finite (encOut := encBool) (fun i : Fin n => decide (i ∈ C))
      (encIn := encFinEnum (Fin n))).comp (by polytime)
  have hcrsL : ComputableInPolyTime (fun p : E × (Fin n × Unit) => ddhCRS F p.1.1.1)
      (encProd eH (encProd (encFinEnum (Fin n)) encUnit)) encCRSTriple := hcrs.comp (by fun_prop)
  have hoptL : ComputableInPolyTime
      (fun p : E × (Fin n × Unit) =>
        if decide (p.2.1 ∈ C) then some (ddhCRS F p.1.1.1) else (none : Option CRSTriple))
      (encProd eH (encProd (encFinEnum (Fin n)) encUnit)) (encSilentOption encCRSTriple) := by
    polytime
  have hleft : ComputableInPolyTime
      (fun p : E × (Fin n × Unit) =>
        (Sum.inl (if p.2.1 ∈ C then some (ddhCRS F p.1.1.1) else none) :
          Option CRSTriple ⊕ CRSTriple))
      (encProd eH (encProd (encFinEnum (Fin n)) encUnit)) encOut :=
    ((ComputableInPolyTime.sumInl (encSilentOption encCRSTriple) encCRSTriple).comp
      hoptL).of_enc_eq fun p => by
        simp only [encOut, Function.comp_apply, decide_eq_true_eq]
  have hcrsR : ComputableInPolyTime (fun p : E × Unit => ddhCRS F p.1.1.1)
      (encProd eH encUnit) encCRSTriple := hcrs.comp (by fun_prop)
  have hright : ComputableInPolyTime
      (fun p : E × Unit => (Sum.inr (ddhCRS F p.1.1.1) : Option CRSTriple ⊕ CRSTriple))
      (encProd eH encUnit) encOut :=
    (ComputableInPolyTime.sumInr (encSilentOption encCRSTriple) encCRSTriple).comp hcrsR
  have hbranch : ComputableInPolyTime
      (fun p : E => (dualModeCRSRoutedNetPort n).reply
          (((dualModeCRSRoutedNetPort n).queryDecoder.decode p.2.1.2).elim
            (fun iu => .inl (if iu.1 ∈ C then some (ddhCRS F p.1.1) else none))
            (fun _ => .inr (ddhCRS F p.1.1)))) eH encBits :=
    ((ComputableInPolyTime.id' (encIn := encOut)).encoding_comp.comp
      (ComputableInPolyTime.sumElimWithInput
        (left := fun p iu => .inl (if iu.1 ∈ C then some (ddhCRS F p.1.1) else none))
        (right := fun p _ => .inr (ddhCRS F p.1.1)) hq hleft hright)).of_enc_eq fun p => by
          rcases hdec : (dualModeCRSRoutedNetPort n).queryDecoder.decode p.2.1.2 with
            ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
            · simp only [Function.comp_apply, dualModeCRSRoutedNetPort, WordPort.sum, crsPartyPort,
                WordPort.party, crsIOPort, crsBackPort] at hdec ⊢
              rw [hdec]
  exact (by polytime : ComputableInPolyTime
      (fun p : E => ((dualModeCRSRoutedNetPort n).reply
          (((dualModeCRSRoutedNetPort n).queryDecoder.decode p.2.1.2).elim
            (fun iu => .inl (if iu.1 ∈ C then some (ddhCRS F p.1.1) else none))
            (fun _ => .inr (ddhCRS F p.1.1))), ())) eH (encProd encBits encUnit)).of_enc_eq
    fun p => by
      rcases hdec : (dualModeCRSRoutedNetPort n).queryDecoder.decode p.2.1.2 with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
        simp [dualModeCRSWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
          encProd_apply, encBits_apply, encUnit_apply, hdec]

private theorem isPPTOn_dualModeCRSOracle (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) :
    IsPPTOn
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite (dualModeCRSWire n).Channel)
        encUnit)
      (encProd encBits encUnit)
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        dualModeCRSOracle F C p.1 p.2.1 p.2.2) := by
  let eH := encHandlerCall (encProd F.encDDHInput encBits)
    (encFinite (dualModeCRSWire n).Channel) encUnit
  have hx : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        p.1.1) eH F.encDDHInput := by polytime
  have hcrs : ComputableInPolyTime (fun p => ddhCRS F p.1.1) eH encCRSTriple :=
    computableInPolyTime_clampCRS
      (F.computableInPolyTime_elemLenBound (F.encDDHInput_groupParameters_polyTime hx))
      (encCRSTriple_mk_polyTime (F.encDDHInput_leftPublic_polyTime hx)
        (F.encDDHInput_rightPublic_polyTime hx) (F.encDDHInput_candidateShared_polyTime hx))
  have htag : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        p.2.1.1) eH (encFinite (dualModeCRSWire n).Channel) := by polytime
  refine ComputableInPolyTime.isPPTOn ?_
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
      p.2.1.1)
    (branch := fun c p => (match (dualModeCRSWire n).decodeQuery c p.2.1.2 with
      | .inl (i, ()) =>
          (dualModeCRSWire n).reply (.inl (i, ())) (if i ∈ C then none else some (ddhCRS F p.1.1))
      | .inr (.inl (i, ())) =>
          (dualModeCRSWire n).reply (.inr (.inl (i, ())))
            (.inl (if i ∈ C then some (ddhCRS F p.1.1) else none))
      | .inr (.inr ()) =>
          (dualModeCRSWire n).reply (.inr (.inr ())) (.inr (ddhCRS F p.1.1)), ()))
    htag fun c => ?_
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact computableInPolyTime_dualModeCRSOracle_party F C hcrs
  · exact computableInPolyTime_dualModeCRSOracle_net F C hcrs

private theorem runWith_dualModeCRSOracle_lowerQuery (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (x : F.DDHInput) (z : List Bool)
    (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) :
    ProbOracleComp.runWith (fun cw g => ProbComp.eval (dualModeCRSOracle F C (x, z) cw g))
        ((dualModeCRSWire n).lowerQuery (dualModeCRSReplyCap F x.groupParameters) q) () =
      (Machine.closeEval (((fixedFcrsMachine n (ddhCRS F x) C).handle q).run ())).map
        (Prod.map id (fun _ => ())) := by
  have hfit := length_dualModeCRSOracle_le F C (x, z)
    ((dualModeCRSWire n).channel q, (dualModeCRSWire n).request q)
  rw [(dualModeCRSWire n).decodeQuery_request] at hfit
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, dualModeCRSOracle, ProbComp.eval_pure,
    (dualModeCRSWire n).decodeQuery_request]
  simp only [PMF.pure_map, Prod.map_apply, id_eq]
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;>
    · dsimp only at hfit ⊢
      rw [List.take_of_length_le hfit, (dualModeCRSWire n).decodeReply_reply]
      uc_norm [fixedFcrsMachine, StateT.run]

/-- `dualModeCRSDistinguisher F C Z draw` is uniform strict PPT whenever `Z` is strict PPT over
`crsPartyPort` / `dualModeCRSRoutedNetPort` and `draw` is uniform strict PPT. -/
theorem isPPT_dualModeCRSDistinguisher (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)}
    {draw : ℕ → ProbComp (List Bool)}
    (hZ : Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
    (hdraw : IsPPTOn encUnary encBits draw) :
    (dualModeCRSDistinguisher F C Z draw).IsPPT := by
  let pairEnc := encProd F.encDDHInput encBits
  have hfst : ComputableInPolyTime (Prod.fst : F.DDHInput × List Bool → F.DDHInput)
      pairEnc F.encDDHInput := by polytime
  have hsec := F.encDDHInput_secParam_polyTime hfst
  have hdesc := F.encDDHInput_groupParameters_polyTime hfst
  have hB := F.computableInPolyTime_elemLenBound hdesc
  have hprep : ComputableInPolyTime
      (fun a : F.DDHInput × List Bool =>
        ({ secParam := a.1.secParam
           replyBound := dualModeCRSReplyCap F a.1.groupParameters
           aux := a.2 } : EnvParam)) pairEnc encEnvParam := by
    polytime [dualModeCRSReplyCap]
  have hres : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool =>
        dualModeCRSReplyCap F p.1.1.groupParameters)
      (encProd pairEnc encBits) encUnary := by
    have hB' : ComputableInPolyTime
        (fun p : (F.DDHInput × List Bool) × List Bool => F.elemLenBound p.1.1.groupParameters)
        (encProd pairEnc encBits) encUnary := by polytime
    polytime [dualModeCRSReplyCap]
  have hrun := IsOraclePPTOn.isPPTOn_runState hZ (oracle := dualModeCRSOracle F C)
    (initial := fun _ => ())
    (resources := fun a _ => dualModeCRSReplyCap F a.1.groupParameters)
    hprep (isPPTOn_dualModeCRSOracle F C) (.const ()) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req _ _ y hy => by
      simp only [dualModeCRSOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      refine ⟨trivial, length_dualModeCRSOracle_le F C a req, by simp⟩)
  have hclosed : IsPPTOn pairEnc encBool (fun a : F.DDHInput × List Bool =>
      (fixedFcrsMachine n (ddhCRS F a.1) C).run (Z a.1.secParam a.2)) := by
    refine (hrun.map (f := Prod.fst) (by polytime)).congr fun a => ?_
    let M := fixedFcrsMachine n (ddhCRS F a.1) C
    rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
    dsimp only
    rw [ProbOracleComp.runWith_lowerWith_eq_map_closeEval_runFrom (dualModeCRSWire n)
      (dualModeCRSReplyCap F a.1.groupParameters) _ M (fun _ => ())
      (fun q _ => runWith_dualModeCRSOracle_lowerQuery F C a.1 a.2 q) (Z a.1.secParam a.2) (),
      PMF.map_comp]
    change (Machine.closeEval (M.runFrom (Z a.1.secParam a.2) ())).map Prod.fst =
      (M.run (Z a.1.secParam a.2)).eval
    rw [Machine.eval_run_eq_bind_closeEval]
    change (Machine.closeEval (M.runFrom (Z a.1.secParam a.2) ())).map Prod.fst =
      (pure () : ProbComp Unit).eval.bind _
    rw [ProbComp.eval_pure]
    erw [PMF.pure_bind]
  exact (hdraw.preprocess (F.encDDHInput_secParam_polyTime .id')).bind_with hclosed

/-- Explicit concrete UC error surface from finite-control DDH bound `εDDH` and `sampleExp`
approximation error `5 / 2 ^ κ`. -/
@[expose] noncomputable def dualModeCRSConcreteBound (εDDH : ℕ → ControlProfile → ℝ≥0)
    (κ : ℕ) (B : ControlProfile) : ℝ≥0 :=
  εDDH κ B + 5 / (2 : ℝ≥0) ^ κ

/-- **Finite-control DDH transfer (dummy adversary, no constructed-reduction premise)**:
given any finite-control DDH bound `εDDH` over `PrimeOrderGroupFamily.WithinDDHControl F`, any
strict-PPT environment `Z` (`hZ`), and any strict-PPT auxiliary-input sampler `draw` (`hdraw`),
extracts a uniform `ControlProfile` `B` with `PolynomiallyBounded B.profile` such that the UC
mode-switch advantage is at most `dualModeCRSConcreteBound εDDH κ B` for all `κ`. -/
theorem dualModeCRS_dummy_advantage_of_ddhControlWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)}
    {draw : ℕ → ProbComp (List Bool)}
    (hZ : Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          C Z) draw κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          C Z) draw κ) ≤
        dualModeCRSConcreteBound εDDH κ B := by
  obtain ⟨B, hB_poly, hB_ctrl⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dualModeCRSDistinguisher F C hZ hdraw)
  refine ⟨B, hB_poly, fun κ => ?_⟩
  exact (advantage_dualModeCRS_dummy_le F d C Z draw κ).trans
    (add_le_add (hDDH κ B (dualModeCRSDistinguisher F C Z draw) (hB_ctrl κ)) le_rfl)

/-- **Finite-control DDH transfer (arbitrary admissible adversary `A`, no constructed-reduction
premise)**: transfers `PrimeOrderGroupFamily.WithinDDHControl F` directly to `S = A` for any `hA`
and `hZ`. -/
theorem dualModeCRS_advantage_of_ddhControlWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (hA : (dualModeCRSSource n control).Eligible control A)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z)
    {draw : ℕ → ProbComp (List Bool)} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F d n) A C Z) draw κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) A C Z) draw κ) ≤
        dualModeCRSConcreteBound εDDH κ B := by
  have hZ' : (absorbAdversary C A Z).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) :=
    hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2
  obtain ⟨B, hB_poly, hB_ctrl⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dualModeCRSDistinguisher F C hZ' hdraw)
  refine ⟨B, hB_poly, fun κ => ?_⟩
  exact (advantage_dualModeCRS_le F d A C Z draw κ).trans
    (add_le_add (hDDH κ B (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw)
      (hB_ctrl κ)) le_rfl)

/-- **Full asymptotic UC mode-switch recovery from finite-control DDH**
(`Computational.EmulatesOn`): given any finite-control DDH bound `hDDH` whose concrete error
`εDDH κ B` is negligible along polynomial `ControlProfile`s, `dualModeDDHCRSProtocol` realizes
`dualModeMessyCRSProtocol` across all admissible adversaries (`S = A`) and all corruption sets
`C ⊆ Fin n` (with no constructed-reduction premise). -/
theorem dualModeCRS_emulatesOn_of_ddhControlWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) := by
  intro A hA
  refine ⟨A, ⟨hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨B, hB_poly, hle⟩ :=
    dualModeCRS_advantage_of_ddhControlWithin F d control hDDH A hA C Z hZ hdraw
  have hε := hneg B hB_poly
  negligible [dualModeCRSConcreteBound] using hle

/-- Symmetric asymptotic UC mode-switch recovery (`dualModeMessyCRSProtocol` realizing
`dualModeDDHCRSProtocol`) from finite-control DDH. -/
theorem dualModeMessy_emulatesOn_dualModeDDH_of_ddhControlWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) := by
  intro A hA
  refine ⟨A, ⟨hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨B, hB_poly, hle⟩ :=
    dualModeCRS_advantage_of_ddhControlWithin F d control hDDH A hA C Z hZ hdraw
  have hε := hneg B hB_poly
  have hle' : ∀ κ, Game.advantage
      (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) A C Z) draw κ)
      (Computational.sampled (exec (dualModeDDHCRSProtocol F d n) A C Z) draw κ) ≤
      dualModeCRSConcreteBound εDDH κ B := fun κ => by
    rw [Game.advantage_comm]
    exact hle κ
  negligible [dualModeCRSConcreteBound] using hle'

/-! ### 4. Concrete separation and sharpness witnesses (`ucWithinCalls` and `RuntimeBudget`) -/

open Classical in
/-- `1`-query honest-party separation environment: queries honest party `i` once and tests whether
the returned `CRSTriple` lies in the DDH relation `{ crsOfExponents F (d κ) x s (x * s) }`. -/
@[expose] noncomputable def dualModeCRSSepEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (i : Fin n) :
    Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  fun κ _ => do
    let r ← queryParty i ()
    match r with
    | some crs =>
        return decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
    | none => return false

/-- `dualModeCRSSepEnv` makes at most `1` oracle query on every security parameter and auxiliary
word (`ucWithinCalls κ 1`). -/
theorem dualModeCRSSepEnv_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (i : Fin n) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (dualModeCRSSepEnv F d i κ z) 1 := by
  dsimp only [dualModeCRSSepEnv, queryParty]
  have hq : OracleComp.IsQueryBounded (ProbOracleComp.query
      (spec := execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
      (.inl (i, ()))) 1 :=
    OracleComp.IsCostBounded.query _
  exact (hq.bind fun r => by rcases r with _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0).mono
    (by decide)

private theorem eval_exec_fcrs_queryParty {n : ℕ} {CRS : Type} (sample : ℕ → ProbComp CRS)
    {AdvQ AdvR : Type} (S : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (pred : ℕ → CRS → Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (fun k _ => do
        let r ← queryParty i ()
        match r with
        | some crs => return pred k crs
        | none => return false) κ z).eval =
      (sample κ).eval.map (pred κ) := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : ∀ (k : (liftAdversary (S κ C)).State × CRS → PMF Bool),
      (execMachine (fcrs n sample).toProtocol S κ C).init.eval.bind k =
        (sample κ).eval.bind fun crs => ((liftAdversary (S κ C)).init).eval.bind fun u =>
          k (u, crs) := by
    intro k
    uc_norm [execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fcrs]
  erw [hinit]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  rw [Function.comp_apply,
    ← PMF.bind_const ((liftAdversary (S κ C)).init).eval (PMF.pure (pred κ crs))]
  refine congrArg (PMF.bind ((liftAdversary (S κ C)).init).eval) (funext fun u => ?_)
  have hstep : Machine.closeEval
      (((execMachine (fcrs n sample).toProtocol S κ C).handle (.inl (i, ()))).run (u, crs)) =
      PMF.pure (some crs, (u, crs)) := by
    erw [execMachine_handle_inl_of_notMem _ S κ C hi]
    uc_norm [corruptRouter_handle_inl_of_notMem _ _ hi, IdealFunctionality.toProtocol, fcrs]
    uc_norm [StateT.run]
  dsimp only [queryParty]
  erw [Machine.closeEval_runFrom_query_bind, hstep, PMF.pure_bind]
  dsimp only
  erw [Machine.closeEval_pure, PMF.pure_map]

private theorem eval_exec_fcrs_dualModeCRSSepEnv {n : ℕ} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (sample : ℕ → ProbComp CRSTriple)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (dualModeCRSSepEnv F d i) κ z).eval =
      (sample κ).eval.map fun crs =>
        @decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
          (Classical.propDecidable _) := by
  unfold dualModeCRSSepEnv
  convert eval_exec_fcrs_queryParty sample S hi
    (fun k crs => @decide (∃ x s : ZMod (F.order (d k)), crs = crsOfExponents F (d k) x s (x * s))
      (Classical.propDecidable _))
    κ z
  rename_i k opt
  cases opt with
  | none => rfl
  | some crs => exact congrArg _ (congrArg _ (Subsingleton.elim _ _))

private theorem crsOfExponents_eq_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {x s t x' s' t' : ZMod (F.order desc)} :
    crsOfExponents F desc x s t = crsOfExponents F desc x' s' t' ↔
      x = x' ∧ s = s' ∧ t = t' := by
  constructor
  · intro h
    have hh := congrArg CRSTriple.h h
    have hu := congrArg CRSTriple.u h
    have hv := congrArg CRSTriple.v h
    simp only [crsOfExponents] at hh hu hv
    exact ⟨F.smul_generator_injective desc (F.encode_injective desc hh),
      F.smul_generator_injective desc (F.encode_injective desc hu),
      F.smul_generator_injective desc (F.encode_injective desc hv)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem eval_ucDummy_dualModeCRSSepEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (aux : List Bool) :
    ucDummyGame (dualModeDDHCRSProtocol F d n) ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ =
      PMF.pure true := by
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_fcrs_dualModeCRSSepEnv F d (dualModeDDHSample F d) _ hi κ aux]
  simp only [dualModeDDHSample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  have hconst : ∀ a b : ℕ, (PMF.pure (crsOfExponents F (d κ) a b (a * b))).map (fun crs =>
      @decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
        (Classical.propDecidable _)) = PMF.pure true := fun a b => by
    rw [PMF.pure_map]
    congr 1
    exact @decide_eq_true _ (Classical.propDecidable _)
      ⟨(a : ZMod (F.order (d κ))), (b : ZMod (F.order (d κ))), rfl⟩
  simp only [hconst, PMF.bind_const]

private theorem succProb_ucMessy_dualModeCRSSepEnv_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (aux : List Bool) :
    Game.succProbability
        (ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ) ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  dsimp only [ucGame]
  rw [eval_exec_fcrs_dualModeCRSSepEnv F d (dualModeMessySample F d) S hi κ aux]
  simp only [dualModeMessySample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  rw [← Game.advantage_pure_false]
  have hfalse : PMF.pure false =
      (F.sampleExp κ (d κ)).eval.bind fun _ =>
        (F.sampleExp κ (d κ)).eval.bind fun _ => PMF.pure false := by
    simp only [PMF.bind_const]
  rw [hfalse]
  peel_binds x s
  have hadv := F.advantage_bind_sampleExp_of_eq_of_ne κ (d κ)
    ((x : ZMod (F.order (d κ))) * (s : ZMod (F.order (d κ))))
    (fun t => PMF.pure (@decide
      (∃ x' s' : ZMod (F.order (d κ)),
        crsOfExponents F (d κ) x s t = crsOfExponents F (d κ) x' s' (x' * s'))
      (Classical.propDecidable _)))
    (fun _ => PMF.pure false)
    (fun t ht => by
      congr 1
      rw [decide_eq_false_iff_not]
      rintro ⟨x', s', h⟩
      rcases (crsOfExponents_eq_iff F (d κ)).mp h with ⟨rfl, rfl, hteq⟩
      exact ht hteq)
  simpa only [PMF.bind_const] using hadv

/-- **`1`-call (`ucWithinCalls ... 1`) honest-party separation and sharpness witness**:
for every prime-order group family `F`, descriptor schedule `d`, party count `n ≥ 1`, honest party
`i ∉ C`, and **every** unbounded simulator `S`, the `1`-call environment `dualModeCRSSepEnv`
separates `dualModeDDHCRSProtocol` (accepting with probability `1`) from `dualModeMessyCRSProtocol`
with distinguishing advantage at least `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)`. In particular, no
statistical `ucWithinCalls` realization holds whenever `q ≥ 2, κ ≥ 2`. -/
theorem dualModeCRSSep_advantage_ge (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (aux : List Bool) :
    1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ≤
      Game.advantage
        (ucDummyGame (dualModeDDHCRSProtocol F d n) ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ)
        (ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ) := by
  let gD := ucDummyGame (dualModeDDHCRSProtocol F d n) ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ
  let gM := ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ
  have hgD : gD = PMF.pure true := eval_ucDummy_dualModeCRSSepEnv F d hi κ aux
  have hgM_le : Game.succProbability gM ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ :=
    succProb_ucMessy_dualModeCRSSepEnv_le F d hi S κ aux
  rw [← NNReal.coe_le_coe]
  have h1 : Pr[gD] = 1 := by simp [hgD]
  have h2 : Pr[gM] ≤ ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
    rw [← Game.coe_succProbability]
    exact NNReal.coe_le_coe.mpr hgM_le
  change _ ≤ ((Game.advantage gD gM : ℝ≥0) : ℝ)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, h1]
  rcases le_total 1 ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) with hle | hle
  · rw [tsub_eq_zero_of_le hle, NNReal.coe_zero]
    exact abs_nonneg _
  · rw [NNReal.coe_sub hle, NNReal.coe_one]
    exact (sub_le_sub_left h2 1).trans (le_abs_self _)

/-- Refutes every `ucWithinCalls` mode-switching claim with error `< 1 - (1 / q + 1 / 2 ^ κ)`
against **every** unbounded simulator `S` when `∃ i, i ∉ C` and `1 ≤ qZ`. -/
theorem dualModeCRSSep_not_ucWithinCalls (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (ε : ℕ → ℕ → ℝ≥0)
    (hκ : ∃ κ qZ, 1 ≤ qZ ∧ ε κ qZ < 1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ)) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dualModeDDHCRSProtocol F d n))
      (ucGame (dualModeMessyCRSProtocol F d n) S)
      ucWithinCalls ε := by
  intro hInd
  obtain ⟨κ, qZ, hq, hlt⟩ := hκ
  have hwithin : ucWithinCalls κ qZ ⟨C, dualModeCRSSepEnv F d i, []⟩ :=
    (dualModeCRSSepEnv_isQueryBounded F d i κ []).mono hq
  have hbd := hInd κ qZ ⟨C, dualModeCRSSepEnv F d i, []⟩ hwithin
  have hge := dualModeCRSSep_advantage_ge F d hi S κ []
  exact (hge.trans hbd).not_gt hlt

/-- Uniform strict-PPT honest-party separation environment for any fixed prime-order group
descriptor `desc : F.Desc`: queries honest party `i` once and accepts iff
`crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0`. -/
@[expose] noncomputable def dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} (i : Fin n) :
    Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  fun _ _ => do
    let r ← queryParty i ()
    match r with
    | some crs =>
        return decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)
    | none => return false

/-- `dualModeZeroEnv F desc i` is uniform strict PPT over `crsPartyPort n crsTripleDecoder` and
`dualModeCRSRoutedNetPort n`. -/
theorem isPPT_dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] (i : Fin n) :
    (dualModeZeroEnv F desc i).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) := by
  let iface := dualModeCRSWire n
  have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by polytime
  have hq := iface.isOraclePPTOn_lowerWith_query
    (query := fun _ : EnvParam => (Sum.inl (i, ()) : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit))
    (limit := EnvParam.replyBound) (.const _) (.const _) hb
  let h0 : List Bool := F.encode desc 0
  have hcheck : ComputableInPolyTime
      (fun opt : Option CRSTriple => match opt with
        | some crs => decide (crs.h = h0 ∧ crs.v = h0)
        | none => false)
      (crsPartyPort n crsTripleDecoder).reply encBool := by
    have hsome : ComputableInPolyTime
        (fun p : Option CRSTriple × CRSTriple => decide (p.2.h = h0) && decide (p.2.v = h0))
        (encProd (encSilentOption encCRSTriple) encCRSTriple) encBool := by
      polytime
    refine (ComputableInPolyTime.optionElimWithInput
      (value := _root_.id) (fallback := fun _ => false)
      (body := fun _ crs => decide (crs.h = h0) && decide (crs.v = h0))
      (by polytime) (by polytime) hsome).of_enc_eq fun opt => ?_
    cases opt with
    | none => rfl
    | some crs => simp only [Option.elim, _root_.id, Bool.decide_and]
  refine ((IsOraclePPTOn.iff_encoded.mpr hq).map hcheck).congr fun e _ o s => ?_
  apply congrArg (fun p => ProbOracleComp.runWith o p s)
  simp only [dualModeZeroEnv, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, h0]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext a
  cases a <;> rfl

private theorem eval_exec_fcrs_dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} (sample : ℕ → ProbComp CRSTriple)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (dualModeZeroEnv F desc i) κ z).eval =
      (sample κ).eval.map fun crs =>
        decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0) := by
  unfold dualModeZeroEnv
  convert eval_exec_fcrs_queryParty sample S hi
    (fun _ crs => decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)) κ z
  rename_i opt
  cases opt <;> rfl

private theorem crs_h_zero_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) :
    (crsOfExponents F desc x s t).h = F.encode desc 0 ↔ x = 0 := by
  simp only [crsOfExponents, (F.encode_injective desc).eq_iff]
  rw [← zero_smul (ZMod (F.order desc)) (F.generator desc)]
  exact (F.smul_generator_injective desc).eq_iff

private theorem crs_v_zero_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) :
    (crsOfExponents F desc x s t).v = F.encode desc 0 ↔ t = 0 := by
  simp only [crsOfExponents, (F.encode_injective desc).eq_iff]
  rw [← zero_smul (ZMod (F.order desc)) (F.generator desc)]
  exact (F.smul_generator_injective desc).eq_iff

private theorem crs_ddh_zero_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) :
    ((crsOfExponents F desc x s (x * s)).h = F.encode desc 0 ∧
      (crsOfExponents F desc x s (x * s)).v = F.encode desc 0) ↔ x = 0 := by
  rw [crs_h_zero_iff, crs_v_zero_iff]
  exact ⟨And.left, fun hx => ⟨hx, by simp [hx]⟩⟩

private noncomputable def dualModeZeroDDHPred (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) : Game :=
  (dualModeDDHSample F (fun _ => desc) κ).eval.map fun crs =>
    decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)

private noncomputable def dualModeZeroMessyPred (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) : Game :=
  (dualModeMessySample F (fun _ => desc) κ).eval.map fun crs =>
    decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)

private theorem dualModeZero_ddh_lower (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) :
    (1 : ℝ) / (F.order desc : ℝ) - ((1 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) ≤
      Pr[dualModeZeroDDHPred F desc κ] := by
  have : NeZero (F.order desc) := ⟨(F.prime_order desc).ne_zero⟩
  have hcard : Fintype.card (ZMod (F.order desc)) = F.order desc := ZMod.card _
  have hpD_eq : dualModeZeroDDHPred F desc κ =
      (F.sampleExp κ desc).eval.bind fun x =>
        PMF.pure (decide ((x : ZMod (F.order desc)) = 0)) := by
    dsimp only [dualModeZeroDDHPred, dualModeDDHSample]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun x => ?_)
    simp only [crs_ddh_zero_iff, PMF.bind_const]
  let uD : Game := (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    PMF.pure (decide (x = 0))
  have hdU : Pr[uD] = (1 : ℝ) / (F.order desc : ℝ) := by
    have h1 := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order desc))
    have hreal := congrArg ENNReal.toReal h1
    rw [hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_eq_one_div] at hreal
    simpa only [uD, eq_comm] using hreal
  have hD_close : Game.advantage (dualModeZeroDDHPred F desc κ) uD ≤ 1 / (2 : ℝ≥0) ^ κ := by
    rw [hpD_eq]
    exact F.advantage_bind_sampleExp_le κ desc
      (fun x : ZMod (F.order desc) => PMF.pure (decide (x = 0)))
  have hD_abs : |Pr[dualModeZeroDDHPred F desc κ] - Pr[uD]| ≤
      ((1 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) := by
    have h := NNReal.coe_le_coe.mpr hD_close
    rwa [Game.coe_advantage] at h
  have hD1 : Pr[uD] - Pr[dualModeZeroDDHPred F desc κ] ≤ ((1 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) :=
    (abs_le.mp (abs_sub_comm Pr[dualModeZeroDDHPred F desc κ] Pr[uD] ▸ hD_abs)).2
  linarith

private theorem dualModeZero_messy_upper (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) :
    Pr[dualModeZeroMessyPred F desc κ] ≤
      (1 : ℝ) / ((F.order desc : ℝ) ^ 2) + ((2 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) := by
  have : NeZero (F.order desc) := ⟨(F.prime_order desc).ne_zero⟩
  have hcard : Fintype.card (ZMod (F.order desc)) = F.order desc := ZMod.card _
  let uM : Game := (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t =>
      PMF.pure (decide (x = 0) && decide (t = 0))
  have hmU : Pr[uM] = (1 : ℝ) / ((F.order desc : ℝ) ^ 2) := by
    have h1 := PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true
      (PMF.uniformOfFintype (ZMod (F.order desc)))
      (PMF.uniformOfFintype (ZMod (F.order desc)))
      (0 : ZMod (F.order desc)) (0 : ZMod (F.order desc))
    change uM true = _ at h1
    rw [PMF.uniformOfFintype_apply, hcard] at h1
    ennreal_to_real at h1
    simpa only [one_div, sq, mul_inv] using h1
  have hpM_eq : dualModeZeroMessyPred F desc κ =
      (F.sampleExp κ desc).eval.bind fun x =>
        (F.sampleExp κ desc).eval.bind fun t =>
          PMF.pure (decide ((x : ZMod (F.order desc)) = 0) &&
            decide ((t : ZMod (F.order desc)) = 0)) := by
    dsimp only [dualModeZeroMessyPred, dualModeMessySample]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun x => ?_)
    simp only [crs_h_zero_iff, crs_v_zero_iff, PMF.bind_const, Bool.decide_and]
  have hM_close : Game.advantage (dualModeZeroMessyPred F desc κ) uM ≤ 2 / (2 : ℝ≥0) ^ κ := by
    rw [hpM_eq]
    exact F.advantage_bind_sampleExp_pair_le κ desc
      (fun x t : ZMod (F.order desc) => PMF.pure (decide (x = 0) && decide (t = 0)))
  have hM_abs : |Pr[dualModeZeroMessyPred F desc κ] - Pr[uM]| ≤
      ((2 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) := by
    have h := NNReal.coe_le_coe.mpr hM_close
    rwa [Game.coe_advantage] at h
  have hM1 : Pr[dualModeZeroMessyPred F desc κ] - Pr[uM] ≤ ((2 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) :=
    (abs_le.mp hM_abs).2
  linarith

/-- Concrete distinguishing advantage lower bound for `dualModeZeroEnv F desc i` on a constant
group schedule `fun _ => desc` against **every** simulator `S`. -/
theorem dualModeZero_advantage_ge (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) (κ : ℕ) :
    ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ ≤
      Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F (fun _ => desc) n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F (fun _ => desc) n)
          S C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ) := by
  have hD_exec : Computational.sampled
      (exec (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ = dualModeZeroDDHPred F desc κ := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_fcrs_dualModeZeroEnv F desc _ _ hi, dualModeZeroDDHPred]
  have hM_exec : Computational.sampled
      (exec (dualModeMessyCRSProtocol F (fun _ => desc) n)
        S C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ = dualModeZeroMessyPred F desc κ := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_fcrs_dualModeZeroEnv F desc _ _ hi, dualModeZeroMessyPred]
  rw [hD_exec, hM_exec, ← NNReal.coe_le_coe]
  have hqpos : (0 : ℝ) < (F.order desc : ℝ) := Nat.cast_pos.mpr (F.prime_order desc).pos
  have hqge1 : 1 ≤ F.order desc := (F.prime_order desc).one_le
  have hdiff : (((F.order desc - 1 : ℕ) : ℝ) / (F.order desc : ℝ) ^ 2) =
      1 / (F.order desc : ℝ) - 1 / (F.order desc : ℝ) ^ 2 := by
    rw [Nat.cast_sub hqge1, Nat.cast_one]
    field_simp
  have hD1 := dualModeZero_ddh_lower F desc κ
  have hM1 := dualModeZero_messy_upper F desc κ
  have h3 : ((3 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) =
      ((1 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) + ((2 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) := by
    push_cast; ring
  have hgap : ((F.order desc - 1 : ℕ) : ℝ) / (F.order desc : ℝ) ^ 2 -
        ((3 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) ≤
      |Pr[dualModeZeroDDHPred F desc κ] - Pr[dualModeZeroMessyPred F desc κ]| :=
    (by linarith : ((F.order desc - 1 : ℕ) : ℝ) / (F.order desc : ℝ) ^ 2 -
        ((3 / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) ≤
        Pr[dualModeZeroDDHPred F desc κ] - Pr[dualModeZeroMessyPred F desc κ]).trans
      (le_abs_self _)
  change _ ≤ ((Game.advantage (dualModeZeroDDHPred F desc κ)
    (dualModeZeroMessyPred F desc κ) : ℝ≥0) : ℝ)
  rw [Game.coe_advantage]
  rcases le_total (((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2)
      (3 / (2 : ℝ≥0) ^ κ) with hle | hle
  · rw [tsub_eq_zero_of_le hle, NNReal.coe_zero]
    exact abs_nonneg _
  · rw [NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_natCast]
    exact hgap

private theorem dualModeZero_gap_pos (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    (0 : ℝ≥0) < ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 := by
  have h2 : 2 ≤ F.order desc := (F.prime_order desc).two_le
  have hnum : (0 : ℝ≥0) < ((F.order desc - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast (by omega : 0 < F.order desc - 1)
  have hden : (0 : ℝ≥0) < (F.order desc : ℝ≥0) ^ 2 := by positivity
  exact div_pos hnum hden

private theorem dualModeZero_eventually_ge_half (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    ∃ K : ℕ, ∀ κ ≥ K,
      (((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2) / 2 ≤
        ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ := by
  set δ : ℝ≥0 := ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2
  have hδ : 0 < δ := dualModeZero_gap_pos F desc
  have hlim := (negligible_const_div_two_pow 3) 0
  simp only [pow_zero, one_mul, Nat.cast_ofNat] at hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (half_pos hδ)))
  refine ⟨K, fun κ hκ => ?_⟩
  rw [le_tsub_iff_right ((hK κ hκ).le.trans (half_le_self (by positivity)))]
  calc δ / 2 + 3 / (2 : ℝ≥0) ^ κ ≤ δ / 2 + δ / 2 := add_le_add le_rfl (hK κ hκ).le
    _ = δ := add_halves δ

private theorem dualModeZero_not_ddh (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) :
    ¬ F.DDH (fun _ => PMF.pure desc) := by
  intro hddh
  set δ : ℝ≥0 := ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2
  have hδ : 0 < δ := dualModeZero_gap_pos F desc
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hDlim := hddh (dualModeCRSDistinguisher F C (dualModeZeroEnv F desc i) draw)
    (isPPT_dualModeCRSDistinguisher F C (isPPT_dualModeZeroEnv F desc i) hdraw) 0
  have h5lim := (negligible_const_div_two_pow 5) 0
  simp only [pow_zero, one_mul] at hDlim
  simp only [pow_zero, one_mul, Nat.cast_ofNat] at h5lim
  have hq4 : 0 < δ / 4 := div_pos hδ (by norm_num)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (hDlim.eventually (Iio_mem_nhds hq4))
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (h5lim.eventually (Iio_mem_nhds hq4))
  obtain ⟨K3, hK3⟩ := dualModeZero_eventually_ge_half F desc
  let κ := max K1 (max K2 K3)
  have hge : δ / 2 ≤ Game.advantage
      (Computational.sampled (exec (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (dualModeZeroEnv F desc i)) draw κ)
      (Computational.sampled (exec (dualModeMessyCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (dualModeZeroEnv F desc i)) draw κ) :=
    (hK3 κ ((le_max_right K2 K3).trans (le_max_right K1 _))).trans
      (dualModeZero_advantage_ge F desc hi _ κ)
  have hbd := (advantage_dualModeCRS_dummy_le F (fun _ => desc) C (dualModeZeroEnv F desc i)
    draw κ).trans_lt (add_lt_add (hK1 κ (le_max_left _ _))
      (hK2 κ ((le_max_left K2 K3).trans (le_max_right K1 _))))
  have hlt : δ / 4 + δ / 4 = δ / 2 := by ring
  exact (hge.trans_lt (hlt ▸ hbd)).false

/-- **Concrete polynomial-time `RuntimeBudget` separation, non-vacuity, and DDH-failure witness**:
for any prime-order group family `F`, any fixed descriptor `desc : F.Desc`, any `n ≥ 1`, and any
honest party `i ∉ C`, `dualModeZeroEnv F desc i` runs in `WithinRuntime` along a
`RuntimeBudget.IsPolynomial` schedule `budget` covering `dualModeCRSReplyCap`, attains advantage at
least `((F.order desc - 1) : ℝ≥0) / (F.order desc) ^ 2 - 3 / 2 ^ κ` against every simulator `S`,
and refutes `ConcreteWitness`, `ConcreteEmulates`, `Witness`, `EmulatesOn`, and
`F.DDH (fun _ => PMF.pure desc)`. -/
theorem dualModeZero_runtime_separation (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) :
    let d : ℕ → F.Desc := fun _ => desc
    let draw : Computational.Sampler := fun _ => pure []
    let Z := dualModeZeroEnv F desc i
    let gap : ℕ → ℝ≥0 := fun κ =>
      ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n) ∧
      IsPPTOn encUnary encBits draw ∧
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, dualModeCRSReplyCap F (d κ) ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime (crsPartyPort n crsTripleDecoder)
        (dualModeCRSRoutedNetPort n) κ (budget κ) Z draw) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple)) (κ : ℕ),
        gap κ ≤
          Game.advantage
            (Computational.sampled (exec (dualModeDDHCRSProtocol F d n)
              (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
              C Z) draw κ)
            (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) S C Z) draw κ)) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple))
          (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < gap κ) →
        ¬ Computational.ConcreteWitness
          (dualModeCRSRuntimeSource F d n (dualModeCRSRoutedNetPort n))
          (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S Φ ε) ∧
      (∀ (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < gap κ) →
        ¬ Computational.ConcreteEmulates
          (dualModeCRSRuntimeSource F d n (dualModeCRSRoutedNetPort n))
          (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) Φ ε) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple)),
        ¬ Computational.Witness (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
          (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
          (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S) ∧
      ¬ Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
        (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
        (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) ∧
      ¬ F.DDH (fun _ => PMF.pure desc) := by
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hZ : (dualModeZeroEnv F desc i).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) := isPPT_dualModeZeroEnv F desc i
  have hcapPoly : PolynomiallyBounded fun κ => dualModeCRSReplyCap F desc :=
    polynomiallyBounded_dualModeCRSReplyCap F (.const desc)
  obtain ⟨budget, hpoly, hcap, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw _ hcapPoly
  have hnotCW : ∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
      (RoutedNetR CRSTriple CRSTriple))
      (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
      (ε : ℕ → Computational.RuntimeBudget → ℝ≥0),
      (∃ κ, ε κ (budget κ) <
        ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ) →
      ¬ Computational.ConcreteWitness
        (dualModeCRSRuntimeSource F (fun _ => desc) n (dualModeCRSRoutedNetPort n))
        (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
        (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dualModeMessyCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S Φ ε := by
    rintro S Φ ε ⟨κ, hlt⟩ hw
    have hbd := hw.bound κ (budget κ) C (dualModeZeroEnv F desc i) draw
      ⟨(dualModeCRSSource_tests_dummy n C hZ).2, hcap κ, hrun κ⟩
    exact ((dualModeZero_advantage_ge F desc hi S κ).trans hbd).not_gt hlt
  have hnotW : ∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
      (RoutedNetR CRSTriple CRSTriple)),
      ¬ Computational.Witness (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
        (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
        (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dualModeMessyCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S := by
    intro S hW
    obtain ⟨K1, hK1⟩ := dualModeZero_eventually_ge_half F desc
    have hlim := hW.close C (dualModeZeroEnv F desc i)
      (dualModeCRSSource_tests_dummy n C hZ) draw hdraw 0
    simp only [pow_zero, one_mul] at hlim
    obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Iio_mem_nhds (half_pos (dualModeZero_gap_pos F desc))))
    exact (hK2 (max K1 K2) (le_max_right _ _)).not_ge
      ((hK1 (max K1 K2) (le_max_left _ _)).trans
        (dualModeZero_advantage_ge F desc hi S (max K1 K2)))
  refine ⟨budget, hZ, hdraw, hpoly, hcap, hrun, dualModeZero_advantage_ge F desc hi,
    hnotCW, ?_, hnotW, ?_, dualModeZero_not_ddh F desc hi⟩
  · intro Φ ε hlt hEm
    obtain ⟨S, wS⟩ := hEm _ (dualModeCRSSource_eligible_dummy n)
    exact hnotCW S Φ ε hlt wS
  · intro hEm
    obtain ⟨S, wS⟩ := hEm _ (dualModeCRSSource_eligible_dummy n)
    exact hnotW S wS

end Cslib.Crypto.Protocols.UC
