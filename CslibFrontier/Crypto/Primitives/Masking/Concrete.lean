/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.Masking.Basic
public import CslibFrontier.Crypto.Primitives.Masking.Composition
public import CslibFrontier.Crypto.Primitives.Masking.ISW
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Concrete Probing-Security Games, Transfers, and Separations for Masking

Packages the non-adaptive, glitch-free probing-security, non-interference, composition, and ISW
masking theorems from `CslibFrontier/Crypto/Primitives/Masking/Basic.lean`,
`CslibFrontier/Crypto/Primitives/Masking/Composition.lean`, and
`CslibFrontier/Crypto/Primitives/Masking/ISW.lean` into resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` games, structural
transfers, concrete ISW instantiations, and sharpness separations (`#4088`, `#18294`):

* **Non-adaptive probing games (`UnaryProbeAdversary`, `BinaryProbeAdversary`):**
  `unaryProbeRealGame` / `unaryProbeIdealGame` and `binaryProbeRealGame` / `binaryProbeIdealGame`,
  lifting `CloseTo` bounds and characterizing `IsTProbingSecure` exactly via
  `WithinUnaryProbeBound` / `WithinBinaryProbeBound`.
* **Sharing-simulation games (`t`-NI, `t`-SNI, `t`-PINI):**
  `unarySharingRealGame` / `unarySharingIdealGame` and `binarySharingRealGame` /
  `binarySharingIdealGame`, with error-preserving reductions `probeToSharingAdv` /
  `binProbeToSharingAdv` via `encodeSecret_map_restrict`.
* **Compositional transfers and guessing bounds:** `seq`, `fanoutWithRefresh`, `diag`,
  `wireBinary`, and exact `|F n|⁻¹` uniform-secret `Game.SuccWithin` bounds.
* **Concrete ISW bounds and sharpness separations:** `maskedAdd`, `iswRefresh`, `iswMul`, and
  `iswSquare`, plus `(d + 1)`-share output/input breaks, deterministic-sharing `1`-probe breaks,
  `brokenMul`, `idGadget` `t`-PINI vs `t`-SNI separation, and `(2 ^ d)⁻¹` /
  `2⁻¹ + (2 ^ (d + 1))⁻¹` breaks on unrefreshed `(iswMul (ZMod 2) d).diag` and
  `(iswMul (ZMod 2) d).fanoutWithRefresh (idGadget (ZMod 2) d)`.

## Main definitions

* Non-adaptive probing & sharing games (`UnaryProbeAdversary`, `BinaryProbeAdversary`,
  `unaryProbeRealGame`, `unaryProbeIdealGame`, `binaryProbeRealGame`, `binaryProbeIdealGame`,
  `WithinUnaryProbeBound`, `WithinBinaryProbeBound`, `unaryProbePointAdv`, `binaryProbePointAdv`,
  `UnarySharingAdversary`, `BinarySharingAdversary`, `unarySharingRealGame`,
  `unarySharingIdealGame`, `binarySharingRealGame`, `binarySharingIdealGame`,
  `WithinUnarySharingBound`, `WithinBinarySharingBound`, `probeToSharingAdv`,
  `binProbeToSharingAdv`, `unarySharingDetAdv`).
* Uniform-secret guessing & separations (`UnaryProbeGuessAdversary`,
  `BinaryProbeGuessAdversary`, `unaryProbeGuessGame`, `binaryProbeGuessGame`,
  `unaryProbeGuessPointAdv`, `binaryProbeGuessPointAdv`, `diagBadProbes`, `diagBadTest`).

## Main results

* Characterizations & reductions: `UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin`,
  `BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin`,
  `unaryProbe_indistinguishableWithin_of_sharingSim`,
  `binaryProbe_indistinguishableWithin_of_sharingSim`,
  `unarySharing_indistinguishableWithin_of_isTSNI`,
  `unarySharing_indistinguishableWithin_of_isTPINI`,
  `binarySharing_indistinguishableWithin_of_isTSNI`,
  `binarySharing_indistinguishableWithin_of_isTPINI`.
* Composition & ISW: `diag_unarySharing_of_sharingSim`, `diag_tPINI_indistinguishableWithin`,
  `seq_unaryProbe_indistinguishableWithin_of_isTNI`,
  `seq_tSNI_indistinguishableWithin_of_isTNI_isTSNI`,
  `seq_tSNI_indistinguishableWithin_of_isTSNI_isTNI`, `seq_tPINI_indistinguishableWithin`,
  `fanoutWithRefresh_tSNI_indistinguishableWithin`, `wireBinary_tPINI_indistinguishableWithin`,
  `wireBinary_tSNI_indistinguishableWithin`, `succWithin_unaryProbeGuess_of_isTProbingSecure`,
  `succWithin_binaryProbeGuess_of_isTProbingSecure`, `maskedAdd_tPINI_indistinguishableWithin`,
  `iswRefresh_tSNI_indistinguishableWithin`, `iswMul_tSNI_indistinguishableWithin`,
  `iswSquare_concrete_security`.
* Sharpness separations: `not_indistinguishableWithin_unaryProbe_fullOut`,
  `not_succWithin_unaryProbeGuess_fullOut`, `not_indistinguishableWithin_binaryProbe_fullOut`,
  `not_succWithin_binaryProbeGuess_fullOut`, `not_indistinguishableWithin_unaryProbe_fullIn`,
  `not_indistinguishableWithin_binaryProbe_fullIn`, `advantage_unarySharing_singleIn_eq_one`,
  `not_indistinguishableWithin_brokenMul`, `not_succWithin_brokenMulGuess`,
  `not_indistinguishableWithin_idGadget_tSNI`, `card_diagBadProbes_le`,
  `advantage_iswMul_diag_zmod2_eq`, `not_indistinguishableWithin_iswMul_diag_zmod2`,
  `advantage_fanoutWithId_iswMul_zmod2_eq`, `succProbability_iswMul_diag_guess_zmod2`,
  `not_succWithin_iswMul_diag_guess_zmod2`.

## References

* Y. Ishai, A. Sahai, and D. Wagner, *Private Circuits: Securing Hardware against Probing
  Attacks*, CRYPTO 2003.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, and R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers and F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete Non-Adaptive Probing Games (`Unary` and `Binary`) -/

/-- Non-adaptive unary probing adversary: fixes `(intProbes n, outProbes n)`, samples a secret,
and outputs a Boolean guess given `(s, view)`. -/
structure UnaryProbeAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over challenge secrets at security parameter `n`. -/
  chooseSecret : ∀ n, PMF (F n)
  /-- Randomized Boolean distinguisher given the challenge secret and probe view. -/
  distinguish : ∀ n, F n → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Non-adaptive binary probing adversary: fixes `(intProbes n, outProbes n)`, samples a secret
pair, and outputs a Boolean guess given `((s₁, s₂), view)`. -/
structure BinaryProbeAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over challenge secret pairs at security parameter `n`. -/
  chooseSecrets : ∀ n, PMF (F n × F n)
  /-- Randomized Boolean distinguisher given the challenge secret pair and probe view. -/
  distinguish : ∀ n, F n × F n → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Real concrete non-adaptive probing game for a unary gadget `G` on `encodeSecret`. -/
@[expose] noncomputable def unaryProbeRealGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (adv : UnaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecret n).bind fun s =>
    ((encodeSecret (d n) s).bind ((G n).observe (adv.intProbes n) (adv.outProbes n))).bind
      (adv.distinguish n s)

/-- Ideal concrete probing game for a unary simulator `sim` depending only on `(O_int, O_out)`. -/
@[expose] noncomputable def unaryProbeIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (adv : UnaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecret n).bind fun s =>
    (sim n (adv.intProbes n) (adv.outProbes n)).bind (adv.distinguish n s)

/-- Real concrete non-adaptive probing game for a binary gadget `G` on `encodeSecret`. -/
@[expose] noncomputable def binaryProbeRealGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (adv : BinaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecrets n).bind fun ss =>
    ((encodeSecret (d n) ss.1).bind fun a =>
      (encodeSecret (d n) ss.2).bind ((G n).observe (adv.intProbes n) (adv.outProbes n) a)).bind
      (adv.distinguish n ss)

/-- Ideal concrete probing game for a binary simulator `sim` depending only on `(O_int, O_out)`. -/
@[expose] noncomputable def binaryProbeIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (adv : BinaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecrets n).bind fun ss =>
    (sim n (adv.intProbes n) (adv.outProbes n)).bind (adv.distinguish n ss)

/-- Canonical admissibility predicate bounding total non-adaptive unary probes by `t n`. -/
@[expose] def WithinUnaryProbeBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : UnaryProbeAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

/-- Canonical admissibility predicate bounding total non-adaptive binary probes by `t n`. -/
@[expose] def WithinBinaryProbeBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : BinaryProbeAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

/-- Pointwise unary probing adversary fixed at `n₀`, probing `(O_int, O_out)` on `s₀` with `D`. -/
@[expose] noncomputable def unaryProbePointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)] (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    UnaryProbeAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  chooseSecret m := if hm : m = n₀ then hm.symm ▸ PMF.pure s₀ else PMF.pure 0
  distinguish m := if hm : m = n₀ then by subst hm; exact fun _ v => PMF.pure (D
    ⟨fun i => v.internal ⟨i.val, by simp [i.property]⟩,
      fun i => v.output ⟨i.val, by simp [i.property]⟩⟩) else fun _ _ => PMF.pure false

/-- Pointwise binary probing adversary fixed at `n₀`, probing `(O_int, O_out)` on `(s₀, s₂)`. -/
@[expose] noncomputable def binaryProbePointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)] (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    BinaryProbeAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  chooseSecrets m := if hm : m = n₀ then hm.symm ▸ PMF.pure (s₀, s₂) else PMF.pure (0, 0)
  distinguish m := if hm : m = n₀ then by subst hm; exact fun _ v => PMF.pure (D
    ⟨fun i => v.internal ⟨i.val, by simp [i.property]⟩,
      fun i => v.output ⟨i.val, by simp [i.property]⟩⟩) else fun _ _ => PMF.pure false

private theorem probe_point_cast_congr {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    {O' : Finset (Wire n₀)} {P' : Finset (Fin (d n₀ + 1))}
    (hO : O' = O_int) (hP : P' = O_out) (μ : ∀ O P, PMF (ProbeView (F n₀) O P))
    (g : ProbeView (F n₀) O_int O_out → Game) :
    (μ O' P').bind (fun v => g ⟨fun i => v.internal ⟨i.val, hO ▸ i.property⟩,
      fun i => v.output ⟨i.val, hP ▸ i.property⟩⟩) =
      (μ O_int O_out).bind g := by
  subst hO hP
  rfl

private theorem unaryProbeRealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) (O_int : Finset (Wire n₀))
    (O_out : Finset (Fin (d n₀ + 1))) (s : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s D) n₀ =
      ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).map D := by
  simp only [unaryProbeRealGame, unaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    PMF.bind_bind, ← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
    probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
      (fun O P => (G n₀).observe O P a) (PMF.pure ∘ D)

private theorem unaryProbeIdealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)]
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    unaryProbeIdealGame sim (unaryProbePointAdv n₀ O_int O_out s D) n₀ =
      (sim n₀ O_int O_out).map D := by
  simp only [unaryProbeIdealGame, unaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    ← PMF.bind_pure_comp]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp) (sim n₀) (PMF.pure ∘ D)

private theorem binaryProbeRealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) (O_int : Finset (Wire n₀))
    (O_out : Finset (Fin (d n₀ + 1))) (s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀ =
      ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).map D := by
  simp only [binaryProbeRealGame, binaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    PMF.bind_bind, ← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (G n₀).observe O P a b) (PMF.pure ∘ D)

private theorem binaryProbeIdealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)]
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    binaryProbeIdealGame sim (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀ =
      (sim n₀ O_int O_out).map D := by
  simp only [binaryProbeIdealGame, binaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    ← PMF.bind_pure_comp]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp) (sim n₀) (PMF.pure ∘ D)

/-- Lift a pointwise `CloseTo` bound for a unary simulator `sim` into
`Game.IndistinguishableWithin`. -/
theorem unaryProbe_indistinguishableWithin_of_closeTo {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (t : ℕ → ℕ) (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → ℝ≥0)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n)
    (hclose : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      O_int.card + O_out.card ≤ t n → ∀ s : F n,
        CloseTo ((encodeSecret (d n) s).bind ((G n).observe O_int O_out))
          (sim n O_int O_out) (ε n)) :
    Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within
      (fun n _ => ε n) := fun n r adv hadv =>
  Game.advantage_bind_le_nnreal (adv.chooseSecret n) _ _ fun s =>
    Game.advantage_bind_le_of_closeTo
      (hclose n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv) s) (adv.distinguish n s)

/-- Lift a pointwise `CloseTo` bound for binary simulator `sim` into `Game.IndistinguishableWithin`.
-/
theorem binaryProbe_indistinguishableWithin_of_closeTo {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (t : ℕ → ℕ) (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → ℝ≥0)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n)
    (hclose : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      O_int.card + O_out.card ≤ t n → ∀ s₁ s₂ : F n,
        CloseTo ((encodeSecret (d n) s₁).bind fun a =>
            (encodeSecret (d n) s₂).bind ((G n).observe O_int O_out a))
          (sim n O_int O_out) (ε n)) :
    Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within
      (fun n _ => ε n) := fun n r adv hadv =>
  Game.advantage_bind_le_nnreal (adv.chooseSecrets n) _ _ fun ss =>
    Game.advantage_bind_le_of_closeTo
      (hclose n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv) ss.1 ss.2)
      (adv.distinguish n ss)

/-- Lift `∀ n, (G n).IsTProbingSecure (t n)` into a simulator with `0`-error
`Game.IndistinguishableWithin` over any `Within` enforcing `≤ t n`. -/
theorem unaryProbe_indistinguishableWithin_of_isTProbingSecure {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTProbingSecure (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within
        (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    unaryProbe_indistinguishableWithin_of_closeTo G _ t Within (fun _ => 0) hbound
      fun n O_int O_out hle s => by
        simp only [hle, ↓reduceDIte]
        rw [Classical.choose_spec (hsec n O_int O_out hle) s]
        exact CloseTo.refl _⟩

/-- Lift `∀ n, (G n).IsTProbingSecure (t n)` for binary gadgets into a simulator with `0`-error
`Game.IndistinguishableWithin`. -/
theorem binaryProbe_indistinguishableWithin_of_isTProbingSecure {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTProbingSecure (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within
        (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    binaryProbe_indistinguishableWithin_of_closeTo G _ t Within (fun _ => 0) hbound
      fun n O_int O_out hle s₁ s₂ => by
        simp only [hle, ↓reduceDIte]
        rw [Classical.choose_spec (hsec n O_int O_out hle) s₁ s₂]
        exact CloseTo.refl _⟩

/-- Exact characterization of `UnaryGadget.IsTProbingSecure` as `0`-error
`Game.IndistinguishableWithin` over `WithinUnaryProbeBound`. -/
theorem UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    {F Wire : ℕ → Type} {d : ℕ → ℕ} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ) :
    (∀ n, (G n).IsTProbingSecure (t n)) ↔
      ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
          PMF (ProbeView (F n) O_int O_out),
        Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim)
          (WithinUnaryProbeBound t) (fun _ _ => 0) := by
  refine ⟨fun h => unaryProbe_indistinguishableWithin_of_isTProbingSecure G t
    (WithinUnaryProbeBound t) h fun _ _ _ hle => hle, fun ⟨sim, hsim⟩ n O_int O_out hle =>
    ⟨sim n O_int O_out, fun s => by
      rw [← closeTo_zero_iff]
      refine Game.closeTo_iff_forall_advantage_map_le.mpr fun D => ?_
      have hadv := hsim n () (unaryProbePointAdv n O_int O_out s D)
        (by simpa [WithinUnaryProbeBound, unaryProbePointAdv] using hle)
      rwa [unaryProbeRealGame_pointAdv, unaryProbeIdealGame_pointAdv] at hadv⟩⟩

/-- Exact characterization of `BinaryGadget.IsTProbingSecure` as `0`-error
`Game.IndistinguishableWithin` over `WithinBinaryProbeBound`. -/
theorem BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    {F Wire : ℕ → Type} {d : ℕ → ℕ} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ) :
    (∀ n, (G n).IsTProbingSecure (t n)) ↔
      ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
          PMF (ProbeView (F n) O_int O_out),
        Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim)
          (WithinBinaryProbeBound t) (fun _ _ => 0) := by
  refine ⟨fun h => binaryProbe_indistinguishableWithin_of_isTProbingSecure G t
    (WithinBinaryProbeBound t) h fun _ _ _ hle => hle, fun ⟨sim, hsim⟩ n O_int O_out hle =>
    ⟨sim n O_int O_out, fun s₁ s₂ => by
      rw [← closeTo_zero_iff]
      refine Game.closeTo_iff_forall_advantage_map_le.mpr fun D => ?_
      have hadv := hsim n () (binaryProbePointAdv n O_int O_out s₁ s₂ D)
        (by simpa [WithinBinaryProbeBound, binaryProbePointAdv] using hle)
      rwa [binaryProbeRealGame_pointAdv, binaryProbeIdealGame_pointAdv] at hadv⟩⟩

/-! ### 2. Concrete Sharing-Simulation Games (`t`-NI, `t`-SNI, `t`-PINI) and Probing Reductions -/

/-- Sharing-simulation adversary against a unary gadget family `G`. -/
structure UnarySharingAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over input sharings at security parameter `n`. -/
  chooseSharing : ∀ n, PMF (Sharing (F n) (d n))
  /-- Randomized Boolean distinguisher given the input sharing and probe view. -/
  distinguish : ∀ n, Sharing (F n) (d n) → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Sharing-simulation adversary against a binary gadget family `G`. -/
structure BinarySharingAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over pairs of input sharings at security parameter `n`. -/
  chooseSharings : ∀ n, PMF (Sharing (F n) (d n) × Sharing (F n) (d n))
  /-- Randomized Boolean distinguisher given the input sharing pair and probe view. -/
  distinguish : ∀ n, Sharing (F n) (d n) × Sharing (F n) (d n) →
    ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Real concrete sharing-simulation experiment for a unary gadget family `G`. -/
@[expose] noncomputable def unarySharingRealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (adv : UnarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharing n).bind fun a =>
    ((G n).observe (adv.intProbes n) (adv.outProbes n) a).bind (adv.distinguish n a)

/-- Ideal unary sharing-simulation experiment using index selector `selI` and simulator `sim`. -/
@[expose] noncomputable def unarySharingIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out))
    (adv : UnarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharing n).bind fun a =>
    (sim n (adv.intProbes n) (adv.outProbes n)
      ((selI n (adv.intProbes n) (adv.outProbes n)).restrict a)).bind (adv.distinguish n a)

/-- Real concrete sharing-simulation experiment for a binary gadget family `G`. -/
@[expose] noncomputable def binarySharingRealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (adv : BinarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharings n).bind fun ab =>
    ((G n).observe (adv.intProbes n) (adv.outProbes n) ab.1 ab.2).bind (adv.distinguish n ab)

/-- Ideal binary sharing-simulation experiment using selectors `(selIa, selIb)` and `sim`. -/
@[expose] noncomputable def binarySharingIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    (adv : BinarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharings n).bind fun ab =>
    (sim n (adv.intProbes n) (adv.outProbes n)
      ((selIa n (adv.intProbes n) (adv.outProbes n)).restrict ab.1)
      ((selIb n (adv.intProbes n) (adv.outProbes n)).restrict ab.2)).bind (adv.distinguish n ab)

/-- Canonical admissibility predicate bounding total probes in `UnarySharingAdversary` by `t n`. -/
@[expose] def WithinUnarySharingBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : UnarySharingAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

/-- Canonical admissibility predicate bounding total probes in `BinarySharingAdversary` by `t n`. -/
@[expose] def WithinBinarySharingBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : BinarySharingAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

/-- Reduction embedding a `UnaryProbeAdversary` into `UnarySharingAdversary` via `encodeSecret`. -/
@[expose] noncomputable def probeToSharingAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (adv : UnaryProbeAdversary F Wire d) : UnarySharingAdversary F Wire d where
  intProbes := adv.intProbes
  outProbes := adv.outProbes
  chooseSharing n := (adv.chooseSecret n).bind (encodeSecret (d n))
  distinguish n a view := adv.distinguish n (decode a) view

/-- Reduction embedding a `BinaryProbeAdversary` into `BinarySharingAdversary`. -/
@[expose] noncomputable def binProbeToSharingAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (adv : BinaryProbeAdversary F Wire d) : BinarySharingAdversary F Wire d where
  intProbes := adv.intProbes
  outProbes := adv.outProbes
  chooseSharings n := (adv.chooseSecrets n).bind fun ss =>
    (encodeSecret (d n) ss.1).bind fun a => (encodeSecret (d n) ss.2).map (a, ·)
  distinguish n ab view := adv.distinguish n (decode ab.1, decode ab.2) view

/-- **Concrete `t`-NI-to-probing reduction (unary)**: `ε`-sharing-simulation with `|selI| ≤ d n`
transfers to `t`-probing `Game.IndistinguishableWithin` with the same error `ε`. -/
theorem unaryProbe_indistinguishableWithin_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out))
    {ShareWithin : ℕ → SourceResource → UnarySharingAdversary F Wire d → Prop}
    {ProbeWithin : ℕ → TargetResource → UnaryProbeAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hShare : Game.IndistinguishableWithin (unarySharingRealGame G)
      (unarySharingIdealGame selI sim) ShareWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hSel : ∀ n r adv, ProbeWithin n r adv →
      (selI n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hWithin : ∀ n r adv (sadv : UnarySharingAdversary F Wire d), ProbeWithin n r adv →
      sadv.intProbes n = adv.intProbes n → sadv.outProbes n = adv.outProbes n →
      ShareWithin n (mapRes n r) sadv) :
    Game.IndistinguishableWithin (unaryProbeRealGame G)
      (unaryProbeIdealGame fun n O_int O_out =>
        (PMF.uniformOfFintype ((i : selI n O_int O_out) → F n)).bind (sim n O_int O_out))
      ProbeWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hShare
    probeToSharingAdv mapRes (fun _ _ => 1) (fun _ _ => 0)
    (fun n r adv hadv => hWithin n r adv _ hadv rfl rfl) fun n r adv hadv => by
      have hreal : unaryProbeRealGame G adv n =
          unarySharingRealGame G (probeToSharingAdv adv) n := by
        simp only [unaryProbeRealGame, unarySharingRealGame, probeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ =>
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [decode_encodeSecret ha]
      have hideal : unaryProbeIdealGame (fun n O_int O_out =>
          (PMF.uniformOfFintype ((i : selI n O_int O_out) → F n)).bind (sim n O_int O_out)) adv n =
          unarySharingIdealGame selI sim (probeToSharingAdv adv) n := by
        simp only [unaryProbeIdealGame, unarySharingIdealGame, probeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
        rw [← encodeSecret_map_restrict (hSel n r adv hadv) s, PMF.bind_map]
        dsimp only [Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [decode_encodeSecret ha]
      rw [hreal, hideal, one_mul, add_zero]

/-- **Concrete `t`-NI-to-probing reduction (binary)**: `ε`-sharing-simulation with both selector
sets `≤ d n` transfers to `t`-probing `Game.IndistinguishableWithin` with the same error `ε`. -/
theorem binaryProbe_indistinguishableWithin_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    {ShareWithin : ℕ → SourceResource → BinarySharingAdversary F Wire d → Prop}
    {ProbeWithin : ℕ → TargetResource → BinaryProbeAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hShare : Game.IndistinguishableWithin (binarySharingRealGame G)
      (binarySharingIdealGame selIa selIb sim) ShareWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hSelA : ∀ n r adv, ProbeWithin n r adv →
      (selIa n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hSelB : ∀ n r adv, ProbeWithin n r adv →
      (selIb n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hWithin : ∀ n r adv (sadv : BinarySharingAdversary F Wire d), ProbeWithin n r adv →
      sadv.intProbes n = adv.intProbes n → sadv.outProbes n = adv.outProbes n →
      ShareWithin n (mapRes n r) sadv) :
    Game.IndistinguishableWithin (binaryProbeRealGame G)
      (binaryProbeIdealGame fun n O_int O_out =>
        (PMF.uniformOfFintype ((i : selIa n O_int O_out) → F n)).bind fun aI =>
          (PMF.uniformOfFintype ((i : selIb n O_int O_out) → F n)).bind (sim n O_int O_out aI))
      ProbeWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hShare
    binProbeToSharingAdv mapRes (fun _ _ => 1) (fun _ _ => 0)
    (fun n r adv hadv => hWithin n r adv _ hadv rfl rfl) fun n r adv hadv => by
      have hreal : binaryProbeRealGame G adv n =
          binarySharingRealGame G (binProbeToSharingAdv adv) n := by
        simp only [binaryProbeRealGame, binarySharingRealGame, binProbeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ss _ =>
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        simp only [PMF.bind_map, Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
        rw [decode_encodeSecret ha, decode_encodeSecret hb]
      have hideal : binaryProbeIdealGame (fun n O_int O_out =>
          (PMF.uniformOfFintype ((i : selIa n O_int O_out) → F n)).bind fun aI =>
            (PMF.uniformOfFintype ((i : selIb n O_int O_out) → F n)).bind (sim n O_int O_out aI))
          adv n = binarySharingIdealGame selIa selIb sim (binProbeToSharingAdv adv) n := by
        simp only [binaryProbeIdealGame, binarySharingIdealGame, binProbeToSharingAdv,
          PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ss _ => ?_
        rw [← encodeSecret_map_restrict (hSelA n r adv hadv) ss.1, PMF.bind_map]
        dsimp only [Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [← encodeSecret_map_restrict (hSelB n r adv hadv) ss.2]
        simp only [PMF.bind_map, Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
        rw [decode_encodeSecret ha, decode_encodeSecret hb]
      rw [hreal, hideal, one_mul, add_zero]

private theorem unarySharing_indistinguishableWithin_of_eq {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out))
    (t : ℕ → ℕ) (Within : ℕ → Resource → UnarySharingAdversary F Wire d → Prop)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n)
    (heq : ∀ n O_int O_out, O_int.card + O_out.card ≤ t n → ∀ a,
      (G n).observe O_int O_out a = sim n O_int O_out ((selI n O_int O_out).restrict a)) :
    Game.IndistinguishableWithin (unarySharingRealGame G) (unarySharingIdealGame selI sim)
      Within (fun _ _ => 0) := fun n r adv hadv => by
  rw [show unarySharingRealGame G adv n = unarySharingIdealGame selI sim adv n by
    simp only [unarySharingRealGame, unarySharingIdealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    rw [heq n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv) a], Game.advantage_self]

private theorem binarySharing_indistinguishableWithin_of_eq {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    (t : ℕ → ℕ) (Within : ℕ → Resource → BinarySharingAdversary F Wire d → Prop)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n)
    (heq : ∀ n O_int O_out, O_int.card + O_out.card ≤ t n → ∀ a b,
      (G n).observe O_int O_out a b =
        sim n O_int O_out ((selIa n O_int O_out).restrict a) ((selIb n O_int O_out).restrict b)) :
    Game.IndistinguishableWithin (binarySharingRealGame G) (binarySharingIdealGame selIa selIb sim)
      Within (fun _ _ => 0) := fun n r adv hadv => by
  rw [show binarySharingRealGame G adv n = binarySharingIdealGame selIa selIb sim adv n by
    simp only [binarySharingRealGame, binarySharingIdealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ab _ => ?_
    rw [heq n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv) ab.1 ab.2],
    Game.advantage_self]

/-- Package unary `t`-SNI into `0`-error concrete `Game.IndistinguishableWithin` on
`unarySharingRealGame` with simulator input index set bounded by `O_int.card`. -/
theorem unarySharing_indistinguishableWithin_of_isTSNI {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnarySharingAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTSNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n →
        (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame G) (unarySharingIdealGame selI sim)
        Within (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else ∅,
    fun n O_int O_out aI => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (Classical.choose_spec (hsec n O_int O_out hle))
        fun i => aI ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩
      else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n O_int O_out hle => by
      simpa only [hle, ↓reduceDIte] using
        (Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).1,
    unarySharing_indistinguishableWithin_of_eq G _ _ t Within hbound
      fun n O_int O_out hle a => by
        rw [(Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).2 a]
        simp only [hle, ↓reduceDIte]
        exact congrArg _ (funext fun _ => rfl)⟩

/-- Package unary `t`-PINI into `0`-error concrete `Game.IndistinguishableWithin` on
`unarySharingRealGame` with simulator domain `S ∪ O_out` (`S.card ≤ O_int.card`). -/
theorem unarySharing_indistinguishableWithin_of_isTPINI {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnarySharingAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTPINI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame G)
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        Within (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else ∅,
    fun n O_int O_out aS => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (Classical.choose_spec (hsec n O_int O_out hle))
        fun i => aS ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩
      else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n O_int O_out hle => by
      simpa only [hle, ↓reduceDIte] using
        (Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).1,
    unarySharing_indistinguishableWithin_of_eq G _ _ t Within hbound
      fun n O_int O_out hle a => by
        rw [(Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).2 a]
        simp only [hle, ↓reduceDIte]
        exact congrArg _ (funext fun _ => rfl)⟩

/-- Package binary `t`-SNI into `0`-error concrete `Game.IndistinguishableWithin` on
`binarySharingRealGame` with both input index sets bounded by `O_int.card`. -/
theorem binarySharing_indistinguishableWithin_of_isTSNI {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → BinarySharingAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTSNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
        PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame G)
        (binarySharingIdealGame selIa selIb sim) Within (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else ∅,
    fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (Classical.choose_spec (hsec n O_int O_out hle)) else ∅,
    fun n O_int O_out aI bI => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle)))
        (fun i => aI ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩)
        (fun i => bI ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩)
      else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n O_int O_out hle => by
      have hsp := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hsec n O_int O_out hle)))
      simpa only [hle, ↓reduceDIte] using ⟨hsp.1, hsp.2.1⟩,
    binarySharing_indistinguishableWithin_of_eq G _ _ _ t Within hbound
      fun n O_int O_out hle a b => by
        rw [(Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hsec n O_int O_out hle)))).2.2 a b]
        simp only [hle, ↓reduceDIte]
        exact congrArg₂ _ (funext fun _ => rfl) (funext fun _ => rfl)⟩

/-- Package binary `t`-PINI into `0`-error concrete `Game.IndistinguishableWithin` on
`binarySharingRealGame` with shared simulator domain `S ∪ O_out` (`S.card ≤ O_int.card`). -/
theorem binarySharing_indistinguishableWithin_of_isTPINI {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → BinarySharingAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTPINI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) →
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame G)
        (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) sim) Within (fun _ _ => 0) := by
  classical
  refine ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (hsec n O_int O_out hle) else ∅,
    fun n O_int O_out aS bS => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (Classical.choose_spec (hsec n O_int O_out hle))
        (fun i => aS ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩)
        (fun i => bS ⟨i.val, by simp only [hle, ↓reduceDIte]; exact i.property⟩)
      else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n O_int O_out hle => by
      simpa only [hle, ↓reduceDIte] using
        (Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).1,
    binarySharing_indistinguishableWithin_of_eq G _ _ _ t Within hbound
      fun n O_int O_out hle a b => by
        rw [(Classical.choose_spec (Classical.choose_spec (hsec n O_int O_out hle))).2 a b]
        simp only [hle, ↓reduceDIte]
        exact congrArg₂ _ (funext fun _ => rfl) (funext fun _ => rfl)⟩

/-! ### 3. Compositional Concrete Transfers (`seq`, `fanoutWithRefresh`, `diag`, `wireBinary`) -/

/-- Lift unary `t`-NI into concrete `0`-error probing `Game.IndistinguishableWithin` whenever
`t n ≤ d n`. -/
theorem unaryProbe_indistinguishableWithin_of_isTNI {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop)
    (hni : ∀ n, (G n).IsTNI (t n)) (ht : ∀ n, t n ≤ d n)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within
        (fun _ _ => 0) :=
  unaryProbe_indistinguishableWithin_of_isTProbingSecure G t Within
    (fun n => (hni n).probingSecure_of_uniformSharing (ht n)) hbound

/-- Lift binary `t`-NI into concrete `0`-error probing `Game.IndistinguishableWithin` whenever
`t n ≤ d n`. -/
theorem binaryProbe_indistinguishableWithin_of_isTNI {F Wire : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop)
    (hni : ∀ n, (G n).IsTNI (t n)) (ht : ∀ n, t n ≤ d n)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within
        (fun _ _ => 0) :=
  binaryProbe_indistinguishableWithin_of_isTProbingSecure G t Within
    (fun n => (hni n).probingSecure_of_uniformSharing (ht n)) hbound

/-- Package `G.diag` under an `ε`-sharing-simulator for `G` with the exact same error `ε`. -/
theorem diag_unarySharing_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → ((i : selI n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    {BinWithin : ℕ → SourceResource → BinarySharingAdversary F Wire d → Prop}
    {UnWithin : ℕ → TargetResource → UnarySharingAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hG : Game.IndistinguishableWithin (binarySharingRealGame G)
      (binarySharingIdealGame selI selI sim) BinWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r (adv : UnarySharingAdversary F Wire d), UnWithin n r adv →
      BinWithin n (mapRes n r) ⟨adv.intProbes, adv.outProbes,
        fun k => (adv.chooseSharing k).map fun a => (a, a), fun k ab => adv.distinguish k ab.1⟩) :
    Game.IndistinguishableWithin (unarySharingRealGame fun n => (G n).diag)
      (unarySharingIdealGame selI fun n O_int O_out aI => sim n O_int O_out aI aI)
      UnWithin (fun n r => ε n (mapRes n r)) := by
  let lift : UnarySharingAdversary F Wire d → BinarySharingAdversary F Wire d := fun adv =>
    ⟨adv.intProbes, adv.outProbes, fun k => (adv.chooseSharing k).map fun a => (a, a),
      fun k ab => adv.distinguish k ab.1⟩
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hG lift mapRes
    (fun _ _ => 1) (fun _ _ => 0) hWithin fun n _ adv _ => by
      simp only [unarySharingRealGame, binarySharingRealGame, unarySharingIdealGame,
        binarySharingIdealGame, lift, BinaryGadget.diag, UnaryGadget.observe, BinaryGadget.observe,
        PMF.bind_map, one_mul, add_zero]
      dsimp only [Function.comp_def]
      exact le_rfl

/-- Diagonal fan-out of a `t`-PINI binary gadget stays `0`-error `t`-PINI (no refresh needed). -/
theorem diag_tPINI_indistinguishableWithin {F Wire : ℕ → Type*} {d : ℕ → ℕ} {Resource : Type*}
    [∀ n, Zero (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnarySharingAdversary F Wire d → Prop) (h : ∀ n, (G n).IsTPINI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => (G n).diag)
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTPINI (fun n => (G n).diag) t Within
    (fun n => (h n).diag) hbound

/-- Sequential composition of `t`-NI unary gadgets yields `0`-error probing security (`t ≤ d`). -/
theorem seq_unaryProbe_indistinguishableWithin_of_isTNI {F W₁ W₂ : ℕ → Type} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G₁ : ∀ n, UnaryGadget (F n) (d n) (W₁ n)) (G₂ : ∀ n, UnaryGadget (F n) (d n) (W₂ n))
    (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnaryProbeAdversary F (fun n => SeqWire (W₁ n) (W₂ n) (d n)) d → Prop)
    (h₁ : ∀ n, (G₁ n).IsTNI (t n)) (h₂ : ∀ n, (G₂ n).IsTNI (t n)) (ht : ∀ n, t n ≤ d n)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ sim : ∀ n (O_int : Finset (SeqWire (W₁ n) (W₂ n) (d n))) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun n => (G₁ n).seq (G₂ n))
        (unaryProbeIdealGame sim) Within (fun _ _ => 0) :=
  unaryProbe_indistinguishableWithin_of_isTNI (fun n => (G₁ n).seq (G₂ n)) t Within
    (fun n => comp_tNI_tNI_isTNI (h₁ n) (h₂ n)) ht hbound

/-- Sequential composition `(G₁.seq G₂)` (`t`-NI then `t`-SNI) is `0`-error `t`-SNI. -/
theorem seq_tSNI_indistinguishableWithin_of_isTNI_isTSNI {F W₁ W₂ : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G₁ : ∀ n, UnaryGadget (F n) (d n) (W₁ n))
    (G₂ : ∀ n, UnaryGadget (F n) (d n) (W₂ n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      UnarySharingAdversary F (fun n => SeqWire (W₁ n) (W₂ n) (d n)) d → Prop)
    (h₁ : ∀ n, (G₁ n).IsTNI (t n)) (h₂ : ∀ n, (G₂ n).IsTSNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selI : ∀ n, Finset (SeqWire (W₁ n) (W₂ n) (d n)) → Finset (Fin (d n + 1)) →
        Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (SeqWire (W₁ n) (W₂ n) (d n))) (O_out : Finset (Fin (d n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => (G₁ n).seq (G₂ n))
        (unarySharingIdealGame selI sim) Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTSNI (fun n => (G₁ n).seq (G₂ n)) t Within
    (fun n => comp_tNI_tSNI_isTSNI (h₁ n) (h₂ n)) hbound

/-- Sequential composition `(G₁.seq G₂)` (`t`-SNI then `t`-NI) is `0`-error `t`-SNI. -/
theorem seq_tSNI_indistinguishableWithin_of_isTSNI_isTNI {F W₁ W₂ : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G₁ : ∀ n, UnaryGadget (F n) (d n) (W₁ n))
    (G₂ : ∀ n, UnaryGadget (F n) (d n) (W₂ n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      UnarySharingAdversary F (fun n => SeqWire (W₁ n) (W₂ n) (d n)) d → Prop)
    (h₁ : ∀ n, (G₁ n).IsTSNI (t n)) (h₂ : ∀ n, (G₂ n).IsTNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selI : ∀ n, Finset (SeqWire (W₁ n) (W₂ n) (d n)) → Finset (Fin (d n + 1)) →
        Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (SeqWire (W₁ n) (W₂ n) (d n))) (O_out : Finset (Fin (d n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => (G₁ n).seq (G₂ n))
        (unarySharingIdealGame selI sim) Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTSNI (fun n => (G₁ n).seq (G₂ n)) t Within
    (fun n => comp_tSNI_tNI_isTSNI (h₁ n) (h₂ n)) hbound

/-- Sequential composition of two `t`-PINI unary gadgets is `0`-error `t`-PINI. -/
theorem seq_tPINI_indistinguishableWithin {F W₁ W₂ : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G₁ : ∀ n, UnaryGadget (F n) (d n) (W₁ n))
    (G₂ : ∀ n, UnaryGadget (F n) (d n) (W₂ n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      UnarySharingAdversary F (fun n => SeqWire (W₁ n) (W₂ n) (d n)) d → Prop)
    (h₁ : ∀ n, (G₁ n).IsTPINI (t n)) (h₂ : ∀ n, (G₂ n).IsTPINI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (SeqWire (W₁ n) (W₂ n) (d n)) → Finset (Fin (d n + 1)) →
        Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (SeqWire (W₁ n) (W₂ n) (d n))) (O_out : Finset (Fin (d n + 1))),
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => (G₁ n).seq (G₂ n))
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTPINI (fun n => (G₁ n).seq (G₂ n)) t Within
    (fun n => comp_tPINI (h₁ n) (h₂ n)) hbound

/-- Refresh-protected fan-out `G.fanoutWithRefresh R` of `t`-SNI gadgets is `0`-error `t`-SNI. -/
theorem fanoutWithRefresh_tSNI_indistinguishableWithin {F W_R W_G : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (R : ∀ n, UnaryGadget (F n) (d n) (W_R n))
    (G : ∀ n, BinaryGadget (F n) (d n) (W_G n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      UnarySharingAdversary F (fun n => SeqWire (W_R n) (W_G n) (d n)) d → Prop)
    (hR : ∀ n, (R n).IsTSNI (t n)) (hG : ∀ n, (G n).IsTSNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selI : ∀ n, Finset (SeqWire (W_R n) (W_G n) (d n)) → Finset (Fin (d n + 1)) →
        Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (SeqWire (W_R n) (W_G n) (d n))) (O_out : Finset (Fin (d n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => (G n).fanoutWithRefresh (R n))
        (unarySharingIdealGame selI sim) Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTSNI (fun n => (G n).fanoutWithRefresh (R n)) t Within
    (fun n => fanoutWithRefresh_isTSNI (hR n) (hG n)) hbound

/-- Parallel `wireBinary G_a G_b G` of `t`-PINI components is `0`-error `t`-PINI (no refresh). -/
theorem wireBinary_tPINI_indistinguishableWithin {F W_a W_b W_G : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G_a : ∀ n, UnaryGadget (F n) (d n) (W_a n))
    (G_b : ∀ n, UnaryGadget (F n) (d n) (W_b n)) (G : ∀ n, BinaryGadget (F n) (d n) (W_G n))
    (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      BinarySharingAdversary F (fun n => WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)) d → Prop)
    (ha : ∀ n, (G_a n).IsTPINI (t n)) (hb : ∀ n, (G_b n).IsTPINI (t n))
    (hg : ∀ n, (G n).IsTPINI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)) →
        Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)))
        (O_out : Finset (Fin (d n + 1))), ((i : ↥(S n O_int O_out ∪ O_out)) → F n) →
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun n => wireBinary (G_a n) (G_b n) (G n))
        (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) sim) Within (fun _ _ => 0) :=
  binarySharing_indistinguishableWithin_of_isTPINI (fun n => wireBinary (G_a n) (G_b n) (G n)) t
    Within (fun n => wire_tPINI (ha n) (hb n) (hg n)) hbound

/-- Parallel `wireBinary G_a G_b G` of `t`-NI inputs into a `t`-SNI binary gadget is `t`-SNI. -/
theorem wireBinary_tSNI_indistinguishableWithin {F W_a W_b W_G : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, Zero (F n)] (G_a : ∀ n, UnaryGadget (F n) (d n) (W_a n))
    (G_b : ∀ n, UnaryGadget (F n) (d n) (W_b n)) (G : ∀ n, BinaryGadget (F n) (d n) (W_G n))
    (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      BinarySharingAdversary F (fun n => WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)) d → Prop)
    (ha : ∀ n, (G_a n).IsTNI (t n)) (hb : ∀ n, (G_b n).IsTNI (t n))
    (hg : ∀ n, (G n).IsTSNI (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selIa selIb : ∀ n, Finset (WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)) →
        Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (WireBinaryWire (W_a n) (W_b n) (W_G n) (d n)))
        (O_out : Finset (Fin (d n + 1))), ((i : selIa n O_int O_out) → F n) →
        ((i : selIb n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun n => wireBinary (G_a n) (G_b n) (G n))
        (binarySharingIdealGame selIa selIb sim) Within (fun _ _ => 0) :=
  binarySharing_indistinguishableWithin_of_isTSNI (fun n => wireBinary (G_a n) (G_b n) (G n)) t
    Within (fun n => wire_tSNI (ha n) (hb n) (hg n)) hbound

/-! ### 4. Uniform-Secret Prediction Games (`Game.SuccWithin`) -/

/-- Non-adaptive secret-guessing adversary against a unary gadget family `G`. -/
structure UnaryProbeGuessAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Randomized secret predictor receiving the probe observation. -/
  guess : ∀ n, ProbeView (F n) (intProbes n) (outProbes n) → ProbComp (F n)

/-- Non-adaptive secret-guessing adversary against a binary gadget with fixed `secondSecret n`. -/
structure BinaryProbeGuessAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Adversarially chosen second input secret at security parameter `n`. -/
  secondSecret : ∀ n, F n
  /-- Randomized predictor for the first secret receiving the probe observation. -/
  guess : ∀ n, ProbeView (F n) (intProbes n) (outProbes n) → ProbComp (F n)

/-- Explicit unary probe-guessing adversary fixed at parameter `n₀`. -/
@[expose] def unaryProbeGuessPointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, Zero (F n)]
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (g : ProbeView (F n₀) O_int O_out → F n₀) : UnaryProbeGuessAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  guess m := if hm : m = n₀ then by subst hm; exact fun v => pure (g
    ⟨fun i => v.internal ⟨i.val, by simp [i.property]⟩,
      fun i => v.output ⟨i.val, by simp [i.property]⟩⟩) else fun _ => pure 0

/-- Explicit binary probe-guessing adversary fixed at parameter `n₀`. -/
@[expose] def binaryProbeGuessPointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, Zero (F n)]
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (g : ProbeView (F n₀) O_int O_out → F n₀) : BinaryProbeGuessAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  secondSecret m := if hm : m = n₀ then hm.symm ▸ s₂ else 0
  guess m := if hm : m = n₀ then by subst hm; exact fun v => pure (g
    ⟨fun i => v.internal ⟨i.val, by simp [i.property]⟩,
      fun i => v.output ⟨i.val, by simp [i.property]⟩⟩) else fun _ => pure 0

/-- Uniform-secret guessing game for a unary gadget family `G`. -/
@[expose] noncomputable def unaryProbeGuessGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (adv : UnaryProbeGuessAdversary F Wire d)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (F n)).bind fun s =>
    ((encodeSecret (d n) s).bind ((G n).observe (adv.intProbes n) (adv.outProbes n))).bind
      fun view => (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s)

/-- Uniform-first-secret guessing game for a binary gadget family `G` with `adv.secondSecret n`. -/
@[expose] noncomputable def binaryProbeGuessGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (adv : BinaryProbeGuessAdversary F Wire d)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (F n)).bind fun s₁ =>
    ((encodeSecret (d n) s₁).bind fun a =>
      (encodeSecret (d n) (adv.secondSecret n)).bind
        ((G n).observe (adv.intProbes n) (adv.outProbes n) a)).bind fun view =>
      (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s₁)

/-- Exact `|F n|⁻¹` uniform-secret prediction security for `t`-probing-secure unary gadgets. -/
theorem succWithin_unaryProbeGuess_of_isTProbingSecure {F Wire : ℕ → Type}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    {Resource : Type*} (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → UnaryProbeGuessAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTProbingSecure (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    Game.SuccWithin (unaryProbeGuessGame G) Within (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  intro n r adv hadv
  obtain ⟨sim, hsim⟩ := hsec n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv)
  rw [show unaryProbeGuessGame G adv n = sim.bind fun view => (PMF.uniformOfFintype (F n)).bind
      fun s => (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s) from by
    rw [unaryProbeGuessGame]; simp_rw [hsim]; exact PMF.bind_comm (PMF.uniformOfFintype (F n)) _ _]
  rw [Game.succProbability_bind_uniformOfFintype_decide_eq]

/-- Exact `|F n|⁻¹` uniform-secret prediction security for `t`-probing-secure binary gadgets. -/
theorem succWithin_binaryProbeGuess_of_isTProbingSecure {F Wire : ℕ → Type}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    {Resource : Type*} (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ)
    (Within : ℕ → Resource → BinaryProbeGuessAdversary F Wire d → Prop)
    (hsec : ∀ n, (G n).IsTProbingSecure (t n))
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    Game.SuccWithin (binaryProbeGuessGame G) Within (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  intro n r adv hadv
  obtain ⟨sim, hsim⟩ := hsec n (adv.intProbes n) (adv.outProbes n) (hbound n r adv hadv)
  rw [show binaryProbeGuessGame G adv n = sim.bind fun view => (PMF.uniformOfFintype (F n)).bind
      fun s₁ => (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s₁) from by
    rw [binaryProbeGuessGame]; simp_rw [fun s₁ => hsim s₁ (adv.secondSecret n)]
    exact PMF.bind_comm (PMF.uniformOfFintype (F n)) _ _]
  rw [Game.succProbability_bind_uniformOfFintype_decide_eq]

/-! ### 5. Concrete ISW Instantiations (`maskedAdd`, `iswRefresh`, `iswMul`, `iswSquare`) -/

/-- `maskedAdd` satisfies `0`-error concrete `t`-PINI sharing simulation. -/
theorem maskedAdd_tPINI_indistinguishableWithin (F : ℕ → Type*) [∀ n, AddCommGroup (F n)]
    {d t : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinarySharingAdversary F (fun n => AddWire (d n)) d → Prop)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (S : ∀ n, Finset (AddWire (d n)) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
      (sim : ∀ n (O_int : Finset (AddWire (d n))) (O_out : Finset (Fin (d n + 1))),
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) →
        ((i : ↥(S n O_int O_out ∪ O_out)) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun n => maskedAdd (F n) (d n))
        (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) sim) Within (fun _ _ => 0) :=
  binarySharing_indistinguishableWithin_of_isTPINI (fun n => maskedAdd (F n) (d n)) t Within
    (fun n => maskedAdd_isTPINI (F n) (d n) (t n)) hbound

/-- `iswRefresh` satisfies `0`-error concrete `t`-SNI sharing simulation. -/
theorem iswRefresh_tSNI_indistinguishableWithin (F : ℕ → Type*)
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] {t : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnarySharingAdversary F (fun n => RefreshWire (t n)) t → Prop)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selI : ∀ n, Finset (RefreshWire (t n)) → Finset (Fin (t n + 1)) → Finset (Fin (t n + 1)))
      (sim : ∀ n (O_int : Finset (RefreshWire (t n))) (O_out : Finset (Fin (t n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => iswRefresh (F n) (t n))
        (unarySharingIdealGame selI sim) Within (fun _ _ => 0) :=
  unarySharing_indistinguishableWithin_of_isTSNI (fun n => iswRefresh (F n) (t n)) t Within
    (fun n => iswRefresh_isTSNI (F n) (t n)) hbound

/-- `iswMul` satisfies `0`-error concrete `t`-SNI sharing simulation. -/
theorem iswMul_tSNI_indistinguishableWithin (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] {t : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinarySharingAdversary F (fun n => MulWire (t n)) t → Prop)
    (hbound : ∀ n r adv, Within n r adv → (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    ∃ (selIa selIb : ∀ n, Finset (MulWire (t n)) → Finset (Fin (t n + 1)) →
        Finset (Fin (t n + 1)))
      (sim : ∀ n (O_int : Finset (MulWire (t n))) (O_out : Finset (Fin (t n + 1))),
        ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
        PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun n => iswMul (F n) (t n))
        (binarySharingIdealGame selIa selIb sim) Within (fun _ _ => 0) :=
  binarySharing_indistinguishableWithin_of_isTSNI (fun n => iswMul (F n) (t n)) t Within
    (fun n => iswMul_isTSNI (F n) (t n)) hbound

/-- `iswSquare` satisfies `0`-error concrete `t`-SNI sharing and `t`-probing security. -/
theorem iswSquare_concrete_security (F : ℕ → Type)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] {t : ℕ → ℕ} {Resource : Type*}
    (WithinShare : ℕ → Resource →
      UnarySharingAdversary F (fun n => SeqWire (RefreshWire (t n)) (MulWire (t n)) (t n)) t → Prop)
    (WithinProbe : ℕ → Resource →
      UnaryProbeAdversary F (fun n => SeqWire (RefreshWire (t n)) (MulWire (t n)) (t n)) t → Prop)
    (hShare : ∀ n r adv, WithinShare n r adv →
      (adv.intProbes n).card + (adv.outProbes n).card ≤ t n)
    (hProbe : ∀ n r adv, WithinProbe n r adv →
      (adv.intProbes n).card + (adv.outProbes n).card ≤ t n) :
    (∃ (selI : ∀ n, Finset (SeqWire (RefreshWire (t n)) (MulWire (t n)) (t n)) →
        Finset (Fin (t n + 1)) → Finset (Fin (t n + 1)))
      (sim : ∀ n (O_int : Finset (SeqWire (RefreshWire (t n)) (MulWire (t n)) (t n)))
        (O_out : Finset (Fin (t n + 1))),
        ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ t n → (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => iswSquare (F n) (t n))
        (unarySharingIdealGame selI sim) WithinShare (fun _ _ => 0)) ∧
    (∃ sim : ∀ n (O_int : Finset (SeqWire (RefreshWire (t n)) (MulWire (t n)) (t n)))
        (O_out : Finset (Fin (t n + 1))), PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun n => iswSquare (F n) (t n))
        (unaryProbeIdealGame sim) WithinProbe (fun _ _ => 0)) :=
  ⟨unarySharing_indistinguishableWithin_of_isTSNI (fun n => iswSquare (F n) (t n)) t WithinShare
      (fun n => iswSquare_isTSNI (F n) (t n)) hShare,
    unaryProbe_indistinguishableWithin_of_isTProbingSecure (fun n => iswSquare (F n) (t n)) t
      WithinProbe (fun n => iswSquare_isTProbingSecure (F n) (t n)) hProbe⟩

/-! ### 6. Sharpness Separations -/

private theorem not_indistinguishableWithin_of_agreeing_ideal {Adv Resource : Type*}
    {real ideal : Adv → ℕ → Game} {Within : ℕ → Resource → Adv → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r₀ : Resource} {adv₀ adv₁ : Adv} (hw₀ : Within n₀ r₀ adv₀)
    (hw₁ : Within n₀ r₀ adv₁) (hid : ideal adv₀ n₀ = ideal adv₁ n₀)
    (hε : ε n₀ r₀ + ε n₀ r₀ < Game.advantage (real adv₀ n₀) (real adv₁ n₀)) :
    ¬ Game.IndistinguishableWithin real ideal Within ε := fun hsim =>
  not_le_of_gt hε <| calc
    Game.advantage (real adv₀ n₀) (real adv₁ n₀)
      ≤ Game.advantage (real adv₀ n₀) (ideal adv₀ n₀) +
          Game.advantage (ideal adv₀ n₀) (real adv₁ n₀) := Game.advantage_triangle _ _ _
    _ = Game.advantage (real adv₀ n₀) (ideal adv₀ n₀) +
          Game.advantage (real adv₁ n₀) (ideal adv₁ n₀) := by
        rw [hid, Game.advantage_comm (ideal adv₁ n₀) (real adv₁ n₀)]
    _ ≤ ε n₀ r₀ + ε n₀ r₀ := add_le_add (hsim n₀ r₀ adv₀ hw₀) (hsim n₀ r₀ adv₁ hw₁)

private theorem sim_bind_congr_probe {α : Type*} {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (n : ℕ) [Nonempty α] {O₀ O₁ : Finset (Wire n)} {P₀ P₁ : Finset (Fin (d n + 1))}
    (hi : O₀ = O₁) (ho : P₀ = P₁)
    (sim : ∀ O_int : Finset (Wire n), ∀ O_out : Finset (Fin (d n + 1)),
      PMF (ProbeView (F n) O_int O_out))
    (c₀ c₁ : PMF α) (D₀ : α → ProbeView (F n) O₀ P₀ → Game)
    (D₁ : α → ProbeView (F n) O₁ P₁ → Game)
    (hD : ∀ x₀ x₁ v, D₀ x₀ v = D₁ x₁ (hi ▸ ho ▸ v)) :
    c₀.bind (fun x => (sim O₀ P₀).bind (D₀ x)) = c₁.bind (fun x => (sim O₁ P₁).bind (D₁ x)) := by
  subst hi ho
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have h0 : (fun x => (sim O₀ P₀).bind (D₀ x)) = fun _ => (sim O₀ P₀).bind (D₁ x₀) :=
    funext fun x => congrArg ((sim O₀ P₀).bind) (funext fun v => hD x x₀ v)
  have h1 : (fun x => (sim O₀ P₀).bind (D₁ x)) = fun _ => (sim O₀ P₀).bind (D₁ x₀) :=
    funext fun x => congrArg ((sim O₀ P₀).bind) (funext fun v => by rw [← hD x₀ x v, hD x₀ x₀ v])
  rw [h0, h1, PMF.bind_const, PMF.bind_const]

/-- Refute `Game.IndistinguishableWithin` for unary probes when `adv₀, adv₁` separate `real`
by `> 2 * ε n₀ r₀` and agree on `ideal`. -/
theorem not_indistinguishableWithin_unaryProbe_of_advantage_gt {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (adv₀ adv₁ : UnaryProbeAdversary F Wire d)
    (hw₀ : Within n₀ r₀ adv₀) (hw₁ : Within n₀ r₀ adv₁)
    (hprobes : adv₀.intProbes n₀ = adv₁.intProbes n₀ ∧ adv₀.outProbes n₀ = adv₁.outProbes n₀)
    (hdist : ∀ (s₀ s₁ : F n₀) (v : ProbeView (F n₀) (adv₀.intProbes n₀) (adv₀.outProbes n₀)),
      adv₀.distinguish n₀ s₀ v = adv₁.distinguish n₀ s₁ (hprobes.1 ▸ hprobes.2 ▸ v))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (unaryProbeRealGame G adv₀ n₀) (unaryProbeRealGame G adv₁ n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (sim_bind_congr_probe n₀ hprobes.1 hprobes.2 (sim n₀) (adv₀.chooseSecret n₀)
      (adv₁.chooseSecret n₀) (adv₀.distinguish n₀) (adv₁.distinguish n₀) hdist) hε hsim

/-- Refute `Game.IndistinguishableWithin` for binary probes when `adv₀, adv₁` separate `real`
by `> 2 * ε n₀ r₀` and agree on `ideal`. -/
theorem not_indistinguishableWithin_binaryProbe_of_advantage_gt {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (adv₀ adv₁ : BinaryProbeAdversary F Wire d)
    (hw₀ : Within n₀ r₀ adv₀) (hw₁ : Within n₀ r₀ adv₁)
    (hprobes : adv₀.intProbes n₀ = adv₁.intProbes n₀ ∧ adv₀.outProbes n₀ = adv₁.outProbes n₀)
    (hdist : ∀ (ss₀ ss₁ : F n₀ × F n₀)
        (v : ProbeView (F n₀) (adv₀.intProbes n₀) (adv₀.outProbes n₀)),
      adv₀.distinguish n₀ ss₀ v = adv₁.distinguish n₀ ss₁ (hprobes.1 ▸ hprobes.2 ▸ v))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (binaryProbeRealGame G adv₀ n₀) (binaryProbeRealGame G adv₁ n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (sim_bind_congr_probe n₀ hprobes.1 hprobes.2 (sim n₀) (adv₀.chooseSecrets n₀)
      (adv₁.chooseSecrets n₀) (adv₀.distinguish n₀) (adv₁.distinguish n₀) hdist) hε hsim

private theorem not_indistinguishableWithin_unaryProbe_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₁ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool)
    (hw₀ : Within n₀ r₀ (unaryProbePointAdv n₀ O_int O_out s₀ D))
    (hw₁ : Within n₀ r₀ (unaryProbePointAdv n₀ O_int O_out s₁ D))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s₀ D) n₀)
        (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s₁ D) n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (by rw [unaryProbeIdealGame_pointAdv, unaryProbeIdealGame_pointAdv]) hε hsim

private theorem not_indistinguishableWithin_binaryProbe_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool)
    (hw₀ : Within n₀ r₀ (binaryProbePointAdv n₀ O_int O_out s₀ s₂ D))
    (hw₁ : Within n₀ r₀ (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₀ s₂ D) n₀)
        (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (by rw [binaryProbeIdealGame_pointAdv, binaryProbeIdealGame_pointAdv]) hε hsim

private theorem unaryProbeRealGame_eq_pure_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) [DecidableEq (F n₀)]
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).support,
      recover v = s) (s target : F n₀) :
    unaryProbeRealGame G
      (unaryProbePointAdv n₀ O_int O_out s fun v => decide (recover v = target)) n₀ =
      PMF.pure (decide (s = target)) := by
  rw [unaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure (decide (s = target))) fun v hv => ?_).trans (PMF.bind_const _ _)
  simp [hrec s v hv]

private theorem probComp_eval_pure_map_decide {α : Type*} [DecidableEq α] (x s : α) :
    (Cslib.ProbComp.eval (pure x)).map (fun r => decide (r = s)) = PMF.pure (decide (x = s)) := by
  rw [Cslib.ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.pure_bind]; rfl

private theorem unaryProbeGuessGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (g : ProbeView (F n₀) O_int O_out → F n₀) :
    unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out g) n₀ =
      (PMF.uniformOfFintype (F n₀)).bind fun s =>
        ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).bind fun v =>
          PMF.pure (decide (g v = s)) := by
  simp only [unaryProbeGuessGame, unaryProbeGuessPointAdv, ↓reduceDIte]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  simp_rw [probComp_eval_pure_map_decide]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (encodeSecret (d n₀) s).bind ((G n₀).observe O P))
    (fun v => PMF.pure (decide (g v = s)))

private theorem unaryProbeGuess_succ_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).support,
      recover v = s) :
    Game.succProbability
      (unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out recover) n₀) = 1 := by
  have hgame : unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out recover) n₀ =
      PMF.pure true := by
    rw [unaryProbeGuessGame_pointAdv]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s _ => (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
        fun v hv => by simp [hrec s v hv]).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
  simp [Game.succProbability, hgame]

private theorem binaryProbeRealGame_eq_pure_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) [DecidableEq (F n₀)]
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s₁ : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).support,
      recover v = s₁) (s₁ target : F n₀) :
    binaryProbeRealGame G
      (binaryProbePointAdv n₀ O_int O_out s₁ s₂ fun v => decide (recover v = target)) n₀ =
      PMF.pure (decide (s₁ = target)) := by
  rw [binaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure (decide (s₁ = target))) fun v hv => ?_).trans (PMF.bind_const _ _)
  simp [hrec s₁ v hv]

private theorem binaryProbeGuessGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (g : ProbeView (F n₀) O_int O_out → F n₀) :
    binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ g) n₀ =
      (PMF.uniformOfFintype (F n₀)).bind fun s₁ =>
        ((encodeSecret (d n₀) s₁).bind fun a =>
          (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).bind fun v =>
            PMF.pure (decide (g v = s₁)) := by
  simp only [binaryProbeGuessGame, binaryProbeGuessPointAdv, ↓reduceDIte]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s₁ _ => ?_
  simp_rw [probComp_eval_pure_map_decide]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe O P a))
    (fun v => PMF.pure (decide (g v = s₁)))

private theorem binaryProbeGuess_succ_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s₁ : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).support,
      recover v = s₁) :
    Game.succProbability
        (binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ recover) n₀) = 1 := by
  have hgame :
      binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ recover) n₀ =
        PMF.pure true := by
    rw [binaryProbeGuessGame_pointAdv]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s₁ _ => (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
        fun v hv => by simp [hrec s₁ v hv]).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
  simp [Game.succProbability, hgame]

private theorem unaryProbe_fullOut_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    (s : F n₀) (v : ProbeView (F n₀) ∅ Finset.univ)
    (hv : v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe ∅ Finset.univ)).support) :
    (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = s := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, decode] using (hdec a tr htr).trans (decode_encodeSecret ha)

/-- Probing all `d n₀ + 1` output shares of a secret-preserving unary gadget distinguishes `s₀ ≠ s₁`
with exact advantage `1`. -/
theorem advantage_unaryProbe_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (F n₀)]
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) :
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) ∅ Finset.univ → Bool :=
      fun v => decide ((∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = s₀)
    Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ ∅ Finset.univ s₀ D) n₀)
      (unaryProbeRealGame G (unaryProbePointAdv n₀ ∅ Finset.univ s₁ D) n₀) = 1 := by
  intro D
  have h0 := unaryProbeRealGame_eq_pure_of_recover G n₀ ∅ Finset.univ _
    (unaryProbe_fullOut_recover G n₀ hdec) s₀ s₀
  have h1 := unaryProbeRealGame_eq_pure_of_recover G n₀ ∅ Finset.univ _
    (unaryProbe_fullOut_recover G n₀ hdec) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` output probes (unary): refutes any simulator with `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_unaryProbe_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_unaryProbe_pointAdv G Within ε ∅ Finset.univ s₀ s₁ _
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (by rw [advantage_unaryProbe_fullOut_eq_one G n₀ hdec hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- Guessing the secret with `d n₀ + 1` output probes achieves `succProbability = 1`. -/
theorem succProbability_unaryProbeGuess_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a) :
    Game.succProbability (unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ ∅ Finset.univ
      fun v => ∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) n₀) = 1 :=
  unaryProbeGuess_succ_of_recover G n₀ ∅ Finset.univ _ (unaryProbe_fullOut_recover G n₀ hdec)

/-- No `ε n₀ r₀ < 1` `Game.SuccWithin` bound holds when `d n₀ + 1` output shares may be probed. -/
theorem not_succWithin_unaryProbeGuess_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeGuessAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    (hε : ε n₀ r₀ < 1) : ¬ Game.SuccWithin (unaryProbeGuessGame G) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (unaryProbeGuessPointAdv n₀ ∅ Finset.univ _)
    (hWithin _ (by simp [unaryProbeGuessPointAdv]) (by simp [unaryProbeGuessPointAdv]))
    (by rw [succProbability_unaryProbeGuess_fullOut_eq_one G n₀ hdec]; exact hε)

private theorem binaryProbe_fullOut_sum {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) (op : F n₀ → F n₀ → F n₀)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    (s₁ s₂ : F n₀) (v : ProbeView (F n₀) ∅ Finset.univ)
    (hv : v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe ∅ Finset.univ a)).support) :
    (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = op s₁ s₂ := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv' with ⟨b, hb, hv''⟩
  simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
  rcases hv'' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, decode] using
    (hdec a b tr htr).trans (by rw [decode_encodeSecret ha, decode_encodeSecret hb])

/-- Probing all `d n₀ + 1` output shares of a binary gadget computing `op` separates `(s₀, s₂)`
from `(s₁, s₂)` with advantage `1` when `op s₀ s₂ ≠ op s₁ s₂`. -/
theorem advantage_binaryProbe_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (F n₀)] (op : F n₀ → F n₀ → F n₀)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    {s₀ s₁ s₂ : F n₀} (hne : op s₀ s₂ ≠ op s₁ s₂) :
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) ∅ Finset.univ → Bool :=
      fun v => decide ((∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = op s₀ s₂)
    Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ s₀ s₂ D) n₀)
      (binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ s₁ s₂ D) n₀) = 1 := by
  intro D
  have hreal : ∀ t, binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ t s₂ D) n₀ =
      PMF.pure (decide (op t s₂ = op s₀ s₂)) := fun t => by
    rw [binaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (op t s₂ = op s₀ s₂))) fun v hv => ?_).trans
      (PMF.bind_const _ _)
    simp [D, binaryProbe_fullOut_sum G n₀ op hdec t s₂ v hv]
  simp [hreal s₀, hreal s₁, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` output probes (binary): refutes any simulator with `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_binaryProbe_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (op : F n₀ → F n₀ → F n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    {s₀ s₁ s₂ : F n₀} (hne : op s₀ s₂ ≠ op s₁ s₂) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv G Within ε ∅ Finset.univ s₀ s₁ s₂ _
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_binaryProbe_fullOut_eq_one G n₀ op hdec hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- Guessing `s₁` from `d n₀ + 1` output shares succeeds with probability `1` when `inv` inverts
`op · s₂`. -/
theorem succProbability_binaryProbeGuess_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) (op : F n₀ → F n₀ → F n₀)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    (s₂ : F n₀) (inv : F n₀ → F n₀) (hinv : ∀ s₁, inv (op s₁ s₂) = s₁) :
    Game.succProbability (binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ ∅ Finset.univ s₂
      fun v => inv (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩)) n₀) = 1 :=
  binaryProbeGuess_succ_of_recover G n₀ ∅ Finset.univ s₂ _ fun s₁ v hv => by
    rw [binaryProbe_fullOut_sum G n₀ op hdec s₁ s₂ v hv, hinv]

/-- No `ε n₀ r₀ < 1` `Game.SuccWithin` bound holds for `binaryProbeGuessGame` at `d + 1` output
probes. -/
theorem not_succWithin_binaryProbeGuess_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeGuessAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (op : F n₀ → F n₀ → F n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    (s₂ : F n₀) (inv : F n₀ → F n₀) (hinv : ∀ s₁, inv (op s₁ s₂) = s₁) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (binaryProbeGuessGame G) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (binaryProbeGuessPointAdv n₀ ∅ Finset.univ s₂ _)
    (hWithin _ (by simp [binaryProbeGuessPointAdv]) (by simp [binaryProbeGuessPointAdv]))
    (by rw [succProbability_binaryProbeGuess_fullOut_eq_one G n₀ op hdec s₂ inv hinv]; exact hε)

private theorem unaryProbe_fullIn_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    (s : F n₀) (v : ProbeView (F n₀) (Finset.univ.image inWire) ∅)
    (hv : v ∈ ((encodeSecret (d n₀) s).bind
      ((G n₀).observe (Finset.univ.image inWire) ∅)).support) :
    (∑ i : Fin (d n₀ + 1),
      v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, hin a tr htr, decode] using decode_encodeSecret ha

/-- Probing all `d n₀ + 1` input wires internally (`O_out = ∅`) distinguishes `s₀ ≠ s₁` with
advantage `1`. -/
theorem advantage_unaryProbe_fullIn_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] [DecidableEq (F n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) :
    let O_int := Finset.univ.image inWire
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) O_int ∅ → Bool := fun v => decide
      ((∑ i : Fin (d n₀ + 1),
        v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₀)
    Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int ∅ s₀ D) n₀)
      (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int ∅ s₁ D) n₀) = 1 := by
  intro O_int D
  have h0 := unaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ _
    (unaryProbe_fullIn_recover G n₀ inWire hin) s₀ s₀
  have h1 := unaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ _
    (unaryProbe_fullIn_recover G n₀ inWire hin) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` internal probes (`O_out = ∅`, unary): refutes any simulator with
`ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_unaryProbe_fullIn {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = Finset.univ.image inWire → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_unaryProbe_pointAdv G Within ε (Finset.univ.image inWire) ∅
    s₀ s₁ _ (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (by rw [advantage_unaryProbe_fullIn_eq_one G n₀ inWire hin hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

private theorem binaryProbe_fullIn_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    (s₁ s₂ : F n₀) (v : ProbeView (F n₀) (Finset.univ.image inWire) ∅)
    (hv : v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe (Finset.univ.image inWire) ∅ a)).support) :
    (∑ i : Fin (d n₀ + 1),
      v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₁ := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv' with ⟨b, _, hv''⟩
  simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
  rcases hv'' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, hin a b tr htr, decode] using decode_encodeSecret ha

/-- Probing all `d n₀ + 1` first-input wires internally (`O_out = ∅`) distinguishes `(s₀, s₂)` from
`(s₁, s₂)` with advantage `1`. -/
theorem advantage_binaryProbe_fullIn_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] [DecidableEq (F n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ s₂ : F n₀} (hne : s₀ ≠ s₁) :
    let O_int := Finset.univ.image inWire
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) O_int ∅ → Bool := fun v => decide
      ((∑ i : Fin (d n₀ + 1),
        v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₀)
    Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int ∅ s₀ s₂ D) n₀)
      (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int ∅ s₁ s₂ D) n₀) = 1 := by
  intro O_int D
  have h0 := binaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ s₂ _
    (binaryProbe_fullIn_recover G n₀ inWire hin · s₂) s₀ s₀
  have h1 := binaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ s₂ _
    (binaryProbe_fullIn_recover G n₀ inWire hin · s₂) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` internal probes (`O_out = ∅`, binary): refutes any simulator with
`ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_binaryProbe_fullIn {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = Finset.univ.image inWire → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ s₂ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv G Within ε (Finset.univ.image inWire) ∅
    s₀ s₁ s₂ _ (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_binaryProbe_fullIn_eq_one G n₀ inWire hin hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- Deterministic sharing adversary fixed at `n₀` probing one internal wire `inWire` on a fixed
sharing `a` and comparing its observed wire value against `target`. -/
@[expose] noncomputable def unarySharingDetAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)] [∀ n, DecidableEq (F n)] (n₀ : ℕ) (inWire : Wire n₀)
    (a : Sharing (F n₀) (d n₀)) (target : F n₀) : UnarySharingAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ {inWire} else ∅
  outProbes _ := ∅
  chooseSharing m := if hm : m = n₀ then hm.symm ▸ PMF.pure a else PMF.pure 0
  distinguish m :=
    if hm : m = n₀ then by
      subst hm
      exact fun _ v => PMF.pure (decide (v.internal ⟨inWire, by simp⟩ = target))
    else fun _ _ => PMF.pure false

/-- Necessity of randomized encoding: on deterministic sharings `PMF.pure a₀` vs `PMF.pure a₁`
with `a₀ i₀ ≠ a₁ i₀`, just `1` internal wire probe achieves `Game.advantage = 1`. -/
theorem advantage_unarySharing_singleIn_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    [∀ n, DecidableEq (F n)] (inWire : Wire n₀) (i₀ : Fin (d n₀ + 1))
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, tr.wires inWire = a i₀)
    {a₀ a₁ : Sharing (F n₀) (d n₀)} (hne : a₀ i₀ ≠ a₁ i₀) :
    Game.advantage (unarySharingRealGame G (unarySharingDetAdv n₀ inWire a₀ (a₀ i₀)) n₀)
      (unarySharingRealGame G (unarySharingDetAdv n₀ inWire a₁ (a₀ i₀)) n₀) = 1 := by
  have hreal : ∀ a, unarySharingRealGame G (unarySharingDetAdv n₀ inWire a (a₀ i₀)) n₀ =
      PMF.pure (decide (a i₀ = a₀ i₀)) := fun a => by
    simp only [unarySharingRealGame, unarySharingDetAdv, ↓reduceDIte, PMF.pure_bind,
      UnaryGadget.observe, PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (a i₀ = a₀ i₀))) fun tr htr => ?_).trans (PMF.bind_const _ _)
    simp [GadgetTrace.observe, hin a tr htr]
  simp [hreal a₀, hreal a₁, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- `brokenMul` single-probe break (`{BrokenMulWire.unmaskedProd}`): `Game.advantage = 1`. -/
theorem advantage_brokenMul_probe_eq_one (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (n₀ : ℕ) [Nontrivial (F n₀)] :
    let O_int : Finset (BrokenMulWire (d n₀)) := {BrokenMulWire.unmaskedProd}
    let D : ProbeView (F n₀) (d := d n₀) (Wire := BrokenMulWire (d n₀)) O_int ∅ → Bool :=
      fun v => decide (v.internal ⟨BrokenMulWire.unmaskedProd, Finset.mem_singleton_self _⟩ = 1)
    Game.advantage
        (binaryProbeRealGame (fun n => brokenMul (F n) (d n))
          (binaryProbePointAdv n₀ O_int ∅ 1 1 D) n₀)
        (binaryProbeRealGame (fun n => brokenMul (F n) (d n))
          (binaryProbePointAdv n₀ O_int ∅ 0 1 D) n₀) = 1 := by
  intro O_int D
  rw [binaryProbeRealGame_pointAdv, binaryProbeRealGame_pointAdv]
  exact brokenMul_attack_advantage_one (F n₀) (d n₀)

/-- `brokenMul` fails concrete simulator indistinguishability at `1` internal probe (`ε < 2⁻¹`). -/
theorem not_indistinguishableWithin_brokenMul (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinaryProbeAdversary F (fun n => BrokenMulWire (d n)) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) [Nontrivial (F n₀)]
    (hWithin : ∀ adv, adv.intProbes n₀ = {BrokenMulWire.unmaskedProd} →
      adv.outProbes n₀ = ∅ → Within n₀ r₀ adv) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (BrokenMulWire (d n))) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun n => brokenMul (F n) (d n))
        (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv (fun n => brokenMul (F n) (d n))
    Within ε {BrokenMulWire.unmaskedProd} ∅ 1 0 1 _
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_brokenMul_probe_eq_one F n₀]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- Guessing `s₁` against `brokenMul` (`secondSecret = 1`, `1` probe) succeeds w.p. `1`. -/
theorem succProbability_brokenMulGuess_eq_one (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {d : ℕ → ℕ} (n₀ : ℕ) :
    Game.succProbability (binaryProbeGuessGame (fun n => brokenMul (F n) (d n))
      (binaryProbeGuessPointAdv n₀ {BrokenMulWire.unmaskedProd} ∅ 1
        fun v => v.internal ⟨BrokenMulWire.unmaskedProd, Finset.mem_singleton_self _⟩) n₀) = 1 :=
  binaryProbeGuess_succ_of_recover (fun n => brokenMul (F n) (d n)) n₀
    {BrokenMulWire.unmaskedProd} ∅ 1 _ fun _ _ hv => by
      rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
      rcases (PMF.mem_support_bind_iff _ _ _).mp hv' with ⟨b, hb, hv''⟩
      simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
      rcases hv'' with ⟨tr, htr, rfl⟩
      simp only [brokenMul, PMF.mem_support_map_iff] at htr
      rcases htr with ⟨out, _, rfl⟩
      simp [GadgetTrace.observe, decode_encodeSecret ha, decode_encodeSecret hb]

/-- `brokenMul` refutes `Game.SuccWithin` for any `ε n₀ r₀ < 1` at `1` internal probe. -/
theorem not_succWithin_brokenMulGuess (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinaryProbeGuessAdversary F (fun n => BrokenMulWire (d n)) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = {BrokenMulWire.unmaskedProd} →
      adv.outProbes n₀ = ∅ → Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (binaryProbeGuessGame fun n => brokenMul (F n) (d n)) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (binaryProbeGuessPointAdv n₀ {BrokenMulWire.unmaskedProd} ∅ 1 _)
    (hWithin _ (by simp [binaryProbeGuessPointAdv]) (by simp [binaryProbeGuessPointAdv]))
    (by rw [succProbability_brokenMulGuess_eq_one F n₀]; exact hε)

/-- Separation between `t`-PINI and `t`-SNI (`idGadget`): although `idGadget` is `t`-PINI, no
simulator `(selI, sim)` satisfying the `t`-SNI budget `(selI n₀ ∅ {0}).card = 0` achieves concrete
`ε`-indistinguishability on `unarySharingRealGame` for `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_idGadget_tSNI (F : ℕ → Type*) [∀ n, Zero (F n)]
    {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnarySharingAdversary F (fun _ => Empty) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = {0} → Within n₀ r₀ adv)
    {a₀ a₁ : F n₀} (hne : a₀ ≠ a₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ (selI : ∀ n, Finset Empty → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
        (sim : ∀ n (O_int : Finset Empty) (O_out : Finset (Fin (d n + 1))),
          ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (selI n₀ ∅ {0}).card = 0 ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => idGadget (F n) (d n))
        (unarySharingIdealGame selI sim) Within ε := by
  classical
  rintro ⟨selI, sim, hcard, hsim⟩
  let mkAdv := fun c : F n₀ => UnarySharingAdversary.mk (F := F) (Wire := fun _ => Empty) (d := d)
    (fun _ => ∅) (fun m => if hm : m = n₀ then hm.symm ▸ {0} else ∅)
    (fun m => if hm : m = n₀ then hm.symm ▸ PMF.pure (fun _ => c) else PMF.pure 0)
    (fun m => if hm : m = n₀ then by
        subst hm
        exact fun _ v => PMF.pure (if v.output ⟨0, by simp⟩ = a₀ then true else false)
      else fun _ _ => PMF.pure false)
  have hid : unarySharingIdealGame selI sim (mkAdv a₀) n₀ =
      unarySharingIdealGame selI sim (mkAdv a₁) n₀ := by
    simp only [unarySharingIdealGame, mkAdv, ↓reduceDIte, PMF.pure_bind]
    rw [show (selI n₀ ∅ (if hm : n₀ = n₀ then {0} else ∅)).restrict (fun _ => a₀) =
        (selI n₀ ∅ (if hm : n₀ = n₀ then {0} else ∅)).restrict (fun _ => a₁) from funext fun i =>
      absurd (Finset.card_pos.mpr ⟨i.val, by simpa only [↓reduceDIte] using i.property⟩) (by omega)]
  have hreal0 : unarySharingRealGame (fun n => idGadget (F n) (d n)) (mkAdv a₀) n₀ =
      PMF.pure true := by simp [unarySharingRealGame, mkAdv, idGadget, UnaryGadget.observe,
    GadgetTrace.observe, Finset.restrict]
  have hreal1 : unarySharingRealGame (fun n => idGadget (F n) (d n)) (mkAdv a₁) n₀ =
      PMF.pure false := by simp [unarySharingRealGame, mkAdv, idGadget, UnaryGadget.observe,
    GadgetTrace.observe, Finset.restrict, hne.symm]
  exact not_indistinguishableWithin_of_agreeing_ideal
    (hWithin _ rfl (by simp [mkAdv])) (hWithin _ rfl (by simp [mkAdv])) hid
    (by rw [hreal0, hreal1, Game.advantage_pure_false, Game.succProbability]
        simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num)) hsim

private theorem fin_last_ne_zero {k : ℕ} (hk : 1 ≤ k) : Fin.last k ≠ (0 : Fin (k + 1)) := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv; omega

/-- `k`-probe set on `MulWire k` breaking unrefreshed diagonal ISW fan-out over `ZMod 2`. -/
@[expose] def diagBadProbes (k : ℕ) : Finset (MulWire k) :=
  insert (MulWire.prod 0 (Fin.last k))
    (((Finset.univ.erase 0).erase (Fin.last k)).image MulWire.inA)

/-- `diagBadProbes k` uses at most `k` internal wires. -/
theorem card_diagBadProbes_le {k : ℕ} (hk : 1 ≤ k) : (diagBadProbes k).card ≤ k := by
  have hle : (((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).image MulWire.inA).card ≤
      k - 1 := by
    calc (((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).image MulWire.inA).card
        ≤ ((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).card := Finset.card_image_le
      _ = (Finset.univ.erase (0 : Fin (k + 1))).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fin_last_ne_zero hk, Finset.mem_univ _⟩)
      _ = k - 1 := by simp
  exact (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right hle 1).trans_eq (Nat.sub_add_cancel hk))

/-- Deterministic Boolean test on `diagBadProbes k`: returns `true` iff `a 0 * a (Fin.last k) = 1`
and all other shares `a i` (`i ≠ 0, Fin.last k`) vanish. -/
@[expose] def diagBadTest {k : ℕ} (v : @ProbeView (ZMod 2) k (MulWire k) (diagBadProbes k) ∅) :
    Bool :=
  decide (v.internal ⟨MulWire.prod 0 (Fin.last k), Finset.mem_insert_self _ _⟩ = 1 ∧
    ∀ i : Fin (k + 1), ∀ hi : i ≠ 0 ∧ i ≠ Fin.last k,
      v.internal ⟨MulWire.inA i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi.2, Finset.mem_erase.mpr
          ⟨hi.1, Finset.mem_univ _⟩⟩))⟩ = 0)

private theorem diagBadTest_observe_iswMul {k : ℕ} (a : Sharing (ZMod 2) k)
    (tr : GadgetTrace (ZMod 2) k (MulWire k))
    (htr : tr ∈ ((iswMul (ZMod 2) k).diag.eval a).support) :
    diagBadTest (GadgetTrace.observe (diagBadProbes k) ∅ tr) =
      decide (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) := by
  simp only [BinaryGadget.diag, iswMul, PMF.mem_support_map_iff] at htr
  rcases htr with ⟨r, _, rfl⟩
  simp [diagBadTest, GadgetTrace.observe, iswMulTrace]

private theorem diagBadTest_eq_false_on_one {k : ℕ} (hk : 1 ≤ k) (a : Sharing (ZMod 2) k)
    (hdec : decode a = 1) :
    decide (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) =
      false := by
  refine decide_eq_false ?_
  rintro ⟨hmul, hzero⟩
  obtain ⟨ha0, haLast⟩ : a 0 = 1 ∧ a (Fin.last k) = 1 :=
    (show ∀ x y : ZMod 2, x * y = 1 → x = 1 ∧ y = 1 from by decide) _ _ hmul
  have hsum : ∑ i : Fin (k + 1), a i = a 0 + a (Fin.last k) := by
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ (0 : Fin (k + 1))),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (k + 1))) a
        (Finset.mem_erase.mpr ⟨fin_last_ne_zero hk, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k), a i = 0 :=
      Finset.sum_eq_zero fun i hi =>
        hzero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero]
  have hcontra : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2) = 1 + 1 := by decide
      _ = a 0 + a (Fin.last k) := by rw [ha0, haLast]
      _ = decode a := hsum.symm
      _ = 1 := hdec
  exact absurd hcontra (by decide)

private theorem diagBadTest_iff_restrict_on_zero {k : ℕ} (hk : 1 ≤ k) (a : Sharing (ZMod 2) k)
    (hdec : decode a = 0) :
    let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
    have h0 : (0 : Fin (k + 1)) ∈ S :=
      Finset.mem_erase.mpr ⟨(fin_last_ne_zero hk).symm, Finset.mem_univ _⟩
    (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) ↔
      Pi.single ⟨0, h0⟩ 1 = S.restrict a := by
  intro S h0
  constructor
  · rintro ⟨hmul, hzero⟩
    have ha0 : a 0 = 1 :=
      (show ∀ x y : ZMod 2, x * y = 1 → x = 1 from by decide) _ _ hmul
    funext i
    by_cases hi : i = ⟨0, h0⟩
    · subst hi; simp [S, Finset.restrict, ha0]
    · have hi0 : i.val ≠ 0 := fun h => hi (Subtype.ext h)
      have hiL : i.val ≠ Fin.last k := (Finset.mem_erase.mp i.property).1
      simp [Pi.single_eq_of_ne hi, Finset.restrict, (hzero i.val hi0 hiL).symm]
  · intro heq
    have ha0 : a 0 = 1 := by simpa [Finset.restrict] using (congrFun heq ⟨0, h0⟩).symm
    have hzero : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0 := fun i hi0 hiL => by
      have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hiL, Finset.mem_univ _⟩
      have hi_ne : (⟨i, hiS⟩ : ↥S) ≠ ⟨0, h0⟩ := fun h => hi0 (congrArg Subtype.val h)
      simpa [Pi.single_eq_of_ne hi_ne, Finset.restrict] using (congrFun heq ⟨i, hiS⟩).symm
    have hsumS : ∑ i ∈ S, a i = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))
        (fun i hi hi0 => hzero i hi0 (Finset.mem_erase.mp hi).1) (fun h => absurd h0 h), ha0]
    have htot : a (Fin.last k) + ∑ i ∈ S, a i = 0 := by
      simpa [S, decode] using
        (Finset.add_sum_erase Finset.univ a (Finset.mem_univ (Fin.last k))).trans hdec
    have haLast : a (Fin.last k) = 1 := by
      rw [hsumS] at htot
      exact (eq_neg_of_add_eq_zero_left htot).trans (by decide)
    exact ⟨by rw [ha0, haLast]; decide, hzero⟩

private theorem iswMul_diag_zmod2_dist_on_zero {k : ℕ} (hk : 1 ≤ k) :
    (((encodeSecret k (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) true =
      ((2 : ℕ) ^ k : ℝ≥0∞)⁻¹ := by
  let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  have hScard : S.card ≤ k := by simp [S]
  have h0 : (0 : Fin (k + 1)) ∈ S :=
    Finset.mem_erase.mpr ⟨(fin_last_ne_zero hk).symm, Finset.mem_univ _⟩
  let targetS : ↥S → ZMod 2 := Pi.single ⟨0, h0⟩ 1
  have hmap : (((encodeSecret k (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) =
      ((encodeSecret k (0 : ZMod 2)).map S.restrict).bind
        fun aS => PMF.pure (decide (targetS = aS)) := by
    rw [← PMF.bind_pure_comp, PMF.bind_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    rw [UnaryGadget.observe, PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (targetS = S.restrict a))) fun tr htr => ?_).trans
      (PMF.bind_const _ _)
    simp only [Function.comp_apply, diagBadTest_observe_iswMul _ tr htr]
    exact congrArg PMF.pure (decide_eq_decide.mpr
      (diagBadTest_iff_restrict_on_zero hk a (decode_encodeSecret ha)))
  rw [hmap, encodeSecret_map_restrict hScard 0]
  have hcardS : Fintype.card (↥S → ZMod 2) = 2 ^ k := by
    have : S.card = k := by simp [S]
    simp [Fintype.card_pi, ZMod.card, this]
  simp [hcardS]

private theorem iswMul_diag_zmod2_dist_on_one {k : ℕ} (hk : 1 ≤ k) :
    (((encodeSecret k (1 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) =
      PMF.pure false := by
  rw [← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
    fun v hv => ?_).trans (PMF.bind_const _ _)
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  rw [Function.comp_apply, diagBadTest_observe_iswMul a tr htr,
    diagBadTest_eq_false_on_one hk a (decode_encodeSecret ha)]

/-- Exact `(2 ^ d n₀)⁻¹` probing break on `(iswMul (ZMod 2) d).diag` (`≤ d n₀` probes). -/
theorem advantage_iswMul_diag_zmod2_eq {d : ℕ → ℕ} (n₀ : ℕ) (hd : 1 ≤ d n₀) :
    Game.advantage
      (unaryProbeRealGame (fun n => (iswMul (ZMod 2) (d n)).diag)
        (unaryProbePointAdv n₀ (diagBadProbes (d n₀)) ∅ 0 diagBadTest) n₀)
      (unaryProbeRealGame (fun n => (iswMul (ZMod 2) (d n)).diag)
        (unaryProbePointAdv n₀ (diagBadProbes (d n₀)) ∅ 1 diagBadTest) n₀) =
      ((2 : ℝ≥0) ^ d n₀)⁻¹ := by
  rw [unaryProbeRealGame_pointAdv, unaryProbeRealGame_pointAdv,
    iswMul_diag_zmod2_dist_on_one hd, Game.advantage_pure_false, Game.succProbability,
    iswMul_diag_zmod2_dist_on_zero hd]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- No simulator achieves `ε n₀ r₀ < (2 ^ (d n₀ + 1))⁻¹` against `(iswMul (ZMod 2) d).diag`. -/
theorem not_indistinguishableWithin_iswMul_diag_zmod2 {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnaryProbeAdversary (fun _ => ZMod 2) (fun n => MulWire (d n)) d →
      Prop) (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hd : 1 ≤ d n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = diagBadProbes (d n₀) → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv) (hε : ε n₀ r₀ < ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (MulWire (d n))) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun n => (iswMul (ZMod 2) (d n)).diag)
        (unaryProbeIdealGame sim) Within ε := by
  refine not_indistinguishableWithin_unaryProbe_pointAdv
    (fun n => (iswMul (ZMod 2) (d n)).diag) Within ε (diagBadProbes (d n₀)) ∅ 0 1 diagBadTest
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv])) ?_
  rw [advantage_iswMul_diag_zmod2_eq n₀ hd]
  exact lt_of_lt_of_eq (add_lt_add hε hε) (by rw [pow_succ', ← two_mul, mul_inv, two_mul]; ring)

/-- Using `idGadget` as refresh in `fanoutWithRefresh` inherits the `(2 ^ d n₀)⁻¹` break. -/
theorem advantage_fanoutWithId_iswMul_zmod2_eq {d : ℕ → ℕ} (n₀ : ℕ) (hd : 1 ≤ d n₀) :
    let O_int : Finset (SeqWire Empty (MulWire (d n₀)) (d n₀)) :=
      open scoped Classical in (diagBadProbes (d n₀)).image SeqWire.second
    let D : ProbeView (ZMod 2) (d := d n₀) (Wire := SeqWire Empty (MulWire (d n₀)) (d n₀))
        O_int ∅ → Bool := fun v =>
      diagBadTest ⟨fun i => v.internal ⟨SeqWire.second i.val,
        open scoped Classical in Finset.mem_image_of_mem _ i.property⟩,
        fun j => (Finset.notMem_empty j.val).elim j.property⟩
    Game.advantage
      (unaryProbeRealGame
        (fun n => (iswMul (ZMod 2) (d n)).fanoutWithRefresh (idGadget (ZMod 2) (d n)))
        (unaryProbePointAdv n₀ O_int ∅ 0 D) n₀)
      (unaryProbeRealGame
        (fun n => (iswMul (ZMod 2) (d n)).fanoutWithRefresh (idGadget (ZMod 2) (d n)))
        (unaryProbePointAdv n₀ O_int ∅ 1 D) n₀) = ((2 : ℝ≥0) ^ d n₀)⁻¹ := by
  classical
  intro O_int D
  have hobs : ∀ s : ZMod 2,
      ((encodeSecret (d n₀) s).bind
        (((iswMul (ZMod 2) (d n₀)).fanoutWithRefresh (idGadget (ZMod 2) (d n₀))).observe
          O_int ∅)).map D =
      ((encodeSecret (d n₀) s).bind
        ((iswMul (ZMod 2) (d n₀)).diag.observe (diagBadProbes (d n₀)) ∅)).map diagBadTest := by
    intro s
    simp only [BinaryGadget.fanoutWithRefresh, BinaryGadget.diag, idGadget,
      UnaryGadget.observe, GadgetTrace.observe, ← PMF.bind_pure_comp, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, D]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun tr _ =>
        congrArg PMF.pure (congrArg diagBadTest (congrArg (ProbeView.mk _)
          (funext fun j => (Finset.notMem_empty j.val).elim j.property)))
  rw [unaryProbeRealGame_pointAdv, unaryProbeRealGame_pointAdv, hobs 0, hobs 1,
    ← unaryProbeRealGame_pointAdv (fun n => (iswMul (ZMod 2) (d n)).diag) n₀ _ ∅ 0 diagBadTest,
    ← unaryProbeRealGame_pointAdv (fun n => (iswMul (ZMod 2) (d n)).diag) n₀ _ ∅ 1 diagBadTest]
  exact advantage_iswMul_diag_zmod2_eq n₀ hd

/-- Exact uniform-secret guessing probability `1 / 2 + (2 ^ (d n₀ + 1))⁻¹` (`3 / 4` at `d = 1`)
on unrefreshed `(iswMul (ZMod 2) d).diag` using `d n₀` internal probes. Contrast `iswSquare`, which
achieves exact `1 / 2` on `≤ d n₀` probes. -/
theorem succProbability_iswMul_diag_guess_zmod2 {d : ℕ → ℕ} (n₀ : ℕ) (hd : 1 ≤ d n₀) :
    Game.succProbability (unaryProbeGuessGame (fun n => (iswMul (ZMod 2) (d n)).diag)
      (unaryProbeGuessPointAdv n₀ (diagBadProbes (d n₀)) ∅
        fun v => if diagBadTest v then 0 else 1) n₀) =
      (2 : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹ := by
  have heq0 : (fun v : ProbeView (ZMod 2) (d := d n₀) (Wire := MulWire (d n₀))
      (diagBadProbes (d n₀)) ∅ => decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 0)) =
      diagBadTest := funext fun v => by cases diagBadTest v <;> decide
  have heq1 : (fun v : ProbeView (ZMod 2) (d := d n₀) (Wire := MulWire (d n₀))
      (diagBadProbes (d n₀)) ∅ => decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 1)) =
      not ∘ diagBadTest := funext fun v => by
    simp only [Function.comp_def]; cases diagBadTest v <;> decide
  have h0 : (((encodeSecret (d n₀) (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) (d n₀)).diag.observe (diagBadProbes (d n₀)) ∅)).bind fun v =>
        PMF.pure (decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 0))) true =
      ((2 : ℕ) ^ d n₀ : ℝ≥0∞)⁻¹ := by
    change (PMF.map _ _) true = _; rw [heq0]; exact iswMul_diag_zmod2_dist_on_zero hd
  have h1 : (((encodeSecret (d n₀) (1 : ZMod 2)).bind
      ((iswMul (ZMod 2) (d n₀)).diag.observe (diagBadProbes (d n₀)) ∅)).bind fun v =>
        PMF.pure (decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 1))) true = 1 := by
    change (PMF.map _ _) true = 1
    rw [heq1, ← PMF.map_comp, iswMul_diag_zmod2_dist_on_one hd, ← PMF.bind_pure_comp, PMF.pure_bind]
    simp
  have hu : ∀ x : ZMod 2, (PMF.uniformOfFintype (ZMod 2)) x = (2 : ℝ≥0∞)⁻¹ := fun x => by
    simp [ZMod.card]
  have hval : (unaryProbeGuessGame (fun n => (iswMul (ZMod 2) (d n)).diag)
      (unaryProbeGuessPointAdv n₀ (diagBadProbes (d n₀)) ∅
        fun v => if diagBadTest v then 0 else 1) n₀) true =
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℕ) ^ d n₀ : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * 1 := by
    rw [unaryProbeGuessGame_pointAdv, PMF.bind_apply, tsum_fintype,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide),
      hu 0, hu 1, h0, h1]
  rw [Game.succProbability, hval, mul_one,
    ENNReal.toNNReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp), ENNReal.toNNReal_mul]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, pow_succ',
    mul_comm, add_comm]

/-- No `ε n₀ r₀ < 2⁻¹ + (2 ^ (d n₀ + 1))⁻¹` guessing bound holds on unrefreshed
`(iswMul (ZMod 2) d).diag` when `Within` admits `diagBadProbes (d n₀)` (`≤ d n₀` probes). -/
theorem not_succWithin_iswMul_diag_guess_zmod2 {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnaryProbeGuessAdversary (fun _ => ZMod 2) (fun n => MulWire (d n)) d →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hd : 1 ≤ d n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = diagBadProbes (d n₀) → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹) :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun n => (iswMul (ZMod 2) (d n)).diag) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀
    (unaryProbeGuessPointAdv n₀ (diagBadProbes (d n₀)) ∅
      fun v => if diagBadTest v then 0 else 1)
    (hWithin _ (by simp [unaryProbeGuessPointAdv]) (by simp [unaryProbeGuessPointAdv]))
    (by rw [succProbability_iswMul_diag_guess_zmod2 n₀ hd]; exact hε)

end Masking

end Primitives

end Crypto

end Cslib
