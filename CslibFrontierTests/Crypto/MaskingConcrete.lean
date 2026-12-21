/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Masking.Concrete

/-!
# Concrete Probing-Security, Composition, and Sharpness Tests for Masking

External-`module` tests covering `CslibFrontier/Crypto/Primitives/Masking/Concrete.lean`:
* Concrete `ZMod 2` (`t = 1`, `t = 2`) and `ZMod 3` (`t = 1`) ISW instantiations
  (`maskedAdd`, `iswRefresh`, `iswMul`, `iswSquare`) and exact `Game.SuccWithin` guessing bounds.
* Structural `Game.IndistinguishableWithin` transfers (`seq`, `fanoutWithRefresh`, `diag`,
  `wireBinary`) and characterization iff equivalences.
* Probability-`1` and `(2 ^ d)⁻¹` / `1 / 2 + (2 ^ (d + 1))⁻¹` sharpness separations (`d + 1`
  output/input probes, deterministic encodings, `brokenMul`, `idGadget` `t`-PINI vs `t`-SNI, and
  unrefreshed diagonal ISW fan-out at `d = 1` and `d = 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MaskingConcrete

open Cslib.Crypto Cslib.Crypto.Primitives.Masking Cslib.Probability
open scoped NNReal

/-! ### Concrete ISW instantiations and uniform-secret guessing bounds -/

example :
    ∃ (S : ℕ → Finset (AddWire 1) → Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (AddWire 1)) (O_out : Finset (Fin 2)),
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) →
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun _ => maskedAdd (ZMod 2) 1)
        (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        (WithinBinarySharingBound fun _ => 1) (fun _ _ => 0) :=
  maskedAdd_tPINI_indistinguishableWithin (fun _ => ZMod 2)
    (WithinBinarySharingBound fun _ => 1) fun _ _ _ hle => hle

example :
    ∃ (selI : ℕ → Finset (RefreshWire 2) → Finset (Fin 3) → Finset (Fin 3))
      (sim : ∀ n (O_int : Finset (RefreshWire 2)) (O_out : Finset (Fin 3)),
        ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 2 →
        (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => iswRefresh (ZMod 2) 2)
        (unarySharingIdealGame selI sim)
        (WithinUnarySharingBound fun _ => 2) (fun _ _ => 0) :=
  iswRefresh_tSNI_indistinguishableWithin (fun _ => ZMod 2)
    (WithinUnarySharingBound fun _ => 2) fun _ _ _ hle => hle

example :
    ∃ sim : ℕ → ∀ (O_int : Finset (RefreshWire 2)) (O_out : Finset (Fin 3)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => iswRefresh (ZMod 2) 2)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 2) (fun _ _ => 0) := by
  obtain ⟨selI, sim, hcard, hshare⟩ := iswRefresh_tSNI_indistinguishableWithin (fun _ => ZMod 2)
    (WithinUnarySharingBound fun _ => 2) fun _ _ _ hle => hle
  refine ⟨_, unaryProbe_indistinguishableWithin_of_sharingSim (fun _ => iswRefresh (ZMod 2) 2)
    selI sim hshare (fun _ r => r) (fun n _ adv hadv => (hcard n _ _ hadv).trans (by
      exact Nat.le_trans (Nat.le_add_right _ _) hadv)) ?_⟩
  · intro _ _ _ _ hadv hi ho
    simpa [WithinUnarySharingBound, WithinUnaryProbeBound, hi, ho] using hadv

example :
    Game.SuccWithin (unaryProbeGuessGame fun _ => iswRefresh (ZMod 2) 2)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
      (fun _ (_ : Unit) => (2 : ℝ≥0)⁻¹) := by
  have h := succWithin_unaryProbeGuess_of_isTProbingSecure (fun _ => iswRefresh (ZMod 2) 2)
    (fun _ => 2) (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
    (fun _ =>
      (UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 2)).probingSecure_of_uniformSharing
        le_rfl)
    (fun _ _ _ hle => hle)
  simpa [ZMod.card] using h

example :
    Game.SuccWithin (unaryProbeGuessGame fun _ => iswRefresh (ZMod 3) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (3 : ℝ≥0)⁻¹) := by
  have h := succWithin_unaryProbeGuess_of_isTProbingSecure (fun _ => iswRefresh (ZMod 3) 1)
    (fun _ => 1) (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ =>
      (UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 3) 1)).probingSecure_of_uniformSharing
        le_rfl)
    (fun _ _ _ hle => hle)
  simpa [ZMod.card] using h

example :
    ∃ (selIa selIb : ℕ → Finset (MulWire 2) → Finset (Fin 3) → Finset (Fin 3))
      (sim : ∀ n (O_int : Finset (MulWire 2)) (O_out : Finset (Fin 3)),
        ((i : selIa n O_int O_out) → ZMod 2) → ((i : selIb n O_int O_out) → ZMod 2) →
        PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 2 →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun _ => iswMul (ZMod 2) 2)
        (binarySharingIdealGame selIa selIb sim)
        (WithinBinarySharingBound fun _ => 2) (fun _ _ => 0) :=
  iswMul_tSNI_indistinguishableWithin (fun _ => ZMod 2)
    (WithinBinarySharingBound fun _ => 2) fun _ _ _ hle => hle

example :
    Game.SuccWithin (binaryProbeGuessGame fun _ => iswMul (ZMod 2) 2)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
      (fun _ (_ : Unit) => (2 : ℝ≥0)⁻¹) := by
  have h := succWithin_binaryProbeGuess_of_isTProbingSecure (fun _ => iswMul (ZMod 2) 2)
    (fun _ => 2) (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
    (fun _ =>
      (BinaryGadget.IsTSNI.toIsTNI (iswMul_isTSNI (ZMod 2) 2)).probingSecure_of_uniformSharing
        le_rfl)
    (fun _ _ _ hle => hle)
  simpa [ZMod.card] using h

example :
    (∃ (selI : ℕ → Finset (SeqWire (RefreshWire 1) (MulWire 1) 1) → Finset (Fin 2) →
        Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (SeqWire (RefreshWire 1) (MulWire 1) 1)) (O_out : Finset (Fin 2)),
        ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => iswSquare (ZMod 2) 1)
        (unarySharingIdealGame selI sim) (WithinUnarySharingBound fun _ => 1) (fun _ _ => 0)) ∧
    (∃ sim : ℕ → ∀ (O_int : Finset (SeqWire (RefreshWire 1) (MulWire 1) 1))
        (O_out : Finset (Fin 2)), PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => iswSquare (ZMod 2) 1)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1) (fun _ _ => 0)) :=
  iswSquare_concrete_security (fun _ => ZMod 2)
    (WithinUnarySharingBound fun _ => 1) (WithinUnaryProbeBound fun _ => 1)
    (fun _ _ _ hle => hle) (fun _ _ _ hle => hle)

example :
    Game.SuccWithin (unaryProbeGuessGame fun _ => iswSquare (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (2 : ℝ≥0)⁻¹) := by
  have h := succWithin_unaryProbeGuess_of_isTProbingSecure (fun _ => iswSquare (ZMod 2) 1)
    (fun _ => 1) (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ => iswSquare_isTProbingSecure (ZMod 2) 1) (fun _ _ _ hle => hle)
  simpa [ZMod.card] using h

example :
    ∃ sim : ℕ → ∀ (O_int : Finset (RefreshWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => iswRefresh (ZMod 2) 1)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1) (fun _ _ => 0) :=
  (UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    (fun _ => iswRefresh (ZMod 2) 1) (fun _ => 1)).mp fun _ =>
      (UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 1)).probingSecure_of_uniformSharing
        le_rfl

example :
    ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => iswMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 1) (fun _ _ => 0) :=
  (BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    (fun _ => iswMul (ZMod 2) 1) (fun _ => 1)).mp fun _ =>
      (BinaryGadget.IsTSNI.toIsTNI (iswMul_isTSNI (ZMod 2) 1)).probingSecure_of_uniformSharing
        le_rfl

/-! ### Compositional concrete transfers (`seq`, `fanoutWithRefresh`, `diag`, `wireBinary`) -/

example :
    ∃ (selI : ℕ → Finset (SeqWire (SeqWire (RefreshWire 1) (MulWire 1) 1) (RefreshWire 1) 1) →
        Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n
        (O_int : Finset (SeqWire (SeqWire (RefreshWire 1) (MulWire 1) 1) (RefreshWire 1) 1))
        (O_out : Finset (Fin 2)),
        ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin
        (unarySharingRealGame fun _ => (iswSquare (ZMod 2) 1).seq (iswRefresh (ZMod 2) 1))
        (unarySharingIdealGame selI sim) (WithinUnarySharingBound fun _ => 1) (fun _ _ => 0) :=
  seq_tSNI_indistinguishableWithin_of_isTSNI_isTNI (fun _ => iswSquare (ZMod 2) 1)
    (fun _ => iswRefresh (ZMod 2) 1) (fun _ => 1) (WithinUnarySharingBound fun _ => 1)
    (fun _ => iswSquare_isTSNI (ZMod 2) 1)
    (fun _ => UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 1))
    fun _ _ _ hle => hle

example :
    ∃ sim : ℕ → ∀
        (O_int : Finset (SeqWire (SeqWire (RefreshWire 1) (MulWire 1) 1) (RefreshWire 1) 1))
        (O_out : Finset (Fin 2)), PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin
        (unaryProbeRealGame fun _ => (iswSquare (ZMod 2) 1).seq (iswRefresh (ZMod 2) 1))
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1) (fun _ _ => 0) :=
  seq_unaryProbe_indistinguishableWithin_of_isTNI (fun _ => iswSquare (ZMod 2) 1)
    (fun _ => iswRefresh (ZMod 2) 1) (fun _ => 1) (WithinUnaryProbeBound fun _ => 1)
    (fun _ => UnaryGadget.IsTSNI.toIsTNI (iswSquare_isTSNI (ZMod 2) 1))
    (fun _ => UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 1))
    (fun _ => le_rfl) (fun _ _ _ hle => hle)

example :
    ∃ (S : ℕ → Finset (SeqWire Empty (RefreshWire 1) 1) → Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (SeqWire Empty (RefreshWire 1) 1)) (O_out : Finset (Fin 2)),
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin
        (unarySharingRealGame fun _ => (idGadget (ZMod 2) 1).seq (iswRefresh (ZMod 2) 1))
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        (WithinUnarySharingBound fun _ => 1) (fun _ _ => 0) :=
  seq_tPINI_indistinguishableWithin (fun _ => idGadget (ZMod 2) 1) (fun _ => iswRefresh (ZMod 2) 1)
    (fun _ => 1) (WithinUnarySharingBound fun _ => 1) (fun _ => idGadget_isTPINI (ZMod 2) 1 1)
    (fun _ => UnaryGadget.IsTSNI.toIsTPINI (iswRefresh_isTSNI (ZMod 2) 1)) (fun _ _ _ hle => hle)

example :
    ∃ (selI : ℕ → Finset (SeqWire (RefreshWire 1) (MulWire 1) 1) → Finset (Fin 2) →
        Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (SeqWire (RefreshWire 1) (MulWire 1) 1)) (O_out : Finset (Fin 2)),
        ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selI n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin
        (unarySharingRealGame fun _ =>
          (iswMul (ZMod 2) 1).fanoutWithRefresh (iswRefresh (ZMod 2) 1))
        (unarySharingIdealGame selI sim) (WithinUnarySharingBound fun _ => 1) (fun _ _ => 0) :=
  fanoutWithRefresh_tSNI_indistinguishableWithin (fun _ => iswRefresh (ZMod 2) 1)
    (fun _ => iswMul (ZMod 2) 1) (fun _ => 1) (WithinUnarySharingBound fun _ => 1)
    (fun _ => iswRefresh_isTSNI (ZMod 2) 1) (fun _ => iswMul_isTSNI (ZMod 2) 1)
    fun _ _ _ hle => hle

example :
    ∃ (S : ℕ → Finset (AddWire 1) → Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (AddWire 1)) (O_out : Finset (Fin 2)),
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => (maskedAdd (ZMod 2) 1).diag)
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        (WithinUnarySharingBound fun _ => 1) (fun _ _ => 0) :=
  diag_tPINI_indistinguishableWithin (fun _ => maskedAdd (ZMod 2) 1) (fun _ => 1)
    (WithinUnarySharingBound fun _ => 1) (fun _ => maskedAdd_isTPINI (ZMod 2) 1 1)
    fun _ _ _ hle => hle

example :
    ∃ (selIa selIb : ℕ → Finset (WireBinaryWire (RefreshWire 1) (RefreshWire 1) (MulWire 1) 1) →
        Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (WireBinaryWire (RefreshWire 1) (RefreshWire 1) (MulWire 1) 1))
        (O_out : Finset (Fin 2)),
        ((i : selIa n O_int O_out) → ZMod 2) → ((i : selIb n O_int O_out) → ZMod 2) →
        PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin
        (binarySharingRealGame fun _ =>
          wireBinary (iswRefresh (ZMod 2) 1) (iswRefresh (ZMod 2) 1) (iswMul (ZMod 2) 1))
        (binarySharingIdealGame selIa selIb sim)
        (WithinBinarySharingBound fun _ => 1) (fun _ _ => 0) :=
  wireBinary_tSNI_indistinguishableWithin (fun _ => iswRefresh (ZMod 2) 1)
    (fun _ => iswRefresh (ZMod 2) 1) (fun _ => iswMul (ZMod 2) 1) (fun _ => 1)
    (WithinBinarySharingBound fun _ => 1)
    (fun _ => UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 1))
    (fun _ => UnaryGadget.IsTSNI.toIsTNI (iswRefresh_isTSNI (ZMod 2) 1))
    (fun _ => iswMul_isTSNI (ZMod 2) 1) fun _ _ _ hle => hle

example :
    ∃ (S : ℕ → Finset (WireBinaryWire Empty Empty (AddWire 1) 1) → Finset (Fin 2) →
        Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (WireBinaryWire Empty Empty (AddWire 1) 1))
        (O_out : Finset (Fin 2)),
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) →
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin
        (binarySharingRealGame fun _ =>
          wireBinary (idGadget (ZMod 2) 1) (idGadget (ZMod 2) 1) (maskedAdd (ZMod 2) 1))
        (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        (WithinBinarySharingBound fun _ => 1) (fun _ _ => 0) :=
  wireBinary_tPINI_indistinguishableWithin (fun _ => idGadget (ZMod 2) 1)
    (fun _ => idGadget (ZMod 2) 1) (fun _ => maskedAdd (ZMod 2) 1) (fun _ => 1)
    (WithinBinarySharingBound fun _ => 1) (fun _ => idGadget_isTPINI (ZMod 2) 1 1)
    (fun _ => idGadget_isTPINI (ZMod 2) 1 1) (fun _ => maskedAdd_isTPINI (ZMod 2) 1 1)
    fun _ _ _ hle => hle

/-! ### Sharpness separations -/

private theorem idGadget_eval_decode {d : ℕ} (a : Sharing (ZMod 2) d)
    (tr : GadgetTrace (ZMod 2) d Empty) (htr : tr ∈ ((idGadget (ZMod 2) d).eval a).support) :
    decode tr.output = decode a := by
  simp only [idGadget, PMF.mem_support_pure_iff] at htr
  subst htr
  rfl

private theorem iswMul_eval_inA {d : ℕ} (a b : Sharing (ZMod 2) d)
    (tr : GadgetTrace (ZMod 2) d (MulWire d))
    (htr : tr ∈ ((iswMul (ZMod 2) d).eval a b).support) (i : Fin (d + 1)) :
    tr.wires (MulWire.inA i) = a i := by
  simp only [iswMul, PMF.mem_support_map_iff] at htr
  rcases htr with ⟨r, _, rfl⟩
  simp [iswMulTrace]

private theorem iswMul_eval_decode {d : ℕ} (a b : Sharing (ZMod 2) d)
    (tr : GadgetTrace (ZMod 2) d (MulWire d))
    (htr : tr ∈ ((iswMul (ZMod 2) d).eval a b).support) :
    decode tr.output = decode a * decode b :=
  iswMul_correct a b htr

-- `(d + 1)` output probes break unary gadgets (`idGadget`, `advantage = 1`, `guess = 1`)
example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset Empty) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => idGadget (ZMod 2) 1)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_unaryProbe_fullOut (fun _ => idGadget (ZMod 2) 1)
    (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinUnaryProbeBound, h1, h2])
    idGadget_eval_decode (s₀ := 0) (s₁ := 1) (by decide) (by norm_num)

example :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun _ => idGadget (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
      (fun _ (_ : Unit) => (4 : ℝ≥0)⁻¹ * 3) :=
  not_succWithin_unaryProbeGuess_fullOut (fun _ => idGadget (ZMod 2) 1)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
    (fun _ (_ : Unit) => (4 : ℝ≥0)⁻¹ * 3) 0 () (fun adv h1 h2 => by simp [h1, h2])
    idGadget_eval_decode (by norm_num)

-- `(d + 1)` output probes break binary `iswMul (ZMod 2) 1` (`advantage = 1`, `guess = 1`)
example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => iswMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_binaryProbe_fullOut (fun _ => iswMul (ZMod 2) 1)
    (WithinBinaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 () (· * ·)
    (fun adv h1 h2 => by simp [WithinBinaryProbeBound, h1, h2])
    iswMul_eval_decode (s₀ := 0) (s₁ := 1) (s₂ := 1) (by decide) (by norm_num)

example :
    ¬ Game.SuccWithin (binaryProbeGuessGame fun _ => iswMul (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
      (fun _ (_ : Unit) => (4 : ℝ≥0)⁻¹ * 3) :=
  not_succWithin_binaryProbeGuess_fullOut (fun _ => iswMul (ZMod 2) 1)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
    (fun _ (_ : Unit) => (4 : ℝ≥0)⁻¹ * 3) 0 () (· * ·) (fun adv h1 h2 => by simp [h1, h2])
    iswMul_eval_decode 1 id (fun s => by simp) (by norm_num)

-- `(d + 1)` internal input-wire probes (`O_out = ∅`) break both diagonal and binary `iswMul`
example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => (iswMul (ZMod 2) 1).diag)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_unaryProbe_fullIn (fun _ => (iswMul (ZMod 2) 1).diag)
    (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 () MulWire.inA
    (fun adv h1 h2 => by
      simp only [WithinUnaryProbeBound, h1, h2, Finset.card_empty, add_zero]
      exact Finset.card_image_le.trans (by simp))
    (fun a tr htr i => iswMul_eval_inA a a tr htr i) (s₀ := 0) (s₁ := 1) (by decide) (by norm_num)

example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => iswMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_binaryProbe_fullIn (fun _ => iswMul (ZMod 2) 1)
    (WithinBinaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 () MulWire.inA
    (fun adv h1 h2 => by
      simp only [WithinBinaryProbeBound, h1, h2, Finset.card_empty, add_zero]
      exact Finset.card_image_le.trans (by simp))
    iswMul_eval_inA (s₀ := 0) (s₁ := 1) (s₂ := 0) (by decide) (by norm_num)

-- Deterministic unmasked sharings allow a `1`-probe attack with `advantage = 1`
example :
    let a₀ : Sharing (ZMod 2) 1 := ![1, 0]
    let a₁ : Sharing (ZMod 2) 1 := ![0, 1]
    Game.advantage
      (unarySharingRealGame (fun _ => (iswMul (ZMod 2) 1).diag)
        (unarySharingDetAdv 0 (MulWire.inA 0) a₀ (a₀ 0)) 0)
      (unarySharingRealGame (fun _ => (iswMul (ZMod 2) 1).diag)
        (unarySharingDetAdv 0 (MulWire.inA 0) a₁ (a₀ 0)) 0) = 1 :=
  advantage_unarySharing_singleIn_eq_one (fun _ => (iswMul (ZMod 2) 1).diag) 0 (MulWire.inA 0) 0
    (fun a tr htr => iswMul_eval_inA a a tr htr 0) (a₀ := ![1, 0]) (a₁ := ![0, 1]) (by decide)

-- `brokenMul` breaks with `1` internal probe (`advantage = 1`, `guess = 1`)
example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (BrokenMulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => brokenMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_brokenMul (fun _ => ZMod 2)
    (WithinBinaryProbeBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinBinaryProbeBound, h1, h2]) (by norm_num)

example :
    ¬ Game.SuccWithin (binaryProbeGuessGame fun _ => brokenMul (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (9 : ℝ≥0)⁻¹ * 8) :=
  not_succWithin_brokenMulGuess (fun _ => ZMod 2)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ (_ : Unit) => (9 : ℝ≥0)⁻¹ * 8) 0 () (fun adv h1 h2 => by simp [h1, h2]) (by norm_num)

-- `idGadget` is `1`-PINI yet fails `1`-SNI (`(selI 0 ∅ {0}).card = 0`)
example :
    ¬ ∃ (selI : ℕ → Finset Empty → Finset (Fin 2) → Finset (Fin 2))
        (sim : ∀ n (O_int : Finset Empty) (O_out : Finset (Fin 2)),
          ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (selI 0 ∅ {0}).card = 0 ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => idGadget (ZMod 2) 1)
        (unarySharingIdealGame selI sim) (WithinUnarySharingBound fun _ => 1)
        (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_idGadget_tSNI (fun _ => ZMod 2)
    (WithinUnarySharingBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinUnarySharingBound, h1, h2]) (a₀ := 0) (a₁ := 1) (by decide)
    (by norm_num)

-- Unrefreshed `(iswMul (ZMod 2) d).diag` and `fanoutWithRefresh (idGadget ...)` break at `d = 1, 2`
example :
    Game.advantage
      (unaryProbeRealGame (fun _ => (iswMul (ZMod 2) 1).diag)
        (unaryProbePointAdv 0 (diagBadProbes 1) ∅ 0 diagBadTest) 0)
      (unaryProbeRealGame (fun _ => (iswMul (ZMod 2) 1).diag)
        (unaryProbePointAdv 0 (diagBadProbes 1) ∅ 1 diagBadTest) 0) = (2 : ℝ≥0)⁻¹ := by
  simpa using advantage_iswMul_diag_zmod2_eq (d := fun _ => 1) 0 le_rfl

example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => (iswMul (ZMod 2) 1).diag)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1)
        (fun _ _ => (5 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_iswMul_diag_zmod2 (d := fun _ => 1)
    (WithinUnaryProbeBound fun _ => 1) (fun _ _ => (5 : ℝ≥0)⁻¹) 0 () le_rfl
    (fun _ h1 h2 => by simpa [WithinUnaryProbeBound, h1, h2] using card_diagBadProbes_le le_rfl)
    (by norm_num)

example :
    Game.succProbability (unaryProbeGuessGame (fun _ => (iswMul (ZMod 2) 1).diag)
      (unaryProbeGuessPointAdv 0 (diagBadProbes 1) ∅ fun v => if diagBadTest v then 0 else 1) 0) =
      (4 : ℝ≥0)⁻¹ * 3 := by
  rw [succProbability_iswMul_diag_guess_zmod2 (d := fun _ => 1) 0 le_rfl]
  norm_num

example :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun _ => (iswMul (ZMod 2) 1).diag)
      (fun _ (_ : Unit) adv => adv.intProbes 0 = diagBadProbes 1 ∧ adv.outProbes 0 = ∅)
      (fun _ (_ : Unit) => (8 : ℝ≥0)⁻¹ * 5) :=
  not_succWithin_iswMul_diag_guess_zmod2 (d := fun _ => 1)
    (fun _ (_ : Unit) adv => adv.intProbes 0 = diagBadProbes 1 ∧ adv.outProbes 0 = ∅)
    (fun _ (_ : Unit) => (8 : ℝ≥0)⁻¹ * 5) 0 () (by decide) (fun adv h1 h2 => ⟨h1, h2⟩) (by norm_num)

example :
    Game.advantage
      (unaryProbeRealGame
        (fun _ => (iswMul (ZMod 2) 2).fanoutWithRefresh (idGadget (ZMod 2) 2))
        (unaryProbePointAdv 0 (open scoped Classical in (diagBadProbes 2).image SeqWire.second) ∅ 0
          fun v => diagBadTest ⟨fun i => v.internal ⟨SeqWire.second i.val,
            open scoped Classical in Finset.mem_image_of_mem _ i.property⟩,
            fun j => (Finset.notMem_empty j.val).elim j.property⟩) 0)
      (unaryProbeRealGame
        (fun _ => (iswMul (ZMod 2) 2).fanoutWithRefresh (idGadget (ZMod 2) 2))
        (unaryProbePointAdv 0 (open scoped Classical in (diagBadProbes 2).image SeqWire.second) ∅ 1
          fun v => diagBadTest ⟨fun i => v.internal ⟨SeqWire.second i.val,
            open scoped Classical in Finset.mem_image_of_mem _ i.property⟩,
            fun j => (Finset.notMem_empty j.val).elim j.property⟩) 0) = (4 : ℝ≥0)⁻¹ := by
  have h := advantage_fanoutWithId_iswMul_zmod2_eq (d := fun _ => 2) 0 (by decide)
  convert h using 2
  norm_num

example :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun _ => (iswMul (ZMod 2) 2).diag)
      (fun _ (_ : Unit) adv => adv.intProbes 0 = diagBadProbes 2 ∧ adv.outProbes 0 = ∅)
      (fun _ (_ : Unit) => (16 : ℝ≥0)⁻¹ * 9) :=
  not_succWithin_iswMul_diag_guess_zmod2 (d := fun _ => 2)
    (fun _ (_ : Unit) adv => adv.intProbes 0 = diagBadProbes 2 ∧ adv.outProbes 0 = ∅)
    (fun _ (_ : Unit) => (16 : ℝ≥0)⁻¹ * 9) 0 () (by decide) (fun adv h1 h2 => ⟨h1, h2⟩)
    (by norm_num)

end CslibFrontierTests.Crypto.MaskingConcrete
