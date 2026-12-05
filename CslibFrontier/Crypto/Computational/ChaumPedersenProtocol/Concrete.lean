/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Concrete security for the Chaum–Pedersen protocol

This module specializes the concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` security
framework of `CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete` to the ideal-nonce and
fair-coin Chaum–Pedersen Sigma protocol families (`PrimeOrderGroupFamily.chaumPedersenFamily` and
`PrimeOrderGroupFamily.chaumPedersenProbFamily`):

* **Concrete Attack Game 20.4 SHVZK**:
  `indistinguishableWithin_chvzkGame_chaumPedersen` gives `1 / 2 ^ n` concrete indistinguishability
  for `chaumPedersenFamily`, `indistinguishableWithin_chvzkGame_chaumPedersenProb` gives
  `2 / 2 ^ n` for the fair-coin `chaumPedersenProbFamily`, and
  `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition` gives
  `(k n) * (1 / 2) ^ n + (k n) * (1 / 2) ^ n` under `k`-fold parallel repetition.
* **Concrete `k`-fold parallel soundness amplification**:
  `chaumPedersen_parallelRepetition_rbrSound`, `chaumPedersen_parallelRepetition_sound`, and
  `chaumPedersenProb_parallelRepetition_sound` establish plain-model interactive soundness
  `(1 / F.order d) ^ k` for `k`-fold parallel Chaum–Pedersen on false Diffie–Hellman triples, and
  `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition` gives the exact
  `Game.SuccWithin` bound `(1 / F.order (d n)) ^ (k n)` against `MaliciousProver` in
  `acceptanceGame`.
* **Conditional PoK extraction helper**:
  `succWithin_acceptanceGame_chaumPedersenProb_of_reduction_le`
  transfers a `Game.SuccWithin` bound `ε_ext` on `knowledgeExtractor` with fair-coin challenge
  sampler `schnorrSampleChallenge` (`1 / 2 ^ n`-close to uniform) to
  `1 / F.order (d n) + 2 / 2 ^ n + √(ε_ext n r)` in `acceptanceGame`. Because it takes a premise on
  `knowledgeExtractor`, it is an intermediate helper step, not a standalone security theorem;
  meaningful computational bounds on `ε_ext` require `Within` to charge adversary descriptions or
  runtime budgets rather than transitions alone.
* **Tightness and non-vacuity refutation**: `chaumPedersenZeroProver` guesses a fixed challenge
  tuple `c₀` and responds `0` using commitment `(-c₀ j • v, -c₀ j • w)`, achieving acceptance
  probability at least `(1 / F.order (d n)) ^ (k n)` on every statement (including false DH
  triples), which refutes any strictly smaller `Game.SuccWithin` bound
  (`not_succWithin_acceptanceGame_chaumPedersenProb_lt`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenZeroProver`: explicit prover that guesses a
  fixed challenge tuple `c₀` and responds `0` in `k`-fold parallel Chaum–Pedersen.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_chvzkGame_chaumPedersen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_chvzkGame_chaumPedersenProb`,
  `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition`
* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersen_parallelRepetition_rbrSound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersen_parallelRepetition_sound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenProb_parallelRepetition_sound`,
  `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition`
* `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_acceptanceGame_chaumPedersenProb_of_reduction_le`
* `Cslib.Crypto.PrimeOrderGroupFamily.le_succProbability_acceptanceGame_chaumPedersenZeroProver`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_acceptanceGame_chaumPedersenProb_lt`
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete Attack Game 20.4 SHVZK -/

section ConcreteSHVZK

/-- Concrete Attack Game 20.4 indistinguishability for the ideal-nonce Chaum–Pedersen protocol
`F.chaumPedersenFamily` against `F.chaumPedersenSimulator`: advantage is at most `(1 / 2) ^ n`
over any resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_chaumPedersen {σ : Type} {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
        (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
        (fun i => ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame F.chaumPedersenFamily
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)) F.chaumPedersenSimulator)
      Within (fun n _ => (1 / 2 : ℝ≥0) ^ n) := by
  refine (indistinguishableWithin_chvzkGame_of_closeTo (εP := fun _ _ => 0)
    (εS := fun n _ => (1 / 2 : ℝ≥0) ^ n)
    (fun _ => chaumPedersen_specialHVZK) F.simulatorRealizedBy_chaumPedersenSimulator
    (fun _ _ _ _ _ _ _ _ => CloseTo.refl _) fun n _ i hi => ?_).mono fun n _ => by simp
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
  rw [one_div_pow, ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
    ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Concrete Attack Game 20.4 indistinguishability for the fair-coin Chaum–Pedersen protocol
`F.chaumPedersenProbFamily` against `F.chaumPedersenSimulator`: advantage ≤ `2 * (1 / 2) ^ n`
over any resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_chaumPedersenProb {σ : Type} {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
        (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
        (fun i => ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame F.chaumPedersenProbFamily
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)) F.chaumPedersenSimulator)
      Within (fun n _ => 2 * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_chvzkGame_chaumPedersenProbFamily_le setup A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold parallel repetition of the
fair-coin Chaum–Pedersen protocol `(F.chaumPedersenProbFamily i).parallelRepetition (k i.1)`
against `parallelSimulator F.chaumPedersenSimulator (fun i => k i.1)`: advantage is at most
`(k n : ℝ≥0) * (1 / 2) ^ n + (k n : ℝ≥0) * (1 / 2) ^ n`. -/
theorem indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition
    {σ : Type} {Resource : Type*} (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
        (fun i => Fin (k i.1) → F.Carrier i.2 × F.Carrier i.2)
        (fun i => Fin (k i.1) → ZMod (F.order i.2))
        (fun i => Fin (k i.1) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (fun n => (setup n).map (n, ·))
        (parallelSimulator F.chaumPedersenSimulator fun i => k i.1))
      Within (fun n _ => (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  refine indistinguishableWithin_chvzkGame_parallelRepetition (fun i => k i.1) k
    (fun i => F.efficientSpecialHVZK_chaumPedersen_ideal.specialHVZK i)
    F.simulatorRealizedBy_chaumPedersenSimulator
    (fun n i hi => ?_) (fun n _ i hi x y _ c => ?_) fun n _ i hi => ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact le_rfl
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    have hclose := F.closeTo_transcript_linearProbFamily
      (fun j (s : F.Carrier j.2 × F.Carrier j.2 × F.Carrier j.2) =>
        (LinearMap.toSpanSingleton (ZMod (F.order j.2)) (F.Carrier j.2) (F.generator j.2)).prod
          (LinearMap.toSpanSingleton (ZMod (F.order j.2)) (F.Carrier j.2) s.1))
      (fun _ => Prod.snd) (fun _ => Function.Embedding.refl _) (n, d) x y c
    refine hclose.mono ?_
    rw [one_div_pow, ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    rw [one_div_pow, ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]

end ConcreteSHVZK

/-! ### Concrete parallel soundness and PoK transfer -/

section ConcreteSoundness

/-- Plain-model round-by-round soundness of `k`-fold parallel Chaum–Pedersen with challenge error
`(1 / F.order i.2) ^ k`. -/
theorem chaumPedersen_parallelRepetition_rbrSound (i : ℕ × F.Desc) (k : ℕ)
    (langOut : Set Unit := Set.univ) :
    ((F.chaumPedersenFamily i).parallelRepetition k).toInteractiveVerifier.RbrSound
      (language (Function.swap fun (β : ZMod (F.order i.2)) (u, v, w) =>
        β • F.generator i.2 = v ∧ β • u = w))
      langOut ((1 / (F.order i.2 : ℝ≥0∞)) ^ k, ()) := by
  simpa only [ZMod.card] using
    parallelRepetition_rbrSound (F.efficientSpecialSoundness_chaumPedersen.specialSoundness i) k
      langOut

/-- Plain-model interactive soundness of `k`-fold parallel ideal-nonce Chaum–Pedersen with error
`(1 / F.order i.2) ^ k`. -/
theorem chaumPedersen_parallelRepetition_sound (i : ℕ × F.Desc) (k : ℕ)
    (langOut : Set Unit := Set.univ) :
    ((F.chaumPedersenFamily i).parallelRepetition k).toInteractiveVerifier.Sound World.plain
      (language (Function.swap fun (β : ZMod (F.order i.2)) (u, v, w) =>
        β • F.generator i.2 = v ∧ β • u = w))
      langOut ((1 / (F.order i.2 : ℝ≥0∞)) ^ k) := by
  simpa only [ZMod.card] using
    parallelRepetition_sound (F.efficientSpecialSoundness_chaumPedersen.specialSoundness i) k
      langOut

/-- Plain-model interactive soundness of `k`-fold parallel fair-coin Chaum–Pedersen with error
`(1 / F.order i.2) ^ k`. -/
theorem chaumPedersenProb_parallelRepetition_sound (i : ℕ × F.Desc) (k : ℕ)
    (langOut : Set Unit := Set.univ) :
    ((F.chaumPedersenProbFamily i).parallelRepetition k).toInteractiveVerifier.Sound World.plain
      (language (Function.swap fun (β : ZMod (F.order i.2)) (u, v, w) =>
        β • F.generator i.2 = v ∧ β • u = w))
      langOut ((1 / (F.order i.2 : ℝ≥0∞)) ^ k) := by
  simpa only [ZMod.card] using
    parallelRepetition_sound (F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness i) k
      langOut

/-- Concrete `Game.SuccWithin` soundness bound `(1 / F.order (d n)) ^ (k n)` for `k`-fold parallel
fair-coin Chaum–Pedersen against `MaliciousProver` on any family of false Diffie–Hellman triples
`(u n, v n, w n)`. -/
theorem succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    {y : ∀ n, F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n)}
    (hy : ∀ n, let (u, v, w) := y n
      ¬ ∃ β : ZMod (F.order (d n)), β • F.generator (d n) = v ∧ β • u = w)
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (F.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1) A (n, d n) (y n)
        (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within (fun n _ => (1 / (F.order (d n) : ℝ≥0)) ^ (k n)) := by
  simpa only [ZMod.card] using
    succWithin_acceptanceGame_parallelRepetition
      (P := F.chaumPedersenProbFamily) (enc := F.chaumPedersenEncoding)
      (encW := fun i => F.encScalar i.2)
      (R := fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      (fun i => k i.1) F.efficientSpecialSoundness_chaumPedersenProb.polyTime.choose_spec.2
      (idx := fun n => (n, d n)) hy (Within := Within)

private theorem extractorRealizedBy_chaumPedersenWord :
    ExtractorRealizedBy F.chaumPedersenEncoding (fun i => F.encScalar i.2) F.chaumPedersenExtract
      F.schnorrExtractWord := by
  intro i _ _ c z c' z'
  simp only [schnorrExtractWord, chaumPedersenEncoding, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, chaumPedersenExtract,
    ZMod.val_natCast, extractNat, Nat.mod_mod]

/-- Conditional PoK transfer helper (not a standalone headline; see `policy/statements.md`,
"Faithful headlines"): using the fair-coin challenge sampler `F.schnorrSampleChallenge`
(`1 / 2 ^ n`-close to uniform) and extractor `F.schnorrExtractWord`, a `Game.SuccWithin` bound
`ε_ext n r` on `knowledgeExtractor` in `extractionGame` yields acceptance probability at most
`1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n r)` in `acceptanceGame` for
`chaumPedersenProbFamily`. Meaningful computational bounds on `ε_ext` require `Within` to charge
adversary descriptions or runtime budgets, not transitions alone. -/
theorem succWithin_acceptanceGame_chaumPedersenProb_of_reduction_le {Resource : Type*}
    (d : ℕ → F.Desc)
    {y : ∀ n, F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n)}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε_ext : ℕ → Resource → ℝ≥0}
    (hext : Game.SuccWithin
      (fun A n => extractionGame F.chaumPedersenEncoding (fun i => F.encScalar i.2)
        (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
        (knowledgeExtractor F.chaumPedersenEncoding F.schnorrSampleChallenge
          F.schnorrExtractWord A) (n, d n) (y n))
      Within ε_ext) :
    Game.SuccWithin
      (fun A n => acceptanceGame F.chaumPedersenProbFamily F.chaumPedersenEncoding A
        (n, d n) (y n) (PMF.uniformOfFintype (ZMod (F.order (d n)))))
      Within
      (fun n r =>
        1 / (F.order (d n) : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_ext n r), Real.sqrt_nonneg _⟩) := by
  simpa only [ZMod.card] using
    succWithin_acceptanceGame_of_reduction_le
      (P := F.chaumPedersenProbFamily) (enc := F.chaumPedersenEncoding)
      (encW := fun i => F.encScalar i.2)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      F.extractorRealizedBy_chaumPedersenWord
      F.schnorrSampleChallenge (idx := fun n => (n, d n)) (y := y)
      (δ := fun n _ => (1 / 2 : ℝ≥0) ^ n)
      (fun n _ => by simpa [one_div_pow] using F.closeTo_schnorrSampleChallenge (n, d n)) hext

end ConcreteSoundness

/-! ### Tightness and non-vacuity boundary refutations -/

section BoundaryRefutations

/-- Explicit prover that guesses a fixed challenge tuple `c₀ i` in `k i.1`-fold parallel
Chaum–Pedersen on statement `y i = (u, v, w)` by committing `(-c₀ i j • v, -c₀ i j • w)` and
responding `0` on every coordinate. -/
noncomputable def chaumPedersenZeroProver (k : ℕ → ℕ)
    (y : ∀ i : ℕ × F.Desc, F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i _ :=
    let (_, v, w) := y i
    pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
      (fun j => (-c₀ i j • v, -c₀ i j • w)), [])
  respond i _ _ :=
    pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0)

/-- `chaumPedersenZeroProver` is accepted by the verifier of `k`-fold parallel Chaum–Pedersen with
probability at least `(1 / F.order i.2) ^ (k i.1)` on every statement `y i`, showing the
`(1 / q) ^ k` soundness bound is tight even on false DH triples. -/
theorem le_succProbability_acceptanceGame_chaumPedersenZeroProver
    (k : ℕ → ℕ) (y : ∀ i : ℕ × F.Desc, F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)) (i : ℕ × F.Desc) :
    (1 / (F.order i.2 : ℝ≥0)) ^ (k i.1) ≤
      Game.succProbability
        (acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
          (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1)
          (F.chaumPedersenZeroProver k y c₀) i (y i)
          (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2)))) := by
  classical
  let encP := F.chaumPedersenEncoding.parallelRepetition fun i => k i.1
  let Ppar := fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1)
  have hacc : (Ppar i).Accepts (y i) (fun j => (-c₀ i j • (y i).2.1, -c₀ i j • (y i).2.2))
      (c₀ i) 0 := by
    refine parallelRepetition_accepts_iff.mpr fun j => ?_
    simp only [Accepts, chaumPedersenProbFamily, linearProbFamily, decide_eq_true_eq,
      LinearMap.prod_apply, Pi.zero_apply, Function.Embedding.refl_apply]
    ext <;> simp
  have hwin : AcceptsWord Ppar encP i (y i)
      (encP.commitment i fun j => (-c₀ i j • (y i).2.1, -c₀ i j • (y i).2.2)) (c₀ i)
      (encP.response i 0) :=
    ⟨_, _, rfl, rfl, hacc⟩
  have hcard :
      (1 / (F.order i.2 : ℝ≥0)) ^ (k i.1) =
        ((PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) (c₀ i)).toNNReal := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, Nat.cast_pow, one_div, inv_pow]
  rw [hcard, Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [acceptanceGame, chaumPedersenZeroProver, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  have hdec : decide (AcceptsWord Ppar encP i (y i)
      (encP.commitment i fun j => (-c₀ i j • (y i).2.1, -c₀ i j • (y i).2.2))
      (c₀ i) (encP.response i 0)) = true := decide_eq_true hwin
  calc (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) (c₀ i)
      = (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) (c₀ i) *
          (PMF.pure (decide (AcceptsWord Ppar encP i (y i)
            (encP.commitment i fun j => (-c₀ i j • (y i).2.1, -c₀ i j • (y i).2.2))
            (c₀ i) (encP.response i 0)))) true := by
          simp only [hdec, PMF.pure_apply, ↓reduceIte, mul_one]
    _ ≤ _ := by
          dsimp only [Ppar, encP]
          exact le_tsum (fun a : Fin (k i.1) → ZMod (F.order i.2) =>
            (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) a *
              (PMF.pure (decide (AcceptsWord
                (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
                (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1) i (y i)
                (((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i)
                  fun j => (-c₀ i j • (y i).2.1, -c₀ i j • (y i).2.2))
                a (((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i) 0))))
                true) (c₀ i)

/-- Non-vacuity tightness refutation: for `ε n₀ r₀ < (1 / F.order (d n₀)) ^ (k n₀)` where
`chaumPedersenZeroProver` is within `Within n₀ r₀`, `Game.SuccWithin` fails for `k`-fold
parallel fair-coin Chaum–Pedersen. -/
theorem not_succWithin_acceptanceGame_chaumPedersenProb_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    (y : ∀ i : ℕ × F.Desc, F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.chaumPedersenZeroProver k y c₀))
    (hlt : ε n₀ r₀ < (1 / (F.order (d n₀) : ℝ≥0)) ^ (k n₀)) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
        (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1) A (n, d n) (y (n, d n))
        (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within ε := by
  intro hsucc
  exact hlt.not_ge ((F.le_succProbability_acceptanceGame_chaumPedersenZeroProver k y c₀
    (n₀, d n₀)).trans (hsucc n₀ r₀ (F.chaumPedersenZeroProver k y c₀) hw))

end BoundaryRefutations

end Cslib.Crypto.PrimeOrderGroupFamily
