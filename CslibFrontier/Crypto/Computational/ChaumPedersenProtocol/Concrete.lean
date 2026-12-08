/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Concrete security for the Chaum–Pedersen protocol

This module specializes the concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` security
framework of `CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete` to the fair-coin
Chaum–Pedersen Sigma protocol family `PrimeOrderGroupFamily.chaumPedersenProbFamily`:

* **Concrete Attack Game 20.4 SHVZK under parallel repetition**:
  `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition` establishes
  `2 * (k n) * (1 / 2) ^ n` concrete indistinguishability under `k`-fold parallel repetition against
  `parallelSimulator F.chaumPedersenSimulator`.
* **Concrete `k`-fold parallel soundness amplification**:
  `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition` gives the exact
  `Game.SuccWithin` bound `(1 / F.order (d n)) ^ (k n)` against `MaliciousProver` in
  `acceptanceGame` on false Diffie–Hellman triples.
* **Conditional Rule-2 PoK transfer step**:
  `succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within` transfers a
  `Game.SuccWithin` bound `ε_ext` on `knowledgeExtractor` (over statement distribution `μ`,
  fair-coin challenge sampler `schnorrSampleChallenge`, extractor word map `schnorrExtractWord`,
  and separate extractor resource predicate `(WithinExt, mapRes)`) to
  `1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n (mapRes n r))` in `acceptanceGame`
  (`#4088`, `#5285`, `#5293`).
* **Tightness, PPT witness, and non-vacuity refutation**: `chaumPedersenZeroProver` reads `(v, w)`
  from its encoded input statement word, guesses a fixed challenge tuple `c₀`, and responds `0` with
  commitment `(-c₀ i j • v, -c₀ i j • w)` (`isPPT_chaumPedersenZeroProver`), achieving acceptance
  probability at least `(1 / F.order (d n)) ^ (k n)` on every statement (including false DH
  triples) and refuting any strictly smaller `Game.SuccWithin` bound
  (`not_succWithin_acceptanceGame_chaumPedersenProb_lt`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenZeroProver`: explicit word-reading prover that
  guesses a fixed challenge tuple `c₀` and responds `0` in `k`-fold parallel Chaum–Pedersen.

## Main results

In namespace `Cslib.Crypto.PrimeOrderGroupFamily`:

* `indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition`
* `succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition`
* `succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within`
* `isPPT_chaumPedersenZeroProver`
* `le_succProbability_acceptanceGame_chaumPedersenZeroProver`,
  `not_succWithin_acceptanceGame_chaumPedersenProb_lt`
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete Attack Game 20.4 SHVZK under parallel repetition -/

section ConcreteSHVZK

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold parallel repetition of the
fair-coin Chaum–Pedersen protocol `(F.chaumPedersenProbFamily i).parallelRepetition (k i.1)`
against `parallelSimulator F.chaumPedersenSimulator (fun i => k i.1)`: advantage is at most
`2 * (k n : ℝ≥0) * (1 / 2) ^ n`. -/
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
      Within (fun n _ => 2 * (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  refine (indistinguishableWithin_chvzkGame_parallelRepetition (fun i => k i.1) k
    (fun i => F.efficientSpecialHVZK_chaumPedersen_ideal.specialHVZK i)
    F.simulatorRealizedBy_chaumPedersenSimulator
    (Within := Within) (εP := fun n _ => (1 / 2 : ℝ≥0) ^ n) (εS := fun n _ => (1 / 2 : ℝ≥0) ^ n)
    (fun n i hi => ?_) (fun n _ i hi x y _ c => ?_) fun n _ i hi => ?_).mono fun n _ => ?_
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
  · ring_nf
    exact le_rfl

end ConcreteSHVZK

/-! ### Concrete parallel soundness and PoK transfer -/

section ConcreteSoundness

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
      (R := fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      (fun i => k i.1) (idx := fun n => (n, d n)) hy (Within := Within)

/-- Conditional Rule-2 PoK algebraic transfer step (not a standalone cited headline; tracked in
`#4088`, `#5285`, `#5293`; see `policy/statements.md`, "Faithful headlines"): over a statement
distribution `μ n : PMF (F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n))`, using the fair-coin
challenge sampler `F.schnorrSampleChallenge` (`1 / 2 ^ n`-close to uniform) and extractor
`F.schnorrExtractWord`, a `Game.SuccWithin` bound `ε_ext n (mapRes n r)` on `knowledgeExtractor`
under `(WithinExt, mapRes)` yields average acceptance probability at most
`1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n (mapRes n r))` in `acceptanceGame` for
`chaumPedersenProbFamily`. Meaningful computational bounds on `ε_ext` require `WithinExt` to charge
adversary descriptions and runtime budgets rather than transitions alone (`#5285`). -/
theorem succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within
    {Resource ExtResource : Type*} (d : ℕ → F.Desc)
    (μ : ∀ n, PMF (F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n)))
    {WithinAcc : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {WithinExt : ℕ → ExtResource → ((ℕ × F.Desc) × List Bool → ProbComp (List Bool)) → Prop}
    (mapRes : ℕ → Resource → ExtResource)
    {ε_ext : ℕ → ExtResource → ℝ≥0}
    (hmap : ∀ n r A, WithinAcc n r A →
      WithinExt n (mapRes n r)
        (knowledgeExtractor F.chaumPedersenEncoding F.schnorrSampleChallenge
          F.schnorrExtractWord A))
    (hext : Game.SuccWithin
      (fun E n => (μ n).bind fun y =>
        extractionGame F.chaumPedersenEncoding (fun i => F.encScalar i.2)
          (fun i β (u, v, w) => β • F.generator i.2 = v ∧ β • u = w) E (n, d n) y)
      WithinExt ε_ext) :
    Game.SuccWithin
      (fun A n => (μ n).bind fun y =>
        acceptanceGame F.chaumPedersenProbFamily F.chaumPedersenEncoding A
          (n, d n) y (PMF.uniformOfFintype (ZMod (F.order (d n)))))
      WithinAcc
      (fun n r =>
        1 / (F.order (d n) : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_ext n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  simpa only [ZMod.card] using
    succWithin_bind_acceptanceGame_of_reduction_within
      (P := F.chaumPedersenProbFamily) (enc := F.chaumPedersenEncoding)
      (encW := fun i => F.encScalar i.2)
      F.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      F.extractorRealizedBy_chaumPedersen
      F.schnorrSampleChallenge (idx := fun n => (n, d n)) μ
      (mapRes := mapRes) (δ := fun n _ => (1 / 2 : ℝ≥0) ^ n)
      (fun n _ => by simpa [one_div_pow] using F.closeTo_schnorrSampleChallenge (n, d n))
      hmap hext

end ConcreteSoundness

/-! ### Tightness and non-vacuity boundary refutations -/

section BoundaryRefutations

/-- Explicit word-reading prover that reads `(v, w)` from its input statement word, guesses a fixed
challenge tuple `c₀ i` in `k i.1`-fold parallel Chaum–Pedersen, computes commitment words
`(-c₀ i j • v, -c₀ i j • w)` via `F.smul`, and responds `0` on every coordinate. -/
def chaumPedersenZeroProver (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i yWord :=
    let vWord := undelimit (dropDelimited yWord)
    let wWord := dropDelimited (dropDelimited yWord)
    let ts := (List.range (k i.1)).map fun j =>
      let e := F.order i.2 - if h : j < k i.1 then (c₀ i ⟨j, h⟩).val else 0
      encProd encBits encBits (F.smul (i.2, e, vWord), F.smul (i.2, e, wWord))
    pure (encList encBits ts, [])
  respond i _ _ :=
    pure (encList encBits (List.replicate (k i.1) (encNat 0)))

/-- When the repetition count `k` and challenge schedule `c₀` are computable in polynomial time,
`F.chaumPedersenZeroProver k c₀` is uniform strict PPT. -/
theorem isPPT_chaumPedersenZeroProver {k : ℕ → ℕ}
    {c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hc₀ : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ => if h : p.2 < k p.1.1 then (c₀ p.1 ⟨p.2, h⟩).val else 0)
      (encProd F.chaumPedersenEncoding.index encUnary) encNat) :
    (F.chaumPedersenZeroProver k c₀).IsPPT F.chaumPedersenEncoding.index where
  commit := by
    let encIn := encProd F.chaumPedersenEncoding.index encBits
    let encPar := encProd F.chaumPedersenEncoding.index (encProd encBits encBits)
    let step : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ → List Bool := fun q =>
      let e := F.order q.1.1.2 - if h : q.2 < k q.1.1.1 then (c₀ q.1.1 ⟨q.2, h⟩).val else 0
      encProd encBits encBits (F.smul (q.1.1.2, e, q.1.2.1), F.smul (q.1.1.2, e, q.1.2.2))
    change IsPPTOn encIn (encProd encBits encBits) fun p : (ℕ × F.Desc) × List Bool =>
      pure (encList encBits ((List.range (k p.1.1)).map fun j => step
        ((p.1, undelimit (dropDelimited p.2), dropDelimited (dropDelimited p.2)), j)),
        ([] : List Bool))
    have hpar : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool =>
          (p.1, undelimit (dropDelimited p.2), dropDelimited (dropDelimited p.2)))
        encIn encPar := by
      dsimp only [encIn, encPar, chaumPedersenEncoding]
      fun_prop
    have hrng : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool => List.range (k p.1.1))
        encIn (encList encUnary) := by
      refine ComputableInPolyTime.range.comp (hk.comp ?_)
      dsimp only [encIn, chaumPedersenEncoding]
      fun_prop
    have hq : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ => (q.1.1, q.2))
        (encProd encPar encUnary) (encProd F.chaumPedersenEncoding.index encUnary) := by
      dsimp only [encPar, chaumPedersenEncoding]
      fun_prop
    have hc₀' : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ =>
          if h : q.2 < k q.1.1.1 then (c₀ q.1.1 ⟨q.2, h⟩).val else 0)
        (encProd encPar encUnary) encNat :=
      hc₀.comp hq
    have hexp : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ =>
          F.order q.1.1.2 - if h : q.2 < k q.1.1.1 then (c₀ q.1.1 ⟨q.2, h⟩).val else 0)
        (encProd encPar encUnary) encNat := by
      have hd : ComputableInPolyTime
          (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ => q.1.1.2)
          (encProd encPar encUnary) F.encDesc := by
        dsimp only [encPar, chaumPedersenEncoding]
        fun_prop
      exact ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd) hc₀'
    have hstep : ComputableInPolyTime step (encProd encPar encUnary) encBits := by
      have hd : ComputableInPolyTime
          (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ => q.1.1.2)
          (encProd encPar encUnary) F.encDesc := by
        dsimp only [encPar, chaumPedersenEncoding]
        fun_prop
      have hv : ComputableInPolyTime
          (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ => q.1.2.1)
          (encProd encPar encUnary) encBits := by
        dsimp only [encPar, chaumPedersenEncoding]
        fun_prop
      have hw : ComputableInPolyTime
          (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × ℕ => q.1.2.2)
          (encProd encPar encUnary) encBits := by
        dsimp only [encPar, chaumPedersenEncoding]
        fun_prop
      have hsv := F.computableInPolyTime_smul_comp hd hexp hv
      have hsw := F.computableInPolyTime_smul_comp hd hexp hw
      exact (ComputableInPolyTime.of_eq (f := encProd encBits encBits)
        (encOut := encBits) fun _ => rfl).comp (hsv.prod hsw)
    have hts := ComputableInPolyTime.mapWith hstep hpar hrng
    have hcomm : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool =>
          encList encBits ((List.range (k p.1.1)).map fun j => step
            ((p.1, undelimit (dropDelimited p.2), dropDelimited (dropDelimited p.2)), j)))
        encIn encBits :=
      (ComputableInPolyTime.of_eq (f := encList encBits) (encOut := encBits)
        fun _ => rfl).comp hts
    exact (hcomm.prod (ComputableInPolyTime.const [])).isPPTOn
  respond := by
    change IsPPTOn (encProd F.chaumPedersenEncoding.index (encProd encBits encBits)) encBits
      fun p : (ℕ × F.Desc) × List Bool × List Bool =>
        pure (encList encBits (List.replicate (k p.1.1) (encNat 0)))
    have hk' : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool × List Bool => k p.1.1)
        (encProd F.chaumPedersenEncoding.index (encProd encBits encBits)) encUnary := by
      refine hk.comp ?_
      dsimp only [chaumPedersenEncoding]
      fun_prop
    have hrep := ComputableInPolyTime.replicate hk'
      (ComputableInPolyTime.const (encOut := encBits) (encNat 0))
    have hword : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool × List Bool =>
          encList encBits (List.replicate (k p.1.1) (encNat 0)))
        (encProd F.chaumPedersenEncoding.index (encProd encBits encBits)) encBits :=
      (ComputableInPolyTime.of_eq (f := encList encBits) (encOut := encBits)
        fun _ => rfl).comp hrep
    exact hword.isPPTOn

private theorem chaumPedersenZeroProver_commit_eq (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    (i : ℕ × F.Desc) (y : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2) :
    (F.chaumPedersenZeroProver k c₀).commit i (F.chaumPedersenEncoding.statement i y) =
      pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
        (fun j => (-c₀ i j • y.2.1, -c₀ i j • y.2.2)), []) := by
  obtain ⟨u, v, w⟩ := y
  have hvy : undelimit (dropDelimited (F.chaumPedersenEncoding.statement i (u, v, w))) =
      F.encode i.2 v := by
    simp [chaumPedersenEncoding, encodeEmbedding]
  have hwy : dropDelimited (dropDelimited (F.chaumPedersenEncoding.statement i (u, v, w))) =
      F.encode i.2 w := by
    simp [chaumPedersenEncoding, encodeEmbedding]
  have hsmul (j : Fin (k i.1)) (x : F.Carrier i.2) :
      F.smul (i.2, F.order i.2 - (c₀ i j).val, F.encode i.2 x) =
        F.encode i.2 (-c₀ i j • x) := by
    rw [F.smul_encode, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub]
  have hlist :
      (List.range (k i.1)).map (fun j =>
          let e := F.order i.2 - if h : j < k i.1 then (c₀ i ⟨j, h⟩).val else 0
          encProd encBits encBits
            (F.smul (i.2, e, F.encode i.2 v), F.smul (i.2, e, F.encode i.2 w))) =
        List.ofFn fun j : Fin (k i.1) =>
          (F.chaumPedersenEncoding.commitment i) (-c₀ i j • v, -c₀ i j • w) := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjk : j < k i.1 := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      dite_eq_left_of_eq_true (eq_true hjk), hsmul ⟨j, hjk⟩, chaumPedersenEncoding, encodeEmbedding]
    rfl
  have hrhs :
      (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i
          (fun j => (-c₀ i j • v, -c₀ i j • w)) =
        encList encBits (List.ofFn fun j : Fin (k i.1) =>
          (F.chaumPedersenEncoding.commitment i) (-c₀ i j • v, -c₀ i j • w)) := by
    rw [Encoding.parallelRepetition, encFinFn_apply, encList_eq_encList_bits_map, List.map_ofFn]
    rfl
  dsimp only [chaumPedersenZeroProver]
  rw [hvy, hwy, hlist, hrhs]

private theorem chaumPedersenZeroProver_respond_eq (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    (i : ℕ × F.Desc) (cWord : List Bool) :
    (F.chaumPedersenZeroProver k c₀).respond i [] cWord =
      pure ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0) := by
  have hz0 : encNat 0 = F.chaumPedersenEncoding.response i 0 := by
    simp [chaumPedersenEncoding, encScalar, ZMod.val_zero]
  have hlist : List.replicate (k i.1) (encNat 0) =
      List.ofFn fun _ : Fin (k i.1) => F.chaumPedersenEncoding.response i 0 := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp [List.getElem_replicate, hz0]
  have hrhs : (F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0 =
      encList encBits (List.ofFn fun _ : Fin (k i.1) =>
        F.chaumPedersenEncoding.response i 0) := by
    rw [Encoding.parallelRepetition, encFinFn_apply, encList_eq_encList_bits_map, List.map_ofFn]
    rfl
  dsimp only [chaumPedersenZeroProver]
  rw [hlist, hrhs]

/-- `chaumPedersenZeroProver` is accepted by the verifier of `k`-fold parallel Chaum–Pedersen with
probability at least `(1 / F.order i.2) ^ (k i.1)` on every statement `y`, showing the
`(1 / q) ^ k` soundness bound is tight even on false DH triples. -/
theorem le_succProbability_acceptanceGame_chaumPedersenZeroProver
    {i : ℕ × F.Desc} (k : ℕ → ℕ) (y : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2)
    (c₀ : ∀ j : ℕ × F.Desc, Fin (k j.1) → ZMod (F.order j.2)) :
    (1 / (F.order i.2 : ℝ≥0)) ^ (k i.1) ≤
      Game.succProbability
        (acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
          (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1)
          (F.chaumPedersenZeroProver k c₀) i y
          (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2)))) := by
  classical
  let encP := F.chaumPedersenEncoding.parallelRepetition fun j => k j.1
  let Ppar := fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1)
  let tWord := encP.commitment i fun j => (-c₀ i j • y.2.1, -c₀ i j • y.2.2)
  let zWord := encP.response i 0
  have hwin : AcceptsWord Ppar encP i y tWord (c₀ i) zWord := by
    refine ⟨_, _, rfl, rfl, parallelRepetition_accepts_iff.mpr fun j => ?_⟩
    simp only [Accepts, chaumPedersenProbFamily, linearProbFamily, decide_eq_true_eq,
      LinearMap.prod_apply, Pi.zero_apply, Function.Embedding.refl_apply]
    ext <;> simp
  have hcard :
      (1 / (F.order i.2 : ℝ≥0∞)) ^ (k i.1) =
        (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) (c₀ i) := by
    simp [PMF.uniformOfFintype_apply, Fintype.card_fin, ZMod.card, one_div, ENNReal.inv_pow]
  have hle :
      (1 / (F.order i.2 : ℝ≥0∞)) ^ (k i.1) ≤
        (acceptanceGame Ppar encP (F.chaumPedersenZeroProver k c₀) i y
          (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2)))) true := by
    rw [hcard, acceptanceGame,
      show encP.statement i y = F.chaumPedersenEncoding.statement i y from rfl,
      chaumPedersenZeroProver_commit_eq]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (c₀ i))
    rw [chaumPedersenZeroProver_respond_eq, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_apply]
    have hacc : AcceptsWord Ppar encP i y
        ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).commitment i fun j =>
          (-c₀ i j • y.2.1, -c₀ i j • y.2.2))
        (c₀ i)
        ((F.chaumPedersenEncoding.parallelRepetition fun i => k i.1).response i 0) := hwin
    rw [decide_eq_true hacc]
    simp
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  simpa [one_div, ENNReal.inv_pow] using hle

/-- Non-vacuity tightness refutation: for `ε n₀ r₀ < (1 / F.order (d n₀)) ^ (k n₀)` where
`chaumPedersenZeroProver` is within `Within n₀ r₀`, `Game.SuccWithin` fails for `k`-fold
parallel fair-coin Chaum–Pedersen. -/
theorem not_succWithin_acceptanceGame_chaumPedersenProb_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    (y : ∀ n, F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n))
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.chaumPedersenZeroProver k c₀))
    (hlt : ε n₀ r₀ < (1 / (F.order (d n₀) : ℝ≥0)) ^ (k n₀)) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
        (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1) A (n, d n) (y n)
        (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within ε := by
  intro hsucc
  exact hlt.not_ge ((F.le_succProbability_acceptanceGame_chaumPedersenZeroProver (i := (n₀, d n₀))
    k (y n₀) c₀).trans (hsucc n₀ r₀ (F.chaumPedersenZeroProver k c₀) hw))

end BoundaryRefutations

end Cslib.Crypto.PrimeOrderGroupFamily
