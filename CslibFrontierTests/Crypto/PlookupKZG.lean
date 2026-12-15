/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.KZG
import CslibFrontier.Crypto.Protocols.Plookup.AGM
import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Witnesses for KZG-Compiled Plookup and `q`-SDH Transcript Binding

External-module non-vacuity tests for `CslibFrontier.Crypto.Protocols.Plookup.KZG` using
`CslibFrontierTests.Crypto.KZG.testPairing` at prime `p = 7` (`d = 1`, `ω = 2` primitive 3rd root
of unity, SRS degree `4`, trapdoor `τ = 3`):

1. **Completeness at concrete challenges**: `plookupKZG_complete` at `(β, γ, v, ζ) = (0, γ, 1, 0)`
   for a `γ` with nonzero grand-product denominators, witnessing that the denominator guard is
   satisfiable.
2. **Nontrivial winning transcript-binding break**: two verifying ten-slot transcripts against zero
   commitments that disagree on slot `f(0)` (`0 ≠ 1`), on which
   `plookupTranscriptExtractQSDH_sound` yields a valid `q`-SDH witness.
3. **Forged verifying proof and explicit extraction**: a `plookupKZGVerify`-accepting proof against
   honest commitments to the all-zero tuple with forged claim `Z(0) = 1`, on which
   `plookupKZGExtract` returns the shifted trapdoor `(0, 3⁻¹ • g₀)`.
4. **Soundness experiment**: at prime `p = 37` (`d = 1`, `ω = 10`, SRS degree `4`), the
   honest-opening prover with `f = C 2` against the constant table `(1, 1, 1)` satisfies
   `plookupKZGCheat` at an explicit trapdoor and challenge, never satisfies `plookupKZGExtractWin`,
   and by `plookupKZG_cheat_prob_le_add_extractWin_prob` cheats with probability at most
   `24 / 37 < 1`.
5. **Input-reading admitted adversary**: `genTranscriptAdv P` reads `inp.desc` over an arbitrary
   `P : PairingGroupFamily` and satisfies `PlookupKZGTranscriptBindAdversary.IsPPT` (#11067), and
   `isPPT_plookupTranscriptToQSDH` applies to it.
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig
open Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.Plookup
open Cslib.Crypto.Protocols.PolynomialIOP (GrandProdChallenges)
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open scoped ENNReal

private abbrev p7 : PrimeDesc := ⟨7, by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev p37 : PrimeDesc := ⟨37, by decide⟩

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem kzgVerifySingle_zero_forge_p7 :
    kzgVerifySingle (KZGSRS.setup testPairing p7 4 (3 : ZMod 7))
      (0 : ZMod 7) (0 : ZMod 7) (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [KZGSRS.setup, zero_sub, zero_smul, sub_zero, one_smul]
  have h1 : testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
      (-1 : ZMod 7) • testPairing.GT.generator p7 := by
    simpa only [neg_one_smul, one_smul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-1 : ZMod 7) (1 : ZMod 7)
  have h2 : testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7) =
      (-(3 : ZMod 7)⁻¹ * 3) • testPairing.GT.generator p7 := by
    simpa only [smul_eq_mul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-(3 : ZMod 7)⁻¹) (3 : ZMod 7)
  have h3 : (-(3 : ZMod 7)⁻¹ * 3 : ZMod 7) = -1 := by
    rw [neg_mul, inv_mul_cancel₀ (by decide)]
  change testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
    testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7)
  rw [h1, h2, h3]

/-- Completeness witness over `testPairing` at `p = 7`, `τ = 3`: for `f = (3, 1)` and
`t = (1, 3, 5)`, `plookupKZG_complete` yields a merged vector `s` and a `γ` with nonzero
grand-product denominators at `β = 0`, and the honest KZG-compiled proof verifies at the concrete
challenges `(β, γ, v, ζ) = (0, γ, 1, 0)`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    ∃ (s : Fin 5 → ZMod 7) (γ : ZMod 7),
      (∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0) ∧
        let fPoly := plookupInterp 1 (2 : ZMod 7) (Fin.snoc f 0)
        let tPoly := plookupInterp 1 (2 : ZMod 7) t
        let h₁Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₁ s)
        let h₂Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₂ s)
        let zPoly := plookupInterp 1 (2 : ZMod 7)
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ)
        let qPoly := plookupQuotPoly 1 (2 : ZMod 7) 0 γ 1 fPoly tPoly h₁Poly h₂Poly zPoly
        plookupKZGVerify srs 1 2 0 γ 1 0
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGEvals (2 : ZMod 7) 0 fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGOpen srs 2 0 fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  intro srs t f
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨s, hs⟩ :=
    plookupKZG_complete (P := testPairing) (desc := p7) (tSrs := 4) (3 : ZMod 7) hω (by omega) hf
  let bad : Finset (ZMod 7) :=
    {-plookupSplitH₁ (d := 1) s 0, -plookupSplitH₁ (d := 1) s 1,
      -plookupSplitH₂ (d := 1) s 0, -plookupSplitH₂ (d := 1) s 1}
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod 7)).card := by
    calc bad.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
      _ < 7 := by decide
      _ = (Finset.univ : Finset (ZMod 7)).card := by simp [ZMod.card]
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hden : ∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0 := by
    intro k
    have hne : ∀ x : ZMod 7, -x ∈ bad → γ + x ≠ 0 := fun x hx h0 =>
      hγ (by rwa [eq_neg_of_add_eq_zero_left h0])
    fin_cases k <;> simp only [plookupDen, add_zero, mul_one, zero_mul] <;>
      exact mul_ne_zero (hne _ (by simp [bad])) (hne _ (by simp [bad]))
  exact ⟨s, γ, hden, hs 0 γ 1 0 hden⟩

/-- Nontrivial winning Plookup KZG transcript-binding witness over `testPairing` at `p = 7`,
`τ = 3`: two verifying ten-slot transcripts for zero commitments disagree on slot `f(0)` (`0 ≠ 1`),
and `plookupTranscriptExtractQSDH` extracts a valid `q`-SDH witness `(c, encode ((3 + c)⁻¹ • g₀))`
with `3 + c ≠ 0`. -/
example :
    ∃ out : PlookupTranscriptBreak,
      IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out ∧
        let res := plookupTranscriptExtractQSDH testPairing p7 out
        (3 : ZMod 7) + (res.1 : ZMod 7) ≠ 0 ∧
          res.2 = testPairing.G₀.encode p7
            (((3 : ZMod 7) + (res.1 : ZMod 7))⁻¹ • testPairing.G₀.generator p7) := by
  let enc0 : List Bool := testPairing.G₀.encode p7 (0 : ZMod 7)
  let s0 : PlookupSlotWord := ⟨0, enc0⟩
  let s1 : PlookupSlotWord := ⟨1, testPairing.G₀.encode p7 (-(3 : ZMod 7)⁻¹)⟩
  let o1 : PlookupOpenWords := ⟨s0, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let o2 : PlookupOpenWords := ⟨s1, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let out : PlookupTranscriptBreak := ⟨⟨enc0, enc0, enc0, enc0, enc0, enc0⟩, 2, 0, o1, o2⟩
  have hslot0 : ∀ z : ZMod 7, IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 z s0 :=
    fun z => ⟨0, 0, rfl, rfl, by simp [kzgVerifySingle, s0]⟩
  have hslot1 : IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 (0 : ZMod 7) s1 :=
    ⟨0, -(3 : ZMod 7)⁻¹, rfl, rfl, by simpa [s1] using kzgVerifySingle_zero_forge_p7⟩
  have hbreak : IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out :=
    ⟨⟨hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      ⟨hslot1, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      Or.inl (by decide)⟩
  exact ⟨out, hbreak, plookupTranscriptExtractQSDH_sound testPairing p7 4 (3 : ZMod 7) hbreak⟩

/-- Concrete forged verifying proof over `testPairing` at `p = 7`, `τ = 3`: against honest
commitments to the all-zero tuple at `β = γ = v = ζ = 0`, the claimed value `Z(0) = 1` is forged
with proof `-(3⁻¹) • g₀`, `plookupKZGVerify` accepts, and `plookupKZGExtract` returns the shifted
trapdoor `(0, 3⁻¹ • g₀)`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let z0 : Polynomial (ZMod 7) := 0
    let evals : PlookupEvaluations (ZMod 7) := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    let opens : PlookupOpenings (ZMod 7) := ⟨0, 0, 0, 0, 0, 0, 0, -(3 : ZMod 7)⁻¹, 0, 0⟩
    plookupKZGVerify srs 1 2 0 0 0 0 (plookupKZGCommit srs z0 z0 z0 z0 z0 z0) evals opens = true ∧
      plookupKZGExtract srs 2 0 z0 z0 z0 z0 z0 z0 evals opens =
        some (0, (3 : ZMod 7)⁻¹ • testPairing.G₀.generator p7) := by
  intro srs z0 evals opens
  have h0 : ∀ z : ZMod 7, kzgVerifySingle srs (0 : ZMod 7) z 0 0 = true := fun z => by
    simp [kzgVerifySingle]
  constructor
  · simp only [plookupKZGVerify, plookupKZGCommit, z0, kzgCommit_zero, evals, opens, h0,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, and_true]
    refine ⟨kzgVerifySingle_zero_forge_p7, ?_⟩
    simp [plookupCheckEq, plookupCheckLHS]
  · simp [plookupKZGExtract, plookupForgedSlotExtract, z0, evals, opens, kzgOpenSingle,
      kzgQuotient, kzgCommit_zero, kzgExtractTrapdoor]

/-- Soundness-experiment witness over `testPairing` at `p = 37` (`d = 1`, `ω = 10`, `tSrs = 4`):
the honest-opening prover with `f = C 2` against the constant table `(1, 1, 1)`, `Z = 1` and
`Q = 0` cheats at trapdoor `3` and the all-zero challenges (the aggregation challenge `0` discards
the grand-product identity), never makes `plookupKZGExtract` succeed, and by
`plookupKZG_cheat_prob_le_add_extractWin_prob` cheats with probability at most `24 / 37 < 1`. -/
example :
    let t : Fin 3 → ZMod 37 := fun _ => 1
    let prover : PlookupKZGProver testPairing p37 4 :=
      { fPoly := fun _ => C 2, h₁Poly := fun _ => 0, h₂Poly := fun _ => 0
        zPoly := fun _ _ _ => 1, qPoly := fun _ _ _ _ => 0
        evals := fun _ ch => plookupKZGEvals 10 ch.ζ (C 2) (plookupInterp 1 10 t) 0 0 1 0
        opens := fun srs ch => plookupKZGOpen srs 10 ch.ζ (C 2) (plookupInterp 1 10 t) 0 0 1 0 }
    plookupKZGCheat prover 1 10 t 3 ⟨0, 0, 0, 0⟩ ∧
      (∀ τ ch, ¬ plookupKZGExtractWin prover 1 10 t τ ch) ∧
      (PMF.uniformOfFintype (ZMod 37 × GrandProdChallenges (ZMod 37))).toOuterMeasure
        {x | plookupKZGCheat prover 1 10 t x.1 x.2} < 1 := by
  intro t prover
  have hω : IsPrimitiveRoot (10 : ZMod 37) 3 :=
    IsPrimitiveRoot.mk_of_lt (10 : ZMod 37) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hdeg : prover.DegreeLE :=
    ⟨fun _ => by simp [prover], fun _ => by simp [prover], fun _ => by simp [prover],
      fun _ _ _ => by simp [prover], fun _ _ _ _ => by simp [prover]⟩
  have htd : (plookupInterp 1 (10 : ZMod 37) t).natDegree ≤ 4 :=
    (natDegree_plookupInterp_le t).trans (by decide)
  have hbad : ∃ i : Fin 2, (C 2 : (ZMod 37)[X]).eval ((10 : ZMod 37) ^ i.val) ∉ Set.range t := by
    refine ⟨0, ?_⟩
    rintro ⟨k, hk⟩
    simp only [t, eval_C] at hk
    exact absurd hk (by decide)
  have hver := (plookupKZGVerify_honest_iff (P := testPairing) (desc := p37) (tSrs := 4)
    (fPoly := C 2) (tPoly := plookupInterp 1 10 t) (h₁Poly := 0) (h₂Poly := 0) (zPoly := 1)
    (qPoly := 0) (3 : ZMod 37) 1 10 0 0 0 0 (by simp) htd (by simp) (by simp) (by simp)
    (by simp)).mpr (by
      rw [eval_plookupAggPoly]
      simp)
  have hcheat : plookupKZGCheat prover 1 10 t 3 ⟨0, 0, 0, 0⟩ := ⟨hver, hbad⟩
  have hwin : ∀ τ ch, ¬ plookupKZGExtractWin prover 1 10 t τ ch := fun τ ch => by
    simp [plookupKZGExtractWin, plookupKZGExtract, plookupForgedSlotExtract, plookupKZGEvals,
      prover]
  have hle := plookupKZG_cheat_prob_le_add_extractWin_prob hω (by decide) prover hdeg t
  rw [show {x : ZMod 37 × GrandProdChallenges (ZMod 37) |
      plookupKZGExtractWin prover 1 10 t x.1 x.2} = ∅ from
    Set.eq_empty_of_forall_notMem fun x => hwin x.1 x.2, MeasureTheory.measure_empty,
    add_zero] at hle
  have hlt : ((24 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]
      exact_mod_cast (by decide : 24 < 37))
  exact ⟨hcheat, hwin, lt_of_le_of_lt hle hlt⟩

/-- Input-reading Plookup transcript-binding adversary over any `P`: every commitment and opening
proof is the encoded generator of the received description `inp.desc`. -/
private def genTranscriptAdv (P : PairingGroupFamily) : PlookupKZGTranscriptBindAdversary P :=
  fun _ inp =>
    let g := P.G₀.encode inp.desc (P.G₀.generator inp.desc)
    let s : PlookupSlotWord := ⟨0, g⟩
    let o : PlookupOpenWords := ⟨s, s, s, s, s, s, s, s, s, s⟩
    pure ⟨⟨g, g, g, g, g, g⟩, 0, 0, o, o⟩

/-- `genTranscriptAdv P` is an input-reading uniform strict-PPT witness for
`PlookupKZGTranscriptBindAdversary.IsPPT` (#11067). -/
private theorem genTranscriptAdv_isPPT (P : PairingGroupFamily) : (genTranscriptAdv P).IsPPT := by
  have hd := encQSDHInput_desc_polyTime P (ComputableInPolyTime.snd encUnary (encQSDHInput P))
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  unfold PlookupKZGTranscriptBindAdversary.IsPPT genTranscriptAdv
  refine ComputableInPolyTime.isPPTOn ?_
  realize_ppt

/-- `isPPT_plookupTranscriptToQSDH` applies to the input-reading adversary `genTranscriptAdv P`
over an arbitrary `P : PairingGroupFamily`. -/
example (P : PairingGroupFamily) : (plookupTranscriptToQSDH P (genTranscriptAdv P)).IsPPT :=
  isPPT_plookupTranscriptToQSDH P (genTranscriptAdv_isPPT P)

/-! ## Concrete Witnesses for KZG-Compiled Plookup Algebraic Soundness (`Plookup.AGM`) -/

/-- Input- and challenge-reading uniform strict-PPT algebraic prover over any pairing family. -/
private def genAGMProver (P : PairingGroupFamily) : PlookupKZGAlgebraicProver P where
  commit₁ _ pub :=
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    pure ⟨pub.g1Gen, pub.table, g, [1], g, [0], pub.g1Tau⟩
  commit₂ _ pub st β γ :=
    let q := P.G₀.order pub.desc
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    pure ⟨g, [(β + γ) % q], st⟩
  commit₃ _ pub st β γ v :=
    let q := P.G₀.order pub.desc
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    pure ⟨g, [(β + γ + v) % q], st⟩
  openProof _ pub st β γ v ζ :=
    let q := P.G₀.order pub.desc
    let s : PlookupSlotWord := ⟨(β + γ + v + ζ) % q, st⟩
    pure ⟨s, s, s, s, s, s, s, s, s, s⟩

private theorem genAGMProver_isPPT (P : PairingGroupFamily) : (genAGMProver P).IsPPT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P => x.2.desc)
        (encPlookupAGMIn₁ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₂ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₃ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₄ P) P.G₀.encDesc := by realize_ppt
    realize_ppt

/-- Concrete `p = 37` Plookup spec (`d = 1`, `tSrs = 2`, primitive 3rd root `ω = 10 mod 37`). -/
private noncomputable def agmSpec37 : PlookupKZGSpec testPairing where
  tSrs := fun _ => 2
  setup := fun _ => PMF.pure p37
  d := fun _ => 1
  ω := fun _ _ => 10
  table := fun _ _ => [1, 2, 3]
  tSrs_poly := ⟨1, Filter.eventually_atTop.mpr ⟨2, fun _ hn => by simpa using hn⟩⟩
  d_ppt := by realize_ppt
  ω_ppt := by realize_ppt
  table_ppt := by realize_ppt
  d_le_tSrs := fun _ => by norm_num
  isPrimitiveRoot_ω := fun _ desc hdesc => by
    have hEq : desc = p37 := by
      simpa only [PMF.support_pure, Set.mem_singleton_iff] using hdesc
    subst hEq
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl => ?_⟩
    have hm : l % 3 < 3 := Nat.mod_lt l (by decide)
    have hpow : (10 : ZMod p37.val) ^ (l % 3) = 1 := by
      have hdiv : 3 * (l / 3) + l % 3 = l := Nat.div_add_mod l 3
      calc
        (10 : ZMod p37.val) ^ (l % 3)
            = ((10 : ZMod p37.val) ^ 3) ^ (l / 3) * (10 : ZMod p37.val) ^ (l % 3) := by
              rw [show (10 : ZMod p37.val) ^ 3 = 1 by decide, one_pow, one_mul]
        _ = (10 : ZMod p37.val) ^ (3 * (l / 3) + l % 3) := by rw [← pow_mul, ← pow_add]
        _ = 1 := by rw [hdiv]; exact hl
    interval_cases hm' : l % 3
    · exact Nat.dvd_of_mod_eq_zero hm'
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  table_length := fun _ _ _ => rfl

/-- `isPPT_plookupAGMToQSDH` produces a uniform strict-PPT QSDH adversary on `agmSpec37`. -/
example :
    (plookupAGMToQSDH testPairing agmSpec37 (genAGMProver testPairing)).IsPPT :=
  isPPT_plookupAGMToQSDH testPairing agmSpec37 (genAGMProver testPairing)
    (genAGMProver_isPPT testPairing)

/-- Concrete `< 1` slack bound at `n = 4, p = 37, d = 1, tSrs = 2`:
`18/37 + 4/16 = 109/148 < 1`. -/
example :
    (plookupKZGAGMSoundGame testPairing agmSpec37 (genAGMProver testPairing) 4).succProbability ≤
      (109 : NNReal) / 148 +
        (qsdhGame testPairing agmSpec37.tSrs agmSpec37.setup
          (plookupAGMToQSDH testPairing agmSpec37 (genAGMProver testPairing)) 4).succProbability ∧
      (109 : NNReal) / 148 < 1 := by
  have hle :=
    succProbability_plookupKZGAGMSoundGame_le testPairing agmSpec37 (genAGMProver testPairing) 4
  have htsum :
      (∑' desc : testPairing.G₀.Desc,
          (agmSpec37.setup 4) desc * (↑(testPairing.G₀.order desc))⁻¹) =
        ((37 : ℝ≥0∞)⁻¹) := by
    rw [tsum_eq_single p37]
    · simp [agmSpec37, testPairing, primeFields]
    · intro desc hne
      simp [agmSpec37, PMF.pure_apply, hne]
  have hslack :
      (4 * ↑(agmSpec37.d 4) + 3 * ↑(agmSpec37.tSrs 4) + 8) *
          (∑' desc : testPairing.G₀.Desc,
            (agmSpec37.setup 4) desc * (↑(testPairing.G₀.order desc))⁻¹).toNNReal +
          4 / 2 ^ 4 =
        (109 : NNReal) / 148 := by
    rw [htsum, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    simp [agmSpec37]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hslack] using hle
  · norm_num

/-- Boundary check 1: an MSM-mismatched commitment word fails `IsValidKZGAlgebraicRep` and
therefore cannot satisfy `IsPlookupAGMCheat`. -/
example (β γ v ζ : ZMod (testPairing.G₀.order p7)) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (op : PlookupOpenWords) :
    let powers := testPairing.G₀.powerTable p7 (agmSpec37.tSrs 0) 3
    let c₁ : PlookupAlgCommit₁ := ⟨[false], [2, 1], [], [], [], [], []⟩
    ¬IsValidKZGAlgebraicRep testPairing p7 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF ∧
      ¬IsPlookupAGMCheat testPairing agmSpec37 0 p7 3 c₁ β γ c₂ v c₃ ζ op := by
  intro powers c₁
  have hbad :
      ¬IsValidKZGAlgebraicRep testPairing p7 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF := by
    rw [isValidKZGAlgebraicRep_iff]
    rintro ⟨_, hmsm⟩
    have hpow :
        powers = List.ofFn fun i : Fin 3 =>
          testPairing.G₀.encode p7 (((3 : ZMod 7) ^ i.val) • testPairing.G₀.generator p7) := by
      refine List.ext_getElem ?_ fun i hi1 _ => ?_
      · simp [powers, agmSpec37]
      · simp only [List.getElem_ofFn]
        exact testPairing.G₀.getElem_powerTable p7 (agmSpec37.tSrs 0) 3 hi1
    have hmsmEq :
        testPairing.G₀.groupMsmWord p7 c₁.coeffsF powers =
          testPairing.G₀.encode p7 (5 : ZMod 7) := by
      rw [hpow, PrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
      congr 1
    have h5 : testPairing.G₀.encode p7 (5 : ZMod 7) = [true, false, true] := by
      change (5 : ZMod 7).val.bits = [true, false, true]
      decide
    have hbits : ([false] : List Bool) = [true, false, true] := hmsm.trans (hmsmEq.trans h5)
    cases hbits
  exact ⟨hbad, not_isPlookupAGMCheat_of_not_isValidKZGAlgebraicRep fun h => hbad h.1⟩

/-- Boundary check 2: an SRS-basis degree overflow (`coeffsF.length > tSrs + 1`) fails
`IsValidKZGAlgebraicRep` even when `commF` equals `groupMsmWord`. -/
example (β γ v ζ : ZMod (testPairing.G₀.order p7)) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (op : PlookupOpenWords) :
    let powers := testPairing.G₀.powerTable p7 (agmSpec37.tSrs 0) 3
    let c₁ : PlookupAlgCommit₁ :=
      ⟨testPairing.G₀.groupMsmWord p7 [1, 0, 0, 0] powers, [1, 0, 0, 0], [], [], [], [], []⟩
    ¬IsValidKZGAlgebraicRep testPairing p7 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF ∧
      ¬IsPlookupAGMCheat testPairing agmSpec37 0 p7 3 c₁ β γ c₂ v c₃ ζ op := by
  intro powers c₁
  have hbad :
      ¬IsValidKZGAlgebraicRep testPairing p7 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF := by
    rw [isValidKZGAlgebraicRep_iff]
    rintro ⟨hlen, _⟩
    simp only [c₁, agmSpec37] at hlen
    norm_num at hlen
  exact ⟨hbad, not_isPlookupAGMCheat_of_not_isValidKZGAlgebraicRep fun h => hbad h.1⟩

/-- Concrete `p = 7` Plookup spec (`d = 0`, `tSrs = 2`, primitive 2nd root `ω = 6`, zero table)
for verifying pointwise QSDH witness extraction (`plookupAGMExtractQSDH_sound`). -/
private noncomputable def agmSpec7Zero : PlookupKZGSpec testPairing where
  tSrs := fun _ => 2
  setup := fun _ => PMF.pure p7
  d := fun _ => 0
  ω := fun _ _ => 6
  table := fun _ _ => [0, 0]
  tSrs_poly := ⟨1, Filter.eventually_atTop.mpr ⟨2, fun _ hn => by simpa using hn⟩⟩
  d_ppt := by realize_ppt
  ω_ppt := by realize_ppt
  table_ppt := by realize_ppt
  d_le_tSrs := fun _ => by norm_num
  isPrimitiveRoot_ω := fun _ desc hdesc => by
    have hEq : desc = p7 := by
      simpa only [PMF.support_pure, Set.mem_singleton_iff] using hdesc
    subst hEq
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl => ?_⟩
    have hm : l % 2 < 2 := Nat.mod_lt l (by decide)
    have hpow : (6 : ZMod p7.val) ^ (l % 2) = 1 := by
      have hdiv : 2 * (l / 2) + l % 2 = l := Nat.div_add_mod l 2
      calc
        (6 : ZMod p7.val) ^ (l % 2)
            = ((6 : ZMod p7.val) ^ 2) ^ (l / 2) * (6 : ZMod p7.val) ^ (l % 2) := by
              rw [show (6 : ZMod p7.val) ^ 2 = 1 by decide, one_pow, one_mul]
        _ = (6 : ZMod p7.val) ^ (2 * (l / 2) + l % 2) := by rw [← pow_mul, ← pow_add]
        _ = 1 := by rw [hdiv]; exact hl
    interval_cases hm' : l % 2
    · exact Nat.dvd_of_mod_eq_zero hm'
    · exact absurd hpow (by decide)
  table_length := fun _ _ _ => rfl

/-- Helper verifying the forged `p = 7, τ = 3, ζ = 2` evaluation `6 ≠ 5` on `f(X) = 1 + 2X`. -/
private theorem agmSpec7Zero_forgedVerify :
    kzgVerifySingle (KZGSRS.setup testPairing p7 2 3)
      (kzgCommit (KZGSRS.setup testPairing p7 2 3) (C 1 + 2 * X)) (2 : ZMod 7) 6 1 = true := by
  have hcomm : kzgCommit (KZGSRS.setup testPairing p7 2 3) (C 1 + 2 * X) = (0 : ZMod 7) := by
    simp only [kzgCommit, KZGSRS.setup, testPairing, primeFields]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, smul_eq_mul, mul_one,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero, Polynomial.coeff_X_one,
      Polynomial.coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    decide
  rw [kzgVerifySingle_eq_true_iff, hcomm]
  simp only [smul_eq_mul, mul_one, zero_sub, map_neg, LinearMap.neg_apply,
    bilinearOfSmulGenerator_apply]
  decide

/-- Helper extracting `(ζ = 2, w = 1)` from the forged `p = 7` slot on `f(X) = 1 + 2X`. -/
private theorem agmSpec7Zero_forgedSlotExtract :
    plookupForgedSlotExtract (KZGSRS.setup testPairing p7 2 3)
        (Polynomial.ofNatCoeffList 7 [1, 2]) (2 : ZMod 7) (6 : ZMod 7) 1 =
      some ((2 : ZMod 7), (1 : testPairing.G₀.Carrier p7)) := by
  have hf : Polynomial.ofNatCoeffList 7 [1, 2] = C 1 + 2 * X := by
    rw [Polynomial.ofNatCoeffList]
    simp only [List.map_cons, List.map_nil, Nat.cast_one, Nat.cast_ofNat]
    rw [Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail, List.headD_cons, List.tail_cons,
      Polynomial.ofCoeffList_singleton, show (C (2 : ZMod 7)) = 2 from map_ofNat C 2]
    ring
  have hq : kzgQuotient (C (1 : ZMod 7) + 2 * X) 2 = C 2 := by
    simp only [kzgQuotient]
    have h5 : (C (1 : ZMod 7) + 2 * X).eval 2 = 5 := by
      simp only [map_one, eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
      decide
    have hfac : C (1 : ZMod 7) + 2 * X - C 5 = C 2 * (X - C 2) := by
      rw [show (5 : ZMod 7) = 1 + 2 * 2 by decide]
      simp only [map_add, map_mul, map_ofNat]
      ring
    rw [h5, hfac]
    exact mul_div_cancel_right₀ (C (2 : ZMod 7)) (Polynomial.X_sub_C_ne_zero 2)
  have hopen : (kzgOpenSingle (KZGSRS.setup testPairing p7 2 3) (C 1 + 2 * X) 2).proof = 2 := by
    simp only [kzgOpenSingle, hq, kzgCommit, KZGSRS.setup, testPairing, primeFields]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, smul_eq_mul,
      mul_one, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ]
    decide
  rw [hf, plookupForgedSlotExtract]
  have hEval : (C (1 : ZMod 7) + 2 * X).eval (2 : ZMod 7) = 5 := by
    simp only [map_one, eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
    decide
  rw [hEval, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), hopen, kzgExtractTrapdoor]
  simp only [testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, smul_eq_mul]
  rw [show (1 : ZMod 7) - 2 = 5 - 6 by decide, inv_mul_cancel₀ (by decide)]

/-- Pointwise QSDH witness extraction at `p = 7, τ = 3, ζ = 2`: a forged evaluation `6 ≠ 5` on
`f(X) = 1 + 2X` extracts `c = 5`, `wWord = encode ((3 + 5)⁻¹ • 1) = encode 1` via
`plookupAGMExtractQSDH_sound`. -/
example :
    let inp : QSDHInput testPairing :=
      { desc := p7
        powers := testPairing.G₀.powerTable p7 2 3
        uWord := testPairing.G₁.encode p7 ((3 : ZMod 7) • testPairing.G₁.generator p7) }
    let c₁ : PlookupAlgCommit₁ := ⟨[], [1, 2], [], [], [], [], []⟩
    let c₂ : PlookupAlgCommit₂ := ⟨[], [], []⟩
    let c₃ : PlookupAlgCommit₃ := ⟨[], [], []⟩
    let op : PlookupOpenWords :=
      ⟨⟨6, [true]⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩,
       ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩⟩
    kzgVerifySingle (KZGSRS.setup testPairing p7 2 3)
        (kzgCommit (KZGSRS.setup testPairing p7 2 3) (C 1 + 2 * X)) 2 6 1 = true ∧
      ∃ c wWord,
        plookupAGMExtractQSDH testPairing agmSpec7Zero 0 inp c₁ c₂ c₃ 2 op = some (c, wWord) ∧
          (3 : ZMod (testPairing.G₀.order p7)) + ↑c ≠ 0 ∧
          wWord = testPairing.G₀.encode p7
            (((3 : ZMod (testPairing.G₀.order p7)) + ↑c)⁻¹ • testPairing.G₀.generator p7) := by
  intro inp c₁ c₂ c₃ op
  let opens : PlookupOpenings (testPairing.G₀.Carrier p7) :=
    ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have heq :
      plookupKZGExtract (KZGSRS.setup testPairing p7 2 3) (↑(agmSpec7Zero.ω 0 p7)) (2 : ZMod 7)
          (Polynomial.ofNatCoeffList 7 c₁.coeffsF)
          (plookupInterp (agmSpec7Zero.d 0) (↑(agmSpec7Zero.ω 0 p7))
            (plookupTableVec agmSpec7Zero 0 p7))
          (Polynomial.ofNatCoeffList 7 c₁.coeffsH₁)
          (Polynomial.ofNatCoeffList 7 c₁.coeffsH₂)
          (Polynomial.ofNatCoeffList 7 c₂.coeffsZ)
          (Polynomial.ofNatCoeffList 7 c₃.coeffsQ)
          (plookupOpenWordsToEvals 7 op) opens =
        some ((2 : ZMod 7), (1 : testPairing.G₀.Carrier p7)) := by
    rw [plookupKZGExtract]
    have hslot := agmSpec7Zero_forgedSlotExtract
    change (plookupForgedSlotExtract (KZGSRS.setup testPairing p7 2 3)
        (Polynomial.ofNatCoeffList 7 [1, 2]) (2 : ZMod 7) (↑(6 : ℕ)) (1 : ZMod 7)).or _ = _
    simp only [Nat.cast_ofNat]
    rw [hslot]
    rfl
  refine ⟨agmSpec7Zero_forgedVerify, ?_⟩
  have hlenF : c₁.coeffsF.length ≤ agmSpec7Zero.tSrs 0 + 1 := by simp [c₁, agmSpec7Zero]
  have hlenH₁ : c₁.coeffsH₁.length ≤ agmSpec7Zero.tSrs 0 + 1 := by simp [c₁, agmSpec7Zero]
  have hlenH₂ : c₁.coeffsH₂.length ≤ agmSpec7Zero.tSrs 0 + 1 := by simp [c₁, agmSpec7Zero]
  have hlenZ : c₂.coeffsZ.length ≤ agmSpec7Zero.tSrs 0 + 1 := by simp [c₂, agmSpec7Zero]
  have hlenQ : c₃.coeffsQ.length ≤ agmSpec7Zero.tSrs 0 + 1 := by simp [c₃, agmSpec7Zero]
  have hsupp : p7 ∈ (agmSpec7Zero.setup 0).support := by simp [agmSpec7Zero]
  have hpf : op.slotF.proof = testPairing.G₀.encode p7 opens.proofF := by
    change ([true] : List Bool) = (1 : ZMod 7).val.bits
    decide
  have hp0 : ([] : List Bool) = testPairing.G₀.encode p7 (0 : testPairing.G₀.Carrier p7) := by
    change ([] : List Bool) = (0 : ZMod 7).val.bits
    decide
  exact plookupAGMExtractQSDH_sound testPairing agmSpec7Zero hsupp (3 : ZMod 7)
    hlenF hlenH₁ hlenH₂ hlenZ hlenQ hpf hp0 hp0 hp0 hp0 hp0 hp0 hp0 hp0 hp0
    (z := (2 : ZMod 7)) (w := (1 : testPairing.G₀.Carrier p7))
    heq (by decide) (by
      change (1 : ZMod 7) = ((3 : ZMod 7) - 2)⁻¹ * 1
      rw [show (3 : ZMod 7) - 2 = 1 by decide, inv_one, mul_one])
