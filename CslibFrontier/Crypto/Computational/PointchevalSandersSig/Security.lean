/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# EUF-CMA Security of Word-Level Pointcheval–Sanders Signatures

This module defines the interactive Type-3 bilinear hardness assumption `PSAssumptionHard` and
proves existential unforgeability under adaptive chosen-message attack (EUF-CMA) for the
word-level Pointcheval–Sanders signature algorithms defined in
`CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word`.

## Main definitions

* `Cslib.Crypto.PointchevalSandersSig.PSAdversary`,
  `Cslib.Crypto.PointchevalSandersSig.psAssumptionOracle`,
  `Cslib.Crypto.PointchevalSandersSig.psAssumptionGame`,
  `Cslib.Crypto.PointchevalSandersSig.PSAssumptionHard`: interactive single-scalar Type-3
  bilinear PS assumption over a `DecodablePairingGroupFamily`.
* `Cslib.Crypto.PointchevalSandersSig.psVectorEufCmaGame`: adaptive EUF-CMA experiment over
  canonical `r`-message vectors.
* `Cslib.Crypto.PointchevalSandersSig.psToAssumptionAdversary`: direct algebraic-masking
  reduction from an adaptive word forger to `PSAssumptionHard`.

## Main results

* `Cslib.Crypto.PointchevalSandersSig.isPPT_psToAssumptionAdversary`: strict-PPT witness for the
  reduction adversary.
* `Cslib.Crypto.PointchevalSandersSig.psVectorEufCma_of_psAssumptionHard`: adaptive EUF-CMA
  security for `r`-block word signatures under `PSAssumptionHard`.
* `Cslib.Crypto.PointchevalSandersSig.not_psAssumptionHard_const`: nonvacuity witness showing that
  `PSAssumptionHard` fails on every constant setup distribution.
-/

public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Interactive single-scalar PS hardness assumption -/

/-- Input encoding for single-scalar PS assumption adversaries: `(n, d, XWord, YWord)`. -/
@[expose] def encPSInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))

/-- Adaptive oracle adversary against the single-scalar PS assumption. -/
abbrev PSAdversary (P : PairingGroupFamily) :=
  ℕ → P.G₀.Desc × List Bool × List Bool → WordOracleComp Unit (List Bool × List Bool)

/-- Uniform strict oracle-PPT efficiency for a `PSAdversary`. -/
@[expose] def PSAdversary.IsPPT (P : PairingGroupFamily) (adversary : PSAdversary P) : Prop :=
  IsOraclePPTOn (encPSInput P) (encProd encBits encBits) fun x => adversary x.1 x.2

/-- Ideal single-scalar PS signing oracle on `s ∈ ZMod q`: refuses non-canonical queries without
logging and otherwise draws a fresh uniform nonzero base `(u : ZMod q) • g₀` and returns
`(u • g₀, (u * (x + s * y)) • g₀)`. -/
@[expose] noncomputable def psAssumptionOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x y : ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    match scalarModDecoder (P.G₀.order d) request.2 with
    | none => PMF.pure ([], queried)
    | some s =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h : P.G₀.Carrier d := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s2 : P.G₀.Carrier d :=
          ((u : ZMod (P.G₀.order d)) * (x + s * y)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s2), s :: queried)

/-- Fixed-parameter single-scalar PS forgery predicate on adversary output `(sWord, sigWord)`. -/
@[expose] noncomputable def psAssumptionWin (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x y : ZMod (P.G₀.order d)) (sWord sigWord : List Bool)
    (queried : List (ZMod (P.G₀.order d))) : Bool :=
  match scalarModDecoder (P.G₀.order d) sWord, bitsPairDecoder.decode sigWord with
  | some sStar, some (s1Word, s2Word) =>
    match P.decode₀ d s1Word, P.decode₀ d s2Word with
    | some s1, some s2 =>
      decide (sStar ∉ queried ∧ s1 ≠ 0 ∧
        P.pair d s1 (x • P.G₁.generator d + sStar • (y • P.G₁.generator d)) =
          P.pair d s2 (P.G₁.generator d))
    | _, _ => false
  | _, _ => false

/-- The single-scalar Type-3 interactive Pointcheval–Sanders experiment relative to `setup`. -/
@[expose] noncomputable def psAssumptionGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : PSAdversary P.toPairingGroupFamily) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
        let xWord := P.G₁.encode d (x • P.G₁.generator d)
        let yWord := P.G₁.encode d (y • P.G₁.generator d)
        (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
          (adversary n (d, xWord, yWord)) []).map fun ((sWord, sigWord), queried) =>
          psAssumptionWin P d x y sWord sigWord queried

/-- Hardness of the single-scalar interactive Type-3 Pointcheval–Sanders assumption relative to
`setup`: every uniform strict oracle-PPT adversary wins `psAssumptionGame` with negligible
probability.

This predicate is novel to this library; it is an interactive `q`-type assumption in Type-3
bilinear groups that does not follow from static bilinear assumptions such as `DecisionBDH` or
`CoCDH`, and is plausible in the generic bilinear group model. -/
@[expose] def PSAssumptionHard (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : PSAdversary P.toPairingGroupFamily,
    PSAdversary.IsPPT P.toPairingGroupFamily adversary →
    Negligible fun n => Game.succProbability (psAssumptionGame P setup adversary n)

/-! ### Constant-setup nonvacuity witness -/

private noncomputable def breakZeroPSAdversary (P : PairingGroupFamily) : PSAdversary P :=
  fun _ input =>
    let d := input.1
    pure (encNat 0, encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0))

private theorem isPPT_breakZeroPSAdversary (P : PairingGroupFamily) :
    PSAdversary.IsPPT P (breakZeroPSAdversary P) := by
  have hd : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool => x.2.1)
      (encPSInput P) P.G₀.encDesc := by fun_prop
  have hg₀ := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hz₀ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hsig := (hg₀.prod hz₀).encoding_comp
  have hzero : ComputableInPolyTime (fun _ : ℕ × P.G₀.Desc × List Bool × List Bool => encNat 0)
      (encPSInput P) encBits :=
    ComputableInPolyTime.const _
  exact (hzero.prod hsig).isOraclePPTOn (Operation := Unit)

/-- `PSAssumptionHard` fails for every fixed pairing group description `d`: outputting `s* = 0`
and `(g₀, 0)` with zero queries succeeds whenever `x = 0`, which happens with probability
`1 / q`. -/
theorem not_psAssumptionHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ PSAssumptionHard P fun _ => PMF.pure d := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro hPS
  have hneg := hPS (breakZeroPSAdversary P.toPairingGroupFamily)
    (isPPT_breakZeroPSAdversary P.toPairingGroupFamily)
  have hsucc : ∀ n, Game.succProbability
      (psAssumptionGame P (fun _ => PMF.pure d) (breakZeroPSAdversary P.toPairingGroupFamily) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    intro n
    have hdec0 : scalarModDecoder (P.G₀.order d) (encNat 0) = some (0 : ZMod (P.G₀.order d)) := by
      simpa using scalarModDecoder_encNat (0 : ZMod (P.G₀.order d))
    have hsigDec := bitsPairDecoder.decode_enc
      (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)
    have hwin : ∀ x y : ZMod (P.G₀.order d),
        psAssumptionWin P d x y (encNat 0)
          (encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)) [] =
          decide (0 = x) := by
      intro x y
      simp only [psAssumptionWin, hdec0, hsigDec, P.decode₀_encode, List.not_mem_nil,
        not_false_eq_true, true_and, zero_smul, add_zero, map_zero, LinearMap.zero_apply,
        decide_eq_decide]
      constructor
      · rintro ⟨_, hpair⟩
        have hinj : P.pair d (P.G₀.generator d) (x • P.G₁.generator d) = 0 → 0 = x := by
          intro hp
          rw [map_smul, P.pair_generator] at hp
          exact (P.GT.toFamily.smul_generator_injective d (by simpa using hp)).symm
        exact hinj hpair
      · intro hx
        subst hx
        exact ⟨P.G₀.generator_ne_zero d, by simp⟩
    have hmap_pure : ∀ x y : ZMod (P.G₀.order d),
        ((PMF.pure ((encNat 0, encProd encBits encBits
          (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)),
          ([] : List (ZMod (P.G₀.order d))))).map
          (fun out => psAssumptionWin P d x y out.1.1 out.1.2 out.2)) =
          PMF.pure (decide (0 = x)) := by
      intro x y
      rw [← PMF.bind_pure_comp, PMF.pure_bind]
      exact congrArg PMF.pure (hwin x y)
    have hgame : psAssumptionGame P (fun _ => PMF.pure d)
        (breakZeroPSAdversary P.toPairingGroupFamily) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          PMF.pure (decide (0 = x)) := by
      simp only [psAssumptionGame, PMF.pure_bind, breakZeroPSAdversary,
        ProbOracleComp.runWith_pure, hmap_pure, PMF.bind_const]
    have hp := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
    rw [ZMod.card] at hp
    rw [hgame, Game.succProbability, hp, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  simp only [hsucc] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    hneg

/-! ### Statistical and algebraic support lemmas -/

private noncomputable def zmodNonzeroOrOne (q : ℕ) (a : ZMod q) : ZMod q :=
  if a = 0 then 1 else a

private theorem nonzeroModOrOne_cast_eq {q : ℕ} [hq : Fact q.Prime] (u : ℕ) :
    ((nonzeroModOrOne q u : ℕ) : ZMod q) = zmodNonzeroOrOne q (u : ZMod q) := by
  unfold nonzeroModOrOne zmodNonzeroOrOne
  have hz : (u % q == 0) = decide ((u : ZMod q) = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.dvd_of_mod_eq_zero h, fun h => Nat.dvd_iff_mod_eq_zero.mp h⟩
  rw [hz]
  by_cases h0 : (u : ZMod q) = 0 <;> simp [h0, ZMod.natCast_mod]

private theorem map_zmodNonzeroOrOne_units (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).map (zmodNonzeroOrOne q) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map Units.val := by
  rw [PMF.map_comp]
  congr 1 with u
  simp [zmodNonzeroOrOne, u.ne_zero]

open Classical in
private theorem closeTo_nonzeroUnit_sampleExp (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) :
    CloseTo ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val)
      ((ProbComp.eval (P.G₀.sampleExp n d)).map
        fun u => ((nonzeroModOrOne (P.G₀.order d) u : ℕ) : ZMod (P.G₀.order d)))
      ((1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero q := ⟨hprime.elim.ne_zero⟩
  have htot : q - q.totient = 1 := by
    rw [Nat.totient_prime hprime.elim]
    have := hprime.elim.one_le
    omega
  have h1 : CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val)
      (PMF.uniformOfFintype (ZMod q)) ((1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    refine (Game.closeTo_of_advantage_decide_le fun E => ?_).symm
    have hadv := Game.advantage_bind_units_le q (fun a => PMF.pure (decide (a ∈ E)))
    rw [htot, Nat.cast_one] at hadv
    rw [PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact hadv
  have h2 : CloseTo ((PMF.uniformOfFintype (ZMod q)).map (zmodNonzeroOrOne q))
      ((ProbComp.eval (P.G₀.sampleExp n d)).map fun u : ℕ =>
        zmodNonzeroOrOne q (u : ZMod q)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hs := (P.G₀.closeTo_uniform_sampleExp n d).map (zmodNonzeroOrOne q)
    simpa only [PMF.map_comp, Function.comp_def] using hs
  have h1' := h1.map (zmodNonzeroOrOne q)
  rw [map_zmodNonzeroOrOne_units q] at h1'
  have htr := h1'.trans h2
  have heq : ((ProbComp.eval (P.G₀.sampleExp n d)).map fun u : ℕ =>
      ((nonzeroModOrOne q u : ℕ) : ZMod q)) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun u : ℕ => zmodNonzeroOrOne q (u : ZMod q) := by
    congr 1 with u
    exact nonzeroModOrOne_cast_eq u
  rw [heq]
  exact htr.mono (by simp only [ENNReal.coe_add, add_comm]; rfl)

private theorem closeTo_runWith_of_isQueryBounded {Operation α State : Type}
    (h₁ h₂ : Operation × List Bool → StateT State PMF (List Bool))
    {ε : ℝ≥0∞} (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) ε)
    {Q : ℕ} {prog : WordOracleComp Operation α} (hQ : prog.IsQueryBounded Q) (s : State) :
    CloseTo (ProbOracleComp.runWith h₁ prog s) (ProbOracleComp.runWith h₂ prog s)
      ((Q : ℝ≥0∞) * ε) := by
  classical
  induction hQ generalizing s with
  | pure a Q =>
    simp only [ProbOracleComp.runWith_pure]
    exact (CloseTo.refl _).mono (bot_le)
  | liftBind q cont Q _ ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query q) cont =
        (OracleComp.query q >>= cont) := rfl
    rcases q with k | extQ
    · have h0 : Q + Sum.elim (fun _ : ℕ => 0) (fun _ : Operation × List Bool => 1)
          (Sum.inl k) = Q := by simp
      rw [h0]
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      exact CloseTo.bind_right _ fun r _ => by
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih r s
    · have h1 : ((Q + Sum.elim (fun _ : ℕ => 0) (fun _ : Operation × List Bool => 1)
          (Sum.inr extQ) : ℕ) : ℝ≥0∞) = (Q : ℝ≥0∞) + 1 := by
        simp [Nat.cast_add]
      rw [h1, add_mul, one_mul, add_comm]
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      exact CloseTo.bind (hstep extQ s) fun res _ => by
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih res.1 res.2

private theorem map_uniform_dotProd_of_ne_zero {q r : ℕ} [hq : Fact q.Prime]
    (δ : Fin r → ZMod q) (hδ : δ ≠ 0) :
    (PMF.uniformOfFintype (Fin r → ZMod q)).map (fun α => ∑ i : Fin r, α i * δ i) =
      PMF.uniformOfFintype (ZMod q) := by
  classical
  have hnz : NeZero q := ⟨hq.elim.ne_zero⟩
  have hne0 : ∃ i₀ : Fin r, δ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (funext h)
  obtain ⟨i₀, hi₀⟩ := hne0
  let p := (PMF.uniformOfFintype (Fin r → ZMod q)).map (fun α => ∑ i : Fin r, α i * δ i)
  have hshift : ∀ k : ZMod q, p k = p 0 := by
    intro k
    let c : Fin r → ZMod q := Pi.single (M := fun _ => ZMod q) i₀ (k * (δ i₀)⁻¹)
    let e : (Fin r → ZMod q) ≃ (Fin r → ZMod q) := Equiv.addLeft c
    have hinj : ∀ α : Fin r → ZMod q,
        (∑ i : Fin r, (e α) i * δ i) = k + ∑ i : Fin r, α i * δ i := by
      intro α
      simp only [e, Equiv.coe_addLeft, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hsingle : (∑ i : Fin r, c i * δ i) = k := by
        rw [Finset.sum_eq_single i₀]
        · simp [c, mul_assoc, inv_mul_cancel₀ hi₀]
        · intro j _ hji
          simp [c, hji]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hsingle]
    have hmap := congrArg (fun ν : PMF (Fin r → ZMod q) =>
        ν.map fun α => ∑ i : Fin r, α i * δ i) (PMF.uniformOfFintype_map_equiv e)
    rw [PMF.map_comp] at hmap
    have hcomp : ((fun α => ∑ i : Fin r, α i * δ i) ∘ e) =
        (fun s => k + s) ∘ (fun α => ∑ i : Fin r, α i * δ i) := by
      funext α
      exact hinj α
    rw [hcomp, ← PMF.map_comp] at hmap
    have heval := congrArg (fun ν : PMF (ZMod q) => ν k) hmap
    dsimp only [p] at heval ⊢
    rw [PMF.map_apply] at heval
    have htsum : (∑' s : ZMod q, if k = k + s then p s else 0) = p 0 := by
      rw [tsum_eq_single (0 : ZMod q)]
      · simp [p]
      · intro s hs
        have : k ≠ k + s := fun hk => hs (by simpa using hk.symm)
        simp [this]
    calc p k = ∑' s : ZMod q, if k = k + s then p s else 0 := by convert heval.symm
      _ = p 0 := by convert htsum
  have hsum : (q : ℝ≥0∞) * p 0 = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype] at h1
    simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
    exact h1
  ext k
  rw [hshift k, PMF.uniformOfFintype_apply, ZMod.card]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.elim.ne_zero
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  calc p 0 = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * p 0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
    _ = (q : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

private theorem map_uniform_exists_dotProd_eq_le {q r : ℕ} [hq : Fact q.Prime]
    (mStar : Fin r → ZMod q) :
    ∀ (queried : List (Fin r → ZMod q)), mStar ∉ queried →
      ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∃ m ∈ queried, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true ≤
        (queried.length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹
  | [], _ => by simp
  | m :: ms, hnot => by
    have hm_ne : m - mStar ≠ 0 := by
      intro h0
      exact hnot (List.mem_cons.mpr (Or.inl (sub_eq_zero.mp h0).symm))
    have hms_not : mStar ∉ ms := fun h => hnot (List.mem_cons_of_mem _ h)
    have hsingle : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true = (q : ℝ≥0∞)⁻¹ := by
      have hdot : ∀ α : Fin r → ZMod q,
          (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i) ↔
            (∑ i : Fin r, α i * (m i - mStar i) = 0) := by
        intro α
        simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      have hmap : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) =
          ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
            ∑ i : Fin r, α i * (m - mStar) i).map fun z => decide (z = 0) := by
        rw [PMF.map_comp]
        congr 1 with α
        simp [hdot]
      rw [hmap, map_uniform_dotProd_of_ne_zero (m - mStar) hm_ne,
        PMF.map_apply, tsum_eq_single (0 : ZMod q)]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro z hz
        simp [hz]
    have hsplit : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∃ x ∈ m :: ms, ∑ i : Fin r, α i * x i = ∑ i : Fin r, α i * mStar i)) true ≤
        ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true +
        ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∃ x ∈ ms, ∑ i : Fin r, α i * x i = ∑ i : Fin r, α i * mStar i)) true := by
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      refine Probability.PMF.map_true_le_add _ fun α _ h => ?_
      simp only [decide_eq_true_eq, List.mem_cons, exists_eq_or_imp] at h ⊢
      exact h
    calc _ ≤ _ := hsplit
      _ ≤ (q : ℝ≥0∞)⁻¹ + (ms.length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
        add_le_add hsingle.le (map_uniform_exists_dotProd_eq_le mStar ms hms_not)
      _ = ((m :: ms).length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        ring

/-! ### Adaptive EUF-CMA game and direct strict-PPT reduction -/

/-- Adaptive EUF-CMA experiment for word-level Pointcheval–Sanders signatures over canonical
`r`-message vectors. -/
@[expose] noncomputable def psVectorEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (setup n).bind fun d => ProbComp.eval do
    let (pkWord, skWord) ← psVectorKeyGen P d r n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) skWord))
      (adversary n pkWord)).run []
    let ((msgWord, sigWord), queried) := out
    return isMsgVector (P.G₀.order d) r msgWord && !queried.contains msgWord &&
      psVectorVerify P d r pkWord msgWord sigWord

/-- Uniform polynomial bit-length bound for valid `G₀` signature pairs. -/
@[expose] def psReplyLimit (P : PairingGroupFamily) (c₀ d₀ : ℕ) (d : P.G₀.Desc) : ℕ :=
  3 * (c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀) + 2

@[fun_prop] private theorem computableInPolyTime_psReplyLimit (P : PairingGroupFamily)
    {c₀ d₀ : ℕ} {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) :
    ComputableInPolyTime (fun a => psReplyLimit P c₀ d₀ (d a)) enc encUnary := by
  unfold psReplyLimit
  have hlen : ComputableInPolyTime (fun a => (P.G₀.encDesc (d a)).length) enc encUnary :=
    (ComputableInPolyTime.encoding_length P.G₀.encDesc).comp hd
  fun_prop

/-- Build masked public key elements `α_i • Y + β_i • g₁` in `G₁`. -/
@[expose] def mkMaskedYWords (P : PairingGroupFamily) (d : P.G₀.Desc) (YWord : List Bool) :
    ∀ k : ℕ, (Fin k → ℕ) → (Fin k → ℕ) → List (List Bool)
  | 0, _, _ => []
  | k + 1, αs, βs =>
    let q := P.G₀.order d
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    let yiWord := P.G₁.add (d, P.G₁.smul (d, αs 0 % q, YWord), P.G₁.smul (d, βs 0 % q, g₁Word))
    yiWord :: mkMaskedYWords P d YWord k (fun i => αs i.succ) (fun i => βs i.succ)

@[fun_prop] private theorem computableInPolyTime_mkMaskedYWords (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {YWord : α → List Bool} :
    ∀ k : ℕ, ∀ {αs βs : α → Fin k → ℕ},
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime YWord enc encBits →
      ComputableInPolyTime αs enc (encFinFn k encNat) →
      ComputableInPolyTime βs enc (encFinFn k encNat) →
      ComputableInPolyTime (fun a => mkMaskedYWords P (d a) (YWord a) k (αs a) (βs a)) enc
        (encList encBits)
  | 0, _, _, _, _, _, _ => by
    simpa [mkMaskedYWords] using ComputableInPolyTime.const ([] : List (List Bool))
  | k + 1, αs, βs, hd, hY, hα, hβ => by
    have hq := P.G₀.computableInPolyTime_order.comp hd
    have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
    have hαlist : ComputableInPolyTime (fun a => List.ofFn (αs a)) enc (encList encNat) :=
      hα.of_enc_eq fun _ => rfl
    have hβlist : ComputableInPolyTime (fun a => List.ofFn (βs a)) enc (encList encNat) :=
      hβ.of_enc_eq fun _ => rfl
    have hα0 : ComputableInPolyTime (fun a => αs a 0) enc encNat := by
      have hh := ComputableInPolyTime.listHeadDWithInput hαlist (ComputableInPolyTime.const 0)
      exact hh.of_enc_eq fun a => by rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hβ0 : ComputableInPolyTime (fun a => βs a 0) enc encNat := by
      have hh := ComputableInPolyTime.listHeadDWithInput hβlist (ComputableInPolyTime.const 0)
      exact hh.of_enc_eq fun a => by rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have ht1 : ComputableInPolyTime
        (fun a => P.G₁.smul (d a, αs a 0 % P.G₀.order (d a), YWord a)) enc encBits :=
      (P.G₁.toFamily.computableInPolyTime_smul.comp
        (hd.prod ((ComputableInPolyTime.binary_mod' hα0 hq).prod hY))).of_enc_eq fun _ => rfl
    have ht2 : ComputableInPolyTime
        (fun a => P.G₁.smul (d a, βs a 0 % P.G₀.order (d a),
          P.G₁.encode (d a) (P.G₁.generator (d a)))) enc encBits :=
      (P.G₁.toFamily.computableInPolyTime_smul.comp
        (hd.prod ((ComputableInPolyTime.binary_mod' hβ0 hq).prod hg₁))).of_enc_eq fun _ => rfl
    have hhead : ComputableInPolyTime
        (fun a => P.G₁.add (d a, P.G₁.smul (d a, αs a 0 % P.G₀.order (d a), YWord a),
          P.G₁.smul (d a, βs a 0 % P.G₀.order (d a), P.G₁.encode (d a) (P.G₁.generator (d a)))))
        enc encBits :=
      (P.G₁.toFamily.computableInPolyTime_add.comp (hd.prod (ht1.prod ht2))).of_enc_eq fun _ => rfl
    have hαtail : ComputableInPolyTime (fun a => fun i : Fin k => αs a i.succ) enc
        (encFinFn k encNat) :=
      ((ComputableInPolyTime.listTail encNat).comp hαlist).of_enc_eq fun a => by
        dsimp only [Function.comp_def]
        rw [List.ofFn_succ, List.tail_cons]
        rfl
    have hβtail : ComputableInPolyTime (fun a => fun i : Fin k => βs a i.succ) enc
        (encFinFn k encNat) :=
      ((ComputableInPolyTime.listTail encNat).comp hβlist).of_enc_eq fun a => by
        dsimp only [Function.comp_def]
        rw [List.ofFn_succ, List.tail_cons]
        rfl
    have htail := computableInPolyTime_mkMaskedYWords P k hd hY hαtail hβtail
    exact ((ComputableInPolyTime.cons encBits).comp (hhead.prod htail)).of_enc_eq fun _ => rfl

theorem mkMaskedYWords_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (y : ZMod (P.G₀.order d)) :
    ∀ (k : ℕ) (αs βs : Fin k → ZMod (P.G₀.order d)),
      mkMaskedYWords P d (P.G₁.encode d (y • P.G₁.generator d)) k
          (fun i => (αs i).val) (fun i => (βs i).val) =
        List.ofFn fun i => P.G₁.encode d ((αs i * y + βs i) • P.G₁.generator d)
  | 0, _, _ => by simp [mkMaskedYWords]
  | k + 1, αs, βs => by
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    simp only [mkMaskedYWords, Nat.mod_eq_of_lt (ZMod.val_lt _), P.G₁.smul_encode,
      ZMod.natCast_zmod_val, smul_smul, P.G₁.add_encode, ← add_smul, List.ofFn_succ]
    congr 1
    exact mkMaskedYWords_encode P d y k (fun i => αs i.succ) (fun i => βs i.succ)

/-- Stateless oracle handler simulating the `r`-block PS signing oracle via one call to the
single-scalar PS oracle. -/
@[expose] def psReductionHandler (P : PairingGroupFamily) (c₀ d₀ : ℕ) (d : P.G₀.Desc)
    (r : ℕ) (αNats βNats : List ℕ) (request : Unit × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) := fun _ =>
  match natListDecoder.decode request.2 with
  | none => return ([], ())
  | some mNats =>
    let q := P.G₀.order d
    if mNats.length == r && mNats.all (· < q) then do
      let s := addScaledNat q r 0 mNats αNats
      let b := addScaledNat q r 0 mNats βNats
      let raw ← List.take (psReplyLimit P c₀ d₀ d) <$> ProbOracleComp.query ((), encNat s)
      match bitsPairDecoder.decode raw with
      | none => return ([], ())
      | some (hWord, s2Word) =>
        let masked := P.G₀.add (d, s2Word, P.G₀.smul (d, b, hWord))
        return (encProd encBits encBits (hWord, masked), ())
    else return ([], ())

/-- Explicit uniform strict-PPT reduction adversary from an `r`-block adaptive word forger to
`PSAssumptionHard`. -/
@[expose] noncomputable def psToAssumptionAdversary (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) : PSAdversary P := fun n input => do
  let (d, xWord, yWord) := input
  let αs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp n d))
  let βs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp n d))
  let αNats := List.ofFn fun i => αs i % P.G₀.order d
  let βNats := List.ofFn fun i => βs i % P.G₀.order d
  let pkWord := encProd encBits (encList encBits)
    (xWord, mkMaskedYWords P d yWord r (fun i => αs i) (fun i => βs i))
  let ((mStarWord, sigStarWord), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (psReductionHandler P c₀ d₀ d r αNats βNats))
    (adversary n pkWord)).run ()
  let q := P.G₀.order d
  match natListDecoder.decode mStarWord, bitsPairDecoder.decode sigStarWord with
  | some mNats, some (s1Word, s2Word) =>
    let sStar := addScaledNat q r 0 mNats αNats
    let bStar := addScaledNat q r 0 mNats βNats
    let s2Out := P.G₀.add (d, s2Word, P.G₀.smul (d, (q - bStar % q) % q, s1Word))
    return (encNat sStar, encProd encBits encBits (s1Word, s2Out))
  | _, _ => return ([], [])

private theorem psReplyLimit_bound {P : PairingGroupFamily} {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (h s₂ : P.G₀.Carrier d) :
    (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂)).length ≤
      psReplyLimit P c₀ d₀ d := by
  have h1 := hbound d h
  have h2 := hbound d s₂
  unfold psReplyLimit
  enc_len

private structure PSRedEnv (P : PairingGroupFamily) (r : ℕ) where
  n : ℕ
  d : P.G₀.Desc
  xWord : List Bool
  yWord : List Bool
  αs : Fin r → ℕ
  βs : Fin r → ℕ

private enc_structure encPSRedEnv (P : PairingGroupFamily) (r : ℕ) : PSRedEnv P r where
  n : encUnary,
  d : (P.G₀.encDesc),
  xWord : encBits,
  yWord : encBits,
  αs : (encFinFn r encNat),
  βs : (encFinFn r encNat)

private structure PSHandlerPostIn (P : PairingGroupFamily) (r : ℕ) where
  env : PSRedEnv P r
  req : List Bool
  raw : List Bool

private enc_structure encPSHandlerPostIn (P : PairingGroupFamily) (r : ℕ) :
    PSHandlerPostIn P r where
  env : (encPSRedEnv P r),
  req : encBits,
  raw : encBits

private def psHandlerPost (P : PairingGroupFamily) (r : ℕ) (z : PSHandlerPostIn P r) :
    List Bool :=
  match natListDecoder.decode z.req, bitsPairDecoder.decode z.raw with
  | some mNats, some (hWord, s2Word) =>
    let q := P.G₀.order z.env.d
    if mNats.length == r && mNats.all (· < q) then
      let b := addScaledNat q r 0 mNats (List.ofFn z.env.βs)
      encProd encBits encBits (hWord, P.G₀.add (z.env.d, s2Word, P.G₀.smul (z.env.d, b, hWord)))
    else []
  | _, _ => []

private theorem computableInPolyTime_psHandlerPost_out (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun z : PSHandlerPostIn P r =>
        let q := P.G₀.order z.env.d
        let mNats := (natListDecoder.decode z.req).getD []
        let rawPair := (bitsPairDecoder.decode z.raw).getD ([], [])
        let b := addScaledNat q r 0 mNats (List.ofFn z.env.βs)
        encProd encBits encBits (rawPair.1, P.G₀.add (z.env.d, rawPair.2,
          P.G₀.smul (z.env.d, b, rawPair.1))))
      (encPSHandlerPostIn P r) encBits := by
  let E := encPSHandlerPostIn P r
  have hd : ComputableInPolyTime (fun z : PSHandlerPostIn P r => z.env.d) E P.G₀.encDesc := by
    fun_prop
  have hq : ComputableInPolyTime (fun z : PSHandlerPostIn P r => P.G₀.order z.env.d) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hβFin : ComputableInPolyTime (fun z : PSHandlerPostIn P r => z.env.βs) E
      (encFinFn r encNat) := by fun_prop
  have hβ : ComputableInPolyTime (fun z : PSHandlerPostIn P r => List.ofFn z.env.βs) E
      (encList encNat) := hβFin.of_enc_eq fun _ => rfl
  have hmDec : ComputableInPolyTime (fun z : PSHandlerPostIn P r => natListDecoder.decode z.req)
      E (encSilentOption (encList encNat)) :=
    natListDecoder.computable.comp (by fun_prop : ComputableInPolyTime (fun z => z.req) E encBits)
  have hrawDec : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r => bitsPairDecoder.decode z.raw)
      E (encSilentOption (encProd encBits encBits)) :=
    bitsPairDecoder.computable.comp (by fun_prop : ComputableInPolyTime (fun z => z.raw) E encBits)
  have hmVal := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hrawVal :=
    hrawDec.optionGetDWithInput (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool)))
  have hb := computableInPolyTime_addScaledNat r hq (ComputableInPolyTime.const 0) hmVal hβ
  have hhWord : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r => ((bitsPairDecoder.decode z.raw).getD ([], [])).1) E
      encBits := hrawVal.fst'
  have hs2Word : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r => ((bitsPairDecoder.decode z.raw).getD ([], [])).2) E
      encBits := hrawVal.snd'
  have hsmul : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r =>
        P.G₀.smul (z.env.d, addScaledNat (P.G₀.order z.env.d) r 0
          ((natListDecoder.decode z.req).getD []) (List.ofFn z.env.βs),
          ((bitsPairDecoder.decode z.raw).getD ([], [])).1)) E encBits :=
    (P.G₀.computableInPolyTime_smul.comp (hd.prod (hb.prod hhWord))).of_enc_eq fun _ => rfl
  have hadd : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r =>
        P.G₀.add (z.env.d, ((bitsPairDecoder.decode z.raw).getD ([], [])).2,
          P.G₀.smul (z.env.d, addScaledNat (P.G₀.order z.env.d) r 0
            ((natListDecoder.decode z.req).getD []) (List.ofFn z.env.βs),
            ((bitsPairDecoder.decode z.raw).getD ([], [])).1))) E encBits :=
    (P.G₀.computableInPolyTime_add.comp (hd.prod (hs2Word.prod hsmul))).of_enc_eq fun _ => rfl
  exact (hhWord.prod hadd).encoding_comp

private theorem computableInPolyTime_psHandlerPost (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (psHandlerPost P r) (encPSHandlerPostIn P r) encBits := by
  let E := encPSHandlerPostIn P r
  have hd : ComputableInPolyTime (fun z : PSHandlerPostIn P r => z.env.d) E P.G₀.encDesc := by
    fun_prop
  have hq : ComputableInPolyTime (fun z : PSHandlerPostIn P r => P.G₀.order z.env.d) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hmDec : ComputableInPolyTime (fun z : PSHandlerPostIn P r => natListDecoder.decode z.req)
      E (encSilentOption (encList encNat)) :=
    natListDecoder.computable.comp (by fun_prop : ComputableInPolyTime (fun z => z.req) E encBits)
  have hrawDec : ComputableInPolyTime
      (fun z : PSHandlerPostIn P r => bitsPairDecoder.decode z.raw)
      E (encSilentOption (encProd encBits encBits)) :=
    bitsPairDecoder.computable.comp (by fun_prop : ComputableInPolyTime (fun z => z.raw) E encBits)
  have hmVal := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hlen := (ComputableInPolyTime.length_list' hmVal).beq (ComputableInPolyTime.const r)
  have hlt : ComputableInPolyTime
      (fun p : PSHandlerPostIn P r × ℕ => decide (p.2 < P.G₀.order p.1.env.d))
      (encProd E encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hq.comp (ComputableInPolyTime.fst _ _))
  have hall := ComputableInPolyTime.allWith hlt (ComputableInPolyTime.id') hmVal
  have hcond := (hmDec.optionIsSome.bool_and' hrawDec.optionIsSome).bool_and'
    (hlen.bool_and' hall)
  refine (ComputableInPolyTime.ite hcond (computableInPolyTime_psHandlerPost_out P r)
    (ComputableInPolyTime.const [])).of_enc_eq fun z => ?_
  dsimp only [psHandlerPost]
  cases natListDecoder.decode z.req <;> cases bitsPairDecoder.decode z.raw <;> simp

private theorem computableInPolyTime_psHandlerCond (P : PairingGroupFamily) (r : ℕ) :
    let E := encHandlerCall (encPSRedEnv P r) encUnit encUnit
    ComputableInPolyTime (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
      (natListDecoder.decode x.2.1.2).isSome &&
        (((natListDecoder.decode x.2.1.2).getD []).length == r &&
          ((natListDecoder.decode x.2.1.2).getD []).all (· < P.G₀.order x.1.d))) E encBool := by
  intro E
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hd : ComputableInPolyTime (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => x.1.d) E
      P.G₀.encDesc := by fun_prop
  have hq : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => P.G₀.order x.1.d) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hmDec : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => natListDecoder.decode x.2.1.2) E
      (encSilentOption (encList encNat)) :=
    natListDecoder.computable.comp hid.snd'.fst'.snd'
  have hmVal := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hlen := (ComputableInPolyTime.length_list' hmVal).beq (ComputableInPolyTime.const r)
  have hlt : ComputableInPolyTime
      (fun p : (PSRedEnv P r × (Unit × List Bool) × Unit) × ℕ => decide (p.2 < P.G₀.order p.1.1.d))
      (encProd E encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hq.comp (ComputableInPolyTime.fst _ _))
  exact hmDec.optionIsSome.bool_and'
    (hlen.bool_and' (ComputableInPolyTime.allWith hlt (ComputableInPolyTime.id') hmVal))

private theorem computableInPolyTime_psHandlerWrap (P : PairingGroupFamily) (r : ℕ) :
    let E := encHandlerCall (encPSRedEnv P r) encUnit encUnit
    ComputableInPolyTime
      (fun pair : (PSRedEnv P r × (Unit × List Bool) × Unit) × List Bool =>
        (psHandlerPost P r ⟨pair.1.1, pair.1.2.1.2, pair.2⟩, ()))
      (encProd E encBits) (encProd encBits encUnit) := by
  intro E
  have hid := ComputableInPolyTime.id' (encIn := E)
  have henv : ComputableInPolyTime (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => x.1) E
      (encPSRedEnv P r) := hid.fst'
  have hreqWord : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => x.2.1.2) E encBits :=
    hid.snd'.fst'.snd'
  have hin := encPSHandlerPostIn_mk_polyTime P r (henv.comp (ComputableInPolyTime.fst _ _))
    (hreqWord.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
  exact ((computableInPolyTime_psHandlerPost P r).comp hin).prod (ComputableInPolyTime.const ())

private theorem isOraclePPTOn_psReductionHandler (P : PairingGroupFamily) (c₀ d₀ r : ℕ) :
    IsOraclePPTOn (encHandlerCall (encPSRedEnv P r) encUnit encUnit) (encProd encBits encUnit)
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
        psReductionHandler P c₀ d₀ x.1.d r (List.ofFn x.1.αs) (List.ofFn x.1.βs) x.2.1 x.2.2) := by
  let E := encHandlerCall (encPSRedEnv P r) encUnit encUnit
  have hid := ComputableInPolyTime.id' (encIn := E)
  have hd : ComputableInPolyTime (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => x.1.d) E
      P.G₀.encDesc := by fun_prop
  have hq : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => P.G₀.order x.1.d) E encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hα : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit => List.ofFn x.1.αs) E
      (encList encNat) :=
    (by fun_prop : ComputableInPolyTime (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
      x.1.αs) E (encFinFn r encNat)).of_enc_eq fun _ => rfl
  have hmVal := (natListDecoder.computable.comp hid.snd'.fst'.snd').optionGetDWithInput
    (ComputableInPolyTime.const ([] : List ℕ))
  have hs := computableInPolyTime_addScaledNat r hq (ComputableInPolyTime.const 0) hmVal hα
  have hquery : IsOraclePPTOn E encBits
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
        List.take (psReplyLimit P c₀ d₀ x.1.d) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encNat (addScaledNat (P.G₀.order x.1.d) r 0
              ((natListDecoder.decode x.2.1.2).getD []) (List.ofFn x.1.αs)))) :=
    IsOraclePPTOn.query_take () hs.encoding_comp (computableInPolyTime_psReplyLimit P hd)
  have hbranch := hquery.map_with
    (f := fun inp raw => (psHandlerPost P r ⟨inp.1, inp.2.1.2, raw⟩, ()))
    (computableInPolyTime_psHandlerWrap P r)
  have hite := IsOraclePPTOn.cond (computableInPolyTime_psHandlerCond P r) hbranch
    ((ComputableInPolyTime.const (([] : List Bool), ())).isOraclePPTOn)
  refine hite.congr fun x => ?_
  dsimp only [psReductionHandler]
  cases hm : natListDecoder.decode x.2.1.2 with
  | none => simp
  | some mNats =>
    by_cases hc : (mNats.length == r && mNats.all (· < P.G₀.order x.1.d)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, Bool.true_and, Option.getD_some]
      have hprog :
          ((fun raw => (psHandlerPost P r ⟨x.1, x.2.1.2, raw⟩, ())) <$>
            (List.take (psReplyLimit P c₀ d₀ x.1.d) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), encNat (addScaledNat (P.G₀.order x.1.d) r 0 mNats (List.ofFn x.1.αs))))) =
          (do
            let raw ← List.take (psReplyLimit P c₀ d₀ x.1.d) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), encNat (addScaledNat (P.G₀.order x.1.d) r 0 mNats (List.ofFn x.1.αs)))
            match bitsPairDecoder.decode raw with
            | none => pure ([], ())
            | some (hWord, s2Word) =>
              let masked := P.G₀.add (x.1.d, s2Word,
                P.G₀.smul (x.1.d, addScaledNat (P.G₀.order x.1.d) r 0 mNats
                  (List.ofFn x.1.βs), hWord))
              pure (encProd encBits encBits (hWord, masked), ())) := by
        rw [map_eq_pure_bind]
        congr 1; funext raw
        dsimp only [psHandlerPost]
        rw [hm]
        cases bitsPairDecoder.decode raw with
        | none => rfl
        | some p => simp [hc]
      intro State oracle s
      rw [hprog]
    · simp [hc]

private def psHandlerBound (P : PairingGroupFamily) (c₀ d₀ r ct dt : ℕ) (env : PSRedEnv P r)
    (req : List Bool) : ℕ :=
  ct * (2 * (encPSRedEnv P r env).length + 2 * req.length + psReplyLimit P c₀ d₀ env.d + 10) ^
    dt + 1

private theorem computableInPolyTime_psHandlerBound (P : PairingGroupFamily)
    (c₀ d₀ r ct dt : ℕ) :
    ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool => psHandlerBound P c₀ d₀ r ct dt p.1 p.2)
      (encProd (encPSRedEnv P r) encBits) encUnary := by
  let E := encProd (encPSRedEnv P r) encBits
  have hd : ComputableInPolyTime (fun p : PSRedEnv P r × List Bool => p.1.d) E P.G₀.encDesc := by
    fun_prop
  have henv : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool => (encPSRedEnv P r p.1).length) E encUnary :=
    (ComputableInPolyTime.encoding_length (encPSRedEnv P r)).comp (ComputableInPolyTime.fst _ _)
  have hreq : ComputableInPolyTime (fun p : PSRedEnv P r × List Bool => p.2.length) E encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (ComputableInPolyTime.snd _ _)
  have hlim := computableInPolyTime_psReplyLimit P (c₀ := c₀) (d₀ := d₀) hd
  have h2env : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool => 2 * (encPSRedEnv P r p.1).length) E encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod henv)
  have h2req : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool => 2 * p.2.length) E encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hreq)
  have hs1 : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool => 2 * (encPSRedEnv P r p.1).length + 2 * p.2.length)
      E encUnary :=
    ComputableInPolyTime.unary_add.comp (h2env.prod h2req)
  have hs2 : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool =>
        2 * (encPSRedEnv P r p.1).length + 2 * p.2.length + psReplyLimit P c₀ d₀ p.1.d)
      E encUnary :=
    ComputableInPolyTime.unary_add.comp (hs1.prod hlim)
  have hs3 : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool =>
        2 * (encPSRedEnv P r p.1).length + 2 * p.2.length + psReplyLimit P c₀ d₀ p.1.d + 10)
      E encUnary :=
    ComputableInPolyTime.unary_add.comp (hs2.prod (ComputableInPolyTime.const 10))
  have hpow : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool =>
        (2 * (encPSRedEnv P r p.1).length + 2 * p.2.length + psReplyLimit P c₀ d₀ p.1.d + 10) ^ dt)
      E encUnary :=
    (ComputableInPolyTime.unary_pow dt).comp hs3
  have hmul : ComputableInPolyTime
      (fun p : PSRedEnv P r × List Bool =>
        ct * (2 * (encPSRedEnv P r p.1).length + 2 * p.2.length +
          psReplyLimit P c₀ d₀ p.1.d + 10) ^ dt) E encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const ct).prod hpow)
  exact (ComputableInPolyTime.unary_add.comp (hmul.prod (ComputableInPolyTime.const 1))).of_enc_eq
    fun _ => rfl

private theorem psReductionHandler_preserve (P : PairingGroupFamily) (c₀ d₀ r : ℕ) :
    ∃ resources : PSRedEnv P r → List Bool → ℕ,
      ComputableInPolyTime (fun pair : PSRedEnv P r × List Bool => resources pair.1 pair.2)
        (encProd (encPSRedEnv P r) encBits) encUnary ∧
      ∀ (env : PSRedEnv P r) (req : Unit × List Bool) (s : Unit) res,
        res ∈ OracleComp.support
          (psReductionHandler P c₀ d₀ env.d r (List.ofFn env.αs) (List.ofFn env.βs) req s) →
          res.1.length ≤ resources env req.2 ∧
            (encUnit res.2).length ≤ (encUnit s).length + resources env req.2 := by
  obtain ⟨t, s, ht, -, hreal⟩ := computableInPolyTime_psHandlerPost P r
  obtain ⟨ct, dt, htd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨psHandlerBound P c₀ d₀ r ct dt, computableInPolyTime_psHandlerBound P c₀ d₀ r ct dt,
    fun env req s res hres => ?_⟩
  dsimp only [psReductionHandler] at hres
  have hunit : (encUnit res.2).length ≤ (encUnit s).length +
      psHandlerBound P c₀ d₀ r ct dt env req.2 := by simp
  cases hm : natListDecoder.decode req.2 with
  | none =>
    simp only [hm] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨Nat.zero_le _, hunit⟩
  | some mNats =>
    rw [hm] at hres
    by_cases hc : (mNats.length == r && mNats.all (· < P.G₀.order env.d)) = true
    · simp only [hc, ↓reduceIte] at hres
      obtain ⟨w, -, hpost⟩ := Set.mem_iUnion₂.mp hres
      let raw := List.take (psReplyLimit P c₀ d₀ env.d) w
      have hraw_len : raw.length ≤ psReplyLimit P c₀ d₀ env.d := by
        dsimp only [raw]; exact List.length_take_le _ _
      have hres1 : res.1.length ≤ (psHandlerPost P r ⟨env, req.2, raw⟩).length := by
        dsimp only [psHandlerPost]
        change res ∈ OracleComp.support
          (match bitsPairDecoder.decode raw with
            | none => pure ([], ())
            | some (hWord, s2Word) =>
              pure (encProd encBits encBits (hWord, P.G₀.add (env.d, s2Word,
                P.G₀.smul (env.d, addScaledNat (P.G₀.order env.d) r 0 mNats
                  (List.ofFn env.βs), hWord))), ())) at hpost
        rw [hm]
        cases hraw : bitsPairDecoder.decode raw with
        | none =>
          simp only [hraw] at hpost
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpost
          simp
        | some p =>
          simp only [hraw] at hpost
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpost
          simp [hc]
      have hlen1 := hreal.length_le ⟨env, req.2, raw⟩
      have hlen2 := htd (encPSHandlerPostIn P r ⟨env, req.2, raw⟩).length
      have hlen3 : (encPSHandlerPostIn P r ⟨env, req.2, raw⟩).length + 1 ≤
          2 * (encPSRedEnv P r env).length + 2 * req.2.length +
            psReplyLimit P c₀ d₀ env.d + 10 := by
        enc_len [encPSHandlerPostIn_apply]
      have hpow := Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen3 dt)
      have hres_le : res.1.length ≤ psHandlerBound P c₀ d₀ r ct dt env req.2 := by
        unfold psHandlerBound
        have : (encBits (psHandlerPost P r ⟨env, req.2, raw⟩)).length =
            (psHandlerPost P r ⟨env, req.2, raw⟩).length := rfl
        omega
      exact ⟨hres_le, hunit⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨Nat.zero_le _, hunit⟩

private theorem mkMaskedYWords_mod (P : PairingGroupFamily) (d : P.G₀.Desc) (YWord : List Bool) :
    ∀ k : ℕ, ∀ αs βs : Fin k → ℕ,
      mkMaskedYWords P d YWord k (fun i => αs i % P.G₀.order d) (fun i => βs i % P.G₀.order d) =
        mkMaskedYWords P d YWord k αs βs
  | 0, _, _ => rfl
  | k + 1, αs, βs => by
    simp only [mkMaskedYWords, Nat.mod_mod]
    congr 1
    exact mkMaskedYWords_mod P d YWord k _ _

private theorem isPPT_psRunBody (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (encPSRedEnv P r) (encProd (encProd encBits encBits) encUnit)
      (fun env : PSRedEnv P r =>
        let pkWord := encProd encBits (encList encBits)
          (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (psReductionHandler P c₀ d₀ env.d r (List.ofFn env.αs) (List.ofFn env.βs)))
          (adversary env.n pkWord)).run ()) := by
  obtain ⟨resources, hresPoly, hpres⟩ := psReductionHandler_preserve P c₀ d₀ r
  have hn : ComputableInPolyTime (fun env : PSRedEnv P r => env.n) (encPSRedEnv P r) encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun env : PSRedEnv P r => env.d) (encPSRedEnv P r)
      P.G₀.encDesc := by fun_prop
  have hx : ComputableInPolyTime (fun env : PSRedEnv P r => env.xWord) (encPSRedEnv P r)
      encBits := by fun_prop
  have hy : ComputableInPolyTime (fun env : PSRedEnv P r => env.yWord) (encPSRedEnv P r)
      encBits := by fun_prop
  have hα : ComputableInPolyTime (fun env : PSRedEnv P r => env.αs) (encPSRedEnv P r)
      (encFinFn r encNat) := by fun_prop
  have hβ : ComputableInPolyTime (fun env : PSRedEnv P r => env.βs) (encPSRedEnv P r)
      (encFinFn r encNat) := by fun_prop
  have hmasked := computableInPolyTime_mkMaskedYWords P r hd hy hα hβ
  have hpk : ComputableInPolyTime
      (fun env : PSRedEnv P r =>
        encProd encBits (encList encBits)
          (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs))
      (encPSRedEnv P r) encBits := (hx.prod hmasked).encoding_comp
  exact IsOraclePPT.run_interpret_preprocess_open
    (External := Unit) (Caller := PSRedEnv P r) (State := Unit)
    hadv (hn.prod hpk) (isOraclePPTOn_psReductionHandler P c₀ d₀ r)
    (ComputableInPolyTime.const ()) (fun _ _ => True) (fun _ => trivial) hresPoly
    fun env req st _ res hres => ⟨trivial, hpres env req st res hres⟩

private structure PSPostIn (P : PairingGroupFamily) (r : ℕ) where
  env : PSRedEnv P r
  mStar : List Bool
  sigStar : List Bool

private enc_structure encPSPostIn (P : PairingGroupFamily) (r : ℕ) : PSPostIn P r where
  env : (encPSRedEnv P r),
  mStar : encBits,
  sigStar : encBits

private def psAdversaryPost (P : PairingGroupFamily) (r : ℕ) (z : PSPostIn P r) :
    List Bool × List Bool :=
  let q := P.G₀.order z.env.d
  match natListDecoder.decode z.mStar, bitsPairDecoder.decode z.sigStar with
  | some mNats, some (s1Word, s2Word) =>
    let sStar := addScaledNat q r 0 mNats (List.ofFn z.env.αs)
    let bStar := addScaledNat q r 0 mNats (List.ofFn z.env.βs)
    let s2Out := P.G₀.add (z.env.d, s2Word, P.G₀.smul (z.env.d, (q - bStar % q) % q, s1Word))
    (encNat sStar, encProd encBits encBits (s1Word, s2Out))
  | _, _ => ([], [])

private theorem computableInPolyTime_psAdversaryPost_out (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun z : PSPostIn P r =>
        let q := P.G₀.order z.env.d
        let mNats := (natListDecoder.decode z.mStar).getD []
        let sigPair := (bitsPairDecoder.decode z.sigStar).getD ([], [])
        let sStar := addScaledNat q r 0 mNats (List.ofFn z.env.αs)
        let bStar := addScaledNat q r 0 mNats (List.ofFn z.env.βs)
        let s2Out := P.G₀.add (z.env.d, sigPair.2,
          P.G₀.smul (z.env.d, (q - bStar % q) % q, sigPair.1))
        (encNat sStar, encProd encBits encBits (sigPair.1, s2Out)))
      (encPSPostIn P r) (encProd encBits encBits) := by
  let E := encPSPostIn P r
  have hd : ComputableInPolyTime (fun z : PSPostIn P r => z.env.d) E P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hα : ComputableInPolyTime (fun z : PSPostIn P r => List.ofFn z.env.αs) E (encList encNat) :=
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.env.αs) E
      (encFinFn r encNat)).of_enc_eq fun _ => rfl
  have hβ : ComputableInPolyTime (fun z : PSPostIn P r => List.ofFn z.env.βs) E (encList encNat) :=
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.env.βs) E
      (encFinFn r encNat)).of_enc_eq fun _ => rfl
  have hmDec := natListDecoder.computable.comp
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.mStar) E encBits)
  have hsigDec := bitsPairDecoder.computable.comp
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.sigStar) E encBits)
  have hmVal := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hsigVal :=
    hsigDec.optionGetDWithInput (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool)))
  have hs := computableInPolyTime_addScaledNat r hq (ComputableInPolyTime.const 0) hmVal hα
  have hb := computableInPolyTime_addScaledNat r hq (ComputableInPolyTime.const 0) hmVal hβ
  have hneg := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hb hq)) hq
  have hs1 := hsigVal.fst'
  have hs2 := hsigVal.snd'
  have hsmul : ComputableInPolyTime
      (fun z : PSPostIn P r =>
        P.G₀.smul (z.env.d, (P.G₀.order z.env.d - addScaledNat (P.G₀.order z.env.d) r 0
          ((natListDecoder.decode z.mStar).getD []) (List.ofFn z.env.βs) % P.G₀.order z.env.d) %
          P.G₀.order z.env.d, ((bitsPairDecoder.decode z.sigStar).getD ([], [])).1)) E encBits :=
    (P.G₀.computableInPolyTime_smul.comp (hd.prod (hneg.prod hs1))).of_enc_eq fun _ => rfl
  have hadd : ComputableInPolyTime
      (fun z : PSPostIn P r =>
        P.G₀.add (z.env.d, ((bitsPairDecoder.decode z.sigStar).getD ([], [])).2,
          P.G₀.smul (z.env.d, (P.G₀.order z.env.d - addScaledNat (P.G₀.order z.env.d) r 0
            ((natListDecoder.decode z.mStar).getD []) (List.ofFn z.env.βs) % P.G₀.order z.env.d) %
            P.G₀.order z.env.d, ((bitsPairDecoder.decode z.sigStar).getD ([], [])).1))) E encBits :=
    (P.G₀.computableInPolyTime_add.comp (hd.prod (hs2.prod hsmul))).of_enc_eq fun _ => rfl
  exact hs.encoding_comp.prod (hs1.prod hadd).encoding_comp

private theorem computableInPolyTime_psAdversaryPost (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (psAdversaryPost P r) (encPSPostIn P r) (encProd encBits encBits) := by
  let E := encPSPostIn P r
  have hmDec := natListDecoder.computable.comp
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.mStar) E encBits)
  have hsigDec := bitsPairDecoder.computable.comp
    (by fun_prop : ComputableInPolyTime (fun z : PSPostIn P r => z.sigStar) E encBits)
  have hcond := hmDec.optionIsSome.bool_and' hsigDec.optionIsSome
  refine (ComputableInPolyTime.ite hcond (computableInPolyTime_psAdversaryPost_out P r)
    (ComputableInPolyTime.const ([], []))).of_enc_eq fun z => ?_
  dsimp only [psAdversaryPost, Function.comp_def]
  rcases Option.eq_none_or_eq_some (natListDecoder.decode z.mStar) with hm | ⟨mNats, hm⟩ <;>
    rcases Option.eq_none_or_eq_some (bitsPairDecoder.decode z.sigStar) with
      hs | ⟨⟨s1, s2⟩, hs⟩ <;>
    simp [hm, hs]

private theorem computableInPolyTime_psMakeEnv (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        (⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          fun i => p.1.2 i % P.G₀.order p.1.1.2.1,
          fun i => p.2 i % P.G₀.order p.1.1.2.1⟩ : PSRedEnv P r))
      (encProd (encProd (encPSInput P) (encFinFn r encNat)) (encFinFn r encNat))
      (encPSRedEnv P r) := by
  let EEnv := encProd (encProd (encPSInput P) (encFinFn r encNat)) (encFinFn r encNat)
  have hid := ComputableInPolyTime.id' (encIn := EEnv)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) => p.1.1.1)
      EEnv encUnary := hid.fst'.fst'.fst'
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        p.1.1.2.1) EEnv P.G₀.encDesc := hid.fst'.fst'.snd'.fst'
  have hx : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        p.1.1.2.2.1) EEnv encBits := hid.fst'.fst'.snd'.snd'.fst'
  have hy : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        p.1.1.2.2.2) EEnv encBits := hid.fst'.fst'.snd'.snd'.snd'
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hmodStep : ComputableInPolyTime
      (fun p : (((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ)) × ℕ =>
        p.2 % P.G₀.order p.1.1.1.2.1) (encProd EEnv encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _)
      (hq.comp (ComputableInPolyTime.fst _ _))
  have hαList : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        List.ofFn p.1.2) EEnv (encList encNat) :=
    hid.fst'.snd'.of_enc_eq fun _ => rfl
  have hβList : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        List.ofFn p.2) EEnv (encList encNat) :=
    hid.snd'.of_enc_eq fun _ => rfl
  have hαMod : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        fun i : Fin r => p.1.2 i % P.G₀.order p.1.1.2.1) EEnv (encFinFn r encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun p u => u % P.G₀.order p.1.1.2.1) hαList
      hmodStep).of_enc_eq fun p => by simp only [List.map_ofFn]; rfl
  have hβMod : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        fun i : Fin r => p.2 i % P.G₀.order p.1.1.2.1) EEnv (encFinFn r encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun p u => u % P.G₀.order p.1.1.2.1) hβList
      hmodStep).of_enc_eq fun p => by simp only [List.map_ofFn]; rfl
  exact encPSRedEnv_mk_polyTime P r hn hd hx hy hαMod hβMod

private noncomputable def psRedBody (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (env : PSRedEnv P r) :
    WordOracleComp Unit ((List Bool × List Bool) × Unit) :=
  let pkWord := encProd encBits (encList encBits)
    (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (psReductionHandler P c₀ d₀ env.d r (List.ofFn env.αs) (List.ofFn env.βs)))
    (adversary env.n pkWord)).run ()

private noncomputable def psRedStep2 (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (inp : ℕ × P.G₀.Desc × List Bool × List Bool) (αs : Fin r → ℕ) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let βs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp inp.1 inp.2.1))
  let env : PSRedEnv P r :=
    ⟨inp.1, inp.2.1, inp.2.2.1, inp.2.2.2,
      fun i => αs i % P.G₀.order inp.2.1, fun i => βs i % P.G₀.order inp.2.1⟩
  let out ← psRedBody P c₀ d₀ r adversary env
  return psAdversaryPost P r ⟨env, out.1.1, out.1.2⟩

/-- Direct uniform strict oracle-PPT certificate for `psToAssumptionAdversary`. -/
private theorem computableInPolyTime_psAdversaryPostEnv (P : PairingGroupFamily) (r : ℕ) :
    let EEnv := encProd (encProd (encPSInput P) (encFinFn r encNat)) (encFinFn r encNat)
    let EPost := encProd EEnv (encProd (encProd encBits encBits) encUnit)
    ComputableInPolyTime
      (fun pair : (((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ)) ×
          ((List Bool × List Bool) × Unit) =>
        psAdversaryPost P r ⟨⟨pair.1.1.1.1, pair.1.1.1.2.1, pair.1.1.1.2.2.1, pair.1.1.1.2.2.2,
          fun i => pair.1.1.2 i % P.G₀.order pair.1.1.1.2.1,
          fun i => pair.1.2 i % P.G₀.order pair.1.1.1.2.1⟩, pair.2.1.1, pair.2.1.2⟩)
      EPost (encProd encBits encBits) := by
  intro EEnv EPost
  have h1 := (computableInPolyTime_psMakeEnv P r).comp (ComputableInPolyTime.fst _ _ :
    ComputableInPolyTime (fun p => p.1) EPost EEnv)
  have hmStar := (ComputableInPolyTime.id' (encIn := EPost)).snd'.fst'.fst'
  have hsigStar := (ComputableInPolyTime.id' (encIn := EPost)).snd'.fst'.snd'
  exact (computableInPolyTime_psAdversaryPost P r).comp
    (encPSPostIn_mk_polyTime P r h1 hmStar hsigStar)

theorem isPPT_psToAssumptionAdversary (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    PSAdversary.IsPPT P (psToAssumptionAdversary P c₀ d₀ r adversary) := by
  let E0 := encPSInput P
  have hn0 := (ComputableInPolyTime.id' (encIn := E0)).fst'
  have hd0 := (ComputableInPolyTime.id' (encIn := E0)).snd'.fst'
  have hsamp1 : IsPPTOn E0 (encFinFn r encNat)
      (fun inp => OracleComp.replicateFin r (P.G₀.sampleExp inp.1 inp.2.1)) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp hn0 hd0) r
  let E1 := encProd E0 (encFinFn r encNat)
  have hn1 := hn0.comp (ComputableInPolyTime.fst _ _ : ComputableInPolyTime (fun p => p.1) E1 E0)
  have hd1 := hd0.comp (ComputableInPolyTime.fst _ _ : ComputableInPolyTime (fun p => p.1) E1 E0)
  have hsamp2 : IsPPTOn E1 (encFinFn r encNat)
      (fun p => OracleComp.replicateFin r (P.G₀.sampleExp p.1.1 p.1.2.1)) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp hn1 hd1) r
  let EEnv := encProd E1 (encFinFn r encNat)
  have hmakeEnv := computableInPolyTime_psMakeEnv P r
  have hrun : IsOraclePPTOn EEnv (encProd (encProd encBits encBits) encUnit)
      (fun p => psRedBody P c₀ d₀ r adversary ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
        fun i => p.1.2 i % P.G₀.order p.1.1.2.1,
        fun i => p.2 i % P.G₀.order p.1.1.2.1⟩) :=
    (isPPT_psRunBody P c₀ d₀ r adversary hadv).preprocess hmakeEnv
  have hpost := computableInPolyTime_psAdversaryPostEnv P r
  have hmapped : IsOraclePPTOn EEnv (encProd encBits encBits)
      (fun p => do
        let out ← psRedBody P c₀ d₀ r adversary ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          fun i => p.1.2 i % P.G₀.order p.1.1.2.1, fun i => p.2 i % P.G₀.order p.1.1.2.1⟩
        return psAdversaryPost P r ⟨⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          fun i => p.1.2 i % P.G₀.order p.1.1.2.1,
          fun i => p.2 i % P.G₀.order p.1.1.2.1⟩, out.1.1, out.1.2⟩) :=
    (hrun.map_with (f := fun p out => psAdversaryPost P r
      ⟨⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
        fun i => p.1.2 i % P.G₀.order p.1.1.2.1,
        fun i => p.2 i % P.G₀.order p.1.1.2.1⟩, out.1.1, out.1.2⟩) hpost).congr fun p => by
      intro State oracle s
      rw [map_eq_pure_bind]
  have hstep2 : IsOraclePPTOn E1 (encProd encBits encBits)
      (fun p => psRedStep2 P c₀ d₀ r adversary p.1 p.2) :=
    (hsamp2.isOraclePPTOn (Operation := Unit)).bind_with hmapped
  have hfull := (hsamp1.isOraclePPTOn (Operation := Unit)).bind_with hstep2
  have hprog : ∀ x : ℕ × P.G₀.Desc × List Bool × List Bool,
      (do
        let αs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp x.1 x.2.1))
        psRedStep2 P c₀ d₀ r adversary x αs) =
      psToAssumptionAdversary P c₀ d₀ r adversary x.1 x.2 := by
    intro x
    dsimp only [psToAssumptionAdversary, psRedStep2, psRedBody]
    congr 1; funext αs; congr 1; funext βs
    simp only [mkMaskedYWords_mod]
    congr 1; funext out
    dsimp only [psAdversaryPost]
    rcases Option.eq_none_or_eq_some (natListDecoder.decode out.1.1) with hm | ⟨mNats, hm⟩ <;>
      rcases Option.eq_none_or_eq_some (bitsPairDecoder.decode out.1.2) with
        hs | ⟨⟨s1, s2⟩, hs⟩ <;>
      simp [hm, hs]
  exact hfull.congr fun x State oracle s => by rw [hprog x]

/-! ### Simulation, idealization, and EUF-CMA reduction proof -/

private theorem length_encList_bits_le (B : ℕ) :
    ∀ ws : List (List Bool), (∀ w ∈ ws, w.length ≤ B) →
      (encList encBits ws).length ≤ ws.length * (2 * B + 2) + 1
  | [], _ => by enc_len
  | w :: ws, h => by
    have hw : w.length ≤ B := h w (List.mem_cons.mpr (Or.inl rfl))
    have ih := length_encList_bits_le B ws fun u hu => h u (List.mem_cons.mpr (Or.inr hu))
    have hexp : (encList encBits (w :: ws)).length =
        2 * w.length + 1 + (encList encBits ws).length := by
      enc_len
    have hmul : (w :: ws).length * (2 * B + 2) + 1 =
        (2 * B + 2) + ws.length * (2 * B + 2) + 1 := by
      simp only [List.length_cons, Nat.succ_mul]
      omega
    rw [hexp, hmul]
    omega

private noncomputable def psPKWord (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  encProd encBits (encList encBits)
    (P.G₁.encode d (x • P.G₁.generator d),
      List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d))

private noncomputable def psSKWord (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  encProd encNat (encList encNat) (x.val, List.ofFn fun i => (y i).val)

private noncomputable def psPKLenBound (P : PairingGroupFamily) (c₁ d₁ r : ℕ) (d : P.G₀.Desc) : ℕ :=
  let B := c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁
  2 * B + 1 + (r * (2 * B + 2) + 1)

private theorem psPKWord_length_le (P : PairingGroupFamily) {c₁ d₁ : ℕ}
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (d : P.G₀.Desc) (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) :
    (psPKWord P d r x y).length ≤ psPKLenBound P c₁ d₁ r d := by
  let B := c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁
  have hx := hbound₁ d (x • P.G₁.generator d)
  have hy := length_encList_bits_le B (List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d))
    fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact hbound₁ d (y i • P.G₁.generator d)
  simp only [List.length_ofFn] at hy
  dsimp only [B] at hy
  unfold psPKWord psPKLenBound
  enc_len

private theorem eval_replicateFin_sampleExp_closeTo (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)))
      ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
        fun v i => (v i : ZMod (P.G₀.order d)))
      (((r : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hunif : Probability.PMF.piFin (fun _ : Fin r => PMF.uniformOfFintype (ZMod (P.G₀.order d))) =
      PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)) := by
    simpa only [ProbComp.eval_uniform] using
      (ProbComp.eval_pi_eq_piFin
        (fun _ : Fin r => ProbComp.uniform (ZMod (P.G₀.order d)))).symm.trans
        ProbComp.eval_pi_uniform
  have hmap : ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
      fun v i => (v i : ZMod (P.G₀.order d))) =
      Probability.PMF.piFin fun _ : Fin r =>
        (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)) := by
    rw [OracleComp.replicateFin_eq_pi,
      ← ProbComp.eval_pi_map (fun _ : Fin r => P.G₀.sampleExp n d)
        (fun _ (u : ℕ) => (u : ZMod (P.G₀.order d))),
      ProbComp.eval_pi_eq_piFin]
    simp only [ProbComp.eval_map]
  rw [← hunif, hmap]
  have hpi := CloseTo.piFin (fun _ : Fin r => P.G₀.closeTo_uniform_sampleExp n d)
  refine hpi.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast r, ← ENNReal.coe_mul, mul_one_div]

private noncomputable def psIdealWordOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (List Bool)) PMF (List Bool) :=
  fun queried =>
    match decodeMsgVector (P.G₀.order d) r request.2 with
    | none => PMF.pure ([], queried)
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s₂ := ((u : ZMod (P.G₀.order d)) * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), request.2 :: queried)

private noncomputable def psIdealVecOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (Fin r → ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    match decodeMsgVector (P.G₀.order d) r request.2 with
    | none => PMF.pure ([], queried)
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s₂ := ((u : ZMod (P.G₀.order d)) * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), m :: queried)

private theorem closeTo_signingOracle_psIdealWordOracle (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (queried : List (List Bool)) :
    CloseTo
      (psIdealWordOracle P.toPairingGroupFamily d r x y req queried)
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
        (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req queried))
      (((1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  have hskDec : skPayloadDecoder.decode (psSKWord P.toPairingGroupFamily d r x y) =
      some (x.val, List.ofFn fun i => (y i).val) :=
    skPayloadDecoder.decode_enc _
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    have his : isMsgVector (P.G₀.order d) r req.2 = false := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]; rfl
    simp only [psIdealWordOracle, hdec, SignatureScheme.signingOracleOn, his, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono (bot_le)
  | some m =>
    have his : isMsgVector (P.G₀.order d) r req.2 = true := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]; rfl
    have hmDec : natListDecoder.decode req.2 = some (List.ofFn fun i => (m i).val) := by
      rw [encodeMsgVector_eq_of_decode_eq_some hdec]
      exact natListDecoder.decode_enc _
    have hall : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := by
      simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
      rintro _ ⟨i, rfl⟩
      exact ZMod.val_lt (m i)
    have hexp : addScaledNat (P.G₀.order d) r (x.val % P.G₀.order d)
        (List.ofFn fun i => (m i).val) (List.ofFn fun i => (y i).val) =
        (x + ∑ i : Fin r, m i * y i).val := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt x), addScaledNat_ofFn]
    have hsign : ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
        (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req queried) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map
          fun u => ((nonzeroModOrOne (P.G₀.order d) u : ℕ) : ZMod (P.G₀.order d))).map
            fun unz =>
              let h := unz • P.G₀.generator d
              let s₂ := (unz * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
              (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), req.2 :: queried) := by
      simp only [SignatureScheme.signingOracleOn, his, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, psVectorSign, hskDec, hmDec, List.length_ofFn, beq_self_eq_true,
        hall, Bool.and_self, hexp, P.G₀.smul_encode, pmf_norm]
      refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d)))
        (funext fun u => congrArg PMF.pure ?_)
      simp only [ZMod.natCast_zmod_val, mul_comm (x + ∑ i, m i * y i), smul_smul]
    rw [hsign]
    have hmap := (closeTo_nonzeroUnit_sampleExp P n d).map fun unz : ZMod (P.G₀.order d) =>
      let h := unz • P.G₀.generator d
      let s₂ := (unz * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
      (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), req.2 :: queried)
    have hL : psIdealWordOracle P.toPairingGroupFamily d r x y req queried =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val).map
          fun unz : ZMod (P.G₀.order d) =>
            let h := unz • P.G₀.generator d
            let s₂ := (unz * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
            (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), req.2 :: queried) := by
      rw [psIdealWordOracle, hdec]
      dsimp only
      simp only [← PMF.bind_pure_comp, pmf_norm]
    rw [hL]
    exact hmap

private theorem runWith_psIdealWordOracle_map_state (P : PairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (prog : WordOracleComp Unit (List Bool × List Bool)) :
    ((ProbOracleComp.runWith (psIdealWordOracle P d r x y) prog []).map
        fun (a, s) => (a, s.filterMap (decodeMsgVector (P.G₀.order d) r))) =
      ProbOracleComp.runWith (psIdealVecOracle P d r x y) prog [] := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  refine OracleComp.run_interpret_map_state _ _ (List.filterMap (decodeMsgVector (P.G₀.order d) r))
    (fun q s => ?_) prog []
  rcases q with k | extQ
  · simp only [StateT.lift, pmf_norm]
  · simp only [psIdealWordOracle, psIdealVecOracle]
    cases hdec : decodeMsgVector (P.G₀.order d) r extQ.2 with
    | none => simp [pmf_norm]
    | some m =>
      simp only [pmf_norm]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ))
        (funext fun u => congrArg PMF.pure ?_)
      rw [List.filterMap_cons_some hdec]

private noncomputable def psVectorEufCmaFixed (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pkWord, skWord) ← psVectorKeyGen P d r n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) skWord))
      (adversary n pkWord)).run []
    let ((msgWord, sigWord), queried) := out
    return isMsgVector (P.G₀.order d) r msgWord && !queried.contains msgWord &&
      psVectorVerify P d r pkWord msgWord sigWord

private noncomputable def psIdealVecGameFixed (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
      (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y)
        (adversary n (psPKWord P.toPairingGroupFamily d r x y)) []).map fun out =>
        match decodeMsgVector (P.G₀.order d) r out.1.1 with
        | none => false
        | some mStar =>
          !out.2.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2

private noncomputable def psKeyGenEufFixed (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
      (ProbOracleComp.runWith (fun req s =>
        ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req s))
        (adversary n (psPKWord P.toPairingGroupFamily d r x y)) []).map fun out =>
        isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
          psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2

private theorem psIdealVecGameFixed_eq_word (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    psIdealVecGameFixed P d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
          (ProbOracleComp.runWith (psIdealWordOracle P.toPairingGroupFamily d r x y)
            (adversary n (psPKWord P.toPairingGroupFamily d r x y)) []).map fun out =>
            isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
              psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  dsimp only [psIdealVecGameFixed]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun x => ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))))
    (funext fun y => ?_)
  rw [← runWith_psIdealWordOracle_map_state, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨⟨mStarWord, sigStarWord⟩, queried⟩ => ?_)
  dsimp only [Function.comp_def]
  cases hdec : decodeMsgVector (P.G₀.order d) r mStarWord with
  | none =>
    have his : isMsgVector (P.G₀.order d) r mStarWord = false := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]; rfl
    simp [his]
  | some mStar =>
    have his : isMsgVector (P.G₀.order d) r mStarWord = true := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]; rfl
    have hmem : queried.contains mStarWord =
        (queried.filterMap (decodeMsgVector (P.G₀.order d) r)).contains mStar := by
      rw [Bool.eq_iff_iff]
      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_filterMap]
      constructor
      · intro h
        exact ⟨mStarWord, h, hdec⟩
      · rintro ⟨w, hw, hwd⟩
        have heq1 := encodeMsgVector_eq_of_decode_eq_some hdec
        have heq2 := encodeMsgVector_eq_of_decode_eq_some hwd
        simpa only [← heq1, heq2] using hw
    dsimp only
    rw [his, ← hmem]
    rfl

private theorem psKeyGenEufFixed_closeTo_real (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) :
    CloseTo (psKeyGenEufFixed P d r adversary n) (psVectorEufCmaFixed P d r adversary n)
      ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hrun_eq : ∀ pk sk, ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) sk))
      (adversary n pk)).run []) =
      ProbOracleComp.runWith (fun req s => ProbComp.eval
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) sk req s))
        (adversary n pk) [] := by
    intro pk sk
    rw [ProbOracleComp.runWith_eq_run_interpret,
      OracleComp.map_run_interpret ProbComp.isMonadHom_eval]
    have hhand : (fun qu state => ProbComp.eval
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
            (psVectorSign P n d r) sk) qu state)) =
        OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req s => ProbComp.eval
            (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
              (psVectorSign P n d r) sk req s)) := by
      funext qu state
      rcases qu with k | extQ
      · simp only [StateT.lift, pmf_norm, ProbComp.eval_unifFin]
        rfl
      · rfl
    rw [hhand]
  have heuf : psVectorEufCmaFixed P d r adversary n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).bind
        fun x => ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
          fun v i => (v i : ZMod (P.G₀.order d))).bind fun y =>
            (ProbOracleComp.runWith (fun req s => ProbComp.eval
              (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
                (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req s))
              (adversary n (psPKWord P.toPairingGroupFamily d r x y)) []).map fun out =>
              isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
                psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y)
                  out.1.1 out.1.2 := by
    simp only [psVectorEufCmaFixed, psVectorKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
    refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun xNat => ?_)
    refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))))
      (funext fun yNats => ?_)
    have hpk_eq : (encProd encBits (encList encBits))
        (P.G₁.encode d ((xNat : ZMod (P.G₀.order d)) • P.G₁.generator d),
          List.ofFn fun i => P.G₁.encode d ((yNats i : ZMod (P.G₀.order d)) • P.G₁.generator d)) =
        psPKWord P.toPairingGroupFamily d r (xNat : ZMod (P.G₀.order d))
          (fun i => (yNats i : ZMod (P.G₀.order d))) := rfl
    have hsk_eq : (encProd encNat (encList encNat))
        (xNat % P.G₀.order d, List.ofFn fun i => yNats i % P.G₀.order d) =
        psSKWord P.toPairingGroupFamily d r (xNat : ZMod (P.G₀.order d))
          (fun i => (yNats i : ZMod (P.G₀.order d))) := by
      simp only [psSKWord, ZMod.val_natCast]
    rw [hpk_eq, hsk_eq, hrun_eq, ← PMF.bind_pure_comp]
    rfl
  rw [heuf]
  dsimp only [psKeyGenEufFixed]
  exact ((P.G₀.closeTo_uniform_sampleExp n d).bind fun x _ =>
    (eval_replicateFin_sampleExp_closeTo P n d r).bind fun y _ => CloseTo.refl _).mono (le_of_eq
    (by rw [add_zero, ← ENNReal.coe_add, Nat.cast_add, Nat.cast_one, add_div, one_div, add_comm]))

private theorem psVectorEufCmaFixed_closeTo_idealVec (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y : Fin r → ZMod (P.G₀.order d),
      (adversary n (psPKWord P.toPairingGroupFamily d r x y)).IsQueryBounded Q) :
    CloseTo (psIdealVecGameFixed P d r adversary n) (psVectorEufCmaFixed P d r adversary n)
      ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0) :
        ℝ≥0∞) := by
  let ε : ℝ≥0∞ := ((Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0)
  have h1 : CloseTo (psIdealVecGameFixed P d r adversary n) (psKeyGenEufFixed P d r adversary n)
      ε := by
    rw [psIdealVecGameFixed_eq_word]
    refine (CloseTo.bind_right (ε := ε) _ fun x _ =>
      CloseTo.bind_right (ε := ε) _ fun y _ => ?_)
    exact ((closeTo_runWith_of_isQueryBounded
        (psIdealWordOracle P.toPairingGroupFamily d r x y)
        (fun req s => ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req s))
        (closeTo_signingOracle_psIdealWordOracle P n d r x y) (hQ x y) []).map _).mono
      (le_of_eq (by simp only [ε, ENNReal.coe_mul, ENNReal.coe_natCast]))
  exact (h1.trans (psKeyGenEufFixed_closeTo_real P n d r adversary)).mono (le_of_eq (by
    simp only [ε, ENNReal.coe_add, add_comm]))

private theorem isQueryBounded_mono {Operation β : Type}
    {prog : WordOracleComp Operation β} {Q₁ Q₂ : ℕ} (hle : Q₁ ≤ Q₂)
    (hQ : prog.IsQueryBounded Q₁) : prog.IsQueryBounded Q₂ := by
  classical
  exact (ProbOracleComp.isCostBounded_iff_transcript_cost_le).mpr
    fun _ oracle _ _ _ _ hmem => by
      simpa using (hQ.length_transcript_le oracle hmem).trans hle

private theorem runWith_list_length_le_of_isQueryBounded {Operation α β : Type}
    (oracle : Operation × List Bool → StateT (List α) PMF (List Bool))
    (hstep : ∀ req s a s', (a, s') ∈ (oracle req s).support → s'.length ≤ s.length + 1)
    {Q : ℕ} {prog : WordOracleComp Operation β} (hQ : prog.IsQueryBounded Q)
    (s : List α) {res : β} {s' : List α}
    (hmem : (res, s') ∈ (ProbOracleComp.runWith oracle prog s).support) :
    s'.length ≤ s.length + Q := by
  classical
  induction hQ generalizing s with
  | pure a Q =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]
    exact Nat.le_add_right _ _
  | liftBind q cont Q _ ih =>
    rcases q with k | extQ
    · simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨r, -, hr⟩
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hr
      simpa using ih r s hr
    · simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨a, s₁⟩, hs₁, hr⟩
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hr
      have hlen1 := hstep extQ s a s₁ hs₁
      have hlen2 := ih a s₁ hr
      simp only [Sum.elim_inr]
      omega

private theorem psIdealVecOracle_length_step (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (s : List (Fin r → ZMod (P.G₀.order d))) (a : List Bool)
    (s' : List (Fin r → ZMod (P.G₀.order d)))
    (hmem : (a, s') ∈ (psIdealVecOracle P d r x y req s).support) :
    s'.length ≤ s.length + 1 := by
  dsimp only [psIdealVecOracle] at hmem
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    simp only [hdec, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]
    exact Nat.le_succ _
  | some m =>
    simp only [hdec, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨u, _, _, rfl⟩
    simp

private theorem psReductionHandler_step_pre (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (α β m : Fin r → ZMod (P.G₀.order d)) {word : List Bool}
    (hdec : decodeMsgVector (P.G₀.order d) r word = some m) :
    natListDecoder.decode word = some (List.ofFn fun i => (m i).val) ∧
    (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true ∧
    scalarModDecoder (P.G₀.order d) (encNat (addScaledNat (P.G₀.order d) r 0
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => (α i).val))) =
      some (∑ i : Fin r, α i * m i) ∧
    addScaledNat (P.G₀.order d) r 0 (List.ofFn fun i => (m i).val)
      (List.ofFn fun i => (β i).val) = (∑ i : Fin r, β i * m i).val := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ⟨by rw [encodeMsgVector_eq_of_decode_eq_some hdec]; exact natListDecoder.decode_enc _, ?_,
    ?_, ?_⟩
  · simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  · rw [← ZMod.val_zero (n := P.G₀.order d), addScaledNat_ofFn, zero_add]
    rw [Finset.sum_congr rfl fun i _ => mul_comm (m i) (α i)]
    exact scalarModDecoder_encNat _
  · rw [← ZMod.val_zero (n := P.G₀.order d), addScaledNat_ofFn, zero_add]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun i _ => mul_comm _ _)

private theorem psReductionHandler_step (P : PairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) (req : Unit × List Bool)
    (s : List (Fin r → ZMod (P.G₀.order d))) :
    let rep := fun qv : List (Fin r → ZMod (P.G₀.order d)) =>
      ((), qv.map fun m => ∑ i : Fin r, α i * m i)
    PMF.map (fun x_1 => (x_1.1, rep x_1.2))
        (psIdealVecOracle P d r x (fun i => α i * y + β i) req s) =
      (fun x_1 => (x_1.1.1, (), x_1.2)) <$>
        ProbOracleComp.runWith (psAssumptionOracle P d x y)
          ((psReductionHandler P c₀ d₀ d r
            (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val) req).run ())
          (rep s).2 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro rep
  dsimp only [psIdealVecOracle, psReductionHandler, StateT.run]
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    have his : isMsgVector (P.G₀.order d) r req.2 = false := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]; rfl
    cases hm : natListDecoder.decode req.2 with
    | none => simp [ProbOracleComp.runWith_pure, ← PMF.bind_pure_comp]
    | some mNats =>
      have hcond : (mNats.length == r && mNats.all (· < P.G₀.order d)) = false := by
        simpa only [isMsgVector, hm] using his
      simp [hcond, ProbOracleComp.runWith_pure, ← PMF.bind_pure_comp]
  | some m =>
    obtain ⟨hm, hall, hsDec, hb_eq⟩ := psReductionHandler_step_pre P d r α β m hdec
    simp only [hm, List.length_ofFn, beq_self_eq_true, hall, Bool.and_self, ↓reduceIte,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, psAssumptionOracle, hsDec, map_eq_pure_bind, pmf_norm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ))
      (funext fun u => ?_)
    have hlim := psReplyLimit_bound hbound d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)
      (((u : ZMod (P.G₀.order d)) * (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)
    have hrawDec : bitsPairDecoder.decode (List.take (psReplyLimit P c₀ d₀ d)
        (encProd encBits encBits
        (P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d),
         P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
           (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)))) =
        some (P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d),
              P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
                (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)) := by
      rw [List.take_of_length_le hlim]
      exact bitsPairDecoder.decode_enc _
    have hs2 : P.G₀.add (d,
        P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
          (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d),
        P.G₀.smul (d, (addScaledNat (P.G₀.order d) r 0 (List.ofFn fun i => (m i).val)
            (List.ofFn fun i => (β i).val)),
          P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d))) =
        P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
          (x + ∑ i : Fin r, m i * (α i * y + β i))) • P.G₀.generator d) := by
      rw [hb_eq, P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode, smul_smul, ← add_smul]
      congr 2
      simp only [Finset.mul_sum, mul_add, mul_left_comm, mul_comm,
        Finset.sum_add_distrib]
      ring
    simp only [hrawDec, ProbOracleComp.runWith_pure, PMF.pure_bind, hs2, rep, List.map_cons]

private theorem eval_psReductionHandler_run (P : PairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) (prog : WordOracleComp Unit (List Bool × List Bool)) :
    ((ProbOracleComp.runWith (psAssumptionOracle P d x y)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (psReductionHandler P c₀ d₀ d r
            (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
        prog).run ()) []).map fun out => (out.1.1, out.2)) =
      (ProbOracleComp.runWith (psIdealVecOracle P d r x (fun i => α i * y + β i))
        prog []).map fun out => (out.1, out.2.map fun m => ∑ i : Fin r, α i * m i) := by
  let rep : List (Fin r → ZMod (P.G₀.order d)) → Unit × List (ZMod (P.G₀.order d)) :=
    fun qv => ((), qv.map fun m => ∑ i : Fin r, α i * m i)
  rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_run_interpret]
  have hmap := OracleComp.run_interpret_map_state
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
      (psIdealVecOracle P d r x (fun i => α i * y + β i)))
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbComp.unifOracle k))
      (fun q state => (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (psAssumptionOracle P d x y))
          (((psReductionHandler P c₀ d₀ d r (List.ofFn fun i => (α i).val)
            (List.ofFn fun i => (β i).val) q).run state.1))).run state.2))
    rep (fun q s => by
      rcases q with k | extQ
      · simp only [StateT.lift, pmf_norm]
      · dsimp only [OracleComp.sumHandler]
        rw [← ProbOracleComp.runWith_eq_run_interpret]
        simpa [rep] using psReductionHandler_step P hbound d r x y α β extQ s)
    prog []
  have hjoint : (fun (q : ℕ ⊕ (Unit × List Bool)) (state : Unit × List (ZMod (P.G₀.order d))) =>
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (psAssumptionOracle P d x y))
          ((OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (psReductionHandler P c₀ d₀ d r (List.ofFn fun i => (α i).val)
              (List.ofFn fun i => (β i).val)) q).run state.1)).run state.2) =
      OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun q state => (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) <$>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (psAssumptionOracle P d x y))
            (((psReductionHandler P c₀ d₀ d r (List.ofFn fun i => (α i).val)
              (List.ofFn fun i => (β i).val) q).run state.1))).run state.2) := by
    funext q state
    rcases q with k | extQ
    · simp only [StateT.lift, interp_norm, pmf_norm, ProbComp.eval_unifFin]
      rfl
    · rfl
  rw [hjoint]
  have hmap' : PMF.map (fun x => (x.1, (), List.map (fun m => ∑ i, α i * m i) x.2))
      ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (psIdealVecOracle P d r x (fun i => α i * y + β i))) prog).run []) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun q state => (fun x => match x with | ((a, b), c) => (a, b, c)) <$>
            (OracleComp.interpret
              (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (psAssumptionOracle P d x y))
              (((psReductionHandler P c₀ d₀ d r (List.ofFn fun i => (α i).val)
                (List.ofFn fun i => (β i).val) q).run state.1))).run state.2))
        prog).run ((), []) := hmap
  rw [← hmap', ProbOracleComp.runWith_eq_run_interpret]
  simp only [pmf_norm]

private theorem psVectorVerify_unpack (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) {mStar : Fin r → ZMod (P.G₀.order d)}
    {mStarWord sigStarWord : List Bool}
    (hm : decodeMsgVector (P.G₀.order d) r mStarWord = some mStar)
    (hver : psVectorVerify P d r
      (encProd encBits (encList encBits)
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      mStarWord sigStarWord = true) :
    ∃ σ₁ σ₂ : P.G₀.Carrier d,
      sigStarWord = encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂) ∧
      (toPSParams P.toPairingGroupFamily d).Verify pk mStar ⟨σ₁, σ₂⟩ := by
  have hpkDec : pkPayloadDecoder.decode (encProd encBits (encList encBits)
      (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i))) =
      some (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)) :=
    pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode mStarWord = some (List.ofFn fun i => (mStar i).val) := by
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    rw [encodeMsgVector_eq_of_decode_eq_some hm]
    exact natListDecoder.decode_enc _
  dsimp only [psVectorVerify] at hver
  rw [hpkDec, hmDec] at hver
  rcases hsig : bitsPairDecoder.decode sigStarWord with _ | ⟨s1Word, s2Word⟩
  · simp [hsig] at hver
  · rw [hsig] at hver
    dsimp only at hver
    split_ifs at hver with hcond
    have hcond' := hcond
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond'
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, he1⟩, he2⟩, _⟩ := hcond'
    obtain ⟨(σ₁ : P.G₀.Carrier d), _, hs1eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he1
    obtain ⟨(σ₂ : P.G₀.Carrier d), _, hs2eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he2
    have hsigEq : sigStarWord = encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂) := by
      rw [← hs1eq, ← hs2eq] at hsig
      exact ((bitsPairDecoder.decode_eq_some_iff sigStarWord _).mp hsig).symm
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hver' : psVectorVerify P d r (encProd encBits (encList encBits)
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
        (encodeMsgVector mStar) (encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂)) =
        true := by
      dsimp only [psVectorVerify]
      rw [← encodeMsgVector_eq_of_decode_eq_some hm, ← hsigEq, hpkDec, hmDec, hsig]
      simpa only [hcond, ↓reduceIte] using hver
    exact ⟨σ₁, σ₂, hsigEq, (psVectorVerify_encode_iff P d r pk mStar ⟨σ₁, σ₂⟩).mp hver'⟩

private theorem psIdealVec_pair_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x y : ZMod (P.G₀.order d)) (α β : Fin r → ZMod (P.G₀.order d))
    (mStar : Fin r → ZMod (P.G₀.order d)) (σ₁ σ₂ : P.G₀.Carrier d)
    (hV2 : P.pair d σ₁ (x • P.G₁.generator d +
      ∑ i : Fin r, mStar i • (α i * y + β i) • P.G₁.generator d) = P.pair d σ₂ (P.G₁.generator d)) :
    P.pair d σ₁ (x • P.G₁.generator d + (∑ i : Fin r, α i * mStar i) • (y • P.G₁.generator d)) =
      P.pair d (σ₂ + (-(∑ i : Fin r, β i * mStar i)) • σ₁) (P.G₁.generator d) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [map_smul, smul_smul, ← Finset.sum_smul, ← add_smul] at hV2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_smul, ← add_smul,
    ← hV2]
  congr 1
  have hsum : ∑ i : Fin r, mStar i * (α i * y + β i) =
      (∑ i : Fin r, α i * mStar i) * y + ∑ i : Fin r, β i * mStar i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private theorem psIdealVec_win_implies_assumption_win (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) {mStarWord sigStarWord : List Bool}
    {queried : List (Fin r → ZMod (P.G₀.order d))} {mStar : Fin r → ZMod (P.G₀.order d)}
    (hm : decodeMsgVector (P.G₀.order d) r mStarWord = some mStar)
    (hver : psVectorVerify P d r
      (psPKWord P.toPairingGroupFamily d r x (fun i => α i * y + β i))
      mStarWord sigStarWord = true)
    (hnocoll : ¬ ∃ m ∈ queried, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i) :
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
    psAssumptionWin P d x y post.1 post.2 (queried.map fun m => ∑ i : Fin r, α i * m i) =
      true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  let q := P.G₀.order d
  let pk : PublicKey (P.G₁.Carrier d) r :=
    ⟨x • P.G₁.generator d, fun i => (α i * y + β i) • P.G₁.generator d⟩
  obtain ⟨σ₁, σ₂, hsigEq, hV⟩ := psVectorVerify_unpack P d r pk hm hver
  have hmDec : natListDecoder.decode mStarWord = some (List.ofFn fun i => (mStar i).val) := by
    rw [encodeMsgVector_eq_of_decode_eq_some hm]; exact natListDecoder.decode_enc _
  have hsig : bitsPairDecoder.decode sigStarWord =
      some (P.G₀.encode d σ₁, P.G₀.encode d σ₂) := by
    rw [hsigEq]; exact bitsPairDecoder.decode_enc _
  have hs_eq : addScaledNat q r 0 (List.ofFn fun i => (mStar i).val)
      (List.ofFn fun i => (α i).val) = (∑ i : Fin r, α i * mStar i).val := by
    rw [← ZMod.val_zero (n := q), addScaledNat_ofFn, zero_add]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hb_eq : addScaledNat q r 0 (List.ofFn fun i => (mStar i).val)
      (List.ofFn fun i => (β i).val) = (∑ i : Fin r, β i * mStar i).val := by
    rw [← ZMod.val_zero (n := q), addScaledNat_ofFn, zero_add]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hneg : (((q - ((∑ i : Fin r, β i * mStar i).val % q)) % q : ℕ) : ZMod q) =
      -(∑ i : Fin r, β i * mStar i) := by
    have hlt : (∑ i : Fin r, β i * mStar i).val % q < q := Nat.mod_lt _ hprime.elim.pos
    rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
      ZMod.natCast_zmod_val]
  have hs2Out : P.G₀.add (d, P.G₀.encode d σ₂, P.G₀.smul (d,
      (q - addScaledNat q r 0 (List.ofFn fun i => (mStar i).val)
        (List.ofFn fun i => (β i).val) % q) % q, P.G₀.encode d σ₁)) =
      P.G₀.encode d (σ₂ + (-(∑ i : Fin r, β i * mStar i)) • σ₁) := by
    rw [hb_eq, P.G₀.smul_encode, hneg, P.G₀.add_encode]
  have hpair_eq := psIdealVec_pair_eq P d r x y α β mStar σ₁ σ₂
    (by simpa [toPSParams, pk] using hV.2)
  have hnot' : (∑ i : Fin r, α i * mStar i) ∉ queried.map fun m => ∑ i : Fin r, α i * m i := by
    simp only [List.mem_map]
    exact hnocoll
  intro post
  have hpost1 : post.1 = encNat (∑ i : Fin r, α i * mStar i).val := by
    dsimp only [post, psAdversaryPost]; rw [hmDec, hsig]; dsimp only; rw [hs_eq]
  have hpost2 : post.2 = encProd encBits encBits (P.G₀.encode d σ₁,
      P.G₀.encode d (σ₂ + (-(∑ i : Fin r, β i * mStar i)) • σ₁)) := by
    dsimp only [post, psAdversaryPost]; rw [hmDec, hsig]; dsimp only; rw [hs2Out]
  rw [hpost1, hpost2]
  dsimp only [psAssumptionWin]
  rw [scalarModDecoder_encNat, bitsPairDecoder.decode_enc]
  dsimp only
  rw [P.decode₀_encode, P.decode₀_encode]
  dsimp only
  rw [decide_eq_true_eq]
  exact ⟨hnot', hV.1, hpair_eq⟩

private noncomputable def psAssumptionIdealFixed (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
      (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun β =>
          (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
            ((fun ((mStarWord, sigStarWord), _) =>
              psAdversaryPost P.toPairingGroupFamily r
                ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                  P.G₁.encode d (y • P.G₁.generator d),
                  fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                    (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
                (adversary n (psPKWord P.toPairingGroupFamily d r x fun i => α i * y + β i))).run
                ()))
            []).map fun (post, queried) =>
              psAssumptionWin P d x y post.1 post.2 queried

private noncomputable def psAssumptionFixed (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
      let xWord := P.G₁.encode d (x • P.G₁.generator d)
      let yWord := P.G₁.encode d (y • P.G₁.generator d)
      (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
        (psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary n (d, xWord, yWord))
        []).map fun (post, queried) =>
          psAssumptionWin P d x y post.1 post.2 queried

private theorem map_sub_left_uniformOfFintype {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G]
    (a : G) :
    (PMF.uniformOfFintype G).map (fun x => x - a) = PMF.uniformOfFintype G := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (y + a)]
  · simp [PMF.uniformOfFintype_apply]
  · intro x hx
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (eq_add_of_sub_eq h.symm) hx

private theorem runWith_map_eq {Operation σ α β : Type}
    (oracle : Operation × List Bool → StateT σ PMF (List Bool))
    (prog : WordOracleComp Operation α) (f : α → β) (s : σ) :
    ProbOracleComp.runWith oracle (f <$> prog) s =
      (ProbOracleComp.runWith oracle prog s).map fun (a, s') => (f a, s') := by
  classical
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_map, StateT.run_map,
    pmf_norm]

private theorem psAssumptionIdealFixed_inner_eq (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger)
    (x y : ZMod (P.G₀.order d)) (α β : Fin r → ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
      ((fun ((mStarWord, sigStarWord), _) =>
        psAdversaryPost P.toPairingGroupFamily r
          ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
            fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
              (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
          (adversary n (psPKWord P.toPairingGroupFamily d r x fun i => α i * y + β i))).run ()))
      []).map fun (post, queried) => psAssumptionWin P d x y post.1 post.2 queried) =
      ((ProbOracleComp.runWith
        (psIdealVecOracle P.toPairingGroupFamily d r x fun i => α i * y + β i)
        (adversary n (psPKWord P.toPairingGroupFamily d r x fun i => α i * y + β i)) []).map
        fun ((mStarWord, sigStarWord), queried) =>
          let post := psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
          psAssumptionWin P d x y post.1 post.2 (queried.map fun m => ∑ i : Fin r, α i * m i)) := by
  have heval := eval_psReductionHandler_run P.toPairingGroupFamily hbound d r x y α β
    (adversary n (psPKWord P.toPairingGroupFamily d r x fun i => α i * y + β i))
  have hcomp := congrArg (PMF.map fun ((mStarWord, sigStarWord), qv) =>
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
    psAssumptionWin P d x y post.1 post.2 qv) heval
  simp only [PMF.map_comp, Function.comp_def] at hcomp
  rw [runWith_map_eq, PMF.map_comp]
  exact hcomp

private theorem psAssumptionIdealFixed_reparam_inner (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger)
    (x y : ZMod (P.G₀.order d)) (α : Fin r → ZMod (P.G₀.order d)) :
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind (fun β =>
      (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
        ((fun ((mStarWord, sigStarWord), _) =>
          psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
              P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
            (adversary n (psPKWord P.toPairingGroupFamily d r x fun i => α i * y + β i))).run ()))
        []).map fun (post, queried) => psAssumptionWin P d x y post.1 post.2 queried) =
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y' =>
      (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
        (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).map
        fun ((mStarWord, sigStarWord), queried) =>
          let post := psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
              P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
          psAssumptionWin P d x y post.1 post.2 (queried.map fun m => ∑ i : Fin r, α i * m i) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  nth_rw 1 [← map_sub_left_uniformOfFintype (fun i => α i * y)]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def, Pi.sub_apply]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))))
    (funext fun y' => ?_)
  have hy' : (fun i => α i * y + (y' i - α i * y)) = y' := funext fun i => add_sub_cancel _ _
  rw [psAssumptionIdealFixed_inner_eq P hbound n d r adversary x y α (fun i => y' i - α i * y), hy']

private theorem psAssumptionIdealFixed_reparam (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) :
    psAssumptionIdealFixed P c₀ d₀ d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y' =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
            (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
              (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).bind
              fun ((mStarWord, sigStarWord), queried) =>
                (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
                  let post := psAdversaryPost P.toPairingGroupFamily r
                    ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                      P.G₁.encode d (y • P.G₁.generator d),
                      fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
                  psAssumptionWin P d x y post.1 post.2
                    (queried.map fun m => ∑ i : Fin r, α i * m i) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold psAssumptionIdealFixed
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun x => ?_)
  simp_rw [psAssumptionIdealFixed_reparam_inner P hbound n d r adversary x]
  have hcomm1 : ∀ y : ZMod (P.G₀.order d),
      ((PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind
          fun (α : Fin r → ZMod (P.G₀.order d)) =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind
          fun (y' : Fin r → ZMod (P.G₀.order d)) =>
          (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
            (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).map
            fun ((mStarWord, sigStarWord), queried) =>
              let post := psAdversaryPost P.toPairingGroupFamily r
                ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                  P.G₁.encode d (y • P.G₁.generator d),
                  fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
              psAssumptionWin P d x y post.1 post.2
                (queried.map fun (m : Fin r → ZMod (P.G₀.order d)) => ∑ i : Fin r, α i * m i)) =
      (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind
          fun (y' : Fin r → ZMod (P.G₀.order d)) =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind
          fun (α : Fin r → ZMod (P.G₀.order d)) =>
          (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
            (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).map
            fun ((mStarWord, sigStarWord), queried) =>
              let post := psAdversaryPost P.toPairingGroupFamily r
                ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                  P.G₁.encode d (y • P.G₁.generator d),
                  fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
              psAssumptionWin P d x y post.1 post.2
                (queried.map fun (m : Fin r → ZMod (P.G₀.order d)) => ∑ i : Fin r, α i * m i) :=
    fun y => PMF.bind_comm _ _ _
  simp_rw [hcomm1]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)))) (funext fun y' =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun y => ?_))
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ((mStarWord, sigStarWord), queried) => ?_)
  dsimp only [Function.comp_def]

private theorem idealVec_point_le_assumption_point (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ)
    (x y : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d))
    (mW sW : List Bool) (qv : List (Fin r → ZMod (P.G₀.order d)))
    (mStar : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r mW = some mStar)
    (hwin : !qv.contains mStar = true ∧
      psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW = true)
    (hlen : qv.length ≤ Q) :
    (1 : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
        let post := psAdversaryPost P.toPairingGroupFamily r
          ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
            fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
        psAssumptionWin P d x y post.1 post.2 (qv.map fun m => ∑ i : Fin r, α i * m i)) true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let winA : (Fin r → ZMod (P.G₀.order d)) → Bool := fun α =>
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
    psAssumptionWin P d x y post.1 post.2 (qv.map fun m => ∑ i : Fin r, α i * m i)
  let να := (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map winA
  have hnotmem : mStar ∉ qv := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hwin.1
  have hcoll := map_uniform_exists_dotProd_eq_le mStar qv hnotmem
  have hfalse_le : να false ≤ (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    have h1 : να false ≤ ((PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
        decide (∃ m ∈ qv, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true := by
      simp only [να, PMF.map_apply]
      refine tsum_le_tsum fun α => ?_
      by_cases hf : winA α = false
      · have hcoll_true : ∃ m ∈ qv, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i := by
          by_contra hno
          have htrue := psIdealVec_win_implies_assumption_win P n d r x y α
            (fun i => y' i - α i * y) hm (by simpa [add_sub_cancel] using hwin.2) hno
          change winA α = true at htrue
          rw [htrue] at hf
          contradiction
        have hf' : false = winA α := hf.symm
        have hc' : true = decide (∃ m ∈ qv, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i) :=
          (decide_eq_true hcoll_true).symm
        simp only [hf', hc', ↓reduceIte, le_rfl]
      · have hf' : ¬ (false = winA α) := fun h => hf h.symm
        simp only [hf', ↓reduceIte, zero_le]
    exact h1.trans (hcoll.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le))
  have hsum : να true + να false = 1 := by
    simpa [add_comm] using (tsum_bool να).symm.trans να.tsum_coe
  have hle : (1 : ℝ≥0∞) ≤ να true + (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    rw [← hsum]
    exact add_le_add le_rfl hfalse_le
  exact hle

private theorem idealVec_cond_le_assumption_cond (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')).IsQueryBounded Q)
    (x y : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).map fun ((mW, sW), qv) =>
        match decodeMsgVector (P.G₀.order d) r mW with
        | none => false
        | some mStar => !qv.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW) true ≤
      ((ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
        (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).bind fun ((mW, sW), qv) =>
          (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
            let post := psAdversaryPost P.toPairingGroupFamily r
              ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                P.G₁.encode d (y • P.G₁.generator d),
                fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
            psAssumptionWin P d x y post.1 post.2 (qv.map fun m => ∑ i : Fin r, α i * m i)) true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let μ := ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
    (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []
  let bad : ℝ≥0∞ := (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹
  let winVec : (List Bool × List Bool) × List (Fin r → ZMod (P.G₀.order d)) → Bool :=
    fun ((mW, sW), qv) =>
      match decodeMsgVector (P.G₀.order d) r mW with
      | none => false
      | some mStar =>
        !qv.contains mStar && psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW
  let winAsmPMF : (List Bool × List Bool) × List (Fin r → ZMod (P.G₀.order d)) → PMF Bool :=
    fun ((mW, sW), qv) => (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
      let post := psAdversaryPost P.toPairingGroupFamily r
        ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
          P.G₁.encode d (y • P.G₁.generator d),
          fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
      psAssumptionWin P d x y post.1 post.2 (qv.map fun m => ∑ i : Fin r, α i * m i)
  change (μ.map winVec) true ≤ (μ.bind winAsmPMF) true + bad
  rw [PMF.map_apply, PMF.bind_apply]
  have hpoint : ∀ out,
      @ite ℝ≥0∞ (true = winVec out) (Classical.propDecidable _) (μ out) 0 ≤
        μ out * (winAsmPMF out true + bad) := by
    intro out
    by_cases hout : out ∈ μ.support
    · rcases out with ⟨⟨mW, sW⟩, qv⟩
      rcases Option.eq_none_or_eq_some (decodeMsgVector (P.G₀.order d) r mW) with hm | ⟨mStar, hm⟩
      · have hne : ¬(true = winVec ((mW, sW), qv)) := by simp [winVec, hm]
        simp only [hne, ↓reduceIte, zero_le]
      · by_cases hwin : (!qv.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW) = true
        · have hlen : qv.length ≤ Q := by
            simpa using runWith_list_length_le_of_isQueryBounded _
              (psIdealVecOracle_length_step P.toPairingGroupFamily d r x y') (hQ x y') [] hout
          have h1 := idealVec_point_le_assumption_point P n d r Q x y y' mW sW qv mStar hm
            (Bool.and_eq_true _ _ |>.mp hwin) hlen
          have hw : winVec ((mW, sW), qv) = true := by dsimp only [winVec]; rw [hm]; exact hwin
          simp only [hw, ↓reduceIte]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 zero_le
        · have hne : ¬(true = winVec ((mW, sW), qv)) := by
            dsimp only [winVec]; rw [hm]; exact fun h => hwin h.symm
          simp only [hne, ↓reduceIte, zero_le]
    · have hzero : μ out = 0 := (PMF.mem_support_iff μ out).not.mp hout |> not_not.mp
      split_ifs <;> simp [hzero]
  refine (tsum_le_tsum hpoint).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem idealVec_succ_le_assumption_ideal (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')).IsQueryBounded Q) :
    psIdealVecGameFixed P d r adversary n true ≤
      psAssumptionIdealFixed P c₀ d₀ d r adversary n true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [psAssumptionIdealFixed_reparam P hbound]
  let Gvec := fun (x : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d)) =>
    (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).map fun ((mW, sW), qv) =>
        match decodeMsgVector (P.G₀.order d) r mW with
        | none => false
        | some mStar =>
          !qv.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW
  let Gasm := fun (x : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d))
      (y : ZMod (P.G₀.order d)) =>
    (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')) []).bind
        fun ((mW, sW), qv) =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
          let post := psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
              P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
          psAssumptionWin P d x y post.1 post.2 (qv.map fun m => ∑ i : Fin r, α i * m i)
  have hinner : ∀ x y',
      Gvec x y' true ≤
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y => Gasm x y' y) true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    intro x y'
    rw [PMF.bind_apply]
    have hpt : ∀ y : ZMod (P.G₀.order d),
        PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * Gvec x y' true ≤
          PMF.uniformOfFintype (ZMod (P.G₀.order d)) y *
            (Gasm x y' y true + (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) :=
      fun y => mul_le_mul_of_nonneg_left
        (idealVec_cond_le_assumption_cond P n d r Q adversary hQ x y y') zero_le
    have hsum1 : Gvec x y' true = ∑' y : ZMod (P.G₀.order d),
        PMF.uniformOfFintype (ZMod (P.G₀.order d)) y * Gvec x y' true := by
      rw [ENNReal.tsum_mul_right, (PMF.uniformOfFintype (ZMod (P.G₀.order d))).tsum_coe, one_mul]
    rw [hsum1]
    refine (tsum_le_tsum hpt).trans_eq ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).tsum_coe, one_mul]
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y' => Gvec x y') true ≤ _
  simp only [PMF.bind_apply]
  refine (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun y' => mul_le_mul_of_nonneg_left (hinner x y') zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).tsum_coe,
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).tsum_coe, one_mul, Gasm, PMF.bind_apply]

private theorem mkMaskedYWords_eq_zmod (P : PairingGroupFamily) (d : P.G₀.Desc)
    (y : ZMod (P.G₀.order d)) :
    ∀ (k : ℕ) (αs βs : Fin k → ℕ),
      mkMaskedYWords P d (P.G₁.encode d (y • P.G₁.generator d)) k αs βs =
        List.ofFn fun i => P.G₁.encode d (((αs i : ZMod (P.G₀.order d)) * y +
          (βs i : ZMod (P.G₀.order d))) • P.G₁.generator d)
  | 0, _, _ => by simp [mkMaskedYWords]
  | k + 1, αs, βs => by
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    simp only [mkMaskedYWords, P.G₁.smul_encode, P.G₁.add_encode, smul_smul, ← add_smul,
      List.ofFn_succ, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
    congr 1
    exact mkMaskedYWords_eq_zmod P d y k (fun i => αs i.succ) (fun i => βs i.succ)

private theorem runWith_sample_bind {Operation σ α β : Type}
    (oracle : Operation × List Bool → StateT σ PMF (List Bool))
    (samp : ProbComp α) (cont : α → WordOracleComp Operation β) (s : σ) :
    ProbOracleComp.runWith oracle (ProbOracleComp.sample samp >>= cont) s =
      (ProbComp.eval samp).bind fun a => ProbOracleComp.runWith oracle (cont a) s := by
  classical
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
    interp_norm, pmf_norm]

private theorem psPost_match_pure (P : PairingGroupFamily) (r : ℕ) (d : P.G₀.Desc)
    (n : ℕ) (xWord yWord : List Bool) (αs βs : Fin r → ℕ) (mStarWord sigStarWord : List Bool) :
    (match natListDecoder.decode mStarWord, bitsPairDecoder.decode sigStarWord with
     | some mNats, some (s1Word, s2Word) =>
       (pure (encNat (addScaledNat (P.G₀.order d) r 0 mNats
           (List.ofFn fun i => αs i % P.G₀.order d)),
         encProd encBits encBits (s1Word, P.G₀.add (d, s2Word, P.G₀.smul (d,
           (P.G₀.order d - addScaledNat (P.G₀.order d) r 0 mNats
             (List.ofFn fun i => βs i % P.G₀.order d) % P.G₀.order d) % P.G₀.order d,
           s1Word)))) : WordOracleComp Unit (List Bool × List Bool))
     | _, _ => pure ([], [])) =
      pure (psAdversaryPost P r
        ⟨⟨n, d, xWord, yWord, fun i => αs i % P.G₀.order d, fun i => βs i % P.G₀.order d⟩,
          mStarWord, sigStarWord⟩) := by
  dsimp only [psAdversaryPost]
  cases natListDecoder.decode mStarWord <;> cases bitsPairDecoder.decode sigStarWord <;> rfl

private theorem runWith_bind_pure_eq {Operation σ α β : Type}
    (oracle : Operation × List Bool → StateT σ PMF (List Bool))
    (prog : WordOracleComp Operation α) (f : α → β) (s : σ) :
    ProbOracleComp.runWith oracle (prog >>= fun a => pure (f a)) s =
      ProbOracleComp.runWith oracle (f <$> prog) s := by
  classical
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, OracleComp.interpret_map,
    StateT.run_map, pmf_norm]
  exact (PMF.bind_pure_comp _ _).symm

private theorem psAssumptionFixed_eq_sample (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    psAssumptionFixed P c₀ d₀ d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
          ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
              fun v i => (v i : ZMod (P.G₀.order d))).bind fun α =>
            ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
                fun v i => (v i : ZMod (P.G₀.order d))).bind fun β =>
              (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
                ((fun ((mStarWord, sigStarWord), _) =>
                  psAdversaryPost P.toPairingGroupFamily r
                    ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                      P.G₁.encode d (y • P.G₁.generator d),
                      fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                      (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                        (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
                    (adversary n (psPKWord P.toPairingGroupFamily d r x
                      fun i => α i * y + β i))).run ()))
                []).map fun (post, queried) =>
                  psAssumptionWin P d x y post.1 post.2 queried := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold psAssumptionFixed
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun x =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun y => ?_))
  dsimp only [psToAssumptionAdversary]
  rw [runWith_sample_bind, PMF.map_bind]
  simp_rw [runWith_sample_bind, PMF.map_bind]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))))
    (funext fun αs => ?_)
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))))
    (funext fun βs => ?_)
  have henc : encProd encBits (encList encBits) (P.G₁.encode d (x • P.G₁.generator d),
      mkMaskedYWords P.toPairingGroupFamily d (P.G₁.encode d (y • P.G₁.generator d)) r
        (fun i => αs i) (fun i => βs i)) =
      psPKWord P.toPairingGroupFamily d r x
        (fun i => (αs i : ZMod (P.G₀.order d)) * y + (βs i : ZMod (P.G₀.order d))) := by
    rw [mkMaskedYWords_eq_zmod, psPKWord]
  rw [henc]
  simp only [ZMod.val_natCast]
  refine congrArg (PMF.map _) ?_
  rw [← runWith_bind_pure_eq]
  refine congrArg (fun p => ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
    p []) ?_
  refine congrArg (Bind.bind _) (funext fun ((mW, sW), _) => ?_)
  dsimp only
  exact psPost_match_pure P.toPairingGroupFamily r d n
    (P.G₁.encode d (x • P.G₁.generator d)) (P.G₁.encode d (y • P.G₁.generator d)) αs βs mW sW

private theorem psAssumptionGameFixed_closeTo_ideal (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    CloseTo (psAssumptionIdealFixed P c₀ d₀ d r adversary n)
      (psAssumptionFixed P c₀ d₀ d r adversary n)
      ((((2 * r : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [psAssumptionFixed_eq_sample]
  unfold psAssumptionIdealFixed
  refine CloseTo.bind_right _ fun x _ => CloseTo.bind_right _ fun y _ => ?_
  refine ((eval_replicateFin_sampleExp_closeTo P n d r).bind fun α _ =>
    (eval_replicateFin_sampleExp_closeTo P n d r).bind fun β _ => CloseTo.refl _).mono
    (le_of_eq ?_)
  rw [add_zero, ← ENNReal.coe_add]
  refine congrArg ENNReal.ofNNReal ?_
  rw [Nat.cast_mul, Nat.cast_two, two_mul, add_div]

private theorem succProbability_le_of_closeTo {μ ν : Game} {ε : ℝ≥0}
    (h : CloseTo μ ν (ε : ℝ≥0∞)) :
    Game.succProbability ν ≤ Game.succProbability μ + ε := by
  have hadv := Game.advantage_map_le_of_closeTo (f := id) h
  simp only [PMF.map_id] at hadv
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  have hreal : (Game.advantage μ ν : ℝ) ≤ ε := NNReal.coe_le_coe.mpr hadv
  rw [Game.coe_advantage] at hreal
  linarith [(abs_sub_le_iff.mp hreal).2]

private theorem succProbability_bind_le_of_support {α : Type} (μ : PMF α)
    (g₁ g₂ : α → Game) (err : ℝ≥0)
    (h : ∀ x ∈ μ.support, Game.succProbability (g₁ x) ≤ Game.succProbability (g₂ x) + err) :
    Game.succProbability (μ.bind g₁) ≤ Game.succProbability (μ.bind g₂) + err := by
  have hle : (μ.bind g₁) true ≤ (μ.bind g₂) true + (err : ℝ≥0∞) := by
    rw [PMF.bind_apply, PMF.bind_apply]
    have hpt : ∀ x, μ x * g₁ x true ≤ μ x * (g₂ x true + (err : ℝ≥0∞)) := by
      intro x
      by_cases hx : x ∈ μ.support
      · have hcoe : g₁ x true ≤ g₂ x true + (err : ℝ≥0∞) := by
          have hx' := h x hx
          rwa [← ENNReal.coe_le_coe, ENNReal.coe_add,
            ENNReal.coe_toNNReal ((g₁ x).apply_ne_top true),
            ENNReal.coe_toNNReal ((g₂ x).apply_ne_top true)] at hx'
        exact mul_le_mul_of_nonneg_left hcoe zero_le
      · have hz : μ x = 0 := (PMF.mem_support_iff μ x).not.mp hx |> not_not.mp
        simp [hz]
    refine (tsum_le_tsum hpt).trans_eq ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  rwa [← ENNReal.coe_toNNReal ((μ.bind g₁).apply_ne_top true),
    ← ENNReal.coe_toNNReal ((μ.bind g₂).apply_ne_top true), ← ENNReal.coe_add,
    ENNReal.coe_le_coe] at hle

private theorem psVectorEufCmaFixed_succ_le_assumptionFixed (P : DecodablePairingGroupFamily)
    {c₀ d₀ c₁ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (r cq dq : ℕ) (upper lower : ℕ → ℕ)
    (hlowerPos : ∀ n, 0 < lower n)
    (adversary : Forger)
    (hqb : ∀ n : ℕ, ∀ input : List Bool,
      (adversary n input).IsQueryBounded (cq * (n + input.length + 2) ^ dq))
    (n : ℕ) (d : P.G₀.Desc) (hdesc : (P.G₀.encDesc d).length ≤ upper n)
    (hord : lower n ≤ P.G₀.order d) :
    let Qn := cq * (n + (2 * (c₁ * (upper n + 1) ^ d₁) + 1 +
      (r * (2 * (c₁ * (upper n + 1) ^ d₁) + 2) + 1)) + 2) ^ dq
    Game.succProbability (psVectorEufCmaFixed P d r adversary n) ≤
      Game.succProbability (psAssumptionFixed P c₀ d₀ d r adversary n) +
        (((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n +
          2 * (Qn : ℝ≥0) * ((1 : ℝ≥0) / lower n)) := by
  intro Qn
  have hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psPKWord P.toPairingGroupFamily d r x y')).IsQueryBounded Qn := by
    intro x y'
    have hlen : (psPKWord P.toPairingGroupFamily d r x y').length ≤
        2 * (c₁ * (upper n + 1) ^ d₁) + 1 + (r * (2 * (c₁ * (upper n + 1) ^ d₁) + 2) + 1) := by
      refine (psPKWord_length_le P.toPairingGroupFamily hbound₁ d r x y').trans ?_
      dsimp only [psPKLenBound]
      gcongr
    exact isQueryBounded_mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
      (hqb n (psPKWord P.toPairingGroupFamily d r x y'))
  have hop1 := succProbability_le_of_closeTo
    (psVectorEufCmaFixed_closeTo_idealVec P n d r Qn adversary hQ)
  have hop2 : Game.succProbability (psIdealVecGameFixed P d r adversary n) ≤
      Game.succProbability (psAssumptionIdealFixed P c₀ d₀ d r adversary n) +
        (Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d) := by
    have hideal := idealVec_succ_le_assumption_ideal P hbound₀ n d r Qn adversary hQ
    have hideal' : (Game.succProbability (psIdealVecGameFixed P d r adversary n) : ℝ≥0∞) ≤
        (Game.succProbability (psAssumptionIdealFixed P c₀ d₀ d r adversary n) +
          (Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d) : ℝ≥0) := by
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, one_div,
        ENNReal.coe_toNNReal ((psIdealVecGameFixed P d r adversary n).apply_ne_top true),
        ENNReal.coe_toNNReal ((psAssumptionIdealFixed P c₀ d₀ d r adversary n).apply_ne_top true),
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)] using hideal
    exact ENNReal.coe_le_coe.mp hideal'
  have hop3 := succProbability_le_of_closeTo
    (psAssumptionGameFixed_closeTo_ideal P c₀ d₀ d r adversary n).symm
  have hinv : (1 : ℝ≥0) / P.G₀.order d ≤ (1 : ℝ≥0) / lower n := by
    gcongr
    exact Nat.cast_pos.mpr (hlowerPos n)
  have hdiv3 : ((2 * r : ℕ) : ℝ≥0) / 2 ^ n + ((r + 1 : ℕ) : ℝ≥0) / 2 ^ n =
      ((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [← add_div, ← Nat.cast_add, show 2 * r + (r + 1) = 3 * r + 1 by omega]
  calc Game.succProbability (psVectorEufCmaFixed P d r adversary n)
      ≤ Game.succProbability (psAssumptionFixed P c₀ d₀ d r adversary n) +
          (((2 * r : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d) +
            (((r + 1 : ℕ) : ℝ≥0) / 2 ^ n +
              (Qn : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)))) := by
        simpa only [add_assoc] using (hop1.trans (add_le_add hop2 le_rfl) |>.trans
          (add_le_add (add_le_add hop3 le_rfl) le_rfl))
    _ ≤ Game.succProbability (psAssumptionFixed P c₀ d₀ d r adversary n) +
          (((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n +
            2 * (Qn : ℝ≥0) * ((1 : ℝ≥0) / lower n)) := by
        refine add_le_add le_rfl ?_
        calc ((2 * r : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d) +
              (((r + 1 : ℕ) : ℝ≥0) / 2 ^ n +
                (Qn : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)))
            = (((2 * r : ℕ) : ℝ≥0) / 2 ^ n + ((r + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
                (Qn : ℝ≥0) * (1 / 2 ^ n) +
                ((Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d) +
                  (Qn : ℝ≥0) * ((1 : ℝ≥0) / P.G₀.order d)) := by ring
          _ ≤ _ := by
                rw [hdiv3, mul_one_div, ← two_mul, ← mul_assoc]
                gcongr

/-- Word-level adaptive EUF-CMA security of vector Pointcheval–Sanders signatures under
`PSAssumptionHard`: against any uniform oracle-PPT word forger `adversary` making oracle calls to
the vector signing oracle over `(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup`
with polynomially bounded group descriptions and inverse-negligible prime orders, the probability of
a valid forgery on an unqueried message vector is negligible. -/
theorem psVectorEufCma_of_psAssumptionHard (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : PSAssumptionHard P setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (psVectorEufCmaGame P setup r adversary n) := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, hbound₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cq, dq, hqb⟩ := hadv.query_bounds
  obtain ⟨upper, hupperPoly, hupper⟩ := hdescBound
  obtain ⟨lower, hlowerPos, hlowerNeg, hlower⟩ := horder
  let red := psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary
  have hredNeg : Negligible fun n => Game.succProbability (psAssumptionGame P setup red n) :=
    hHard red (isPPT_psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary hadv)
  let polyQ : ℕ → ℕ := fun n =>
    cq * (n + (2 * (c₁ * (upper n + 1) ^ d₁) + 1 + (r * (2 * (c₁ * (upper n + 1) ^ d₁) + 2) + 1)) +
      2) ^ dq
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let err : ℕ → ℝ≥0 := fun n =>
    ((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (polyQ n : ℝ≥0) / 2 ^ n +
      2 * (polyQ n : ℝ≥0) * ((1 : ℝ≥0) / lower n)
  have herrNeg : Negligible err := by
    have h1 : Negligible fun n => ((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n :=
      (by fun_prop : PolynomiallyBounded fun _ => 3 * r + 1).negligible_div_two_pow
    have h2 : Negligible fun n => (polyQ n : ℝ≥0) / 2 ^ n := hpolyQ.negligible_div_two_pow
    have h3 : Negligible fun n => 2 * (polyQ n : ℝ≥0) * ((1 : ℝ≥0) / lower n) := by
      simpa only [mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
        hlowerNeg.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded fun n => 2 * polyQ n)
    exact (h1.add h2).add h3
  refine negligible_of_le (hredNeg.add herrNeg) fun n => ?_
  change Game.succProbability ((setup n).bind fun d => psVectorEufCmaFixed P d r adversary n) ≤
    Game.succProbability ((setup n).bind fun d => psAssumptionFixed P c₀ d₀ d r adversary n) + err n
  exact succProbability_bind_le_of_support (setup n) _ _ (err n) fun d hd =>
    psVectorEufCmaFixed_succ_le_assumptionFixed P hbound₀ hbound₁ r cq dq upper lower hlowerPos
      adversary (fun n inp => (hqb n inp).1) n d (hupper n d hd) (hlower n d hd)

end Cslib.Crypto.PointchevalSandersSig
