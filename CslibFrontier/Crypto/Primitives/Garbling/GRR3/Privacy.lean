/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Primitives.Garbling.CircuitInverters
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Asymptotic simulation privacy and obliviousness of GRR3 garbling

This module establishes the asymptotic uniform strict-PPT security of Naor–Pinkas–Sumner (1999)
garbled row reduction (`GRR3.scheme family`) under topology side information `phiTopo`, assuming
only a pseudorandom function `family`:

* `PseudorandomFunction.negligible_prvSimAdvantage_grr3`: every uniform strict-PPT `prv.sim`
  adversary has negligible distinguishing advantage against the single universal simulator
  `GRR3.simWord family`.
* `PseudorandomFunction.prvSimSecureUniversal_grr3`: universal `prv.sim` security
  (`Scheme.PrvSimSecureUniversal`, `∃ S ∀ B`).
* `PseudorandomFunction.prvSim_grr3`: standard `prv.sim` security (`Scheme.PrvSimSecure`,
  `∀ B ∃ S`).
* `PseudorandomFunction.negligible_obvSimAdvantage_simObvWord`: every uniform strict-PPT `obv.sim`
  adversary has negligible distinguishing advantage against `GRR3.simObvWord family`, proved by
  stripping `decInfo` and invoking `GRR3.simWord_strip_decInfo_eq`.

The model is the standard model with uniform strict-PPT adversaries making a single `Garble` query,
as in `Scheme.PrvSimSecure` and `obvSimAdvantage`.

## Main results

* `Cslib.Crypto.PseudorandomFunction.negligible_prvSimAdvantage_grr3`
* `Cslib.Crypto.PseudorandomFunction.prvSimSecureUniversal_grr3`
* `Cslib.Crypto.PseudorandomFunction.prvSim_grr3`
* `Cslib.Crypto.PseudorandomFunction.negligible_obvSimAdvantage_simObvWord`

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.Garbling Cslib.Crypto.Garbling.GRR3 Filter Probability Turing.MultiTapeTM

variable {family : List Bool → List Bool → List Bool}

/-- **GRR3 garbling satisfies universal `prv.sim` security against `simWord`.** For every
pseudorandom function `family` and every uniform strict-PPT `prv.sim` adversary `B`, the
distinguishing advantage between `GRR3.scheme family` and `GRR3.simWord family` under `phiTopo`
is negligible in the security parameter `k`. -/
theorem PseudorandomFunction.negligible_prvSimAdvantage_grr3
    (h : PseudorandomFunction family) {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption encPrvView)
      encBool encσ B) :
    Negligible fun k =>
      prvSimAdvantage (GRR3.scheme family) phiTopo k (GRR3.simWord family k) (B k) := by
  obtain ⟨c, d, hlen⟩ := hB.choose.length_le
  let wireBound : ℕ → ℕ := fun k => c * (4 * (k + 1)) ^ d
  have hBoundPoly : ComputableInPolyTime wireBound encUnary encUnary := by
    dsimp only [wireBound]
    polytime
  have hWireLe : ∀ k query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireBound k := by
    intro k query state hmem _
    have hchoose := hlen (k, ()) (query, state) hmem
    have hcirc := n_add_q_le_length_encValidCircuit query.fn
    have hqle : (encValidCircuit query.fn).length ≤
        (encPair (encQuery ValidCircuit encValidCircuit) encσ (query, state)).length := by
      simp only [length_encPair, encQuery_apply]
      omega
    have hkin : (encPair encUnary encUnit (k, ())).length + 1 ≤ 4 * (k + 1) := by
      have hunit : (encUnit ()).length = 0 := rfl
      simp only [length_encPair, encUnary_apply, List.length_replicate, hunit]
      omega
    exact le_trans (by omega)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hkin d))
  have hRedPPT := GRR3.isOraclePPT_prvSimReduction h.polyTime hB hBoundPoly
  have hLabelNeg := h.indistinguishable_label _ hRedPPT
  have hmul : ∀ k, (4 * (k + 1)) ^ d = 4 ^ d * (k + 1) ^ d := fun k => mul_pow 4 (k + 1) d
  have hDyadicPoly : PolynomiallyBounded fun k => dyadicSize (wireBound k) := by
    refine polynomiallyBounded_iff_le.mpr ⟨2 * c * 4 ^ d + 2, d, fun k => ?_⟩
    have hdle := dyadicSize_le (wireBound k)
    have hpos : 1 ≤ (k + 1) ^ d := Nat.one_le_pow d (k + 1) (Nat.succ_pos k)
    simp only [wireBound, hmul] at hdle ⊢
    nlinarith
  have hTweakPoly : PolynomiallyBounded fun k => 8 * wireBound k := by
    refine polynomiallyBounded_iff_le.mpr ⟨8 * c * 4 ^ d, d, fun k => ?_⟩
    simp only [wireBound, hmul]
    exact le_of_eq (by ring)
  have hev : ∀ᶠ k in atTop, 8 * wireBound k ≤ 2 ^ k :=
    hTweakPoly.eventually_lt_two_pow.mono fun _ hk => hk.le
  refine negligible_of_eventually_le (hLabelNeg.polynomiallyBounded_mul hDyadicPoly) ?_
  filter_upwards [hev] with k hk
  rw [GRR3.prvSimAdvantage_simWord_eq family B wireBound k (hWireLe k) hk]

/-- **GRR3 garbling is universally `prv.sim` secure (`∃ S ∀ B`) under `phiTopo`**, for every
pseudorandom function `family`. -/
theorem PseudorandomFunction.prvSimSecureUniversal_grr3 (h : PseudorandomFunction family) :
    (GRR3.scheme family).PrvSimSecureUniversal phiTopo encValidCircuit encValidTopo :=
  ⟨GRR3.simWord family, GRR3.isPPTOn_simWord h.polyTime,
    fun _ _ _ hB => h.negligible_prvSimAdvantage_grr3 hB⟩

/-- **GRR3 garbling is `prv.sim` secure (`∀ B ∃ S`) under `phiTopo`**, for every pseudorandom
function `family`, in the standard model with uniform strict-PPT adversaries making a single
`Garble` query. -/
theorem PseudorandomFunction.prvSim_grr3 (h : PseudorandomFunction family) :
    (GRR3.scheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo :=
  h.prvSimSecureUniversal_grr3.prvSimSecure

/-- Lift an `obv.sim` adversary to a `prv.sim` adversary by dropping `decInfo` from the view. -/
private def obvToPrvAdversary {σ : Type} (B : ObvSimAdversary ValidCircuit σ) :
    PrvSimAdversary ValidCircuit σ where
  choose := B.choose
  guess st opt := B.guess st (opt.map fun v => { fn := v.fn, input := v.input })

private lemma isPPT_obvToPrvAdversary {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → ObvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption GRR3.encObvView)
      encBool encσ B) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption encPrvView)
      encBool encσ (fun k => obvToPrvAdversary (B k)) where
  choose := hB.choose
  guess := by
    have hstrip : ComputableInPolyTime
        (fun v : PrvView => ({ fn := v.fn, input := v.input } : ObvView))
        encPrvView GRR3.encObvView :=
      let hid : ComputableInPolyTime (fun v : PrvView => v) encPrvView encPrvView :=
        .of_eq fun _ => rfl
      GRR3.encObvView_mk_polyTime (encPrvView_fn_polyTime hid) (encPrvView_input_polyTime hid)
    have hopt : ComputableInPolyTime
        (fun o : Option PrvView => o.map fun v => ({ fn := v.fn, input := v.input } : ObvView))
        (encOption encPrvView) (encOption GRR3.encObvView) :=
      ComputableInPolyTime.optionMapWithInput ComputableInPolyTime.id'
        (hstrip.comp (ComputableInPolyTime.snd (encOption encPrvView) encPrvView))
    have hprep : ComputableInPolyTime
        (fun p : ℕ × σ × Option PrvView =>
          (p.fst, p.snd.fst, p.snd.snd.map fun v => ({ fn := v.fn, input := v.input } : ObvView)))
        (encPair encUnary (encPair encσ (encOption encPrvView)))
        (encPair encUnary (encPair encσ (encOption GRR3.encObvView))) :=
      (ComputableInPolyTime.fst _ _).prod
        (((ComputableInPolyTime.snd _ _).fst').prod
          (hopt.comp (ComputableInPolyTime.snd _ _).snd'))
    exact hB.guess.preprocess hprep

/-- **GRR3 garbling satisfies `obv.sim` security against `simObvWord`.** Because the `m` output
decoding bits mask the output flips independently of the circuit output `y`, every uniform
strict-PPT `obv.sim` adversary has negligible advantage against `GRR3.simObvWord family`. -/
theorem PseudorandomFunction.negligible_obvSimAdvantage_simObvWord
    (h : PseudorandomFunction family) {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → ObvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption GRR3.encObvView)
      encBool encσ B) :
    Negligible fun k =>
      obvSimAdvantage (GRR3.scheme family) phiTopo k (GRR3.simObvWord family k) (B k) := by
  have heq : ∀ k,
      obvSimAdvantage (GRR3.scheme family) phiTopo k (GRR3.simObvWord family k) (B k) =
        prvSimAdvantage (GRR3.scheme family) phiTopo k (GRR3.simWord family k)
          (obvToPrvAdversary (B k)) := by
    intro k
    have hexp : ∀ b : Bool,
        ProbComp.eval (obvSimExperiment (GRR3.scheme family) phiTopo k
          (GRR3.simObvWord family k) (B k) b) =
        ProbComp.eval (prvSimExperiment (GRR3.scheme family) phiTopo k
          (GRR3.simWord family k) (obvToPrvAdversary (B k)) b) := by
      intro b
      simp only [obvSimExperiment, prvSimExperiment, obvToPrvAdversary, ProbComp.eval_bind]
      apply Probability.PMF.bind_congr_on_support _ _ _
      rintro ⟨query, state⟩ _
      dsimp only
      by_cases hx : query.input.length = (GRR3.scheme family).inLen query.fn
      · simp only [hx, ↓reduceIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
          have hy : ((GRR3.scheme family).ev query.fn query.input).length =
              (phiTopo.phi query.fn).val.m :=
            ConventionalCircuit.length_evalCirc query.fn.val query.input query.fn.property.m_le_q
          rw [← GRR3.simWord_strip_decInfo_eq family k (phiTopo.phi query.fn) hy, PMF.bind_map]
          rfl
        · simp only [↓reduceIte, Scheme.obvView, Scheme.prvView, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rfl
      · simp only [hx, ↓reduceIte, Option.map_none]
    simp only [obvSimAdvantage, prvSimAdvantage, Experiment.advantage, hexp false, hexp true]
  simp_rw [heq]
  exact h.negligible_prvSimAdvantage_grr3 (isPPT_obvToPrvAdversary hB)

end Cslib.Crypto
