/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.Extractor.GUV
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.AltExt
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Positivity

/-!
# Information-theoretic flip-flop and multi-bit advice correlation breaker (CGL16)

Formalizes the information-theoretic single-bit flip-flop correlation breaker (`flipFlop`,
[ChattopadhyayGoyalLi2016], `arXiv:1505.00107v1`, §6.3, Alg. 1 `2laExt` printed p. 29 / PDF p. 30,
Lemma 6.8 printed pp. 28-30 / PDF pp. 29-31; inspired by [Cohen2015]) and the multi-bit advice
correlation breaker (`adviceCB`, [ChattopadhyayGoyalLi2016], `arXiv:1505.00107v1`, §6.3, Alg. 2
`nmExt1` printed p. 31 / PDF p. 32, Lemma 6.9 printed pp. 30-32 / PDF pp. 31-33), instantiated with
the GUV09 strong seeded extractor (`guvExt`) and alternating extraction
(`Cslib.AffineDisperser.Li.altExtR`).

Both `flipFlop` and `adviceCB` (as well as `guvTruncExt`) are `noncomputable` information-theoretic
constructions paired with bit-for-bit executable bit-list evaluators (`guvTruncExtBits`,
`flipFlopBits`, `adviceCBBits`); polynomial-time explicitness (Turing-machine / Word-RAM runtime)
is not proved here and remains open under `#895` and `#3041`.

## Main definitions and results

* `guvTruncExt`, `guvTruncExt_eq`, `guvTruncExtBits`, `guvTruncExtBits_eq`,
  `isStrongExtractor_guvTruncExt`
* `FlipFlopParams`, `flipFlop`, `flipFlopBits`, `flipFlopBits_eq`, `flipFlop_close_uniform`
* `AdviceCBParams`, `adviceCB`, `adviceCBBits`, `adviceCBBits_eq`, `adviceCB_close_uniform`,
  `adviceCB_extract_close_uniform`, `AdviceCBParams.inLenY_le`, `AdviceCBParams.reqMinEntX_le`,
  `AdviceCBParams.guvSeedLen_le_seedWidth_all`

## References

* [ChattopadhyayGoyalLi2016], `arXiv:1505.00107v1`, §6.3 (printed pp. 28-32 / PDF pp. 29-33):
  Alg. 1 `2laExt` (printed p. 29 / PDF p. 30), Lemma 6.8 (printed pp. 28-30 / PDF pp. 29-31),
  Alg. 2 `nmExt1` (printed p. 31 / PDF p. 32), Lemma 6.9 (printed pp. 30-32 / PDF pp. 31-33).
* [Cohen2015] (flip-flop alternating-extraction primitive; bibliographic metadata only).
* [GuruswamiUmansVadhan2009], Thm. 1.5, [Vadhan2012], §6.3.4, [ChattopadhyayZuckerman2019].
* In-repo infrastructure: `Foundations.Data.BitString.List` (Bolton Bailey,
  Samuel Schlesinger), `Probability.Extractor.Basic` (Samuel Schlesinger, Christian Reitwiessner),
  `Probability.PMF.EventBind` (Samuel Schlesinger, Renfei Zhou), `Probability.PMF.Event`
  (Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger, Renfei Zhou), and transitive
  `Probability.PMF.Bind` / `Probability.PMF.Uniform` (Josha Dekker, Devon Tuma, Kexing Ying,
  Karn Seth, Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.Probability

open Finset Cslib.Probability.PMF Cslib.BitString
open scoped BigOperators NNReal

/-! ### 1. Seed-padded, output-sliced GUV09 strong extractor wrapper -/

private theorem minEntropy_map_zeroExtend_def_ge {α : Type} {n d : ℕ} (hd : d ≤ n) (p : PMF α)
    (f : α → BitString n) {lam : ℝ} (hk : (n : ℝ) - lam ≤ minEntropy (p.map f)) :
    (d : ℝ) - lam ≤ minEntropy (p.map fun a => zeroExtend (d' := d) (f a)) := by
  let e := (bitPrefixSplitEquiv (Nat.add_sub_of_le hd).symm).trans (Equiv.prodComm _ _)
  rw [show (p.map fun a => zeroExtend (d' := d) (f a)) = ((p.map f).map e).map Prod.snd from by
    simp only [PMF.map_comp]
    rfl]
  refine le_minEntropy_map_snd ((p.map f).map e)
    (le_trans ?_ (le_minEntropy_map_of_injOn (p.map f) e.injective.injOn hk))
  rw [BitString.logb_card, Nat.cast_sub hd]
  linarith

/-- Seed-padded, output-sliced GUV09 strong seeded extractor (`noncomputable`; matched bit-for-bit
by `guvTruncExtBits`). -/
noncomputable def guvTruncExt (inLen minEnt errBits seedCap outLen : ℕ)
    (x : BitString inLen) (s : BitString seedCap) : BitString outLen :=
  zeroExtend (d' := outLen) (guvExt ⟨inLen, min minEnt inLen, errBits⟩ x (zeroExtend s))
/-- Defining equation for `guvTruncExt`. -/
theorem guvTruncExt_eq (inLen minEnt errBits seedCap outLen : ℕ)
    (x : BitString inLen) (s : BitString seedCap) :
    guvTruncExt inLen minEnt errBits seedCap outLen x s =
      zeroExtend (d' := outLen) (guvExt ⟨inLen, min minEnt inLen, errBits⟩ x (zeroExtend s)) := by
  rfl
/-- Executable bit-list evaluator for `guvTruncExt`. -/
@[expose] def guvTruncExtBits (inLen minEnt errBits seedCap outLen : ℕ)
    (xBits sBits : List Bool) : List Bool :=
  listRow outLen 0 (guvExtBits ⟨inLen, min minEnt inLen, errBits⟩ xBits
    (listRow (guvSeedLen inLen errBits) 0 (listRow seedCap 0 sBits)))
@[simp, scoped grind =] theorem length_guvTruncExtBits (inLen minEnt errBits seedCap outLen : ℕ)
    (x s : List Bool) : (guvTruncExtBits inLen minEnt errBits seedCap outLen x s).length = outLen :=
  by simp [guvTruncExtBits]
/-- Bit-for-bit equality between `guvTruncExtBits` and `guvTruncExt` (unconditional). -/
theorem guvTruncExtBits_eq (inLen minEnt errBits seedCap outLen : ℕ)
    (x : BitString inLen) (s : BitString seedCap) :
    guvTruncExtBits inLen minEnt errBits seedCap outLen (List.ofFn x) (List.ofFn s) =
      List.ofFn (guvTruncExt inLen minEnt errBits seedCap outLen x s) := by
  have h := guvExtBits_eq ⟨inLen, min minEnt inLen, errBits⟩ x
    (zeroExtend (d' := guvSeedLen inLen errBits) s)
  dsimp only [GUVParams.seedLen] at h
  simp only [guvTruncExtBits, guvTruncExt, listRow_zero_ofFn, zeroExtend_self, h]
  rfl
/-- **Soundness of `guvTruncExt`**. -/
theorem isStrongExtractor_guvTruncExt {inLen minEnt errBits seedCap outLen : ℕ}
    (hk_lo : 4 * errBits + 2 ≤ minEnt)
    (hseed : guvSeedLen inLen errBits ≤ seedCap) (hout : 2 * outLen ≤ minEnt + 1) :
    IsStrongExtractor (guvTruncExt inLen minEnt errBits seedCap outLen) minEnt
      ((2 : ℝ)⁻¹ ^ errBits) := by
  intro source hsource
  have hk : minEnt ≤ inLen := Nat.cast_le.mp
    (hsource.trans ((minEntropy_le_logb_card source).trans_eq (BitString.logb_card inLen)))
  let g : GUVParams := ⟨inLen, min minEnt inLen, errBits⟩
  have hguv : IsStrongExtractor (guvExt g) minEnt ((2 : ℝ)⁻¹ ^ errBits) := by
    simpa [g, min_eq_left hk, GUVParams.err] using
      isStrongExtractor_guvExt g (Nat.min_le_right _ _) (by simpa [g, min_eq_left hk] using hk_lo)
  have hm : outLen ≤ g.outLen := by
    simp only [g, GUVParams.outLen, min_eq_left hk]
    omega
  exact ((hguv.comp_seedPrefix hseed).comp_outPrefix hm) source hsource

/-! ### 2. Single-bit flip-flop primitive (CGL16 Alg. 1 `2laExt`) -/

/-- Named parameter bundle for the single-bit flip-flop primitive `flipFlop` (CGL16 Alg. 1). -/
structure FlipFlopParams where
  /-- Bit-length `n_w` of the first source `X`. -/
  inLenX : ℕ
  /-- Bit-length `n_y` of the second source `Y`. -/
  inLenY : ℕ
  /-- Bit-length `n_q` of the running state `Q`. -/
  stateLen : ℕ
  /-- Common alternating-extraction seed/message width `m`. -/
  seedLen : ℕ
  /-- Sub-extractor error precision bits `ℓ_sub` (sub-error `2 ^ (-ℓ_sub)`). -/
  errBits : ℕ
  deriving DecidableEq

namespace FlipFlopParams
variable (p : FlipFlopParams)
/-- Min-entropy threshold for `extW` and `extQ`. -/
@[expose] def subMinEnt : ℕ := max (2 * p.seedLen) (4 * p.errBits + 2)
/-- Min-entropy threshold for `extY`. -/
@[expose] def minEntY : ℕ := max (2 * p.stateLen) (4 * p.errBits + 2)
/-- Per-sub-extractor statistical error `2 ^ (-errBits)`. -/
@[expose] noncomputable def subErr : ℝ := (2 : ℝ)⁻¹ ^ p.errBits
@[simp, scoped grind =] theorem subMinEnt_eq :
    p.subMinEnt = max (2 * p.seedLen) (4 * p.errBits + 2) := rfl
@[simp, scoped grind =] theorem minEntY_eq :
    p.minEntY = max (2 * p.stateLen) (4 * p.errBits + 2) := rfl
@[simp, scoped grind =] theorem subErr_eq : p.subErr = (2 : ℝ)⁻¹ ^ p.errBits := rfl
theorem two_mul_seedLen_le_subMinEnt : 2 * p.seedLen ≤ p.subMinEnt := le_max_left _ _
scoped grind_pattern two_mul_seedLen_le_subMinEnt => p.subMinEnt
theorem two_mul_stateLen_le_minEntY : 2 * p.stateLen ≤ p.minEntY := le_max_left _ _
scoped grind_pattern two_mul_stateLen_le_minEntY => p.minEntY
theorem subErr_pos : 0 < p.subErr := pow_pos (by norm_num) _
private noncomputable def extW : BitString p.inLenX → BitString p.seedLen → BitString p.seedLen :=
  guvTruncExt p.inLenX p.subMinEnt p.errBits p.seedLen p.seedLen
private noncomputable def extQ : BitString p.stateLen → BitString p.seedLen → BitString p.seedLen :=
  guvTruncExt p.stateLen p.subMinEnt p.errBits p.seedLen p.seedLen
private noncomputable def extY : BitString p.inLenY → BitString p.seedLen → BitString p.stateLen :=
  guvTruncExt p.inLenY p.minEntY p.errBits p.seedLen p.stateLen
private noncomputable def altBit (x : BitString p.inLenX) (q : BitString p.stateLen) (b : Bool) :
    BitString p.seedLen × BitString p.seedLen :=
  (Cslib.AffineDisperser.Li.altExtR p.extW p.extQ x q (zeroExtend q) (if b then 1 else 0), 0)
end FlipFlopParams

private noncomputable def flipFlopHalf (p : FlipFlopParams) (x : BitString p.inLenX)
    (y : BitString p.inLenY) (q : BitString p.stateLen) (b : Bool) : BitString p.stateLen :=
  p.extY y (Cslib.AffineDisperser.Li.altExtR p.extW p.extQ x q (zeroExtend (d' := p.seedLen) q)
    (if b then 1 else 0))
/-- **Single-bit flip-flop primitive (`flipFlop`)** ([ChattopadhyayGoyalLi2016],
`arXiv:1505.00107v1`, §6.3, Alg. 1 `2laExt`, printed p. 29 / PDF p. 30; inspired by [Cohen2015]).
`noncomputable` information-theoretic construction matched bit-for-bit by `flipFlopBits`. -/
noncomputable def flipFlop (p : FlipFlopParams) (x : BitString p.inLenX)
    (y : BitString p.inLenY) (q : BitString p.stateLen) (b : Bool) : BitString p.stateLen :=
  flipFlopHalf p x y (flipFlopHalf p x y q b) (!b)
/-- Executable bit-list evaluator for one half-step of `flipFlop`. -/
@[expose] def flipFlopHalfBits (p : FlipFlopParams)
    (xBits yBits qBits : List Bool) (b : Bool) : List Bool :=
  let r1 := guvTruncExtBits p.inLenX p.subMinEnt p.errBits p.seedLen p.seedLen xBits
    (listRow p.seedLen 0 qBits)
  let r := if b then guvTruncExtBits p.inLenX p.subMinEnt p.errBits p.seedLen p.seedLen xBits
    (guvTruncExtBits p.stateLen p.subMinEnt p.errBits p.seedLen p.seedLen qBits r1) else r1
  guvTruncExtBits p.inLenY p.minEntY p.errBits p.seedLen p.stateLen yBits r
/-- Executable bit-list evaluator for `flipFlop`. -/
@[expose] def flipFlopBits (p : FlipFlopParams)
    (xBits yBits qBits : List Bool) (b : Bool) : List Bool :=
  flipFlopHalfBits p xBits yBits (flipFlopHalfBits p xBits yBits qBits b) (!b)
@[simp, scoped grind =] theorem length_flipFlopHalfBits (p : FlipFlopParams) (x y q : List Bool)
    (b : Bool) : (flipFlopHalfBits p x y q b).length = p.stateLen := by simp [flipFlopHalfBits]
@[simp, scoped grind =] theorem length_flipFlopBits (p : FlipFlopParams) (x y q : List Bool)
    (b : Bool) : (flipFlopBits p x y q b).length = p.stateLen := by simp [flipFlopBits]
private theorem flipFlopHalfBits_eq (p : FlipFlopParams) (x : BitString p.inLenX)
    (y : BitString p.inLenY) (q : BitString p.stateLen) (b : Bool) :
    flipFlopHalfBits p (List.ofFn x) (List.ofFn y) (List.ofFn q) b =
      List.ofFn (flipFlopHalf p x y q b) := by
  simp only [flipFlopHalfBits, flipFlopHalf, listRow_zero_ofFn, guvTruncExtBits_eq]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Cslib.AffineDisperser.Li.altExtR,
    Cslib.AffineDisperser.Li.altExt, FlipFlopParams.extW, FlipFlopParams.extQ,
    FlipFlopParams.extY, guvTruncExtBits_eq]
/-- Bit-for-bit equality between `flipFlopBits` and `flipFlop` (unconditional). -/
theorem flipFlopBits_eq (p : FlipFlopParams) (x : BitString p.inLenX) (y : BitString p.inLenY)
    (q : BitString p.stateLen) (b : Bool) :
    flipFlopBits p (List.ofFn x) (List.ofFn y) (List.ofFn q) b =
      List.ofFn (flipFlop p x y q b) := by
  rw [flipFlopBits, flipFlop, flipFlopHalfBits_eq, flipFlopHalfBits_eq]

/-! ### 3. Tracked conditioning-state wrapper atop shared `CondState` -/

section FlipEngine
open Cslib.AffineDisperser.Li
private theorem logb_inv_subErr (p : FlipFlopParams) : Real.logb 2 p.subErr⁻¹ = p.errBits := by
  rw [FlipFlopParams.subErr, inv_pow, inv_inv, Real.logb_two_pow]
private theorem logb_fin_bitPair (r m : ℕ) :
    Real.logb 2 (Fintype.card (Fin r → BitString m × BitString m)) = 2 * (r : ℝ) * m := by
  nlinarith [logb_card_fin_fun r (BitString m × BitString m),
    logb_card_prod (BitString m) (BitString m), BitString.logb_card m]
private structure FlipFlopValid (p : FlipFlopParams) : Prop where
  extW : IsStrongExtractor p.extW p.subMinEnt p.subErr
  extQ : IsStrongExtractor p.extQ p.subMinEnt p.subErr
  extY : IsStrongExtractor p.extY p.minEntY p.subErr
  seed_le : p.seedLen ≤ p.stateLen
private theorem flipFlopValid_of_bounds (p : FlipFlopParams)
    (hQ : p.subMinEnt ≤ p.stateLen)
    (hsX : guvSeedLen p.inLenX p.errBits ≤ p.seedLen)
    (hsQ : guvSeedLen p.stateLen p.errBits ≤ p.seedLen)
    (hsY : guvSeedLen p.inLenY p.errBits ≤ p.seedLen) : FlipFlopValid p :=
  ⟨isStrongExtractor_guvTruncExt (le_max_right _ _) hsX
      (Nat.le_succ_of_le p.two_mul_seedLen_le_subMinEnt),
    isStrongExtractor_guvTruncExt (le_max_right _ _) hsQ
      (Nat.le_succ_of_le p.two_mul_seedLen_le_subMinEnt),
    isStrongExtractor_guvTruncExt (le_max_right _ _) hsY
      (Nat.le_succ_of_le p.two_mul_stateLen_le_minEntY),
    (Nat.le_mul_of_pos_left p.seedLen two_pos).trans (p.two_mul_seedLen_le_subMinEnt.trans hQ)⟩

private structure TrackedState {α β : Type} {nW nY : ℕ} (PX₀ : PMF α) (PY₀ : PMF β)
    (projX : α → BitString nW) (projY : β → BitString nY) (T : Type) [Fintype T] where
  base : CondState α β T
  obs : α → β → T
  kX : ℝ
  kY : ℝ
  hjoint : base.joint = CondState.realJoint PX₀ PY₀ obs
  hX : ∀ τ ∈ base.good, τ ∈ base.μ.support → kX ≤ minEntropy ((base.PX τ).map projX)
  hY : ∀ τ ∈ base.good, τ ∈ base.μ.support → kY ≤ minEntropy ((base.PY τ).map projY)

namespace TrackedState
variable {α β T L : Type} [Fintype T] {nW nY : ℕ} {PX₀ : PMF α} {PY₀ : PMF β}
  {projX : α → BitString nW} {projY : β → BitString nY}

private noncomputable def init (PX₀ : PMF α) (PY₀ : PMF β) (projX : α → BitString nW)
    (projY : β → BitString nY) (kX kY : ℝ)
    (hX : kX ≤ minEntropy (PX₀.map projX)) (hY : kY ≤ minEntropy (PY₀.map projY)) :
    TrackedState PX₀ PY₀ projX projY Unit :=
  ⟨CondState.init PX₀ PY₀, fun _ _ => (), kX, kY, CondState.init_joint PX₀ PY₀,
    fun _ _ _ => hX, fun _ _ _ => hY⟩
private noncomputable def swap (S : TrackedState PX₀ PY₀ projX projY T) :
    TrackedState PY₀ PX₀ projY projX T :=
  ⟨S.base.swap, fun y x => S.obs x y, S.kY, S.kX, by
    rw [CondState.swap_joint, S.hjoint]
    dsimp only [CondState.realJoint]
    pmf_swap, S.hY, S.hX⟩
section Cond
variable [Fintype L]
private noncomputable def condY (S : TrackedState PX₀ PY₀ projX projY T)
    (leak : T → β → L) {δ : ℝ} (hδ : 0 < δ) : TrackedState PX₀ PY₀ projX projY (T × L) :=
  ⟨S.base.condY leak hδ.le, fun x y => (S.obs x y, leak (S.obs x y) y), S.kX,
    S.kY - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹, by
      rw [CondState.condY_joint, S.hjoint]
      simp only [CondState.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def],
    fun _ hG hS => S.base.condY_minEntropy_X leak hδ.le projX S.hX hG hS,
    fun _ hG hS => S.base.condY_minEntropy_Y leak hδ projY S.hY hG hS⟩
private noncomputable def condX (S : TrackedState PX₀ PY₀ projX projY T)
    (leak : T → α → L) {δ : ℝ} (hδ : 0 < δ) :
    TrackedState PX₀ PY₀ projX projY (T × L) := (S.swap.condY leak hδ).swap
private theorem hY_of_le (S : TrackedState PX₀ PY₀ projX projY T) {c : ℝ} (hc : c ≤ S.kY) :
    ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support → c ≤ minEntropy ((S.base.PY τ).map projY) :=
  fun τ hG hS => hc.trans (S.hY τ hG hS)
@[local simp] private theorem condY_kX (S : TrackedState PX₀ PY₀ projX projY T) (l : T → β → L)
    {δ : ℝ} (h : 0 < δ) : (S.condY l h).kX = S.kX := rfl
@[local simp] private theorem condX_kY (S : TrackedState PX₀ PY₀ projX projY T) (l : T → α → L)
    {δ : ℝ} (h : 0 < δ) : (S.condX l h).kY = S.kY := rfl
@[local simp] private theorem condY_kY (S : TrackedState PX₀ PY₀ projX projY T) (l : T → β → L)
    {δ : ℝ} (h : 0 < δ) :
    (S.condY l h).kY = S.kY - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ := rfl
@[local simp] private theorem condX_kX (S : TrackedState PX₀ PY₀ projX projY T) (l : T → α → L)
    {δ : ℝ} (h : 0 < δ) :
    (S.condX l h).kX = S.kX - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ := rfl
end Cond
section PingPong
variable {Out EY EX : Type} {nQ m1 m2 : ℕ} [Fintype EY] [Fintype EX]
  [Fintype Out] [Nonempty Out]
  (pY : T → β → BitString nQ) {ext1 : BitString nW → BitString m1 → BitString m2}
  {ext2 : BitString nQ → BitString m2 → Out} {k1 k2 ε1 ε2 δ : ℝ}
  (sY : T → β → BitString m1) (eY : T → β → EY) (eX : T × (BitString m1 × EY) → α → EX)
private noncomputable abbrev ppStep (S : TrackedState PX₀ PY₀ projX projY T)
    (sY : T → β → BitString m1) (eY : T → β → EY)
    (ext1 : BitString nW → BitString m1 → BitString m2)
    (eX : T × (BitString m1 × EY) → α → EX) {δ : ℝ} (hδ : 0 < δ) :
    TrackedState PX₀ PY₀ projX projY ((T × (BitString m1 × EY)) × (BitString m2 × EX)) :=
  (S.condY (fun τ y => (sY τ y, eY τ y)) hδ).condX
    (fun p1 x => (ext1 (projX x) p1.2.1, eX p1 x)) hδ
private theorem ppStep_bad (S : TrackedState PX₀ PY₀ projX projY T) (hδ : 0 < δ) :
    (S.ppStep sY eY ext1 eX hδ).base.bad = S.base.bad + 2 * δ :=
  (add_assoc S.base.bad δ δ).trans (congrArg (S.base.bad + ·) (two_mul δ).symm)
private theorem ppStep_kX [Nonempty EX] (S : TrackedState PX₀ PY₀ projX projY T) (hδ : 0 < δ) :
    (S.ppStep sY eY ext1 eX hδ).kX =
      S.kX - m2 - Real.logb 2 (Fintype.card EX) - Real.logb 2 δ⁻¹ := by
  simp only [ppStep, condX_kX, condY_kX, logb_card_prod, BitString.logb_card]
  ring
private theorem ppStep_kY [Nonempty EY] (S : TrackedState PX₀ PY₀ projX projY T) (hδ : 0 < δ) :
    (S.ppStep sY eY ext1 eX hδ).kY =
      S.kY - m1 - Real.logb 2 (Fintype.card EY) - Real.logb 2 δ⁻¹ := by
  simp only [ppStep, condX_kY, condY_kY, logb_card_prod, BitString.logb_card]
  ring
private theorem ppStep_err [Finite α] [Nonempty EY] (S : TrackedState PX₀ PY₀ projX projY T)
    (hε2 : 0 ≤ ε2) (hδ : 0 < δ) (hext2 : IsStrongExtractor ext2 k2 ε2)
    (hY : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      k2 + m1 + Real.logb 2 (Fintype.card EY) + Real.logb 2 δ⁻¹ ≤
        minEntropy ((S.base.PY τ).map (pY τ)))
    {B1 : ℝ} (h1 : (S.condY (fun τ y => (sY τ y, eY τ y)) hδ).base.seedErrX
      (fun p1 x => ext1 (projX x) p1.2.1) ≤ B1) :
    (S.ppStep sY eY ext1 eX hδ).base.seedErrY (fun p y => ext2 (pY p.1.1 y) p.2.1) ≤ B1 + ε2 := by
  let _ := Fintype.ofFinite α
  let lY (τ : T) (y : β) := (sY τ y, eY τ y)
  let lX (p1 : T × (BitString m1 × EY)) (x : α) := (ext1 (projX x) p1.2.1, eX p1 x)
  refine ((S.base.condY lY hδ.le).swap.condY_seedErrX_le_of_dist (fun p1 => pY p1.1) lX
    (fun p2 z => ext2 z p2.2.1) hδ.le hε2 fun p1 hG hS =>
      dist_strongExtractor_nearUniform_seed_le hext2 (by
        have h := minEntropy_map_conditionalSnd_ge_of_apply_ge
          ((S.base.PY p1.1).map fun y => (lY p1.1 y, y)) (pY p1.1) hδ
          (by simpa only [PMF.map_comp, Function.comp_def] using
            hY p1.1 hG.1 (S.base.condY_fst_mem_support lY hδ.le hS))
          (by simpa only [map_fst_map_prodMk] using hG.2)
        rw [logb_card_prod, BitString.logb_card] at h
        dsimp only [CondState.condY, CondState.swap]
        linarith) _ _).trans (by
    dsimp only [TrackedState.condY] at h1
    change (S.base.condY lY hδ.le).seedErrX (fun p1 x => ext1 (projX x) p1.2.1) + ε2 ≤ B1 + ε2
    linarith)
open Classical in
private theorem ppStep_near [Finite α] [Finite β] [Nonempty EY] [Nonempty EX]
    (S : TrackedState PX₀ PY₀ projX projY T) (hε2 : 0 ≤ ε2) (hδ : 0 < δ)
    (hext2 : IsStrongExtractor ext2 k2 ε2)
    (hY : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      k2 + m1 + Real.logb 2 (Fintype.card EY) + Real.logb 2 δ⁻¹ ≤
        minEntropy ((S.base.PY τ).map (pY τ)))
    (hε1 : 0 ≤ ε1) (hext1 : IsStrongExtractor ext1 k1 ε1) (hkX : k1 ≤ S.kX) :
    let S' := S.ppStep sY eY ext1 eX hδ
    S'.base.bad = S.base.bad + 2 * δ ∧
    S'.kX = S.kX - m2 - Real.logb 2 (Fintype.card EX) - Real.logb 2 δ⁻¹ ∧
    S'.kY = S.kY - m1 - Real.logb 2 (Fintype.card EY) - Real.logb 2 δ⁻¹ ∧
    S'.base.seedErrY (fun p y => ext2 (pY p.1.1 y) p.2.1) ≤ S.base.seedErrY sY + ε1 + ε2 := by
  let _ := Fintype.ofFinite β
  refine ⟨ppStep_bad .., ppStep_kX .., ppStep_kY .., ppStep_err _ _ _ _ S hε2 hδ hext2 hY ?_⟩
  simpa only [TrackedState.condY, CondState.seedErrY] using S.base.condY_seedErrX_le_of_dist
    (fun _ => projX) (fun τ y => (sY τ y, eY τ y)) (fun p1 z => ext1 z p1.2.1) hδ.le hε1
    fun τ hG hS =>
      dist_strongExtractor_nearUniform_seed_le hext1 (hkX.trans (S.hX τ hG hS)) (S.base.PY τ) _
private theorem ppStep_weak [Finite α] [Finite β] [Nonempty EY] [Nonempty EX] {nS : ℕ}
    (S : TrackedState PX₀ PY₀ projX projY T) (hε2 : 0 ≤ ε2) (hδ : 0 < δ)
    (hext2 : IsStrongExtractor ext2 k2 ε2)
    (hY : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      k2 + m1 + Real.logb 2 (Fintype.card EY) + Real.logb 2 δ⁻¹ ≤
        minEntropy ((S.base.PY τ).map (pY τ)))
    {lam : ℝ} (hε1 : 0 ≤ ε1) (hext1 : IsStrongExtractor ext1 k1 ε1) (hkX : k1 ≤ S.kX)
    (qY : T → β → BitString nS) (hd : m1 ≤ nS)
    (hSeed : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      (nS : ℝ) - lam ≤ minEntropy ((S.base.PY τ).map (qY τ))) :
    let S' := S.ppStep (fun τ y => zeroExtend (qY τ y)) eY ext1 eX hδ
    S'.base.bad = S.base.bad + 2 * δ ∧
    S'.kX = S.kX - m2 - Real.logb 2 (Fintype.card EX) - Real.logb 2 δ⁻¹ ∧
    S'.kY = S.kY - m1 - Real.logb 2 (Fintype.card EY) - Real.logb 2 δ⁻¹ ∧
    S'.base.seedErrY (fun p y => ext2 (pY p.1.1 y) p.2.1) ≤ (2 : ℝ) ^ lam * ε1 + ε2 := by
  let _ := Fintype.ofFinite β
  refine ⟨ppStep_bad .., ppStep_kX .., ppStep_kY ..,
    ppStep_err pY (fun τ y => zeroExtend (qY τ y)) eY eX S hε2 hδ hext2 hY ?_⟩
  refine (S.base.condY_seedErrX_le_of_dist (fun _ => projX)
    (fun τ y => (zeroExtend (qY τ y), eY τ y)) (fun p1 z => ext1 z p1.2.1) hδ.le
    (f := fun _ => 0) (c := (2 : ℝ) ^ lam * ε1) (by positivity) fun τ hG hS => by
      have hpow : (Fintype.card (BitString m1) : ℝ) * (2 : ℝ) ^ (-((m1 : ℝ) - lam)) =
          (2 : ℝ) ^ lam := by
        rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, neg_sub, sub_eq_add_neg,
          Real.rpow_add two_pos, Real.rpow_neg zero_le_two, Real.rpow_natCast,
          mul_comm ((2 : ℝ) ^ lam), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [zero_add, ← hpow]
      exact dist_strongExtractor_weakSeed_le hext1 (hkX.trans (S.hX τ hG hS)) (S.base.PY τ) _
        (minEntropy_map_zeroExtend_def_ge hd _ _ (hSeed τ hG hS))).trans_eq (by simp)
private noncomputable abbrev ppWeakPar {r nS m1 m2 : ℕ} (S : TrackedState PX₀ PY₀ projX projY T)
    (qY : T → β → BitString nS) (qY' : T → β → Fin r → BitString nS)
    (projX' : Fin r → α → BitString nW) (ext1 : BitString nW → BitString m1 → BitString m2)
    {δ : ℝ} (hδ : 0 < δ) := S.ppStep (fun τ y => zeroExtend (d' := m1) (qY τ y))
    (fun τ y j => zeroExtend (d' := m1) (qY' τ y j)) ext1
    (fun p1 x j => ext1 (projX' j x) (p1.2.2 j)) hδ
private theorem ppWeakPar_spec [Finite α] [Finite β] {r nS m1 m2 : ℕ}
    (S : TrackedState PX₀ PY₀ projX projY T) (qY : T → β → BitString nS)
    (qY' : T → β → Fin r → BitString nS) (projX' : Fin r → α → BitString nW)
    (ext1 : BitString nW → BitString m1 → BitString m2) {ext2 : BitString nS → BitString m2 → Out}
    {k1 k2 ε1 ε2 δ lam : ℝ} (hε2 : 0 ≤ ε2) (hδ : 0 < δ) (hext2 : IsStrongExtractor ext2 k2 ε2)
    (hY : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      k2 + ((r : ℝ) + 1) * m1 + Real.logb 2 δ⁻¹ ≤ minEntropy ((S.base.PY τ).map (qY τ)))
    (hε1 : 0 ≤ ε1) (hext1 : IsStrongExtractor ext1 k1 ε1) (hkX : k1 ≤ S.kX) (hd : m1 ≤ nS)
    (hSeed : ∀ τ ∈ S.base.good, τ ∈ S.base.μ.support →
      (nS : ℝ) - lam ≤ minEntropy ((S.base.PY τ).map (qY τ))) :
    let S' := S.ppWeakPar qY qY' projX' ext1 hδ
    S'.base.bad = S.base.bad + 2 * δ ∧ S'.kX = S.kX - ((r : ℝ) + 1) * m2 - Real.logb 2 δ⁻¹ ∧
    S'.kY = S.kY - ((r : ℝ) + 1) * m1 - Real.logb 2 δ⁻¹ ∧
    S'.base.seedErrY (fun p y => ext2 (qY p.1.1 y) p.2.1) ≤ (2 : ℝ) ^ lam * ε1 + ε2 := by
  have ⟨hb, hx, hy, hs⟩ := S.ppStep_weak qY (fun τ y j => zeroExtend (d' := m1) (qY' τ y j))
    (fun p1 x j => ext1 (projX' j x) (p1.2.2 j)) hε2 hδ hext2 (fun τ hG hS => le_trans (by
      rw [logb_card_fin_bitString]
      linarith) (hY τ hG hS)) hε1 hext1 hkX qY hd hSeed
  exact ⟨hb, by linarith [hx, logb_card_fin_bitString r m2],
    by linarith [hy, logb_card_fin_bitString r m1], hs⟩
end PingPong
end TrackedState

/-! ### 4. Bundled flip-flop checkpoints and transitions -/

private structure FlipCheck {α β : Type} {nW nY nQ r : ℕ} (PX₀ : PMF α) (PY₀ : PMF β)
    (projX : α → BitString nW) (projY : β → BitString nY)
    (evalQ : α → β → BitString nQ) (evalQ' : α → β → Fin r → BitString nQ)
    (T : Type) [Fintype T] where
  S : TrackedState PX₀ PY₀ projX projY T
  Q : T → β → BitString nQ
  Q' : T → β → Fin r → BitString nQ
  qFix : T → Fin r → BitString nQ
  G : Finset (Fin r)
  hSup : ∀ τ ∈ S.base.μ.support, ∀ x ∈ (S.base.PX τ).support, ∀ y ∈ (S.base.PY τ).support,
    Q τ y = evalQ x y ∧ (∀ j, Q' τ y j = evalQ' x y j) ∧ ∀ j ∈ G, Q' τ y j = qFix τ j

private theorem heavy_prob_le_four_dist {n : ℕ} (P : PMF (BitString n)) :
    ((P.map fun q => decide ((P q).toReal ≤ 2 * (Fintype.card (BitString n) : ℝ)⁻¹)) false).toReal ≤
      4 * dist P (PMF.uniformOfFintype (BitString n)) := by
  classical
  set u : ℝ := (Fintype.card (BitString n) : ℝ)⁻¹
  have hu : 0 < u := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  rw [map_apply_toReal, dist_eq, mul_div_left_comm, show (4 : ℝ) / 2 = 2 by norm_num,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [PMF.uniformOfFintype_apply_toReal]
  by_cases hq : (P q).toReal ≤ 2 * u
  · simp [hq, abs_nonneg]
  · simp only [hq, decide_false, ↓reduceIte]
    rw [show (Fintype.card (BitString n) : ℝ)⁻¹ = u from rfl,
      abs_of_pos (by linarith : 0 < (P q).toReal - u)]
    linarith
private theorem minEntropy_condLight_ge {n : ℕ} (P : PMF (BitString n))
    (ht : 1 / 2 ≤ ((P.map fun q =>
      decide ((P q).toReal ≤ 2 * (Fintype.card (BitString n) : ℝ)⁻¹)) true).toReal) :
    (n : ℝ) - 2 ≤ minEntropy (conditionalSnd (P.map fun q =>
      (decide ((P q).toReal ≤ 2 * (Fintype.card (BitString n) : ℝ)⁻¹), q)) true) := by
  set u : ℝ := (Fintype.card (BitString n) : ℝ)⁻¹
  rw [le_minEntropy_iff]
  intro q
  rw [conditionalSnd_map_prodMk_apply P _ (fun h0 => by linarith [h0 ▸ ht, ENNReal.toReal_zero]),
    ENNReal.toReal_div]
  by_cases hq : (P q).toReal ≤ 2 * u
  · simp only [hq, decide_true, ↓reduceIte]
    refine ((div_le_div_of_nonneg_right hq (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ht)).trans_eq ?_
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_two, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
    simp only [u, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · simp [hq, Real.rpow_nonneg zero_le_two]
section FlipCheckSec
variable {α β T : Type} [Fintype T] {nW nY nQ r : ℕ} {PX₀ : PMF α} {PY₀ : PMF β}
  {projX : α → BitString nW} {projY : β → BitString nY}
  {evalQ : α → β → BitString nQ} {evalQ' : α → β → Fin r → BitString nQ}
private theorem FlipCheck.condLight (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T)
    {η : ℝ} (hη : C.S.base.seedErrY C.Q ≤ η) :
    ∃ (T' : Type) (_ : Fintype T') (C' : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T'),
      C'.G = C.G ∧ C'.S.kX = C.S.kX ∧ C'.S.kY = C.S.kY - 1 ∧
      C'.S.base.bad ≤ C.S.base.bad + 8 * η ∧
      ∀ τ ∈ C'.S.base.good, τ ∈ C'.S.base.μ.support →
        (nQ : ℝ) - 2 ≤ minEntropy ((C'.S.base.PY τ).map (C'.Q τ)) := by
  classical
  let isL (τ : T) (q : BitString nQ) : Bool :=
    decide (((C.S.base.PY τ).map (C.Q τ) q).toReal ≤ 2 * (Fintype.card (BitString nQ) : ℝ)⁻¹)
  let light (τ : T) (y : β) : Bool := isL τ (C.Q τ y)
  let ν (τ : T) : PMF Bool := (C.S.base.PY τ).map (light τ)
  have hν (τ : T) : ν τ = ((C.S.base.PY τ).map (C.Q τ)).map (isL τ) := by
    simp only [ν, light, PMF.map_comp, Function.comp_def]
  let S0 := C.S.condY light one_pos
  let good' : Set (T × Bool) :=
    {p | p.1 ∈ C.S.base.good ∧ p.2 = true ∧ 1 / 2 ≤ ((ν p.1) true).toReal}
  have hsub : ∀ p ∈ good', p ∈ S0.base.good := fun p hp =>
    ⟨hp.1, by simpa only [S0, TrackedState.condY, CondState.condY, ν, hp.2.1, Fintype.card_bool,
      Nat.cast_ofNat] using hp.2.2⟩
  have hbad' : (S0.base.μ.toOuterMeasure good'ᶜ).toReal ≤
      C.S.base.bad + 8 * C.S.base.seedErrY C.Q := by
    refine le_trans ?_ (add_le_add C.S.base.hbad le_rfl)
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
      CondState.seedErrY, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hsum1 : ((ν τ) true).toReal + ((ν τ) false).toReal = 1 := by
      simpa only [Fintype.sum_bool] using PMF.sum_toReal (ν τ)
    have hfalse := hν τ ▸ heavy_prob_le_four_dist ((C.S.base.PY τ).map (C.Q τ))
    rw [Fintype.sum_bool]
    simp only [S0, TrackedState.condY, CondState.condY, bind_map_prodMk_apply, ENNReal.toReal_mul]
    by_cases hG : τ ∈ C.S.base.good
    · by_cases ht : 1 / 2 ≤ ((ν τ) true).toReal <;>
        simp only [good', Set.mem_compl_iff, Set.mem_ofPred_eq, hG, ht, and_self,
          and_false, Bool.false_eq_true, false_and, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, zero_add] <;>
        nlinarith [ENNReal.toReal_nonneg (a := C.S.base.μ τ),
          ENNReal.toReal_nonneg (a := (ν τ) false)]
    · simp only [good', Set.mem_compl_iff, Set.mem_ofPred_eq, hG, false_and, not_false_eq_true,
        ↓reduceIte, mul_zero, add_zero, ← mul_add]
      nlinarith [ENNReal.toReal_nonneg (a := C.S.base.μ τ)]
  exact ⟨T × Bool, inferInstance, ⟨⟨⟨S0.base.μ, S0.base.PX, S0.base.PY, good',
      C.S.base.bad + 8 * η, hbad'.trans (by linarith)⟩, S0.obs, S0.kX, S0.kY, S0.hjoint,
      fun p hG => S0.hX p (hsub p hG), fun p hG => S0.hY p (hsub p hG)⟩,
      fun p => C.Q p.1, fun p => C.Q' p.1, fun p => C.qFix p.1,
      C.G, fun ⟨τ, b⟩ hp x hx y hy => by
        obtain ⟨h0, hx0, hy0, _⟩ := C.S.base.condY_support light one_pos.le hp hx hy
        exact C.hSup τ h0 x hx0 y hy0⟩,
    rfl, rfl, by simp [S0, TrackedState.condY_kY], le_rfl, fun p hp _ => by
      simpa only [S0, TrackedState.condY, CondState.condY, hp.2.1, light, isL,
        map_conditionalSnd_eq, PMF.map_comp, Function.comp_def] using
        minEntropy_condLight_ge ((C.S.base.PY p.1).map (C.Q p.1)) (hν p.1 ▸ hp.2.2)⟩
private theorem FlipCheck.readoutY_real_le (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T)
    (hUniv : C.G = Finset.univ) {η : ℝ} (hη : C.S.base.seedErrY C.Q ≤ η) :
    dist (PX₀.bind fun x => PY₀.map fun y => (evalQ' x y, evalQ x y))
      ((PX₀.bind fun x => PY₀.map fun y => evalQ' x y).bind fun q' =>
        (PMF.uniformOfFintype (BitString nQ)).map (q', ·)) ≤ C.S.base.bad + η :=
  (C.S.base.realJoint_readout_le C.S.hjoint (fun ⟨τ, _, y⟩ => (C.qFix τ, C.Q τ y))
      (fun x y => (evalQ' x y, evalQ x y)) (fun τ hτ x hx y hy =>
        let ⟨hQ, hQ', hF⟩ := C.hSup τ hτ x hx y hy
        Prod.ext (funext fun j => (hF j (hUniv ▸ Finset.mem_univ j)).symm.trans (hQ' j)) hQ)
      (C.S.base.readoutY_dist_le C.Q C.qFix)).trans (by linarith)
end FlipCheckSec

section FlipSteps
variable {α β T : Type} [Fintype T] {r : ℕ} (p : FlipFlopParams) {PX₀ : PMF α} {PY₀ : PMF β}
  {projX : α → BitString p.inLenX} (projX' : Fin r → α → BitString p.inLenX)
  {projY : β → BitString p.inLenY} (projY' : Fin r → β → BitString p.inLenY)
  {evalQ : α → β → BitString p.stateLen} {evalQ' : α → β → Fin r → BitString p.stateLen}

private theorem FlipCheck.preFixG (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T)
    (b' : Fin r → Bool) {lam : ℝ}
    (hQ : ∀ τ ∈ C.S.base.good, τ ∈ C.S.base.μ.support →
      (p.stateLen : ℝ) - lam ≤ minEntropy ((C.S.base.PY τ).map (C.Q τ))) :
    ∃ (T1 : Type) (_ : Fintype T1) (S1 : TrackedState PX₀ PY₀ projX projY T1)
      (Q1 : T1 → β → BitString p.stateLen) (Q1' : T1 → β → Fin r → BitString p.stateLen)
      (rr1 : T1 → Fin r → BitString p.seedLen),
      S1.base.bad = C.S.base.bad + p.subErr ∧
      S1.kX = C.S.kX - 2 * (r : ℝ) * p.seedLen - p.errBits ∧ S1.kY = C.S.kY ∧
      (∀ τ ∈ S1.base.good, τ ∈ S1.base.μ.support →
        (p.stateLen : ℝ) - lam ≤ minEntropy ((S1.base.PY τ).map (Q1 τ))) ∧
      (∀ τ ∈ S1.base.μ.support, ∀ x ∈ (S1.base.PX τ).support, ∀ y ∈ (S1.base.PY τ).support,
        Q1 τ y = evalQ x y ∧ (∀ j, Q1' τ y j = evalQ' x y j) ∧
        ∀ j ∈ C.G, rr1 τ j = altExtR p.extW p.extQ (projX' j x) (evalQ' x y j)
          (zeroExtend (evalQ' x y j)) (if b' j then 1 else 0)) := by
  let leak (τ : T) (x : α) (j : Fin r) :=
    if j ∈ C.G then p.altBit (projX' j x) (C.qFix τ j) (b' j) else (0, 0)
  refine ⟨_, inferInstance, C.S.condX leak p.subErr_pos, fun p1 => C.Q p1.1, fun p1 => C.Q' p1.1,
    fun p1 j => (p1.2 j).1, rfl, by rw [TrackedState.condX_kX, logb_fin_bitPair, logb_inv_subErr],
    rfl, fun p1 hG hS => hQ p1.1 hG.1 (C.S.base.swap.condY_fst_mem_support leak p.subErr_pos.le hS),
    fun p1 hp x hx y hy =>
      let ⟨h0, hx0, hy0, hov⟩ := C.S.base.condX_support leak p.subErr_pos.le hp hx hy
      let ⟨hQ0, hQ0', hF0⟩ := C.hSup p1.1 h0 x hx0 y hy0
      ⟨hQ0, hQ0', fun j hj => by
        simp [← hov, leak, FlipFlopParams.altBit, hj, (hF0 j hj).symm.trans (hQ0' j)]⟩⟩
variable [Finite α] [Finite β]
private theorem halfFlip0_step (hv : FlipFlopValid p)
    (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T) (b' : Fin r → Bool) {lam : ℝ}
    (hQ : ∀ τ ∈ C.S.base.good, τ ∈ C.S.base.μ.support →
      (p.stateLen : ℝ) - lam ≤ minEntropy ((C.S.base.PY τ).map (C.Q τ)))
    (hKX : (p.subMinEnt : ℝ) ≤ C.S.kX - 2 * (r : ℝ) * p.seedLen - p.errBits)
    (hKY : (p.minEntY : ℝ) ≤ C.S.kY - p.seedLen - (r : ℝ) * p.stateLen - p.errBits) :
    ∃ (T' : Type) (_ : Fintype T') (C' : FlipCheck PX₀ PY₀ projX projY
        (fun x y => flipFlopHalf p (projX x) (projY y) (evalQ x y) false)
        (fun x y j => flipFlopHalf p (projX' j x) (projY' j y) (evalQ' x y j) (b' j)) T'),
      C'.G = C.G ∧ C'.S.base.bad ≤ C.S.base.bad + 3 * p.subErr ∧
      C'.S.kX = C.S.kX - (4 * (r : ℝ) + 1) * p.seedLen - 2 * p.errBits ∧
      C'.S.kY = C.S.kY - p.seedLen - (r : ℝ) * p.stateLen - p.errBits ∧
      C'.S.base.seedErrY C'.Q ≤ ((2 : ℝ) ^ lam + 1) * p.subErr := by
  obtain ⟨T1, _, S1, Q1, Q1', rr1, hbad1, hkX1, hkY1, hS1Q, hsup1⟩ := C.preFixG p projX' b' hQ
  let eY (τ : T1) (y : β) (j : Fin r) :=
    if j ∈ C.G then p.extY (projY' j y) (rr1 τ j) else Q1' τ y j
  let eX (p1 : T1 × (BitString p.seedLen × (Fin r → BitString p.stateLen))) (x : α) (j : Fin r) :=
    if j ∈ C.G then (0, 0) else p.altBit (projX' j x) (p1.2.2 j) (b' j)
  have ⟨hbad3, hkX3, hkY3, hserr3⟩ := S1.ppStep_weak (fun _ => projY) eY eX p.subErr_pos.le
    p.subErr_pos hv.extY (S1.hY_of_le (by
      rw [logb_card_fin_bitString, logb_inv_subErr, hkY1]
      linarith)) p.subErr_pos.le hv.extW (hkX1 ▸ hKX) Q1 hv.seed_le hS1Q
  exact ⟨_, inferInstance, ⟨S1.ppStep (fun τ y => zeroExtend (Q1 τ y)) eY p.extW eX p.subErr_pos,
      fun p3 y => p.extY (projY y) p3.2.1,
      fun p3 y j => if j ∈ C.G then p3.1.2.2 j else p.extY (projY' j y) (p3.2.2 j).1,
      fun p3 j => p3.1.2.2 j, C.G, fun ⟨⟨τ, _⟩, _⟩ hp x hx y hy =>
        let ⟨h1, hx1, hy1, hY, hX⟩ :=
          S1.base.condYX_support _ _ p.subErr_pos.le p.subErr_pos.le hp hx hy
        let ⟨hQ1, hQ1', hrr1⟩ := hsup1 τ h1 x hx1 y hy1
        ⟨by simp [← hX, ← hY, flipFlopHalf, altExtR, altExt, hQ1], fun j => by
          by_cases hj : j ∈ C.G <;>
            simp [← hX, ← hY, hj, eX, eY, FlipFlopParams.altBit, hrr1, hQ1', flipFlopHalf],
          fun j hj => by simp [hj]⟩⟩, rfl, by linarith [hbad3, hbad1],
    by linarith [hkX3, hkX1, logb_fin_bitPair r p.seedLen, logb_inv_subErr p],
    by linarith [hkY3, hkY1, logb_card_fin_bitString r p.stateLen, logb_inv_subErr p],
    hserr3.trans (by linarith)⟩
private theorem halfFlip1_step (hv : FlipFlopValid p)
    (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T) (b' : Fin r → Bool) {lam : ℝ}
    (hQ : ∀ τ ∈ C.S.base.good, τ ∈ C.S.base.μ.support →
      (p.stateLen : ℝ) - lam ≤ minEntropy ((C.S.base.PY τ).map (C.Q τ)))
    (hKX : (p.subMinEnt : ℝ) ≤ C.S.kX - (3 * (r : ℝ) + 1) * p.seedLen - 2 * p.errBits)
    (hKQ : (p.subMinEnt : ℝ) ≤ (p.stateLen : ℝ) - lam - ((r : ℝ) + 1) * p.seedLen - p.errBits)
    (hKY : (p.minEntY : ℝ) ≤ C.S.kY - (2 * (r : ℝ) + 2) * p.seedLen - (r : ℝ) * p.stateLen -
      2 * p.errBits) :
    ∃ (T' : Type) (_ : Fintype T') (C' : FlipCheck PX₀ PY₀ projX projY
        (fun x y => flipFlopHalf p (projX x) (projY y) (evalQ x y) true)
        (fun x y j => flipFlopHalf p (projX' j x) (projY' j y) (evalQ' x y j) (b' j)) T'),
      C'.G = C.G ∪ Finset.univ.filter (fun j => b' j = false) ∧
      C'.S.base.bad ≤ C.S.base.bad + 5 * p.subErr ∧
      C'.S.kX = C.S.kX - (4 * (r : ℝ) + 2) * p.seedLen - 3 * p.errBits ∧
      C'.S.kY = C.S.kY - (2 * (r : ℝ) + 2) * p.seedLen - (r : ℝ) * p.stateLen - 2 * p.errBits ∧
      C'.S.base.seedErrY C'.Q ≤ ((2 : ℝ) ^ lam + 3) * p.subErr := by
  let G' := C.G ∪ Finset.univ.filter fun j => b' j = false
  let B := BitString p.seedLen × (Fin r → BitString p.seedLen)
  obtain ⟨T1, _, S1, Q1, Q1', rr1, hbad1, hkX1, hkY1, hS1Q, hsup1⟩ := C.preFixG p projX' b' hQ
  let S3 := S1.ppWeakPar Q1 Q1' projX' p.extW p.subErr_pos
  have ⟨hbad3, hkX3, hkY3, hS3err⟩ := S1.ppWeakPar_spec Q1 Q1' projX' p.extW p.subErr_pos.le
    p.subErr_pos hv.extQ (fun τ hG hS => le_trans (by
      rw [logb_inv_subErr]
      linarith) (hS1Q τ hG hS)) p.subErr_pos.le hv.extW
    (by linarith [show (0 : ℝ) ≤ (r : ℝ) * p.seedLen by positivity]) hv.seed_le hS1Q
  let sY2 (p3 : (T1 × B) × B) (y : β) := p.extQ (Q1 p3.1.1 y) p3.2.1
  let eY2 (p3 : (T1 × B) × B) (y : β) :=
    (fun j => if j ∈ G' then 0 else p.extQ (Q1' p3.1.1 y j) (p3.2.2 j),
     fun j => if j ∈ C.G then p.extY (projY' j y) (rr1 p3.1.1 j)
       else if b' j = false then p.extY (projY' j y) (p3.2.2 j) else 0)
  let eX2 (p4 : ((T1 × B) × B) × (BitString p.seedLen × ((Fin r → BitString p.seedLen) ×
      (Fin r → BitString p.stateLen)))) (x : α) (j : Fin r) :=
    if j ∈ G' then 0 else p.extW (projX' j x) (p4.2.2.1 j)
  have ⟨hbad5, hkX5, hkY5, hS5err⟩ := S3.ppStep_near (fun _ => projY) sY2 eY2 eX2 p.subErr_pos.le
    p.subErr_pos hv.extY (S3.hY_of_le (by
      simp only [S3, logb_card_prod, logb_card_fin_bitString, hkY3, hkY1, logb_inv_subErr]
      linarith)) p.subErr_pos.le hv.extW (by
      simp only [S3, hkX3, hkX1, logb_inv_subErr]
      linarith)
  exact ⟨_, inferInstance, ⟨S3.ppStep sY2 eY2 p.extW eX2 p.subErr_pos,
      fun p5 y => p.extY (projY y) p5.2.1,
      fun p5 y j => if j ∈ G' then p5.1.2.2.2 j else p.extY (projY' j y) (p5.2.2 j),
      fun p5 j => p5.1.2.2.2 j, G', fun ⟨⟨⟨⟨τ, _⟩, _⟩, _⟩, _⟩ hp x hx y hy =>
        let ⟨h3, hx3, hy3, hY2, hX2⟩ :=
          S3.base.condYX_support _ _ p.subErr_pos.le p.subErr_pos.le hp hx hy
        let ⟨h1, hx1, hy1, hY1, hX1⟩ :=
          S1.base.condYX_support _ _ p.subErr_pos.le p.subErr_pos.le h3 hx3 hy3
        let ⟨hQ1, hQ1', hrr1⟩ := hsup1 τ h1 x hx1 y hy1
        ⟨by simp [← hX2, ← hY2, ← hX1, ← hY1, sY2, flipFlopHalf, altExtR, altExt, hQ1], fun j => by
          by_cases hjG : j ∈ C.G
          · simp [← hY2, G', hjG, eY2, hrr1 j hjG, flipFlopHalf]
          · by_cases hbj : b' j = false <;> simp [← hX2, ← hY2, ← hX1, ← hY1, G', hjG, hbj, eX2,
              eY2, hQ1' j, flipFlopHalf, altExtR, altExt],
          fun j hj => by simp [hj]⟩⟩, rfl, by linarith [hbad5, hbad3, hbad1],
    by linarith [hkX5, hkX3, hkX1, logb_card_fin_bitString r p.seedLen, logb_inv_subErr p],
    by linarith [hkY5, hkY3, hkY1, (logb_card_prod (Fin r → BitString p.seedLen)
      (Fin r → BitString p.stateLen)), logb_card_fin_bitString r p.seedLen,
      logb_card_fin_bitString r p.stateLen, logb_inv_subErr p], hS5err.trans (by linarith [hS3err])⟩
private theorem flipFlop_step (hv : FlipFlopValid p)
    (C : FlipCheck PX₀ PY₀ projX projY evalQ evalQ' T) (b : Bool) (b' : Fin r → Bool)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hQ : ∀ τ ∈ C.S.base.good, τ ∈ C.S.base.μ.support →
      (p.stateLen : ℝ) - lam ≤ minEntropy ((C.S.base.PY τ).map (C.Q τ)))
    (hKX : (p.subMinEnt : ℝ) ≤ C.S.kX - (8 * (r : ℝ) + 3) * p.seedLen - 5 * p.errBits)
    (hKQ : (p.subMinEnt : ℝ) ≤ (p.stateLen : ℝ) - max lam 2 - ((r : ℝ) + 1) * p.seedLen - p.errBits)
    (hKY : (p.minEntY : ℝ) ≤
      C.S.kY - (2 * (r : ℝ) + 3) * p.seedLen - 2 * (r : ℝ) * p.stateLen - 3 * p.errBits - 1) :
    ∃ (T' : Type) (_ : Fintype T') (C' : FlipCheck PX₀ PY₀ projX projY
        (fun x y => flipFlop p (projX x) (projY y) (evalQ x y) b)
        (fun x y j => flipFlop p (projX' j x) (projY' j y) (evalQ' x y j) (b' j)) T'),
      C'.G = C.G ∪ Finset.univ.filter (fun j => b' j ≠ b) ∧
      C'.S.base.bad ≤ C.S.base.bad + (8 * (2 : ℝ) ^ lam + 34) * p.subErr ∧
      C'.S.kX = C.S.kX - (8 * (r : ℝ) + 3) * p.seedLen - 5 * p.errBits ∧
      C'.S.kY = C.S.kY - (2 * (r : ℝ) + 3) * p.seedLen - 2 * (r : ℝ) * p.stateLen -
        3 * p.errBits - 1 ∧ C'.S.base.seedErrY C'.Q ≤ 7 * p.subErr := by
  have ⟨hpow1, h2, hrm, hrq, hε0⟩ : (1 : ℝ) ≤ (2 : ℝ) ^ lam ∧ (2 : ℝ) ^ (2 : ℝ) = 4 ∧
      (0 : ℝ) ≤ (r : ℝ) * p.seedLen ∧ (0 : ℝ) ≤ (r : ℝ) * p.stateLen ∧ 0 < p.subErr :=
    ⟨Real.one_le_rpow one_le_two hlam, by norm_num, by positivity, by positivity, p.subErr_pos⟩
  cases b
  · obtain ⟨_, _, C1, hG1, hbad1, hkX1, hkY1, hserr1⟩ :=
      halfFlip0_step p projX' projY' hv C b' hQ (by linarith) (by linarith)
    obtain ⟨_, _, C1L, hGL, hkXL, hkYL, hbadL, hQL⟩ := C1.condLight hserr1
    obtain ⟨T2, _, C2, hG2, hbad2, hkX2, hkY2, hserr2⟩ := halfFlip1_step p projX' projY' hv C1L
      (fun j => !b' j) hQL (by linarith) (by linarith [le_max_right lam 2]) (by linarith)
    exact ⟨T2, inferInstance, C2, Finset.ext fun j => by cases b' j <;> simp [hG2, hGL, hG1],
      by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨_, _, C1, hG1, hbad1, hkX1, hkY1, hserr1⟩ := halfFlip1_step p projX' projY' hv C b' hQ
      (by linarith) (by linarith [le_max_left lam 2]) (by linarith)
    obtain ⟨_, _, C1L, hGL, hkXL, hkYL, hbadL, hQL⟩ := C1.condLight hserr1
    obtain ⟨T2, _, C2, hG2, hbad2, hkX2, hkY2, hserr2⟩ :=
      halfFlip0_step p projX' projY' hv C1L (fun j => !b' j) hQL (by linarith) (by linarith)
    exact ⟨T2, inferInstance, C2, Finset.ext fun j => by cases b' j <;> simp [hG2, hGL, hG1],
      by linarith, by linarith, by linarith, by linarith⟩
end FlipSteps

/-- **Information-theoretic single-bit flip-flop soundness** ([ChattopadhyayGoyalLi2016],
`arXiv:1505.00107v1`, §6.3, Lemma 6.8, printed pp. 28-30 / PDF pp. 29-31). -/
theorem flipFlop_close_uniform {r : ℕ} (p : FlipFlopParams)
    (hsX : guvSeedLen p.inLenX p.errBits ≤ p.seedLen)
    (hsQ : guvSeedLen p.stateLen p.errBits ≤ p.seedLen)
    (hsY : guvSeedLen p.inLenY p.errBits ≤ p.seedLen)
    (PX : PMF (BitString p.inLenX × (Fin r → BitString p.inLenX)))
    (PY : PMF ((BitString p.inLenY × (Fin r → BitString p.inLenY)) ×
      (BitString p.stateLen × (Fin r → BitString p.stateLen))))
    {kX kY lam : ℝ}
    (hPX : kX ≤ minEntropy (PX.map Prod.fst))
    (hPY : kY ≤ minEntropy (PY.map fun ⟨⟨y, _⟩, _⟩ => y))
    (hPQ : (p.stateLen : ℝ) - lam ≤ minEntropy (PY.map fun ⟨_, ⟨q, _⟩⟩ => q))
    (b : Bool) (b' : Fin r → Bool) (hb : ∀ j, b' j ≠ b)
    (hKX : (p.subMinEnt : ℝ) ≤ kX - (((8 * r + 3) * p.seedLen : ℕ) : ℝ) - 5 * (p.errBits : ℝ))
    (hKQ : (p.subMinEnt : ℝ) ≤
      (p.stateLen : ℝ) - max lam 2 - (((r + 1) * p.seedLen : ℕ) : ℝ) - (p.errBits : ℝ))
    (hKY : (p.minEntY : ℝ) ≤
      kY - (((2 * r + 3) * p.seedLen + 2 * r * p.stateLen : ℕ) : ℝ) - 3 * (p.errBits : ℝ) - 1) :
    dist
      (PX.bind fun ⟨x, x'⟩ => PY.map fun ⟨⟨y, y'⟩, ⟨q, q'⟩⟩ =>
        ((fun j => flipFlop p (x' j) (y' j) (q' j) (b' j)), flipFlop p x y q b))
      ((PX.bind fun ⟨_, x'⟩ => PY.map fun ⟨⟨_, y'⟩, ⟨_, q'⟩⟩ =>
          fun j => flipFlop p (x' j) (y' j) (q' j) (b' j)).bind fun q' =>
        (PMF.uniformOfFintype (BitString p.stateLen)).map (q', ·)) ≤
      (8 * (2 : ℝ) ^ lam + 41) * p.subErr := by
  push_cast at hKX hKQ hKY
  have hQ : p.subMinEnt ≤ p.stateLen := (Nat.cast_le (α := ℝ)).mp (by
    have : (0 : ℝ) ≤ ((r : ℝ) + 1) * p.seedLen + (p.errBits : ℝ) := by positivity
    linarith [le_max_right lam 2])
  have hlam : 0 ≤ lam := by
    have := hPQ.trans ((minEntropy_le_logb_card _).trans_eq (BitString.logb_card p.stateLen))
    linarith
  let C0 : FlipCheck PX PY Prod.fst (fun py => py.1.1) (fun _ py => py.2.1) (fun _ py => py.2.2)
      Unit := ⟨TrackedState.init PX PY Prod.fst (fun py => py.1.1) kX kY hPX hPY,
        fun _ py => py.2.1, fun _ py => py.2.2, fun _ _ => 0, ∅,
        fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl, fun _ hj => absurd hj (by simp)⟩⟩
  obtain ⟨_, _, C1, hG1, hbad1, _, _, hserr1⟩ := flipFlop_step p (fun j px => px.2 j)
    (fun j py => py.1.2 j) (flipFlopValid_of_bounds p hQ hsX hsQ hsY) C0 b b' hlam
    (fun _ _ _ => hPQ) hKX hKQ (by
      dsimp only [C0, TrackedState.init]
      linarith)
  exact (C1.readoutY_real_le (hG1.trans (Finset.ext fun j => by simp [hb j])) hserr1).trans
    (by linarith [show C0.S.base.bad = 0 from rfl])
end FlipEngine

/-! ### 5. Multi-bit advice correlation breaker (CGL16 Alg. 2 `nmExt1` & Lemma 6.9) -/

/-- Named parameter bundle for `adviceCB` (CGL16 Alg. 2 `nmExt1`, p. 32). -/
structure AdviceCBParams where
  /-- Bit-length `n` of the first source `X`. -/
  inLenX : ℕ
  /-- Advice bit-length `ℓ` (number of flip-flop rounds). -/
  advLen : ℕ
  /-- Maximum number of tampered copies `t`. -/
  tamperBound : ℕ
  /-- Upper bound `λ` on the min-entropy deficiency `n_y - k_y` of `Y`. -/
  defBound : ℕ
  /-- Sub-extractor error precision bits `ℓ_sub` (sub-error `2 ^ (-ℓ_sub)`). -/
  errBits : ℕ
  deriving DecidableEq

namespace AdviceCBParams
variable (p : AdviceCBParams)

/-- Logarithmic scale cap `logCap` guaranteeing `inLenX, stateLen, inLenY ≤ 2 ^ logCap`. -/
@[expose] def logCap : ℕ :=
  6 * (Nat.clog 2 (p.inLenX + 1) + Nat.clog 2 (p.advLen + 1) + Nat.clog 2 (p.tamperBound + 1) +
    Nat.clog 2 (p.defBound + 1) + Nat.clog 2 (p.errBits + 1) + 32)
/-- Common alternating-extraction seed width `m`. -/
@[expose] def seedWidth : ℕ := 3207600 * (4 * p.logCap + p.errBits + 12) + 64
/-- Running correlation-breaker state and output length `n_q`. -/
@[expose] def stateLen : ℕ := (p.tamperBound + 4) * p.seedWidth + 5 * p.errBits + 8
/-- Error precision bits `λ + ℓ_sub` for the initial weak-seed extraction step. -/
@[expose] def initErrBits : ℕ := p.defBound + p.errBits
/-- Initial GUV seed length for extracting the first state from `X` and `Y`. -/
@[expose] def initSeedLen : ℕ := guvSeedLen p.inLenX p.initErrBits
/-- Min-entropy threshold for the initial extraction step. -/
@[expose] def initMinEnt : ℕ := max (2 * p.seedWidth) (4 * p.initErrBits + 2)
/-- Required bit-length `n_y` of the second source `Y`. -/
@[expose] def inLenY : ℕ :=
  p.defBound + (p.tamperBound + 1) * p.initSeedLen + p.errBits + 1 + p.advLen *
    ((2 * p.tamperBound + 3) * p.seedWidth + 2 * p.tamperBound * p.stateLen + 3 * p.errBits + 2) +
    2 * p.stateLen + 4 * p.errBits + 2
/-- Required min-entropy threshold `k_x` of the first source `X`. -/
@[expose] def reqMinEntX : ℕ := max p.initMinEnt ((p.tamperBound + 1) * p.seedWidth + p.errBits +
    p.advLen * ((8 * p.tamperBound + 3) * p.seedWidth + 5 * p.errBits) +
    2 * p.seedWidth + 4 * p.errBits + 2)
/-- Underlying single-bit `FlipFlopParams` induced by `p`. -/
@[expose] def toFlipFlopParams : FlipFlopParams :=
  ⟨p.inLenX, p.inLenY, p.stateLen, p.seedWidth, p.errBits⟩
/-- Per-sub-extractor statistical error `2 ^ (-errBits)`. -/
@[expose] noncomputable def subErr : ℝ := (2 : ℝ)⁻¹ ^ p.errBits
@[simp, scoped grind =] theorem initErrBits_eq : p.initErrBits = p.defBound + p.errBits := rfl
@[simp, scoped grind =] theorem subErr_eq : p.subErr = (2 : ℝ)⁻¹ ^ p.errBits := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_inLenX :
    p.toFlipFlopParams.inLenX = p.inLenX := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_inLenY :
    p.toFlipFlopParams.inLenY = p.inLenY := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_stateLen :
    p.toFlipFlopParams.stateLen = p.stateLen := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_seedLen :
    p.toFlipFlopParams.seedLen = p.seedWidth := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_errBits :
    p.toFlipFlopParams.errBits = p.errBits := rfl
@[simp, scoped grind =] theorem toFlipFlopParams_subErr :
    p.toFlipFlopParams.subErr = p.subErr := rfl
@[scoped grind =] theorem stateLen_eq :
    p.stateLen = (p.tamperBound + 4) * p.seedWidth + 5 * p.errBits + 8 := rfl
theorem subErr_pos : 0 < p.subErr := pow_pos (by norm_num) _
theorem le_seedWidth : 64 ≤ p.seedWidth := Nat.le_add_left 64 _
scoped grind_pattern le_seedWidth => p.seedWidth
theorem seedWidth_le_stateLen : p.seedWidth ≤ p.stateLen :=
  Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
scoped grind_pattern seedWidth_le_stateLen => p.stateLen
theorem initSeedLen_le_inLenY : p.initSeedLen ≤ p.inLenY := by
  simp only [inLenY, Nat.add_mul, one_mul]
  omega
scoped grind_pattern initSeedLen_le_inLenY => p.inLenY
private theorem errBits_le_seedWidth : p.errBits ≤ p.seedWidth := by
  dsimp only [seedWidth]
  omega
/-- Explicit polylogarithmic upper bound on `p.inLenY`. -/
theorem inLenY_le : p.inLenY ≤
      p.defBound + (p.tamperBound + 1) * (3207600 * (4 * Nat.clog 2 p.inLenX + p.defBound +
        p.errBits + 12) + 64) +
      (p.advLen + 1) * (2 * p.tamperBound + 6) * (p.tamperBound + 17) * p.seedWidth := by
  have ⟨he, h64⟩ := (⟨p.errBits_le_seedWidth, p.le_seedWidth⟩ : _ ∧ _)
  have h1 := Nat.mul_le_mul_left (p.tamperBound + 1) (guvSeedLen_le p.inLenX p.initErrBits)
  have hq : p.stateLen ≤ (p.tamperBound + 17) * p.seedWidth := by
    dsimp only [stateLen]
    nlinarith
  have h2 := Nat.mul_le_mul_left p.advLen (by
    nlinarith [Nat.mul_le_mul_left (2 * p.tamperBound) hq] :
      (2 * p.tamperBound + 3) * p.seedWidth + 2 * p.tamperBound * p.stateLen + 3 * p.errBits + 2 ≤
      (2 * p.tamperBound + 6) * (p.tamperBound + 17) * p.seedWidth)
  dsimp only [inLenY, initSeedLen, initErrBits] at h1 ⊢
  nlinarith
/-- Explicit polylogarithmic upper bound on `p.reqMinEntX`. -/
theorem reqMinEntX_le : p.reqMinEntX ≤
      4 * p.defBound + (p.advLen + 1) * (8 * p.tamperBound + 14) * p.seedWidth := by
  have ⟨h64, he⟩ := (⟨p.le_seedWidth, p.errBits_le_seedWidth⟩ : _ ∧ _)
  have h2 := Nat.mul_le_mul_left p.advLen (by nlinarith :
    (8 * p.tamperBound + 3) * p.seedWidth + 5 * p.errBits ≤ (8 * p.tamperBound + 14) * p.seedWidth)
  have h1 : (p.advLen + 1) * (8 * p.tamperBound + 14) * p.seedWidth =
      p.advLen * ((8 * p.tamperBound + 14) * p.seedWidth) +
      8 * p.tamperBound * p.seedWidth + 14 * p.seedWidth := by ring
  dsimp only [reqMinEntX, initMinEnt, initErrBits]
  exact max_le (max_le (by omega) (by omega)) (by nlinarith)
private theorem budgets {r h : ℕ} (hr : r ≤ p.tamperBound) (hh : h ≤ p.advLen) :
    p.toFlipFlopParams.subMinEnt + (r + 1) * p.seedWidth + p.errBits +
        h * ((8 * r + 3) * p.seedWidth + 5 * p.errBits) ≤ p.reqMinEntX ∧
      p.toFlipFlopParams.subMinEnt + 2 + (r + 1) * p.seedWidth + p.errBits ≤ p.stateLen ∧
      p.toFlipFlopParams.minEntY + p.defBound + (r + 1) * p.initSeedLen + p.errBits +
        h * ((2 * r + 3) * p.seedWidth + 2 * r * p.stateLen + 3 * p.errBits + 2) ≤ p.inLenY := by
  simp only [FlipFlopParams.subMinEnt_eq, FlipFlopParams.minEntY_eq, toFlipFlopParams_seedLen,
    toFlipFlopParams_stateLen, toFlipFlopParams_errBits]
  have ⟨hsub, hmy⟩ :
      max (2 * p.seedWidth) (4 * p.errBits + 2) ≤ 2 * p.seedWidth + 4 * p.errBits + 2 ∧
      max (2 * p.stateLen) (4 * p.errBits + 2) ≤ 2 * p.stateLen + 4 * p.errBits + 2 :=
    ⟨max_le (by omega) (by omega), max_le (by omega) (by omega)⟩
  have ⟨h1, h2⟩ := (⟨Nat.mul_le_mul_right p.seedWidth (Nat.add_le_add_right hr 1),
    Nat.mul_le_mul_right p.initSeedLen (Nat.add_le_add_right hr 1)⟩ : _ ∧ _)
  have h3 := Nat.mul_le_mul hh (by nlinarith : (8 * r + 3) * p.seedWidth + 5 * p.errBits ≤
    (8 * p.tamperBound + 3) * p.seedWidth + 5 * p.errBits)
  have h4 := Nat.mul_le_mul hh (by nlinarith :
    (2 * r + 3) * p.seedWidth + 2 * r * p.stateLen + 3 * p.errBits + 2 ≤
    (2 * p.tamperBound + 3) * p.seedWidth + 2 * p.tamperBound * p.stateLen + 3 * p.errBits + 2)
  have hrm : _ ≤ p.reqMinEntX := le_max_right p.initMinEnt _
  dsimp only [inLenY, stateLen] at hsub hmy h1 h2 h3 h4 hrm ⊢
  exact ⟨by omega, by nlinarith, by omega⟩
/-- `p.inLenY ≤ 2 ^ p.logCap`, bounding `inLenY`, `stateLen`, and `inLenX` inside `2 ^ p.logCap`. -/
private theorem inLenY_le_two_pow_logCap : p.inLenY ≤ 2 ^ p.logCap := by
  set K := Nat.clog 2 (p.inLenX + 1) + Nat.clog 2 (p.advLen + 1) + Nat.clog 2 (p.tamperBound + 1) +
    Nat.clog 2 (p.defBound + 1) + Nat.clog 2 (p.errBits + 1) + 32
  have ⟨hK, h32⟩ : K ≤ 2 ^ K ∧ 2 ^ 32 ≤ 2 ^ K :=
    ⟨Nat.lt_two_pow_self.le, Nat.pow_le_pow_right two_pos (by omega)⟩
  have hcl (x : ℕ) (hx : Nat.clog 2 (x + 1) ≤ K) : x + 1 ≤ 2 ^ K :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos hx)
  have ⟨hL, hT, hD, hE⟩ := (⟨hcl p.advLen (by omega), hcl p.tamperBound (by omega),
    hcl p.defBound (by omega), hcl p.errBits (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have hB_def : 2 ^ p.logCap = (2 ^ K) ^ 6 := by rw [logCap, mul_comm 6, pow_mul]
  generalize 2 ^ K = B at hK h32 hL hT hD hE hB_def
  have hB30 : 3207600 * 30 ≤ B := (by norm_num : 3207600 * 30 ≤ 2 ^ 32).trans h32
  have hmul30 (x : ℕ) (hx : x ≤ 29 * B) : 3207600 * x + 64 ≤ B ^ 2 :=
    (by omega : _ ≤ (3207600 * 30) * B).trans
      ((Nat.mul_le_mul_right B hB30).trans_eq (sq B).symm)
  have hd : 3207600 * (4 * Nat.clog 2 p.inLenX + p.defBound + p.errBits + 12) + 64 ≤ B ^ 2 :=
    hmul30 _ (by
      have := (Nat.clog_mono_right 2 (Nat.le_add_right p.inLenX 1)).trans (by omega : _ ≤ K)
      omega)
  have hC : (p.advLen + 1) * (2 * p.tamperBound + 6) * (p.tamperBound + 17) * p.seedWidth ≤
      100 * B ^ 5 :=
    (Nat.mul_le_mul (((Nat.mul_le_mul (Nat.mul_le_mul hL (by omega : _ ≤ 6 * B))
      (by omega : _ ≤ 16 * B)).trans_eq (by ring)).trans (by omega : 96 * B ^ 3 ≤ 100 * B ^ 3))
      (hmul30 _ (by
        dsimp only [logCap]
        omega))).trans_eq (by ring)
  have ⟨hB3, hD5, _, _⟩ : B ^ 3 ≤ B ^ 5 ∧ p.defBound ≤ B ^ 5 ∧
      (p.tamperBound + 1) * (3207600 * (4 * Nat.clog 2 p.inLenX + p.defBound + p.errBits + 12) + 64)
        ≤ B ^ 3 ∧ p.inLenY ≤ _ :=
    ⟨Nat.pow_le_pow_right (by omega) (by decide),
      (by omega : p.defBound ≤ B).trans (Nat.le_self_pow (by decide) B),
      (Nat.mul_le_mul hT hd).trans_eq (by ring), p.inLenY_le⟩
  rw [hB_def]
  exact (by omega : p.inLenY ≤ 102 * B ^ 5).trans
    ((Nat.mul_le_mul_right (B ^ 5) (by omega : 102 ≤ B)).trans_eq (by ring))
/-- Every GUV sub-extractor seed length (`inLenX`, `stateLen`, `inLenY`) fits in `p.seedWidth`. -/
theorem guvSeedLen_le_seedWidth_all : guvSeedLen p.inLenX p.errBits ≤ p.seedWidth ∧
    guvSeedLen p.stateLen p.errBits ≤ p.seedWidth ∧
    guvSeedLen p.inLenY p.errBits ≤ p.seedWidth := by
  have hle {N : ℕ} (hN : N ≤ 2 ^ p.logCap) : guvSeedLen N p.errBits ≤ p.seedWidth := by
    have ⟨hcl, hg⟩ := (⟨Nat.clog_le_of_le_pow hN, guvSeedLen_le N p.errBits⟩ : _ ∧ _)
    dsimp only [seedWidth]
    omega
  have hY := p.inLenY_le_two_pow_logCap
  have hX : p.inLenX ≤ 2 ^ p.logCap :=
    (Nat.le_succ _).trans ((Nat.le_pow_clog one_lt_two (p.inLenX + 1)).trans
      (Nat.pow_le_pow_right two_pos (by
        dsimp only [logCap]
        omega)))
  have hQ : p.stateLen ≤ p.inLenY := by
    dsimp only [inLenY]
    omega
  exact ⟨hle hX, hle (hQ.trans hY), hle hY⟩
private theorem pow_defBound_mul_initErr :
    (2 : ℝ) ^ (p.defBound : ℝ) * (2 : ℝ)⁻¹ ^ p.initErrBits = p.subErr := by
  rw [initErrBits, pow_add, inv_pow, inv_pow, Real.rpow_natCast, subErr, inv_pow]
  field_simp
private theorem flipFlopValid : FlipFlopValid p.toFlipFlopParams := by
  obtain ⟨hsX, hsQ, hsY⟩ := p.guvSeedLen_le_seedWidth_all
  obtain ⟨_, hBQ, _⟩ := p.budgets (Nat.zero_le p.tamperBound) (Nat.zero_le p.advLen)
  exact flipFlopValid_of_bounds p.toFlipFlopParams (p.toFlipFlopParams_stateLen ▸ by omega)
    hsX hsQ hsY
end AdviceCBParams

private noncomputable def adviceCBInit (p : AdviceCBParams)
    (x : BitString p.inLenX) (y : BitString p.inLenY) : BitString p.stateLen :=
  p.toFlipFlopParams.extY y
    (guvTruncExt p.inLenX p.initMinEnt p.initErrBits p.initSeedLen p.seedWidth x (zeroExtend y))
private noncomputable def adviceCBRounds (p : AdviceCBParams)
    (x : BitString p.inLenX) (y : BitString p.inLenY) (z : BitString p.advLen)
    (q0 : BitString p.stateLen) : (h : ℕ) → h ≤ p.advLen → BitString p.stateLen
  | 0, _ => q0
  | h + 1, hh =>
      flipFlop p.toFlipFlopParams x y
        (adviceCBRounds p x y z q0 h (Nat.le_of_succ_le hh)) (z ⟨h, hh⟩)
/-- **Multi-bit advice correlation breaker (`adviceCB`)** ([ChattopadhyayGoyalLi2016],
`arXiv:1505.00107v1`, §6.3, Alg. 2 `nmExt1`, printed p. 31 / PDF p. 32). `noncomputable`
information-theoretic construction matched bit-for-bit by `adviceCBBits`. -/
noncomputable def adviceCB (p : AdviceCBParams)
    (x : BitString p.inLenX) (y : BitString p.inLenY) (z : BitString p.advLen) :
    BitString p.stateLen := adviceCBRounds p x y z (adviceCBInit p x y) p.advLen le_rfl
/-- Executable bit-list evaluator for `h` flip-flop rounds of `adviceCB`. -/
@[expose] def adviceCBRoundsBits (p : AdviceCBParams) (xBits yBits zBits q0Bits : List Bool) :
    ℕ → List Bool
  | 0 => q0Bits
  | h + 1 =>
      flipFlopBits p.toFlipFlopParams xBits yBits
        (adviceCBRoundsBits p xBits yBits zBits q0Bits h) (zBits.getD h false)
/-- Executable bit-list evaluator for `adviceCB`. -/
@[expose] def adviceCBBits (p : AdviceCBParams) (xBits yBits zBits : List Bool) : List Bool :=
  let rInit := guvTruncExtBits p.inLenX p.initMinEnt p.initErrBits p.initSeedLen p.seedWidth
    xBits (listRow p.initSeedLen 0 yBits)
  let q0 := guvTruncExtBits p.inLenY p.toFlipFlopParams.minEntY p.errBits p.seedWidth
    p.stateLen yBits rInit
  adviceCBRoundsBits p xBits yBits zBits q0 p.advLen
@[simp, scoped grind =] theorem length_adviceCBRoundsBits (p : AdviceCBParams) (x y z q : List Bool)
    (hq : q.length = p.stateLen) (h : ℕ) : (adviceCBRoundsBits p x y z q h).length = p.stateLen :=
  by cases h <;> simp [adviceCBRoundsBits, hq]
@[simp, scoped grind =] theorem length_adviceCBBits (p : AdviceCBParams) (x y z : List Bool) :
    (adviceCBBits p x y z).length = p.stateLen := length_adviceCBRoundsBits p _ _ _ _ (by simp) _
/-- Bit-for-bit equality between `adviceCBBits` and `adviceCB` (unconditional). -/
theorem adviceCBBits_eq (p : AdviceCBParams)
    (x : BitString p.inLenX) (y : BitString p.inLenY) (z : BitString p.advLen) :
    adviceCBBits p (List.ofFn x) (List.ofFn y) (List.ofFn z) = List.ofFn (adviceCB p x y z) := by
  have hloop : ∀ (h : ℕ) (hh : h ≤ p.advLen) (q0 : BitString p.stateLen),
      adviceCBRoundsBits p (List.ofFn x) (List.ofFn y) (List.ofFn z) (List.ofFn q0) h =
        List.ofFn (adviceCBRounds p x y z q0 h hh) := fun h => by
    induction h with
    | zero => exact fun _ _ => rfl
    | succ h ih =>
      intro hh q0
      simp only [adviceCBRoundsBits, adviceCBRounds, ih (Nat.le_of_succ_le hh) q0,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Nat.lt_of_succ_le hh),
        Option.getD_some]
      exact flipFlopBits_eq p.toFlipFlopParams x y _ _
  simpa only [adviceCBBits, adviceCB, adviceCBInit, listRow_zero_ofFn, guvTruncExtBits_eq,
    FlipFlopParams.extY, AdviceCBParams.toFlipFlopParams_inLenY,
    AdviceCBParams.toFlipFlopParams_errBits, AdviceCBParams.toFlipFlopParams_seedLen,
    AdviceCBParams.toFlipFlopParams_stateLen] using hloop p.advLen le_rfl _

/-! ### 6. Soundness of `adviceCB` (CGL16 Lemma 6.9) and strong final extraction -/

private theorem finset_filter_exists_ne_eq_univ {r ℓ : ℕ}
    {z : BitString ℓ} {z' : Fin r → BitString ℓ} (hz : ∀ j, z' j ≠ z) :
    Finset.univ.filter (fun j : Fin r => ∃ i : Fin ℓ, z' j i ≠ z i) = Finset.univ :=
  Finset.ext fun j => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true] using
      Function.ne_iff.mp (hz j)
private theorem finset_filter_exists_ne_succ {r ℓ h : ℕ} (hh : h + 1 ≤ ℓ)
    (z : BitString ℓ) (z' : Fin r → BitString ℓ) :
    Finset.univ.filter (fun j => ∃ i : Fin h, z' j ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le hh)⟩ ≠
        z ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le hh)⟩) ∪
      Finset.univ.filter (fun j => z' j ⟨h, hh⟩ ≠ z ⟨h, hh⟩) =
    Finset.univ.filter (fun j => ∃ i : Fin (h + 1), z' j ⟨i.val, i.isLt.trans_le hh⟩ ≠
      z ⟨i.val, i.isLt.trans_le hh⟩) :=
  Finset.ext fun j => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 => h1.elim (fun ⟨i, hi⟩ => ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩)
      (fun hne => ⟨⟨h, Nat.lt_succ_self h⟩, hne⟩), fun ⟨i, hi⟩ =>
      if hlt : i.val < h then Or.inl ⟨⟨i.val, hlt⟩, hi⟩
      else Or.inr (by simpa [show i.val = h by omega] using hi)⟩

private theorem adviceCB_check {r : ℕ} (p : AdviceCBParams) (hr : r ≤ p.tamperBound)
    (PX : PMF (BitString p.inLenX × (Fin r → BitString p.inLenX)))
    (PY : PMF (BitString p.inLenY × (Fin r → BitString p.inLenY)))
    {kX : ℝ} (hPX : kX ≤ minEntropy (PX.map Prod.fst))
    (hPY : (p.inLenY : ℝ) - (p.defBound : ℝ) ≤ minEntropy (PY.map Prod.fst))
    (hKX_req : (p.reqMinEntX : ℝ) ≤ kX)
    (z : BitString p.advLen) (z' : Fin r → BitString p.advLen) (h : ℕ) (hh : h ≤ p.advLen) :
    ∃ (T : Type) (_ : Fintype T) (C : FlipCheck PX PY Prod.fst Prod.fst
        (fun px py => adviceCBRounds p px.1 py.1 z (adviceCBInit p px.1 py.1) h hh)
        (fun px py j => adviceCBRounds p (px.2 j) (py.2 j) (z' j)
          (adviceCBInit p (px.2 j) (py.2 j)) h hh) T),
      C.G = Finset.univ.filter (fun j => ∃ i : Fin h, z' j ⟨i.val, i.isLt.trans_le hh⟩ ≠
        z ⟨i.val, i.isLt.trans_le hh⟩) ∧
      C.S.base.bad ≤ (122 * (h : ℝ) + 2) * p.subErr ∧
      C.S.kX = kX - ((r : ℝ) + 1) * p.seedWidth - p.errBits -
        (h : ℝ) * ((8 * (r : ℝ) + 3) * p.seedWidth + 5 * p.errBits) ∧
      C.S.kY = (p.inLenY : ℝ) - p.defBound - ((r : ℝ) + 1) * p.initSeedLen - p.errBits -
        (h : ℝ) * ((2 * (r : ℝ) + 3) * p.seedWidth + 2 * (r : ℝ) * p.stateLen + 3 * p.errBits + 2) ∧
      C.S.base.seedErrY C.Q ≤ 7 * p.subErr := by
  classical
  have ⟨hv, hε0⟩ := (⟨p.flipFlopValid, p.toFlipFlopParams.subErr_pos⟩ : _ ∧ _)
  induction h with
  | zero =>
    let S0 := TrackedState.init PX PY Prod.fst Prod.fst kX ((p.inLenY : ℝ) - p.defBound) hPX hPY
    let extI := guvTruncExt p.inLenX p.initMinEnt p.initErrBits p.initSeedLen p.seedWidth
    have ⟨hbad2, hkX2, hkY2, hS2err⟩ := S0.ppWeakPar_spec (fun _ py => py.1)
      (fun _ py j => py.2 j) (fun j px => px.2 j) extI hε0.le hε0 hv.extY (S0.hY_of_le (by
        dsimp only [S0, TrackedState.init]
        rw [logb_inv_subErr, p.toFlipFlopParams_errBits, le_sub_iff_add_le]
        exact_mod_cast (by
          have h := (p.budgets hr (Nat.zero_le p.advLen)).2.2
          simp only [Nat.zero_mul, add_zero] at h
          omega : p.toFlipFlopParams.minEntY + (r + 1) * p.initSeedLen + p.errBits +
            p.defBound ≤ p.inLenY)))
      (by positivity) (isStrongExtractor_guvTruncExt (le_max_right _ _)
        (le_rfl (a := p.initSeedLen)) (Nat.le_succ_of_le (le_max_left _ _)))
      ((by exact_mod_cast le_max_left _ _ : (p.initMinEnt : ℝ) ≤ p.reqMinEntX).trans hKX_req)
      p.initSeedLen_le_inLenY fun _ _ _ => hPY
    refine ⟨_, inferInstance, ⟨S0.ppWeakPar (fun _ py => py.1) (fun _ py j => py.2 j)
          (fun j px => px.2 j) extI hε0, fun p2 py => p.toFlipFlopParams.extY py.1 p2.2.1,
        fun p2 py j => p.toFlipFlopParams.extY (py.2 j) (p2.2.2 j), fun _ _ => 0, ∅,
        fun ⟨⟨_, _⟩, _⟩ hp px hpx py hpy => by
          obtain ⟨_, _, _, rfl, rfl⟩ := S0.base.condYX_support _ _ hε0.le hε0.le hp hpx hpy
          exact ⟨rfl, fun _ => rfl, fun _ hj => absurd hj (by simp)⟩⟩,
      Finset.ext fun _ => by simp, ?_, ?_, ?_, hS2err.trans (by
        rw [p.pow_defBound_mul_initErr, p.toFlipFlopParams_subErr]
        linarith [p.subErr_pos])⟩
    all_goals
      simp only [Nat.cast_zero, zero_mul, sub_zero, mul_zero, zero_add]
      linarith [hbad2, hkX2, hkY2, show S0.base.bad = 0 from rfl, show S0.kX = kX from rfl,
        show S0.kY = (p.inLenY : ℝ) - p.defBound from rfl, logb_inv_subErr p.toFlipFlopParams,
        show (p.toFlipFlopParams.errBits : ℝ) = p.errBits from rfl, p.toFlipFlopParams_subErr]
  | succ h ih =>
    obtain ⟨_, _, C, hG, hbad, hkX, hkY, hserr⟩ := ih (Nat.le_of_succ_le hh)
    obtain ⟨_, _, CL, hGL, hkXL, hkYL, hbadL, hQL⟩ := C.condLight hserr
    obtain ⟨hBX, hBQ, hBY⟩ := p.budgets hr hh
    simp only [← AdviceCBParams.toFlipFlopParams_seedLen, ← AdviceCBParams.toFlipFlopParams_errBits,
      ← AdviceCBParams.toFlipFlopParams_stateLen] at hBX hBQ hBY hkX hkY
    obtain ⟨T2, _, C2, hG2, hbad2, hkX2, hkY2, hserr2⟩ := flipFlop_step p.toFlipFlopParams
      (fun j px => px.2 j) (fun j py => py.2 j) hv CL (z ⟨h, hh⟩) (fun j => z' j ⟨h, hh⟩)
      (by norm_num) hQL (by cast_linarith) ((max_self (2 : ℝ)).symm ▸ (by cast_linarith))
      (by cast_linarith)
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at hbad2
    refine ⟨T2, inferInstance, C2,
      by rw [hG2, hGL, hG, finset_filter_exists_ne_succ hh z z'], ?_, ?_, ?_, hserr2⟩
    all_goals
      simp only [AdviceCBParams.toFlipFlopParams_subErr, AdviceCBParams.toFlipFlopParams_seedLen,
        AdviceCBParams.toFlipFlopParams_stateLen, AdviceCBParams.toFlipFlopParams_errBits] at *
      cast_linarith

/-- **Information-theoretic multi-bit advice correlation-breaking soundness**
([ChattopadhyayGoyalLi2016], `arXiv:1505.00107v1`, §6.3, Lemma 6.9, printed pp. 30-32 / PDF
pp. 31-33). -/
theorem adviceCB_close_uniform {r : ℕ} (p : AdviceCBParams) (hr : r ≤ p.tamperBound)
    (PX : PMF (BitString p.inLenX × (Fin r → BitString p.inLenX)))
    (PY : PMF (BitString p.inLenY × (Fin r → BitString p.inLenY)))
    (hPX : (p.reqMinEntX : ℝ) ≤ minEntropy (PX.map Prod.fst))
    (hPY : (p.inLenY : ℝ) - (p.defBound : ℝ) ≤ minEntropy (PY.map Prod.fst))
    (z : BitString p.advLen) (z' : Fin r → BitString p.advLen) (hz : ∀ j, z' j ≠ z) :
    dist
      (PX.bind fun px => PY.map fun py =>
        ((fun j => adviceCB p (px.2 j) (py.2 j) (z' j)), adviceCB p px.1 py.1 z))
      ((PX.bind fun px => PY.map fun py =>
          fun j => adviceCB p (px.2 j) (py.2 j) (z' j)).bind fun q' =>
        (PMF.uniformOfFintype (BitString p.stateLen)).map (q', ·)) ≤
      ((122 * p.advLen + 9 : ℕ) : ℝ) * p.subErr := by
  obtain ⟨_, _, C, hG, hbad, _, _, hserr⟩ :=
    adviceCB_check p hr PX PY hPX hPY le_rfl z z' p.advLen le_rfl
  refine (C.readoutY_real_le (hG.trans (finset_filter_exists_ne_eq_univ hz)) hserr).trans ?_
  cast_linarith

/-- **Strong final-extraction readout for `adviceCB`**. -/
theorem adviceCB_extract_close_uniform {r : ℕ} {Output : Type} [Fintype Output] [Nonempty Output]
    (p : AdviceCBParams) (hr : r ≤ p.tamperBound)
    {extOut : BitString p.inLenX → BitString p.seedWidth → Output} {kOut εOut : ℝ}
    (hextOut : IsStrongExtractor extOut kOut εOut)
    (PX : PMF (BitString p.inLenX × (Fin r → BitString p.inLenX)))
    (PY : PMF (BitString p.inLenY × (Fin r → BitString p.inLenY)))
    {kX : ℝ} (hPX : kX ≤ minEntropy (PX.map Prod.fst))
    (hPY : (p.inLenY : ℝ) - (p.defBound : ℝ) ≤ minEntropy (PY.map Prod.fst))
    (hKX_out : kOut ≤ kX - (p.reqMinEntX : ℝ) - (r : ℝ) * Real.logb 2 (Fintype.card Output) -
      (p.errBits : ℝ))
    (z : BitString p.advLen) (z' : Fin r → BitString p.advLen) (hz : ∀ j, z' j ≠ z) :
    let outOf (x : BitString p.inLenX) (y : BitString p.inLenY) (a : BitString p.advLen) : Output :=
      extOut x (zeroExtend (adviceCB p x y a))
    dist
      (PX.bind fun px => PY.map fun py =>
        ((py, fun j => outOf (px.2 j) (py.2 j) (z' j)), outOf px.1 py.1 z))
      ((PX.bind fun px => PY.map fun py =>
          (py, fun j => outOf (px.2 j) (py.2 j) (z' j))).bind fun v =>
        (PMF.uniformOfFintype Output).map (v, ·)) ≤
      ((122 * p.advLen + 10 : ℕ) : ℝ) * p.subErr + εOut := by
  classical
  intro outOf
  by_cases hkOut : kOut < 0
  · have hε : 1 - (Fintype.card Output : ℝ)⁻¹ ≤ εOut := by
      have h0 := hextOut (PMF.pure 0) (hkOut.le.trans (minEntropy_nonneg _))
      rw [PMF.pure_bind, ← uniformOfFintype_prod, show ((PMF.uniformOfFintype _).map fun s =>
        (s, extOut 0 s)) = (PMF.uniformOfFintype _).bind fun s => (PMF.pure (extOut 0 s)).map
        (s, ·) by simp [PMF.map, Function.comp_def], dist_bind_pair] at h0
      simpa only [dist_pure_left, PMF.uniformOfFintype_apply_toReal (α := Output),
        ← Finset.sum_mul, PMF.sum_toReal, one_mul] using h0
    let ν := PX.bind fun px => PY.map fun py =>
      ((py, fun j => outOf (px.2 j) (py.2 j) (z' j)), outOf px.1 py.1 z)
    refine (le_of_eq (congrArg₂ dist (by simp [ν]) (by
      simp only [ν, PMF.bind_bind, PMF.bind_map, Function.comp_def]))).trans
      ((dist_bind_right_le_of_le ν (fun vw => (PMF.pure vw.2).map (vw.1, ·))
        (fun vw => (PMF.uniformOfFintype Output).map (vw.1, ·)) fun vw _ =>
          (dist_map_le _ _ _).trans_eq (by
            rw [dist_pure_left, PMF.uniformOfFintype_apply_toReal])).trans
        (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (122 * p.advLen + 10)) p.subErr_pos.le]))
  have hrlog : 0 ≤ (r : ℝ) * Real.logb 2 (Fintype.card Output) := mul_nonneg (Nat.cast_nonneg r)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  have hεOut : 0 ≤ εOut := dist_nonneg.trans (hextOut (PX.map Prod.fst) (by
    linarith [Nat.cast_nonneg (α := ℝ) p.reqMinEntX, Nat.cast_nonneg (α := ℝ) p.errBits]))
  obtain ⟨T, _, C, hG, hbad, hkX, _, hserr⟩ := adviceCB_check p hr PX PY hPX hPY
    (by linarith [not_lt.mp hkOut, Nat.cast_nonneg (α := ℝ) p.errBits]) z z' p.advLen le_rfl
  let leakX (τ : T) (px : BitString p.inLenX × (Fin r → BitString p.inLenX)) : Fin r → Output :=
    fun j => extOut (px.2 j) (zeroExtend (C.qFix τ j))
  let S1 := C.S.condX leakX p.toFlipFlopParams.subErr_pos
  have hS1seed : S1.base.seedErrY (fun p1 py => zeroExtend (d' := p.seedWidth) (C.Q p1.1 py)) ≤
      7 * p.subErr := by
    refine (C.S.base.condX_seedErrY_le leakX p.toFlipFlopParams.subErr_pos.le
        (fun τ => zeroExtend (d' := p.seedWidth) ∘ C.Q τ)).trans
      ((Finset.sum_le_sum fun τ _ => by
        by_cases hτ : τ ∈ C.S.base.good
        · simp only [hτ, ↓reduceIte]
          rw [← PMF.map_comp, ← uniform_map_zeroExtend p.seedWidth_le_stateLen]
          exact mul_le_mul_of_nonneg_left (dist_map_le _ _ _) ENNReal.toReal_nonneg
        · simp [hτ]).trans hserr)
  have hMain := S1.base.readout_dist_le_of_dist (fun _ => Prod.fst)
    (fun p1 x py => extOut x (zeroExtend (C.Q p1.1 py))) (fun p1 py => (py, p1.2)) hεOut
    fun p1 hG hS => Cslib.AffineDisperser.Li.dist_strongExtractor_nearUniform_seed_le hextOut
      ((by
        have hB := (p.budgets hr le_rfl).1
        simp only [S1, TrackedState.condX_kX, logb_card_fin_fun, logb_inv_subErr, hkX,
          AdviceCBParams.toFlipFlopParams_errBits] at hB ⊢
        cast_linarith : kOut ≤ S1.kX).trans (S1.hX p1 hG hS)) (S1.base.PY p1) _
  refine (S1.base.realJoint_readout_le S1.hjoint
    (fun p => ((p.2.2, p.1.2), extOut p.2.1.1 (zeroExtend (C.Q p.1.1 p.2.2))))
    (fun px py => ((py, fun j => outOf (px.2 j) (py.2 j) (z' j)), outOf px.1 py.1 z))
    (fun p1 hp px hpx py hpy =>
      let ⟨hτ, hpx0, hpy0, hov⟩ :=
        C.S.base.condX_support leakX p.toFlipFlopParams.subErr_pos.le hp hpx hpy
      let ⟨hQ, hQ', hF⟩ := C.hSup p1.1 hτ px hpx0 py hpy0
      Prod.ext (Prod.ext rfl (funext fun j => by
        simp only [← hov, leakX, outOf, adviceCB,
          (hF j ((hG.trans (finset_filter_exists_ne_eq_univ hz)) ▸ Finset.mem_univ j)).symm.trans
            (hQ' j)])) (by simp only [outOf, adviceCB, hQ])) hMain).trans ?_
  have hbadS1 : S1.base.bad = C.S.base.bad + p.subErr := rfl
  dsimp only [CondState.seedErrY] at hS1seed
  cast_linarith

/-! ### 7. Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: concrete `AdviceCBParams` at `ℓ = 1`, `t = 1`, `λ = 0`, `errBits = 9`. -/
private example : let p : AdviceCBParams := ⟨2 ^ 45, 1, 1, 0, 9⟩
    p.reqMinEntX ≤ p.inLenX ∧ ((122 * p.advLen + 9 : ℕ) : ℝ) * p.subErr < 1 / 2 ∧
      ∀ (x : BitString p.inLenX) (y : BitString p.inLenY) (z : BitString p.advLen),
        adviceCBBits p (List.ofFn x) (List.ofFn y) (List.ofFn z) =
          List.ofFn (adviceCB p x y z) := by
  intro p
  have h45 : Nat.clog 2 (2 ^ 45 + 1) ≤ 46 := Nat.clog_le_of_le_pow (by norm_num)
  have hsm : Nat.clog 2 (1 + 1) = 1 ∧ Nat.clog 2 (0 + 1) = 0 ∧ Nat.clog 2 (9 + 1) = 4 := by decide
  have hlog : p.logCap ≤ 600 := by
    dsimp only [p, AdviceCBParams.logCap]
    omega
  refine ⟨(by simpa [p] using p.reqMinEntX_le : p.reqMinEntX ≤ 44 * p.seedWidth).trans
    ((Nat.mul_le_mul_left 44 (by
      change 3207600 * (4 * p.logCap + 9 + 12) + 64 ≤ 10 ^ 10
      omega)).trans (by norm_num)), ?_, adviceCBBits_eq p⟩
  simp only [AdviceCBParams.subErr]
  norm_num

/-- Negative boundary witness: when `z' 0 = z`, distance from uniform is at least `1 / 2`. -/
private example (p : AdviceCBParams)
    (PX : PMF (BitString p.inLenX)) (PY : PMF (BitString p.inLenY)) (z : BitString p.advLen) :
    1 / 2 ≤ dist
        (PX.bind fun x => PY.map fun y => ((fun _ : Fin 1 => adviceCB p x y z), adviceCB p x y z))
        ((PX.bind fun x => PY.map fun y => fun _ : Fin 1 => adviceCB p x y z).bind fun q' =>
          (PMF.uniformOfFintype (BitString p.stateLen)).map (q', ·)) := by
  set ν := PX.bind fun x => PY.map fun y => fun _ : Fin 1 => adviceCB p x y z
  rw [show (PX.bind fun x => PY.map fun y => ((fun _ : Fin 1 => adviceCB p x y z),
      adviceCB p x y z)) = ν.map fun q' => (q', q' 0) by
    simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]]
  let E : Set ((Fin 1 → BitString p.stateLen) × BitString p.stateLen) := {w | w.2 = w.1 0}
  have h1 : ((ν.map fun q' => (q', q' 0)).toOuterMeasure E).toReal = 1 := by
    rw [PMF.toOuterMeasure_map_apply, show (fun q' : Fin 1 → BitString p.stateLen => (q', q' 0)) ⁻¹'
      E = Set.univ from Set.eq_univ_of_forall fun _ => rfl,
      (PMF.toOuterMeasure_apply_eq_one_iff ν Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one]
  have h2 : ((ν.bind fun q' => (PMF.uniformOfFintype (BitString p.stateLen)).map
      (q', ·)).toOuterMeasure E).toReal ≤ 1 / 2 := by
    rw [toOuterMeasure_bind_toReal]
    refine PMF.sum_toReal_mul_le_of_support ν fun q' _ => ?_
    rw [PMF.toOuterMeasure_map_apply, show (Prod.mk q' ⁻¹' E) = {q' 0} from rfl,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply_toReal, one_div,
      BitString.card]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by
      exact_mod_cast Nat.pow_le_pow_right two_pos
        ((by decide : 1 ≤ 64).trans (p.le_seedWidth.trans p.seedWidth_le_stateLen)))
  refine le_trans ?_ ((le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist _ _ E))
  linarith

end Cslib.Probability
