/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.RingMulCheck
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete-Security Bounds for Ring VOLE IT-MACs and Masked Multiplication over `ZMod n`

This module lifts the ring-modulo-`n` IT-MAC opening and masked multiplication soundness theorems
of `CslibFrontier.Crypto.Protocols.VOLE.RingMAC` and
`CslibFrontier.Crypto.Protocols.VOLE.RingMulCheck` (`1 / n.minFac`, `2 / n.minFac`, Damgård–Jurik
`1 / p` and `2 / p` specializations from `[HazayYang2024]`, §5.1, Lemmas 3–4, and exact ring view
simulation) into canonical `Game.SuccWithin` and `Game.IndistinguishableWithin` statements,
together with explicit `ringMacGap` non-vacuity lower bounds attaining `1 / n.minFac` and
`2 / n.minFac` exactly whenever `1 < n`.

## Scope and model boundaries

* **Single-check ideal uniform-key model (`ringVerifyOpeningGame`, `ringMulCheckGame`)**: both
  games test one opening forgery or one masked multiplication check against an independent uniform
  global key `Δ : ZMod n`. They lift the information-theoretic root bounds of `RingMAC` and
  `RingMulCheck` directly; they do not formalize amortized batching across checks, adaptive setup
  corruption, or PPT simulator bounds.
* **Single-execution view simulation (`ringMulCheckView_indistinguishableWithin`)**: lifts
  `ringMulCheckView_eq_simulate` using the computable simulator `ringMulCheckSimulate` under
  `noncomputable` uniform `(k_r, c₁)` sampling (`PMF.uniformOfFintype (R κ × R κ)`) for a single
  check over any finite commutative ring family (no runtime bound).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RingOpeningForger`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpeningGame`: IT-MAC opening forgery bundle and
  soundness game over `ZMod n` (requiring `f.x' ≠ f.x`).
* `Cslib.Crypto.Protocols.VOLE.RingMulAdv`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheckGame`: randomized prover strategy and soundness game
  for `RingMulCheckAccepts`.
* `Cslib.Crypto.Protocols.VOLE.ringOpeningGapForger`,
  `Cslib.Crypto.Protocols.VOLE.ringMulGapAdv`: explicit `ringMacGap`-based adversaries attaining
  exact success probabilities `1 / n.minFac` and `2 / n.minFac` for `1 < n`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.succProbability_ringVerifyOpeningGame_le`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpening_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpening_inv_prime_succWithin`: concrete `1 / n.minFac`
  and Damgård–Jurik `1 / p` opening soundness bounds (`[HazayYang2024]`, §5.1, Lemma 3).
* `Cslib.Crypto.Protocols.VOLE.succProbability_ringMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheck_inv_prime_succWithin`: concrete `2 / n.minFac` and
  Damgård–Jurik `2 / p` multiplication check bounds (`[HazayYang2024]`, §5.1, Lemma 4).
* `Cslib.Crypto.Protocols.VOLE.ringMulCheckView_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` simulation of `ringMulCheckView` over arbitrary finite commutative
  rings.
* `Cslib.Crypto.Protocols.VOLE.succProbability_ringVerifyOpeningGame_ringMacGap_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_ringVerifyOpening_succWithin_lt`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_ringMulCheckGame_ringMacGap_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_ringMulCheck_succWithin_lt`: exact tightness and non-vacuity
  refutations below `1 / n.minFac` and `2 / n.minFac` over arbitrary `{Adversary Resource}` and
  `{Within}` when `1 < n`.

## References

* [C. Hazay, Y. Yang, *Toward Malicious Constant-Rate 2PC via Arithmetic
  Garbling*][HazayYang2024]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private theorem succProbability_eq_div_minFac {n A : ℕ} [NeZero n] {P : ZMod n → Prop}
    [DecidablePred P] (hcard : (Finset.univ.filter P).card = A * (n / n.minFac)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod n)).map fun delta => decide (P delta)) =
      (A : ℝ≥0) / (n.minFac : ℝ≥0) := by
  have houter :
      ((PMF.uniformOfFintype (ZMod n)).map fun delta => decide (P delta)).toOuterMeasure {true} =
        ((A : ℝ≥0∞) * ((n / n.minFac : ℕ) : ℝ≥0∞)) / (n : ℝ≥0∞) := by
    classical
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype, ZMod.card,
      div_eq_mul_inv]
    have hset : (Finset.univ.filter fun delta : ZMod n =>
        delta ∈ (fun d : ZMod n => decide (P d)) ⁻¹' {true}) = Finset.univ.filter P := by
      ext delta; simp
    rw [hset, hcard, Nat.cast_mul]
  have hmul : (A : ℝ≥0) * ((n / n.minFac : ℕ) : ℝ≥0) / (n : ℝ≥0) =
      (A : ℝ≥0) / (n.minFac : ℝ≥0) := by
    have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hmin0 : (n.minFac : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'
    have hdiv : ((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0) = (n : ℝ≥0) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd n)
    rw [div_eq_div_iff hn0 hmin0]
    calc (A : ℝ≥0) * ((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0)
        = (A : ℝ≥0) * (((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0)) := by ring
      _ = (A : ℝ≥0) * (n : ℝ≥0) := by rw [hdiv]
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  have hnn := congrArg ENNReal.toNNReal houter
  have hrhs : (((A : ℝ≥0∞) * ((n / n.minFac : ℕ) : ℝ≥0∞)) / (n : ℝ≥0∞)).toNNReal =
      (A : ℝ≥0) / (n.minFac : ℝ≥0) := by
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast]
    exact hmul
  simpa [Game.succProbability, hrhs] using hnn

/-! ### IT-MAC opening soundness over `ZMod n` (`1 / n.minFac` & `1 / p`) -/

/-- Bundled honest and forged IT-MAC openings over `ZMod n`. -/
structure RingOpeningForger (n k : ℕ) where
  /-- Honest opened witness vector. -/
  x : Fin k → ZMod n
  /-- Honest MAC tag mask vector. -/
  v : Fin k → ZMod n
  /-- Forged witness vector. -/
  x' : Fin k → ZMod n
  /-- Forged MAC tag mask vector. -/
  v' : Fin k → ZMod n

/-- Soundness experiment for an IT-MAC opening forgery (`f.x' ≠ f.x`) over `ZMod n` under a
uniform key `Δ`. -/
@[expose] noncomputable def ringVerifyOpeningGame (n k : ℕ) [NeZero n]
    (f : RingOpeningForger n k) : Game :=
  (PMF.uniformOfFintype (ZMod n)).map fun delta =>
    decide (f.x' ≠ f.x ∧ ∀ i, f.x i * delta + f.v i = f.x' i * delta + f.v' i)

/-- Concrete `1 / n.minFac` opening soundness bound for `ringVerifyOpeningGame`. -/
theorem succProbability_ringVerifyOpeningGame_le {n k : ℕ} [NeZero n]
    (f : RingOpeningForger n k) :
    Game.succProbability (ringVerifyOpeningGame n k f) ≤ 1 / (n.minFac : ℝ≥0) := by
  by_cases hne : f.x' ≠ f.x
  · have h := toOuterMeasure_voleVerifyOpening_le_minFac (v := f.v) (v' := f.v') hne
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      ← PMF.toOuterMeasure_apply_singleton, ringVerifyOpeningGame, PMF.toOuterMeasure_map_apply,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'), ENNReal.coe_one,
      ENNReal.coe_natCast]
    refine le_trans (MeasureTheory.measure_mono fun delta hd => ?_) h
    have hd' := of_decide_eq_true (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hd)
    exact hd'.2
  · have hzero : ringVerifyOpeningGame n k f = PMF.pure false := by
      rw [ringVerifyOpeningGame]
      simp only [hne, false_and, decide_false]
      exact PMF.map_const _ _
    rw [hzero, Game.succProbability, PMF.pure_apply]
    simp

/-- **Concrete `1 / (n κ).minFac` `Game.SuccWithin` bound for IT-MAC opening over `ZMod (n κ)`**
(`[HazayYang2024]`, §5.1, Lemma 3). -/
theorem ringVerifyOpening_succWithin {Adversary Resource : Type*}
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger (n κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame (n κ) (k κ) (forger A κ))
      Within (fun κ _ => 1 / ((n κ).minFac : ℝ≥0)) :=
  fun κ _ A _ => succProbability_ringVerifyOpeningGame_le (forger A κ)

/-- **Damgård–Jurik `1 / p κ` `Game.SuccWithin` specialization** (`[HazayYang2024]`, §5.1,
Lemma 3) for modulus family `(p κ * q κ) ^ ζ κ` with primes `p κ < q κ` and `ζ κ ≠ 0`. -/
theorem ringVerifyOpening_inv_prime_succWithin {Adversary Resource : Type*}
    {p q ζ k : ℕ → ℕ} (hp : ∀ κ, (p κ).Prime) (hq : ∀ κ, (q κ).Prime)
    (hpq : ∀ κ, p κ < q κ) (hζ : ∀ κ, ζ κ ≠ 0)
    [∀ κ, NeZero ((p κ * q κ) ^ ζ κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger ((p κ * q κ) ^ ζ κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame ((p κ * q κ) ^ ζ κ) (k κ) (forger A κ))
      Within (fun κ _ => 1 / (p κ : ℝ≥0)) := by
  intro κ r A hw
  have h := ringVerifyOpening_succWithin forger Within κ r A hw
  dsimp only at h ⊢
  rwa [Nat.minFac_mul_pow (hp κ) (hq κ) (hpq κ) (hζ κ)] at h

/-! ### Masked ring multiplication check (`2 / n.minFac`, `2 / p`, & `0`-error simulation) -/

/-- Randomized prover state and affine coefficients for `RingMulCheckAccepts` over `ZMod n`. -/
structure RingMulAdv (n : ℕ) (S : Type) where
  /-- Prover internal state distribution. -/
  prover : PMF S
  /-- Left multiplicand chosen by state `s`. -/
  x : S → ZMod n
  /-- Right multiplicand chosen by state `s`. -/
  y : S → ZMod n
  /-- Claimed product chosen by state `s`. -/
  z : S → ZMod n
  /-- Mask on `x` chosen by state `s`. -/
  mX : S → ZMod n
  /-- Mask on `y` chosen by state `s`. -/
  mY : S → ZMod n
  /-- Mask on `z` chosen by state `s`. -/
  mZ : S → ZMod n
  /-- Fresh auxiliary random value `r` chosen by state `s`. -/
  r : S → ZMod n
  /-- Mask on `r` chosen by state `s`. -/
  mR : S → ZMod n
  /-- Prover's affine reply `(c₁, c₀)` chosen by state `s`. -/
  reply : S → ZMod n × ZMod n

/-- Soundness experiment for `RingMulCheckAccepts` over `ZMod n` under a uniform key `Δ`. -/
@[expose] noncomputable def ringMulCheckGame {n : ℕ} [NeZero n] {S : Type}
    (c : RingMulAdv n S) : Game := do
  let s ← c.prover
  let delta ← PMF.uniformOfFintype (ZMod n)
  return decide (c.x s * c.y s ≠ c.z s ∧
    RingMulCheckAccepts (c.x s * delta + c.mX s) (c.y s * delta + c.mY s)
      (c.z s * delta + c.mZ s) (c.r s * delta + c.mR s) delta (c.reply s))

/-- Concrete `2 / n.minFac` soundness bound for `ringMulCheckGame`. -/
theorem succProbability_ringMulCheckGame_le {n : ℕ} [NeZero n] {S : Type}
    (c : RingMulAdv n S) :
    Game.succProbability (ringMulCheckGame c) ≤ 2 / (n.minFac : ℝ≥0) := by
  have h := toOuterMeasure_ringMulCheck_bind_le
    c.prover c.x c.y c.z c.mX c.mY c.mZ c.r c.mR c.reply
  have hmap : ringMulCheckGame c =
      (do let s ← c.prover; let delta ← PMF.uniformOfFintype (ZMod n); return (s, delta)).map
        fun sd : S × ZMod n => decide (c.x sd.1 * c.y sd.1 ≠ c.z sd.1 ∧
          RingMulCheckAccepts (c.x sd.1 * sd.2 + c.mX sd.1) (c.y sd.1 * sd.2 + c.mY sd.1)
            (c.z sd.1 * sd.2 + c.mZ sd.1) (c.r sd.1 * sd.2 + c.mR sd.1) sd.2
            (c.reply sd.1)) := by
    simp only [ringMulCheckGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, hmap, PMF.toOuterMeasure_map_apply,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'), ENNReal.coe_ofNat,
    ENNReal.coe_natCast]
  exact (MeasureTheory.measure_mono fun sd hsd => of_decide_eq_true hsd).trans h

/-- **Concrete `2 / (n κ).minFac` `Game.SuccWithin` bound for `ringMulCheckGame`**
(`[HazayYang2024]`, §5.1, Lemma 4). -/
theorem ringMulCheck_succWithin {Adversary Resource : Type*}
    {n : ℕ → ℕ} [∀ κ, NeZero (n κ)] {S : ℕ → Type}
    (strategy : Adversary → ∀ κ, RingMulAdv (n κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / ((n κ).minFac : ℝ≥0)) :=
  fun κ _ A _ => succProbability_ringMulCheckGame_le (strategy A κ)

/-- **Damgård–Jurik `2 / p κ` `Game.SuccWithin` specialization** (`[HazayYang2024]`, §5.1,
Lemma 4) for `ringMulCheckGame` over `ZMod ((p κ * q κ) ^ ζ κ)`. -/
theorem ringMulCheck_inv_prime_succWithin {Adversary Resource : Type*}
    {p q ζ : ℕ → ℕ} (hp : ∀ κ, (p κ).Prime) (hq : ∀ κ, (q κ).Prime)
    (hpq : ∀ κ, p κ < q κ) (hζ : ∀ κ, ζ κ ≠ 0)
    [∀ κ, NeZero ((p κ * q κ) ^ ζ κ)] {S : ℕ → Type}
    (strategy : Adversary → ∀ κ, RingMulAdv ((p κ * q κ) ^ ζ κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / (p κ : ℝ≥0)) := by
  intro κ r A hw
  have h := ringMulCheck_succWithin strategy Within κ r A hw
  dsimp only at h ⊢
  rwa [Nat.minFac_mul_pow (hp κ) (hq κ) (hpq κ) (hζ κ)] at h

/-- **Concrete `0`-error `Game.IndistinguishableWithin` simulation** of `ringMulCheckView`
against `ringMulCheckSimulate` over arbitrary finite commutative ring families `R`. -/
theorem ringMulCheckView_indistinguishableWithin {Resource : Type*}
    {R : ℕ → Type*} [∀ κ, CommRing (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, Nonempty (R κ)]
    (x y z m_x m_y m_z delta : ∀ κ, R κ) (hxyz : ∀ κ, x κ * y κ = z κ)
    (Within : ℕ → Resource → (∀ κ, R κ × R κ × R κ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((PMF.uniformOfFintype (R κ × R κ)).map
        (ringMulCheckView (x κ) (m_x κ) (y κ) (m_y κ) (m_z κ) (delta κ))).bind
          fun v => ProbComp.eval (D κ v))
      (fun D κ => ((PMF.uniformOfFintype (R κ × R κ)).map
        (ringMulCheckSimulate (x κ * delta κ + m_x κ) (y κ * delta κ + m_y κ)
          (z κ * delta κ + m_z κ) (delta κ))).bind fun v => ProbComp.eval (D κ v))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ringMulCheckView_eq_simulate (m_x κ) (m_y κ) (m_z κ) (delta κ) (hxyz κ)]
    exact (Game.advantage_self _).le

/-! ### Sharpness and non-vacuity via `ringMacGap` -/

/-- Explicit IT-MAC opening forgery shifting `x` by `ringMacGap n` with matching mask `m`. -/
@[expose] def ringOpeningGapForger (n k : ℕ) [NeZero k] (x m : Fin k → ZMod n) :
    RingOpeningForger n k where
  x := x
  v := m
  x' := fun i => if i = 0 then x 0 + ringMacGap n else x i
  v' := m

/-- Exact `1 / n.minFac` opening probability attained by `ringOpeningGapForger` whenever
`1 < n`. -/
theorem succProbability_ringVerifyOpeningGame_ringMacGap_eq {n k : ℕ} [NeZero n] [NeZero k]
    (hn : 1 < n) (x m : Fin k → ZMod n) :
    Game.succProbability (ringVerifyOpeningGame n k (ringOpeningGapForger n k x m)) =
      1 / (n.minFac : ℝ≥0) := by
  have hne : (ringOpeningGapForger n k x m).x' ≠ (ringOpeningGapForger n k x m).x := by
    intro heq
    have h0 := congrFun heq 0
    simp only [ringOpeningGapForger, ↓reduceIte] at h0
    exact ringMacGap_ne_zero hn (add_eq_left.mp h0)
  have hev : ringVerifyOpeningGame n k (ringOpeningGapForger n k x m) =
      (PMF.uniformOfFintype (ZMod n)).map
        fun delta => decide (x 0 * delta + m 0 = (x 0 + ringMacGap n) * delta + m 0) := by
    unfold ringVerifyOpeningGame ringOpeningGapForger
    congr 1 with delta
    congr 2
    apply propext
    constructor
    · rintro ⟨_, h⟩
      simpa using h 0
    · intro h
      refine ⟨hne, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; exact h
      · simp [hi]
  rw [hev]
  have hcard := card_filter_mac_ringMacGap (x 0) (m 0)
  rw [← one_mul (n / n.minFac)] at hcard
  simpa using succProbability_eq_div_minFac hcard

/-- **Non-vacuity refutation for composite-ring opening soundness:** over any modulus/dimension
families `n, k`, arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at
`(κ₀, r₀)` with `forger A₀ κ₀ = ringOpeningGapForger (n κ₀) (k κ₀) x₀ m₀` and `1 < n κ₀`, no
`Game.SuccWithin` bound strictly below `1 / (n κ₀).minFac` at `(κ₀, r₀)` can hold. -/
theorem not_ringVerifyOpening_succWithin_lt {Adversary Resource : Type*}
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] [∀ κ, NeZero (k κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger (n κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (x₀ m₀ : Fin (k κ₀) → ZMod (n κ₀))
    (hn : 1 < n κ₀) (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hforger : forger A₀ κ₀ = ringOpeningGapForger (n κ₀) (k κ₀) x₀ m₀)
    (hε : ε κ₀ r₀ < 1 / ((n κ₀).minFac : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame (n κ) (k κ) (forger A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hforger, succProbability_ringVerifyOpeningGame_ringMacGap_eq hn] at hle
  exact not_lt_of_ge hle hε

/-- Explicit ring multiplication prover claiming `(ringMacGap n) * 1 = 0` with zero masks and
reply `(ringMacGap n, 0)`: accepts iff `ringMacGap n * Δ ^ 2 - ringMacGap n * Δ = 0`. -/
@[expose] noncomputable def ringMulGapAdv (n : ℕ) : RingMulAdv n Unit where
  prover := PMF.pure ()
  x _ := ringMacGap n
  y _ := 1
  z _ := 0
  mX _ := 0
  mY _ := 0
  mZ _ := 0
  r _ := 0
  mR _ := 0
  reply _ := (ringMacGap n, 0)

/-- Exact `2 / n.minFac` probability attained by `ringMulGapAdv n` whenever `1 < n`. -/
theorem succProbability_ringMulCheckGame_ringMacGap_eq {n : ℕ} [NeZero n] (hn : 1 < n) :
    Game.succProbability (ringMulCheckGame (ringMulGapAdv n)) = 2 / (n.minFac : ℝ≥0) := by
  have hgap : ringMacGap n * 1 ≠ (0 : ZMod n) := by
    simpa only [mul_one] using ringMacGap_ne_zero hn
  have hev : ringMulCheckGame (ringMulGapAdv n) =
      (PMF.uniformOfFintype (ZMod n)).map
        fun delta : ZMod n =>
          decide (ringMacGap n * delta ^ 2 + -ringMacGap n * delta + 0 = 0) := by
    simp only [ringMulCheckGame, ringMulGapAdv, RingMulCheckAccepts, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, hgap, ne_eq, not_false_eq_true, true_and]
    refine congrArg (fun f => (PMF.uniformOfFintype (ZMod n)).map f) (funext fun delta => ?_)
    rw [decide_eq_decide]
    constructor <;> intro h <;> linear_combination h
  rw [hev]
  simpa using succProbability_eq_div_minFac (card_filter_quadratic_ringMacGap hn)

/-- **Non-vacuity refutation for composite-ring multiplication soundness:** over any modulus
family `n`, arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at
`(κ₀, r₀)` with `strategy A₀ κ₀ = ringMulGapAdv (n κ₀)` and `1 < n κ₀`, no `Game.SuccWithin`
bound strictly below `2 / (n κ₀).minFac` at `(κ₀, r₀)` can hold. -/
theorem not_ringMulCheck_succWithin_lt {Adversary Resource : Type*}
    {n : ℕ → ℕ} [∀ κ, NeZero (n κ)]
    (strategy : Adversary → ∀ κ, RingMulAdv (n κ) Unit)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (hn : 1 < n κ₀) (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hstrat : strategy A₀ κ₀ = ringMulGapAdv (n κ₀))
    (hε : ε κ₀ r₀ < 2 / ((n κ₀).minFac : ℝ≥0)) :
    ¬ Game.SuccWithin (fun A κ => ringMulCheckGame (strategy A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hstrat, succProbability_ringMulCheckGame_ringMacGap_eq hn] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.VOLE
