/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAHalfPredicate
import all CslibFrontier.Crypto.Computational.RSAHalfPredicate
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security of the RSA half predicate

Concrete-security equivalence and refutations for the RSA half-predicate game (`rsaHalfGame`,
guessing `decide (N < 2 * x)` given `(N, e)` and `x ^ e % N`) relative to the RSA
least-significant-bit game (`rsaLSBGame`) and RSA inversion (`rsaInversionGame`).

* **Exact zero-loss reduction between half and LSB predictors:** For every odd-modulus RSA
  generator `gen` and every predictor `H` or `L` (noisy or noiseless),
  `rsaLSBGame gen (halfToLSBPredictor H) n = rsaHalfGame gen H n` and
  `rsaHalfGame gen (lsbToHalfPredictor L) n = rsaLSBGame gen L n` (`rsaLSBGame_halfToLSBPredictor`,
  `rsaHalfGame_lsbToHalfPredictor`). Thus concrete guessing bounds transfer with zero error and
  zero loss in both directions (`rsaHalf_guessing_indistinguishableWithin_of_lsb`,
  `rsaLSB_guessing_indistinguishableWithin_of_half`).
* **Inversion from an always-correct half predictor:** Combining `isPPT_halfToLSBPredictor` and
  `isPPT_lsbInverter` yields `isPPT_lsbInverter_halfToLSBPredictor`. Any predictor `H` that is
  always correct on `(gen n).support` drives `lsbInverter (halfToLSBPredictor H)` to win
  `rsaInversionGame` with probability `1`, refuting any `Game.SuccWithin` bound `< 1` over
  arbitrary `{Within}` admitting it (`not_rsaInversion_succWithin_of_alwaysCorrect_halfPredictor`).
* **Sharpness via an explicit inverter (`halfOracleOfInverter`):** Turning any inverter `I` into a
  half predictor preserves `IsPPT`, achieves `succProbability = 1` and `PMF.uniformOfFintype Bool`
  advantage `1 / 2` when `I` inverts `gen n` (`succProbability_rsaHalfGame_halfOracleOfInverter`),
  and refutes guessing bounds `< 1 / 2` (`not_rsaHalf_indistinguishableWithin_of_inverter`).

No running-time polynomial for `lsbInverter` is claimed here; `RSAOneWay` remains the uniform
strict-PPT hardness barrier (`RSAOneWay.not_frequently_alwaysCorrect_halfPredictor` from
`CslibFrontier/Crypto/Computational/RSAHalfPredicate.lean`). A private (non-`public`)
`import all` of `CslibFrontier.Crypto.Computational.RSAHalfPredicate` is used solely inside proofs
to unfold the unexposed library definition `halfToLSBPredictor`.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Half-predicate guessing game and bidirectional zero-loss equivalence -/

/-- The RSA half-predicate experiment: sample `desc ← gen n`, draw a uniform residue `x` modulo
`N`, give `(pk, x ^ e % N)` to `H`, and accept when `H` returns `decide (N < 2 * x)`. -/
noncomputable def rsaHalfGame (gen : RSAGen) (H : RSAPredictor) (n : ℕ) : Game := do
  let desc ← gen n
  ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus)) desc.publicKey.eval
    (fun x => decide (desc.modulus < 2 * x)) (H n desc.publicKey))

/-- `rsaHalfGame` written out over `gen n` and a uniform challenge preimage. -/
theorem rsaHalfGame_eq (gen : RSAGen) (H : RSAPredictor) (n : ℕ) :
    rsaHalfGame gen H n = (do
      let desc ← gen n
      let x ← PMF.uniformOfFintype (Fin desc.modulus)
      let guess ← ProbComp.eval (H n desc.publicKey (desc.publicKey.eval x))
      return guess == decide (desc.modulus < 2 * x)) := by
  simp only [rsaHalfGame, predictionExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rfl

/-- An LSB predictor as a half predictor modulo odd `N`: ask `L` about `2 ^ e * y % N`, which is
the RSA image of `2 * x % N`, whose least significant bit equals `decide (N < 2 * x)`. -/
def lsbToHalfPredictor (L : RSAPredictor) : RSAPredictor := fun n pk y =>
  L n pk ⟨2 ^ pk.e * y % pk.N, Nat.mod_lt _ y.pos⟩

/-- `lsbToHalfPredictor L` is uniform strict PPT whenever `L` is. -/
theorem isPPT_lsbToHalfPredictor {L : RSAPredictor} (hL : L.IsPPT) :
    (lsbToHalfPredictor L).IsPPT := by
  have hN : ComputableInPolyTime (fun x : RSAInput => x.publicKey.N) encRSAInput encNat := by
    fun_prop
  have he : ComputableInPolyTime (fun x : RSAInput => x.publicKey.e) encRSAInput encNat := by
    fun_prop
  have hpow : ComputableInPolyTime
      (fun x : RSAInput => 2 ^ x.publicKey.e % x.publicKey.N) encRSAInput encNat :=
    ComputableInPolyTime.binary_powMod (ComputableInPolyTime.const 2) he hN
      fun x => x.challenge.pos
  have hval : ComputableInPolyTime
      (fun x : RSAInput => 2 ^ x.publicKey.e * (x.challenge : ℕ) % x.publicKey.N)
      encRSAInput encNat := by
    have h := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hpow
        (RSAInput.computableInPolyTime_challenge_val ComputableInPolyTime.id'))
      hN
    simpa only [Nat.mod_mul_mod] using h
  have hprepare : ComputableInPolyTime
      (fun x : RSAInput =>
        ({ secParam := x.secParam, publicKey := x.publicKey,
           challenge := ⟨2 ^ x.publicKey.e * x.challenge % x.publicKey.N,
             Nat.mod_lt _ x.challenge.pos⟩ } : RSAInput))
      encRSAInput encRSAInput :=
    encRSAInput_mk_polyTime (by fun_prop) (by fun_prop) hval.encoding_comp
  exact hL.preprocess hprepare

private theorem two_mul_mul_half_mod_eq {N x : ℕ} (hN : Odd N) (hx : x < N) :
    2 * (x * ((N + 1) / 2) % N) % N = x := by
  obtain ⟨t, rfl⟩ := hN
  have hhalf : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [hhalf, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    show 2 * (x * (t + 1)) = x + (2 * t + 1) * x by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx]

private def halfMulEquiv (N : ℕ) [NeZero N] (hN : Odd N) : Fin N ≃ Fin N where
  toFun x := ⟨x * ((N + 1) / 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  invFun w := ⟨2 * w % N, Nat.mod_lt _ (NeZero.pos N)⟩
  left_inv x := Fin.ext (two_mul_mul_half_mod_eq hN x.isLt)
  right_inv w := by
    ext
    dsimp only
    obtain ⟨t, rfl⟩ := hN
    have hhalf : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [hhalf, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * w * (t + 1) = w + (2 * t + 1) * w by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt w.isLt]

private theorem rsaEval_halfMulEquiv (pk : RSAPublicKey) [NeZero pk.N] (hN : Odd pk.N)
    (x : Fin pk.N) :
    (⟨(pk.eval x : ℕ) * ((pk.N + 1) / 2) ^ pk.e % pk.N,
        Nat.mod_lt _ (pk.eval x).pos⟩ : Fin pk.N) =
      pk.eval (halfMulEquiv pk.N hN x) := by
  ext
  simp only [RSAPublicKey.val_eval, rsaEval, halfMulEquiv, Equiv.coe_fn_mk]
  rw [← Nat.pow_mod, mul_pow, Nat.mod_mul_mod]

/-- **Exact zero-loss reduction from `rsaHalfGame` to `rsaLSBGame`:** for any odd-modulus
generator and any predictor `H` (noisy or noiseless), `rsaLSBGame gen (halfToLSBPredictor H) n`
has the exact same distribution as `rsaHalfGame gen H n`. -/
theorem rsaLSBGame_halfToLSBPredictor (gen : RSAGen) (H : RSAPredictor) {n : ℕ}
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus) :
    rsaLSBGame gen (halfToLSBPredictor H) n = rsaHalfGame gen H n := by
  rw [rsaLSBGame_eq, rsaHalfGame_eq]
  refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
  have hdOdd := hodd desc hdesc
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (halfMulEquiv desc.modulus hdOdd),
      PMF.monad_bind_eq_bind, PMF.bind_map]
  congr 1
  funext x
  simp only [halfToLSBPredictor, Function.comp_def, rsaEval_halfMulEquiv desc.publicKey hdOdd x]
  have hbit : (x : ℕ).testBit 0 =
      decide (desc.modulus < 2 * (halfMulEquiv desc.modulus hdOdd x : ℕ)) := by
    rw [decide_lt_two_mul_eq_testBit hdOdd (halfMulEquiv desc.modulus hdOdd x).isLt,
      halfMulEquiv, Equiv.coe_fn_mk, two_mul_mul_half_mod_eq hdOdd x.isLt]
  rw [hbit]

/-- **Exact zero-loss reduction from `rsaLSBGame` to `rsaHalfGame`:** for any odd-modulus
generator and any predictor `L`, `rsaHalfGame gen (lsbToHalfPredictor L) n` equals
`rsaLSBGame gen L n`. -/
theorem rsaHalfGame_lsbToHalfPredictor (gen : RSAGen) (L : RSAPredictor) {n : ℕ}
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus) :
    rsaHalfGame gen (lsbToHalfPredictor L) n = rsaLSBGame gen L n := by
  rw [rsaHalfGame_eq, rsaLSBGame_eq]
  refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
  have hdOdd := hodd desc hdesc
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (halfMulEquiv desc.modulus hdOdd).symm,
      PMF.monad_bind_eq_bind, PMF.bind_map]
  congr 1
  funext w
  have hev : (⟨2 ^ desc.e * (desc.publicKey.eval w : ℕ) % desc.modulus,
      Nat.mod_lt _ (desc.publicKey.eval w).pos⟩ : Fin desc.modulus) =
      desc.publicKey.eval ((halfMulEquiv desc.modulus hdOdd).symm w) := by
    ext
    simp only [RSAPublicKey.val_eval, rsaEval, halfMulEquiv, Equiv.coe_fn_symm_mk]
    rw [Nat.mul_mod_mod, ← mul_pow, Nat.pow_mod]
  simp only [lsbToHalfPredictor, Function.comp_def, hev, decide_lt_two_mul_eq_testBit hdOdd w.isLt]
  rfl

/-- Concrete zero-loss transfer of guessing advantage from `rsaLSBGame` to `rsaHalfGame`. -/
theorem rsaHalf_guessing_indistinguishableWithin_of_lsb {Resource : Type*}
    {gen : RSAGen} {WithinHalf : ℕ → Resource → RSAPredictor → Prop}
    {WithinLSB : ℕ → Resource → RSAPredictor → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus)
    (hlsb : Game.IndistinguishableWithin (rsaLSBGame gen)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinLSB ε)
    (hwithin : ∀ n r H, WithinHalf n r H →
      WithinLSB n (mapRes n r) (halfToLSBPredictor H)) :
    Game.IndistinguishableWithin (rsaHalfGame gen)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinHalf (fun n r => ε n (mapRes n r)) := by
  intro n r H hw
  rw [← rsaLSBGame_halfToLSBPredictor gen H (hodd n)]
  exact hlsb n (mapRes n r) (halfToLSBPredictor H) (hwithin n r H hw)

/-- Concrete zero-loss transfer of guessing advantage from `rsaHalfGame` to `rsaLSBGame`. -/
theorem rsaLSB_guessing_indistinguishableWithin_of_half {Resource : Type*}
    {gen : RSAGen} {WithinLSB : ℕ → Resource → RSAPredictor → Prop}
    {WithinHalf : ℕ → Resource → RSAPredictor → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus)
    (hhalf : Game.IndistinguishableWithin (rsaHalfGame gen)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinHalf ε)
    (hwithin : ∀ n r L, WithinLSB n r L →
      WithinHalf n (mapRes n r) (lsbToHalfPredictor L)) :
    Game.IndistinguishableWithin (rsaLSBGame gen)
      (fun _ _ => PMF.uniformOfFintype Bool) WithinLSB (fun n r => ε n (mapRes n r)) := by
  intro n r L hw
  rw [← rsaHalfGame_lsbToHalfPredictor gen L (hodd n)]
  exact hhalf n (mapRes n r) (lsbToHalfPredictor L) (hwithin n r L hw)

/-! ### Efficiency, concrete inversion barrier, and inverter-backed attack -/

/-- `lsbInverter (halfToLSBPredictor H)` is uniform strict PPT whenever `H` is. -/
theorem isPPT_lsbInverter_halfToLSBPredictor {H : RSAPredictor} (hH : H.IsPPT) :
    (lsbInverter (halfToLSBPredictor H)).IsPPT :=
  isPPT_lsbInverter (isPPT_halfToLSBPredictor hH)

/-- An always-correct half predictor on odd moduli gives an inverter winning `rsaInversionGame` with
probability `1`, refuting any `Game.SuccWithin` bound `< 1` over arbitrary `{Within}` admitting
`lsbInverter (halfToLSBPredictor H)`. -/
theorem not_rsaInversion_succWithin_of_alwaysCorrect_halfPredictor {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → RSAInverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (H : RSAPredictor)
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus)
    (hH : ∀ desc ∈ (gen n).support, ∀ w : Fin desc.modulus,
      ProbComp.eval (H n desc.publicKey (desc.publicKey.eval w)) =
        PMF.pure (decide (desc.modulus < 2 * w)))
    (hw : Within n r (lsbInverter (halfToLSBPredictor H)))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (rsaInversionGame gen) Within ε := by
  intro hsec
  have h1 := succProbability_rsaInversionGame_halfToLSBPredictor hodd hH
  exact absurd ((h1.symm.le).trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Build a half predictor from an RSA inverter `I` by returning `decide (pk.N < 2 * x)` on its
output. -/
def halfOracleOfInverter (I : RSAInverter) : RSAPredictor := fun n pk y =>
  (fun x => decide (pk.N < 2 * x)) <$> I n pk y

/-- `halfOracleOfInverter I` is uniform strict PPT whenever `I` is. -/
theorem isPPT_halfOracleOfInverter {I : RSAInverter} (hI : I.IsPPT) :
    (halfOracleOfInverter I).IsPPT := by
  have hN : ComputableInPolyTime (fun p : RSAInput × ℕ => p.1.publicKey.N)
      (encProd encRSAInput encNat) encNat := by fun_prop
  have hpost : ComputableInPolyTime
      (fun p : RSAInput × ℕ => decide (p.1.publicKey.N < 2 * p.2))
      (encProd encRSAInput encNat) encBool :=
    ComputableInPolyTime.binary_lt' hN
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) (by fun_prop))
  refine (hI.map_with (f := fun x (z : ℕ) => decide (x.publicKey.N < 2 * z)) hpost).congr
    fun x => ?_
  simp only [halfOracleOfInverter, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- If `I` inverts every challenge on `(gen n).support` with certainty, then
`halfOracleOfInverter I` predicts the half predicate with probability `1` on `gen n`. -/
theorem succProbability_rsaHalfGame_halfOracleOfInverter {gen : RSAGen} {I : RSAInverter} {n : ℕ}
    (hI : ∀ desc ∈ (gen n).support, ∀ x : Fin desc.modulus,
      ProbComp.eval (I n desc.publicKey (desc.publicKey.eval x)) = PMF.pure x) :
    Game.succProbability (rsaHalfGame gen (halfOracleOfInverter I) n) = 1 := by
  have hgame : rsaHalfGame gen (halfOracleOfInverter I) n = PMF.pure true := by
    rw [rsaHalfGame_eq, ← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin desc.modulus)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    simp only [halfOracleOfInverter, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, hI desc hdesc x, PMF.pure_bind,
      Function.comp_def, beq_self_eq_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Any always-inverting `I` gives `halfOracleOfInverter I` distinguishing advantage `1 / 2` over a
fair coin, refuting every guessing bound `< 1 / 2` over arbitrary `{Within}` admitting it. -/
theorem not_rsaHalf_indistinguishableWithin_of_inverter {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → RSAPredictor → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (I : RSAInverter)
    (hI : ∀ desc ∈ (gen n).support, ∀ x : Fin desc.modulus,
      ProbComp.eval (I n desc.publicKey (desc.publicKey.eval x)) = PMF.pure x)
    (hw : Within n r (halfOracleOfInverter I))
    (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (rsaHalfGame gen)
      (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  intro hsec
  have hadv : Game.advantage (rsaHalfGame gen (halfOracleOfInverter I) n)
      (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.eq
    rw [Game.coe_advantage, succProbability_rsaHalfGame_halfOracleOfInverter hI]
    have hcoin : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
      simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool,
        Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
      norm_num
    rw [hcoin]
    norm_num
  exact absurd (hadv.symm.le.trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto
