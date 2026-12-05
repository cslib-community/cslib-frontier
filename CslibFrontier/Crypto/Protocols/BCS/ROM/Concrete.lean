/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.Soundness
public import CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness
public import CslibFrontier.Crypto.Protocols.BCS.ROM.PolyTime
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security bounds for the BCS IOP-to-NIZK compiler in the ROM

Concrete `(q_FS, q_MT, ε)` `Game.IndistinguishableWithin` soundness and straight-line knowledge
soundness theorems, explicit parameter-selection bounds (`bcsROMError`), concrete runtime/query
overheads, and asymptotic recovery for the Ben-Sasson–Chiesa–Spooner (BCS) compiler in the
two-channel random-oracle model ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Chapters 25,
26, and 31).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.bcsROMError`: concrete BCS ROM soundness/knowledge-soundness error
  `(t_FS + r) * (ε_rbr + (t_FS + r) / |Chal|) + Q_MT * ((3 * Q_MT + r * (t_FS + r)) / 2 ^ σ)`.
* `Cslib.Crypto.Protocols.BCS.BCSProverBudget`,
  `Cslib.Crypto.Protocols.BCS.WithinBCSProverQueries`,
  `Cslib.Crypto.Protocols.BCS.WithinBCSCombinedQueries`: concrete Fiat–Shamir and Merkle query
  budget structure and predicates for cheating BCS provers.
* `Cslib.Crypto.Protocols.BCS.bcsVerifyTimeOverhead`: concrete runtime overhead for evaluating BCS
  verification alongside a trace-recording prover.

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsROMError_mono`,
  `Cslib.Crypto.Protocols.BCS.bcsROMError_le_of_split`,
  `Cslib.Crypto.Protocols.BCS.negligible_bcsROMError`: monotonicity, concrete bit-security budget
  splitting, and asymptotic `Negligible` preservation for `bcsROMError`.
* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_within`,
  `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_combined_within`,
  `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_within`: concrete `Game.IndistinguishableWithin`
  adaptive ROM soundness bounds (under separate prover/verifier budgets and combined budgets) and
  asymptotic recovery.
* `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_within`,
  `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_combined_within`,
  `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_within`: concrete
  `Game.IndistinguishableWithin` straight-line ROM knowledge-soundness bounds and asymptotic
  recovery.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016].
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapters 25, 26, and 31.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Cslib.Probability Cslib.OracleComp
open scoped ENNReal NNReal

section ConcreteError

/-- Concrete non-asymptotic BCS ROM soundness and straight-line knowledge-soundness error in
`ℝ≥0`:
`(t_FS + r) * (ε_rbr + (t_FS + r) / cardC) + Q_MT * ((3 * Q_MT + r * (t_FS + r)) / 2 ^ σ)`. -/
noncomputable def bcsROMError (r σ cardC t_FS Q_MT : ℕ) (ε_rbr : ℝ≥0) : ℝ≥0 :=
  ((t_FS + r : ℕ) : ℝ≥0) * (ε_rbr + ((t_FS + r : ℕ) : ℝ≥0) / (cardC : ℝ≥0)) +
    (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) / ((2 ^ σ : ℕ) : ℝ≥0))

theorem coe_bcsROMError_ennreal {r σ cardC t_FS Q_MT : ℕ} (hC : 0 < cardC) (ε_rbr : ℝ≥0) :
    (bcsROMError r σ cardC t_FS Q_MT ε_rbr : ℝ≥0∞) =
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          ((ε_rbr : ℝ≥0∞) + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / cardC)) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hc_ne : (cardC : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have h2_ne : ((2 : ℝ≥0) ^ σ) ≠ 0 := by positivity
  simp only [bcsROMError, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div hc_ne,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_div h2_ne, ENNReal.coe_pow, ENNReal.coe_ofNat,
    ENNReal.coe_natCast, one_div]
  simp only [div_eq_mul_inv]

theorem bcsROMError_mono {r₁ r₂ σ₁ σ₂ cardC₁ cardC₂ t_FS₁ t_FS₂ Q_MT₁ Q_MT₂ : ℕ}
    {ε₁ ε₂ : ℝ≥0}
    (hr : r₁ ≤ r₂) (hσ : σ₂ ≤ σ₁) (hC_pos : 0 < cardC₂) (hC : cardC₂ ≤ cardC₁)
    (hFS : t_FS₁ ≤ t_FS₂) (hMT : Q_MT₁ ≤ Q_MT₂) (hε : ε₁ ≤ ε₂) :
    bcsROMError r₁ σ₁ cardC₁ t_FS₁ Q_MT₁ ε₁ ≤ bcsROMError r₂ σ₂ cardC₂ t_FS₂ Q_MT₂ ε₂ := by
  unfold bcsROMError
  have hfr : ((t_FS₁ + r₁ : ℕ) : ℝ≥0) ≤ ((t_FS₂ + r₂ : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add hFS hr
  have hc_pos : (0 : ℝ≥0) < (cardC₂ : ℝ≥0) := Nat.cast_pos.mpr hC_pos
  have hc : (cardC₂ : ℝ≥0) ≤ (cardC₁ : ℝ≥0) := Nat.cast_le.mpr hC
  have hdivC : ((t_FS₁ + r₁ : ℕ) : ℝ≥0) / (cardC₁ : ℝ≥0) ≤
      ((t_FS₂ + r₂ : ℕ) : ℝ≥0) / (cardC₂ : ℝ≥0) :=
    div_le_div₀ (by positivity) hfr hc_pos hc
  have hpow : ((2 ^ σ₂ : ℕ) : ℝ≥0) ≤ ((2 ^ σ₁ : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hσ
  have hpow_pos : (0 : ℝ≥0) < ((2 ^ σ₂ : ℕ) : ℝ≥0) :=
    Nat.cast_pos.mpr (pow_pos (by decide) σ₂)
  have hnum : ((3 * Q_MT₁ + r₁ * (t_FS₁ + r₁) : ℕ) : ℝ≥0) ≤
      ((3 * Q_MT₂ + r₂ * (t_FS₂ + r₂) : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left 3 hMT)
      (Nat.mul_le_mul hr (Nat.add_le_add hFS hr))
  have hdiv2 : ((3 * Q_MT₁ + r₁ * (t_FS₁ + r₁) : ℕ) : ℝ≥0) / ((2 ^ σ₁ : ℕ) : ℝ≥0) ≤
      ((3 * Q_MT₂ + r₂ * (t_FS₂ + r₂) : ℕ) : ℝ≥0) / ((2 ^ σ₂ : ℕ) : ℝ≥0) :=
    div_le_div₀ (by positivity) hnum hpow_pos hpow
  exact add_le_add (mul_le_mul hfr (add_le_add hε hdivC) (by positivity) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hMT) hdiv2 (by positivity) (by positivity))

/-- Sufficient three-term budget split for `bcsROMError`: bounding the RBR escape term, the
Fiat–Shamir challenge-grinding term, and the Merkle collision term separately bounds the total
BCS ROM error by `δ₁ + δ₂ + δ₃`. -/
theorem bcsROMError_le_of_split {r σ cardC t_FS Q_MT : ℕ} {ε_rbr δ₁ δ₂ δ₃ : ℝ≥0}
    (h₁ : ((t_FS + r : ℕ) : ℝ≥0) * ε_rbr ≤ δ₁)
    (h₂ : ((t_FS + r : ℕ) : ℝ≥0) * ((t_FS + r : ℕ) : ℝ≥0) / (cardC : ℝ≥0) ≤ δ₂)
    (h₃ : (Q_MT : ℝ≥0) * ((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) / ((2 ^ σ : ℕ) : ℝ≥0) ≤ δ₃) :
    bcsROMError r σ cardC t_FS Q_MT ε_rbr ≤ δ₁ + δ₂ + δ₃ := by
  unfold bcsROMError
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  exact add_le_add (add_le_add h₁ h₂) h₃

/-- Asymptotic `Negligible` preservation for `bcsROMError` along polynomial query schedules
whenever `ε_rbr`, `1 / cardC`, and `1 / 2 ^ σ` are negligible. -/
theorem negligible_bcsROMError {r : ℕ} {σ cardC t_FS Q_MT : ℕ → ℕ} {ε_rbr : ℕ → ℝ≥0}
    (htFS : PolynomiallyBounded t_FS) (hQMT : PolynomiallyBounded Q_MT)
    (hε : Negligible ε_rbr) (hC : Negligible fun n => ((cardC n : ℝ≥0)⁻¹))
    (hσ : Negligible fun n => (((2 ^ σ n : ℕ) : ℝ≥0)⁻¹)) :
    Negligible fun n => bcsROMError r (σ n) (cardC n) (t_FS n) (Q_MT n) (ε_rbr n) := by
  have hfs_poly : PolynomiallyBounded fun n => t_FS n + r := htFS.add (.const r)
  have ht1 : Negligible fun n => ((t_FS n + r : ℕ) : ℝ≥0) * ε_rbr n := by
    simpa only [mul_comm] using hε.polynomiallyBounded_mul hfs_poly
  have ht2 : Negligible fun n =>
      ((t_FS n + r : ℕ) : ℝ≥0) * (((t_FS n + r : ℕ) : ℝ≥0) / (cardC n : ℝ≥0)) := by
    have hp := hC.polynomiallyBounded_mul (hfs_poly.mul hfs_poly)
    have hfun : (fun n => ((t_FS n + r : ℕ) : ℝ≥0) *
        (((t_FS n + r : ℕ) : ℝ≥0) / (cardC n : ℝ≥0))) =
        (fun n => (((t_FS n + r) * (t_FS n + r) : ℕ) : ℝ≥0) * (cardC n : ℝ≥0)⁻¹) := by
      funext n; simp only [div_eq_mul_inv, Nat.cast_mul]; ring
    rw [hfun]
    exact hp
  have hmt_poly : PolynomiallyBounded fun n => Q_MT n * (3 * Q_MT n + r * (t_FS n + r)) :=
    hQMT.mul (((PolynomiallyBounded.const 3).mul hQMT).add ((PolynomiallyBounded.const r).mul
      hfs_poly))
  have ht3 : Negligible fun n =>
      (Q_MT n : ℝ≥0) *
        (((3 * Q_MT n + r * (t_FS n + r) : ℕ) : ℝ≥0) / ((2 ^ σ n : ℕ) : ℝ≥0)) := by
    have hp := hσ.polynomiallyBounded_mul hmt_poly
    have hfun : (fun n => (Q_MT n : ℝ≥0) *
        (((3 * Q_MT n + r * (t_FS n + r) : ℕ) : ℝ≥0) / ((2 ^ σ n : ℕ) : ℝ≥0))) =
        (fun n => ((Q_MT n * (3 * Q_MT n + r * (t_FS n + r)) : ℕ) : ℝ≥0) *
          ((2 ^ σ n : ℕ) : ℝ≥0)⁻¹) := by
      funext n; simp only [div_eq_mul_inv, Nat.cast_mul]; ring
    rw [hfun]
    exact hp
  have h123 : Negligible (fun n =>
      ((t_FS n + r : ℕ) : ℝ≥0) * ε_rbr n +
        ((t_FS n + r : ℕ) : ℝ≥0) * (((t_FS n + r : ℕ) : ℝ≥0) / (cardC n : ℝ≥0)) +
        (Q_MT n : ℝ≥0) * (((3 * Q_MT n + r * (t_FS n + r) : ℕ) : ℝ≥0) / ((2 ^ σ n : ℕ) : ℝ≥0))) :=
    (ht1.add ht2).add ht3
  simpa only [bcsROMError, mul_add] using h123

end ConcreteError

section ResourceBudgets

/-- Concrete runtime overhead `T + c_ver * q_V + c₀` for running BCS verification alongside a
trace-recording prover of runtime `T` with at most `q_V` verifier Merkle calls. -/
def bcsVerifyTimeOverhead (T q_V c_ver c₀ : ℕ) : ℕ :=
  T + c_ver * q_V + c₀

theorem bcsVerifyTimeOverhead_mono {T₁ T₂ q_V₁ q_V₂ c_ver c₀ : ℕ}
    (hT : T₁ ≤ T₂) (hq : q_V₁ ≤ q_V₂) :
    bcsVerifyTimeOverhead T₁ q_V₁ c_ver c₀ ≤ bcsVerifyTimeOverhead T₂ q_V₂ c_ver c₀ := by
  unfold bcsVerifyTimeOverhead
  have hq' : c_ver * q_V₁ ≤ c_ver * q_V₂ := Nat.mul_le_mul_left c_ver hq
  omega

/-- Named concrete query-budget triple `(fsQueries, mtQueries, verQueries)` for a BCS cheating
prover making at most `fsQueries` Fiat–Shamir hash calls, `mtQueries` Merkle hash calls, and whose
emitted proofs require at most `verQueries` verifier Merkle calls. -/
structure BCSProverBudget where
  /-- Prover Fiat–Shamir random-oracle query bound. -/
  fsQueries : ℕ
  /-- Prover Merkle-tree random-oracle query bound. -/
  mtQueries : ℕ
  /-- Verifier Merkle-tree query bound on every emitted proof. -/
  verQueries : ℕ
  deriving DecidableEq

/-- Concrete separate prover/verifier query budget `(fsQueries, mtQueries, verQueries)` for BCS
cheating provers: `P n` makes at most `b.fsQueries` Fiat–Shamir calls, `b.mtQueries` Merkle calls,
and `bcsVerifyROM` makes at most `b.verQueries` Merkle calls on every `(x, prf) ∈ (P n).support`.
-/
def WithinBCSProverQueries {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (encSym : ∀ n, Sym n → List Bool)
    (n : ℕ) (b : BCSProverBudget)
    (P : ∀ m, OracleComp (BCSROMSpec (Stmt m) (Chal m)) (Stmt m × BCSProof r (Sym m))) : Prop :=
  IsCostBounded bcsFSCost (P n) b.fsQueries ∧
    IsCostBounded bcsMTCost (P n) b.mtQueries ∧
    ∀ x prf, (x, prf) ∈ (P n).support →
      IsCostBounded bcsMTCost (bcsVerifyROM (iop n) (encSym n) x prf) b.verQueries

/-- Concrete combined `(t_FS, Q_MT)` query budget for BCS cheating provers. -/
def WithinBCSCombinedQueries {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (encSym : ∀ n, Sym n → List Bool)
    (n : ℕ) (q : ℕ × ℕ)
    (P : ∀ m, OracleComp (BCSROMSpec (Stmt m) (Chal m)) (Stmt m × BCSProof r (Sym m))) : Prop :=
  IsCostBounded bcsFSCost (P n) q.1 ∧
    IsCostBounded bcsMTCost (bcsExecROM (iop n) (encSym n) (P n)) q.2

theorem WithinBCSProverQueries.toCombined {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    {iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n)}
    {encSym : ∀ n, Sym n → List Bool} {b : BCSProverBudget}
    {P : ∀ m, OracleComp (BCSROMSpec (Stmt m) (Chal m)) (Stmt m × BCSProof r (Sym m))}
    {n : ℕ} (h : WithinBCSProverQueries iop encSym n b P) :
    WithinBCSCombinedQueries iop encSym n (b.fsQueries, b.mtQueries + b.verQueries) P :=
  ⟨h.1, isCostBounded_bcsMTCost_bcsExecROM (iop n) (encSym n) h.2.1 h.2.2⟩

end ResourceBudgets

section ConcreteSoundness

/-- Concrete `(t_FS, t_MT, q_V)` `Game.IndistinguishableWithin` adaptive ROM soundness bound for
`bcsSoundnessGame`. -/
theorem bcsROMSoundness_within {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (lang : ∀ n, Set (Stmt n))
    (doomed : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) → Prop)
    (goodStep : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) →
      OracleTable (d n) (Sym n) → Chal n → Prop)
    (hrbr : ∀ n, IOPRoundByRoundSoundness (iop n) (lang n) (doomed n) (goodStep n))
    (ε_rbr : ℕ → ℝ≥0)
    (hescape : ∀ n, ∀ x ∉ lang n, ∀ pref π, doomed n x pref →
      (PMF.uniformOfFintype (Chal n)).toOuterMeasure {c | ¬ goodStep n x pref π c} ≤
        (ε_rbr n : ℝ≥0∞))
    (encSym : ∀ n, Sym n → List Bool) (decSym : ∀ n, List Bool → Sym n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (defaultSym : ∀ n, Sym n) (σ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun P n => bcsSoundnessGame (iop n) (encSym n) (lang n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries iop encSym)
      (fun n b =>
        bcsROMError r (σ n) (Fintype.card (Chal n)) b.fsQueries (b.mtQueries + b.verQueries)
          (ε_rbr n)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n b P hP
  rw [← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    coe_bcsROMError_ennreal Fintype.card_pos (ε_rbr n)]
  exact bcsROMSoundness_bound_of_prover_verifier (hrbr n) (hescape n) (hdec n) (defaultSym n)
    (σ n) hP.2.1 hP.1 hP.2.2

/-- Combined `(t_FS, Q_MT)` `Game.IndistinguishableWithin` adaptive ROM soundness bound for
`bcsSoundnessGame`. -/
theorem bcsROMSoundness_combined_within {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (lang : ∀ n, Set (Stmt n))
    (doomed : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) → Prop)
    (goodStep : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) →
      OracleTable (d n) (Sym n) → Chal n → Prop)
    (hrbr : ∀ n, IOPRoundByRoundSoundness (iop n) (lang n) (doomed n) (goodStep n))
    (ε_rbr : ℕ → ℝ≥0)
    (hescape : ∀ n, ∀ x ∉ lang n, ∀ pref π, doomed n x pref →
      (PMF.uniformOfFintype (Chal n)).toOuterMeasure {c | ¬ goodStep n x pref π c} ≤
        (ε_rbr n : ℝ≥0∞))
    (encSym : ∀ n, Sym n → List Bool) (decSym : ∀ n, List Bool → Sym n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (defaultSym : ∀ n, Sym n) (σ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun P n => bcsSoundnessGame (iop n) (encSym n) (lang n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (fun n (q : ℕ × ℕ)
          (P : ∀ m, OracleComp (BCSROMSpec (Stmt m) (Chal m)) (Stmt m × BCSProof r (Sym m))) =>
        IsCostBounded bcsFSCost (P n) q.1 ∧
        IsCostBounded bcsMTCost (bcsSoundnessProg (iop n) (encSym n) (lang n) (P n)) q.2)
      (fun n q => bcsROMError r (σ n) (Fintype.card (Chal n)) q.1 q.2 (ε_rbr n)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n q P hP
  rw [← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    coe_bcsROMError_ennreal Fintype.card_pos (ε_rbr n)]
  exact bcsROMSoundness_bound (hrbr n) (hescape n) (hdec n) (defaultSym n) (σ n) hP.1 hP.2

/-- Asymptotic `Negligible` BCS ROM soundness recovery along any polynomially bounded
prover/verifier query schedules. -/
theorem bcsROMSoundness_of_within {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    {iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n)}
    {encSym : ∀ n, Sym n → List Bool} {lang : ∀ n, Set (Stmt n)}
    {σ : ℕ → ℕ} {ε_rbr : ℕ → ℝ≥0}
    (hwithin : Game.IndistinguishableWithin
      (fun P n => bcsSoundnessGame (iop n) (encSym n) (lang n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries iop encSym)
      (fun n b =>
        bcsROMError r (σ n) (Fintype.card (Chal n)) b.fsQueries (b.mtQueries + b.verQueries)
          (ε_rbr n)))
    (hε : Negligible ε_rbr) (hC : Negligible fun n => ((Fintype.card (Chal n) : ℝ≥0)⁻¹))
    (hσ : Negligible fun n => (((2 ^ σ n : ℕ) : ℝ≥0)⁻¹))
    {P : ∀ n, OracleComp (BCSROMSpec (Stmt n) (Chal n)) (Stmt n × BCSProof r (Sym n))}
    {t_FS t_MT q_V : ℕ → ℕ}
    (htFS : PolynomiallyBounded t_FS) (htMT : PolynomiallyBounded t_MT)
    (hqV : PolynomiallyBounded q_V)
    (hP : ∀ n, WithinBCSProverQueries iop encSym n ⟨t_FS n, t_MT n, q_V n⟩ P) :
    Negligible fun n =>
      Game.succProbability (bcsSoundnessGame (iop n) (encSym n) (lang n) (P n) (σ n)) := by
  have hind := hwithin.indistinguishable
    (fun b : ℕ → BCSProverBudget => PolynomiallyBounded (fun n => (b n).fsQueries) ∧
      PolynomiallyBounded (fun n => (b n).mtQueries) ∧
      PolynomiallyBounded (fun n => (b n).verQueries))
    (fun _ h => h)
    (fun _ ⟨h1, h2, h3⟩ => negligible_bcsROMError h1 (h2.add h3) hε hC hσ)
  simpa using hind P ⟨fun n => ⟨t_FS n, t_MT n, q_V n⟩, ⟨htFS, htMT, hqV⟩, hP⟩

end ConcreteSoundness

section ConcreteKnowledgeSoundness

/-- Concrete `(t_FS, t_MT, q_V)` `Game.IndistinguishableWithin` straight-line ROM knowledge
soundness bound for `bcsKnowledgeSoundnessGame`. -/
theorem bcsROMKnowledgeSoundness_within {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (rel : ∀ n, Stmt n → Wit n → Prop)
    (iopExtract : ∀ n, Stmt n → (Fin r → OracleTable (d n) (Sym n)) → Wit n)
    (doomed : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) → Prop)
    (goodStep : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) →
      OracleTable (d n) (Sym n) → Chal n → Prop)
    (hks : ∀ n, IOPRoundByRoundKnowledgeSoundness (iop n) (rel n) (iopExtract n)
      (doomed n) (goodStep n))
    (ε_rbr : ℕ → ℝ≥0)
    (hescape : ∀ n, ∀ x pref π, doomed n x pref →
      (PMF.uniformOfFintype (Chal n)).toOuterMeasure {c | ¬ goodStep n x pref π c} ≤
        (ε_rbr n : ℝ≥0∞))
    (encSym : ∀ n, Sym n → List Bool) (decSym : ∀ n, List Bool → Sym n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (defaultSym : ∀ n, Sym n) (σ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun P n => bcsKnowledgeSoundnessGame (iop n) (rel n) (iopExtract n) (encSym n)
        (decSym n) (defaultSym n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries iop encSym)
      (fun n b =>
        bcsROMError r (σ n) (Fintype.card (Chal n)) b.fsQueries (b.mtQueries + b.verQueries)
          (ε_rbr n)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n b P hP
  rw [← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    coe_bcsROMError_ennreal Fintype.card_pos (ε_rbr n)]
  exact bcsROMKnowledgeSoundness_bound_of_prover_verifier (hks n) (hescape n) (hdec n)
    (defaultSym n) (σ n) hP.2.1 hP.1 hP.2.2

/-- Combined `(t_FS, Q_MT)` `Game.IndistinguishableWithin` straight-line ROM knowledge soundness
bound for `bcsKnowledgeSoundnessGame`. -/
theorem bcsROMKnowledgeSoundness_combined_within {r : ℕ} {d : ℕ → ℕ}
    {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    (iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n))
    (rel : ∀ n, Stmt n → Wit n → Prop)
    (iopExtract : ∀ n, Stmt n → (Fin r → OracleTable (d n) (Sym n)) → Wit n)
    (doomed : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) → Prop)
    (goodStep : ∀ n, Stmt n → List (OracleTable (d n) (Sym n) × Chal n) →
      OracleTable (d n) (Sym n) → Chal n → Prop)
    (hks : ∀ n, IOPRoundByRoundKnowledgeSoundness (iop n) (rel n) (iopExtract n)
      (doomed n) (goodStep n))
    (ε_rbr : ℕ → ℝ≥0)
    (hescape : ∀ n, ∀ x pref π, doomed n x pref →
      (PMF.uniformOfFintype (Chal n)).toOuterMeasure {c | ¬ goodStep n x pref π c} ≤
        (ε_rbr n : ℝ≥0∞))
    (encSym : ∀ n, Sym n → List Bool) (decSym : ∀ n, List Bool → Sym n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (defaultSym : ∀ n, Sym n) (σ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun P n => bcsKnowledgeSoundnessGame (iop n) (rel n) (iopExtract n) (encSym n)
        (decSym n) (defaultSym n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (WithinBCSCombinedQueries iop encSym)
      (fun n q => bcsROMError r (σ n) (Fintype.card (Chal n)) q.1 q.2 (ε_rbr n)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n q P hP
  rw [← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    coe_bcsROMError_ennreal Fintype.card_pos (ε_rbr n)]
  exact bcsROMKnowledgeSoundness_bound (hks n) (hescape n) (hdec n) (defaultSym n) (σ n)
    hP.1 hP.2

/-- Asymptotic `Negligible` BCS straight-line ROM knowledge-soundness recovery along any
polynomially bounded prover/verifier query schedules. -/
theorem bcsROMKnowledgeSoundness_of_within {r : ℕ} {d : ℕ → ℕ} {Stmt Wit Sym Chal : ℕ → Type}
    [∀ n, DecidableEq (Stmt n)] [∀ n, DecidableEq (Chal n)] [∀ n, Fintype (Chal n)]
    [∀ n, Nonempty (Chal n)]
    {iop : ∀ n, PublicCoinIOP r (d n) (Stmt n) (Wit n) (Sym n) (Chal n)}
    {rel : ∀ n, Stmt n → Wit n → Prop}
    {iopExtract : ∀ n, Stmt n → (Fin r → OracleTable (d n) (Sym n)) → Wit n}
    {encSym : ∀ n, Sym n → List Bool} {decSym : ∀ n, List Bool → Sym n}
    {defaultSym : ∀ n, Sym n} {σ : ℕ → ℕ} {ε_rbr : ℕ → ℝ≥0}
    (hwithin : Game.IndistinguishableWithin
      (fun P n => bcsKnowledgeSoundnessGame (iop n) (rel n) (iopExtract n) (encSym n)
        (decSym n) (defaultSym n) (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (WithinBCSProverQueries iop encSym)
      (fun n b =>
        bcsROMError r (σ n) (Fintype.card (Chal n)) b.fsQueries (b.mtQueries + b.verQueries)
          (ε_rbr n)))
    (hε : Negligible ε_rbr) (hC : Negligible fun n => ((Fintype.card (Chal n) : ℝ≥0)⁻¹))
    (hσ : Negligible fun n => (((2 ^ σ n : ℕ) : ℝ≥0)⁻¹))
    {P : ∀ n, OracleComp (BCSROMSpec (Stmt n) (Chal n)) (Stmt n × BCSProof r (Sym n))}
    {t_FS t_MT q_V : ℕ → ℕ}
    (htFS : PolynomiallyBounded t_FS) (htMT : PolynomiallyBounded t_MT)
    (hqV : PolynomiallyBounded q_V)
    (hP : ∀ n, WithinBCSProverQueries iop encSym n ⟨t_FS n, t_MT n, q_V n⟩ P) :
    Negligible fun n =>
      Game.succProbability
        (bcsKnowledgeSoundnessGame (iop n) (rel n) (iopExtract n) (encSym n) (decSym n)
          (defaultSym n) (P n) (σ n)) := by
  have hind := hwithin.indistinguishable
    (fun b : ℕ → BCSProverBudget => PolynomiallyBounded (fun n => (b n).fsQueries) ∧
      PolynomiallyBounded (fun n => (b n).mtQueries) ∧
      PolynomiallyBounded (fun n => (b n).verQueries))
    (fun _ h => h)
    (fun _ ⟨h1, h2, h3⟩ => negligible_bcsROMError h1 (h2.add h3) hε hC hσ)
  simpa using hind P ⟨fun n => ⟨t_FS n, t_MT n, q_V n⟩, ⟨htFS, htMT, hqV⟩, hP⟩

end ConcreteKnowledgeSoundness

end Cslib.Crypto.Protocols.BCS
