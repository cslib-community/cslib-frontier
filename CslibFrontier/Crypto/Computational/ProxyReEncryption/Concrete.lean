/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.Uniform.ZModSMul
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card

/-!
# Concrete security reductions and collusion bounds for `BBS` and `AFGH` proxy re-encryption

Builds resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over the
fixed-group algebraic core of `Cslib.Crypto.ProxyReEncryption`:

1. **Unconditional uniform masking & `DDH -> BBS` IND-CPA reduction step:**
   In a prime-order cyclic group `G n` (`[Fact (q n).Prime]`, `Fintype.card (G n) = q n`,
   `g n ≠ 0`), when the ciphertext blinding share `u • g n` is drawn independently of `(a, r)`,
   `m + r • g n` is exact uniform over `G n`, so `bbsCpaRandGame` has exact `0` distinguishing
   advantage (`bbsCpaRand_indistinguishableWithin`). Coupling `bbsDdhRealGame` and `bbsDdhRandGame`
   through `bbsDdhDistinguisher` gives a concrete `2 * ε`-error IND-CPA reduction step helper
   (`bbsCpa_indistinguishableWithin_of_reduction_le`).
2. **Concrete `DDH -> AFGH` second-level IND-CPA reduction step:**
   Using `(X, (W, m + P.pair Y P.g))` (`afghDdhDistinguisher`), standard `G`-DDH
   (`bbsDdhRealGame` vs. `bbsDdhRandGame`) maps directly to `AFGH.Params.enc2` and
   `afghCpaRandGame`, where `m + r • P.Z` is exact uniform over `GT n` whenever `P.Z ≠ 0` and
   `Fintype.card (GT n) = q n` (`afghCpaRand_indistinguishableWithin`), giving a concrete `2 * ε`
   step helper (`afghCpa_indistinguishableWithin_of_reduction_le`).
3. **Exact `ε = 0` re-encryption ciphertext distribution invariance:**
   Under uniform `r : ZMod (q n)`, re-encrypting `BBS.enc` (`bbsReEnc_indistinguishableWithin`)
   or `AFGH.Params.enc2` (`afghReEnc_indistinguishableWithin`) gives the exact same distribution as
   fresh first-level encryption under the delegatee's key (`ε = 0`).
4. **Blind key-guessing `(q n)⁻¹` bound vs. `1`-probability proxy collusion:**
   An oblivious key-guessing adversary against `a ← uniformOfFintype (ZMod (q n))` succeeds with
   probability exact `(q n)⁻¹` (`succWithin_bbsBlindKeyGame`), whereas a colluding proxy and
   delegatee recover `a` (`bbsCollusionGame`, `1`) and weak decryption key `a⁻¹ • g`
   (`afghCollusionGame`, `1`).

## Scope

Fixed-group-family concrete games; polynomial-time Turing encodings (`IsPPT`) and full-CCA
oracles are out of scope (`#5285`, `#11120`). Notice `(Within, ε)` reduction helpers take
`hwithin` and `hsource` explicitly on `bbsDdhDistinguisher` / `afghDdhDistinguisher`.

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.bbsDdhRealGame`, `bbsDdhRandGame`, `bbsCpaGame`,
  `bbsCpaRandGame`, `bbsDdhDistinguisher`, `bbsReEncGame`, `bbsReEncFreshGame`.
* `Cslib.Crypto.ProxyReEncryption.afghCpaGame`, `afghCpaRandGame`, `afghDdhDistinguisher`,
  `afghReEncGame`, `afghReEncFreshGame`.
* `Cslib.Crypto.ProxyReEncryption.bbsBlindKeyGame`, `bbsCollusionGame`, `afghCollusionGame`.

## Main results

* `Cslib.Crypto.ProxyReEncryption.bbsCpaRand_indistinguishableWithin`,
  `Cslib.Crypto.ProxyReEncryption.bbsCpa_indistinguishableWithin_of_reduction_le`: unconditional
  `0`-error random-triple hiding and `2 * ε` `DDH -> BBS` IND-CPA step helper.
* `Cslib.Crypto.ProxyReEncryption.afghCpaRand_indistinguishableWithin`,
  `Cslib.Crypto.ProxyReEncryption.afghCpa_indistinguishableWithin_of_reduction_le`: unconditional
  `0`-error random-triple hiding and `2 * ε` `G`-DDH `-> AFGH` IND-CPA step helper.
* `Cslib.Crypto.ProxyReEncryption.bbsReEnc_indistinguishableWithin`,
  `Cslib.Crypto.ProxyReEncryption.afghReEnc_indistinguishableWithin`: `ε = 0` re-encryption
  distribution indistinguishability.
* `Cslib.Crypto.ProxyReEncryption.succWithin_bbsBlindKeyGame`,
  `Cslib.Crypto.ProxyReEncryption.succProbability_bbsCollusionGame_eq_one`,
  `Cslib.Crypto.ProxyReEncryption.succProbability_afghCollusionGame_eq_one`: blind key-guessing
  `q⁻¹` bound vs. `1`-probability collusion breaks.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section BBSConcrete

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
variable {G : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- `DDH` real-triple experiment `(a • g, r • g, (a * r) • g)` for `BBS`. -/
@[expose] noncomputable def bbsDdhRealGame (g : ∀ n, G n)
    (D : ∀ n, G n × G n × G n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      D n (a • g n, r • g n, (a * r) • g n)

/-- `DDH` random-triple experiment `(a • g, r • g, u • g)` for `BBS`. -/
@[expose] noncomputable def bbsDdhRandGame (g : ∀ n, G n)
    (D : ∀ n, G n × G n × G n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      (PMF.uniformOfFintype (ZMod (q n))).bind fun u =>
        D n (a • g n, r • g n, u • g n)

/-- Real `BBS` one-time IND-CPA experiment encrypting `m₀` (`false`) or `m₁` (`true`). -/
@[expose] noncomputable def bbsCpaGame (g m₀ m₁ : ∀ n, G n) (b : Bool)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      D n (a • g n, BBS.enc (g n) (a • g n) (if b then m₁ n else m₀ n) r)

/-- Idealized `BBS` CPA experiment with independent uniform first component `u • g`. -/
@[expose] noncomputable def bbsCpaRandGame (g m₀ m₁ : ∀ n, G n) (b : Bool)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      (PMF.uniformOfFintype (ZMod (q n))).bind fun u =>
        D n (a • g n, (u • g n, (if b then m₁ n else m₀ n) + r • g n))

/-- Reduction distinguisher mapping `DDH` triples `(X, Y, Z)` to `BBS` CPA input
`(X, (Z, m + Y))`. -/
@[expose] def bbsDdhDistinguisher (m : ∀ n, G n)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) : G n × G n × G n → PMF Bool
  | ⟨x, y, w⟩ => D n (x, (w, m n + y))

private theorem bbsDdhReal_eq_bbsCpa (g m₀ m₁ : ∀ n, G n) (b : Bool)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) :
    bbsDdhRealGame (q := q) g (bbsDdhDistinguisher (if b then m₁ else m₀) D) n =
      bbsCpaGame (q := q) g m₀ m₁ b D n := by
  dsimp only [bbsDdhRealGame, bbsCpaGame, bbsDdhDistinguisher, BBS.enc]
  congr 1; funext a; congr 1; funext r
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, smul_smul, mul_comm r a]

private theorem bbsDdhRand_eq_bbsCpaRand (g m₀ m₁ : ∀ n, G n) (b : Bool)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) :
    bbsDdhRandGame (q := q) g (bbsDdhDistinguisher (if b then m₁ else m₀) D) n =
      bbsCpaRandGame (q := q) g m₀ m₁ b D n := by
  dsimp only [bbsDdhRandGame, bbsCpaRandGame, bbsDdhDistinguisher]
  congr 1; funext a; congr 1; funext r; congr 1; funext u
  cases b <;> rfl

/-- Exact `0`-error hiding of `bbsCpaRandGame` in any prime-order cyclic group `G n`. -/
theorem bbsCpaRand_eq [∀ n, Fintype (G n)] (hcard : ∀ n, Fintype.card (G n) = q n)
    {g : ∀ n, G n} (hg : ∀ n, g n ≠ 0) (m₀ m₁ : ∀ n, G n)
    (D : ∀ n, G n × (G n × G n) → PMF Bool) (n : ℕ) :
    bbsCpaRandGame (q := q) g m₀ m₁ false D n =
      bbsCpaRandGame (q := q) g m₀ m₁ true D n := by
  dsimp only [bbsCpaRandGame]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1; funext a
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext u
  have hr (m : G n) :
      (PMF.uniformOfFintype (ZMod (q n))).bind (fun r => D n (a • g n, (u • g n, m + r • g n))) =
        (PMF.uniformOfFintype (G n)).bind (fun z => D n (a • g n, (u • g n, z))) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_smul_of_card_eq (hcard n) (hg n) m,
      PMF.bind_map]
    rfl
  exact (hr (m₀ n)).trans (hr (m₁ n)).symm

/-- Unconditional `0`-error `Game.IndistinguishableWithin` for `bbsCpaRandGame`. -/
theorem bbsCpaRand_indistinguishableWithin {Resource : Type*} [∀ n, Fintype (G n)]
    (hcard : ∀ n, Fintype.card (G n) = q n) {g : ∀ n, G n} (hg : ∀ n, g n ≠ 0)
    (m₀ m₁ : ∀ n, G n)
    (Within : ℕ → Resource → (∀ n, G n × (G n × G n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (bbsCpaRandGame (q := q) g m₀ m₁ false)
      (bbsCpaRandGame (q := q) g m₀ m₁ true) Within (fun _ _ => 0) := by
  intro n r D _
  rw [bbsCpaRand_eq (q := q) hcard hg m₀ m₁ D n, Game.advantage_self]

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): `(SourceWithin, ε)` `DDH`
security for `bbsDdhDistinguisher` implies `2 * ε`-error `BBS` IND-CPA security over fixed-group
families (`G n` with `|G n| = q n`, `g n ≠ 0`). -/
theorem bbsCpa_indistinguishableWithin_of_reduction_le
    {SourceResource TargetResource : Type*} [∀ n, Fintype (G n)]
    (hcard : ∀ n, Fintype.card (G n) = q n) {g : ∀ n, G n} (hg : ∀ n, g n ≠ 0)
    (m₀ m₁ : ∀ n, G n)
    (SourceWithin : ℕ → SourceResource → (∀ n, G n × G n × G n → PMF Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → (∀ n, G n × (G n × G n) → PMF Bool) → Prop)
    (mapRes : ℕ → TargetResource → SourceResource) (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.IndistinguishableWithin (bbsDdhRealGame (q := q) g)
      (bbsDdhRandGame (q := q) g) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (bbsDdhDistinguisher m₀ D) ∧
      SourceWithin n (mapRes n r) (bbsDdhDistinguisher m₁ D)) :
    Game.IndistinguishableWithin (bbsCpaGame (q := q) g m₀ m₁ false)
      (bbsCpaGame (q := q) g m₀ m₁ true) TargetWithin
      (fun n r => ε n (mapRes n r) + ε n (mapRes n r)) := by
  intro n r D hw
  have h0 : Game.advantage (bbsCpaGame (q := q) g m₀ m₁ false D n)
      (bbsCpaRandGame (q := q) g m₀ m₁ false D n) ≤ ε n (mapRes n r) := by
    rw [← bbsDdhReal_eq_bbsCpa, ← bbsDdhRand_eq_bbsCpaRand]
    exact hsource n (mapRes n r) (bbsDdhDistinguisher m₀ D) (hwithin n r D hw).1
  have h1 : Game.advantage (bbsCpaRandGame (q := q) g m₀ m₁ true D n)
      (bbsCpaGame (q := q) g m₀ m₁ true D n) ≤ ε n (mapRes n r) := by
    rw [Game.advantage_comm, ← bbsDdhReal_eq_bbsCpa, ← bbsDdhRand_eq_bbsCpaRand]
    exact hsource n (mapRes n r) (bbsDdhDistinguisher m₁ D) (hwithin n r D hw).2
  rw [bbsCpaRand_eq (q := q) hcard hg m₀ m₁ D n] at h0
  exact (Game.advantage_triangle _ _ _).trans (add_le_add h0 h1)

/-- `BBS` re-encrypted ciphertext distribution under uniform `r : ZMod (q n)`. -/
@[expose] noncomputable def bbsReEncGame (g m : ∀ n, G n) (a b : ∀ n, ZMod (q n))
    (D : ∀ n, G n × G n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
    D n (BBS.reEnc (BBS.rk (a n) (b n)) (BBS.enc (g n) (a n • g n) (m n) r))

/-- Fresh `BBS` ciphertext distribution under the delegatee's public key `b • g`. -/
@[expose] noncomputable def bbsReEncFreshGame (g m : ∀ n, G n) (b : ∀ n, ZMod (q n))
    (D : ∀ n, G n × G n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
    D n (BBS.enc (g n) (b n • g n) (m n) r)

/-- Exact `0`-error re-encryption ciphertext distribution invariance for `BBS` when `a n ≠ 0`. -/
theorem bbsReEnc_indistinguishableWithin {Resource : Type*} (g m : ∀ n, G n)
    (a b : ∀ n, ZMod (q n)) (ha : ∀ n, a n ≠ 0)
    (Within : ℕ → Resource → (∀ n, G n × G n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (bbsReEncGame (q := q) g m a b)
      (bbsReEncFreshGame (q := q) g m b) Within (fun _ _ => 0) := by
  intro n r D _
  have heq : bbsReEncGame (q := q) g m a b D n = bbsReEncFreshGame (q := q) g m b D n := by
    dsimp only [bbsReEncGame, bbsReEncFreshGame]
    congr 1; funext s
    rw [BBS.reEnc_enc (g n) (m n) (ha n) (b n) s]
  rw [heq, Game.advantage_self]

/-- Blind secret-key guessing game: adversary guesses `a ← uniformOfFintype (ZMod (q n))`. -/
@[expose] noncomputable def bbsBlindKeyGame (A : ∀ n, PMF (ZMod (q n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (A n).map fun a' => decide (a' = a)

/-- Unconditional `(q n)⁻¹` bound on blind secret-key guessing over `ZMod (q n)`. -/
theorem succWithin_bbsBlindKeyGame {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, PMF (ZMod (q n))) → Prop) :
    Game.SuccWithin (bbsBlindKeyGame (q := q)) Within (fun n _ => ((q n : ℝ≥0)⁻¹)) := by
  intro n r A _
  rw [Game.succProbability]
  have hval : (bbsBlindKeyGame (q := q) A n) true = ((q n : ℝ≥0∞)⁻¹) := by
    simp only [bbsBlindKeyGame, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      ZMod.card]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    calc _ = ∑' a' : ZMod (q n), (A n) a' * (q n : ℝ≥0∞)⁻¹ := by
          refine tsum_congr fun a' => ?_
          rw [tsum_eq_single a']
          · simp [mul_comm]
          · intro a ha
            simp [Ne.symm ha]
      _ = (q n : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Proxy-delegatee collusion key-recovery game using `b * (BBS.rk a b)⁻¹`. -/
@[expose] noncomputable def bbsCollusionGame (a b : ∀ n, ZMod (q n))
    (_A : Unit) (n : ℕ) : Game :=
  PMF.pure (decide (b n * (BBS.rk (a n) (b n))⁻¹ = a n))

/-- Colluding proxy and delegatee (`b n ≠ 0`) recover the delegator's secret key with probability
`1` via `BBS.mul_rk_inv`. -/
theorem succProbability_bbsCollusionGame_eq_one (a b : ∀ n, ZMod (q n)) (hb : ∀ n, b n ≠ 0)
    (n : ℕ) : Game.succProbability (bbsCollusionGame (q := q) a b () n) = 1 := by
  simp [Game.succProbability, bbsCollusionGame, BBS.mul_rk_inv (a n) (hb n)]

end BBSConcrete

section AFGHConcrete

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
variable {G GT : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]

/-- Real `AFGH` second-level IND-CPA experiment encrypting `m₀` (`false`) or `m₁` (`true`). -/
@[expose] noncomputable def afghCpaGame (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m₀ m₁ : ∀ n, GT n) (b : Bool) (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      D n (a • (P n).g, (P n).enc2 (a • (P n).g) (if b then m₁ n else m₀ n) r)

/-- Idealized `AFGH` second-level CPA experiment with independent uniform first component
`u • P.g`. -/
@[expose] noncomputable def afghCpaRandGame (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m₀ m₁ : ∀ n, GT n) (b : Bool) (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
      (PMF.uniformOfFintype (ZMod (q n))).bind fun u =>
        D n (a • (P n).g, (u • (P n).g, (if b then m₁ n else m₀ n) + r • (P n).Z))

/-- Reduction distinguisher mapping `G`-DDH triples `(X, Y, W)` to `AFGH` second-level CPA input
`(X, (W, m + P.pair Y P.g))`. -/
@[expose] def afghDdhDistinguisher (P : ∀ n, AFGH.Params (q n) (G n) (GT n)) (m : ∀ n, GT n)
    (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) : G n × G n × G n → PMF Bool
  | ⟨x, y, w⟩ => D n (x, (w, m n + (P n).pair y (P n).g))

private theorem afghDdhReal_eq_afghCpa (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m₀ m₁ : ∀ n, GT n) (b : Bool) (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) :
    bbsDdhRealGame (q := q) (fun k => (P k).g)
        (afghDdhDistinguisher P (if b then m₁ else m₀) D) n =
      afghCpaGame P m₀ m₁ b D n := by
  dsimp only [bbsDdhRealGame, afghCpaGame, afghDdhDistinguisher, AFGH.Params.enc2]
  congr 1; funext a; congr 1; funext r
  have hpair : (P n).pair (r • (P n).g) (P n).g = r • (P n).Z := by
    rw [map_smul, LinearMap.smul_apply, AFGH.Params.Z]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, smul_smul, mul_comm r a, hpair]

private theorem afghDdhRand_eq_afghCpaRand (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m₀ m₁ : ∀ n, GT n) (b : Bool) (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) :
    bbsDdhRandGame (q := q) (fun k => (P k).g)
        (afghDdhDistinguisher P (if b then m₁ else m₀) D) n =
      afghCpaRandGame P m₀ m₁ b D n := by
  dsimp only [bbsDdhRandGame, afghCpaRandGame, afghDdhDistinguisher]
  congr 1; funext a; congr 1; funext r; congr 1; funext u
  have hpair : (P n).pair (r • (P n).g) (P n).g = r • (P n).Z := by
    rw [map_smul, LinearMap.smul_apply, AFGH.Params.Z]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, hpair]

/-- Exact `0`-error hiding of `afghCpaRandGame` when `P.Z ≠ 0` and `|GT n| = q n`. -/
theorem afghCpaRand_eq [∀ n, Fintype (GT n)] (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (hcard : ∀ n, Fintype.card (GT n) = q n) (hZ : ∀ n, (P n).Z ≠ 0) (m₀ m₁ : ∀ n, GT n)
    (D : ∀ n, G n × (G n × GT n) → PMF Bool) (n : ℕ) :
    afghCpaRandGame P m₀ m₁ false D n = afghCpaRandGame P m₀ m₁ true D n := by
  dsimp only [afghCpaRandGame]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1; funext a
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext u
  have hr (m : GT n) :
      (PMF.uniformOfFintype (ZMod (q n))).bind
          (fun r => D n (a • (P n).g, (u • (P n).g, m + r • (P n).Z))) =
        (PMF.uniformOfFintype (GT n)).bind (fun z => D n (a • (P n).g, (u • (P n).g, z))) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_smul_of_card_eq (hcard n) (hZ n) m,
      PMF.bind_map]
    rfl
  exact (hr (m₀ n)).trans (hr (m₁ n)).symm

/-- Unconditional `0`-error `Game.IndistinguishableWithin` for `afghCpaRandGame`. -/
theorem afghCpaRand_indistinguishableWithin {Resource : Type*} [∀ n, Fintype (GT n)]
    (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (hcard : ∀ n, Fintype.card (GT n) = q n) (hZ : ∀ n, (P n).Z ≠ 0) (m₀ m₁ : ∀ n, GT n)
    (Within : ℕ → Resource → (∀ n, G n × (G n × GT n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (afghCpaRandGame P m₀ m₁ false) (afghCpaRandGame P m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n r D _
  rw [afghCpaRand_eq P hcard hZ m₀ m₁ D n, Game.advantage_self]

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): `(SourceWithin, ε)` `G`-DDH
security for `afghDdhDistinguisher` implies `2 * ε`-error `AFGH` second-level IND-CPA security when
`|GT n| = q n` and `(P n).Z ≠ 0`. -/
theorem afghCpa_indistinguishableWithin_of_reduction_le
    {SourceResource TargetResource : Type*} [∀ n, Fintype (GT n)]
    (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (hcard : ∀ n, Fintype.card (GT n) = q n) (hZ : ∀ n, (P n).Z ≠ 0) (m₀ m₁ : ∀ n, GT n)
    (SourceWithin : ℕ → SourceResource → (∀ n, G n × G n × G n → PMF Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → (∀ n, G n × (G n × GT n) → PMF Bool) → Prop)
    (mapRes : ℕ → TargetResource → SourceResource) (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.IndistinguishableWithin (bbsDdhRealGame (q := q) fun k => (P k).g)
      (bbsDdhRandGame (q := q) fun k => (P k).g) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (afghDdhDistinguisher P m₀ D) ∧
      SourceWithin n (mapRes n r) (afghDdhDistinguisher P m₁ D)) :
    Game.IndistinguishableWithin (afghCpaGame P m₀ m₁ false) (afghCpaGame P m₀ m₁ true)
      TargetWithin (fun n r => ε n (mapRes n r) + ε n (mapRes n r)) := by
  intro n r D hw
  have h0 : Game.advantage (afghCpaGame P m₀ m₁ false D n) (afghCpaRandGame P m₀ m₁ false D n) ≤
      ε n (mapRes n r) := by
    rw [← afghDdhReal_eq_afghCpa, ← afghDdhRand_eq_afghCpaRand]
    exact hsource n (mapRes n r) (afghDdhDistinguisher P m₀ D) (hwithin n r D hw).1
  have h1 : Game.advantage (afghCpaRandGame P m₀ m₁ true D n) (afghCpaGame P m₀ m₁ true D n) ≤
      ε n (mapRes n r) := by
    rw [Game.advantage_comm, ← afghDdhReal_eq_afghCpa, ← afghDdhRand_eq_afghCpaRand]
    exact hsource n (mapRes n r) (afghDdhDistinguisher P m₁ D) (hwithin n r D hw).2
  rw [afghCpaRand_eq P hcard hZ m₀ m₁ D n] at h0
  exact (Game.advantage_triangle _ _ _).trans (add_le_add h0 h1)

/-- `AFGH` re-encrypted second-level ciphertext distribution under uniform `r : ZMod (q n)`. -/
@[expose] noncomputable def afghReEncGame (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m : ∀ n, GT n) (a b : ∀ n, ZMod (q n))
    (D : ∀ n, GT n × GT n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
    D n ((P n).reEnc ((P n).rk (a n) (b n)) ((P n).enc2 (a n • (P n).g) (m n) r))

/-- Fresh first-level `BBS` ciphertext in `GT n` under the delegatee's key `b • P.Z`. -/
@[expose] noncomputable def afghReEncFreshGame (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (m : ∀ n, GT n) (b : ∀ n, ZMod (q n))
    (D : ∀ n, GT n × GT n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun r =>
    D n (BBS.enc (P n).Z (b n • (P n).Z) (m n) r)

/-- Exact `0`-error re-encryption ciphertext distribution invariance for `AFGH` whenever `a n ≠ 0`.
-/
theorem afghReEnc_indistinguishableWithin {Resource : Type*}
    (P : ∀ n, AFGH.Params (q n) (G n) (GT n)) (m : ∀ n, GT n)
    (a b : ∀ n, ZMod (q n)) (ha : ∀ n, a n ≠ 0)
    (Within : ℕ → Resource → (∀ n, GT n × GT n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (afghReEncGame P m a b) (afghReEncFreshGame P m b)
      Within (fun _ _ => 0) := by
  intro n r D _
  have heq : afghReEncGame P m a b D n = afghReEncFreshGame P m b D n := by
    dsimp only [afghReEncGame, afghReEncFreshGame]
    congr 1; funext s
    rw [(P n).reEnc_enc2 (ha n) (b n) (m n) s]
  rw [heq, Game.advantage_self]

/-- Collusion weak-key recovery and decryption check for `AFGH`: verifying
`dec2Weak (b⁻¹ • rk a b) (enc2 (a • g) m r) = m`. -/
@[expose] noncomputable def afghCollusionGame (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (a b : ∀ n, ZMod (q n)) (m : ∀ n, GT n) (r : ∀ n, ZMod (q n)) (_A : Unit) (n : ℕ)
    [DecidableEq (GT n)] : Game :=
  PMF.pure (decide ((P n).dec2Weak ((b n)⁻¹ • (P n).rk (a n) (b n))
    ((P n).enc2 (a n • (P n).g) (m n) (r n)) = m n))

/-- Colluding proxy and delegatee (`a n ≠ 0`, `b n ≠ 0`) decrypt any second-level `AFGH`
ciphertext of `a` with probability `1` via `AFGH.Params.dec2Weak_smul_rk_enc2`. -/
theorem succProbability_afghCollusionGame_eq_one (P : ∀ n, AFGH.Params (q n) (G n) (GT n))
    (a b : ∀ n, ZMod (q n)) (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (m : ∀ n, GT n) (r : ∀ n, ZMod (q n)) [∀ n, DecidableEq (GT n)] (n : ℕ) :
    Game.succProbability (afghCollusionGame P a b m r () n) = 1 := by
  simp [Game.succProbability, afghCollusionGame,
    (P n).dec2Weak_smul_rk_enc2 (ha n) (hb n) (m n) (r n)]

end AFGHConcrete

end Cslib.Crypto.ProxyReEncryption
