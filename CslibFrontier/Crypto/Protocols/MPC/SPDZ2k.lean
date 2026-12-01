/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic

/-!
# $\mathsf{SPD}\mathbb{Z}_{2^k}$ Authenticated Secret Sharing and Ring `MACCheck` Soundness

This module formalizes the $\mathsf{SPD}\mathbb{Z}_{2^k}$ authentication mechanism of
[CramerDamgardEscuderoSchollXing2018] for dishonest-majority MPC over the ring $\mathbb{Z}_{2^k}$
by lifting shares and MACs into $\mathbb{Z}_{2^{k + s}}$ with an $s$-bit uniform MAC key
$\alpha \in \mathbb{Z}_{2^s}$ and an $s$-bit statistical security parameter $s$.

## Design and reuse

Rather than duplicating `SPDZ.AuthShare` and `SPDZ.macCheckProtocol`, this module works directly
with `SPDZ.AuthShare (2 ^ (k + s)) n` and `SPDZ.PartyCheckInput (2 ^ (k + s)) T` over
`ZMod (2 ^ (k + s))` ([DamgardPastroSmartZakarias2012];
[DamgardKellerLarraiaPastroSchollSmart2013]), whose linear, constant-addition, `mulOnline`, and
`checkResidual` definitions and `Valid` / completeness theorems hold verbatim over non-prime moduli.
The SPDZ2k-specific layer adds:

1. **Plaintext projection (`plaintextHom`, `AuthShare.plaintext`):** the canonical ring
   homomorphism `ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k)` extracting the low `k`-bit plaintext,
   showing that `AuthShare.mulOnline` over `ZMod (2 ^ (k + s))` computes products modulo `2 ^ k`
   while ignoring carries into the top `s` bits (`AuthShare.plaintext_mulOnline_eq_mul`).
2. **Zero-divisor linear root bounds (`card_filter_mul_cast_eq_le`,
   `card_filter_mul_cast_eq_le_one`):** because `2` divides the modulus `2 ^ (k + s)`, a nonzero
   opening error `err` can be a zero divisor (`2 ^ v * u` with `u` odd). Whenever `err` changes
   the `k`-bit plaintext (`plaintextHom k s err ≠ 0`, so `v < k`), the condition
   `err * α.cast = δ` in `ZMod (2 ^ (k + s))` determines `α mod 2 ^ (k + s - v)` uniquely, leaving
   at most **one** accepting key `α : ZMod (2 ^ s)` (`≤ 1 / 2 ^ s` single-opening soundness,
   `eval_ringSingleOpeningGame_le`). Conversely, errors divisible by `2 ^ (k + s - 1)` vanish in
   `ZMod (2 ^ k)` and accept half of all keys (`card_filter_mul_cast_eq_half`).
3. **Batch `MACCheck` standalone soundness (`ringMacCheckSoundnessGame`,
   `eval_ringMacCheckSoundnessGame_le`, `eval_ringMacCheckSoundnessAdvGame_le`):** for random
   `s`-bit linear-combination weights `χ : Fin T → ZMod (2 ^ s)` and an `s`-bit MAC key
   `α : ZMod (2 ^ s)`, even if the random combination `L = ∑ ℓ, (χ ℓ).cast * err ℓ` acquires higher
   `2`-adic valuation `k + m` (giving `2 ^ m` solutions in `α`), summing over `χ` via the sharp
   telescoping root bound limits the cheating probability against any adaptive shift `deltaShift χ`
   (or stateful prior adversary `adv : ProbComp S`) to `(s + 5) / (4 * 2 ^ s)`.
4. **Protocol residual bridge (`ringCheckResidual_add_eq_zero_iff`,
   `eval_ringMacCheck_of_authentic_le`):** reduces `SPDZ.PartyCheckInput.AuthenticFor` acceptance
   under an honest/corrupt key split `alpha.cast + corrKey` directly to
   `ringMacCheckSoundnessGame`.

Scope note: `SPDZ.AuthShare` and `SPDZ.macCheckProtocol` model authenticated online operations and
the residual commit-then-open check algebraically (`checkResidual`, `macCheckProtocol`); offline
triple/key generation and full UC emulation are outside the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.plaintextHom`: canonical ring homomorphism
  `ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.AuthShare.plaintext`: low `k`-bit plaintext of an
  authenticated share over `ZMod (2 ^ (k + s))`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringSingleOpeningGame`: standalone `ProbComp` single-opening
  cheating game with `s`-bit MAC key `α ← $ᵗ ZMod (2 ^ s)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckSoundnessGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckSoundnessAdvGame`: standalone `ProbComp`
  batch `MACCheck` cheating-equation games with `s`-bit weights and key.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.AuthShare.plaintext_mulOnline_eq_mul`: online Beaver
  multiplication over `ZMod (2 ^ (k + s))` reconstructs `sx.plaintext * sy.plaintext` in
  `ZMod (2 ^ k)` up to arbitrary high-bit congruence.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_le_one`: zero-divisor root bounds
  over `ZMod (2 ^ s)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_half`: sharpness boundary at high-bit
  errors `2 ^ (k + s - 1)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringSingleOpeningGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.probability_ringSingleOpeningGame_le`: `1 / 2 ^ s`
  single-opening soundness bound.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_batch_mul_cast_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.probability_ringMacCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheckSoundnessAdvGame_le`: `(s + 5) / (4 * 2 ^ s)`
  batch `MACCheck` cheating-equation soundness bounds.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringCheckResidual_add_eq_zero_iff`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheck_of_authentic_le`: reduction from authentic
  `SPDZ.PartyCheckInput` residual checks to `ringMacCheckSoundnessGame`.

## References

* [R. Cramer, I. Damgård, D. Escudero, P. Scholl, C. Xing, *$\mathsf{SPD}\mathbb{Z}_{2^k}$:
  Efficient MPC mod $2^k$ for Dishonest Majority*][CramerDamgardEscuderoSchollXing2018].
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ2k

open Finset Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped BigOperators ENNReal NNReal

/-! ### Plaintext projection and `ZMod (2 ^ (k + s))` authenticated operations -/

/-- Canonical ring homomorphism projecting `ZMod (2 ^ (k + s))` onto the low `k`-bit plaintext ring
`ZMod (2 ^ k)` ([CramerDamgardEscuderoSchollXing2018]). -/
@[expose] def plaintextHom (k s : ℕ) : ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k) :=
  ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right k s)) (ZMod (2 ^ k))

/-- Low `k`-bit plaintext represented by an authenticated share `sh` over `ZMod (2 ^ (k + s))`. -/
@[expose] def AuthShare.plaintext {k s n : ℕ} (sh : AuthShare (2 ^ (k + s)) n) : ZMod (2 ^ k) :=
  plaintextHom k s sh.secret

@[simp] theorem plaintextHom_cast (k s : ℕ) (x : ZMod (2 ^ s)) :
    plaintextHom k s (x.cast : ZMod (2 ^ (k + s))) = (x.val : ZMod (2 ^ k)) := by
  rw [ZMod.cast_eq_val, map_natCast]

@[simp] theorem plaintext_add {k s n : ℕ} (s₁ s₂ : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (s₁ + s₂) =
      AuthShare.plaintext (k := k) (s := s) s₁ + AuthShare.plaintext (k := k) (s := s) s₂ := by
  simp [AuthShare.plaintext]

@[simp] theorem plaintext_neg {k s n : ℕ} (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (-sh) = -AuthShare.plaintext (k := k) (s := s) sh := by
  simp [AuthShare.plaintext]

@[simp] theorem plaintext_sub {k s n : ℕ} (s₁ s₂ : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (s₁ - s₂) =
      AuthShare.plaintext (k := k) (s := s) s₁ - AuthShare.plaintext (k := k) (s := s) s₂ := by
  simp [AuthShare.plaintext]

@[simp] theorem plaintext_smul {k s n : ℕ} (c : ZMod (2 ^ (k + s)))
    (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (c • sh) =
      plaintextHom k s c * AuthShare.plaintext (k := k) (s := s) sh := by
  simp [AuthShare.plaintext]

@[simp] theorem plaintext_addConst {k s n : ℕ} [NeZero n] (e : ZMod (2 ^ (k + s)))
    (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (AuthShare.addConst e sh) =
      AuthShare.plaintext (k := k) (s := s) sh + plaintextHom k s e := by
  simp [AuthShare.plaintext]

/-- Online Beaver multiplication over `ZMod (2 ^ (k + s))` projects to the exact product of `k`-bit
plaintexts in `ZMod (2 ^ k)` whenever the opened masks `(d, e)` and triple product `sc` agree with
`sx - sa`, `sy - sb`, and `sa * sb` modulo `2 ^ k`, tolerating arbitrary carries into the upper
`s` bits ([CramerDamgardEscuderoSchollXing2018]). -/
theorem AuthShare.plaintext_mulOnline_eq_mul {k s n : ℕ} [NeZero n]
    (sx sy sa sb sc : AuthShare (2 ^ (k + s)) n) (d e : ZMod (2 ^ (k + s)))
    (hd : plaintextHom k s d =
      AuthShare.plaintext (k := k) (s := s) sx - AuthShare.plaintext (k := k) (s := s) sa)
    (he : plaintextHom k s e =
      AuthShare.plaintext (k := k) (s := s) sy - AuthShare.plaintext (k := k) (s := s) sb)
    (hc : AuthShare.plaintext (k := k) (s := s) sc =
      AuthShare.plaintext (k := k) (s := s) sa * AuthShare.plaintext (k := k) (s := s) sb) :
    AuthShare.plaintext (k := k) (s := s) (AuthShare.mulOnline sa sb sc d e) =
      AuthShare.plaintext (k := k) (s := s) sx * AuthShare.plaintext (k := k) (s := s) sy := by
  simp only [AuthShare.plaintext, AuthShare.secret_mulOnline, map_add, map_mul] at hd he hc ⊢
  rw [hd, he, hc]
  ring

/-! ### Two-adic zero-divisor root bounds over `ZMod (2 ^ (k + s))` -/

/-- A residue `L : ZMod (2 ^ (k + s))` vanishes under `plaintextHom k s` if and only if
`2 ^ k ∣ L.val`. -/
theorem plaintextHom_eq_zero_iff_dvd {k s : ℕ} (L : ZMod (2 ^ (k + s))) :
    plaintextHom k s L = 0 ↔ 2 ^ k ∣ L.val := by
  rw [plaintextHom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- Divisibility cancellation for `2 ^ m ∣ n * d` using `n.factorization 2` when `n ≠ 0`. -/
private theorem pow_sub_factorization_dvd_of_pow_dvd_mul {m n d : ℕ} (hn : n ≠ 0)
    (hdvd : 2 ^ m ∣ n * d) :
    2 ^ (m - n.factorization 2) ∣ d := by
  set v := n.factorization 2
  have hsplit : 2 ^ v * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ (m - v)) (ordCompl[2] n) :=
    (Nat.coprime_ordCompl Nat.prime_two hn).pow_left _
  rw [← hsplit] at hdvd
  by_cases hvm : m ≤ v
  · rw [Nat.sub_eq_zero_of_le hvm, pow_zero]
    exact one_dvd d
  · have hm : m = v + (m - v) := by omega
    have hmul : 2 ^ v * 2 ^ (m - v) ∣ 2 ^ v * (ordCompl[2] n * d) := by
      rw [← mul_assoc, ← pow_add, ← hm]
      exact hdvd
    have hdiv : 2 ^ (m - v) ∣ ordCompl[2] n * d :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp hmul
    exact hcop.dvd_of_dvd_mul_left hdiv

/-- Two elements `a, b : ZMod (2 ^ s)` with `b.val ≤ a.val` solving `L * α.cast = δ` satisfy
`2 ^ (k + s) ∣ L.val * (a.val - b.val)`. -/
private theorem dvd_mul_sub_of_mul_cast_eq {k s : ℕ} {L δ : ZMod (2 ^ (k + s))}
    {a b : ZMod (2 ^ s)} (hle : b.val ≤ a.val)
    (ha : L * (a.cast : ZMod (2 ^ (k + s))) = δ)
    (hb : L * (b.cast : ZMod (2 ^ (k + s))) = δ) :
    2 ^ (k + s) ∣ L.val * (a.val - b.val) := by
  have hdiff : ((L.val * (a.val - b.val) : ℕ) : ZMod (2 ^ (k + s))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_sub hle, ← ZMod.cast_eq_val a,
      ← ZMod.cast_eq_val b]
    linear_combination ha - hb
  exact (ZMod.natCast_eq_zero_iff _ _).mp hdiff

/-- Counting solutions in `{d < 2 ^ s | 2 ^ j ∣ d}` for `j ≤ s` via `ZMod.card_filter_dvd_val`. -/
private theorem card_filter_range_pow_dvd {s j : ℕ} (hj : j ≤ s) :
    #{d ∈ Finset.range (2 ^ s) | 2 ^ j ∣ d} = 2 ^ (s - j) := by
  have hdvd : 2 ^ j ∣ 2 ^ s := Nat.pow_dvd_pow 2 hj
  have hcard := ZMod.card_filter_dvd_val (N := 2 ^ s) hdvd
  rw [Nat.pow_div hj (by positivity)] at hcard
  rw [← hcard]
  refine Finset.card_bij (fun d _ => (d : ZMod (2 ^ s))) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_cast_of_lt hd.left]
    exact hd.right
  · intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt hd₁.left, ZMod.val_cast_of_lt hd₂.left] at hv
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), hx⟩,
      ZMod.natCast_zmod_val x⟩

/-- Exact telescoping identity `1 + ∑ t < m, 2 ^ t = 2 ^ m`. -/
private theorem one_add_sum_fin_pow {s m : ℕ} (hm : m ≤ s) :
    1 + ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) = 2 ^ m := by
  have hsplit : ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) =
      ∑ i ∈ Finset.range m, 2 ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 2 ^ i else 0) s, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsplit]
  clear hsplit hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Existence of a `.val`-minimal element in any nonempty `Finset (ZMod n)`. -/
private theorem exists_min_val_mem {n : ℕ} {F : Finset (ZMod n)} (hne : F.Nonempty) :
    ∃ x₀ ∈ F, ∀ x ∈ F, x₀.val ≤ x.val := by
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty (hne.image ZMod.val)
  have hm_mem : m ∈ F.image ZMod.val := Finset.mem_of_min hm
  rw [Finset.mem_image] at hm_mem
  obtain ⟨x₀, hx₀, rfl⟩ := hm_mem
  refine ⟨x₀, hx₀, fun x hx => Finset.min_le_of_eq (Finset.mem_image_of_mem ZMod.val hx) hm⟩

/-- **Sharp telescoping root bound for `ZMod (2 ^ (k + s))`** over `s`-bit keys `ZMod (2 ^ s)`:
for every `L δ : ZMod (2 ^ (k + s))`, the number of keys `α : ZMod (2 ^ s)` satisfying
`L * α.cast = δ` is bounded by `1 + ∑ t : Fin s, if 2 ^ (k + t + 1) ∣ L.val then 2 ^ t else 0`. -/
theorem card_filter_mul_cast_eq_le (k s : ℕ) (L δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | L * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤
      1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) := by
  let F := Finset.univ.filter fun α : ZMod (2 ^ s) => L * (α.cast : ZMod (2 ^ (k + s))) = δ
  change F.card ≤ _
  by_cases hne : F.Nonempty
  · obtain ⟨α₀, hα₀, hmin⟩ := exists_min_val_mem hne
    have hα₀_eq : L * (α₀.cast : ZMod (2 ^ (k + s))) = δ := (Finset.mem_filter.mp hα₀).right
    let D' := (Finset.range (2 ^ s)).filter fun d => 2 ^ (k + s) ∣ L.val * d
    have hF_le : F.card ≤ D'.card := by
      refine Finset.card_le_card_of_injOn (fun α => α.val - α₀.val) ?_ ?_
      · intro α hα
        have hα_eq : L * (α.cast : ZMod (2 ^ (k + s))) = δ := (Finset.mem_filter.mp hα).right
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, D']
        refine ⟨by have := ZMod.val_lt α; omega, ?_⟩
        exact dvd_mul_sub_of_mul_cast_eq (hmin α hα) hα_eq hα₀_eq
      · intro α₁ h₁ α₂ h₂ hdiff
        have hm₁ := hmin α₁ h₁
        have hm₂ := hmin α₂ h₂
        dsimp only at hdiff
        exact ZMod.val_injective (2 ^ s) (by omega)
    by_cases hL0 : L.val = 0
    · have hsum :
          1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) = 2 ^ s := by
        simpa [hL0] using one_add_sum_fin_pow (s := s) (m := s) le_rfl
      rw [hsum]
      exact hF_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    · set w := L.val.factorization 2
      have hpow_le : 2 ^ w ≤ L.val := Nat.ordProj_le 2 hL0
      have hw_lt : w < k + s :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hpow_le.trans_lt (ZMod.val_lt L))
      by_cases hwk : w ≤ k
      · have hle_one : D'.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
          simp only [Finset.mem_filter, Finset.mem_range, D'] at hd₁ hd₂
          have hdvd₁ := pow_sub_factorization_dvd_of_pow_dvd_mul hL0 hd₁.right
          have hdvd₂ := pow_sub_factorization_dvd_of_pow_dvd_mul hL0 hd₂.right
          have hs_le : 2 ^ s ≤ 2 ^ (k + s - w) := Nat.pow_le_pow_right (by omega) (by omega)
          have hz₁ : d₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd₁ (hd₁.left.trans_le hs_le)
          have hz₂ : d₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd₂ (hd₂.left.trans_le hs_le)
          exact hz₁.trans hz₂.symm
        exact hF_le.trans (hle_one.trans (Nat.le_add_right 1 _))
      · set m := w - k
        have hm_le : m ≤ s := by omega
        have hD'_sub : D' ⊆ (Finset.range (2 ^ s)).filter fun d => 2 ^ (s - m) ∣ d := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_range, D'] at hd ⊢
          refine ⟨hd.left, ?_⟩
          have hdvd := pow_sub_factorization_dvd_of_pow_dvd_mul hL0 hd.right
          rwa [show k + s - w = s - m by omega] at hdvd
        have hD'_le : D'.card ≤ 2 ^ m := by
          calc D'.card ≤ ((Finset.range (2 ^ s)).filter fun d => 2 ^ (s - m) ∣ d).card :=
                Finset.card_le_card hD'_sub
            _ = 2 ^ (s - (s - m)) := card_filter_range_pow_dvd (Nat.sub_le s m)
            _ = 2 ^ m := by rw [show s - (s - m) = m by omega]
        have hrhs :
            2 ^ m ≤ 1 + ∑ t : Fin s,
              (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) := by
          rw [← one_add_sum_fin_pow hm_le]
          refine Nat.add_le_add_left (Finset.sum_le_sum fun t _ => ?_) 1
          split_ifs with ht hdvd
          · exact le_rfl
          · exfalso
            have hk_le : k + t.val + 1 ≤ w := by omega
            exact hdvd ((Nat.pow_dvd_pow 2 hk_le).trans (Nat.ordProj_dvd L.val 2))
          · exact Nat.zero_le _
          · exact le_rfl
        exact hF_le.trans (hD'_le.trans hrhs)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Single-opening SPDZ2k uniqueness over `ZMod (2 ^ s)`**
([CramerDamgardEscuderoSchollXing2018]): whenever `¬ 2 ^ (k + 1) ∣ err.val` (in particular whenever
`plaintextHom k s err ≠ 0`, i.e., `err` alters the `k`-bit plaintext), at most **one** key
`α : ZMod (2 ^ s)` satisfies `err * α.cast = δ` in `ZMod (2 ^ (k + s))`. -/
theorem card_filter_mul_cast_eq_le_one {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | err * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤ 1 := by
  have hnot_k : ¬ 2 ^ k ∣ err.val := fun hdvd => herr ((plaintextHom_eq_zero_iff_dvd err).mpr hdvd)
  have hle := card_filter_mul_cast_eq_le k s err δ
  have hzero : ∀ t : Fin s, ¬ 2 ^ (k + t.val + 1) ∣ err.val := fun t hdvd =>
    hnot_k ((Nat.pow_dvd_pow 2 (by omega : k ≤ k + t.val + 1)).trans hdvd)
  simpa [hzero] using hle

/-- **Tightness boundary:** an error `e = 2 ^ (k + s - 1)` in `ZMod (2 ^ (k + s))` (`k ≥ 1, s ≥ 1`)
leaves the `k`-bit plaintext invariant (`plaintextHom k s e = 0`) and is accepted by `2 ^ (s - 1)`
keys (half of `ZMod (2 ^ s)`). -/
theorem card_filter_mul_cast_eq_half {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    let e : ZMod (2 ^ (k + s)) := ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))
    plaintextHom k s e = 0 ∧
      #{α : ZMod (2 ^ s) | e * (α.cast : ZMod (2 ^ (k + s))) = 0} = 2 ^ (s - 1) := by
  intro e
  have hlt : 2 ^ (k + s - 1) < 2 ^ (k + s) := Nat.pow_lt_pow_right (by omega) (by omega)
  have he_val : e.val = 2 ^ (k + s - 1) := ZMod.val_cast_of_lt hlt
  refine ⟨(plaintextHom_eq_zero_iff_dvd e).mpr ?_, ?_⟩
  · rw [he_val]
    exact Nat.pow_dvd_pow 2 (by omega)
  · have h2dvd : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    have hcard := ZMod.card_filter_dvd_val (N := 2 ^ s) h2dvd
    rw [Nat.pow_div hs (by positivity)] at hcard
    rw [← hcard]
    congr 1
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmul : e * (α.cast : ZMod (2 ^ (k + s))) =
        ((2 ^ (k + s - 1) * α.val : ℕ) : ZMod (2 ^ (k + s))) := by
      rw [Nat.cast_mul, ZMod.cast_eq_val]
    rw [hmul, ZMod.natCast_eq_zero_iff, show k + s = (k + s - 1) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (k + s - 1))

/-! ### Single-opening and batch `MACCheck` standalone soundness games -/

/-- Standalone single-opening SPDZ2k cheating game: samples a uniform `s`-bit MAC key
`α ← $ᵗ ZMod (2 ^ s)` and checks whether `err * α.cast = deltaShift` in `ZMod (2 ^ (k + s))`. -/
noncomputable def ringSingleOpeningGame (k s : ℕ)
    (err deltaShift : ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod (2 ^ s)
  return decide (err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift)

/-- Standalone single-opening SPDZ2k soundness (`≤ 1 / 2 ^ s`) in `ℝ≥0∞`
([CramerDamgardEscuderoSchollXing2018]): whenever `err` changes the `k`-bit plaintext
(`plaintextHom k s err ≠ 0`), at most one `s`-bit key accepts the forgery. -/
theorem eval_ringSingleOpeningGame_le {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (deltaShift : ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringSingleOpeningGame k s err deltaShift)) true ≤ (2 ^ s : ℝ≥0∞)⁻¹ := by
  simp only [ringSingleOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun alpha : ZMod (2 ^ s) =>
          decide (err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift)) ⁻¹' {true} =
        {alpha : ZMod (2 ^ s) | err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift} := by
    ext alpha
    simp
  rw [hpre]
  calc (PMF.uniformOfFintype (ZMod (2 ^ s))).toOuterMeasure
        {alpha : ZMod (2 ^ s) | err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift}
      ≤ ((1 : ℕ) : ℝ≥0∞) / (2 ^ s : ℕ) := by
        refine PMF.toOuterMeasure_uniformOfFintype_le_div (by positivity) ?_
        rw [ZMod.card, mul_comm 1 (2 ^ s)]
        exact Nat.mul_le_mul_left (2 ^ s) (card_filter_mul_cast_eq_le_one herr deltaShift)
    _ = (2 ^ s : ℝ≥0∞)⁻¹ := by rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- Real-valued single-opening SPDZ2k soundness bound (`≤ 1 / 2 ^ s`). -/
theorem probability_ringSingleOpeningGame_le {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (deltaShift : ZMod (2 ^ (k + s))) :
    Pr[ringSingleOpeningGame k s err deltaShift] ≤ 1 / (2 ^ s : ℝ) := by
  have h := eval_ringSingleOpeningGame_le herr deltaShift
  have hcast : ((2 ^ s : ℝ≥0∞)⁻¹).toReal = 1 / (2 ^ s : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
  rw [← hcast]
  exact ENNReal.toReal_mono (by simp) h

/-- Counting `χ₀ : ZMod (2 ^ s)` making `2 ^ (k + t + 1)` divide `(χ₀.cast * e + R).val` when
`plaintextHom k s e ≠ 0`. -/
private theorem card_filter_linear_pow_dvd_le {k s : ℕ} {e : ZMod (2 ^ (k + s))}
    (he : plaintextHom k s e ≠ 0) (R : ZMod (2 ^ (k + s))) (t : Fin s) :
    #{χ₀ : ZMod (2 ^ s) |
        2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R).val} ≤
      if t.val + 2 ≤ s then 2 ^ (s - (t.val + 2)) else 1 := by
  let F := Finset.univ.filter fun χ₀ : ZMod (2 ^ s) =>
    2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R).val
  change F.card ≤ _
  by_cases hne : F.Nonempty
  · obtain ⟨χ₀, hχ₀, hmin⟩ := exists_min_val_mem hne
    have hχ₀_dvd : 2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R).val :=
      (Finset.mem_filter.mp hχ₀).right
    have hnot_k : ¬ 2 ^ k ∣ e.val := fun hd => he ((plaintextHom_eq_zero_iff_dvd e).mpr hd)
    have he0 : e.val ≠ 0 := fun hz => hnot_k (hz ▸ dvd_zero _)
    have hv_lt : e.val.factorization 2 < k := by
      by_contra hge
      exact hnot_k ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two he0).mpr (by omega))
    have hm_dvd_mod : 2 ^ (k + t.val + 1) ∣ 2 ^ (k + s) := Nat.pow_dvd_pow 2 (by omega)
    have hdvd_diff : ∀ χ ∈ F, 2 ^ (t.val + 2) ∣ χ.val - χ₀.val := by
      intro χ hχ
      have hχ_dvd : 2 ^ (k + t.val + 1) ∣ ((χ.cast : ZMod (2 ^ (k + s))) * e + R).val :=
        (Finset.mem_filter.mp hχ).right
      set proj := ZMod.castHom hm_dvd_mod (ZMod (2 ^ (k + t.val + 1)))
      have hsub0 : proj (((χ.cast : ZMod (2 ^ (k + s))) - (χ₀.cast : ZMod (2 ^ (k + s)))) * e) =
          0 := by
        have h1 : proj ((χ.cast : ZMod (2 ^ (k + s))) * e + R) = 0 := by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
          exact hχ_dvd
        have h0 : proj ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R) = 0 := by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
          exact hχ₀_dvd
        have hdiff :
            proj (((χ.cast : ZMod (2 ^ (k + s))) - (χ₀.cast : ZMod (2 ^ (k + s)))) * e) =
              proj ((χ.cast : ZMod (2 ^ (k + s))) * e + R) -
                proj ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R) := by
          simp only [map_mul, map_sub, map_add]
          ring
        rw [hdiff, h1, h0, sub_self]
      have hdvd_mul : 2 ^ (k + t.val + 1) ∣ e.val * (χ.val - χ₀.val) := by
        have hcast : ((e.val * (χ.val - χ₀.val) : ℕ) : ZMod (2 ^ (k + t.val + 1))) = 0 := by
          have hsub_cast :
              proj (((χ.cast : ZMod (2 ^ (k + s))) - (χ₀.cast : ZMod (2 ^ (k + s)))) * e) =
                ((e.val * (χ.val - χ₀.val) : ℕ) : ZMod (2 ^ (k + t.val + 1))) := by
            rw [ZMod.cast_eq_val χ, ZMod.cast_eq_val χ₀, map_mul, map_sub, map_natCast,
              map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val e, Nat.cast_mul,
              Nat.cast_sub (hmin χ hχ), mul_comm]
          exact hsub_cast.symm.trans hsub0
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd_v := pow_sub_factorization_dvd_of_pow_dvd_mul he0 hdvd_mul
      exact (Nat.pow_dvd_pow 2 (by omega : t.val + 2 ≤ k + t.val + 1 - e.val.factorization 2)).trans
        hdvd_v
    split_ifs with hts
    · rw [← card_filter_range_pow_dvd hts]
      refine Finset.card_le_card_of_injOn (fun χ => χ.val - χ₀.val) ?_ ?_
      · intro χ hχ
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨by have := ZMod.val_lt χ; omega, hdvd_diff χ hχ⟩
      · intro χ₁ h₁ χ₂ h₂ hdiff
        have hm₁ := hmin χ₁ h₁
        have hm₂ := hmin χ₂ h₂
        dsimp only at hdiff
        exact ZMod.val_injective (2 ^ s) (by omega)
    · refine Finset.card_le_one.mpr fun χ₁ h₁ χ₂ h₂ => ?_
      have hlt_pow : 2 ^ s < 2 ^ (t.val + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hz₁ : χ₁.val - χ₀.val = 0 := Nat.eq_zero_of_dvd_of_lt (hdvd_diff χ₁ h₁)
        ((by have := ZMod.val_lt χ₁; omega : χ₁.val - χ₀.val < 2 ^ s).trans hlt_pow)
      have hz₂ : χ₂.val - χ₀.val = 0 := Nat.eq_zero_of_dvd_of_lt (hdvd_diff χ₂ h₂)
        ((by have := ZMod.val_lt χ₂; omega : χ₂.val - χ₀.val < 2 ^ s).trans hlt_pow)
      have hm₁ := hmin χ₁ h₁
      have hm₂ := hmin χ₂ h₂
      exact ZMod.val_injective (2 ^ s) (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Batch `(α, χ₀)` counting bound** for SPDZ2k: when `err₀` alters the `k`-bit plaintext
(`plaintextHom k s err₀ ≠ 0`), at most `(s + 5) / 4 * 2 ^ s` pairs `(α, χ₀) : ZMod (2 ^ s) ×
ZMod (2 ^ s)` satisfy `(χ₀.cast * err₀ + R) * α.cast = deltaShift χ₀` for any residual `R` and
any adaptive shift `deltaShift` (exact for all `s ≥ 1`, and holds for `s = 0` as well). -/
theorem card_filter_batch_mul_cast_le {k s : ℕ} {err₀ : ZMod (2 ^ (k + s))}
    (herr₀ : plaintextHom k s err₀ ≠ 0) (R : ZMod (2 ^ (k + s)))
    (deltaShift : ZMod (2 ^ s) → ZMod (2 ^ (k + s))) :
    4 * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
        ((p.snd.cast : ZMod (2 ^ (k + s))) * err₀ + R) * p.fst.cast = deltaShift p.snd} ≤
      (s + 5) * 2 ^ s := by
  have hsum :
      #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
          ((p.snd.cast : ZMod (2 ^ (k + s))) * err₀ + R) * p.fst.cast = deltaShift p.snd} =
        ∑ χ₀ : ZMod (2 ^ s),
          #{α : ZMod (2 ^ s) |
            ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R) * α.cast = deltaShift χ₀} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun χ₀ _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hbound :
      ∑ χ₀ : ZMod (2 ^ s),
          #{α : ZMod (2 ^ s) |
            ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R) * α.cast = deltaShift χ₀} ≤
        2 ^ s + ∑ t : Fin s, 2 ^ t.val *
          #{χ₀ : ZMod (2 ^ s) |
            2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val} := by
    calc ∑ χ₀ : ZMod (2 ^ s),
          #{α : ZMod (2 ^ s) |
            ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R) * α.cast = deltaShift χ₀}
        ≤ ∑ χ₀ : ZMod (2 ^ s), (1 + ∑ t : Fin s,
            (if 2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val
              then 2 ^ t.val else 0)) :=
          Finset.sum_le_sum fun χ₀ _ => card_filter_mul_cast_eq_le k s _ _
      _ = 2 ^ s + ∑ χ₀ : ZMod (2 ^ s), ∑ t : Fin s,
            (if 2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val
              then 2 ^ t.val else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
            mul_one]
      _ = 2 ^ s + ∑ t : Fin s, ∑ χ₀ : ZMod (2 ^ s),
            (if 2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val
              then 2 ^ t.val else 0) := by rw [Finset.sum_comm]
      _ = 2 ^ s + ∑ t : Fin s, 2 ^ t.val *
            #{χ₀ : ZMod (2 ^ s) |
              2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val} := by
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ₀ _ => ?_
          split_ifs <;> simp
  have h4 :
      4 * ∑ t : Fin s, 2 ^ t.val *
          #{χ₀ : ZMod (2 ^ s) |
            2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val} ≤
        (s + 1) * 2 ^ s := by
    rw [Finset.mul_sum]
    calc ∑ t : Fin s, 4 * (2 ^ t.val *
            #{χ₀ : ZMod (2 ^ s) |
              2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val})
        ≤ ∑ t : Fin s, (if t.val + 1 = s then 2 * 2 ^ s else 2 ^ s) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hlin := card_filter_linear_pow_dvd_le herr₀ R t
          have hmul_le :
              4 * (2 ^ t.val * #{χ₀ : ZMod (2 ^ s) |
                  2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val}) ≤
                4 * 2 ^ t.val * (if t.val + 2 ≤ s then 2 ^ (s - (t.val + 2)) else 1) := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_left (4 * 2 ^ t.val) hlin
          refine hmul_le.trans ?_
          split_ifs with hts hlast
          · omega
          · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add,
              ← pow_add, show t.val + (2 + (s - (t.val + 2))) = s by omega]
          · rw [show 4 * 2 ^ t.val * 1 = 2 * 2 ^ (t.val + 1) by rw [mul_one, pow_succ']; ring,
              show t.val + 1 = s by omega]
          · exfalso
            omega
      _ ≤ (s + 1) * 2 ^ s := by
          cases s with
          | zero => simp
          | succ s' =>
            have hsum_ite :
                (∑ t : Fin (s' + 1),
                    (if t.val + 1 = s' + 1 then 2 * 2 ^ (s' + 1) else 2 ^ (s' + 1))) =
                  (∑ t : Fin (s' + 1), 2 ^ (s' + 1)) +
                    ∑ t : Fin (s' + 1), (if t = ⟨s', Nat.lt_succ_self s'⟩ then
                      2 ^ (s' + 1) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [Fin.ext_iff]
              split_ifs <;> omega
            rw [hsum_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              Finset.sum_ite_eq']
            simp [Nat.add_mul]
  calc 4 * ∑ χ₀ : ZMod (2 ^ s),
          #{α : ZMod (2 ^ s) |
            ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R) * α.cast = deltaShift χ₀}
      ≤ 4 * (2 ^ s + ∑ t : Fin s, 2 ^ t.val *
          #{χ₀ : ZMod (2 ^ s) |
            2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val}) :=
        Nat.mul_le_mul_left 4 hbound
    _ = 4 * 2 ^ s + 4 * ∑ t : Fin s, 2 ^ t.val *
          #{χ₀ : ZMod (2 ^ s) |
            2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R).val} := by ring
    _ ≤ 4 * 2 ^ s + (s + 1) * 2 ^ s := Nat.add_le_add_left h4 _
    _ = (s + 5) * 2 ^ s := by ring

/-- Standalone SPDZ2k batch `MACCheck` cheating-equation game
([CramerDamgardEscuderoSchollXing2018]): samples an independent `s`-bit MAC key
`α ← $ᵗ ZMod (2 ^ s)` and `s`-bit public linear-combination weights
`χ ← $ᵗ (Fin T → ZMod (2 ^ s))`, and tests whether the adversary's (possibly `χ`-adaptive) shift
`deltaShift χ` satisfies `(α.cast : ZMod (2 ^ (k + s))) * ∑ ℓ, (χ ℓ).cast * err ℓ = deltaShift χ`.
-/
noncomputable def ringMacCheckSoundnessGame (k s T : ℕ)
    (err : Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod (2 ^ s)
  let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
  return decide ((alpha.cast : ZMod (2 ^ (k + s))) *
    (∑ l : Fin T, (chi l).cast * err l) = deltaShift chi)

/-- Stateful randomized-adversary SPDZ2k batch `MACCheck` cheating-equation game: an arbitrary prior
computation `adv : ProbComp S` selects state `st` determining the error vector `err st` and
`χ`-adaptive shift `deltaShift st` before the independent key `α` and weights `χ` are sampled,
winning if some `err st l` changes the `k`-bit plaintext and the batch cheating equation holds. -/
noncomputable def ringMacCheckSoundnessAdvGame (k s T : ℕ) {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let st ← adv
  let alpha ← $ᵗ ZMod (2 ^ s)
  let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
  return decide ((∃ l : Fin T, plaintextHom k s (err st l) ≠ 0) ∧
    (alpha.cast : ZMod (2 ^ (k + s))) *
      (∑ l : Fin T, (chi l).cast * err st l) = deltaShift st chi)

/-- Splitting `Fin (T' + 1) → α` at coordinate `l₀ : Fin (T' + 1)` cleanly via
`Equiv.piFinSuccAbove`. -/
private def splitCoordEquiv (α : Type*) {T : ℕ} (l₀ : Fin T) :
    (Fin T → α) ≃ α × ({l : Fin T // l ≠ l₀} → α) where
  toFun f := (f l₀, fun l => f l.val)
  invFun | (x, rest), l => if h : l = l₀ then x else rest ⟨l, h⟩
  left_inv f := funext fun l => by
    by_cases h : l = l₀ <;> simp [h]
  right_inv := fun (x, rest) => by
    refine Prod.ext (by simp) (funext fun l => by simp [l.property])

/-- **Concrete `(s + 5) / (4 * 2 ^ s)` SPDZ2k batch `MACCheck` soundness bound**
([CramerDamgardEscuderoSchollXing2018]): whenever at least one opened error `err l₀` alters the
`k`-bit plaintext (`plaintextHom k s (err l₀) ≠ 0`), even against an adaptive shift
`deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))`, the cheating probability over
`s`-bit `α` and `s`-bit `χ` is at most `(s + 5) / (4 * 2 ^ s)`. -/
theorem eval_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift)) true ≤
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  obtain ⟨l₀, hl₀⟩ := herr
  let e : ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)) ≃
      ({l : Fin T // l ≠ l₀} → ZMod (2 ^ s)) × (ZMod (2 ^ s) × ZMod (2 ^ s)) :=
    { toFun := fun (alpha, chi) => ((splitCoordEquiv _ l₀ chi).snd, (alpha, chi l₀))
      invFun := fun (rest, (alpha, χ₀)) => (alpha, (splitCoordEquiv _ l₀).symm (χ₀, rest))
      left_inv := fun (alpha, chi) => by
        ext1
        · rfl
        · exact (splitCoordEquiv _ l₀).left_inv chi
      right_inv := fun (rest, (alpha, χ₀)) => by
        ext1
        · ext l
          change ((splitCoordEquiv _ l₀).symm (χ₀, rest)) l.val = rest l
          simp [splitCoordEquiv, l.property]
        · ext1
          · rfl
          · change ((splitCoordEquiv _ l₀).symm (χ₀, rest)) l₀ = χ₀
            simp [splitCoordEquiv] }
  have hprod :
      (ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift)) true =
        (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).toOuterMeasure
          {p | (p.fst.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, (p.snd l).cast * err l) = deltaShift p.snd} := by
    have hmap :
        ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift) =
          (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).map fun p =>
            decide ((p.fst.cast : ZMod (2 ^ (k + s))) *
              (∑ l : Fin T, (p.snd l).cast * err l) = deltaShift p.snd) := by
      simp only [ringMacCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      change ((PMF.uniformOfFintype (ZMod (2 ^ s))).bind fun alpha =>
          (PMF.uniformOfFintype (Fin T → ZMod (2 ^ s))).map fun chi =>
            decide ((alpha.cast : ZMod (2 ^ (k + s))) *
              (∑ l : Fin T, (chi l).cast * err l) = deltaShift chi)) = _
      exact PMF.uniformOfFintype_bind_map _
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext ⟨alpha, chi⟩
    simp
  rw [hprod]
  let P := {p : ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)) |
    (p.fst.cast : ZMod (2 ^ (k + s))) * (∑ l : Fin T, (p.snd l).cast * err l) = deltaShift p.snd}
  change (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).toOuterMeasure P ≤ _
  have hcond :
      (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).toOuterMeasure P ≤
        0 + ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
    refine PMF.toOuterMeasure_uniformOfFintype_cond_le e (fun _ => True) (fun p => p ∈ P) ?_ ?_
    · simp
    · intro rest _
      set R : ZMod (2 ^ (k + s)) :=
        ∑ l ∈ Finset.univ.filter (· ≠ l₀),
          (((if h : l = l₀ then (0 : ZMod (2 ^ s)) else rest ⟨l, h⟩).cast :
            ZMod (2 ^ (k + s))) * err l)
      let δ : ZMod (2 ^ s) → ZMod (2 ^ (k + s)) :=
        fun χ₀ => deltaShift ((splitCoordEquiv _ l₀).symm (χ₀, rest))
      have hsub :
          {q : ZMod (2 ^ s) × ZMod (2 ^ s) | e.symm (rest, q) ∈ P} ⊆
            {q : ZMod (2 ^ s) × ZMod (2 ^ s) |
              ((q.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * q.fst.cast = δ q.snd} := by
        intro ⟨alpha, χ₀⟩ hmem
        simp only [Set.mem_ofPred_eq, P] at hmem ⊢
        have hsum_split :
            (∑ l : Fin T,
                (((splitCoordEquiv _ l₀).symm (χ₀, rest) l).cast :
                  ZMod (2 ^ (k + s))) * err l) =
              (χ₀.cast : ZMod (2 ^ (k + s))) * err l₀ + R := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
          congr 1
          · simp [splitCoordEquiv]
          · rw [← Finset.filter_ne']
            refine Finset.sum_congr rfl fun l hl => ?_
            have hne : l ≠ l₀ := (Finset.mem_filter.mp hl).right
            simp [splitCoordEquiv, hne]
        have hmem' : (alpha.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, (((splitCoordEquiv _ l₀).symm (χ₀, rest) l).cast :
              ZMod (2 ^ (k + s))) * err l) = δ χ₀ := hmem
        rw [hsum_split, mul_comm] at hmem'
        exact hmem'
      refine (MeasureTheory.measure_mono hsub).trans ?_
      have hdiv := PMF.toOuterMeasure_uniformOfFintype_le_div
        (α := ZMod (2 ^ s) × ZMod (2 ^ s))
        (P := fun q : ZMod (2 ^ s) × ZMod (2 ^ s) =>
          ((q.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * q.fst.cast = δ q.snd)
        (A := s + 5) (B := 4 * 2 ^ s) (by positivity) ?_
      · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hdiv
      · rw [Fintype.card_prod, ZMod.card]
        calc (4 * 2 ^ s) * #{q : ZMod (2 ^ s) × ZMod (2 ^ s) |
              ((q.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * q.fst.cast = δ q.snd}
            = 2 ^ s * (4 * #{q : ZMod (2 ^ s) × ZMod (2 ^ s) |
                ((q.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * q.fst.cast = δ q.snd}) := by
              ring
          _ ≤ 2 ^ s * ((s + 5) * 2 ^ s) :=
              Nat.mul_le_mul_left (2 ^ s) (card_filter_batch_mul_cast_le hl₀ R δ)
          _ = (s + 5) * (2 ^ s * 2 ^ s) := by ring
  simpa only [zero_add] using hcond

/-- Real-valued `(s + 5) / (4 * 2 ^ s)` bound for `ringMacCheckSoundnessGame`. -/
theorem probability_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    Pr[ringMacCheckSoundnessGame k s T err deltaShift] ≤ ((s : ℝ) + 5) / (4 * (2 ^ s : ℝ)) := by
  have h := eval_ringMacCheckSoundnessGame_le herr deltaShift
  have hne_top : ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) ≠ ⊤ := by
    rw [div_eq_mul_inv]
    refine ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr ?_)
    exact mul_ne_zero (by norm_num) (pow_ne_zero s (by norm_num))
  ennreal_to_real using h

/-- Stateful randomized-adversary SPDZ2k batch `MACCheck` soundness bound
(`≤ (s + 5) / (4 * 2 ^ s)`): holds against any prior randomized computation `adv : ProbComp S` that
fixes `err st` and `deltaShift st` before the independent `s`-bit key `α` and weights `χ` are
sampled. -/
theorem eval_ringMacCheckSoundnessAdvGame_le {k s T : ℕ} {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T adv err deltaShift)) true ≤
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  unfold ringMacCheckSoundnessAdvGame
  rw [ProbComp.eval_bind]
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro st _
  by_cases herr : ∃ l : Fin T, plaintextHom k s (err st l) ≠ 0
  · have heq :
        (ProbComp.eval do
          let alpha ← $ᵗ ZMod (2 ^ s)
          let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
          return decide ((∃ l : Fin T, plaintextHom k s (err st l) ≠ 0) ∧
            (alpha.cast : ZMod (2 ^ (k + s))) *
              (∑ l : Fin T, (chi l).cast * err st l) = deltaShift st chi)) =
          ProbComp.eval (ringMacCheckSoundnessGame k s T (err st) (deltaShift st)) := by
      simp only [herr, true_and, ringMacCheckSoundnessGame]
    rw [heq]
    exact eval_ringMacCheckSoundnessGame_le herr (deltaShift st)
  · simp [herr]

/-! ### Protocol residual bridge to `SPDZ.macCheckProtocol` -/

/-- Under an honest/corrupt global MAC-key split `(alpha.cast : ZMod (2 ^ (k + s))) + corrKey`,
an authentic `SPDZ.PartyCheckInput (2 ^ (k + s)) T` batch with lifted `s`-bit weights
`fun l => (chi l).cast` and adversarial residual shift `deltaOpen` cancels to `0` if and only if
`alpha` and `chi` satisfy the SPDZ2k cheating equation against
`-(corrKey * L + deltaOpen)`. -/
theorem ringCheckResidual_add_eq_zero_iff {k s n T : ℕ} {alpha : ZMod (2 ^ s)}
    {corrKey : ZMod (2 ^ (k + s))} {shares : Fin T → AuthShare (2 ^ (k + s)) n}
    {opened : Fin T → OpenedValue (2 ^ (k + s))} {chi : Fin T → ZMod (2 ^ s)}
    {inp : Fin n → PartyCheckInput (2 ^ (k + s)) T}
    (hauth : PartyCheckInput.AuthenticFor
      ((alpha.cast : ZMod (2 ^ (k + s))) + corrKey) shares opened
      (fun l => ((chi l).cast : ZMod (2 ^ (k + s)))) inp)
    (deltaOpen : ZMod (2 ^ (k + s))) :
    (∑ i : Fin n, checkResidual (inp i)) + deltaOpen = 0 ↔
      (alpha.cast : ZMod (2 ^ (k + s))) *
          (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
            ((opened l).value - (shares l).secret)) =
        deltaOpen - corrKey * (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
            ((opened l).value - (shares l).secret)) := by
  rw [sum_checkResidual_add_eq_zero_iff hauth deltaOpen, linearCombAddHom_apply]
  constructor <;> intro h <;> linear_combination h

/-- End-to-end statistical soundness reduction for authentic `SPDZ.PartyCheckInput` residual checks
over `ZMod (2 ^ (k + s))`: if any opened value differs from its authenticated secret modulo `2 ^ k`
and the key split is `(alpha.cast + corrKey)` with uniform independent honest key share
`alpha ← $ᵗ ZMod (2 ^ s)` and weights `chi ← $ᵗ (Fin T → ZMod (2 ^ s))` (where the party MAC
shares may depend on `alpha` while keeping the underlying secrets `trueSecrets` fixed), the
residual check accepts under any `chi`-adaptive shift `deltaOpen chi` with probability at most
`(s + 5) / (4 * 2 ^ s)`. -/
theorem eval_ringMacCheck_of_authentic_le {k s n T : ℕ}
    {corrKey : ZMod (2 ^ (k + s))} {trueSecrets : Fin T → ZMod (2 ^ (k + s))}
    (shares : ZMod (2 ^ s) → Fin T → AuthShare (2 ^ (k + s)) n)
    (hsecret : ∀ alpha l, (shares alpha l).secret = trueSecrets l)
    {opened : Fin T → OpenedValue (2 ^ (k + s))}
    (inp : ZMod (2 ^ s) → (Fin T → ZMod (2 ^ s)) → Fin n → PartyCheckInput (2 ^ (k + s)) T)
    (hauth : ∀ alpha chi, PartyCheckInput.AuthenticFor
      ((alpha.cast : ZMod (2 ^ (k + s))) + corrKey) (shares alpha) opened
      (fun l => ((chi l).cast : ZMod (2 ^ (k + s)))) (inp alpha chi))
    (herr : ∃ l : Fin T, plaintextHom k s ((opened l).value - trueSecrets l) ≠ 0)
    (deltaOpen : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval do
        let alpha ← $ᵗ ZMod (2 ^ s)
        let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
        return decide ((∑ i : Fin n, checkResidual (inp alpha chi i)) + deltaOpen chi = 0))
      true ≤ ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  have heq :
      (do
          let alpha ← $ᵗ ZMod (2 ^ s)
          let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
          return decide ((∑ i : Fin n, checkResidual (inp alpha chi i)) + deltaOpen chi = 0)) =
        ringMacCheckSoundnessGame k s T
          (fun l => (opened l).value - trueSecrets l)
          (fun chi => deltaOpen chi - corrKey *
            (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
              ((opened l).value - trueSecrets l))) := by
    refine congrArg (fun f => ($ᵗ ZMod (2 ^ s)) >>= f) (funext fun alpha => ?_)
    refine congrArg (fun f => ($ᵗ (Fin T → ZMod (2 ^ s))) >>= f) (funext fun chi => ?_)
    simp only [ringCheckResidual_add_eq_zero_iff (hauth alpha chi) (deltaOpen chi), hsecret]
  rw [heq]
  exact eval_ringMacCheckSoundnessGame_le herr _

end Cslib.Crypto.Protocols.MPC.SPDZ2k
