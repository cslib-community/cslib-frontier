/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.ModSwitch

/-!
# Conditional Leveled BGV Arithmetic Circuit Evaluation

Formalizes conditional `L`-level Ring-LWE BGV circuit evaluation over `Negacyclic (ZMod t) d`
with a caller-supplied descending modulus chain `q 0 ≤ q 1 ≤ ... ≤ q L` satisfying
`q ℓ ≡ q (ℓ + 1) [MOD t]`:

1. **Parameter chain** (`LeveledParams`, `LeveledParams.ValidRelinKeys`,
   `LeveledParams.ValidFreshInputs`, `LeveledParams.SatisfiesChain`): enforces `2 ≤ t`,
   `0 < q ℓ`, `q ℓ ≤ q (ℓ + 1)`, `q ℓ ≡ q (ℓ + 1) [MOD t]`, and `q ℓ ≤ 2 ^ (ksLen ℓ * b ℓ)`;
   relinearization keys satisfy the shared `Cslib.Crypto.RLWE.IsKSK` with `t`-scaled errors.
2. **Leveled circuits & noise tracking** (`Circuit`, `Circuit.evalPlain`, `Circuit.evalCt`,
   `Circuit.noiseBound`, `Circuit.addFactor`, `Circuit.maxAddFactor`): supports level-`L` inputs,
   same-level ciphertext additions, multiply-relinearize-and-modSwitch (`mulModSwitch`), and
   standalone modulus switches (`modSwitch`).
3. **Conditional correctness** (`circuit_eval_phase_and_noise_le`, `Circuit.noiseBound_le_of_chain`,
   `leveledEval_correct_of_chain`): inductive phase/noise invariant and conditional leveled
   evaluation correctness under caller-supplied compatible inputs and relinearization keys,
   `P.SatisfiesChain A B`, additive fan-in bound `c.maxAddFactor ≤ A`, and `2 * (A * B) < q 0`.

## Scope

This module proves conditional leveled-evaluation correctness for an already level-indexed
expression `Circuit` under caller-supplied parameter, key, input, and noise-chain hypotheses with
deterministic worst-case `ℓ_∞` bounds on fresh ciphertexts, KSK errors, and the shared integer
secret `s_int`. It does not construct a BGV parameter or key-generation family, compact
depth-bounded circuit compilation, sampled-noise decryption failure bounds, key-switching between
distinct level secrets, or uniform polynomial runtime certificates; those full-scheme obligations
belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.LeveledParams`: `L`-level BGV modulus-chain parameters.
* `Cslib.Crypto.RLWE.BGV.Circuit`: level-indexed BGV arithmetic circuits.
* `Cslib.Crypto.RLWE.BGV.Circuit.evalPlain`, `Cslib.Crypto.RLWE.BGV.Circuit.evalCt`,
  `Cslib.Crypto.RLWE.BGV.Circuit.noiseBound`: plaintext evaluation, homomorphic ciphertext
  evaluation, and recursive worst-case `ℓ_∞` phase-noise bound.

## Main results

* `Cslib.Crypto.RLWE.BGV.circuit_eval_phase_and_noise_le`: inductive phase and noise invariant for
  leveled BGV circuits.
* `Cslib.Crypto.RLWE.BGV.Circuit.noiseBound_le_of_chain`,
  `Cslib.Crypto.RLWE.BGV.leveledEval_correct_of_chain`: chain-invariant noise bound and
  conditional `L`-level BGV evaluation correctness under caller-supplied chain and fan-in bounds.

## References

Background reference for leveled BGV circuit evaluation:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Leveled Parameter Chain and Circuit Model -/

/-- Parameter chain for `L`-level BGV evaluation over `Negacyclic (ZMod t) d`: level `L` is the
fresh level and level `0` is the bottom output level, enforcing `2 ≤ t`, positive moduli, the
descending chain `q ℓ ≤ q (ℓ + 1)`, and `q ℓ ≡ q (ℓ + 1) [MOD t]`. Coprimality of `t` and the
moduli is needed only by the confidentiality reductions and is assumed there. -/
structure LeveledParams (d t L : ℕ) where
  /-- Level moduli `q 0 ≤ q 1 ≤ ... ≤ q L`. -/
  q : ℕ → ℕ
  /-- Base-`2^(b ℓ)` gadget bit-width at level `ℓ`. -/
  b : ℕ → ℕ
  /-- Gadget decomposition length at level `ℓ`. -/
  ksLen : ℕ → ℕ
  /-- `ℓ_∞` noise bound for fresh encryptions at level `L`. -/
  freshBd : ℕ
  /-- `ℓ_∞` bound on KSK error polynomials across all levels. -/
  kskBd : ℕ
  /-- `ℓ_∞` bound on the integer secret key `s_int`. -/
  secretBd : ℕ
  /-- Plaintext modulus satisfies `2 ≤ t`. -/
  ht : 2 ≤ t
  /-- Every level modulus is positive. -/
  hq_pos : ∀ ℓ ≤ L, 0 < q ℓ
  /-- Level moduli are nondecreasing from bottom (`0`) to top (`L`). -/
  hq_mono : ∀ ℓ < L, q ℓ ≤ q (ℓ + 1)
  /-- Critical BGV modulus-switching congruence: `q ℓ ≡ q (ℓ + 1) [MOD t]`. -/
  hq_mod : ∀ ℓ < L, q ℓ ≡ q (ℓ + 1) [MOD t]
  /-- Base-`2^(b ℓ)` decomposition covers `q ℓ`. -/
  hq_decomp : ∀ ℓ ≤ L, q ℓ ≤ 2 ^ (ksLen ℓ * b ℓ)

/-- Every level modulus `q ℓ` (`ℓ ≤ L`) in `LeveledParams` is nonzero. -/
theorem LeveledParams.q_ne_zero {d t L : ℕ} (P : LeveledParams d t L)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) : P.q ℓ ≠ 0 :=
  (P.hq_pos ℓ hℓ).ne'

/-- A leveled arithmetic circuit of depth `L` over `Negacyclic (ZMod t) d`, indexed by its output
level `ℓ ≤ L`. -/
inductive Circuit (d t L : ℕ) : ℕ → Type
  /-- Fresh input ciphertext at top level `L`. -/
  | input (idx : ℕ) : Circuit d t L L
  /-- Homomorphic addition at the same level `ℓ`. -/
  | add {ℓ : ℕ} (c₁ c₂ : Circuit d t L ℓ) : Circuit d t L ℓ
  /-- Homomorphic multiplication + relinearization at `ℓ + 1` followed by modulus switch to `ℓ`. -/
  | mulModSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c₁ c₂ : Circuit d t L (ℓ + 1)) : Circuit d t L ℓ
  /-- Standalone modulus switch from `ℓ + 1` down to `ℓ`. -/
  | modSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c : Circuit d t L (ℓ + 1)) : Circuit d t L ℓ

/-- Plaintext semantics of a leveled BGV circuit over `Negacyclic (ZMod t) d`. -/
@[expose] def Circuit.evalPlain {d t L : ℕ} (inputs : ℕ → Negacyclic (ZMod t) d) :
    {ℓ : ℕ} → Circuit d t L ℓ → Negacyclic (ZMod t) d
  | _, .input idx => inputs idx
  | _, .add c₁ c₂ => c₁.evalPlain inputs + c₂.evalPlain inputs
  | _, .mulModSwitch _ c₁ c₂ => c₁.evalPlain inputs * c₂.evalPlain inputs
  | _, .modSwitch _ c => c.evalPlain inputs

/-- Homomorphic ciphertext evaluation of a leveled BGV circuit. -/
@[expose] def Circuit.evalCt {d t L : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ ℓ, KeySwitchKey d (P.q ℓ) (P.ksLen ℓ)) (cts : ℕ → Ciphertext d (P.q L)) :
    {ℓ : ℕ} → Circuit d t L ℓ → Ciphertext d (P.q ℓ)
  | _, .input idx => cts idx
  | _, .add c₁ c₂ => c₁.evalCt P rlk cts + c₂.evalCt P rlk cts
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      BGV.modSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (mulRelin (P.b (ℓ + 1)) (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
          (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts))
  | ℓ, .modSwitch _ c => BGV.modSwitch t (P.q (ℓ + 1)) (P.q ℓ) (c.evalCt P rlk cts)

/-- Real-valued worst-case `ℓ_∞` phase-noise bound tracked recursively across a BGV circuit. -/
@[expose] noncomputable def Circuit.noiseBound {d t L : ℕ} (P : LeveledParams d t L) :
    {ℓ : ℕ} → Circuit d t L ℓ → ℝ
  | _, .input _ => (P.freshBd : ℝ)
  | _, .add c₁ c₂ => c₁.noiseBound P + c₂.noiseBound P
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
          ((d : ℝ) * c₁.noiseBound P * c₂.noiseBound P +
            (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) *
              ((2 ^ P.b (ℓ + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))
  | ℓ, .modSwitch _ c =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) * c.noiseBound P +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))

/-- Every circuit noise bound is nonnegative. -/
theorem Circuit.noiseBound_nonneg {d t L ℓ : ℕ} (P : LeveledParams d t L)
    (c : Circuit d t L ℓ) : 0 ≤ c.noiseBound P := by
  induction c with
  | input _ => exact Nat.cast_nonneg _
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | mulModSwitch _ _ _ ih₁ ih₂ =>
      simp only [Circuit.noiseBound]
      positivity
  | modSwitch _ _ ih =>
      simp only [Circuit.noiseBound]
      positivity

/-- Additive fan-in at the output level of a circuit since the last modulus switch or input. -/
@[expose] def Circuit.addFactor {d t L : ℕ} : {ℓ : ℕ} → Circuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => c₁.addFactor + c₂.addFactor
  | _, .mulModSwitch _ _ _ => 1
  | _, .modSwitch _ _ => 1

/-- Maximum per-level additive fan-in occurring anywhere inside a leveled BGV circuit. -/
@[expose] def Circuit.maxAddFactor {d t L : ℕ} : {ℓ : ℕ} → Circuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => max (c₁.addFactor + c₂.addFactor) (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .mulModSwitch _ c₁ c₂ => max 1 (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .modSwitch _ c => max 1 c.maxAddFactor

/-- `c.addFactor ≤ c.maxAddFactor` for every circuit `c`. -/
theorem Circuit.addFactor_le_maxAddFactor {d t L ℓ : ℕ} (c : Circuit d t L ℓ) :
    c.addFactor ≤ c.maxAddFactor := by
  cases c <;> simp [Circuit.addFactor, Circuit.maxAddFactor]

/-- Per-level relinearization keys and `kskBd`-bounded `t`-scaled KSK errors for levels `≤ L`. -/
@[expose] def LeveledParams.ValidRelinKeys {d t L : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d) : Prop :=
  (∀ j ≤ L, IsKSK (P.b j) (castPoly (q := P.q j) s_int)
    ((castPoly (q := P.q j) s_int) ^ 2) (rlk j) fun r => (t : ℤ) • e_rlk j r) ∧
  (∀ j ≤ L, ∀ r i, |(e_rlk j r).coeffs i| ≤ P.kskBd)

/-- Fresh level-`L` ciphertexts validly encrypting `inputs` with `ℓ_∞` noise at most
`P.freshBd`. -/
@[expose] def LeveledParams.ValidFreshInputs {d t L : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (inputs : ℕ → Negacyclic (ZMod t) d)
    (cts : ℕ → Ciphertext d (P.q L)) : Prop :=
  ∀ idx, ∃ v : Negacyclic ℤ d,
    (cts idx).phase (castPoly (q := P.q L) s_int) = castPoly v ∧
    castPoly (q := t) v = inputs idx ∧ ∀ i : Fin d, |v.coeffs i| ≤ P.freshBd

/-- Explicit BGV level-modulus chain inequality maintaining noise invariant `B` across all `L`
levels for additive fan-in bound `A`. -/
@[expose] def LeveledParams.SatisfiesChain {d t L : ℕ} (P : LeveledParams d t L)
    (A : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ (P.freshBd : ℝ) ≤ B ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
        ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
          (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) *
            ((2 ^ P.b (j + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B) ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B)

/-! ### Inductive Noise Invariant and Leveled Correctness -/

private theorem abs_negacyclicMul_le_real {d : ℕ} {a b : Negacyclic ℤ d} {B₁ B₂ : ℝ}
    (ha : ∀ i : Fin d, |(a.coeffs i : ℝ)| ≤ B₁)
    (hb : ∀ j : Fin d, |(b.coeffs j : ℝ)| ≤ B₂) (i : Fin d) :
    |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * B₁ * B₂ := by
  let α : ℕ := Finset.univ.sup fun k : Fin d => (a.coeffs k).natAbs
  let β : ℕ := Finset.univ.sup fun k : Fin d => (b.coeffs k).natAbs
  have ha' (k : Fin d) : |a.coeffs k| ≤ α := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Finset.le_sup (f := fun k : Fin d => (a.coeffs k).natAbs) (Finset.mem_univ k)
  have hb' (k : Fin d) : |b.coeffs k| ≤ β := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Finset.le_sup (f := fun k : Fin d => (b.coeffs k).natAbs) (Finset.mem_univ k)
  obtain ⟨k₁, _, hk₁⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => (a.coeffs k).natAbs
  obtain ⟨k₂, _, hk₂⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => (b.coeffs k).natAbs
  have hα : (α : ℝ) ≤ B₁ := by
    simpa only [α, hk₁, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] using ha k₁
  have hβ : (β : ℝ) ≤ B₂ := by
    simpa only [β, hk₂, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] using hb k₂
  have hmul : |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * (α : ℝ) * (β : ℝ) := by
    simpa only [Negacyclic.coeffs_mul, Int.cast_abs, Int.cast_mul, Int.cast_natCast] using
      Int.cast_le (R := ℝ).mpr (abs_negacyclicMul_le ha' hb' i)
  exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg d)) hβ
    (Nat.cast_nonneg β) (mul_nonneg (Nat.cast_nonneg d) ((Nat.cast_nonneg α).trans hα)))

/-- Single-step BGV multiply + relinearize + modulus-switch invariant with real-valued noise
bounds `B₁`, `B₂`. -/
private theorem mulModSwitch_phase_and_noise_le {d t q q' b ℓ B_ksk B_s : ℕ} [NeZero q]
    (ht : 0 < t) (hmod : q' ≡ q [MOD t])
    (hdecomp : q ≤ 2 ^ (ℓ * b)) (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly (q := q) s_int) ((castPoly (q := q) s_int) ^ 2) rlk
      fun r => (t : ℤ) • e_rlk r)
    (he : ∀ r i, |(e_rlk r).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase (castPoly (q := q) s_int) = castPoly v₁)
    (hph₂ : ct₂.phase (castPoly (q := q) s_int) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    {B₁ B₂ : ℝ}
    (hv₁ : ∀ i : Fin d, |(v₁.coeffs i : ℝ)| ≤ B₁)
    (hv₂ : ∀ i : Fin d, |(v₂.coeffs i : ℝ)| ≤ B₂) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' (mulRelin b ℓ rlk ct₁ ct₂)).phase (castPoly (q := q') s_int) =
        castPoly v' ∧
      castPoly (q := t) v' = m₁ * m₂ ∧
      ∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤
        ((q' : ℝ) / (q : ℝ)) *
            ((d : ℝ) * B₁ * B₂ +
              (t : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
          ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨hmul_ph, hmul_mod, hks_bd⟩ := mulRelin_phase_and_ksNoise_le b ℓ B_ksk hdecomp
    (castPoly (q := q) s_int) rlk e_rlk hrlk he ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂
  let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_rlk
  let K : ℝ := (t : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
  have hmul_bd (i : Fin d) :
      |((v₁ * v₂ + (t : ℤ) • e_ks).coeffs i : ℝ)| ≤ (d : ℝ) * B₁ * B₂ + K := by
    have hprod := abs_negacyclicMul_le_real hv₁ hv₂ i
    have hks : |(((t : ℤ) • e_ks).coeffs i : ℝ)| ≤ K := by
      dsimp only [K]
      exact_mod_cast hks_bd i
    have htri : |((v₁ * v₂ + (t : ℤ) • e_ks).coeffs i : ℝ)| ≤
        |((v₁ * v₂).coeffs i : ℝ)| + |(((t : ℤ) • e_ks).coeffs i : ℝ)| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
        abs_add_le ((v₁ * v₂).coeffs i : ℝ) (((t : ℤ) • e_ks).coeffs i : ℝ)
    linarith
  obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ :=
    modSwitch_phase_and_noise_le ht (Nat.pos_of_ne_zero (NeZero.ne q)) hmod s_int hs _ _ hmul_ph
  refine ⟨v', hsw_ph, hsw_cast.trans hmul_mod, fun i => ?_⟩
  have h1 := hsw_bd i
  have h2 := mul_le_mul_of_nonneg_left (hmul_bd i)
    (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  linarith

/-- Inductive phase and noise invariant for leveled BGV circuits. -/
theorem circuit_eval_phase_and_noise_le {d t L ℓ : ℕ}
    (P : LeveledParams d t L) (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (c : Circuit d t L ℓ) :
    ∃ v : Negacyclic ℤ d,
      (c.evalCt P rlk cts).phase (castPoly (q := P.q ℓ) s_int) = castPoly v ∧
      castPoly (q := t) v = c.evalPlain inputs ∧
      ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ c.noiseBound P := by
  have ht_pos : 0 < t := by have := P.ht; omega
  induction c with
  | input idx =>
      obtain ⟨v, hph, hmod, hv⟩ := hfresh idx
      refine ⟨v, hph, hmod, fun i => ?_⟩
      simp only [Circuit.noiseBound]
      exact_mod_cast hv i
  | add c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      refine ⟨v₁ + v₂, by rw [Circuit.evalCt, Ciphertext.phase_add, hph₁, hph₂, map_add],
        by rw [Circuit.evalPlain, map_add, hmod₁, hmod₂], fun i => ?_⟩
      have htri : |((v₁ + v₂).coeffs i : ℝ)| ≤ |(v₁.coeffs i : ℝ)| + |(v₂.coeffs i : ℝ)| := by
        simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
          abs_add_le (v₁.coeffs i : ℝ) (v₂.coeffs i : ℝ)
      simp only [Circuit.noiseBound]
      linarith [hv₁ i, hv₂ i]
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      have hℓ1 : ℓ + 1 ≤ L := hℓ
      let : NeZero (P.q (ℓ + 1)) := ⟨P.q_ne_zero hℓ1⟩
      exact mulModSwitch_phase_and_noise_le ht_pos
        (P.hq_mod ℓ hℓ) (P.hq_decomp (ℓ + 1) hℓ1) s_int hs (rlk (ℓ + 1)) (e_rlk (ℓ + 1))
        (hrlk.1 (ℓ + 1) hℓ1) (hrlk.2 (ℓ + 1) hℓ1) (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts)
        v₁ v₂ (c₁.evalPlain inputs) (c₂.evalPlain inputs) hph₁ hph₂ hmod₁ hmod₂ hv₁ hv₂
  | @modSwitch ℓ hℓ c ih =>
      obtain ⟨v, hph, hmod, hv⟩ := ih
      obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := modSwitch_phase_and_noise_le ht_pos
        (P.hq_pos (ℓ + 1) hℓ) (P.hq_mod ℓ hℓ) s_int hs _ v hph
      refine ⟨v', hsw_ph, hsw_cast.trans hmod, fun i => ?_⟩
      have h1 := hsw_bd i
      have h2 := mul_le_mul_of_nonneg_left (hv i)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      simp only [Circuit.noiseBound]
      linarith

/-- Under `P.SatisfiesChain A B`, every circuit `c` with `c.maxAddFactor ≤ A` satisfies
`c.noiseBound P ≤ c.addFactor * B`. -/
theorem Circuit.noiseBound_le_of_chain {d t L ℓ A : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (hchain : P.SatisfiesChain A B)
    (c : Circuit d t L ℓ) (hA : c.maxAddFactor ≤ A) :
    c.noiseBound P ≤ (c.addFactor : ℝ) * B := by
  obtain ⟨hB, hfresh_le, hchain_mul, hchain_sw⟩ := hchain
  have hlift {k : ℕ} {x : Circuit d t L k} (hx : x.noiseBound P ≤ (x.addFactor : ℝ) * B)
      (hAx : x.maxAddFactor ≤ A) : x.noiseBound P ≤ (A : ℝ) * B :=
    hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (x.addFactor_le_maxAddFactor.trans hAx))
      hB)
  induction c with
  | input _ =>
      simpa only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
  | add c₁ c₂ ih₁ ih₂ =>
      have h1 := ih₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA)
      have h2 := ih₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA)
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_add]
      linarith
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      have hA₁ : c₁.maxAddFactor ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
      have hA₂ : c₂.maxAddFactor ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
      have h1 := hlift (ih₁ hA₁) hA₁
      have h2 := hlift (ih₂ hA₂) hA₂
      have hmul : (d : ℝ) * c₁.noiseBound P * c₂.noiseBound P ≤
          (d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
          (c₂.noiseBound_nonneg P)).trans
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d)
            (mul_nonneg (Nat.cast_nonneg A) hB)))
      set K : ℝ := (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) *
        ((2 ^ P.b (ℓ + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)
      have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hmul K)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_mul ℓ hℓ
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
      linarith
  | @modSwitch ℓ hℓ c ih =>
      have hAc : c.maxAddFactor ≤ A := le_trans (le_max_right _ _) hA
      have hstep := mul_le_mul_of_nonneg_left (hlift (ih hAc) hAc)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_sw ℓ hℓ
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
      linarith

/-- Conditional `L`-level BGV evaluation correctness under caller-supplied compatible inputs and
relinearization keys, the explicit level-modulus chain inequality `P.SatisfiesChain A B`, additive
fan-in bound `c.maxAddFactor ≤ A`, and bottom-level no-wrap guard `2 * (A * B) < q 0`. -/
theorem leveledEval_correct_of_chain {d t L A : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ))
    (c : Circuit d t L 0) (hA : c.maxAddFactor ≤ A) :
    decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) = c.evalPlain inputs := by
  let : NeZero (P.q 0) := ⟨P.q_ne_zero (Nat.zero_le L)⟩
  obtain ⟨v, hph, hmod, hv⟩ :=
    circuit_eval_phase_and_noise_le P s_int hs rlk e_rlk hrlk inputs cts hfresh c
  have hnb : c.noiseBound P ≤ (A : ℝ) * B :=
    (c.noiseBound_le_of_chain P hchain hA).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.addFactor_le_maxAddFactor.trans hA)) hchain.1)
  refine decrypt_of_phase (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) v
    (c.evalPlain inputs) hph hmod fun i => ?_
  have hi := hv i
  have hlt : (2 : ℝ) * |(v.coeffs i : ℝ)| < (P.q 0 : ℝ) := by linarith
  exact_mod_cast hlt

end Cslib.Crypto.RLWE.BGV
