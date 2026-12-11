/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.O2HCore
public import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target-Hiding Corollaries of One-Way to Hiding (O2H)

Building on `CslibFrontier.Crypto.Quantum.QROM.O2HCore`, this module derives independent-target
hiding bounds in the
Quantum Random Oracle Model (QROM) and non-degenerate finite witnesses:

* **General marginal multi-target hiding (`o2h_multi_target_hiding`)**: for a fixed base oracle `H`
  and an independent target-set distribution `ν : PMF Ω` with `∀ i, Pr[i ∈ S] ≤ δ`, reprogramming
  `H` on `S` shifts any `q`-query algorithm's acceptance probability by at most `2 * q * √δ`.
* **Single-target uniform hiding (`o2h_single_target_hiding`)**: `2 * q / √|ι|`.
* **Domain-separated (salted) multi-target hiding (`o2h_salted_multi_target_hiding`,
  `o2h_salted_bitstring_hiding`, `o2h_salted_embedded_hiding`)**: for `τ` independent uniform
  secrets embedded via `emb : Fin τ × ι₀ ↪ ι` into a shared random oracle (or directly on
  `Fin τ × ι₀`), simultaneously reprogramming all `τ` secret inputs changes a static `q`-query
  distinguisher's acceptance probability by at most `2 * q / √|ι₀|` (zero `√τ` loss; for
  `ι₀ = BitString secBits` with `secBits = 256`, `2 * q / √(2^256) = q / 2^127`). Note that
  `τ = 0` makes `Fin 0 × ι₀` empty (so `‖A.init‖ = 1` is vacuously unsatisfiable for `τ = 0` on
  `Fin τ × ι₀`, while `o2h_salted_embedded_hiding` remains non-vacuous for any nonempty `ι`).
* **Uniform random-oracle output hiding (`o2h_salted_ro_output_hiding`)**: averages over uniform
  `(H, s)` vs independent uniform `(H, y)` via an exact involutive reprogramming bijection,
  proving `|Pr[A(H(emb(·, s_·)))^H = 1] - Pr[A(y)^H = 1]| ≤ 2 * q / √|ι₀|` on a shared random
  oracle (static / non-adaptive reprogramming sub-step).

## Main definitions

* `Cslib.Crypto.QROM.reprogSaltedOracle`: deterministic reprogramming of an oracle `H : ι → α` on
  the
  embedded salted target set `{emb (j, s j) | j : Fin τ}`.

## Main results

* `Cslib.Crypto.QROM.expected_extractProb_le_of_marginal`: marginal upper bound on expected
  extraction
  probability.
* `Cslib.Crypto.QROM.o2h_multi_target_hiding`, `Cslib.Crypto.QROM.o2h_single_target_hiding`,
  `Cslib.Crypto.QROM.o2h_salted_multi_target_hiding`,
  `Cslib.Crypto.QROM.o2h_salted_bitstring_hiding`,
  `Cslib.Crypto.QROM.o2h_salted_embedded_hiding`, `Cslib.Crypto.QROM.o2h_salted_ro_output_hiding`:
  independent-target and uniform random-oracle output hiding bounds.
* `Cslib.Crypto.QROM.o2h_nonvacuous_witness`, `Cslib.Crypto.QROM.o2h_salted_nonvacuous_witness`,
  `Cslib.Crypto.QROM.o2h_semiclassical_nonvacuous_witness`: non-degenerate concrete witnesses
  satisfying
  `0 < LHS ≤ RHS < 1` (`1/16 ≤ 1/2`).

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`), Theorems 1 and 3.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

section TargetHiding

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

private theorem salted_fiber_card_mul {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (j₀ : Fin τ) (x₀ : ι₀) :
    (univ.filter fun s : Fin τ → ι₀ => s j₀ = x₀).card * Fintype.card ι₀ =
      Fintype.card (Fin τ → ι₀) := by
  let e : (Fin τ → ι₀) ≃ {s : Fin τ → ι₀ // s j₀ = x₀} × ι₀ :=
    { toFun := fun s => (⟨Function.update s j₀ x₀, by simp only [Function.update_self]⟩, s j₀)
      invFun := fun ⟨⟨s, _⟩, y⟩ => Function.update s j₀ y
      left_inv := fun s => by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
      right_inv := fun ⟨⟨s, hs⟩, y⟩ => by
        ext j
        · by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self, hs]
          · simp only [Function.update_of_ne hj]
        · simp only [Function.update_self] }
  calc
    (univ.filter fun s : Fin τ → ι₀ => s j₀ = x₀).card * Fintype.card ι₀
        = Fintype.card {s : Fin τ → ι₀ // s j₀ = x₀} * Fintype.card ι₀ := by
          rw [Fintype.card_subtype]
    _ = Fintype.card ({s : Fin τ → ι₀ // s j₀ = x₀} × ι₀) := (Fintype.card_prod _ _).symm
    _ = Fintype.card (Fin τ → ι₀) := (Fintype.card_congr e).symm

/-- Expected extraction probability over a target-set distribution `ν : PMF Ω` independent of the
fixed oracle `H` and algorithm `A`: if every input `i : ι` falls in `S ω` with probability at most
`δ`, then `E_ω[extractProb A H (S ω)] ≤ δ`. -/
theorem expected_extractProb_le_of_marginal
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α)
    (ν : PMF Ω) (S : Ω → Finset ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    ∑ ω : Ω, (ν ω).toReal * extractProb step A H (S ω) ≤ δ := by
  by_cases hq : A.queries = 0
  · simp only [extractProb, hq, ↓reduceIte, mul_zero, sum_const_zero, hδ]
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hstep (t : ℕ) :
        ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2 ≤ δ := by
      simp_rw [norm_sq_setQueryProj, mul_sum]
      calc
        ∑ ω : Ω, ∑ i ∈ S ω, (ν ω).toReal * ‖querySlice i (A.runAt step H t)‖ ^ 2
            = ∑ ω : Ω, ∑ i : ι,
                if i ∈ S ω then (ν ω).toReal * ‖querySlice i (A.runAt step H t)‖ ^ 2 else 0 := by
          refine sum_congr rfl fun ω _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) *
              ‖querySlice i (A.runAt step H t)‖ ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun ω _ => by split_ifs <;> ring
        _ ≤ ∑ i : ι, δ * ‖querySlice i (A.runAt step H t)‖ ^ 2 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmarg i) (sq_nonneg _)
        _ = δ := by
          rw [← mul_sum, sum_sq_norm_querySlice, A.norm_runAt, hinit, one_pow, mul_one]
    simp only [extractProb, hq, ↓reduceIte]
    have hswap :
        ∑ ω : Ω, (ν ω).toReal *
            ((A.queries : ℝ)⁻¹ *
              ∑ t ∈ range A.queries, ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2) =
          (A.queries : ℝ)⁻¹ *
            ∑ t ∈ range A.queries,
              ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2 := by
      rw [mul_sum]
      trans ∑ ω : Ω, ∑ t ∈ range A.queries,
          (A.queries : ℝ)⁻¹ * ((ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2)
      · refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun t _ => by ring
      · rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]
    rw [hswap]
    calc
      (A.queries : ℝ)⁻¹ *
          ∑ t ∈ range A.queries,
            ∑ ω : Ω, (ν ω).toReal * ‖setQueryProj (S ω) (A.runAt step H t)‖ ^ 2
          ≤ (A.queries : ℝ)⁻¹ * ∑ _t ∈ range A.queries, δ := by
        gcongr with t _
        exact hstep t
      _ = δ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]

/-- **Multi-target O2H hiding bound**: for a fixed base oracle `H`, a target-set distribution
`ν : PMF Ω` independent of `(A, H)` with marginal hit probability `∀ i, Pr[i ∈ S] ≤ δ`, and any
reprogramming `G ω` agreeing with `H` outside `S ω`,
`|E_ω[Pr[A^{G ω} ∈ acc]] - Pr[A^H ∈ acc]| ≤ 2 * q * √δ`. -/
theorem o2h_multi_target_hiding
    {Ω : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1)
    (H : ι → α) (ν : PMF Ω) (G : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, G ω i = H i)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ)
    (acc : Finset (ι × V × W)) :
    |(∑ ω : Ω, (ν ω).toReal * measureProb (A.run step (G ω)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) * Real.sqrt δ := by
  have hconst :
      measureProb (A.run step H) acc =
        ∑ ω : Ω, (ν ω).toReal * measureProb (A.run step H) acc := by
    rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [hconst]
  have hstd := o2h_standard step ν G (fun _ => H) S (fun _ => ()) (fun _ => A) (fun _ => acc)
    A.queries (fun _ _ => le_rfl) (fun _ _ => hinit) hagree
  refine hstd.trans ?_
  gcongr
  exact expected_extractProb_le_of_marginal step A hinit H ν S hδ hmarg

/-- **Single-target uniform O2H hiding bound**: reprogramming `H` at a single uniformly random
secret `x* : ι` (independent of `H` and `A`) changes acceptance probability by at most
`2 * q / √|ι|`. -/
theorem o2h_single_target_hiding
    [Nonempty ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1)
    (H : ι → α) (v : ι → α) (acc : Finset (ι × V × W)) :
    |(∑ x : ι,
        ((Fintype.card ι : ℝ)⁻¹) *
          measureProb (A.run step (Function.update H x (v x))) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι) := by
  let ν : PMF ι := Cslib.Probability.PMF.uniformOfFintype ι
  have hν (x : ι) : (ν x).toReal = (Fintype.card ι : ℝ)⁻¹ := by
    simp only [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hmarg (i : ι) : (∑ x : ι, if i ∈ ({x} : Finset ι) then (ν x).toReal else 0) ≤
      (Fintype.card ι : ℝ)⁻¹ := by
    rw [sum_eq_single i
      (fun x _ hxi => by simp only [mem_singleton, Ne.symm hxi, ↓reduceIte])
      (fun h => absurd (mem_univ i) h)]
    simp only [mem_singleton, ↓reduceIte, hν, le_rfl]
  have hbound := o2h_multi_target_hiding step A hinit H ν
    (fun x => Function.update H x (v x)) (fun x => {x})
    (fun x _ i hi => Function.update_of_ne (fun h => hi (mem_singleton.mpr h)) _ _)
    (by positivity) hmarg acc
  simp_rw [hν] at hbound
  refine hbound.trans_eq ?_
  rw [Real.sqrt_inv, div_eq_mul_inv]

omit [DecidableEq ι] in
/-- **Shared-RO Domain-Separated (Salted) Multi-Target O2H Hiding (zero `√τ` loss)**:
given an injective domain-separation embedding `emb : Fin τ × ι₀ ↪ ι` into an arbitrary shared
random oracle domain `ι`, reprogramming a fixed oracle `H : ι → α` on the `τ` secret inputs
`{emb (j, s j) | j : Fin τ}` for independent uniform `s : Fin τ → ι₀` changes any static `q`-query
quantum distinguisher's acceptance probability by at most `2 * q / √|ι₀|`. -/
theorem o2h_salted_embedded_hiding
    {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1)
    (H : ι → α) (G : (Fin τ → ι₀) → ι → α)
    (hagree : ∀ s : Fin τ → ι₀, ∀ i : ι, (∀ j : Fin τ, emb (j, s j) ≠ i) → G s i = H i)
    (acc : Finset (ι × V × W)) :
    |(∑ s : Fin τ → ι₀,
        ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A.run step (G s)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀) := by
  classical
  let ν : PMF (Fin τ → ι₀) := Cslib.Probability.PMF.uniformOfFintype (Fin τ → ι₀)
  let S (s : Fin τ → ι₀) : Finset ι := univ.image fun j : Fin τ => emb (j, s j)
  have hν (s : Fin τ → ι₀) : (ν s).toReal = (Fintype.card (Fin τ → ι₀) : ℝ)⁻¹ := by
    simp only [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hmarg (i : ι) :
      (∑ s : Fin τ → ι₀, if i ∈ S s then (ν s).toReal else 0) ≤ (Fintype.card ι₀ : ℝ)⁻¹ := by
    by_cases himg : ∃ p : Fin τ × ι₀, emb p = i
    · obtain ⟨⟨j₀, x₀⟩, rfl⟩ := himg
      have hmem : ∀ s : Fin τ → ι₀, emb (j₀, x₀) ∈ S s ↔ s j₀ = x₀ := fun s => by
        simp only [S, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          have hpair := emb.injective hj
          have h1 : j = j₀ := congrArg Prod.fst hpair
          have h2 : s j = x₀ := congrArg Prod.snd hpair
          rw [← h1]; exact h2
        · intro h; exact ⟨j₀, by rw [h]⟩
      simp_rw [hmem, hν]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard_mul :
          ((univ.filter fun s : Fin τ → ι₀ => s j₀ = x₀).card : ℝ) * (Fintype.card ι₀ : ℝ) =
            (Fintype.card (Fin τ → ι₀) : ℝ) := by
        exact_mod_cast salted_fiber_card_mul j₀ x₀
      have hpos1 : (0 : ℝ) < Fintype.card ι₀ := Nat.cast_pos.mpr Fintype.card_pos
      have hpos2 : (0 : ℝ) < Fintype.card (Fin τ → ι₀) := Nat.cast_pos.mpr Fintype.card_pos
      have heq :
          ((univ.filter fun s : Fin τ → ι₀ => s j₀ = x₀).card : ℝ) *
              (Fintype.card (Fin τ → ι₀) : ℝ)⁻¹ =
            (Fintype.card ι₀ : ℝ)⁻¹ := by
        field_simp [hpos1.ne', hpos2.ne']
        linarith
      exact heq.le
    · have hzero : ∀ s : Fin τ → ι₀, i ∉ S s := fun s hs => by
        simp only [S, mem_image, mem_univ, true_and] at hs
        obtain ⟨j, hj⟩ := hs
        exact himg ⟨(j, s j), hj⟩
      have hsum0 : (∑ s : Fin τ → ι₀, if i ∈ S s then (ν s).toReal else 0) = 0 :=
        sum_eq_zero fun s _ => by simp only [hzero s, ↓reduceIte]
      rw [hsum0]
      positivity
  have hbound := o2h_multi_target_hiding step A hinit H ν G S
    (fun s _ i hi => hagree s i fun j hj => hi (mem_image.mpr ⟨j, mem_univ _, hj⟩))
    (by positivity) hmarg acc
  simp_rw [hν] at hbound
  refine hbound.trans_eq ?_
  rw [Real.sqrt_inv, div_eq_mul_inv]

/-- **Domain-separated (salted) `τ`-target O2H hiding bound (zero `√τ` loss)**:
specialization of `o2h_salted_embedded_hiding` to `ι = Fin τ × ι₀`
(`emb = Function.Embedding.refl`). When `τ = 0`, `Fin 0 × ι₀` is empty and `‖A.init‖ = 1` holds
vacuously; for every `τ ≥ 1`, reprogramming `H` on `{(j, s j) | j : Fin τ}` shifts any static
`q`-query distinguisher by at most `2 * q / √|ι₀|`. -/
theorem o2h_salted_multi_target_hiding
    {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg (Fin τ × ι₀) V W) (hinit : ‖A.init‖ = 1)
    (H : (Fin τ × ι₀) → α) (G : (Fin τ → ι₀) → (Fin τ × ι₀) → α)
    (hagree : ∀ s : Fin τ → ι₀, ∀ p : Fin τ × ι₀, p.2 ≠ s p.1 → G s p = H p)
    (acc : Finset ((Fin τ × ι₀) × V × W)) :
    |(∑ s : Fin τ → ι₀,
        ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A.run step (G s)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀) := by
  classical
  refine o2h_salted_embedded_hiding (Function.Embedding.refl (Fin τ × ι₀)) step A hinit H G
    (fun s p hne => hagree s p fun heq => hne p.1 (Prod.ext rfl heq.symm)) acc

/-- **Bit-string salted `τ`-target O2H hiding bound (zero `√τ` loss)**:
static reprogramming sub-step for `τ` domain-separated `secBits`-bit secrets
(`ι₀ = BitString secBits`): any `q`-query quantum distinguisher separating the fixed base oracle
`H` from the reprogrammed oracle `G s` on `{(j, s j) | j : Fin τ}` has advantage at most
`2 * q / √(2 ^ secBits)` (e.g., `2 * q / 2^128 = q / 2^127` for `secBits = 256`). Note that
`τ = 0` makes the domain empty (vacuous); for `τ ≥ 1` the bound is non-vacuous. -/
theorem o2h_salted_bitstring_hiding
    {τ secBits : ℕ}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg (Fin τ × BitString secBits) V W) (hinit : ‖A.init‖ = 1)
    (H : (Fin τ × BitString secBits) → α)
    (G : (Fin τ → BitString secBits) → (Fin τ × BitString secBits) → α)
    (hagree : ∀ s : Fin τ → BitString secBits, ∀ p : Fin τ × BitString secBits,
      p.2 ≠ s p.1 → G s p = H p)
    (acc : Finset ((Fin τ × BitString secBits) × V × W)) :
    |(∑ s : Fin τ → BitString secBits,
        ((Fintype.card (Fin τ → BitString secBits) : ℝ)⁻¹) *
          measureProb (A.run step (G s)) acc) -
      measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ secBits) := by
  have h := o2h_salted_multi_target_hiding step A hinit H G hagree acc
  rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Reprogram an oracle `H : ι → α` on the embedded salted target inputs `emb (j, s j)` to return
`y j`, leaving all other inputs unchanged. -/
@[expose] noncomputable def reprogSaltedOracle {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) : ι → α :=
  Function.extend (fun j : Fin τ => emb (j, s j)) y H

omit [Fintype ι] [DecidableEq ι] in
private theorem reprogSaltedOracle_at {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) (j : Fin τ) :
    reprogSaltedOracle emb s H y (emb (j, s j)) = y j :=
  Function.Injective.extend_apply
    (fun _ _ h => congrArg Prod.fst (emb.injective h)) y H j

omit [Fintype ι] [DecidableEq ι] in
private theorem reprogSaltedOracle_of_ne {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) {i : ι}
    (hne : ∀ j : Fin τ, emb (j, s j) ≠ i) :
    reprogSaltedOracle emb s H y i = H i :=
  Function.extend_apply' y H i (fun ⟨j, hj⟩ => hne j hj)

private noncomputable def reprogSaltedEquiv {τ : ℕ} {ι₀ : Type*}
    (emb : Fin τ × ι₀ ↪ ι) (s : Fin τ → ι₀) :
    ((ι → α) × (Fin τ → α)) ≃ ((ι → α) × (Fin τ → α)) where
  toFun p := (reprogSaltedOracle emb s p.1 p.2, fun j => p.1 (emb (j, s j)))
  invFun p := (reprogSaltedOracle emb s p.1 p.2, fun j => p.1 (emb (j, s j)))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp only
      by_cases hex : ∃ j : Fin τ, emb (j, s j) = i
      · obtain ⟨j, rfl⟩ := hex
        exact reprogSaltedOracle_at emb s _ _ j
      · have hne : ∀ j : Fin τ, emb (j, s j) ≠ i := fun j hj => hex ⟨j, hj⟩
        rw [reprogSaltedOracle_of_ne emb s _ _ hne, reprogSaltedOracle_of_ne emb s _ _ hne]
    · exact reprogSaltedOracle_at emb s p.1 p.2 j
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp only
      by_cases hex : ∃ j : Fin τ, emb (j, s j) = i
      · obtain ⟨j, rfl⟩ := hex
        exact reprogSaltedOracle_at emb s _ _ j
      · have hne : ∀ j : Fin τ, emb (j, s j) ≠ i := fun j hj => hex ⟨j, hj⟩
        rw [reprogSaltedOracle_of_ne emb s _ _ hne, reprogSaltedOracle_of_ne emb s _ _ hne]
    · exact reprogSaltedOracle_at emb s p.1 p.2 j

private theorem reprogSalted_expect_swap
    {τ : ℕ} {ι₀ : Type*} [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W) (acc : (Fin τ → α) → Finset (ι × V × W))
    (s : Fin τ → ι₀) :
    (𝔼 H : ι → α,
        measureProb ((A (fun j => H (emb (j, s j)))).run step H)
          (acc (fun j => H (emb (j, s j))))) =
      𝔼 H : ι → α, 𝔼 y : Fin τ → α,
        measureProb ((A y).run step (reprogSaltedOracle emb s H y)) (acc y) := by
  have hconst :
      (𝔼 H : ι → α,
          measureProb ((A (fun j => H (emb (j, s j)))).run step H)
            (acc (fun j => H (emb (j, s j))))) =
        𝔼 p : (ι → α) × (Fin τ → α),
          measureProb ((A (fun j => p.1 (emb (j, s j)))).run step p.1)
            (acc (fun j => p.1 (emb (j, s j)))) := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
      Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp_rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, mul_comm (Fintype.card (Fin τ → α) : ℝ)]
    have hcy : (Fintype.card (Fin τ → α) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_mul_right _ _ hcy]
  have hbij :
      (𝔼 p : (ι → α) × (Fin τ → α),
          measureProb ((A (fun j => p.1 (emb (j, s j)))).run step p.1)
            (acc (fun j => p.1 (emb (j, s j))))) =
        𝔼 p : (ι → α) × (Fin τ → α),
          measureProb ((A p.2).run step (reprogSaltedOracle emb s p.1 p.2)) (acc p.2) := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    congr 1
    refine Fintype.sum_equiv (reprogSaltedEquiv emb s) _ _ fun p => ?_
    change measureProb ((A (fun j => p.1 (emb (j, s j)))).run step p.1)
        (acc (fun j => p.1 (emb (j, s j)))) =
      measureProb ((A (fun j => p.1 (emb (j, s j)))).run step
        (reprogSaltedOracle emb s (reprogSaltedOracle emb s p.1 p.2)
          (fun j => p.1 (emb (j, s j)))))
        (acc (fun j => p.1 (emb (j, s j))))
    have hrest :
        reprogSaltedOracle emb s (reprogSaltedOracle emb s p.1 p.2)
          (fun j => p.1 (emb (j, s j))) = p.1 :=
      congrArg Prod.fst ((reprogSaltedEquiv emb s).left_inv p)
    rw [hrest]
  have hsplit :
      (𝔼 p : (ι → α) × (Fin τ → α),
          measureProb ((A p.2).run step (reprogSaltedOracle emb s p.1 p.2)) (acc p.2)) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α,
          measureProb ((A y).run step (reprogSaltedOracle emb s H y)) (acc y) := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, sum_div, div_div]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [mul_comm (Fintype.card (ι → α) : ℝ)]
  exact hconst.trans (hbij.trans hsplit)

private theorem abs_expect_sub_le {β : Type*} [Fintype β] [Nonempty β]
    (f g : β → ℝ) {B : ℝ} (h : ∀ b, |f b - g b| ≤ B) :
    |(𝔼 b : β, f b) - (𝔼 b : β, g b)| ≤ B := by
  have hc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, ← sub_div, ← sum_sub_distrib,
    abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b : β, |f b - g b| ≤ ∑ _b : β, B := sum_le_sum fun b _ => h b
    _ = B * (Fintype.card β : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **Uniform Shared-RO Salted Output-Hiding Corollary**:
sampling a uniform random oracle `H : ι → α` and `τ` independent uniform secrets `s : Fin τ → ι₀`
embedded via `emb : Fin τ × ι₀ ↪ ι`, running a static `q`-query quantum distinguisher
`A (fun j => H (emb (j, s j)))` with oracle access to `H` is indistinguishable from giving `A`
fresh independent uniform outputs `y : Fin τ → α` with advantage at most `2 * q / √|ι₀|` (zero
`√τ` loss). -/
theorem o2h_salted_ro_output_hiding
    {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀] [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W) (acc : (Fin τ → α) → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ y : Fin τ → α, (A y).queries ≤ q)
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ = 1) :
    |(𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
        measureProb ((A (fun j => H (emb (j, s j)))).run step H)
          (acc (fun j => H (emb (j, s j))))) -
      (𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y))| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card ι₀) := by
  classical
  have hreal_eq :
      (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
          measureProb ((A (fun j => H (emb (j, s j)))).run step H)
            (acc (fun j => H (emb (j, s j))))) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α, 𝔼 s : Fin τ → ι₀,
          measureProb ((A y).run step (reprogSaltedOracle emb s H y)) (acc y) := by
    calc
      (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
          measureProb ((A (fun j => H (emb (j, s j)))).run step H)
            (acc (fun j => H (emb (j, s j)))))
          = 𝔼 s : Fin τ → ι₀, 𝔼 H : ι → α,
              measureProb ((A (fun j => H (emb (j, s j)))).run step H)
                (acc (fun j => H (emb (j, s j)))) := by
            simp only [expect_eq_sum_div_card, sum_div, div_div, mul_comm]; rw [sum_comm]
      _ = 𝔼 s : Fin τ → ι₀, 𝔼 H : ι → α, 𝔼 y : Fin τ → α,
              measureProb ((A y).run step (reprogSaltedOracle emb s H y)) (acc y) := by
            rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
            exact congrArg (· / _) (sum_congr rfl fun s _ =>
              reprogSalted_expect_swap emb step A acc s)
      _ = 𝔼 H : ι → α, 𝔼 y : Fin τ → α, 𝔼 s : Fin τ → ι₀,
              measureProb ((A y).run step (reprogSaltedOracle emb s H y)) (acc y) := by
            simp only [expect_eq_sum_div_card, sum_div, div_div]
            rw [sum_comm]
            refine sum_congr rfl fun H _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
  rw [hreal_eq]
  refine abs_expect_sub_le _ _ fun H => abs_expect_sub_le _ _ fun y => ?_
  have hsub := o2h_salted_embedded_hiding emb step (A y) (hinit y) H
    (fun s => reprogSaltedOracle emb s H y)
    (fun s i hne => reprogSaltedOracle_of_ne emb s H y hne) (acc y)
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  have hqR : ((A y).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq y)
  exact hsub.trans (by gcongr)

end TargetHiding

/-! ### Non-Degenerate Concrete Witnesses (`0 < LHS ≤ RHS < 1`) -/

section NonVacuity

/-- Acceptance probability of a single-query `addStep` algorithm querying `x₀` on `|x₀, false⟩`. -/
private theorem oneQuery_bool_measureProb {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (G : α → Bool) :
    measureProb
      (({ queries := 1
          init := ket (x₀, false, ())
          unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg α Bool Unit).run addStep G)
      {(x₀, true, ())} = if G x₀ = true then (1 : ℝ) else 0 := by
  rw [measureProb, sum_singleton]
  change ‖(valueOracle addStep G (ket (x₀, false, ()))).ofLp (x₀, true, ())‖ ^ 2 = _
  rw [valueOracle_apply, addStep_apply, ket_apply]
  cases hG : G x₀
  · have htf : (true : Bool) - false = true := rfl
    rw [htf]
    simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
      ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  · have htt : (true : Bool) - true = false := rfl
    rw [htt]
    simp only [↓reduceIte, norm_one, one_pow]

/-- **Non-Degenerate Single-Target O2H Witness (`N = 16`, `q = 1`, `addStep`)**:
satisfies `0 < 1/16 = LHS ≤ RHS = 1/2 < 1`, witnessing both non-trivial distinguishing advantage
and a non-trivial O2H upper bound strictly below `1`. -/
theorem o2h_nonvacuous_witness :
    ∃ (A : QuantumOracleAlg (Fin 16) Bool Unit) (H v : Fin 16 → Bool)
      (acc : Finset (Fin 16 × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        let lhs := |(∑ x : Fin 16, ((16 : ℝ)⁻¹) *
            measureProb (A.run addStep (Function.update H x (v x))) acc) -
          measureProb (A.run addStep H) acc|
        let rhs := 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let A : QuantumOracleAlg (Fin 16) Bool Unit :=
    { queries := 1, init := ket ((0 : Fin 16), false, ()), unitary := fun _ => LinearIsometry.id }
  let H : Fin 16 → Bool := fun _ => false
  let v : Fin 16 → Bool := fun _ => true
  let acc : Finset (Fin 16 × Bool × Unit) := {((0 : Fin 16), true, ())}
  have hH : measureProb (A.run addStep H) acc = 0 := by
    change measureProb _ {((0 : Fin 16), true, ())} = 0
    rw [oneQuery_bool_measureProb (0 : Fin 16) H]
    rfl
  have hsum :
      (∑ x : Fin 16, ((16 : ℝ)⁻¹) * measureProb (A.run addStep (Function.update H x (v x))) acc) =
        (1 : ℝ) / 16 := by
    rw [sum_eq_single (0 : Fin 16)
      (fun x _ hx => by
        rw [show measureProb (A.run addStep (Function.update H x (v x))) acc = _ from
          oneQuery_bool_measureProb (0 : Fin 16) (Function.update H x (v x)),
          Function.update_of_ne (Ne.symm hx)]
        simp only [H, Bool.false_eq_true, ↓reduceIte, mul_zero])
      (fun h => absurd (mem_univ (0 : Fin 16)) h)]
    rw [show measureProb (A.run addStep (Function.update H 0 (v 0))) acc = _ from
      oneQuery_bool_measureProb (0 : Fin 16) (Function.update H 0 (v 0)), Function.update_self]
    simp only [v, ↓reduceIte, mul_one, one_div]
  have hbound := o2h_single_target_hiding addStep A (norm_ket _) H v acc
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hbound
  have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlhs : |(∑ x : Fin 16, ((16 : ℝ)⁻¹) *
      measureProb (A.run addStep (Function.update H x (v x))) acc) -
      measureProb (A.run addStep H) acc| = (1 : ℝ) / 16 := by
    rw [hsum, hH]
    norm_num
  have hrhs : 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card (Fin 16)) = (1 : ℝ) / 2 := by
    dsimp only [A]
    rw [Fintype.card_fin]
    norm_num [hsqrt]
  refine ⟨A, H, v, acc, rfl, norm_ket _, hlhs, hrhs, hlhs ▸ by norm_num, ?_, hrhs ▸ by norm_num⟩
  dsimp only [A]
  rw [Fintype.card_fin]
  exact hbound

/-- **Non-Degenerate Salted Multi-Target O2H Witness (`τ = 2`, `secBits = 4`, `q = 1`, `addStep`)**:
satisfies `0 < 1/16 = LHS ≤ RHS = 1/2 < 1` with zero `√τ` loss. -/
theorem o2h_salted_nonvacuous_witness :
    ∃ (A : QuantumOracleAlg (Fin 2 × BitString 4) Bool Unit)
      (H : Fin 2 × BitString 4 → Bool)
      (G : (Fin 2 → BitString 4) → Fin 2 × BitString 4 → Bool)
      (acc : Finset ((Fin 2 × BitString 4) × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        (∀ s p, p.2 ≠ s p.1 → G s p = H p) ∧
        let lhs := |(∑ s : Fin 2 → BitString 4,
            ((Fintype.card (Fin 2 → BitString 4) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) -
          measureProb (A.run addStep H) acc|
        let rhs := 2 * (A.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ (4 : ℕ))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let A : QuantumOracleAlg (Fin 2 × BitString 4) Bool Unit :=
    { queries := 1
      init := ket (((0 : Fin 2), (0 : BitString 4)), false, ())
      unitary := fun _ => LinearIsometry.id }
  let H : Fin 2 × BitString 4 → Bool := fun _ => false
  let G : (Fin 2 → BitString 4) → Fin 2 × BitString 4 → Bool :=
    fun s p => decide (p.2 = s p.1)
  let acc : Finset ((Fin 2 × BitString 4) × Bool × Unit) :=
    {(((0 : Fin 2), (0 : BitString 4)), true, ())}
  have hagree : ∀ s p, p.2 ≠ s p.1 → G s p = H p := fun s p hne => by
    simp only [G, H, decide_eq_false_iff_not, hne, not_false_eq_true]
  have hH : measureProb (A.run addStep H) acc = 0 := by
    rw [show measureProb (A.run addStep H) acc = _ from
      oneQuery_bool_measureProb ((0 : Fin 2), (0 : BitString 4)) H]
    rfl
  have hcard4 : (Fintype.card (BitString 4) : ℝ) = 16 := by
    rw [Cslib.BitString.card]
    norm_num
  have hsum :
      (∑ s : Fin 2 → BitString 4,
          ((Fintype.card (Fin 2 → BitString 4) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) =
        (1 : ℝ) / 16 := by
    have hpt (s : Fin 2 → BitString 4) :
        measureProb (A.run addStep (G s)) acc = if s 0 = 0 then (1 : ℝ) else 0 := by
      rw [show measureProb (A.run addStep (G s)) acc = _ from
        oneQuery_bool_measureProb ((0 : Fin 2), (0 : BitString 4)) (G s)]
      by_cases hs : s 0 = 0
      · simp only [G, hs, decide_true, ↓reduceIte]
      · have hne : (0 : BitString 4) ≠ s 0 := fun h => hs h.symm
        simp only [G, hs, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp_rw [hpt, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcm :
        ((univ.filter fun s : Fin 2 → BitString 4 => s 0 = 0).card : ℝ) *
            (Fintype.card (BitString 4) : ℝ) =
          (Fintype.card (Fin 2 → BitString 4) : ℝ) := by
      exact_mod_cast salted_fiber_card_mul (0 : Fin 2) (0 : BitString 4)
    have hpos2 : (0 : ℝ) < Fintype.card (Fin 2 → BitString 4) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hcard4] at hcm
    field_simp [hpos2.ne']
    linarith
  have hbound := o2h_salted_bitstring_hiding addStep A (norm_ket _) H G hagree acc
  have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlhs : |(∑ s : Fin 2 → BitString 4,
      ((Fintype.card (Fin 2 → BitString 4) : ℝ)⁻¹) * measureProb (A.run addStep (G s)) acc) -
      measureProb (A.run addStep H) acc| = (1 : ℝ) / 16 := by
    rw [hsum, hH]
    norm_num
  have hrhs : 2 * (A.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ (4 : ℕ)) = (1 : ℝ) / 2 := by
    dsimp only [A]
    norm_num [hsqrt]
  exact ⟨A, H, G, acc, rfl, norm_ket _, hagree, hlhs, hrhs,
    hlhs ▸ by norm_num, hbound, hrhs ▸ by norm_num⟩

/-- **Non-Degenerate Semi-Classical O2H Witness (`N = 16`, `q = 1`, `addStep`, `S = {0}`)**:
runs a uniform-superposition query algorithm whose `semiClassicalFindProb` equals `1/16`, giving
`0 < 1/16 = LHS ≤ RHS = 1/2 < 1`. -/
theorem o2h_semiclassical_nonvacuous_witness :
    ∃ (A : QuantumOracleAlg (Fin 16) Bool Unit) (G H : Fin 16 → Bool) (S : Finset (Fin 16))
      (acc : Finset (Fin 16 × Bool × Unit)),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧ (∀ i ∉ S, G i = H i) ∧
        let lhs := |measureProb (A.run addStep G) acc - measureProb (A.run addStep H) acc|
        let rhs := 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb addStep A H S)
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let ψ0 : ValueState (Fin 16) Bool Unit :=
    WithLp.toLp 2 fun (_, y, _) => if y = false then (((1 : ℝ) / 4 : ℝ) : ℂ) else 0
  have hnorm0 : ‖ψ0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (i : Fin 16) :
        ∑ vw : Bool × Unit, ‖ψ0.ofLp (i, vw)‖ ^ 2 = (1 : ℝ) / 16 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
      simp only [ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  let A : QuantumOracleAlg (Fin 16) Bool Unit :=
    { queries := 1, init := ψ0, unitary := fun _ => LinearIsometry.id }
  let H : Fin 16 → Bool := fun _ => false
  let G : Fin 16 → Bool := Function.update H 0 true
  let S : Finset (Fin 16) := {0}
  let acc : Finset (Fin 16 × Bool × Unit) := {((0 : Fin 16), true, ())}
  have hagree : ∀ i ∉ S, G i = H i := fun i hi =>
    Function.update_of_ne (fun h => hi (mem_singleton.mpr h)) _ _
  have hH : measureProb (A.run addStep H) acc = 0 := by
    rw [measureProb, sum_singleton]
    change ‖(valueOracle addStep H ψ0).ofLp ((0 : Fin 16), true, ())‖ ^ 2 = 0
    rw [valueOracle_apply, addStep_apply, show (true : Bool) - H 0 = true from rfl]
    simp only [ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have hG : measureProb (A.run addStep G) acc = (1 : ℝ) / 16 := by
    rw [measureProb, sum_singleton]
    change ‖(valueOracle addStep G ψ0).ofLp ((0 : Fin 16), true, ())‖ ^ 2 = (1 : ℝ) / 16
    rw [valueOracle_apply, addStep_apply]
    have hsub : (true : Bool) - G 0 = false := by
      simp only [G, Function.update_self]
      rfl
    rw [hsub]
    simp only [ψ0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hfind : semiClassicalFindProb addStep A H S = (1 : ℝ) / 16 := by
    simp only [semiClassicalFindProb, A, range_one, sum_singleton, runPunctured,
      LinearIsometry.id_apply, norm_sq_setQueryProj, S, sum_singleton]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    simp only [querySlice_apply, ψ0, Bool.true_eq_false, ↓reduceIte, norm_zero,
      zero_pow two_ne_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hbound := o2h_semiclassical_prob addStep A hnorm0 hagree acc
  have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlhs : |measureProb (A.run addStep G) acc - measureProb (A.run addStep H) acc| =
      (1 : ℝ) / 16 := by
    rw [hG, hH]
    norm_num
  have hrhs : 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb addStep A H S) =
      (1 : ℝ) / 2 := by
    rw [hfind]
    simp only [A]
    norm_num [hsqrt]
  exact ⟨A, G, H, S, acc, rfl, hnorm0, hagree, hlhs, hrhs,
    hlhs ▸ by norm_num, hbound, hrhs ▸ by norm_num⟩

end NonVacuity

end Cslib.Crypto.QROM
