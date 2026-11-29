/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Languages.Slice
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.FanIn
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedAddition
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Threshold (`TC⁰`) Circuits for Iterated Multiplication

Self-contained construction of constant-depth, polynomial-size, polynomial-fan-in unweighted
threshold circuits (`Cslib.Circuits.Boolean.Threshold`) for iterated integer multiplication via
the Chinese Remainder Theorem and discrete logarithms modulo small primes.

Given a fixed table of `M`-bit integers `a : Fin n → Bool → ℕ`, the circuit `iteratedProdCircuit`
computes the exact `(n * M + 1)`-bit binary expansion of `∏ i : Fin n, a i (x i)` in depth `≤ 25`
with explicit polynomial size and fan-in bounds. As corollaries, exact dyadic products, relative
`2 ^ (-N)` approximations of bounded real products using `N + O(log n)` bits per factor, and
individual output-bit languages belong to `Cslib.Circuits.Boolean.TC0`.

## Main definitions

* `Cslib.Circuits.Boolean.TC0.prodBitBound`,
  `Cslib.Circuits.Boolean.TC0.crtPrimeBound`: bit-width and prime-pool bounds.
* `Cslib.Circuits.Boolean.TC0.iteratedProdCircuit`: depth-`≤ 25` CRT iterated
  integer multiplication circuit over `Threshold.signature`.

## Main results

* `Cslib.Circuits.Boolean.TC0.val_eval_iteratedProdCircuit`: exact evaluation.
* `Cslib.Circuits.Boolean.TC0.depth_iteratedProdCircuit_le`,
  `size_iteratedProdCircuit_poly`, `fanInAtMost_iteratedProdCircuit`: constant depth (`≤ 25`) and
  explicit polynomial size and fan-in bounds.
* `Cslib.Circuits.Boolean.TC0.tc0_dyadic_product`,
  `Cslib.Circuits.Boolean.TC0.tc0_approx_product`,
  `Cslib.Circuits.Boolean.TC0.iteratedProd_bit_mem_TC0`: dyadic evaluation,
  `N + O(log n)`-bit approximation, and direct membership in `Cslib.Circuits.Boolean.TC0`.
-/

public section

namespace Cslib.Circuits.Boolean.TC0

open Finset Cslib.Circuits Cslib.Circuits.Boolean

/-! ### CRT prime pool and modulus parameters -/

/-- Output bit width `n * M + 1` strictly exceeding `∏ i : Fin n, a i (x i)` when `a i b < 2^M`. -/
def prodBitBound (n M : ℕ) : ℕ :=
  n * M + 1

/-- Prime cutoff `Y = (L + 1) * (2 * ⌊log₂(L + 1)⌋ + 4)` yielding at least `L` distinct primes. -/
def crtPrimeBound (L : ℕ) : ℕ :=
  (L + 1) * (2 * Nat.log 2 (L + 1) + 4)

/-- Finite set of primes `≤ crtPrimeBound L`. -/
private def crtPrimes (L : ℕ) : Finset ℕ :=
  Nat.primesLE (crtPrimeBound L)

/-- Product `Q = ∏_{p ∈ crtPrimes L} p` of all primes in the CRT pool. -/
private def crtMod (L : ℕ) : ℕ :=
  ∏ p ∈ crtPrimes L, p

/-- Number of primes in `crtPrimes L`. -/
private def crtNumPrimes (L : ℕ) : ℕ :=
  #(crtPrimes L)

/-- Bit width `⌊log₂ Y⌋ + 1` sufficient to represent every prime `p ∈ crtPrimes L`. -/
private def crtPrimeBitW (L : ℕ) : ℕ :=
  Nat.log 2 (crtPrimeBound L) + 1

/-- Bit width `(t + 1) * bY` sufficient to represent every shifted CRT term `c_p * 2 ^ k`. -/
private def crtTermBitW (L : ℕ) : ℕ :=
  (crtNumPrimes L + 1) * crtPrimeBitW L

private theorem mem_crtPrimes_iff {L p : ℕ} :
    p ∈ crtPrimes L ↔ p ≤ crtPrimeBound L ∧ p.Prime := by
  rw [crtPrimes, Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

private theorem prime_of_mem_crtPrimes {L p : ℕ} (hp : p ∈ crtPrimes L) : p.Prime :=
  (mem_crtPrimes_iff.mp hp).2

private theorem le_crtPrimeBound_of_mem {L p : ℕ} (hp : p ∈ crtPrimes L) :
    p ≤ crtPrimeBound L :=
  (mem_crtPrimes_iff.mp hp).1

private theorem four_le_crtPrimeBound (L : ℕ) : 4 ≤ crtPrimeBound L := by
  unfold crtPrimeBound
  have h1 : 1 ≤ L + 1 := Nat.succ_pos L
  have h2 : 4 ≤ 2 * Nat.log 2 (L + 1) + 4 := by omega
  calc 4 = 1 * 4 := (one_mul 4).symm
    _ ≤ (L + 1) * (2 * Nat.log 2 (L + 1) + 4) := Nat.mul_le_mul h1 h2

/-- Polynomial upper bound `crtPrimeBound L ≤ 6 * (L + 1) ^ 2`. -/
theorem crtPrimeBound_le (L : ℕ) : crtPrimeBound L ≤ 6 * (L + 1) ^ 2 := by
  unfold crtPrimeBound
  have hlog : Nat.log 2 (L + 1) ≤ L + 1 := Nat.log_le_self 2 (L + 1)
  have h2 : 2 * Nat.log 2 (L + 1) + 4 ≤ 6 * (L + 1) := by omega
  calc
    (L + 1) * (2 * Nat.log 2 (L + 1) + 4) ≤ (L + 1) * (6 * (L + 1)) :=
      Nat.mul_le_mul_left _ h2
    _ = 6 * (L + 1) ^ 2 := by ring

private theorem le_crtNumPrimes (L : ℕ) : L ≤ crtNumPrimes L :=
  Nat.le_card_primesLE_mul_log L

private theorem crtNumPrimes_le (L : ℕ) : crtNumPrimes L ≤ crtPrimeBound L :=
  Nat.card_primesLE_le (crtPrimeBound L)

private theorem crtPrimeBitW_pos (L : ℕ) : 1 ≤ crtPrimeBitW L :=
  Nat.succ_pos _

private theorem crtPrimeBitW_le (L : ℕ) : crtPrimeBitW L ≤ crtPrimeBound L := by
  unfold crtPrimeBitW
  have h4 := four_le_crtPrimeBound L
  have hlt : Nat.log 2 (crtPrimeBound L) < crtPrimeBound L :=
    Nat.log_lt_self 2 (by omega)
  omega

private theorem lt_two_pow_crtPrimeBitW {L p : ℕ} (hp : p ∈ crtPrimes L) :
    p < 2 ^ crtPrimeBitW L :=
  lt_of_le_of_lt (le_crtPrimeBound_of_mem hp)
    (Nat.lt_pow_succ_log_self (by norm_num) (crtPrimeBound L))

private theorem two_pow_le_crtMod (L : ℕ) : 2 ^ L ≤ crtMod L := by
  calc
    2 ^ L ≤ 2 ^ crtNumPrimes L := Nat.pow_le_pow_right (by norm_num) (le_crtNumPrimes L)
    _ = ∏ _p ∈ crtPrimes L, 2 := by simp [crtNumPrimes]
    _ ≤ ∏ p ∈ crtPrimes L, p :=
      Finset.prod_le_prod fun p hp => (prime_of_mem_crtPrimes hp).two_le

private theorem crtMod_pos (L : ℕ) : 0 < crtMod L :=
  lt_of_lt_of_le (Nat.two_pow_pos L) (two_pow_le_crtMod L)

private theorem crtMod_le_two_pow (L : ℕ) :
    crtMod L ≤ 2 ^ (crtNumPrimes L * crtPrimeBitW L) := by
  calc
    crtMod L = ∏ p ∈ crtPrimes L, p := rfl
    _ ≤ ∏ _p ∈ crtPrimes L, 2 ^ crtPrimeBitW L :=
      Finset.prod_le_prod fun p hp => (lt_two_pow_crtPrimeBitW hp).le
    _ = (2 ^ crtPrimeBitW L) ^ crtNumPrimes L := by simp [crtNumPrimes]
    _ = 2 ^ (crtNumPrimes L * crtPrimeBitW L) := by rw [← pow_mul, mul_comm]

private theorem prod_lt_two_pow_prodBitBound {n M : ℕ} {a : Fin n → Bool → ℕ}
    (ha : ∀ i b, a i b < 2 ^ M) (x : Fin n → Bool) :
    (∏ i : Fin n, a i (x i)) < 2 ^ prodBitBound n M := by
  have hle : (∏ i : Fin n, a i (x i)) ≤ 2 ^ (n * M) := by
    calc
      (∏ i : Fin n, a i (x i)) ≤ ∏ _i : Fin n, 2 ^ M :=
        Finset.prod_le_prod fun i _ => (ha i (x i)).le
      _ = (2 ^ M) ^ n := by simp
      _ = 2 ^ (n * M) := by rw [← pow_mul, mul_comm]
  have hpow : 2 ^ (n * M) < 2 ^ prodBitBound n M :=
    Nat.pow_lt_pow_right (by norm_num) (by simp [prodBitBound])
  exact lt_of_le_of_lt hle hpow

/-! ### CRT idempotents and reconstruction -/

/-- Orthogonal CRT idempotent `c_p < Q` satisfying `c_p ≡ 1 [MOD p]` and `c_p ≡ 0 [MOD q]` for
all other primes `q ∈ crtPrimes L`. -/
private noncomputable def crtIdempotent (L p : ℕ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    (((crtMod L / p : ℕ) : ZMod p)⁻¹).val * (crtMod L / p)
  else 0

private theorem crtMod_div_eq_prod_erase {L p : ℕ} (hp : p ∈ crtPrimes L) :
    crtMod L / p = ∏ q ∈ (crtPrimes L).erase p, q := by
  have hmul : p * ∏ q ∈ (crtPrimes L).erase p, q = crtMod L :=
    Finset.mul_prod_erase (crtPrimes L) id hp
  have hp_pos : 0 < p := (prime_of_mem_crtPrimes hp).pos
  exact (Nat.div_eq_of_eq_mul_right hp_pos hmul.symm)

private theorem coprime_crtMod_div {L p : ℕ} (hp : p ∈ crtPrimes L) :
    Nat.Coprime p (crtMod L / p) := by
  rw [crtMod_div_eq_prod_erase hp]
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqp : q.Prime := prime_of_mem_crtPrimes (Finset.mem_erase.mp hq).2
  exact (Nat.coprime_primes (prime_of_mem_crtPrimes hp) hqp).mpr hne.symm

private theorem crtIdempotent_lt_crtMod {L p : ℕ} (hp : p ∈ crtPrimes L) :
    crtIdempotent L p < crtMod L := by
  have hprime := prime_of_mem_crtPrimes hp
  have : Fact p.Prime := ⟨hprime⟩
  simp only [crtIdempotent, hprime, ↓reduceDIte]
  have hdvd : p ∣ crtMod L := Finset.dvd_prod_of_mem id hp
  have hpos : 0 < crtMod L / p :=
    Nat.div_pos (Nat.le_of_dvd (crtMod_pos L) hdvd) hprime.pos
  calc
    (((crtMod L / p : ℕ) : ZMod p)⁻¹).val * (crtMod L / p) < p * (crtMod L / p) :=
      Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hpos
    _ = crtMod L := Nat.mul_div_cancel' hdvd

private theorem crtIdempotent_cast_self {L p : ℕ} (hp : p ∈ crtPrimes L) :
    (crtIdempotent L p : ZMod p) = 1 := by
  have hprime := prime_of_mem_crtPrimes hp
  have : Fact p.Prime := ⟨hprime⟩
  simp only [crtIdempotent, hprime, ↓reduceDIte]
  have hcop := coprime_crtMod_div hp
  have hne : ((crtMod L / p : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hprime.coprime_iff_not_dvd.mp hcop
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact inv_mul_cancel₀ hne

private theorem crtIdempotent_cast_other {L p q : ℕ} (hp : p ∈ crtPrimes L)
    (hq : q ∈ crtPrimes L) (hne : p ≠ q) :
    (crtIdempotent L p : ZMod q) = 0 := by
  have hprime := prime_of_mem_crtPrimes hp
  simp only [crtIdempotent, hprime, ↓reduceDIte, ZMod.natCast_eq_zero_iff]
  refine dvd_mul_of_dvd_right ?_ _
  rw [crtMod_div_eq_prod_erase hp]
  exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)

private theorem crtIdempotent_mul_pow_lt {L p k : ℕ} (hp : p ∈ crtPrimes L)
    (hk : k < crtPrimeBitW L) :
    crtIdempotent L p * 2 ^ k < 2 ^ crtTermBitW L := by
  have hlt1 : crtIdempotent L p * 2 ^ k < crtMod L * 2 ^ crtPrimeBitW L := by
    calc
      crtIdempotent L p * 2 ^ k ≤ crtIdempotent L p * 2 ^ crtPrimeBitW L :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk.le)
      _ < crtMod L * 2 ^ crtPrimeBitW L :=
        Nat.mul_lt_mul_of_pos_right (crtIdempotent_lt_crtMod hp) (Nat.two_pow_pos _)
  have hle2 : crtMod L * 2 ^ crtPrimeBitW L ≤ 2 ^ crtTermBitW L := by
    calc
      crtMod L * 2 ^ crtPrimeBitW L ≤ 2 ^ (crtNumPrimes L * crtPrimeBitW L) * 2 ^ crtPrimeBitW L :=
        Nat.mul_le_mul_right _ (crtMod_le_two_pow L)
      _ = 2 ^ crtTermBitW L := by
        rw [← pow_add, crtTermBitW, add_mul, one_mul]
  exact lt_of_lt_of_le hlt1 hle2

private theorem modEq_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {a b : ℕ}
    (hmod : ∀ p ∈ s, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ s, p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert p t hpt ih =>
    rw [Finset.prod_insert hpt]
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (ht q hq)).mpr (fun h => hpt (h ▸ hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hmod p (Finset.mem_insert_self p t),
        ih ht (fun q hq => hmod q (Finset.mem_insert_of_mem hq))⟩

private theorem crt_reconstruct {L P : ℕ} (hP : P < crtMod L) (u : ℕ → ℕ)
    (hu : ∀ p ∈ crtPrimes L, u p = P % p) :
    let T := ∑ p ∈ crtPrimes L, u p * crtIdempotent L p
    T % crtMod L = P ∧ T < (crtNumPrimes L * crtPrimeBound L + 1) * crtMod L := by
  intro T
  have hmod_each : ∀ q ∈ crtPrimes L, T ≡ P [MOD q] := by
    intro q hq
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp only [T]
    push_cast
    rw [Finset.sum_eq_single q]
    · rw [crtIdempotent_cast_self hq, mul_one, hu q hq]
      exact ZMod.natCast_mod P q
    · intro p hp hpq
      rw [crtIdempotent_cast_other hp hq hpq, mul_zero]
    · intro hnot
      exact (hnot hq).elim
  have hmod_Q : T ≡ P [MOD crtMod L] :=
    modEq_prod_of_primes (fun p hp => prime_of_mem_crtPrimes hp) hmod_each
  have hrem : T % crtMod L = P := by
    rw [Nat.ModEq] at hmod_Q
    rw [hmod_Q, Nat.mod_eq_of_lt hP]
  have hTle : T ≤ crtNumPrimes L * crtPrimeBound L * crtMod L := by
    calc
      T ≤ ∑ _p ∈ crtPrimes L, crtPrimeBound L * crtMod L := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hup : u p ≤ crtPrimeBound L := by
          rw [hu p hp]
          exact (Nat.mod_lt P (prime_of_mem_crtPrimes hp).pos).le.trans
            (le_crtPrimeBound_of_mem hp)
        exact Nat.mul_le_mul hup (crtIdempotent_lt_crtMod hp).le
      _ = crtNumPrimes L * (crtPrimeBound L * crtMod L) := by simp [crtNumPrimes]
      _ = crtNumPrimes L * crtPrimeBound L * crtMod L := by ring
  have hTlt : T < (crtNumPrimes L * crtPrimeBound L + 1) * crtMod L := by
    have hQpos := crtMod_pos L
    have hsplit : (crtNumPrimes L * crtPrimeBound L + 1) * crtMod L =
        crtNumPrimes L * crtPrimeBound L * crtMod L + crtMod L := by ring
    omega
  exact ⟨hrem, hTlt⟩

/-! ### Discrete logarithms modulo small primes -/

/-- Primitive root generating `(ZMod p)ˣ` for prime `p`. -/
private noncomputable def primRoot (p : ℕ) (hp : p.Prime) : (ZMod p)ˣ := by
  have : Fact p.Prime := ⟨hp⟩
  exact (IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)).choose

private theorem exists_dlogMod (p : ℕ) (hp : p.Prime) (v : ℕ) (hv : ¬ p ∣ v) :
    ∃ e < p - 1, (((primRoot p hp) ^ e : (ZMod p)ˣ) : ZMod p) = (v : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv0 : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hv
  let u : (ZMod p)ˣ := Units.mk0 (v : ZMod p) hv0
  have hgen : ∀ y : (ZMod p)ˣ, y ∈ Submonoid.powers (primRoot p hp) :=
    (IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)).choose_spec
  rcases hgen u with ⟨k, hk⟩
  refine ⟨k % (p - 1), Nat.mod_lt k (Nat.sub_pos_of_lt hp.one_lt), ?_⟩
  have hpow : (primRoot p hp) ^ (k % (p - 1)) = u := by
    have hord : (primRoot p hp) ^ (p - 1) = 1 :=
      ZMod.units_pow_card_sub_one_eq_one p (primRoot p hp)
    have hdiv := Nat.div_add_mod k (p - 1)
    calc
      (primRoot p hp) ^ (k % (p - 1))
          = 1 ^ (k / (p - 1)) * (primRoot p hp) ^ (k % (p - 1)) := by simp
      _ = ((primRoot p hp) ^ (p - 1)) ^ (k / (p - 1)) * (primRoot p hp) ^ (k % (p - 1)) := by
        rw [hord]
      _ = (primRoot p hp) ^ ((p - 1) * (k / (p - 1)) + k % (p - 1)) := by
        rw [← pow_mul, ← pow_add]
      _ = (primRoot p hp) ^ k := by rw [hdiv]
      _ = u := hk
  rw [hpow]
  rfl

/-- Discrete logarithm `e < p - 1` of `v mod p` (relative to `primRoot p hp`), or `0` if `p ∣ v`. -/
private noncomputable def dlogMod (p : ℕ) (hp : p.Prime) (v : ℕ) : ℕ :=
  if h : ¬ p ∣ v then (exists_dlogMod p hp v h).choose else 0

private theorem dlogMod_lt (p : ℕ) (hp : p.Prime) (v : ℕ) : dlogMod p hp v < p := by
  by_cases h : ¬ p ∣ v
  · simp only [dlogMod, h]
    exact lt_trans (exists_dlogMod p hp v h).choose_spec.1 (Nat.sub_lt hp.pos Nat.one_pos)
  · simp only [dlogMod, h, ↓reduceDIte]
    exact hp.pos

private theorem primRoot_pow_dlogMod {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : ¬ p ∣ v) :
    (((primRoot p hp) ^ dlogMod p hp v : (ZMod p)ˣ) : ZMod p) = (v : ZMod p) := by
  simp only [dlogMod, hv]
  exact (exists_dlogMod p hp v hv).choose_spec.2

/-! ### Stage 0 and Stage 1: input duplication and modular exponentiation mod `p` -/

/-- Stage 0: duplicate inputs `x : Fin n → Bool` into `Fin.append x (fun i => !x i)`. -/
private def xAndNotX (n : ℕ) : Circuit Threshold.signature n (n + n) :=
  (Circuit.id Threshold.signature n).append (Circuit.pi fun i : Fin n => thNot (thWire i))

private theorem eval_xAndNotX (n : ℕ) (x : Fin n → Bool) :
    (xAndNotX n).eval Threshold.interpretation x = Fin.append x (fun i => !x i) := by
  rw [xAndNotX, Circuit.eval_append]
  congr 1
  funext i
  simp

private theorem size_xAndNotX (n : ℕ) : (xAndNotX n).size = n := by
  simp [xAndNotX]

private theorem depth_xAndNotX_le (n : ℕ) : (xAndNotX n).depth ≤ 1 := by
  unfold xAndNotX
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [Circuit.depth_wiring]; omega
  · exact Circuit.depth_pi_le _ fun i => (depth_thNot_le _).trans (by simp)

private theorem fanInAtMost_xAndNotX (n r : ℕ) (hr : 1 ≤ r) :
    (xAndNotX n).FanInAtMost r :=
  (Circuit.fanInAtMost_wiring _ r).append
    (Circuit.fanInAtMost_pi fun i => fanInAtMost_thNot (fanInAtMost_thWire i r) hr)

/-- Discrete-log weight vector on `Fin (n + n)` (wires `x` followed by `!x`). -/
private noncomputable def dlogWeights {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime) :
    Fin (n + n) → ℕ :=
  Fin.addCases (fun i => dlogMod p hp (a i true)) (fun i => dlogMod p hp (a i false))

private theorem sum_dlogWeights_le {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime) :
    ∑ idx : Fin (n + n), dlogWeights a p hp idx ≤ 2 * n * p := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin n, dlogWeights a p hp (Fin.castAdd n i)) ≤ n * p := by
    calc _ ≤ ∑ _i : Fin n, p :=
          Finset.sum_le_sum fun i _ => by
            simp only [dlogWeights, Fin.addCases_left]
            exact (dlogMod_lt p hp _).le
      _ = n * p := by simp
  have h2 : (∑ i : Fin n, dlogWeights a p hp (Fin.natAdd n i)) ≤ n * p := by
    calc _ ≤ ∑ _i : Fin n, p :=
          Finset.sum_le_sum fun i _ => by
            simp only [dlogWeights, Fin.addCases_right]
            exact (dlogMod_lt p hp _).le
      _ = n * p := by simp
  have h2np : 2 * n * p = n * p + n * p := by ring
  omega

private theorem weightedSum_dlogWeights {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (x : Fin n → Bool) :
    (∑ idx : Fin (n + n), dlogWeights a p hp idx * (Fin.append x (fun i => !x i) idx).toNat) =
      ∑ i : Fin n, dlogMod p hp (a i (x i)) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dlogWeights, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
  cases x i <;> simp

/-- Individual wire term for `hasZeroMod`. -/
private def hasZeroModTerm {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (idx : Fin (n + n)) :
    Circuit Threshold.signature (n + n) 1 :=
  Fin.addCases
    (fun i => if p ∣ a i true then thWire (Fin.castAdd n i) else thConst false)
    (fun i => if p ∣ a i false then thWire (Fin.natAdd n i) else thConst false)
    idx

/-- Single-layer test checking whether any selected factor `a i (x i)` is divisible by `p`. -/
private def hasZeroMod {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) :
    Circuit Threshold.signature (n + n) 1 :=
  thOr (hasZeroModTerm a p)

private theorem eval_hasZeroMod {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (x : Fin n → Bool) :
    (hasZeroMod a p).eval Threshold.interpretation (Fin.append x (fun i => !x i)) 0 =
      decide (∃ i : Fin n, p ∣ a i (x i)) := by
  rw [Bool.eq_iff_iff, hasZeroMod, eval_thOr, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hidx⟩
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) idx hidx
    · simp only [hasZeroModTerm, Fin.addCases_left] at hi
      by_cases hd : p ∣ a i true
      · simp only [hd, ↓reduceIte, eval_thWire, Fin.append_left] at hi
        exact ⟨i, by rw [hi]; exact hd⟩
      · simp [hd] at hi
    · simp only [hasZeroModTerm, Fin.addCases_right] at hi
      by_cases hd : p ∣ a i false
      · simp only [hd, ↓reduceIte, eval_thWire, Fin.append_right, Bool.not_eq_true'] at hi
        exact ⟨i, by rw [hi]; exact hd⟩
      · simp [hd] at hi
  · rintro ⟨i, hi⟩
    cases hxi : x i
    · refine ⟨Fin.natAdd n i, ?_⟩
      rw [hxi] at hi
      simp only [hasZeroModTerm, Fin.addCases_right, hi, ↓reduceIte, eval_thWire, Fin.append_right,
        hxi, Bool.not_false]
    · refine ⟨Fin.castAdd n i, ?_⟩
      rw [hxi] at hi
      simp only [hasZeroModTerm, Fin.addCases_left, hi, ↓reduceIte, eval_thWire, Fin.append_left,
        hxi]

private theorem size_hasZeroMod_le {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) :
    (hasZeroMod a p).size ≤ 2 * n + 1 := by
  rw [hasZeroMod, size_thOr]
  refine Nat.add_le_add_right ?_ 1
  have hle : (∑ idx : Fin (n + n), (hasZeroModTerm a p idx).size) ≤ ∑ _idx : Fin (n + n), 1 := by
    refine Finset.sum_le_sum fun idx _ => ?_
    refine Fin.addCases (motive := fun idx => (hasZeroModTerm a p idx).size ≤ 1)
      (fun i => ?_) (fun i => ?_) idx
    · simp only [hasZeroModTerm, Fin.addCases_left]; split_ifs <;> simp
    · simp only [hasZeroModTerm, Fin.addCases_right]; split_ifs <;> simp
  exact hle.trans (by simp; omega)

private theorem depth_hasZeroMod_le {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) :
    (hasZeroMod a p).depth ≤ 2 := by
  refine depth_thOr_le fun idx => ?_
  refine Fin.addCases (motive := fun idx => (hasZeroModTerm a p idx).depth ≤ 1)
    (fun i => ?_) (fun i => ?_) idx
  · simp only [hasZeroModTerm, Fin.addCases_left]; split_ifs <;> simp
  · simp only [hasZeroModTerm, Fin.addCases_right]; split_ifs <;> simp

private theorem fanInAtMost_hasZeroMod {n r : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ)
    (hr : 2 * n ≤ r) : (hasZeroMod a p).FanInAtMost r := by
  refine fanInAtMost_thOr (fun idx => ?_) (by omega)
  refine Fin.addCases (motive := fun idx => (hasZeroModTerm a p idx).FanInAtMost r)
    (fun i => ?_) (fun i => ?_) idx
  · simp only [hasZeroModTerm, Fin.addCases_left]
    split_ifs
    · exact fanInAtMost_thWire _ _
    · exact fanInAtMost_thConst _ _
  · simp only [hasZeroModTerm, Fin.addCases_right]
    split_ifs
    · exact fanInAtMost_thWire _ _
    · exact fanInAtMost_thConst _ _

/-- Bit `k` of `(∏ i, a i (x i)) % p` computed in depth `≤ 5` from `Fin.append x (!x)`. -/
private noncomputable def modProdBit {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) : Circuit Threshold.signature (n + n) 1 :=
  thAnd2 (thNot (hasZeroMod a p))
    (thOr fun v : Fin (2 * n * p + 1) =>
      if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
        weightedSumEq (dlogWeights a p hp) v.val
      else thConst false)

private theorem eval_modProdBit {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) (x : Fin n → Bool) :
    (modProdBit a p hp k).eval Threshold.interpretation (Fin.append x (fun i => !x i)) 0 =
      Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hzero : ∃ i : Fin n, p ∣ a i (x i)
  · obtain ⟨i, hi⟩ := hzero
    have hdvd : p ∣ ∏ j : Fin n, a j (x j) :=
      dvd_trans hi (Finset.dvd_prod_of_mem (fun j => a j (x j)) (Finset.mem_univ i))
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_testBit]
    simp [modProdBit, eval_hasZeroMod, show ∃ i : Fin n, p ∣ a i (x i) from ⟨i, hi⟩]
  · push Not at hzero
    set S := ∑ i : Fin n, dlogMod p hp (a i (x i))
    have hSle : S ≤ 2 * n * p := by
      dsimp only [S]
      rw [← weightedSum_dlogWeights a p hp x]
      calc
        _ ≤ ∑ idx : Fin (n + n), dlogWeights a p hp idx :=
          Finset.sum_le_sum fun idx _ => by cases Fin.append x (fun i => !x i) idx <;> simp
        _ ≤ 2 * n * p := sum_dlogWeights_le a p hp
    have hpow_eq :
        (((primRoot p hp : ZMod p) ^ S)).val = (∏ i : Fin n, a i (x i)) % p := by
      have hcast :
          (((primRoot p hp : ZMod p) ^ S)) = ((∏ i : Fin n, a i (x i) : ℕ) : ZMod p) := by
        dsimp only [S]
        rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow_eq_pow_sum]
        change (Units.coeHom (ZMod p)) (∏ i : Fin n, primRoot p hp ^ dlogMod p hp (a i (x i))) = _
        rw [map_prod, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => primRoot_pow_dlogMod hp (hzero i)
      rw [hcast, ZMod.val_natCast]
    rw [Bool.eq_iff_iff]
    simp only [modProdBit, eval_thAnd2, eval_thNot, eval_hasZeroMod, eval_thOr,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      Units.val_pow_eq_pow_val]
    have hno : ¬ ∃ i : Fin n, p ∣ a i (x i) := by
      rintro ⟨i, hi⟩; exact hzero i hi
    simp only [hno, not_false_eq_true, true_and]
    constructor
    · rintro ⟨v, hv⟩
      by_cases ht : Nat.testBit (((primRoot p hp : ZMod p) ^ v.val)).val k = true
      · simp only [ht, ↓reduceIte, eval_weightedSumEq, decide_eq_true_eq,
          weightedSum_dlogWeights] at hv
        change S = v.val at hv
        rw [← hpow_eq, hv, ht]
      · simp only [ht, ↓reduceIte, eval_thConst, Bool.false_eq_true] at hv
    · intro ht
      refine ⟨⟨S, Nat.lt_succ_of_le hSle⟩, ?_⟩
      rw [← hpow_eq] at ht
      simp only [ht, ↓reduceIte, eval_weightedSumEq, decide_eq_true_eq, weightedSum_dlogWeights]
      rfl

private theorem size_modProdBit_le {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) : (modProdBit a p hp k).size ≤ 8 * n * p + 2 * n + 8 := by
  rw [modProdBit, size_thAnd2, size_thNot, size_thOr]
  have hz := size_hasZeroMod_le a p
  have hsum :
      (∑ v : Fin (2 * n * p + 1),
        (if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
          weightedSumEq (dlogWeights a p hp) v.val
        else thConst false).size) ≤ 4 * (2 * n * p + 1) := by
    calc
      _ ≤ ∑ _v : Fin (2 * n * p + 1), 4 :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
      _ = 4 * (2 * n * p + 1) := by simp [mul_comm]
  have h8 : 8 * n * p = 4 * (2 * n * p) := by ring
  omega

private theorem depth_modProdBit_le {n : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) : (modProdBit a p hp k).depth ≤ 5 := by
  refine depth_thAnd2_le ((depth_thNot_le _).trans (by have := depth_hasZeroMod_le a p; omega)) ?_
  refine depth_thOr_le fun v => ?_
  split_ifs
  · exact depth_weightedSumEq_le _ _
  · simp

private theorem fanInAtMost_modProdBit {n r : ℕ} (a : Fin n → Bool → ℕ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) (hr1 : 2 * n * p + 1 ≤ r) (hr2 : 2 ≤ r) : (modProdBit a p hp k).FanInAtMost r := by
  have hp2 : 2 ≤ p := hp.two_le
  have h2n : 2 * n ≤ 2 * n * p := by
    calc 2 * n = 2 * n * 1 := (mul_one _).symm
      _ ≤ 2 * n * p := Nat.mul_le_mul_left _ (by omega)
  refine fanInAtMost_thAnd2
    (fanInAtMost_thNot (fanInAtMost_hasZeroMod a p (by omega)) (by omega)) ?_ hr2
  refine fanInAtMost_thOr (fun v => ?_) hr1
  split_ifs
  · exact fanInAtMost_weightedSumEq _ _ ((sum_dlogWeights_le a p hp).trans (by omega)) hr2
  · exact fanInAtMost_thConst false r

/-! ### Stage 2: shifted CRT term assembly and iterated addition -/

/-- Equivalence indexing `crtPrimes L` by `Fin (crtNumPrimes L)`. -/
private noncomputable def crtPrimesEquiv (L : ℕ) :
    Fin (crtNumPrimes L) ≃ {p : ℕ // p ∈ crtPrimes L} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (crtPrimes L))).symm

/-- Single bit `j` of shifted CRT term `r = (idxP, k)` for input `Fin.append x (!x)`. -/
private noncomputable def crtTermBit {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ)
    (r : Fin (crtNumPrimes (prodBitBound n M) * crtPrimeBitW (prodBitBound n M)))
    (j : Fin (crtTermBitW (prodBitBound n M))) : Circuit Threshold.signature (n + n) 1 :=
  let L := prodBitBound n M
  let pk := finProdFinEquiv.symm r
  let p := (crtPrimesEquiv L pk.1).val
  let hp : p.Prime := prime_of_mem_crtPrimes (crtPrimesEquiv L pk.1).property
  if Nat.testBit (crtIdempotent L p * 2 ^ pk.2.val) j.val then
    modProdBit a p hp pk.2.val
  else thConst false

/-- Stage 1+2a: assemble all `(t * bY)` shifted `W_T`-bit CRT terms into a flat bit vector. -/
private noncomputable def crtTermsCircuit {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    Circuit Threshold.signature (n + n)
      ((crtNumPrimes (prodBitBound n M) * crtPrimeBitW (prodBitBound n M)) *
        crtTermBitW (prodBitBound n M)) :=
  Circuit.pi fun idx =>
    let rj := finProdFinEquiv.symm idx
    crtTermBit a M rj.1 rj.2

private theorem sum_eval_crtTermsCircuit {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ)
    (x : Fin n → Bool) :
    let L := prodBitBound n M
    let m := crtNumPrimes L * crtPrimeBitW L
    let W := crtTermBitW L
    let y := (crtTermsCircuit a M).eval Threshold.interpretation (Fin.append x (fun i => !x i))
    (∑ r : Fin m, bitsVal (fun j : Fin W => y (finProdFinEquiv (r, j)))) =
      ∑ p ∈ crtPrimes L, ((∏ i : Fin n, a i (x i)) % p) * crtIdempotent L p := by
  intro L m W y
  have hterm : ∀ (idxP : Fin (crtNumPrimes L)) (k : Fin (crtPrimeBitW L)),
      let p := (crtPrimesEquiv L idxP).val
      bitsVal (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) =
        (Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k.val).toNat *
          (crtIdempotent L p * 2 ^ k.val) := by
    intro idxP k p
    have hp_mem : p ∈ crtPrimes L := (crtPrimesEquiv L idxP).property
    have hp : p.Prime := prime_of_mem_crtPrimes hp_mem
    have hbit : ∀ j : Fin W, y (finProdFinEquiv (finProdFinEquiv (idxP, k), j)) =
        (if Nat.testBit (crtIdempotent L p * 2 ^ k.val) j.val then
          Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k.val
        else false) := by
      intro j
      dsimp only [y, crtTermsCircuit]
      rw [Circuit.eval_pi]
      simp only [Equiv.symm_apply_apply, crtTermBit]
      split_ifs with h
      · exact eval_modProdBit a p hp k.val x
      · simp
    cases hb : Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k.val
    · have hall : (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) =
          fun _ => false := by
        funext j
        rw [hbit j, hb]
        split_ifs <;> rfl
      rw [hall, bitsVal_eq_sum]
      simp
    · have hall : (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) =
          natBits W (crtIdempotent L p * 2 ^ k.val) := by
        funext j
        rw [hbit j, hb, natBits_apply]
        cases Nat.testBit (crtIdempotent L p * 2 ^ k.val) j.val <;> rfl
      rw [hall, bitsVal_natBits (crtIdempotent_mul_pow_lt hp_mem k.isLt)]
      simp
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ idxP : Fin (crtNumPrimes L),
      let p := (crtPrimesEquiv L idxP).val
      (∑ k : Fin (crtPrimeBitW L),
          bitsVal (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j)))) =
        ((∏ i : Fin n, a i (x i)) % p) * crtIdempotent L p := by
    intro idxP p
    have hp_mem : p ∈ crtPrimes L := (crtPrimesEquiv L idxP).property
    have hp : p.Prime := prime_of_mem_crtPrimes hp_mem
    have hlt : (∏ i : Fin n, a i (x i)) % p < 2 ^ crtPrimeBitW L :=
      lt_trans (Nat.mod_lt _ hp.pos) (lt_two_pow_crtPrimeBitW hp_mem)
    calc
      (∑ k : Fin (crtPrimeBitW L),
          bitsVal (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))))
          = ∑ k : Fin (crtPrimeBitW L),
              (Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k.val).toNat *
                (crtIdempotent L p * 2 ^ k.val) :=
            Finset.sum_congr rfl fun k _ => hterm idxP k
      _ = (∑ k : Fin (crtPrimeBitW L),
            (Nat.testBit ((∏ i : Fin n, a i (x i)) % p) k.val).toNat * 2 ^ k.val) *
              crtIdempotent L p := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = bitsVal (natBits (crtPrimeBitW L) ((∏ i : Fin n, a i (x i)) % p)) *
            crtIdempotent L p := by rw [bitsVal_eq_sum]; simp only [natBits_apply]
      _ = ((∏ i : Fin n, a i (x i)) % p) * crtIdempotent L p := by
            rw [bitsVal_natBits hlt]
  simp_rw [hinner]
  rw [Equiv.sum_comp (crtPrimesEquiv L)
    (fun s : {p : ℕ // p ∈ crtPrimes L} =>
      ((∏ i : Fin n, a i (x i)) % s.val) * crtIdempotent L s.val)]
  exact Finset.sum_coe_sort (crtPrimes L)
    (fun p => ((∏ i : Fin n, a i (x i)) % p) * crtIdempotent L p)

/-! ### Stage 3: constant-depth modular reduction `T ↦ T % Q` -/

private theorem prodBitBound_le_iterAddOutW (n M : ℕ) :
    let L := prodBitBound n M
    L ≤ iterAddOutW (crtNumPrimes L * crtPrimeBitW L) (crtTermBitW L) := by
  intro L
  have h1 : L ≤ crtTermBitW L := by
    unfold crtTermBitW
    have hL := le_crtNumPrimes L
    have hb := crtPrimeBitW_pos L
    calc L ≤ crtNumPrimes L + 1 := by omega
      _ = (crtNumPrimes L + 1) * 1 := (mul_one _).symm
      _ ≤ (crtNumPrimes L + 1) * crtPrimeBitW L := Nat.mul_le_mul_left _ hb
  exact h1.trans (le_iterAddOutW (crtNumPrimes L * crtPrimeBitW L) (crtTermBitW L))

/-- Constant-depth `AC⁰` reduction modulo `Q` for inputs `y` with `bitsVal y < numQ * Q` and
`bitsVal y % Q < 2 ^ L` (`depth ≤ 9`). -/
private def modQCircuit (W L Q numQ : ℕ) (hLW : L ≤ W) : Circuit Threshold.signature W L :=
  Circuit.pi fun j : Fin L =>
    thOr fun q : Fin numQ =>
      let inRange :=
        thAnd2 (thNot (ac0LtConst W (q.val * Q))) (ac0LtConst W ((q.val + 1) * Q))
      let subBit :=
        (ac0SubConst W (q.val * Q)).comapOutputs fun _ : Fin 1 =>
          ⟨j.val, lt_of_lt_of_le j.isLt hLW⟩
      thAnd2 inRange subBit

private theorem val_eval_modQCircuit {W L Q numQ : ℕ} (hLW : L ≤ W) (hQ : 0 < Q)
    {y : Fin W → Bool} (hy_lt : bitsVal y < numQ * Q) (hrem_lt : bitsVal y % Q < 2 ^ L) :
    bitsVal ((modQCircuit W L Q numQ hLW).eval Threshold.interpretation y) = bitsVal y % Q := by
  have heq : (modQCircuit W L Q numQ hLW).eval Threshold.interpretation y =
      natBits L (bitsVal y % Q) := by
    funext j
    rw [modQCircuit, Circuit.eval_pi, natBits_apply, Bool.eq_iff_iff]
    simp only [eval_thOr, eval_thAnd2, eval_thNot, eval_ac0LtConst,
      Circuit.eval_comapOutputs, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨q, ⟨hq_le, hq_lt⟩, hbit⟩
      have hdiv : bitsVal y / Q = q.val :=
        Nat.div_eq_of_lt_le hq_le (by simpa [add_mul, one_mul, mul_comm] using hq_lt)
      have hsub : bitsVal y - q.val * Q = bitsVal y % Q := by
        have hdm := Nat.div_add_mod (bitsVal y) Q
        rw [hdiv, mul_comm] at hdm
        omega
      have htb := testBit_bitsVal ((ac0SubConst W (q.val * Q)).eval Threshold.interpretation y)
        ⟨j.val, lt_of_lt_of_le j.isLt hLW⟩
      rw [val_eval_ac0SubConst hq_le, hsub] at htb
      simpa [htb] using hbit
    · intro hbit
      have hq_lt : bitsVal y / Q < numQ := (Nat.div_lt_iff_lt_mul hQ).mpr hy_lt
      refine ⟨⟨bitsVal y / Q, hq_lt⟩, ⟨?_, ?_⟩, ?_⟩
      · have := Nat.div_mul_le_self (bitsVal y) Q; exact this
      · have hdm := Nat.div_add_mod (bitsVal y) Q
        have hml := Nat.mod_lt (bitsVal y) hQ
        have hmul : (bitsVal y / Q + 1) * Q = Q * (bitsVal y / Q) + Q := by ring
        dsimp only
        omega
      · have hle := Nat.div_mul_le_self (bitsVal y) Q
        have hsub : bitsVal y - (bitsVal y / Q) * Q = bitsVal y % Q := by
          have hdm := Nat.div_add_mod (bitsVal y) Q
          rw [mul_comm] at hdm
          omega
        have htb := testBit_bitsVal
          ((ac0SubConst W ((bitsVal y / Q) * Q)).eval Threshold.interpretation y)
          ⟨j.val, lt_of_lt_of_le j.isLt hLW⟩
        rw [val_eval_ac0SubConst hle, hsub] at htb
        simpa [htb] using hbit
  rw [heq, bitsVal_natBits hrem_lt]

private theorem depth_modQCircuit_le (W L Q numQ : ℕ) (hLW : L ≤ W) :
    (modQCircuit W L Q numQ hLW).depth ≤ 9 := by
  refine Circuit.depth_pi_le _ fun j => depth_thOr_le fun q => ?_
  refine depth_thAnd2_le (d := 7) ?_ ?_
  · have h1 := depth_thAnd2_le (d := 4)
      ((depth_thNot_le (ac0LtConst W (q.val * Q))).trans
        (by have := depth_ac0LtConst_le W (q.val * Q); omega))
      ((depth_ac0LtConst_le W ((q.val + 1) * Q)).trans (by omega))
    omega
  · rw [Circuit.depth_le_iff]
    intro o
    exact (Circuit.outputDepths_le_depth (ac0SubConst W (q.val * Q))
      ⟨j.val, lt_of_lt_of_le j.isLt hLW⟩).trans (depth_ac0SubConst_le W (q.val * Q))

private theorem fanInAtMost_modQCircuit (W L Q numQ r : ℕ) (hLW : L ≤ W)
    (hrW : W ≤ r) (hrN : numQ ≤ r) (hr2 : 2 ≤ r) :
    (modQCircuit W L Q numQ hLW).FanInAtMost r := by
  refine Circuit.fanInAtMost_pi fun j => fanInAtMost_thOr (fun q => ?_) hrN
  refine fanInAtMost_thAnd2 ?_ ?_ hr2
  · exact fanInAtMost_thAnd2
      (fanInAtMost_thNot ((fanInAtMost_ac0LtConst W _).mono (max_le hr2 hrW)) (by omega))
      ((fanInAtMost_ac0LtConst W _).mono (max_le hr2 hrW)) hr2
  · exact (fanInAtMost_ac0SubConst W _).mono (max_le hr2 hrW)

/-! ### Complete constant-depth iterated product circuit -/

/-- Constant-depth (`≤ 25`), polynomial-size, polynomial-fan-in threshold circuit computing the
exact `(n * M + 1)`-bit binary expansion of `∏ i : Fin n, a i (x i)`. -/
noncomputable def iteratedProdCircuit {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    Circuit Threshold.signature n (prodBitBound n M) :=
  let L := prodBitBound n M
  let m := crtNumPrimes L * crtPrimeBitW L
  let W := crtTermBitW L
  let W_out := iterAddOutW m W
  let numQ := crtNumPrimes L * crtPrimeBound L + 1
  (modQCircuit W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M)).comp
    ((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n)))

/-- **Exactness of `iteratedProdCircuit`**: for any `a i b < 2 ^ M`, the circuit outputs the exact
unsigned binary representation of `∏ i : Fin n, a i (x i)`. -/
theorem val_eval_iteratedProdCircuit {n M : ℕ} {a : Fin n → Bool → ℕ}
    (ha : ∀ i b, a i b < 2 ^ M) (x : Fin n → Bool) :
    bitsVal ((iteratedProdCircuit a M).eval Threshold.interpretation x) =
      ∏ i : Fin n, a i (x i) := by
  set L := prodBitBound n M
  set m := crtNumPrimes L * crtPrimeBitW L
  set W := crtTermBitW L
  set P := ∏ i : Fin n, a i (x i)
  have hP_lt_pow : P < 2 ^ L := prod_lt_two_pow_prodBitBound ha x
  have hP_lt_Q : P < crtMod L := lt_of_lt_of_le hP_lt_pow (two_pow_le_crtMod L)
  have hcrt := crt_reconstruct hP_lt_Q (fun p => P % p) (fun _ _ => rfl)
  dsimp only at hcrt
  have hadd :
      bitsVal (((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n))).eval
        Threshold.interpretation x) = ∑ p ∈ crtPrimes L, (P % p) * crtIdempotent L p := by
    rw [Circuit.eval_comp, Circuit.eval_comp, eval_xAndNotX, val_eval_iteratedAddCircuit]
    exact sum_eval_crtTermsCircuit a M x
  rw [iteratedProdCircuit, Circuit.eval_comp]
  have hrem_lt :
      bitsVal (((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n))).eval
        Threshold.interpretation x) % crtMod L < 2 ^ L := by
    rw [hadd, hcrt.1]
    exact hP_lt_pow
  have hy_lt :
      bitsVal (((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n))).eval
        Threshold.interpretation x) < (crtNumPrimes L * crtPrimeBound L + 1) * crtMod L := by
    rw [hadd]
    exact hcrt.2
  rw [val_eval_modQCircuit (prodBitBound_le_iterAddOutW n M) (crtMod_pos L) hy_lt hrem_lt,
    hadd, hcrt.1]

/-- `iteratedProdCircuit a M` has constant depth at most `25`. -/
theorem depth_iteratedProdCircuit_le {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    (iteratedProdCircuit a M).depth ≤ 25 := by
  set L := prodBitBound n M
  set m := crtNumPrimes L * crtPrimeBitW L
  set W := crtTermBitW L
  set W_out := iterAddOutW m W
  set numQ := crtNumPrimes L * crtPrimeBound L + 1
  unfold iteratedProdCircuit
  dsimp only
  have h1 := Circuit.depth_comp_le
    (modQCircuit W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M))
    ((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n)))
  have h2 := Circuit.depth_comp_le (iteratedAddCircuit m W)
    ((crtTermsCircuit a M).comp (xAndNotX n))
  have h3 := Circuit.depth_comp_le (crtTermsCircuit a M) (xAndNotX n)
  have hmod := depth_modQCircuit_le W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M)
  have hadd := depth_iteratedAddCircuit_le m W
  have hterms : (crtTermsCircuit a M).depth ≤ 5 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    unfold crtTermBit
    dsimp only
    split_ifs
    · exact depth_modProdBit_le _ _ _ _
    · simp
  have hx := depth_xAndNotX_le n
  change ((modQCircuit W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M)).comp
    ((iteratedAddCircuit m W).comp ((crtTermsCircuit a M).comp (xAndNotX n)))).depth ≤ 25
  omega

/-- Explicit polynomial upper bound on the gate count of `iteratedProdCircuit a M` in terms of
`S = n + crtPrimeBound (prodBitBound n M)`. -/
theorem size_iteratedProdCircuit_le {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    (iteratedProdCircuit a M).size ≤
      9000 * (n + crtPrimeBound (prodBitBound n M)) ^ 9 := by
  set L := prodBitBound n M
  set Y := crtPrimeBound L
  set S := n + Y
  set t := crtNumPrimes L
  set bY := crtPrimeBitW L
  set m := t * bY
  set W := crtTermBitW L
  set W_out := iterAddOutW m W
  set numQ := t * Y + 1
  have h4S : 4 ≤ S := le_trans (four_le_crtPrimeBound L) (Nat.le_add_left Y n)
  have hnS : n ≤ S := Nat.le_add_right n Y
  have hYS : Y ≤ S := Nat.le_add_left Y n
  have hLS : L ≤ S := le_trans (le_crtNumPrimes L) (le_trans (crtNumPrimes_le L) hYS)
  have htS : t ≤ S := le_trans (crtNumPrimes_le L) hYS
  have hbS : bY ≤ S := le_trans (crtPrimeBitW_le L) hYS
  have hm_le : m ≤ S ^ 2 := by
    calc m = t * bY := rfl
      _ ≤ S * S := Nat.mul_le_mul htS hbS
      _ = S ^ 2 := by ring
  have hW_le : W ≤ 2 * S ^ 2 := by
    unfold W crtTermBitW
    have ht1 : t + 1 ≤ 2 * S := by omega
    calc (t + 1) * bY ≤ (2 * S) * S := Nat.mul_le_mul ht1 hbS
      _ = 2 * S ^ 2 := by ring
  have hWout_le : W_out ≤ 7 * S ^ 2 := by
    have hhalf := iterAddHalfW_le m W
    have h1 : 5 ≤ S ^ 2 := by nlinarith
    change iterAddHalfW m W + 1 ≤ 7 * S ^ 2
    omega
  have hnumQ_le : numQ ≤ 2 * S ^ 2 := by
    have h1 : t * Y ≤ S * S := Nat.mul_le_mul htS hYS
    have h2 : 1 ≤ S ^ 2 := by nlinarith
    change t * Y + 1 ≤ 2 * S ^ 2
    nlinarith
  have hS1 : 1 ≤ S := by omega
  have hSpow : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun h => Nat.pow_le_pow_right hS1 h
  -- Stage 0 size
  have hs0 : (xAndNotX n).size ≤ S := by rw [size_xAndNotX]; exact hnS
  -- Stage 1+2a size
  have hs1 : (crtTermsCircuit a M).size ≤ 20 * S ^ 6 := by
    rw [crtTermsCircuit, Circuit.size_pi]
    have hbit : ∀ idx : Fin (m * W),
        (crtTermBit a M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).size ≤
          10 * S ^ 2 := by
      intro idx
      unfold crtTermBit
      dsimp only
      split_ifs
      · set pk := finProdFinEquiv.symm (finProdFinEquiv.symm idx).1
        set p := (crtPrimesEquiv L pk.1).val
        have hp : p.Prime := prime_of_mem_crtPrimes (crtPrimesEquiv L pk.1).property
        have hpS : p ≤ S := (le_crtPrimeBound_of_mem (crtPrimesEquiv L pk.1).property).trans hYS
        have hmb := size_modProdBit_le a p hp pk.2.val
        have hnp : n * p ≤ S * S := Nat.mul_le_mul hnS hpS
        nlinarith
      · simp; nlinarith
    calc
      (∑ idx : Fin (m * W), _) ≤ ∑ _idx : Fin (m * W), (10 * S ^ 2) :=
        Finset.sum_le_sum fun idx _ => hbit idx
      _ = (m * W) * (10 * S ^ 2) := by simp
      _ ≤ (S ^ 2 * (2 * S ^ 2)) * (10 * S ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hm_le hW_le)
      _ = 20 * S ^ 6 := by ring
  -- Stage 2b size (`iteratedAddCircuit`)
  have hs2 : (iteratedAddCircuit m W).size ≤ 2700 * S ^ 6 := by
    have hia := size_iteratedAddCircuit_le m W
    have hA : W + 4 * (m + 1) ≤ 7 * S ^ 2 := by nlinarith
    have hA1 : W + 4 * (m + 1) + 1 ≤ 8 * S ^ 2 := by nlinarith
    have hm1 : m + 1 ≤ 2 * S ^ 2 := by nlinarith
    have hm1sq : (m + 1) ^ 2 ≤ 4 * S ^ 4 := by
      calc (m + 1) ^ 2 ≤ (2 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hm1 2
        _ = 4 * S ^ 4 := by ring
    have hterm1 : 2 * (W + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) ≤ 1000 * S ^ 6 := by
      have h5 : 5 ≤ S ^ 4 := by
        have : 4 ^ 4 ≤ S ^ 4 := Nat.pow_le_pow_left h4S 4
        omega
      calc
        2 * (W + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5)
            ≤ 2 * (7 * S ^ 2) * (65 * S ^ 4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) (by omega)
        _ = 910 * S ^ 6 := by ring
        _ ≤ 1000 * S ^ 6 := by omega
    have hterm2 : 3 * (W + 4 * (m + 1) + 1) ^ 3 ≤ 1536 * S ^ 6 := by
      calc
        3 * (W + 4 * (m + 1) + 1) ^ 3 ≤ 3 * (8 * S ^ 2) ^ 3 :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hA1 3)
        _ = 1536 * S ^ 6 := by ring
    have hterm3 : 17 * (W + 4 * (m + 1) + 1) ≤ 136 * S ^ 6 := by
      have hS26 : S ^ 2 ≤ S ^ 6 := hSpow (by decide)
      calc
        17 * (W + 4 * (m + 1) + 1) ≤ 17 * (8 * S ^ 2) := Nat.mul_le_mul_left 17 hA1
        _ = 136 * S ^ 2 := by ring
        _ ≤ 136 * S ^ 6 := Nat.mul_le_mul_left 136 hS26
    omega
  -- Stage 3 size (`modQCircuit`)
  have hs3 : (modQCircuit W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M)).size ≤
      6000 * S ^ 9 := by
    rw [modQCircuit, Circuit.size_pi]
    have hW1 : W_out + 1 ≤ 8 * S ^ 2 := by nlinarith
    have hW2 : W_out + 2 ≤ 8 * S ^ 2 := by nlinarith
    have hq_sz : ∀ (j : Fin L) (q : Fin numQ),
        (thAnd2
          (thAnd2 (thNot (ac0LtConst W_out (q.val * crtMod L)))
            (ac0LtConst W_out ((q.val + 1) * crtMod L)))
          ((ac0SubConst W_out (q.val * crtMod L)).comapOutputs fun _ : Fin 1 =>
            ⟨j.val, lt_of_lt_of_le j.isLt (prodBitBound_le_iterAddOutW n M)⟩)).size ≤
          2000 * S ^ 6 := by
      intro j q
      simp only [size_thAnd2, size_thNot]
      change (ac0LtConst W_out (q.val * crtMod L)).size + 1 +
          (ac0LtConst W_out ((q.val + 1) * crtMod L)).size + 1 +
          (ac0SubConst W_out (q.val * crtMod L)).size + 1 ≤ 2000 * S ^ 6
      have hlt1 := size_ac0LtConst_le W_out (q.val * crtMod L)
      have hlt2 := size_ac0LtConst_le W_out ((q.val + 1) * crtMod L)
      have hsub := size_ac0SubConst_le W_out (q.val * crtMod L)
      have hWW : W_out * (W_out + 2) ≤ 56 * S ^ 4 := by
        calc W_out * (W_out + 2) ≤ (7 * S ^ 2) * (8 * S ^ 2) := Nat.mul_le_mul hWout_le hW2
          _ = 56 * S ^ 4 := by ring
      have hW3 : (W_out + 1) ^ 3 ≤ 512 * S ^ 6 := by
        calc (W_out + 1) ^ 3 ≤ (8 * S ^ 2) ^ 3 := Nat.pow_le_pow_left hW1 3
          _ = 512 * S ^ 6 := by ring
      have hS46 : S ^ 4 ≤ S ^ 6 := hSpow (by decide)
      have hS26 : S ^ 2 ≤ S ^ 6 := hSpow (by decide)
      have h1S6 : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S hS1
      omega
    have hj_sz : ∀ j : Fin L,
        (thOr fun q : Fin numQ =>
          thAnd2
            (thAnd2 (thNot (ac0LtConst W_out (q.val * crtMod L)))
              (ac0LtConst W_out ((q.val + 1) * crtMod L)))
            ((ac0SubConst W_out (q.val * crtMod L)).comapOutputs fun _ : Fin 1 =>
              ⟨j.val, lt_of_lt_of_le j.isLt (prodBitBound_le_iterAddOutW n M)⟩)).size ≤
          6000 * S ^ 8 := by
      intro j
      rw [size_thOr]
      have hsum :
          (∑ q : Fin numQ, _) ≤ numQ * (2000 * S ^ 6) :=
        (Finset.sum_le_sum fun q _ => hq_sz j q).trans_eq (by simp)
      have hmul : numQ * (2000 * S ^ 6) ≤ 4000 * S ^ 8 := by
        calc numQ * (2000 * S ^ 6) ≤ (2 * S ^ 2) * (2000 * S ^ 6) :=
              Nat.mul_le_mul_right _ hnumQ_le
          _ = 4000 * S ^ 8 := by ring
      have h1S8 : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S hS1
      omega
    calc
      (∑ j : Fin L, _) ≤ ∑ _j : Fin L, (6000 * S ^ 8) := Finset.sum_le_sum fun j _ => hj_sz j
      _ = L * (6000 * S ^ 8) := by simp
      _ ≤ S * (6000 * S ^ 8) := Nat.mul_le_mul_right _ hLS
      _ = 6000 * S ^ 9 := by ring
  -- Combine all four stages
  have hcomp :
      (iteratedProdCircuit a M).size =
        (xAndNotX n).size + (crtTermsCircuit a M).size + (iteratedAddCircuit m W).size +
          (modQCircuit W_out L (crtMod L) numQ (prodBitBound_le_iterAddOutW n M)).size := by
    unfold iteratedProdCircuit
    dsimp only
    rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_comp]
  rw [hcomp]
  have hS19 : S ≤ S ^ 9 := by simpa using hSpow (a := 1) (b := 9) (by decide)
  have hS69 : S ^ 6 ≤ S ^ 9 := hSpow (by decide)
  omega

/-- Explicit polynomial upper bound on the gate count of `iteratedProdCircuit a M` in `(n, M)`. -/
theorem size_iteratedProdCircuit_poly {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    (iteratedProdCircuit a M).size ≤ 9000 * (7 * (n * M + n + 2) ^ 2) ^ 9 := by
  have h1 := size_iteratedProdCircuit_le a M
  have h2 : n + crtPrimeBound (prodBitBound n M) ≤ 7 * (n * M + n + 2) ^ 2 := by
    have hc := crtPrimeBound_le (prodBitBound n M)
    have hL : prodBitBound n M + 1 ≤ n * M + n + 2 := by unfold prodBitBound; omega
    have hsq : (prodBitBound n M + 1) ^ 2 ≤ (n * M + n + 2) ^ 2 := Nat.pow_le_pow_left hL 2
    have hn : n ≤ (n * M + n + 2) ^ 2 := by nlinarith
    omega
  exact h1.trans (Nat.mul_le_mul_left 9000 (Nat.pow_le_pow_left h2 9))

/-- Explicit polynomial upper bound on the maximum gate fan-in of `iteratedProdCircuit a M`. -/
theorem fanInAtMost_iteratedProdCircuit {n : ℕ} (a : Fin n → Bool → ℕ) (M : ℕ) :
    (iteratedProdCircuit a M).FanInAtMost
      (17 * (n + crtPrimeBound (prodBitBound n M)) ^ 4) := by
  set L := prodBitBound n M
  set Y := crtPrimeBound L
  set S := n + Y
  set t := crtNumPrimes L
  set bY := crtPrimeBitW L
  set m := t * bY
  set W := crtTermBitW L
  set W_out := iterAddOutW m W
  set numQ := t * Y + 1
  set F := 17 * S ^ 4
  have h4S : 4 ≤ S := le_trans (four_le_crtPrimeBound L) (Nat.le_add_left Y n)
  have hnS : n ≤ S := Nat.le_add_right n Y
  have hYS : Y ≤ S := Nat.le_add_left Y n
  have htS : t ≤ S := le_trans (crtNumPrimes_le L) hYS
  have hbS : bY ≤ S := le_trans (crtPrimeBitW_le L) hYS
  have hm_le : m ≤ S ^ 2 := by
    calc m = t * bY := rfl
      _ ≤ S * S := Nat.mul_le_mul htS hbS
      _ = S ^ 2 := by ring
  have hW_le : W ≤ 2 * S ^ 2 := by
    unfold W crtTermBitW
    calc (t + 1) * bY ≤ (2 * S) * S := Nat.mul_le_mul (by omega) hbS
      _ = 2 * S ^ 2 := by ring
  have hWout_le : W_out ≤ 7 * S ^ 2 := by
    have hhalf := iterAddHalfW_le m W
    have h5 : 5 ≤ S ^ 2 := by nlinarith
    change iterAddHalfW m W + 1 ≤ 7 * S ^ 2
    omega
  have hnumQ_le : numQ ≤ 2 * S ^ 2 := by
    have h1 : t * Y ≤ S * S := Nat.mul_le_mul htS hYS
    have h2 : 1 ≤ S ^ 2 := by nlinarith
    change t * Y + 1 ≤ 2 * S ^ 2
    nlinarith
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hF2 : 2 ≤ F := by dsimp only [F]; nlinarith
  have hF_add : max (4 * (m + 1) ^ 2 + 1) (W + 4 * (m + 1)) ≤ F := by
    have hm1 : m + 1 ≤ 2 * S ^ 2 := by nlinarith
    have hm1sq : (m + 1) ^ 2 ≤ 4 * S ^ 4 := by
      calc (m + 1) ^ 2 ≤ (2 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hm1 2
        _ = 4 * S ^ 4 := by ring
    refine max_le ?_ ?_
    · dsimp only [F]; nlinarith
    · dsimp only [F]; nlinarith
  unfold iteratedProdCircuit
  dsimp only
  refine (fanInAtMost_modQCircuit W_out L (crtMod L) numQ F (prodBitBound_le_iterAddOutW n M)
    (by dsimp only [F]; nlinarith) (by dsimp only [F]; nlinarith) hF2).comp ?_
  refine ((fanInAtMost_iteratedAddCircuit m W).mono hF_add).comp ?_
  refine (Circuit.fanInAtMost_pi fun idx => ?_).comp (fanInAtMost_xAndNotX n F (by omega))
  unfold crtTermBit
  dsimp only
  split_ifs
  · set pk := finProdFinEquiv.symm (finProdFinEquiv.symm idx).1
    set p := (crtPrimesEquiv L pk.1).val
    have hp : p.Prime := prime_of_mem_crtPrimes (crtPrimesEquiv L pk.1).property
    have hpS : p ≤ S := (le_crtPrimeBound_of_mem (crtPrimesEquiv L pk.1).property).trans hYS
    have hnp : n * p ≤ S * S := Nat.mul_le_mul hnS hpS
    exact fanInAtMost_modProdBit a p hp pk.2.val (by dsimp only [F]; nlinarith) hF2
  · exact fanInAtMost_thConst false F

/-! ### Dyadic products, `N + O(log n)`-bit approximation, and `TC⁰` membership -/

/-- **Exact dyadic product in `TC⁰`**: when each constant `θ i b = a i b / 2 ^ K` is a dyadic
rational with `a i b < 2 ^ M`, a constant-depth (`≤ 25`), `poly(n, M)`-size, `poly(n, M)`-fan-in
threshold circuit computes the exact binary expansion of `2 ^ (n * K) * ∏ i, θ i (x i)`. -/
theorem tc0_dyadic_product {n K M : ℕ} (a : Fin n → Bool → ℕ) (ha : ∀ i b, a i b < 2 ^ M) :
    let θ : Fin n → Bool → ℝ := fun i b => (a i b : ℝ) / (2 : ℝ) ^ K
    let C := iteratedProdCircuit a M
    C.depth ≤ 25 ∧
      C.size ≤ 9000 * (7 * (n * M + n + 2) ^ 2) ^ 9 ∧
      C.FanInAtMost (17 * (n + crtPrimeBound (prodBitBound n M)) ^ 4) ∧
      ∀ x : Fin n → Bool,
        ((bitsVal (C.eval Threshold.interpretation x) : ℕ) : ℝ) / (2 : ℝ) ^ (n * K) =
          (∏ i : Fin n, θ i (x i)) := by
  intro θ C
  refine ⟨depth_iteratedProdCircuit_le a M, size_iteratedProdCircuit_poly a M,
    fanInAtMost_iteratedProdCircuit a M, fun x => ?_⟩
  rw [val_eval_iteratedProdCircuit ha x]
  have hprod : (∏ i : Fin n, ((a i (x i) : ℝ) / (2 : ℝ) ^ K)) =
      ((∏ i : Fin n, a i (x i) : ℕ) : ℝ) / (2 : ℝ) ^ (n * K) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  exact hprod.symm

private theorem one_sub_mul_le_pow_real {δ : ℝ} (hδ1 : δ ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ 1 - δ := by linarith
    calc
      1 - ((n + 1 : ℕ) : ℝ) * δ = (1 - (n : ℝ) * δ) * (1 - δ) - (n : ℝ) * δ ^ 2 := by
        push_cast; ring
      _ ≤ (1 - (n : ℝ) * δ) * (1 - δ) := by
        have : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
        linarith
      _ ≤ (1 - δ) ^ n * (1 - δ) := mul_le_mul_of_nonneg_right ih hnn
      _ = (1 - δ) ^ (n + 1) := by rw [pow_succ]

/-- Relative error bound for dyadic floor truncation of positive constants `θ i b ∈ [2^(-c), ∞)`. -/
private theorem productMap_floor_approx {n N c : ℕ} (θ : Fin n → Bool → ℝ)
    (hlo : ∀ i b, ((2 : ℝ) ^ c)⁻¹ ≤ θ i b) (x : Fin n → Bool) :
    let K := N + Nat.clog 2 (n + 1) + 2 + c
    let a : Fin n → Bool → ℕ := fun i b => ⌊(2 : ℝ) ^ K * θ i b⌋₊
    let approx : ℝ := ((∏ i : Fin n, a i (x i) : ℕ) : ℝ) / (2 : ℝ) ^ (n * K)
    0 ≤ (∏ i : Fin n, θ i (x i)) - approx ∧
      (∏ i : Fin n, θ i (x i)) - approx ≤ ((2 : ℝ) ^ N)⁻¹ * (∏ i : Fin n, θ i (x i)) := by
  intro K a approx
  have hθ_pos : ∀ i b, 0 < θ i b := fun i b => lt_of_lt_of_le (by positivity) (hlo i b)
  let θ' : Fin n → Bool → ℝ := fun i b => (a i b : ℝ) / (2 : ℝ) ^ K
  have happrox_eq : approx = (∏ i : Fin n, θ' i (x i)) := by
    dsimp only [approx, θ']
    rw [Finset.prod_div_distrib, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  rw [happrox_eq]
  set δ : ℝ := ((2 : ℝ) ^ (N + Nat.clog 2 (n + 1) + 2))⁻¹
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hclog : (n + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (n + 1)
  have hnδ : (n : ℝ) * δ ≤ ((2 : ℝ) ^ N)⁻¹ := by
    have hpow : (2 : ℝ) ^ (N + Nat.clog 2 (n + 1) + 2) =
        (2 : ℝ) ^ N * (2 : ℝ) ^ Nat.clog 2 (n + 1) * 4 := by
      rw [pow_add, pow_add]; norm_num
    rw [show δ = ((2 : ℝ) ^ N * (2 : ℝ) ^ Nat.clog 2 (n + 1) * 4)⁻¹ by rw [← hpow],
      mul_inv, mul_inv]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (n + 1) := by positivity
    have h2 : (n : ℝ) * ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos2]; linarith
    have hndiv : (n : ℝ) * (((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (4 : ℝ)⁻¹) ≤ 1 := by nlinarith
    calc
      (n : ℝ) * (((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (4 : ℝ)⁻¹)
          = ((2 : ℝ) ^ N)⁻¹ * ((n : ℝ) * (((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (4 : ℝ)⁻¹)) := by
            ring
      _ ≤ ((2 : ℝ) ^ N)⁻¹ * 1 := mul_le_mul_of_nonneg_left hndiv (by positivity)
      _ = ((2 : ℝ) ^ N)⁻¹ := mul_one _
  have hfac_le : ∀ i : Fin n, θ' i (x i) ≤ θ i (x i) := fun i => by
    dsimp only [θ', a]
    rw [div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ (2 : ℝ) ^ K * θ i (x i) := by have := hθ_pos i (x i); positivity
    simpa [mul_comm] using Nat.floor_le hnn
  have hfac_ge : ∀ i : Fin n, (1 - δ) * θ i (x i) ≤ θ' i (x i) := fun i => by
    dsimp only [θ', a]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hfl : (2 : ℝ) ^ K * θ i (x i) - 1 ≤ (⌊(2 : ℝ) ^ K * θ i (x i)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ K * θ i (x i))
      linarith
    have hinv : ((2 : ℝ) ^ K)⁻¹ = δ * ((2 : ℝ) ^ c)⁻¹ := by
      dsimp only [δ, K]; rw [pow_add, mul_inv]
    have hstep : θ i (x i) - ((2 : ℝ) ^ K)⁻¹ ≤ (⌊(2 : ℝ) ^ K * θ i (x i)⌋₊ : ℝ) / (2 : ℝ) ^ K := by
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      linarith
    have hδθ : ((2 : ℝ) ^ K)⁻¹ ≤ δ * θ i (x i) := by
      rw [hinv]; exact mul_le_mul_of_nonneg_left (hlo i (x i)) hδ0
    linarith
  have hprod_le : (∏ i : Fin n, θ' i (x i)) ≤ ∏ i : Fin n, θ i (x i) :=
    Finset.prod_le_prod₀ (fun i _ => by dsimp only [θ']; positivity) (fun i _ => hfac_le i)
  have hprod_ge : (1 - δ) ^ n * (∏ i : Fin n, θ i (x i)) ≤ ∏ i : Fin n, θ' i (x i) := by
    have h1 : (1 - δ) ^ n * (∏ i : Fin n, θ i (x i)) = ∏ i : Fin n, ((1 - δ) * θ i (x i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    exact Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (by linarith) (hθ_pos i (x i)).le)
      (fun i _ => hfac_ge i)
  have hP_nn : 0 ≤ ∏ i : Fin n, θ i (x i) :=
    Finset.prod_nonneg fun i _ => (hθ_pos i (x i)).le
  have hlow : (1 - (n : ℝ) * δ) * (∏ i : Fin n, θ i (x i)) ≤ ∏ i : Fin n, θ' i (x i) :=
    le_trans (mul_le_mul_of_nonneg_right (one_sub_mul_le_pow_real hδ1 n) hP_nn) hprod_ge
  have hgap : (∏ i : Fin n, θ i (x i)) - (∏ i : Fin n, θ' i (x i)) ≤
      ((n : ℝ) * δ) * (∏ i : Fin n, θ i (x i)) := by linarith
  exact ⟨by linarith, hgap.trans (mul_le_mul_of_nonneg_right hnδ hP_nn)⟩

/-- **Constant-depth `TC⁰` relative approximation of real products**:
given fixed positive real constants `θ i b ∈ [2 ^ (-c), 2 ^ c)` and a target precision `N`,
truncating each constant to `M = N + ⌈log₂(n + 1)⌉ + 2 + 2 * c` bits yields a constant-depth
(`≤ 25`), `poly(n, N, c)`-size, `poly(n, N, c)`-fan-in threshold circuit whose output integer
divided by `2 ^ (n * K)` approximates `∏ i, θ i (x i)` to relative error at most `2 ^ (-N)`. -/
theorem tc0_approx_product {n N c : ℕ} (θ : Fin n → Bool → ℝ)
    (hlo : ∀ i b, ((2 : ℝ) ^ c)⁻¹ ≤ θ i b) (hhi : ∀ i b, θ i b < (2 : ℝ) ^ c) :
    let K := N + Nat.clog 2 (n + 1) + 2 + c
    let M := K + c
    ∃ C : Circuit Threshold.signature n (prodBitBound n M),
      C.depth ≤ 25 ∧
      C.size ≤ 9000 * (7 * (n * M + n + 2) ^ 2) ^ 9 ∧
      C.FanInAtMost (17 * (n + crtPrimeBound (prodBitBound n M)) ^ 4) ∧
      ∀ x : Fin n → Bool,
        let approx : ℝ :=
          ((bitsVal (C.eval Threshold.interpretation x) : ℕ) : ℝ) / (2 : ℝ) ^ (n * K)
        0 ≤ (∏ i : Fin n, θ i (x i)) - approx ∧
          (∏ i : Fin n, θ i (x i)) - approx ≤ ((2 : ℝ) ^ N)⁻¹ * (∏ i : Fin n, θ i (x i)) := by
  intro K M
  let a : Fin n → Bool → ℕ := fun i b => ⌊(2 : ℝ) ^ K * θ i b⌋₊
  have ha : ∀ i b, a i b < 2 ^ M := by
    intro i b
    have hlt : (2 : ℝ) ^ K * θ i b < (2 : ℝ) ^ M := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      calc
        (2 : ℝ) ^ K * θ i b < (2 : ℝ) ^ K * (2 : ℝ) ^ c :=
          mul_lt_mul_of_pos_left (hhi i b) hpos
        _ = (2 : ℝ) ^ M := by rw [← pow_add]
    have hnn : 0 ≤ (2 : ℝ) ^ K * θ i b := by
      have : 0 ≤ θ i b := le_trans (by positivity) (hlo i b)
      positivity
    exact (Nat.floor_lt hnn).mpr (by exact_mod_cast hlt)
  refine ⟨iteratedProdCircuit a M, depth_iteratedProdCircuit_le a M,
    size_iteratedProdCircuit_poly a M, fanInAtMost_iteratedProdCircuit a M, fun x => ?_⟩
  dsimp only
  rw [val_eval_iteratedProdCircuit ha x]
  exact productMap_floor_approx θ hlo x

/-- Direct membership in `Cslib.Circuits.Boolean.TC0`: for any polynomially bounded bit-width
schedule `M : ℕ → ℕ`, any family of `M(n)`-bit constants `a n i b < 2 ^ (M n)`, and any output bit
position `j : ℕ → ℕ`, the language extracting bit `j n` of `∏ i : Fin n, a n i (x i)` lies in
`Cslib.Circuits.Boolean.TC0`. -/
theorem iteratedProd_bit_mem_TC0 {M : ℕ → ℕ} (hM : Cslib.PolynomiallyBounded M)
    (a : ∀ n, Fin n → Bool → ℕ) (ha : ∀ n i b, a n i b < 2 ^ M n) (j : ℕ → ℕ) :
    Language.ofSlices (fun n x => Nat.testBit (∏ i : Fin n, a n i (x i)) (j n)) ∈
      Cslib.Circuits.Boolean.TC0 := by
  rw [TC0_eq_constDepth_threshold, ConstDepth.mem_iff]
  obtain ⟨cM, dM, hMle⟩ := Cslib.polynomiallyBounded_iff_le.mp hM
  let s : ℕ → ℕ := fun n => 9000 * (7 * (n * M n + n + 2) ^ 2) ^ 9 + 1
  have hs_poly : Cslib.PolynomiallyBounded s := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨9000 * (7 * (cM + 3) ^ 2) ^ 9 + 1, 18 * (dM + 1), fun n => ?_⟩
    have h1 : n * M n + n + 2 ≤ (cM + 3) * (n + 1) ^ (dM + 1) := by
      have hmn : n * M n ≤ cM * (n + 1) ^ (dM + 1) := by
        calc
          n * M n ≤ (n + 1) * (cM * (n + 1) ^ dM) := Nat.mul_le_mul (Nat.le_succ n) (hMle n)
          _ = cM * (n + 1) ^ (dM + 1) := by rw [pow_succ']; ring
      have hn1 : n + 2 ≤ 3 * (n + 1) ^ (dM + 1) := by
        have hpow : n + 1 ≤ (n + 1) ^ (dM + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero dM) (n + 1)
        omega
      calc
        n * M n + n + 2 ≤ cM * (n + 1) ^ (dM + 1) + 3 * (n + 1) ^ (dM + 1) := by omega
        _ = (cM + 3) * (n + 1) ^ (dM + 1) := by ring
    have h2 : (7 * (n * M n + n + 2) ^ 2) ^ 9 ≤
        (7 * (cM + 3) ^ 2) ^ 9 * (n + 1) ^ (18 * (dM + 1)) := by
      calc
        (7 * (n * M n + n + 2) ^ 2) ^ 9
            ≤ (7 * ((cM + 3) * (n + 1) ^ (dM + 1)) ^ 2) ^ 9 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left h1 2)) 9
        _ = (7 * (cM + 3) ^ 2) ^ 9 * (n + 1) ^ (18 * (dM + 1)) := by ring
    have hpow1 : 1 ≤ (n + 1) ^ (18 * (dM + 1)) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [s]
    calc
      9000 * (7 * (n * M n + n + 2) ^ 2) ^ 9 + 1
          ≤ 9000 * ((7 * (cM + 3) ^ 2) ^ 9 * (n + 1) ^ (18 * (dM + 1))) +
              1 * (n + 1) ^ (18 * (dM + 1)) := by omega
      _ = (9000 * (7 * (cM + 3) ^ 2) ^ 9 + 1) * (n + 1) ^ (18 * (dM + 1)) := by ring
  refine ⟨25, s, hs_poly, fun n => ?_⟩
  by_cases hj : j n < prodBitBound n (M n)
  · let C := (iteratedProdCircuit (a n) (M n)).comapOutputs fun _ : Fin 1 => ⟨j n, hj⟩
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x
      funext o
      rw [Language.slice_ofSlices]
      have htb := testBit_bitsVal ((iteratedProdCircuit (a n) (M n)).eval
        Threshold.interpretation x) ⟨j n, hj⟩
      rw [val_eval_iteratedProdCircuit (ha n) x] at htb
      exact htb.symm
    · rw [Circuit.depth_le_iff]
      intro o
      exact (Circuit.outputDepths_le_depth (iteratedProdCircuit (a n) (M n)) ⟨j n, hj⟩).trans
        (depth_iteratedProdCircuit_le (a n) (M n))
    · change (iteratedProdCircuit (a n) (M n)).size ≤ s n
      exact (size_iteratedProdCircuit_poly (a n) (M n)).trans (Nat.le_succ _)
  · refine ⟨thConst false, ?_, ?_, ?_⟩
    · intro x
      funext o
      rw [Language.slice_ofSlices]
      have hlt := prod_lt_two_pow_prodBitBound (ha n) x
      have hfalse : Nat.testBit (∏ i : Fin n, a n i (x i)) (j n) = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      simpa using hfalse.symm
    · simp
    · simp only [size_thConst, s]; omega

end Cslib.Circuits.Boolean.TC0
