/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Foundations.Data.BitString.Basic
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth
import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedAddition
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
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

Non-uniform constant-depth, polynomial-size, polynomial-fan-in unweighted threshold circuits
(`Cslib.Circuits.Boolean.Threshold`) for iterated multiplication of `m` variable unsigned `L`-bit
integers via the Chinese Remainder Theorem and discrete logarithms modulo small primes. The cited
result is Reif's observation that iterated multiplication is in `TC⁰`, as stated in
[Hesse, Allender, and Barrington, Section 1 (p. 2), with Section 2 (`Imult`, p. 4) and Section 2.1
(non-uniform `TC⁰`, pp. 4–5)][HesseAllenderBarrington2002]. The construction follows the CRT and
discrete-logarithm pipeline of
[Beame, Cook, and Hoover, Section 4 (Lemma 4.1, p. 996; Theorem 4.2, pp. 996–997) and Section 5
(Lemma 5.1, pp. 997–998; Theorem 5.3, p. 999)][BeameCookHoover1986]. Beame, Cook, and Hoover's
Theorem 5.3 (P-uniform `NC¹`) and
[Immerman and Landau, Section 2, Theorem 2.3, preprint p. 3][ImmermanLandau1995] (P-uniform `ThC⁰`)
are stronger uniform results that are not proved here and remain open
([#10992](https://github.com/cslib-community/cslib-frontier/issues/10992)).

Given `m` unsigned `L`-bit integers packed in row-major order on `m * L` input wires via
`finProdFinEquiv : Fin m × Fin L ≃ Fin (m * L)` and interpreted least-significant-bit first by
`Cslib.BitString.equivFin`, `iteratedProdCircuit m L` computes the exact `(m * L + 1)`-bit binary
expansion of their product in three constant-depth stages (`depth ≤ 28`):

1. **Modular residues and discrete logarithms** (`crtTermsCircuit`): for each prime `p` in a
   polynomial-size prime pool whose product `Q ≥ 2 ^ (m * L + 1)`, compute each input's one-hot
   residue modulo `p` from its power-of-two weights `2 ^ j % p`, test whether any factor is
   divisible by `p`, sum the discrete logarithms of the residues, and expand the resulting modular
   product into shifted CRT idempotent summands.
2. **Iterated addition** (`iteratedAddCircuit`): sum the shifted CRT summands in depth `≤ 10`.
3. **Final reduction modulo `Q`** (`modQCircuit`): subtract the unique multiple `q * Q` in
   constant depth (`≤ 9`) using `ac0LtConst` and `ac0SubConst`.

## Model and scope

`Cslib.Circuits.Boolean.TC0` is **non-uniform** `TC⁰` (`ConstDepth Threshold.interpretation =
ConstDepth (Unbounded.extInterpretation majority)`), without P-uniformity (`BeameCookHoover1986`,
`ImmermanLandau1995`) or DLOGTIME-uniformity / `FOM` and integer division
(`HesseAllenderBarrington2002` Corollary 6.3); these uniform results remain open
([#10992](https://github.com/cslib-community/cslib-frontier/issues/10992)). `BeameCookHoover1986`
states Theorem 5.3 for P-uniform `O(log n)`-depth fan-in-two circuits (`NC¹`), whereas Reif
(cited in `HesseAllenderBarrington2002` §1 for `TC⁰`, and in `ImmermanLandau1995` Theorem 2.3 and
`HesseAllenderBarrington2002` §3 for P-uniform `TC⁰`, with the CRR and discrete-logarithm pipeline
reviewed in HAB §4) observed that the same CRT and discrete-logarithm algorithm runs in
constant-depth threshold circuits. `iteratedProdCircuit` is a `noncomputable`
non-uniform circuit family (using classical choices for `Fintype.equivFinOfCardEq`, primitive roots
of `(ZMod p)ˣ`, discrete logarithms, and CRT orthogonal idempotents), paired with explicit
polynomial `FanInAtMost` bounds strengthening bare gate-count `TC0`. `val_eval_iteratedProdCircuit`
outputs all `m * L + 1` bits simultaneously for arbitrary `(m, L)`, while
`iteratedProd_bit_mem_TC0` witnesses slice-language membership in non-uniform `TC0` for any
input-partition schedule `m n * L n ≤ n` and fixed per-length output bit index `j : ℕ → ℕ`
(whereas `HesseAllenderBarrington2002` §2 and `ImmermanLandau1995` Definition 2.5 pass the bit
index as part of the input).

## Main definitions

* `Cslib.Circuits.Boolean.TC0.iteratedProdCircuit`: non-uniform depth-`≤ 28` threshold circuit
  multiplying `m` variable unsigned `L`-bit integers.

## Main results

* `Cslib.Circuits.Boolean.TC0.val_eval_iteratedProdCircuit`: exact evaluation via
  `BitString.equivFin`.
* `Cslib.Circuits.Boolean.TC0.depth_iteratedProdCircuit_le`,
  `Cslib.Circuits.Boolean.TC0.size_iteratedProdCircuit_le`,
  `Cslib.Circuits.Boolean.TC0.fanInAtMost_iteratedProdCircuit`: constant depth (`≤ 28`) and explicit
  polynomial size and fan-in bounds in `(m, L)`.
* `Cslib.Circuits.Boolean.TC0.iteratedProd_bit_mem_TC0`: any fixed per-length output bit of an
  iterated product on slices of length `n` with `m n * L n ≤ n` lies in non-uniform
  `Cslib.Circuits.Boolean.TC0`.

## References

* [W. Hesse, E. Allender, D. A. Mix Barrington, *Uniform Constant-Depth Threshold Circuits for
  Division and Iterated Multiplication*][HesseAllenderBarrington2002], Section 1 (p. 2),
  Section 2 (`Imult`, p. 4) and Section 2.1 (non-uniform `TC⁰`, pp. 4–5): the cited result;
  Section 3 (p. 7) for the P-uniform history.
* [P. W. Beame, S. A. Cook, H. J. Hoover, *Log Depth Circuits for Division and Related Problems*]
  [BeameCookHoover1986], Section 4 (Lemma 4.1, p. 996; Theorem 4.2, pp. 996–997) and Section 5
  (Lemma 5.1, pp. 997–998): the construction; Theorem 5.3 (p. 999, P-uniform `NC¹`) is not proved
  here.
* [N. Immerman, S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995],
  Section 2, Definitions 2.1 & 2.5 and Theorem 2.3 (preprint pp. 2–3): P-uniform `ThC⁰`, not
  proved here.
* Background textbook exposition (internal locators not inspected directly):
  [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999].
-/

public section

namespace Cslib.Circuits.Boolean.TC0

open Finset Cslib.Circuits Cslib.Circuits.Boolean

/-! ### CRT prime pool and modulus parameters -/

/-- Prime cutoff `Y = (B + 1) * (2 * ⌊log₂(B + 1)⌋ + 4)` yielding at least `B` distinct primes. -/
private def crtPrimeBound (B : ℕ) : ℕ :=
  (B + 1) * (2 * Nat.log 2 (B + 1) + 4)

/-- Finite set of primes `≤ crtPrimeBound B`. -/
private def crtPrimes (B : ℕ) : Finset ℕ :=
  Nat.primesLE (crtPrimeBound B)

/-- Product `Q = ∏_{p ∈ crtPrimes B} p` of all primes in the CRT pool. -/
private def crtMod (B : ℕ) : ℕ :=
  ∏ p ∈ crtPrimes B, p

/-- Number of primes in `crtPrimes B`. -/
private def crtNumPrimes (B : ℕ) : ℕ :=
  #(crtPrimes B)

/-- Bit width `⌊log₂ Y⌋ + 1` sufficient to represent every prime `p ∈ crtPrimes B`. -/
private def crtPrimeBitW (B : ℕ) : ℕ :=
  Nat.log 2 (crtPrimeBound B) + 1

/-- Bit width `(t + 1) * bY` sufficient to represent every shifted CRT term `c_p * 2 ^ k`. -/
private def crtTermBitW (B : ℕ) : ℕ :=
  (crtNumPrimes B + 1) * crtPrimeBitW B

private theorem mem_crtPrimes_iff {B p : ℕ} :
    p ∈ crtPrimes B ↔ p ≤ crtPrimeBound B ∧ p.Prime := by
  rw [crtPrimes, Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

private theorem prime_of_mem_crtPrimes {B p : ℕ} (hp : p ∈ crtPrimes B) : p.Prime :=
  (mem_crtPrimes_iff.mp hp).2

private theorem le_crtPrimeBound_of_mem {B p : ℕ} (hp : p ∈ crtPrimes B) :
    p ≤ crtPrimeBound B :=
  (mem_crtPrimes_iff.mp hp).1

private theorem four_le_crtPrimeBound (B : ℕ) : 4 ≤ crtPrimeBound B := by
  unfold crtPrimeBound
  have h1 : 1 ≤ B + 1 := Nat.succ_pos B
  have h2 : 4 ≤ 2 * Nat.log 2 (B + 1) + 4 := by omega
  calc 4 = 1 * 4 := (one_mul 4).symm
    _ ≤ (B + 1) * (2 * Nat.log 2 (B + 1) + 4) := Nat.mul_le_mul h1 h2

private theorem crtPrimeBound_le (B : ℕ) : crtPrimeBound B ≤ 6 * (B + 1) ^ 2 := by
  unfold crtPrimeBound
  have hlog : Nat.log 2 (B + 1) ≤ B + 1 := Nat.log_le_self 2 (B + 1)
  have h2 : 2 * Nat.log 2 (B + 1) + 4 ≤ 6 * (B + 1) := by omega
  calc
    (B + 1) * (2 * Nat.log 2 (B + 1) + 4) ≤ (B + 1) * (6 * (B + 1)) :=
      Nat.mul_le_mul_left _ h2
    _ = 6 * (B + 1) ^ 2 := by ring

private theorem le_crtNumPrimes (B : ℕ) : B ≤ crtNumPrimes B :=
  Nat.le_card_primesLE_mul_log B

private theorem crtNumPrimes_le (B : ℕ) : crtNumPrimes B ≤ crtPrimeBound B :=
  Nat.card_primesLE_le (crtPrimeBound B)

private theorem crtPrimeBitW_pos (B : ℕ) : 1 ≤ crtPrimeBitW B :=
  Nat.succ_pos _

private theorem crtPrimeBitW_le (B : ℕ) : crtPrimeBitW B ≤ crtPrimeBound B := by
  unfold crtPrimeBitW
  have h4 := four_le_crtPrimeBound B
  have hlt : Nat.log 2 (crtPrimeBound B) < crtPrimeBound B :=
    Nat.log_lt_self 2 (by omega)
  omega

private theorem lt_two_pow_crtPrimeBitW {B p : ℕ} (hp : p ∈ crtPrimes B) :
    p < 2 ^ crtPrimeBitW B :=
  lt_of_le_of_lt (le_crtPrimeBound_of_mem hp)
    (Nat.lt_pow_succ_log_self (by norm_num) (crtPrimeBound B))

private theorem two_pow_le_crtMod (B : ℕ) : 2 ^ B ≤ crtMod B := by
  calc
    2 ^ B ≤ 2 ^ crtNumPrimes B := Nat.pow_le_pow_right (by norm_num) (le_crtNumPrimes B)
    _ = ∏ _p ∈ crtPrimes B, 2 := by simp [crtNumPrimes]
    _ ≤ ∏ p ∈ crtPrimes B, p :=
      Finset.prod_le_prod fun p hp => (prime_of_mem_crtPrimes hp).two_le

private theorem crtMod_pos (B : ℕ) : 0 < crtMod B :=
  lt_of_lt_of_le (Nat.two_pow_pos B) (two_pow_le_crtMod B)

private theorem crtMod_le_two_pow (B : ℕ) :
    crtMod B ≤ 2 ^ (crtNumPrimes B * crtPrimeBitW B) := by
  calc
    crtMod B = ∏ p ∈ crtPrimes B, p := rfl
    _ ≤ ∏ _p ∈ crtPrimes B, 2 ^ crtPrimeBitW B :=
      Finset.prod_le_prod fun p hp => (lt_two_pow_crtPrimeBitW hp).le
    _ = (2 ^ crtPrimeBitW B) ^ crtNumPrimes B := by simp [crtNumPrimes]
    _ = 2 ^ (crtNumPrimes B * crtPrimeBitW B) := by rw [← pow_mul, mul_comm]

private theorem prod_equivFin_lt (m L : ℕ) (x : BitString (m * L)) :
    (∏ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)) <
      2 ^ (m * L + 1) := by
  have hle :
      (∏ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)) ≤
        2 ^ (m * L) := by
    calc
      (∏ i : Fin m, _) ≤ ∏ _i : Fin m, 2 ^ L :=
        Finset.prod_le_prod fun i _ => (BitString.equivFin L _).isLt.le
      _ = (2 ^ L) ^ m := by simp
      _ = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (m * L)))

/-! ### CRT idempotents and reconstruction -/

/-- Orthogonal CRT idempotent `c_p < Q` satisfying `c_p ≡ 1 [MOD p]` and `c_p ≡ 0 [MOD q]` for
all other primes `q ∈ crtPrimes B`. -/
private noncomputable def crtIdempotent (B p : ℕ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    (((crtMod B / p : ℕ) : ZMod p)⁻¹).val * (crtMod B / p)
  else 0

private theorem crtMod_div_eq_prod_erase {B p : ℕ} (hp : p ∈ crtPrimes B) :
    crtMod B / p = ∏ q ∈ (crtPrimes B).erase p, q := by
  have hmul : p * ∏ q ∈ (crtPrimes B).erase p, q = crtMod B :=
    Finset.mul_prod_erase (crtPrimes B) id hp
  exact Nat.div_eq_of_eq_mul_right (prime_of_mem_crtPrimes hp).pos hmul.symm

private theorem coprime_crtMod_div {B p : ℕ} (hp : p ∈ crtPrimes B) :
    Nat.Coprime p (crtMod B / p) := by
  rw [crtMod_div_eq_prod_erase hp]
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqp : q.Prime := prime_of_mem_crtPrimes (Finset.mem_erase.mp hq).2
  exact (Nat.coprime_primes (prime_of_mem_crtPrimes hp) hqp).mpr hne.symm

private theorem crtIdempotent_lt_crtMod {B p : ℕ} (hp : p ∈ crtPrimes B) :
    crtIdempotent B p < crtMod B := by
  have hprime := prime_of_mem_crtPrimes hp
  have : Fact p.Prime := ⟨hprime⟩
  simp only [crtIdempotent, hprime, ↓reduceDIte]
  have hdvd : p ∣ crtMod B := Finset.dvd_prod_of_mem id hp
  have hpos : 0 < crtMod B / p :=
    Nat.div_pos (Nat.le_of_dvd (crtMod_pos B) hdvd) hprime.pos
  calc
    (((crtMod B / p : ℕ) : ZMod p)⁻¹).val * (crtMod B / p) < p * (crtMod B / p) :=
      Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hpos
    _ = crtMod B := Nat.mul_div_cancel' hdvd

private theorem crtIdempotent_cast_self {B p : ℕ} (hp : p ∈ crtPrimes B) :
    (crtIdempotent B p : ZMod p) = 1 := by
  have hprime := prime_of_mem_crtPrimes hp
  have : Fact p.Prime := ⟨hprime⟩
  simp only [crtIdempotent, hprime, ↓reduceDIte]
  have hcop := coprime_crtMod_div hp
  have hne : ((crtMod B / p : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hprime.coprime_iff_not_dvd.mp hcop
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact inv_mul_cancel₀ hne

private theorem crtIdempotent_cast_other {B p q : ℕ} (hp : p ∈ crtPrimes B)
    (hq : q ∈ crtPrimes B) (hne : p ≠ q) :
    (crtIdempotent B p : ZMod q) = 0 := by
  have hprime := prime_of_mem_crtPrimes hp
  simp only [crtIdempotent, hprime, ↓reduceDIte, ZMod.natCast_eq_zero_iff]
  refine dvd_mul_of_dvd_right ?_ _
  rw [crtMod_div_eq_prod_erase hp]
  exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)

private theorem crtIdempotent_mul_pow_lt {B p k : ℕ} (hp : p ∈ crtPrimes B)
    (hk : k < crtPrimeBitW B) :
    crtIdempotent B p * 2 ^ k < 2 ^ crtTermBitW B := by
  have hlt1 : crtIdempotent B p * 2 ^ k < crtMod B * 2 ^ crtPrimeBitW B :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk.le)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (crtIdempotent_lt_crtMod hp) (Nat.two_pow_pos _))
  have hle2 : crtMod B * 2 ^ crtPrimeBitW B ≤ 2 ^ crtTermBitW B :=
    (Nat.mul_le_mul_right _ (crtMod_le_two_pow B)).trans_eq
      (by rw [← pow_add, crtTermBitW, add_mul, one_mul])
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

private theorem crt_reconstruct {B P : ℕ} (hP : P < crtMod B) (u : ℕ → ℕ)
    (hu : ∀ p ∈ crtPrimes B, u p = P % p) :
    let T := ∑ p ∈ crtPrimes B, u p * crtIdempotent B p
    T % crtMod B = P ∧ T < (crtNumPrimes B * crtPrimeBound B + 1) * crtMod B := by
  intro T
  have hmod_each : ∀ q ∈ crtPrimes B, T ≡ P [MOD q] := by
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
  have hmod_Q : T ≡ P [MOD crtMod B] :=
    modEq_prod_of_primes (fun p hp => prime_of_mem_crtPrimes hp) hmod_each
  have hrem : T % crtMod B = P := by
    rw [Nat.ModEq] at hmod_Q
    rw [hmod_Q, Nat.mod_eq_of_lt hP]
  have hTle : T ≤ crtNumPrimes B * crtPrimeBound B * crtMod B := by
    calc
      T ≤ ∑ _p ∈ crtPrimes B, crtPrimeBound B * crtMod B := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hup : u p ≤ crtPrimeBound B := by
          rw [hu p hp]
          exact (Nat.mod_lt P (prime_of_mem_crtPrimes hp).pos).le.trans
            (le_crtPrimeBound_of_mem hp)
        exact Nat.mul_le_mul hup (crtIdempotent_lt_crtMod hp).le
      _ = crtNumPrimes B * (crtPrimeBound B * crtMod B) := by simp [crtNumPrimes]
      _ = crtNumPrimes B * crtPrimeBound B * crtMod B := by ring
  have hTlt : T < (crtNumPrimes B * crtPrimeBound B + 1) * crtMod B := by
    have hQpos := crtMod_pos B
    have hsplit : (crtNumPrimes B * crtPrimeBound B + 1) * crtMod B =
        crtNumPrimes B * crtPrimeBound B * crtMod B + crtMod B := by ring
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

/-! ### Stage 1: per-input modular reduction and discrete-log product modulo `p` -/

/-- Power-of-two residue weights on `Fin (m * L)` for factor `i : Fin m` modulo `p`. -/
private def pow2ModWeights (m L p : ℕ) (i : Fin m) : Fin (m * L) → ℕ :=
  fun idx =>
    let ij := finProdFinEquiv.symm idx
    if ij.1 = i then 2 ^ ij.2.val % p else 0

private theorem sum_pow2ModWeights_le {m L p : ℕ} (hp : 0 < p) (i : Fin m) :
    ∑ idx : Fin (m * L), pow2ModWeights m L p i idx ≤ L * p := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hrow : ∀ i' : Fin m,
      (∑ j : Fin L, pow2ModWeights m L p i (finProdFinEquiv (i', j))) =
        if i' = i then ∑ j : Fin L, 2 ^ j.val % p else 0 := fun i' => by
    by_cases h : i' = i <;> simp [pow2ModWeights, h]
  simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (Finset.sum_le_sum fun j _ => (Nat.mod_lt _ hp).le).trans_eq (by simp)

private theorem weightedSum_pow2ModWeights_eq (m L p : ℕ) (i : Fin m) (x : BitString (m * L)) :
    (∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat) =
      ∑ j : Fin L, (2 ^ j.val % p) * (x (finProdFinEquiv (i, j))).toNat := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => by simp [pow2ModWeights]
  · intro i' _ hne
    exact Finset.sum_eq_zero fun j _ => by simp [pow2ModWeights, hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem weightedSum_pow2ModWeights_mod {m L p : ℕ} (hp : 0 < p) (i : Fin m)
    (x : BitString (m * L)) :
    (∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat) % p =
      (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) % p := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  congr 1
  rw [weightedSum_pow2ModWeights_eq, BitString.val_equivFin_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ZMod.natCast_mod, mul_comm, Nat.cast_pow, Nat.cast_ofNat]

private theorem weightedSum_pow2ModWeights_div_lt {m L p : ℕ} (hp : 0 < p) (i : Fin m)
    (x : BitString (m * L)) :
    (∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat) / p < L + 1 := by
  have hle : (∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat) ≤ p * L :=
    ((Finset.sum_le_sum fun idx _ => by cases x idx <;> simp).trans
      (sum_pow2ModWeights_le hp i)).trans_eq (mul_comm L p)
  have hdiv : (∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat) / p ≤ L :=
    (Nat.div_le_iff_le_mul_add_pred hp).mpr (by omega)
  omega

/-- Constant-depth test checking whether input factor `i` has residue `r` modulo `p`
(`depth ≤ 4`). -/
private noncomputable def isResidueBit (m L p : ℕ) (i : Fin m) (r : Fin p) :
    Circuit Threshold.signature (m * L) 1 :=
  thOr fun q : Fin (L + 1) => weightedSumEq (pow2ModWeights m L p i) (q.val * p + r.val)

private theorem eval_isResidueBit {m L p : ℕ} (hp : 0 < p) (i : Fin m) (r : Fin p)
    (x : BitString (m * L)) :
    (isResidueBit m L p i r).eval Threshold.interpretation x 0 =
      decide ((BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) % p =
        r.val) := by
  have hmod := weightedSum_pow2ModWeights_mod hp i x
  have hdiv_lt := weightedSum_pow2ModWeights_div_lt hp i x
  set S := ∑ idx : Fin (m * L), pow2ModWeights m L p i idx * (x idx).toNat
  rw [Bool.eq_iff_iff, isResidueBit, eval_thOr, decide_eq_true_eq, decide_eq_true_eq]
  simp only [eval_weightedSumEq, decide_eq_true_eq]
  change (∃ q : Fin (L + 1), S = q.val * p + r.val) ↔ _
  constructor
  · rintro ⟨q, hq⟩
    rw [← hmod, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  · intro hrem
    refine ⟨⟨S / p, hdiv_lt⟩, ?_⟩
    have hdm := Nat.div_add_mod S p
    rw [mul_comm, hmod, hrem] at hdm
    exact hdm.symm

private theorem size_isResidueBit (m L p : ℕ) (i : Fin m) (r : Fin p) :
    (isResidueBit m L p i r).size = 4 * (L + 1) + 1 := by
  simp [isResidueBit, mul_comm]

private theorem depth_isResidueBit_le (m L p : ℕ) (i : Fin m) (r : Fin p) :
    (isResidueBit m L p i r).depth ≤ 4 :=
  depth_thOr_le fun _ => depth_weightedSumEq_le _ _

private theorem fanInAtMost_isResidueBit {m L p r' : ℕ} (hp : 0 < p) (i : Fin m) (r : Fin p)
    (hLp : L * p ≤ r') (hL1 : L + 1 ≤ r') (hr2 : 2 ≤ r') :
    (isResidueBit m L p i r).FanInAtMost r' :=
  fanInAtMost_thOr (fun _ => fanInAtMost_weightedSumEq _ _
    ((sum_pow2ModWeights_le hp i).trans hLp) hr2) hL1

/-- Stage 1a: one-hot table of residues `X_i % p` for all `i : Fin m` and `r : Fin p`
(`depth ≤ 4`). -/
private noncomputable def residuesModCircuit (m L p : ℕ) :
    Circuit Threshold.signature (m * L) (m * p) :=
  Circuit.pi fun idx =>
    let ir := finProdFinEquiv.symm idx
    isResidueBit m L p ir.1 ir.2

private theorem eval_residuesModCircuit {m L p : ℕ} (hp : 0 < p) (x : BitString (m * L))
    (i : Fin m) (r : Fin p) :
    (residuesModCircuit m L p).eval Threshold.interpretation x (finProdFinEquiv (i, r)) =
      decide ((BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) % p =
        r.val) := by
  rw [residuesModCircuit, Circuit.eval_pi]
  simp only [Equiv.symm_apply_apply]
  exact eval_isResidueBit hp i r x

private theorem size_residuesModCircuit (m L p : ℕ) :
    (residuesModCircuit m L p).size = m * p * (4 * (L + 1) + 1) := by
  simp [residuesModCircuit, size_isResidueBit]

private theorem depth_residuesModCircuit_le (m L p : ℕ) :
    (residuesModCircuit m L p).depth ≤ 4 :=
  Circuit.depth_pi_le _ fun _ => depth_isResidueBit_le _ _ _ _ _

private theorem fanInAtMost_residuesModCircuit {m L p r' : ℕ} (hp : 0 < p)
    (hLp : L * p ≤ r') (hL1 : L + 1 ≤ r') (hr2 : 2 ≤ r') :
    (residuesModCircuit m L p).FanInAtMost r' :=
  Circuit.fanInAtMost_pi fun _ => fanInAtMost_isResidueBit hp _ _ hLp hL1 hr2

/-- Single-layer test on the one-hot residue table checking whether any factor is divisible by
`p`. -/
private def hasZeroOnResidues (m p : ℕ) (hp : p.Prime) :
    Circuit Threshold.signature (m * p) 1 :=
  thOr fun i : Fin m =>
    Circuit.wiring Threshold.signature fun _ => finProdFinEquiv (i, ⟨0, hp.pos⟩)

private theorem eval_hasZeroOnResidues {m L p : ℕ} (hp : p.Prime) (x : BitString (m * L)) :
    (hasZeroOnResidues m p hp).eval Threshold.interpretation
        ((residuesModCircuit m L p).eval Threshold.interpretation x) 0 =
      decide (∃ i : Fin m,
        p ∣ (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)) := by
  rw [Bool.eq_iff_iff, hasZeroOnResidues, eval_thOr, decide_eq_true_eq, decide_eq_true_eq]
  refine exists_congr fun i => ?_
  simp only [Circuit.eval_wiring, Function.comp_apply, eval_residuesModCircuit hp.pos,
    decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

private theorem size_hasZeroOnResidues (m p : ℕ) (hp : p.Prime) :
    (hasZeroOnResidues m p hp).size = 1 := by
  simp [hasZeroOnResidues]

private theorem depth_hasZeroOnResidues_le (m p : ℕ) (hp : p.Prime) :
    (hasZeroOnResidues m p hp).depth ≤ 1 :=
  depth_thOr_le fun _ => by simp

private theorem fanInAtMost_hasZeroOnResidues {m p r : ℕ} (hp : p.Prime) (hm : m ≤ r) :
    (hasZeroOnResidues m p hp).FanInAtMost r :=
  fanInAtMost_thOr (fun _ => Circuit.fanInAtMost_wiring _ _) hm

/-- Discrete-log weight vector on the `m * p` one-hot residue wires. -/
private noncomputable def dlogResidueWeights (m p : ℕ) (hp : p.Prime) : Fin (m * p) → ℕ :=
  fun idx => dlogMod p hp (finProdFinEquiv.symm idx).2.val

private theorem sum_dlogResidueWeights_le (m p : ℕ) (hp : p.Prime) :
    ∑ idx : Fin (m * p), dlogResidueWeights m p hp idx ≤ m * p ^ 2 := by
  calc
    ∑ idx : Fin (m * p), dlogResidueWeights m p hp idx ≤ ∑ _idx : Fin (m * p), p :=
      Finset.sum_le_sum fun idx _ => (dlogMod_lt p hp _).le
    _ = m * p ^ 2 := by simp [sq, mul_assoc]

private theorem weightedSum_dlogResidueWeights {m L p : ℕ} (hp : p.Prime)
    (x : BitString (m * L)) :
    (∑ idx : Fin (m * p), dlogResidueWeights m p hp idx *
        ((residuesModCircuit m L p).eval Threshold.interpretation x idx).toNat) =
      ∑ i : Fin m,
        dlogMod p hp
          ((BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) % p) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  set xi := (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)
  rw [Finset.sum_eq_single ⟨xi % p, Nat.mod_lt xi hp.pos⟩]
  · simp [dlogResidueWeights, eval_residuesModCircuit hp.pos, xi]
  · intro r _ hne
    have hneq : xi % p ≠ r.val := fun h => hne (Fin.ext h.symm)
    simp [dlogResidueWeights, eval_residuesModCircuit hp.pos, xi, hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Stage 1b: bit `k` of `(∏ i, X_i) % p` computed in depth `≤ 5` from the one-hot residue table. -/
private noncomputable def modProdBitFromResidues (m p : ℕ) (hp : p.Prime) (k : ℕ) :
    Circuit Threshold.signature (m * p) 1 :=
  Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
    (Unbounded.notCircuit Threshold.ofUnbounded (hasZeroOnResidues m p hp))
    (thOr fun v : Fin (m * p + 1) =>
      if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
        weightedSumEq (dlogResidueWeights m p hp) v.val
      else Unbounded.constCircuit Threshold.ofUnbounded false)

private theorem eval_modProdBitFromResidues {m L p : ℕ} (hp : p.Prime) (k : ℕ)
    (x : BitString (m * L)) :
    (modProdBitFromResidues m p hp k).eval Threshold.interpretation
        ((residuesModCircuit m L p).eval Threshold.interpretation x) 0 =
      Nat.testBit
        ((∏ i : Fin m,
          (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)) % p) k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let X : Fin m → ℕ := fun i =>
    (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)
  by_cases hzero : ∃ i : Fin m, p ∣ X i
  · obtain ⟨i, hi⟩ := hzero
    have hdvd : p ∣ ∏ j : Fin m, X j :=
      dvd_trans hi (Finset.dvd_prod_of_mem X (Finset.mem_univ i))
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_testBit]
    simp [modProdBitFromResidues, eval_hasZeroOnResidues hp,
      show ∃ i : Fin m, p ∣ X i from ⟨i, hi⟩, X]
  · push Not at hzero
    set S := ∑ i : Fin m, dlogMod p hp (X i % p)
    have hSle : S ≤ m * p :=
      (Finset.sum_le_sum fun i _ => (dlogMod_lt p hp _).le).trans_eq (by simp)
    have hpow_eq : (((primRoot p hp : ZMod p) ^ S)).val = (∏ i : Fin m, X i) % p := by
      have hcast : (((primRoot p hp : ZMod p) ^ S)) = ((∏ i : Fin m, X i : ℕ) : ZMod p) := by
        dsimp only [S]
        rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow_eq_pow_sum]
        change (Units.coeHom (ZMod p)) (∏ i : Fin m, primRoot p hp ^ dlogMod p hp (X i % p)) = _
        rw [map_prod, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hndvd : ¬ p ∣ X i % p := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
          exact mt Nat.dvd_iff_mod_eq_zero.mpr (hzero i)
        change (((primRoot p hp) ^ dlogMod p hp (X i % p) : (ZMod p)ˣ) : ZMod p) = (X i : ZMod p)
        rw [primRoot_pow_dlogMod hp hndvd, ZMod.natCast_mod]
      rw [hcast, ZMod.val_natCast]
    rw [Bool.eq_iff_iff]
    simp only [modProdBitFromResidues, Unbounded.eval_binCircuit_and, Unbounded.eval_notCircuit,
      eval_hasZeroOnResidues hp, eval_thOr, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Units.val_pow_eq_pow_val]
    have hno : ¬ ∃ i : Fin m,
        p ∣ (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) := by
      rintro ⟨i, hi⟩; exact hzero i hi
    simp only [hno, not_false_eq_true, true_and]
    constructor
    · rintro ⟨v, hv⟩
      by_cases ht : Nat.testBit (((primRoot p hp : ZMod p) ^ v.val)).val k = true
      · simp only [ht, ↓reduceIte, eval_weightedSumEq, decide_eq_true_eq,
          weightedSum_dlogResidueWeights hp] at hv
        change S = v.val at hv
        rw [← hpow_eq, hv, ht]
      · simp only [ht, ↓reduceIte, Unbounded.eval_constCircuit, Bool.false_eq_true] at hv
    · intro ht
      refine ⟨⟨S, Nat.lt_succ_of_le hSle⟩, ?_⟩
      rw [← hpow_eq] at ht
      simp only [ht, ↓reduceIte, eval_weightedSumEq, decide_eq_true_eq,
        weightedSum_dlogResidueWeights hp]
      rfl

private theorem size_modProdBitFromResidues_le (m p : ℕ) (hp : p.Prime) (k : ℕ) :
    (modProdBitFromResidues m p hp k).size ≤ 4 * m * p + 8 := by
  rw [modProdBitFromResidues, Unbounded.size_binCircuit, Unbounded.size_notCircuit,
    size_hasZeroOnResidues, size_thOr]
  have hsum :
      (∑ v : Fin (m * p + 1),
        (if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
          weightedSumEq (dlogResidueWeights m p hp) v.val
        else Unbounded.constCircuit Threshold.ofUnbounded false).size) ≤ 4 * (m * p + 1) :=
    (Finset.sum_le_sum (g := fun _ => 4) fun _ _ => by split_ifs <;> simp).trans_eq
      (by simp [mul_comm])
  have h4 : 4 * (m * p + 1) = 4 * m * p + 4 := by ring
  omega

private theorem depth_modProdBitFromResidues_le (m p : ℕ) (hp : p.Prime) (k : ℕ) :
    (modProdBitFromResidues m p hp k).depth ≤ 5 := by
  have h1 := Unbounded.depth_binCircuit_le (φ := Threshold.ofUnbounded) (.and 2) rfl
    (Unbounded.notCircuit Threshold.ofUnbounded (hasZeroOnResidues m p hp))
    (thOr fun v : Fin (m * p + 1) =>
      if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
        weightedSumEq (dlogResidueWeights m p hp) v.val
      else Unbounded.constCircuit Threshold.ofUnbounded false)
  have h2 := (Unbounded.depth_notCircuit_le (φ := Threshold.ofUnbounded)
    (hasZeroOnResidues m p hp)).trans (Nat.add_le_add_right (depth_hasZeroOnResidues_le m p hp) 1)
  have h3 : (thOr fun v : Fin (m * p + 1) =>
      if Nat.testBit ((((primRoot p hp) ^ v.val : (ZMod p)ˣ) : ZMod p)).val k then
        weightedSumEq (dlogResidueWeights m p hp) v.val
      else Unbounded.constCircuit Threshold.ofUnbounded false).depth ≤ 4 :=
    depth_thOr_le fun v => by
      split_ifs
      · exact depth_weightedSumEq_le _ _
      · exact (Unbounded.depth_constCircuit_le false).trans (by omega)
  exact h1.trans (by omega)

private theorem fanInAtMost_modProdBitFromResidues {m p r : ℕ} (hp : p.Prime) (k : ℕ)
    (hr1 : m * p ^ 2 + 1 ≤ r) (hr2 : 2 ≤ r) :
    (modProdBitFromResidues m p hp k).FanInAtMost r := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmp : m * p ≤ m * p ^ 2 := by
    rw [sq, ← mul_assoc]
    exact Nat.le_mul_of_pos_right (m * p) hp.pos
  have hm : m ≤ m * p ^ 2 :=
    (Nat.le_mul_of_pos_right m hp.pos).trans hmp
  refine Unbounded.fanInAtMost_binCircuit (.and 2) rfl
    (Unbounded.fanInAtMost_notCircuit (fanInAtMost_hasZeroOnResidues hp (by omega)) (by omega))
    (fanInAtMost_thOr (fun v => by
      split_ifs
      · exact fanInAtMost_weightedSumEq _ _
          ((sum_dlogResidueWeights_le m p hp).trans (by omega)) hr2
      · exact Unbounded.fanInAtMost_constCircuit false r) (by omega))
    hr2

/-- Bit `k` of `(∏ i, X_i) % p` computed directly from `x : BitString (m * L)` in depth `≤ 9`. -/
private noncomputable def modProdBit (m L p : ℕ) (hp : p.Prime) (k : ℕ) :
    Circuit Threshold.signature (m * L) 1 :=
  (modProdBitFromResidues m p hp k).comp (residuesModCircuit m L p)

private theorem eval_modProdBit {m L p : ℕ} (hp : p.Prime) (k : ℕ) (x : BitString (m * L)) :
    (modProdBit m L p hp k).eval Threshold.interpretation x 0 =
      Nat.testBit
        ((∏ i : Fin m,
          (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)) % p) k := by
  rw [modProdBit, Circuit.eval_comp]
  exact eval_modProdBitFromResidues hp k x

private theorem size_modProdBit_le (m L p : ℕ) (hp : p.Prime) (k : ℕ) :
    (modProdBit m L p hp k).size ≤ m * p * (4 * L + 9) + 8 := by
  rw [modProdBit, Circuit.size_comp, size_residuesModCircuit]
  have h := size_modProdBitFromResidues_le m p hp k
  have heq : m * p * (4 * (L + 1) + 1) + 4 * m * p = m * p * (4 * L + 9) := by ring
  omega

private theorem depth_modProdBit_le (m L p : ℕ) (hp : p.Prime) (k : ℕ) :
    (modProdBit m L p hp k).depth ≤ 9 := by
  unfold modProdBit
  have h1 := Circuit.depth_comp_le (modProdBitFromResidues m p hp k) (residuesModCircuit m L p)
  have h2 := depth_modProdBitFromResidues_le m p hp k
  have h3 := depth_residuesModCircuit_le m L p
  omega

private theorem fanInAtMost_modProdBit {m L p r : ℕ} (hp : p.Prime) (k : ℕ)
    (hrL : L * p + 1 ≤ r) (hrM : m * p ^ 2 + 1 ≤ r) (hr2 : 2 ≤ r) :
    (modProdBit m L p hp k).FanInAtMost r := by
  have hL1 : L + 1 ≤ L * p + 1 :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_right L hp.pos) 1
  exact (fanInAtMost_modProdBitFromResidues hp k hrM hr2).comp
    (fanInAtMost_residuesModCircuit hp.pos (by omega) (by omega) hr2)

/-! ### Stage 2: shifted CRT term assembly and iterated addition -/

/-- Equivalence indexing `crtPrimes B` by `Fin (crtNumPrimes B)`. -/
private noncomputable def crtPrimesEquiv (B : ℕ) :
    Fin (crtNumPrimes B) ≃ {p : ℕ // p ∈ crtPrimes B} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (crtPrimes B))).symm

/-- Single bit `j` of shifted CRT term `r = (idxP, k)` for variable inputs
`x : BitString (m * L)`. -/
private noncomputable def crtTermBit (m L : ℕ)
    (r : Fin (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1)))
    (j : Fin (crtTermBitW (m * L + 1))) : Circuit Threshold.signature (m * L) 1 :=
  let B := m * L + 1
  let pk := finProdFinEquiv.symm r
  let p := (crtPrimesEquiv B pk.1).val
  let hp : p.Prime := prime_of_mem_crtPrimes (crtPrimesEquiv B pk.1).property
  if Nat.testBit (crtIdempotent B p * 2 ^ pk.2.val) j.val then
    modProdBit m L p hp pk.2.val
  else Unbounded.constCircuit Threshold.ofUnbounded false

/-- Stage 1+2a: assemble all `(t * bY)` shifted `W_T`-bit CRT terms into a flat bit vector. -/
private noncomputable def crtTermsCircuit (m L : ℕ) :
    Circuit Threshold.signature (m * L)
      ((crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1)) *
        crtTermBitW (m * L + 1)) :=
  Circuit.pi fun idx =>
    let rj := finProdFinEquiv.symm idx
    crtTermBit m L rj.1 rj.2

private theorem sum_eval_crtTermsCircuit (m L : ℕ) (x : BitString (m * L)) :
    let B := m * L + 1
    let N := crtNumPrimes B * crtPrimeBitW B
    let W := crtTermBitW B
    let P := ∏ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)
    let y := (crtTermsCircuit m L).eval Threshold.interpretation x
    (∑ r : Fin N, (BitString.equivFin W (fun j : Fin W => y (finProdFinEquiv (r, j))) : ℕ)) =
      ∑ p ∈ crtPrimes B, (P % p) * crtIdempotent B p := by
  intro B N W P y
  have hterm : ∀ (idxP : Fin (crtNumPrimes B)) (k : Fin (crtPrimeBitW B)),
      let p := (crtPrimesEquiv B idxP).val
      (BitString.equivFin W
        (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) : ℕ) =
        (Nat.testBit (P % p) k.val).toNat * (crtIdempotent B p * 2 ^ k.val) := by
    intro idxP k p
    have hp_mem : p ∈ crtPrimes B := (crtPrimesEquiv B idxP).property
    have hp : p.Prime := prime_of_mem_crtPrimes hp_mem
    have hbit : ∀ j : Fin W, y (finProdFinEquiv (finProdFinEquiv (idxP, k), j)) =
        (if Nat.testBit (crtIdempotent B p * 2 ^ k.val) j.val then
          Nat.testBit (P % p) k.val
        else false) := by
      intro j
      dsimp only [y, crtTermsCircuit]
      rw [Circuit.eval_pi]
      simp only [Equiv.symm_apply_apply, crtTermBit]
      split_ifs with h
      · exact eval_modProdBit hp k.val x
      · simp
    cases hb : Nat.testBit (P % p) k.val
    · have hall : (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) =
          fun _ => false := by
        funext j
        rw [hbit j, hb]
        split_ifs <;> rfl
      rw [hall, BitString.val_equivFin_false]
      simp
    · have hall : (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) =
          (BitString.equivFin W).symm
            ⟨crtIdempotent B p * 2 ^ k.val, crtIdempotent_mul_pow_lt hp_mem k.isLt⟩ := by
        funext j
        rw [hbit j, hb, BitString.equivFin_symm_apply]
        cases Nat.testBit (crtIdempotent B p * 2 ^ k.val) j.val <;> rfl
      rw [hall, Equiv.apply_symm_apply]
      simp
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ idxP : Fin (crtNumPrimes B),
      let p := (crtPrimesEquiv B idxP).val
      (∑ k : Fin (crtPrimeBitW B),
          (BitString.equivFin W
            (fun j : Fin W => y (finProdFinEquiv (finProdFinEquiv (idxP, k), j))) : ℕ)) =
        (P % p) * crtIdempotent B p := by
    intro idxP p
    have hp_mem : p ∈ crtPrimes B := (crtPrimesEquiv B idxP).property
    have hp : p.Prime := prime_of_mem_crtPrimes hp_mem
    have hlt : P % p < 2 ^ crtPrimeBitW B :=
      lt_trans (Nat.mod_lt _ hp.pos) (lt_two_pow_crtPrimeBitW hp_mem)
    calc
      (∑ k : Fin (crtPrimeBitW B), _)
          = ∑ k : Fin (crtPrimeBitW B),
              (Nat.testBit (P % p) k.val).toNat * (crtIdempotent B p * 2 ^ k.val) :=
            Finset.sum_congr rfl fun k _ => hterm idxP k
      _ = (∑ k : Fin (crtPrimeBitW B), 2 ^ k.val * (Nat.testBit (P % p) k.val).toNat) *
            crtIdempotent B p := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = (P % p) * crtIdempotent B p := by rw [Nat.sum_two_pow_mul_testBit hlt]
  simp_rw [hinner]
  rw [Equiv.sum_comp (crtPrimesEquiv B)
    (fun s : {p : ℕ // p ∈ crtPrimes B} => (P % s.val) * crtIdempotent B s.val)]
  exact Finset.sum_coe_sort (crtPrimes B) (fun p => (P % p) * crtIdempotent B p)

private theorem depth_crtTermsCircuit_le (m L : ℕ) : (crtTermsCircuit m L).depth ≤ 9 :=
  Circuit.depth_pi_le _ fun _ => by
    unfold crtTermBit
    dsimp only
    split_ifs
    · exact depth_modProdBit_le _ _ _ _ _
    · exact (Unbounded.depth_constCircuit_le false).trans (by omega)

/-! ### Stage 3: constant-depth modular reduction `T ↦ T % Q` -/

private theorem outWidth_le_iterAddOutW (m L : ℕ) :
    let B := m * L + 1
    B ≤ iterAddOutW (crtNumPrimes B * crtPrimeBitW B) (crtTermBitW B) := by
  intro B
  have h1 : B ≤ crtTermBitW B := by
    unfold crtTermBitW
    have hB := le_crtNumPrimes B
    have hb := crtPrimeBitW_pos B
    calc B ≤ crtNumPrimes B + 1 := by omega
      _ = (crtNumPrimes B + 1) * 1 := (mul_one _).symm
      _ ≤ (crtNumPrimes B + 1) * crtPrimeBitW B := Nat.mul_le_mul_left _ hb
  exact h1.trans (le_iterAddOutW (crtNumPrimes B * crtPrimeBitW B) (crtTermBitW B))

/-- Constant-depth `AC⁰` reduction modulo `Q` for inputs `y` with `(equivFin W y : ℕ) < numQ * Q`
and `(equivFin W y : ℕ) % Q < 2 ^ B` (`depth ≤ 9`). -/
private def modQCircuit (W B Q numQ : ℕ) (hBW : B ≤ W) : Circuit Threshold.signature W B :=
  Circuit.pi fun j : Fin B =>
    thOr fun q : Fin numQ =>
      let inRange :=
        Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
          (Unbounded.notCircuit Threshold.ofUnbounded (ac0LtConst W (q.val * Q)))
          (ac0LtConst W ((q.val + 1) * Q))
      let subBit :=
        (ac0SubConst W (q.val * Q)).comapOutputs fun _ : Fin 1 =>
          ⟨j.val, lt_of_lt_of_le j.isLt hBW⟩
      Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl inRange subBit

private theorem val_eval_modQCircuit {W B Q numQ : ℕ} (hBW : B ≤ W) (hQ : 0 < Q)
    {y : BitString W} (hy_lt : (BitString.equivFin W y : ℕ) < numQ * Q)
    (hrem_lt : (BitString.equivFin W y : ℕ) % Q < 2 ^ B) :
    (BitString.equivFin B ((modQCircuit W B Q numQ hBW).eval Threshold.interpretation y) : ℕ) =
      (BitString.equivFin W y : ℕ) % Q := by
  set yval := (BitString.equivFin W y : ℕ)
  have heq : (modQCircuit W B Q numQ hBW).eval Threshold.interpretation y =
      (BitString.equivFin B).symm ⟨yval % Q, hrem_lt⟩ := by
    funext j
    rw [modQCircuit, Circuit.eval_pi, BitString.equivFin_symm_apply, Bool.eq_iff_iff]
    simp only [eval_thOr, Unbounded.eval_binCircuit_and, Unbounded.eval_notCircuit,
      eval_ac0LtConst, Circuit.eval_comapOutputs, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨q, ⟨hq_le, hq_lt⟩, hbit⟩
      have hdiv : yval / Q = q.val :=
        Nat.div_eq_of_lt_le hq_le (by simpa [add_mul, one_mul, mul_comm] using hq_lt)
      have hsub : yval - q.val * Q = yval % Q := by
        have hdm := Nat.div_add_mod yval Q
        rw [hdiv, mul_comm] at hdm
        omega
      have htb := BitString.testBit_equivFin
        ((ac0SubConst W (q.val * Q)).eval Threshold.interpretation y)
        ⟨j.val, lt_of_lt_of_le j.isLt hBW⟩
      rw [val_eval_ac0SubConst hq_le, hsub] at htb
      simpa [htb] using hbit
    · intro hbit
      have hq_lt : yval / Q < numQ := (Nat.div_lt_iff_lt_mul hQ).mpr hy_lt
      refine ⟨⟨yval / Q, hq_lt⟩, ⟨Nat.div_mul_le_self yval Q, ?_⟩, ?_⟩
      · have hdm := Nat.div_add_mod yval Q
        have hml := Nat.mod_lt yval hQ
        have hmul : (yval / Q + 1) * Q = Q * (yval / Q) + Q := by ring
        dsimp only
        omega
      · have hle := Nat.div_mul_le_self yval Q
        have hsub : yval - (yval / Q) * Q = yval % Q := by
          have hdm := Nat.div_add_mod yval Q
          rw [mul_comm] at hdm
          omega
        have htb := BitString.testBit_equivFin
          ((ac0SubConst W ((yval / Q) * Q)).eval Threshold.interpretation y)
          ⟨j.val, lt_of_lt_of_le j.isLt hBW⟩
        rw [val_eval_ac0SubConst hle, hsub] at htb
        simpa [htb] using hbit
  rw [heq, Equiv.apply_symm_apply]

private theorem depth_modQCircuit_le (W B Q numQ : ℕ) (hBW : B ≤ W) :
    (modQCircuit W B Q numQ hBW).depth ≤ 9 := by
  refine Circuit.depth_pi_le _ fun j => depth_thOr_le fun q => ?_
  have h0 := Unbounded.depth_binCircuit_le (φ := Threshold.ofUnbounded) (.and 2) rfl
    (Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
      (Unbounded.notCircuit Threshold.ofUnbounded (ac0LtConst W (q.val * Q)))
      (ac0LtConst W ((q.val + 1) * Q)))
    ((ac0SubConst W (q.val * Q)).comapOutputs fun _ : Fin 1 =>
      ⟨j.val, lt_of_lt_of_le j.isLt hBW⟩)
  have h1 := Unbounded.depth_binCircuit_le (φ := Threshold.ofUnbounded) (.and 2) rfl
    (Unbounded.notCircuit Threshold.ofUnbounded (ac0LtConst W (q.val * Q)))
    (ac0LtConst W ((q.val + 1) * Q))
  have h2 := (Unbounded.depth_notCircuit_le (φ := Threshold.ofUnbounded)
    (ac0LtConst W (q.val * Q))).trans (Nat.add_le_add_right (depth_ac0LtConst_le W _) 1)
  have h3 := depth_ac0LtConst_le W ((q.val + 1) * Q)
  have h4 := (depth_comapOutputs_le (ac0SubConst W (q.val * Q))
    (fun _ : Fin 1 => ⟨j.val, lt_of_lt_of_le j.isLt hBW⟩)).trans (depth_ac0SubConst_le W _)
  dsimp only
  omega

private theorem size_modQCircuit_le (W B Q numQ : ℕ) (hBW : B ≤ W) :
    (modQCircuit W B Q numQ hBW).size ≤
      B * (numQ * (2 * W * (W + 2) + (W + 1) ^ 3 + 7 * (W + 1) + 5) + 1) := by
  rw [modQCircuit, Circuit.size_pi]
  refine (Finset.sum_le_sum (g := fun _ =>
      numQ * (2 * W * (W + 2) + (W + 1) ^ 3 + 7 * (W + 1) + 5) + 1) fun j _ => ?_).trans_eq
    (by simp)
  rw [size_thOr]
  refine Nat.add_le_add_right ?_ 1
  refine (Finset.sum_le_sum (g := fun _ => 2 * W * (W + 2) + (W + 1) ^ 3 + 7 * (W + 1) + 5)
    fun q _ => ?_).trans_eq (by simp)
  simp only [Unbounded.size_binCircuit, Unbounded.size_notCircuit]
  change (ac0LtConst W (q.val * Q)).size + 1 + (ac0LtConst W ((q.val + 1) * Q)).size + 1 +
      (ac0SubConst W (q.val * Q)).size + 1 ≤ _
  have hlt1 := size_ac0LtConst_le W (q.val * Q)
  have hlt2 := size_ac0LtConst_le W ((q.val + 1) * Q)
  have hsub := size_ac0SubConst_le W (q.val * Q)
  have h2W : 2 * W * (W + 2) = 2 * (W * (W + 2)) := by ring
  omega

private theorem fanInAtMost_modQCircuit (W B Q numQ r : ℕ) (hBW : B ≤ W)
    (hrW : W ≤ r) (hrN : numQ ≤ r) (hr3 : 3 ≤ r) :
    (modQCircuit W B Q numQ hBW).FanInAtMost r := by
  refine Circuit.fanInAtMost_pi fun j => fanInAtMost_thOr (fun q => ?_) hrN
  refine Unbounded.fanInAtMost_binCircuit (.and 2) rfl ?_ ?_ (by omega)
  · exact Unbounded.fanInAtMost_binCircuit (.and 2) rfl
      (Unbounded.fanInAtMost_notCircuit
        ((fanInAtMost_ac0LtConst W _).mono (max_le (by omega) hrW)) (by omega))
      ((fanInAtMost_ac0LtConst W _).mono (max_le (by omega) hrW)) (by omega)
  · exact (fanInAtMost_ac0SubConst W _).mono (max_le hr3 hrW)

/-! ### Complete constant-depth iterated multiplication circuit -/

/-- **Non-uniform constant-depth `TC⁰` iterated multiplication circuit** computing the exact
`(m * L + 1)`-bit binary expansion of `∏ i : Fin m, X_i` for `m` variable unsigned `L`-bit integers
packed in row-major order via `finProdFinEquiv : Fin m × Fin L ≃ Fin (m * L)` (`depth ≤ 28`,
explicit polynomial size and polynomial `FanInAtMost` in `(m, L)`). The construction is
`noncomputable` and non-uniform (classical choices for `Fintype.equivFinOfCardEq`, primitive roots,
discrete logarithms, and CRT orthogonal idempotents). -/
noncomputable def iteratedProdCircuit (m L : ℕ) :
    Circuit Threshold.signature (m * L) (m * L + 1) :=
  let B := m * L + 1
  let N := crtNumPrimes B * crtPrimeBitW B
  let W := crtTermBitW B
  let W_out := iterAddOutW N W
  let numQ := crtNumPrimes B * crtPrimeBound B + 1
  (modQCircuit W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)).comp
    ((iteratedAddCircuit N W).comp (crtTermsCircuit m L))

/-- **Exactness of `iteratedProdCircuit`**: for every input `x : BitString (m * L)` encoding `m`
unsigned `L`-bit integers, the circuit outputs the exact unsigned binary representation of their
product. -/
theorem val_eval_iteratedProdCircuit (m L : ℕ) (x : BitString (m * L)) :
    (BitString.equivFin (m * L + 1)
      ((iteratedProdCircuit m L).eval Threshold.interpretation x) : ℕ) =
      ∏ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) := by
  set B := m * L + 1
  set N := crtNumPrimes B * crtPrimeBitW B
  set W := crtTermBitW B
  set P := ∏ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ)
  have hP_lt_pow : P < 2 ^ B := prod_equivFin_lt m L x
  have hP_lt_Q : P < crtMod B := lt_of_lt_of_le hP_lt_pow (two_pow_le_crtMod B)
  have hcrt := crt_reconstruct hP_lt_Q (fun p => P % p) (fun _ _ => rfl)
  dsimp only at hcrt
  have hadd :
      (BitString.equivFin (iterAddOutW N W)
        (((iteratedAddCircuit N W).comp (crtTermsCircuit m L)).eval
          Threshold.interpretation x) : ℕ) = ∑ p ∈ crtPrimes B, (P % p) * crtIdempotent B p := by
    rw [Circuit.eval_comp, val_eval_iteratedAddCircuit]
    exact sum_eval_crtTermsCircuit m L x
  rw [iteratedProdCircuit, Circuit.eval_comp]
  have hrem_lt :
      (BitString.equivFin (iterAddOutW N W)
        (((iteratedAddCircuit N W).comp (crtTermsCircuit m L)).eval
          Threshold.interpretation x) : ℕ) % crtMod B < 2 ^ B := by
    rw [hadd, hcrt.1]
    exact hP_lt_pow
  have hy_lt :
      (BitString.equivFin (iterAddOutW N W)
        (((iteratedAddCircuit N W).comp (crtTermsCircuit m L)).eval
          Threshold.interpretation x) : ℕ) < (crtNumPrimes B * crtPrimeBound B + 1) * crtMod B := by
    rw [hadd]
    exact hcrt.2
  rw [val_eval_modQCircuit (outWidth_le_iterAddOutW m L) (crtMod_pos B) hy_lt hrem_lt,
    hadd, hcrt.1]

/-- `iteratedProdCircuit m L` has constant depth at most `28`. -/
theorem depth_iteratedProdCircuit_le (m L : ℕ) : (iteratedProdCircuit m L).depth ≤ 28 := by
  set B := m * L + 1
  set N := crtNumPrimes B * crtPrimeBitW B
  set W := crtTermBitW B
  set W_out := iterAddOutW N W
  set numQ := crtNumPrimes B * crtPrimeBound B + 1
  unfold iteratedProdCircuit
  dsimp only
  have h1 := Circuit.depth_comp_le
    (modQCircuit W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L))
    ((iteratedAddCircuit N W).comp (crtTermsCircuit m L))
  have h2 := Circuit.depth_comp_le (iteratedAddCircuit N W) (crtTermsCircuit m L)
  have hmod := depth_modQCircuit_le W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)
  have hadd := depth_iteratedAddCircuit_le N W
  have hterms := depth_crtTermsCircuit_le m L
  change ((modQCircuit W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)).comp
    ((iteratedAddCircuit N W).comp (crtTermsCircuit m L))).depth ≤ 28
  omega

/-! ### Shared scale parameter and polynomial size and fan-in bounds -/

/-- Shared polynomial scale `S = m + L + crtPrimeBound (m * L + 1)` bounding all stage
parameters. -/
private def crtScale (m L : ℕ) : ℕ :=
  m + L + crtPrimeBound (m * L + 1)

private theorem four_le_crtScale (m L : ℕ) : 4 ≤ crtScale m L :=
  (four_le_crtPrimeBound (m * L + 1)).trans (Nat.le_add_left _ _)

private theorem crtScale_le (m L : ℕ) : crtScale m L ≤ 7 * (m * L + m + L + 2) ^ 2 := by
  unfold crtScale
  have hc := crtPrimeBound_le (m * L + 1)
  have hsq : (m * L + 1 + 1) ^ 2 ≤ (m * L + m + L + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmL : m + L ≤ (m * L + m + L + 2) ^ 2 := by
    have hlin : m + L ≤ m * L + m + L + 2 := by omega
    nlinarith
  omega

private theorem crtNumTerms_le_sq (m L : ℕ) :
    crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1) ≤ crtScale m L ^ 2 := by
  have hYS : crtPrimeBound (m * L + 1) ≤ crtScale m L := Nat.le_add_left _ _
  have htS : crtNumPrimes (m * L + 1) ≤ crtScale m L := (crtNumPrimes_le _).trans hYS
  have hbS : crtPrimeBitW (m * L + 1) ≤ crtScale m L := (crtPrimeBitW_le _).trans hYS
  exact (Nat.mul_le_mul htS hbS).trans_eq (sq _).symm

private theorem crtTermBitW_le_sq (m L : ℕ) :
    crtTermBitW (m * L + 1) ≤ 2 * crtScale m L ^ 2 := by
  have hYS : crtPrimeBound (m * L + 1) ≤ crtScale m L := Nat.le_add_left _ _
  have htS : crtNumPrimes (m * L + 1) ≤ crtScale m L := (crtNumPrimes_le _).trans hYS
  have hbS : crtPrimeBitW (m * L + 1) ≤ crtScale m L := (crtPrimeBitW_le _).trans hYS
  have h4S := four_le_crtScale m L
  unfold crtTermBitW
  calc (crtNumPrimes (m * L + 1) + 1) * crtPrimeBitW (m * L + 1)
      ≤ (2 * crtScale m L) * crtScale m L := Nat.mul_le_mul (by omega) hbS
    _ = 2 * crtScale m L ^ 2 := by ring

private theorem iterAddOutW_crt_le_sq (m L : ℕ) :
    iterAddOutW (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1)) (crtTermBitW (m * L + 1)) ≤
      7 * crtScale m L ^ 2 := by
  have hN := crtNumTerms_le_sq m L
  have hW := crtTermBitW_le_sq m L
  have h4S := four_le_crtScale m L
  have h5 : 5 ≤ crtScale m L ^ 2 := by nlinarith
  have hout := iterAddOutW_le (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1))
    (crtTermBitW (m * L + 1))
  omega

private theorem crtNumQ_le_sq (m L : ℕ) :
    crtNumPrimes (m * L + 1) * crtPrimeBound (m * L + 1) + 1 ≤ 2 * crtScale m L ^ 2 := by
  have hYS : crtPrimeBound (m * L + 1) ≤ crtScale m L := Nat.le_add_left _ _
  have htS : crtNumPrimes (m * L + 1) ≤ crtScale m L := (crtNumPrimes_le _).trans hYS
  have h4S := four_le_crtScale m L
  have hmul : crtNumPrimes (m * L + 1) * crtPrimeBound (m * L + 1) ≤ crtScale m L ^ 2 :=
    (Nat.mul_le_mul htS hYS).trans_eq (sq _).symm
  have h1 : 1 ≤ crtScale m L ^ 2 := by nlinarith
  omega

private theorem crtTermBit_prop {m L : ℕ} {P : Circuit Threshold.signature (m * L) 1 → Prop}
    (r : Fin (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1)))
    (j : Fin (crtTermBitW (m * L + 1)))
    (hconst : P (Unbounded.constCircuit Threshold.ofUnbounded false))
    (hmod : ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), p ≤ crtScale m L → P (modProdBit m L p hp k)) :
    P (crtTermBit m L r j) := by
  unfold crtTermBit
  dsimp only
  split_ifs
  · have hmem := (crtPrimesEquiv (m * L + 1) (finProdFinEquiv.symm r).1).property
    exact hmod _ (prime_of_mem_crtPrimes hmem) _
      ((le_crtPrimeBound_of_mem hmem).trans (Nat.le_add_left _ _))
  · exact hconst

private theorem size_crtTermsCircuit_le (m L : ℕ) :
    (crtTermsCircuit m L).size ≤ 16 * crtScale m L ^ 7 := by
  let B := m * L + 1
  set S := crtScale m L
  have h4S : 4 ≤ S := four_le_crtScale m L
  have hmS : m ≤ S := by unfold S crtScale; omega
  have hLS : L ≤ S := by unfold S crtScale; omega
  rw [crtTermsCircuit, Circuit.size_pi]
  have hbit : ∀ idx : Fin ((crtNumPrimes B * crtPrimeBitW B) * crtTermBitW B),
      (crtTermBit m L (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).size ≤
        8 * S ^ 3 := fun idx =>
    crtTermBit_prop (P := fun C => C.size ≤ 8 * S ^ 3) _ _
      (by
        simp only [Unbounded.size_constCircuit]
        have : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
        omega)
      (fun p hp k hpS => by
        have hmb := size_modProdBit_le m L p hp k
        have hmp : m * p ≤ S ^ 2 := (Nat.mul_le_mul hmS hpS).trans_eq (sq S).symm
        have hL9 : 4 * L + 9 ≤ 7 * S := by omega
        have hmul : m * p * (4 * L + 9) ≤ 7 * S ^ 3 :=
          (Nat.mul_le_mul hmp hL9).trans_eq (by ring)
        have h8 : 8 ≤ S ^ 3 := by
          have : 4 ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left h4S 3
          omega
        exact hmb.trans (by omega))
  calc
    (∑ idx : Fin ((crtNumPrimes B * crtPrimeBitW B) * crtTermBitW B), _)
        ≤ ∑ _idx : Fin ((crtNumPrimes B * crtPrimeBitW B) * crtTermBitW B), (8 * S ^ 3) :=
          Finset.sum_le_sum fun idx _ => hbit idx
    _ = ((crtNumPrimes B * crtPrimeBitW B) * crtTermBitW B) * (8 * S ^ 3) := by simp
    _ ≤ (S ^ 2 * (2 * S ^ 2)) * (8 * S ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (crtNumTerms_le_sq m L) (crtTermBitW_le_sq m L))
    _ = 16 * S ^ 7 := by ring

private theorem size_iteratedAddCircuit_crt_le (m L : ℕ) :
    (iteratedAddCircuit (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1))
      (crtTermBitW (m * L + 1))).size ≤ 1600 * crtScale m L ^ 6 := by
  set B := m * L + 1
  set S := crtScale m L
  set N := crtNumPrimes B * crtPrimeBitW B
  set W := crtTermBitW B
  have h4S : 4 ≤ S := four_le_crtScale m L
  have hN : N ≤ S ^ 2 := crtNumTerms_le_sq m L
  have hW : W ≤ 2 * S ^ 2 := crtTermBitW_le_sq m L
  have hia := size_iteratedAddCircuit_le N W
  have hA : W + 4 * (N + 1) ≤ 7 * S ^ 2 := by nlinarith
  have hA1 : W + 4 * (N + 1) + 1 ≤ 8 * S ^ 2 := by nlinarith
  have hN1 : N + 1 ≤ 2 * S ^ 2 := by nlinarith
  have hN1sq : (N + 1) ^ 2 ≤ 4 * S ^ 4 :=
    (Nat.pow_le_pow_left hN1 2).trans_eq (by ring)
  have h5 : 5 ≤ S ^ 4 := by have : 4 ^ 4 ≤ S ^ 4 := Nat.pow_le_pow_left h4S 4; omega
  have ht1 : 2 * (W + 4 * (N + 1)) * (16 * (N + 1) ^ 2 + 5) ≤ 910 * S ^ 6 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA)
      (by omega : 16 * (N + 1) ^ 2 + 5 ≤ 65 * S ^ 4)).trans_eq (by ring)
  have ht2 : (W + 4 * (N + 1) + 1) ^ 3 ≤ 512 * S ^ 6 :=
    (Nat.pow_le_pow_left hA1 3).trans_eq (by ring)
  have hS26 : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht3 : 6 * (W + 4 * (N + 1) + 1) ≤ 48 * S ^ 6 :=
    (Nat.mul_le_mul_left 6 hA1).trans ((by ring : 6 * (8 * S ^ 2) = 48 * S ^ 2).le.trans
      (Nat.mul_le_mul_left 48 hS26))
  omega

private theorem size_modQCircuit_crt_le (m L : ℕ) :
    let B := m * L + 1
    let W_out := iterAddOutW (crtNumPrimes B * crtPrimeBitW B) (crtTermBitW B)
    let numQ := crtNumPrimes B * crtPrimeBound B + 1
    (modQCircuit W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)).size ≤
      2000 * crtScale m L ^ 9 := by
  intro B W_out numQ
  set S := crtScale m L
  have h4S : 4 ≤ S := four_le_crtScale m L
  have hBS : B ≤ S := (le_crtNumPrimes B).trans ((crtNumPrimes_le B).trans (Nat.le_add_left _ _))
  have hWout : W_out ≤ 7 * S ^ 2 := iterAddOutW_crt_le_sq m L
  have hnumQ : numQ ≤ 2 * S ^ 2 := crtNumQ_le_sq m L
  have hW1 : W_out + 1 ≤ 8 * S ^ 2 := by nlinarith
  have hW2 : W_out + 2 ≤ 8 * S ^ 2 := by nlinarith
  have hWW : W_out * (W_out + 2) ≤ 56 * S ^ 4 :=
    (Nat.mul_le_mul hWout hW2).trans_eq (by ring)
  have hW3 : (W_out + 1) ^ 3 ≤ 512 * S ^ 6 :=
    (Nat.pow_le_pow_left hW1 3).trans_eq (by ring)
  have hS26 : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS46 : S ^ 4 ≤ S ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S6 : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S (by omega)
  have h1S8 : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S (by omega)
  have hinner : 2 * W_out * (W_out + 2) + (W_out + 1) ^ 3 + 7 * (W_out + 1) + 5 ≤ 700 * S ^ 6 := by
    have h2WW : 2 * W_out * (W_out + 2) = 2 * (W_out * (W_out + 2)) := by ring
    omega
  have hmid : numQ * (2 * W_out * (W_out + 2) + (W_out + 1) ^ 3 + 7 * (W_out + 1) + 5) + 1 ≤
      2000 * S ^ 8 := by
    have hmul : numQ * (2 * W_out * (W_out + 2) + (W_out + 1) ^ 3 + 7 * (W_out + 1) + 5) ≤
        1400 * S ^ 8 := (Nat.mul_le_mul hnumQ hinner).trans_eq (by ring)
    omega
  calc
    (modQCircuit W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)).size
        ≤ B * (numQ * (2 * W_out * (W_out + 2) + (W_out + 1) ^ 3 + 7 * (W_out + 1) + 5) + 1) :=
          size_modQCircuit_le W_out B (crtMod B) numQ (outWidth_le_iterAddOutW m L)
    _ ≤ S * (2000 * S ^ 8) := Nat.mul_le_mul hBS hmid
    _ = 2000 * S ^ 9 := by ring

/-- Explicit polynomial upper bound on the gate count of `iteratedProdCircuit m L` in `(m, L)`. -/
theorem size_iteratedProdCircuit_le (m L : ℕ) :
    (iteratedProdCircuit m L).size ≤ 4000 * (7 * (m * L + m + L + 2) ^ 2) ^ 9 := by
  set S := crtScale m L
  have hS1 : 1 ≤ S := (four_le_crtScale m L).trans' (by decide)
  have h1 : (iteratedProdCircuit m L).size ≤ 4000 * S ^ 9 := by
    unfold iteratedProdCircuit
    dsimp only
    rw [Circuit.size_comp, Circuit.size_comp]
    have hs1 : (crtTermsCircuit m L).size ≤ 16 * S ^ 7 := size_crtTermsCircuit_le m L
    have hs2 : (iteratedAddCircuit (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1))
        (crtTermBitW (m * L + 1))).size ≤ 1600 * S ^ 6 := size_iteratedAddCircuit_crt_le m L
    have hs3 : (modQCircuit
        (iterAddOutW (crtNumPrimes (m * L + 1) * crtPrimeBitW (m * L + 1))
          (crtTermBitW (m * L + 1)))
        (m * L + 1) (crtMod (m * L + 1))
        (crtNumPrimes (m * L + 1) * crtPrimeBound (m * L + 1) + 1)
        (outWidth_le_iterAddOutW m L)).size ≤ 2000 * S ^ 9 := size_modQCircuit_crt_le m L
    have hS69 : S ^ 6 ≤ S ^ 9 := Nat.pow_le_pow_right hS1 (by decide)
    have hS79 : S ^ 7 ≤ S ^ 9 := Nat.pow_le_pow_right hS1 (by decide)
    omega
  exact h1.trans (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_left (crtScale_le m L) 9))

private theorem fanInAtMost_crtTermsCircuit (m L : ℕ) :
    (crtTermsCircuit m L).FanInAtMost (17 * crtScale m L ^ 4) := by
  set S := crtScale m L
  set F := 17 * S ^ 4
  have h4S : 4 ≤ S := four_le_crtScale m L
  have hmS : m ≤ S := by unfold S crtScale; omega
  have hLS : L ≤ S := by unfold S crtScale; omega
  have hF2 : 2 ≤ F := by
    have : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S (by omega)
    dsimp only [F]
    omega
  refine Circuit.fanInAtMost_pi fun idx =>
    crtTermBit_prop (P := fun C => C.FanInAtMost F) _ _
      (Unbounded.fanInAtMost_constCircuit false F) fun p hp k hpS => ?_
  have hLp : L * p ≤ S ^ 2 := (Nat.mul_le_mul hLS hpS).trans_eq (sq S).symm
  have hmp2 : m * p ^ 2 ≤ S ^ 3 :=
    (Nat.mul_le_mul hmS (Nat.pow_le_pow_left hpS 2)).trans_eq (by ring)
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS34 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact fanInAtMost_modProdBit hp k (by dsimp only [F]; omega)
    (by dsimp only [F]; omega) hF2

/-- Explicit polynomial upper bound on the maximum gate fan-in of `iteratedProdCircuit m L` in
`(m, L)`. -/
theorem fanInAtMost_iteratedProdCircuit (m L : ℕ) :
    (iteratedProdCircuit m L).FanInAtMost (17 * (7 * (m * L + m + L + 2) ^ 2) ^ 4) := by
  set B := m * L + 1
  set S := crtScale m L
  set N := crtNumPrimes B * crtPrimeBitW B
  set W := crtTermBitW B
  set W_out := iterAddOutW N W
  set numQ := crtNumPrimes B * crtPrimeBound B + 1
  set F := 17 * S ^ 4
  have h4S : 4 ≤ S := four_le_crtScale m L
  have hN : N ≤ S ^ 2 := crtNumTerms_le_sq m L
  have hW : W ≤ 2 * S ^ 2 := crtTermBitW_le_sq m L
  have hWout : W_out ≤ 7 * S ^ 2 := iterAddOutW_crt_le_sq m L
  have hnumQ : numQ ≤ 2 * S ^ 2 := crtNumQ_le_sq m L
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hF3 : 3 ≤ F := by dsimp only [F]; nlinarith
  have hF_add : max (4 * (N + 1) ^ 2 + 1) (W + 4 * (N + 1)) ≤ F := by
    have hN1 : N + 1 ≤ 2 * S ^ 2 := by nlinarith
    have hN1sq : (N + 1) ^ 2 ≤ 4 * S ^ 4 :=
      (Nat.pow_le_pow_left hN1 2).trans_eq (by ring)
    exact max_le (by dsimp only [F]; nlinarith) (by dsimp only [F]; nlinarith)
  have hF : (iteratedProdCircuit m L).FanInAtMost F := by
    unfold iteratedProdCircuit
    dsimp only
    refine (fanInAtMost_modQCircuit W_out B (crtMod B) numQ F (outWidth_le_iterAddOutW m L)
      (by dsimp only [F]; nlinarith) (by dsimp only [F]; nlinarith) hF3).comp ?_
    exact ((fanInAtMost_iteratedAddCircuit N W).mono hF_add).comp (fanInAtMost_crtTermsCircuit m L)
  exact hF.mono (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left (crtScale_le m L) 4))

/-- **Iterated multiplication lies in non-uniform `TC⁰`**
[Hesse, Allender, and Barrington, Section 1 (p. 2), with Section 2 (`Imult`, p. 4) and Section 2.1
(non-uniform `TC⁰`, pp. 4–5)][HesseAllenderBarrington2002], via the construction of
[Beame, Cook, and Hoover, Section 4 (Lemma 4.1, Theorem 4.2) and Section 5 (Lemma 5.1),
pp. 996–998][BeameCookHoover1986]. This is not the P-uniform result of Beame, Cook, and Hoover,
Theorem 5.3, or of [Immerman and Landau, Theorem 2.3][ImmermanLandau1995], nor the
DLOGTIME-uniform one of Hesse, Allender, and Barrington; those remain open
([#10992](https://github.com/cslib-community/cslib-frontier/issues/10992)). For
any input-partition schedule `m, L : ℕ → ℕ` with `m n * L n ≤ n` and any fixed per-length output
bit schedule `j : ℕ → ℕ`, the language extracting bit `j n` of the unsigned product of the `m n`
`L n`-bit integers stored in the first `m n * L n` bits of `x` belongs to non-uniform
`Cslib.Circuits.Boolean.TC0` (`ConstDepth Threshold.interpretation`, without P- or
DLOGTIME-uniformity). -/
theorem iteratedProd_bit_mem_TC0 {m L : ℕ → ℕ} (hml : ∀ n, m n * L n ≤ n) (j : ℕ → ℕ) :
    Language.ofSlices (fun n (x : BitString n) =>
      Nat.testBit (∏ i : Fin (m n),
        (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩ : ℕ)) (j n)) ∈
      Cslib.Circuits.Boolean.TC0 := by
  rw [TC0_eq_constDepth_threshold, ConstDepth.mem_iff]
  let s : ℕ → ℕ := fun n => 4000 * (7 * (n * n + n + n + 2) ^ 2) ^ 9 + 1
  refine ⟨28, s, by fun_prop, fun n => ?_⟩
  by_cases hm0 : m n = 0
  · refine ⟨Unbounded.constCircuit Threshold.ofUnbounded (Nat.testBit 1 (j n)),
      fun x => funext fun _ => ?_,
      (Unbounded.depth_constCircuit_le _).trans (by omega), by simp [s]⟩
    rw [Language.slice_ofSlices, single_apply, Unbounded.eval_constCircuit]
    have hprod : (∏ i : Fin (m n),
        (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩ : ℕ)) = 1 := by
      simp [hm0]
    rw [hprod]
  · by_cases hL0 : L n = 0
    · refine ⟨Unbounded.constCircuit Threshold.ofUnbounded false,
        fun x => funext fun _ => ?_,
        (Unbounded.depth_constCircuit_le false).trans (by omega), by simp [s]⟩
      rw [Language.slice_ofSlices, single_apply, Unbounded.eval_constCircuit]
      have hprod : (∏ i : Fin (m n),
          (BitString.equivFin (L n) fun k =>
            x ⟨(finProdFinEquiv (i, k)).val,
              lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩ : ℕ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hm0⟩ : Fin (m n))) ?_
        have hlt := (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (⟨0, Nat.pos_of_ne_zero hm0⟩, k)).val,
            lt_of_lt_of_le (finProdFinEquiv _).isLt (hml n)⟩).isLt
        have hpow : 2 ^ L n = 1 := by rw [hL0]; rfl
        omega
      rw [hprod, Nat.zero_testBit]
    · have hm_le : m n ≤ n :=
        (Nat.le_mul_of_pos_right (m n) (Nat.pos_of_ne_zero hL0)).trans (hml n)
      have hL_le : L n ≤ n :=
        (Nat.le_mul_of_pos_left (L n) (Nat.pos_of_ne_zero hm0)).trans (hml n)
      obtain ⟨C, heval, hdepth, hsize⟩ := exists_thresholdCircuit_testBit (hml n)
        (iteratedProdCircuit (m n) (L n)) _ (val_eval_iteratedProdCircuit (m n) (L n)) (j n)
      refine ⟨C, fun x => funext fun o => by
          simpa only [Language.slice_ofSlices, single_apply] using congrFun (heval x) o,
        hdepth.trans (max_le (by omega) (depth_iteratedProdCircuit_le (m n) (L n))), ?_⟩
      have hml_sq : m n * L n + m n + L n + 2 ≤ n * n + n + n + 2 := by
        have := Nat.mul_le_mul hm_le hL_le
        omega
      have hpoly : 4000 * (7 * (m n * L n + m n + L n + 2) ^ 2) ^ 9 ≤
          4000 * (7 * (n * n + n + n + 2) ^ 2) ^ 9 :=
        Nat.mul_le_mul_left 4000
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hml_sq 2)) 9)
      exact hsize.trans (max_le (by simp [s])
        (((size_iteratedProdCircuit_le (m n) (L n)).trans hpoly).trans (Nat.le_succ _)))

end Cslib.Circuits.Boolean.TC0
