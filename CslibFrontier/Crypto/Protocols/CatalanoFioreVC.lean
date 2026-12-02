/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Catalano–Fiore vector commitments in a commutative group

The RSA-based vector commitment of Catalano and Fiore (PKC 2013) commits to a vector
`m : Fin q → ℤ` in a group `G` with a base `a` and public exponents `e : Fin q → ℕ` (distinct
primes in the paper). With `S i = a ^ ∏_{j ≠ i} e j` (`gen`), the commitment is
`C = ∏_j S j ^ m j` (`commit`), the opening at position `i` is
`Λ = ∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e k) ^ m j` (`openAt`), and the verifier checks
`Λ ^ e i * S i ^ m i = C` (`Verify`, decided by `verifyBool`).

* `verify_openAt`: honest openings verify.
* `updateCommit_commit`, `updateOpen_openAt`, `Verify.update`: changing position `j` by `δ`
  updates the commitment by the factor `S j ^ δ` and every opening at `i ≠ j` by the factor
  `(a ^ ∏_{k ≠ i, j} e k) ^ δ`; the openings at `j` are unchanged. The update preserves
  verification without knowledge of the rest of the vector.
* `extractRoot_pow`: two openings of the same commitment at the same position `i` to messages
  `m₁` and `m₂` yield an explicit `e i`-th root of `a` (`extractRoot`), by Bézout's identity, when
  `e i` is coprime to `∏_{j ≠ i} e j` and to `m₁ - m₂`. This is the algebraic step of position
  binding under the RSA assumption. For pairwise coprime exponents, a prime `e i` and distinct
  messages in `[0, e i)` the conditions hold (`extractRoot_pow_of_prime`).
* `commit_add`, `openAt_add`: commitments and openings are additively homomorphic in the vector.

## Scope

The statements are exact identities in an arbitrary commutative group; no hardness assumption is
stated and no security reduction or efficiency claim is made. The paper was not consulted for this
file; no theorem or page numbers are cited. Messages are integers: the binding argument needs them
to differ by an amount coprime to `e i`, which the message range `[0, e i)` guarantees for a prime
`e i`.

## Main definitions

* `Cslib.Crypto.Protocols.CatalanoFioreVC.prodExcept`, `prodExceptTwo`, `gen`: the products of
  exponents and the generators `S i`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commit`, `openAt`, `Verify`, `verifyBool`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.updateCommit`, `updateOpen`: incremental updates.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRoot`: the root from an equivocation.

## Main results

* `Cslib.Crypto.Protocols.CatalanoFioreVC.verify_openAt`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.updateCommit_commit`, `updateOpen_openAt`,
  `Verify.update`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRoot_pow`, `extractRoot_pow_of_prime`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commit_add`, `openAt_add`.

## References

* D. Catalano and D. Fiore, *Vector Commitments and Their Applications*, PKC 2013.
-/

public section

namespace Cslib.Crypto.Protocols.CatalanoFioreVC

variable {G : Type} [CommGroup G] {q : ℕ}

/-! ### Definitions -/

/-- The product of the exponents at all positions except `i`. -/
@[expose] def prodExcept (e : Fin q → ℕ) (i : Fin q) : ℕ := ∏ j ∈ Finset.univ.erase i, e j

/-- The product of the exponents at all positions except `i` and `j`. -/
@[expose] def prodExceptTwo (e : Fin q → ℕ) (i j : Fin q) : ℕ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, e k

/-- The generator `S i = a ^ ∏_{j ≠ i} e j` of position `i`. -/
@[expose] def gen (a : G) (e : Fin q → ℕ) (i : Fin q) : G := a ^ prodExcept e i

/-- The commitment `∏_j S j ^ m j` to the vector `m`. -/
@[expose] def commit (a : G) (e : Fin q → ℕ) (m : Fin q → ℤ) : G := ∏ j, gen a e j ^ m j

/-- The opening `∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e k) ^ m j` of the vector `m` at position `i`. -/
@[expose] def openAt (a : G) (e : Fin q → ℕ) (m : Fin q → ℤ) (i : Fin q) : G :=
  ∏ j ∈ Finset.univ.erase i, (a ^ prodExceptTwo e i j) ^ m j

/-- The verification equation `Λ ^ e i * S i ^ mi = C` for the opening `Λ` of `C` at
position `i` to the message `mi`. -/
@[expose] def Verify (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q) (mi : ℤ) : Prop :=
  Λ ^ e i * gen a e i ^ mi = C

/-- The verifier's decision. -/
@[expose] def verifyBool [DecidableEq G] (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q)
    (mi : ℤ) : Bool :=
  decide (Λ ^ e i * gen a e i ^ mi = C)

/-- The commitment after position `j` changes by `δ`. -/
@[expose] def updateCommit (a : G) (e : Fin q → ℕ) (C : G) (j : Fin q) (δ : ℤ) : G :=
  C * gen a e j ^ δ

/-- The opening at position `i` after position `j` changes by `δ`: unchanged for `i = j`, and
multiplied by `(a ^ ∏_{k ≠ i, j} e k) ^ δ` otherwise. -/
@[expose] def updateOpen (a : G) (e : Fin q → ℕ) (Λ : G) (i j : Fin q) (δ : ℤ) : G :=
  if i = j then Λ else Λ * (a ^ prodExceptTwo e i j) ^ δ

/-- The exponent `∏_{j ≠ i} e j * (m₂ - m₁)` paired with `e i` in Bézout's identity. -/
@[expose] def bindExponent (e : Fin q → ℕ) (i : Fin q) (m₁ m₂ : ℤ) : ℤ :=
  (prodExcept e i : ℤ) * (m₂ - m₁)

/-- The `e i`-th root of `a` from two openings `Λ₁`, `Λ₂` at position `i` to `m₁`, `m₂`:
`a ^ gcdA (e i) d * (Λ₁ / Λ₂) ^ gcdB (e i) d` with `d = bindExponent e i m₁ m₂`. -/
@[expose] def extractRoot (a : G) (e : Fin q → ℕ) (i : Fin q) (m₁ m₂ : ℤ) (Λ₁ Λ₂ : G) : G :=
  a ^ Int.gcdA (e i) (bindExponent e i m₁ m₂) * (Λ₁ / Λ₂) ^ Int.gcdB (e i) (bindExponent e i m₁ m₂)

/-! ### Completeness -/

variable (a : G) (e : Fin q → ℕ)

/-- `∏_{k ≠ i, j} e k * e i = ∏_{k ≠ j} e k` for `j ≠ i`. -/
theorem prodExceptTwo_mul {i j : Fin q} (hji : j ≠ i) :
    prodExceptTwo e i j * e i = prodExcept e j := by
  rw [prodExceptTwo, prodExcept, Finset.erase_right_comm, mul_comm,
    Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)]

/-- Raising `(x ^ p) ^ m` to the power `k` gives `(x ^ (p * k)) ^ m`. -/
private theorem pow_zpow_pow (x : G) (p : ℕ) (m : ℤ) (k : ℕ) :
    ((x ^ p) ^ m) ^ k = (x ^ (p * k)) ^ m := by
  rw [← zpow_natCast, ← zpow_natCast x p, ← zpow_natCast x (p * k), ← zpow_mul, ← zpow_mul,
    ← zpow_mul]
  congr 1
  push_cast
  ring

/-- The `e i`-th power of the opening is the commitment without position `i`. -/
theorem openAt_pow (m : Fin q → ℤ) (i : Fin q) :
    openAt a e m i ^ e i = ∏ j ∈ Finset.univ.erase i, gen a e j ^ m j := by
  rw [openAt, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [pow_zpow_pow, prodExceptTwo_mul e (Finset.ne_of_mem_erase hj), gen]

/-- **Completeness**: the honest opening at every position verifies. -/
theorem verify_openAt (m : Fin q → ℤ) (i : Fin q) :
    Verify a e (commit a e m) (openAt a e m i) i (m i) := by
  rw [Verify, openAt_pow, commit, mul_comm,
    Finset.mul_prod_erase _ (fun j => gen a e j ^ m j) (Finset.mem_univ i)]

/-- `verifyBool` decides `Verify`. -/
theorem verifyBool_eq_true_iff [DecidableEq G] (C Λ : G) (i : Fin q) (mi : ℤ) :
    verifyBool a e C Λ i mi = true ↔ Verify a e C Λ i mi := by
  rw [verifyBool, decide_eq_true_eq, Verify]

/-! ### Incremental updates -/

/-- **Commitment update**: changing position `j` from `m j` to `m'` multiplies the commitment by
`S j ^ (m' - m j)`. -/
theorem updateCommit_commit (m : Fin q → ℤ) (j : Fin q) (m' : ℤ) :
    updateCommit a e (commit a e m) j (m' - m j) = commit a e (Function.update m j m') := by
  have hpt : ∀ k, gen a e k ^ Function.update m j m' k =
      gen a e k ^ m k * (if k = j then gen a e j ^ (m' - m j) else 1) := fun k => by
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      rw [← zpow_add, add_sub_cancel]
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte, mul_one]
  rw [commit, commit, Finset.prod_congr rfl fun k _ => hpt k, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte, updateCommit]

/-- **Opening update**: changing position `j` from `m j` to `m'` turns the opening at `i` into
`updateOpen` of it, whether `i = j` or not. -/
theorem updateOpen_openAt (m : Fin q → ℤ) (i j : Fin q) (m' : ℤ) :
    updateOpen a e (openAt a e m i) i j (m' - m j) = openAt a e (Function.update m j m') i := by
  rw [updateOpen]
  split_ifs with hij
  · subst hij
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · have hpt : ∀ k ∈ Finset.univ.erase i, (a ^ prodExceptTwo e i k) ^ Function.update m j m' k =
        (a ^ prodExceptTwo e i k) ^ m k *
          (if k = j then (a ^ prodExceptTwo e i j) ^ (m' - m j) else 1) := fun k _ => by
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self, ↓reduceIte]
        rw [← zpow_add, add_sub_cancel]
      · simp only [Function.update_of_ne hk, hk, ↓reduceIte, mul_one]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [openAt, openAt, Finset.prod_congr rfl hpt, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' (Finset.univ.erase i) j]
    simp only [hj, ↓reduceIte]

/-- **Updates preserve verification**: if `Λ` opens `C` at `i` to `mi`, then after position `j`
changes by `δ` the updated opening opens the updated commitment at `i` to `mi + δ` (if `i = j`)
or `mi` (if `i ≠ j`), without knowledge of the rest of the vector. -/
theorem Verify.update {C Λ : G} {i : Fin q} {mi : ℤ} (h : Verify a e C Λ i mi) (j : Fin q)
    (δ : ℤ) :
    Verify a e (updateCommit a e C j δ) (updateOpen a e Λ i j δ) i
      (if i = j then mi + δ else mi) := by
  rw [Verify] at h ⊢
  rw [updateOpen, updateCommit, ← h]
  split_ifs with hij
  · subst hij
    rw [zpow_add, mul_assoc]
  · rw [mul_pow, pow_zpow_pow, prodExceptTwo_mul e (Ne.symm hij), ← gen, mul_right_comm]

/-! ### Position binding: extracting a root from an equivocation -/

/-- **Root extraction from an equivocation**: if `Λ₁` and `Λ₂` open the same commitment at
position `i` to `m₁` and `m₂`, `e i` is coprime to `∏_{j ≠ i} e j`, and `gcd(e i, m₁ - m₂) = 1`,
then `extractRoot` is an `e i`-th root of `a`. -/
theorem extractRoot_pow {C Λ₁ Λ₂ : G} {i : Fin q} {m₁ m₂ : ℤ} (h₁ : Verify a e C Λ₁ i m₁)
    (h₂ : Verify a e C Λ₂ i m₂) (hP : (e i).Coprime (prodExcept e i))
    (hm : Int.gcd (e i) (m₁ - m₂) = 1) :
    extractRoot a e i m₁ m₂ Λ₁ Λ₂ ^ e i = a := by
  rw [Verify, gen] at h₁ h₂
  have hX : a ^ bindExponent e i m₁ m₂ * (a ^ prodExcept e i) ^ m₁ =
      (a ^ prodExcept e i) ^ m₂ := by
    rw [bindExponent, ← zpow_natCast a, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  have hq : (Λ₁ / Λ₂) ^ (e i : ℤ) = a ^ bindExponent e i m₁ m₂ := by
    rw [div_zpow, zpow_natCast, zpow_natCast, div_eq_iff_eq_mul]
    apply mul_right_cancel (b := (a ^ prodExcept e i) ^ m₁)
    rw [h₁, mul_right_comm, hX, mul_comm, h₂]
  have hcop : IsCoprime (e i : ℤ) (bindExponent e i m₁ m₂) := by
    rw [bindExponent]
    refine IsCoprime.mul_right (Nat.isCoprime_iff_coprime.mpr hP) ?_
    rw [← neg_sub, IsCoprime.neg_right_iff, Int.isCoprime_iff_gcd_eq_one]
    exact hm
  have hbez := Int.gcd_eq_gcd_ab (e i : ℤ) (bindExponent e i m₁ m₂)
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at hbez
  rw [extractRoot]
  generalize bindExponent e i m₁ m₂ = d at hq hbez ⊢
  have key : ((Λ₁ / Λ₂) ^ Int.gcdB (e i) d) ^ (e i : ℤ) = a ^ (d * Int.gcdB (e i) d) := by
    rw [← zpow_mul, mul_comm, zpow_mul, hq, ← zpow_mul]
  rw [← zpow_natCast, mul_zpow, key, ← zpow_mul, mul_comm (Int.gcdA _ _), ← zpow_add, ← hbez,
    zpow_one]

/-- **Position binding for prime exponents**: for pairwise coprime exponents with `e i` prime,
two openings of the same commitment at position `i` to distinct messages in `[0, e i)` yield an
`e i`-th root of `a`. -/
theorem extractRoot_pow_of_prime (he : Pairwise fun j k => (e j).Coprime (e k)) {C Λ₁ Λ₂ : G}
    {i : Fin q} (hp : (e i).Prime) {m₁ m₂ : ℤ} (h₁ : Verify a e C Λ₁ i m₁)
    (h₂ : Verify a e C Λ₂ i m₂) (hne : m₁ ≠ m₂) (hm₁ : 0 ≤ m₁) (hm₁' : m₁ < e i) (hm₂ : 0 ≤ m₂)
    (hm₂' : m₂ < e i) :
    extractRoot a e i m₁ m₂ Λ₁ Λ₂ ^ e i = a := by
  refine extractRoot_pow a e h₁ h₂ ?_ ?_
  · exact Nat.coprime_prod_right_iff.mpr fun j hj => he (Finset.ne_of_mem_erase hj).symm
  · have hlt : (m₁ - m₂).natAbs < e i := by omega
    have hpos : (m₁ - m₂).natAbs ≠ 0 := by omega
    change (e i).gcd (m₁ - m₂).natAbs = 1
    exact (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpos) hlt)

/-! ### Homomorphism -/

/-- Commitments are additively homomorphic in the vector. -/
theorem commit_add (m₁ m₂ : Fin q → ℤ) :
    commit a e (m₁ + m₂) = commit a e m₁ * commit a e m₂ := by
  rw [commit, commit, commit, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add]

/-- Openings are additively homomorphic in the vector. -/
theorem openAt_add (m₁ m₂ : Fin q → ℤ) (i : Fin q) :
    openAt a e (m₁ + m₂) i = openAt a e m₁ i * openAt a e m₂ i := by
  rw [openAt, openAt, openAt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add]

end Cslib.Crypto.Protocols.CatalanoFioreVC
