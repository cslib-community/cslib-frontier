/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.RealizationArith
public import CslibFrontier.Computability.SetCircuit.Hardness.RealizationAddr
public import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp

/-!
# The realization lemma

For a Fractran program `F` in which `3` divides no numerator or denominator, every `e` in the
first-return set of `F` has an accepting witness `N = 2 ^ z + 2 * dpow u` with
`2 ^ (e + 1) ∥ u - T` and `z ≡ 2 ^ u + 1 + λ (mod 2 ^ 2 ^ (e + 1) + 1)`
([Anonymous][Anonymous2026SetCircuits], Lemma 7.6).

## Proof

Let `n_0 = 2 ^ e, …, n_H` be a run to a power of two, `γ_j = 3 Q ^ (H - j) n_j` and `μ = γ_0`.
We take distinct primes `q_j ≡ -1 (mod K)` larger than all `γ_i`, `L` and `T`, and a prime
`p ≡ 1 (mod K 2 ^ (e + 2))` with `q_j ∣ γ_j p + L`, larger than the cofactor `X` below.
Put `u = T + 10 μ p`, `A = (2 ^ p - 1) X` and `z = 2 ^ u + 1 - A`, so that
`N = 2 ^ z (2 ^ A + 1)`.

The source chooses `A` by a counting argument. We instead take the explicit
`X = ∏_j (2 ^ q_j - 1) * g * ℓ`, where `g = gcd(λ, d)` for `d = 2 ^ 2 ^ (e + 1) + 1` and `ℓ` is a
Dirichlet prime `3 mod 8` that fixes `A` modulo `3` and `d`. Every prime factor of `g` and `ℓ` has
an even order of `2`, so they are coprime to every `2 ^ r - 1` with `r` odd. Hence, for odd
`r ≥ 2`, `2 ^ r - 1 ∣ A` exactly when `r ∈ {p, q_0, …, q_H}`, without the bound `r ≤ m + max 𝓑`
of the source, and `2 ^ (2 ^ r - 1) + 1 ∣ N` exactly when `2 ^ r - 1 ∣ A`. Since `p ≡ 1` modulo
`2 ^ (e + 2)`, `2 ^ p - 1 ≡ 1 (mod d)`, so the congruence of `A` modulo `d` is set before `p` is
chosen; this gives the bound `A < 2 ^ (u - 1)` directly.

The marked addresses up to `m = μ p` are then the `γ_j p`, and the rules (M1) and (M2) follow as
in the source. Only the start and the end of the run need to be clean, so the run need not stop at
its first power of two.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.exists_acceptingWitness`: the realization lemma.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Addr

open Cslib.Machines Cslib.SetCircuit.Hardness.Realization

variable {F : Fractran}

/-! ### Parameters of `F` -/

private theorem f_ne_zero {i : ℕ} (hi : i < F.fractions.length) : f F i ≠ 0 := by
  rw [f, fr_of_lt _ hi]
  exact Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (F.pos _ (List.getElem_mem hi)).ne')

private theorem Q_odd : Odd (Q F) := by unfold Q; exact Odd.pow (by decide)

private theorem K_eq : K F = 30 * (Q F * ((List.range F.fractions.length).map
    fun i => f F i * g F i).prod) := by rw [K, mul_assoc]

private theorem dvd_K_of_mem_S' {l : ℕ} (hl : l ∈ S F) : l ∣ K F := by
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact (by norm_num : 2 ∣ 30).trans (thirty_dvd_K F)
  obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.1 hl
  have hmem : f F i * g F i ∈ (List.range F.fractions.length).map fun i => f F i * g F i :=
    List.mem_map.2 ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), rfl⟩
  have hprod := List.dvd_prod hmem
  rw [K]
  refine Dvd.dvd.mul_left ?_ _
  rcases Finset.mem_union.1 hi' with h | h
  · exact (Nat.dvd_of_mem_primeFactors h).trans ((dvd_mul_right _ _).trans hprod)
  · exact (Nat.dvd_of_mem_primeFactors h).trans ((dvd_mul_left _ _).trans hprod)

private theorem T_even : Even (T F) := ⟨100 + 5 * maxShift F, by rw [T]; ring⟩

/-! ### Choosing primes -/

/-- Primes in progressions with prescribed residues modulo `K'` and pairwise distinct primes. -/
private theorem exists_prime_crt {H K' : ℕ} (hK' : 0 < K') (q c : ℕ → ℕ)
    (hq : ∀ j ≤ H, (q j).Prime) (hinj : ∀ i ≤ H, ∀ j ≤ H, q i = q j → i = j)
    (hqK : ∀ j ≤ H, (q j).Coprime K') (hc : ∀ j ≤ H, ¬q j ∣ c j) (b : ℕ) :
    ∃ p > b, p.Prime ∧ p ≡ 1 [MOD K'] ∧ ∀ j ≤ H, p ≡ c j [MOD q j] := by
  set t := Finset.range (H + 1)
  have hmem : ∀ {j}, j ∈ t ↔ j ≤ H := by simp [t]
  have hs : ∀ j ∈ t, q j ≠ 0 := fun j hj => (hq j (hmem.1 hj)).ne_zero
  have pp : Set.Pairwise t (Function.onFun Nat.Coprime q) := fun i hi j hj hij =>
    (Nat.coprime_primes (hq i (hmem.1 hi)) (hq j (hmem.1 hj))).2
      fun h => hij (hinj i (hmem.1 hi) j (hmem.1 hj) h)
  obtain ⟨k₁, hk₁⟩ := Nat.chineseRemainderOfFinset c q t hs pp
  have co : K'.Coprime (∏ j ∈ t, q j) :=
    Nat.Coprime.prod_right fun j hj => (hqK j (hmem.1 hj)).symm
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co 1 k₁
  have hkq : ∀ j ≤ H, k ≡ c j [MOD q j] := fun j hj =>
    (hk2.of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans (hk₁ j (hmem.2 hj))
  have hcop : k.Coprime (K' * ∏ j ∈ t, q j) := by
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun j hj => ?_)
    · rw [Nat.Coprime, hk1.gcd_eq]; exact Nat.gcd_one_left _
    · rw [Nat.Coprime, (hkq j (hmem.1 hj)).gcd_eq, Nat.gcd_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (hq j (hmem.1 hj))).2 (hc j (hmem.1 hj))
  obtain ⟨p, hpb, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_modEq b
    (Nat.mul_ne_zero hK'.ne' (Finset.prod_ne_zero_iff.2 hs)) hcop
  refine ⟨p, hpb, hp, (hpk.of_mul_right _).trans hk1, fun j hj => ?_⟩
  exact ((hpk.of_mul_left _).of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans
    ((hk2.of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans (hk₁ j (hmem.2 hj)))

/-- A strictly increasing sequence of primes `≡ -1 (mod K)` above a bound. -/
private theorem exists_prime_seq {K : ℕ} (hK : 1 < K) (b : ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ j, (q j).Prime ∧ b < q j ∧ q j % K = K - 1 := by
  have hc : (K - 1).Coprime K := by
    have h := (Nat.coprime_self_add_right (m := K - 1) (n := 1)).2 (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hK.le] at h
  have : ∀ m, ∃ q > m, q.Prime ∧ q ≡ K - 1 [MOD K] := fun m =>
    Nat.forall_exists_prime_gt_and_modEq m (by omega) hc
  choose next hgt hpr hmod using this
  let q : ℕ → ℕ := fun j => Nat.rec (next b) (fun _ prev => next prev) j
  have hstep : ∀ j, q (j + 1) = next (q j) := fun _ => rfl
  have hspec : ∀ j, (q j).Prime ∧ b < q j ∧ q j % K = K - 1 := by
    intro j
    have hmod' : ∀ m, next m % K = K - 1 := fun m => by
      rw [hmod m, Nat.mod_eq_of_lt (by omega)]
    induction j with
    | zero => exact ⟨hpr b, hgt b, hmod' b⟩
    | succ j ih => rw [hstep]; exact ⟨hpr _, lt_trans ih.2.1 (hgt _), hmod' _⟩
  exact ⟨q, strictMono_nat_of_lt_succ fun j => by rw [hstep]; exact hgt _, hspec⟩

/-- A residue `c` with `q ∣ γ c + L` and `q ∤ c`. -/
private theorem exists_residue {q γ L : ℕ} (hq : q.Prime) (hγ : ¬q ∣ γ) (hL : ¬q ∣ L) :
    ∃ c, q ∣ γ * c + L ∧ ¬q ∣ c := by
  have := Fact.mk hq
  have hγ0 : (γ : ZMod q) ≠ 0 := fun h => hγ ((ZMod.natCast_eq_zero_iff _ _).1 h)
  refine ⟨(-(L : ZMod q) * (γ : ZMod q)⁻¹).val, ?_, fun h => hL ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  · have h' := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [ZMod.natCast_zmod_val] at h'
    rcases mul_eq_zero.1 h' with h' | h'
    · exact (ZMod.natCast_eq_zero_iff _ _).1 (neg_eq_zero.1 h')
    · exact absurd (inv_eq_zero.1 h') hγ0

/-- The cofactor `g ℓ`: `g ∣ d`, `ℓ` a prime `3 mod 8`, `g ℓ ≡ 2 (mod 3)` and
`d ∣ P g ℓ + λ`. -/
private theorem exists_cofactor {d lam P : ℕ} (hd : Nat.Coprime 24 d) (hP : P.Coprime d) :
    ∃ g l, g ∣ d ∧ l.Prime ∧ l % 8 = 3 ∧ g * l % 3 = 2 ∧ d ∣ P * (g * l) + lam := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hd
  set g := Nat.gcd lam d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hd0
  set d' := d / g
  set lam' := lam / g
  have hdd' : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hll' : lam = g * lam' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hd'0 : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_right _ _)) hg0
  have hcop : lam'.Coprime d' := Nat.coprime_div_gcd_div_gcd hg0
  have hP' : P.Coprime d' := hP.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  -- a residue `c` with `d' ∣ P c + λ'`
  obtain ⟨c, hc, hcc⟩ : ∃ c, d' ∣ P * c + lam' ∧ c.Coprime d' := by
    have := NeZero.of_pos hd'0
    let v := ZMod.unitOfCoprime P hP'
    have hc : d' ∣ P * (-(lam' : ZMod d') * (v⁻¹ : (ZMod d')ˣ)).val + lam' := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hv : (P : ZMod d') * ((v⁻¹ : (ZMod d')ˣ) : ZMod d') = 1 := by
        rw [← ZMod.coe_unitOfCoprime P hP', Units.mul_inv]
      linear_combination (-(lam' : ZMod d')) * hv
    refine ⟨_, hc, ?_⟩
    rw [Nat.Coprime, ← Nat.dvd_one, ← hcop]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P)).1
      ((Nat.gcd_dvd_right _ _).trans hc)
  have h3g : g % 3 ≠ 0 := fun h => by
    have h3d : 3 ∣ d := (Nat.dvd_of_mod_eq_zero h).trans (Nat.gcd_dvd_right _ _)
    have := Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 24) hd
    rw [Nat.Coprime, Nat.gcd_eq_left h3d] at this
    omega
  set r := if g % 3 = 1 then 11 else 19 with hr
  have hr24 : r.Coprime 24 := by rw [hr]; split_ifs <;> decide
  have co : Nat.Coprime 24 d' := hd.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co r c
  have hkc : k.Coprime (24 * d') := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hk1.gcd_eq]; exact hr24
    · rw [Nat.Coprime, hk2.gcd_eq]; exact hcc
  obtain ⟨l, -, hl, hlk⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega) hkc
  have hl24 : l % 24 = r := by
    have := (hlk.of_mul_right _).trans hk1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show r < 24 by rw [hr]; split_ifs <;> norm_num)] at this
    exact this
  refine ⟨g, l, Nat.gcd_dvd_right _ _, hl, ?_, ?_, ?_⟩
  · rw [hr] at hl24; split_ifs at hl24 <;> omega
  · rw [Nat.mul_mod]
    rw [hr] at hl24
    split_ifs at hl24 with h
    · rw [h, show l % 3 = 2 by omega]
    · rw [show g % 3 = 2 by omega, show l % 3 = 1 by omega]
  · have hdl : d' ∣ P * l + lam' := by
      have := ((hlk.of_mul_left _).trans hk2).mul_left P |>.add_right lam'
      exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 hc)))
    rw [hdd', hll', show P * (g * l) + g * lam' = g * (P * l + lam') by ring]
    exact Nat.mul_dvd_mul_left g hdl

/-! ### Small arithmetic facts -/

private theorem two_pow_sub_one_mod_six {s : ℕ} (hs : Odd s) : (2 ^ s - 1) % 6 = 1 := by
  obtain ⟨k, rfl⟩ := hs
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [this]
  omega

private theorem two_pow_mod_six {u : ℕ} (hu : Even u) (hu2 : 2 ≤ u) : 2 ^ u % 6 = 4 := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 2 ^ (j + 1 + (j + 1)) = 4 * 4 ^ j := by
    rw [← two_mul, pow_mul]; norm_num; ring
  rw [this]
  omega

private theorem fermat_mod {e : ℕ} : (2 ^ 2 ^ (e + 1) + 1) % 2 = 1 ∧
    (2 ^ 2 ^ (e + 1) + 1) % 3 = 2 := by
  have h : 2 ^ 2 ^ (e + 1) = 4 ^ 2 ^ e := by rw [pow_succ', pow_mul]; norm_num
  have h3 : 4 ^ 2 ^ e % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 4 ^ 2 ^ e % 2 = 0 := by
    rw [Nat.pow_mod]; norm_num
  rw [h]
  omega

/-! ### Accepting witnesses from the chosen data -/

/-- The address `γ_j = 3 Q ^ (H - j) n_j`. -/
private def gam (F : Fractran) (H : ℕ) (n : ℕ → ℕ) (j : ℕ) : ℕ := 3 * Q F ^ (H - j) * n j

private theorem gam_mul_eq (H j : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    gam F H n j * p = 3 ^ (1 + L F * (H - j)) * n j * p := by
  simp only [gam, Q, ← pow_mul]; ring

private theorem coprime_of_mod_eq {r K : ℕ} (hK : 1 < K) (h : r % K = 1 ∨ r % K = K - 1) :
    r.Coprime K := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h
  · rw [h, Nat.gcd_one_left]
  · rw [h]
    have h' := (Nat.coprime_self_add_right (m := K - 1) (n := 1)).2 (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hK.le] at h'

/-- An accepting witness from the chosen run, primes and exponent. -/
private theorem isAcceptingWitness_of_data (hF : ThreeFree F) {H e : ℕ} (hH : 1 ≤ H)
    {n : ℕ → ℕ} (h0 : n 0 = 2 ^ e) (hk : ∃ k, n H = 2 ^ k)
    (hs : ∀ j < H, F.step (n j) = some (n (j + 1)))
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S F) (hpK : p % K F = 1) (hpT : T F + 5 < p)
    {q : ℕ → ℕ} (hq : ∀ j ≤ H, (q j).Prime ∧ q j % K F = K F - 1 ∧ T F + 5 < q j)
    (hγq : ∀ i ≤ H, ∀ j ≤ H, gam F H n i < q j)
    (hqd : ∀ j ≤ H, q j ∣ gam F H n j * p + L F) (hqp : ∀ j ≤ H, ¬q j ∣ p)
    {A z u : ℕ} (hAo : Odd A)
    (hA : ∀ r, Odd r → 2 ≤ r → (2 ^ r - 1 ∣ A ↔ r = p ∨ ∃ j ≤ H, r = q j))
    (hu : u = T F + 10 * (gam F H n 0 * p)) (hzA : z + A = 2 ^ u + 1)
    (hz : 2 ^ (u - 1) ≤ z) (h6 : 6 ∣ z) :
    IsAcceptingWitness F (2 ^ z + 2 * dpow u) := by
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  obtain ⟨K2, hK2⟩ : 2 ∣ K F := (by norm_num : 2 ∣ 30).trans (thirty_dvd_K F)
  have hrun := run_spec h0 hs
  set N := 2 ^ z + 2 * dpow u with hN
  have hNA : N = 2 ^ z * (2 ^ A + 1) := by
    have : 2 * dpow u = 2 ^ z * 2 ^ A := by rw [dpow, ← pow_succ', ← pow_add, hzA]
    rw [hN, this]; ring
  -- divisibility of `N` by `2 ^ R_r + 1`
  have hD : ∀ r, 1 ≤ r → (2 ^ (2 ^ r - 1) + 1 ∣ N ↔ 2 ^ r - 1 ∣ A) := by
    intro r hr
    have hR : 1 ≤ 2 ^ r - 1 := by
      have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
      omega
    have hcop : (2 ^ (2 ^ r - 1) + 1).Coprime (2 ^ z) := by
      refine Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ?_)
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h => ?_
      have : 2 ∣ 2 ^ (2 ^ r - 1) := dvd_pow_self 2 (by omega)
      omega
    rw [hNA, hcop.dvd_mul_left]
    exact two_pow_add_one_dvd_iff hR hAo
  have hodd : ∀ r, r % K F = 1 ∨ r % K F = K F - 1 → Odd r := by
    intro r hr
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd r ⟨K2, hK2⟩]
    omega
  have hTt : ∀ m, Test F true N m ↔ p ∣ m := by
    intro m
    simp only [Test, Rset, Set.mem_ofPred_eq, ↓reduceIte]
    constructor
    · rintro ⟨r, ⟨hrT, hrK⟩, hrm, hrN⟩
      rcases (hA r (hodd r (Or.inl hrK)) (by omega)).1 ((hD r (by omega)).1 hrN) with
        rfl | ⟨j, hj, rfl⟩
      · exact hrm
      · have := (hq j hj).2.1; omega
    · intro hpm
      exact ⟨p, ⟨hpT, hpK⟩, hpm, (hD p hp.one_lt.le).2
        ((hA p (hodd p (Or.inl hpK)) hp.two_le).2 (Or.inl rfl))⟩
  have hTf : ∀ m, Test F false N m ↔ ∃ j ≤ H, q j ∣ m := by
    intro m
    simp only [Test, Rset, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨r, ⟨hrT, hrK⟩, hrm, hrN⟩
      rcases (hA r (hodd r (Or.inr hrK)) (by omega)).1 ((hD r (by omega)).1 hrN) with
        rfl | ⟨j, hj, rfl⟩
      · omega
      · exact ⟨j, hj, hrm⟩
    · rintro ⟨j, hj, hqm⟩
      obtain ⟨hqj, hqK, hqT⟩ := hq j hj
      exact ⟨q j, ⟨hqT, hqK⟩, hqm, (hD _ hqj.one_lt.le).2
        ((hA _ (hodd _ (Or.inr hqK)) hqj.two_le).2 (Or.inr ⟨j, hj, rfl⟩))⟩
  -- the addresses `γ_j p`
  have hγpos : ∀ j ≤ H, 0 < gam F H n j := fun j hj =>
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Q_pos F) _)) (Nat.pos_of_ne_zero (hrun j hj).1)
  have hconfig : ∀ j ≤ H, config F (gam F H n j * p) = n j := fun j hj => by
    rw [gam_mul_eq]
    exact config_three_pow_mul_mul hF (hrun j hj).1 (hrun j hj).2 hp hpS
  have hsucc : ∀ j < H, succ F (gam F H n j * p) = some (gam F H n (j + 1) * p) := by
    intro j hj
    have heq : gam F H n j * p = Q F * (3 * Q F ^ (H - (j + 1)) * p) * n j := by
      rw [gam, show H - j = H - (j + 1) + 1 by omega, pow_succ]; ring
    have hw : ∀ r ∈ F.fractions, r.den.Coprime (3 * Q F ^ (H - (j + 1)) * p) := by
      intro r hr
      have h3 : r.den.Coprime 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (hF r hr).2).symm
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right h3
        (Nat.Coprime.pow_right _ (Nat.Coprime.pow_right _ h3))) ?_
      exact ((Nat.Prime.coprime_iff_not_dvd hp).2
        fun h => hpS (mem_S_of_dvd hr hp (Or.inr h))).symm
    rw [heq, succ_mul_of_step hF (hs j hj)
      (dvd_mul_of_dvd_left (dvd_mul_right 3 _) p) hw, gam]
    congr 1; ring
  have hclean0 : Clean F (gam F H n 0 * p) := ⟨e, by rw [hconfig 0 (Nat.zero_le _), h0]⟩
  have hcleanH : Clean F (gam F H n H * p) := by
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hconfig H le_rfl, hk]⟩
  have hmarked_of : ∀ j ≤ H, Marked F N (gam F H n j * p) := fun j hj =>
    ⟨⟨Nat.mul_pos (hγpos j hj) hp.pos,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) p⟩,
      (hTt _).2 (dvd_mul_left p _), (hTf _).2 ⟨j, hj, hqd j hj⟩⟩
  have hmarked : ∀ v, v ≤ gam F H n 0 * p → Marked F N v → ∃ j ≤ H, v = gam F H n j * p := by
    rintro v hv ⟨-, hT1, hT2⟩
    obtain ⟨w, rfl⟩ := (hTt v).1 hT1
    obtain ⟨j, hj, hqj⟩ := (hTf _).1 hT2
    have hv' : p * w ≤ p * gam F H n 0 := by rw [mul_comm p (gam F H n 0)]; exact hv
    have hw : w ≤ gam F H n 0 := Nat.le_of_mul_le_mul_left hv' hp.pos
    refine ⟨j, hj, ?_⟩
    have h1 : p * w + L F ≡ gam F H n j * p + L F [MOD q j] :=
      (Nat.modEq_zero_iff_dvd.2 hqj).trans (Nat.modEq_zero_iff_dvd.2 (hqd j hj)).symm
    have h2 : w * p ≡ gam F H n j * p [MOD q j] := by
      rw [mul_comm w]; exact Nat.ModEq.add_right_cancel' _ h1
    have h3 := Nat.ModEq.cancel_right_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd (hq j hj).1).2 (hqp j hj)) h2
    rw [h3.eq_of_lt_of_lt (lt_of_le_of_lt hw (hγq 0 (Nat.zero_le _) j hj)) (hγq j hj j hj),
      mul_comm]
  -- the rules
  set m := gam F H n 0 * p with hm
  have hm0 : 0 < m := Nat.mul_pos (hγpos 0 (Nat.zero_le _)) hp.pos
  have h3m : 3 ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) p
  have hA1 : 1 ≤ A := hAo.pos
  refine ⟨⟨z, u, h6, by omega, by obtain ⟨c, hc⟩ := h3m; omega, rfl⟩, fun t y hsplit => ?_⟩
  obtain ⟨hNt, hy, hTt', ht30⟩ := hsplit
  have hu1 : 1 ≤ u := by omega
  have htu : t ≤ u := by
    have hzu : 2 ^ z ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2u : 2 ^ u + 2 ≤ 2 ^ (u + 1) := by
      have : 2 ≤ 2 ^ u := Nat.le_self_pow (by omega) 2
      rw [pow_succ]; omega
    have h4 : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) h2u
    have h4' : 2 ^ (2 ^ u + 2) = 4 * 2 ^ 2 ^ u := by rw [pow_add]; ring
    have h1 : dpow t < dpow (u + 1) := by rw [dpow, dpow] at *; omega
    rw [dpow, dpow] at h1
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  have hvle : (t - T F) / 10 ≤ m := by omega
  constructor
  · intro hall
    rcases lt_or_eq_of_le htu with hlt | rfl
    · exfalso
      have hz' : 2 ^ t + 2 ≤ z := by
        have h1 : 2 ^ (t + 1) ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
        rw [pow_succ] at h1; omega
      obtain ⟨r, hr, hrd, hr2, hr4⟩ := exists_prime_dvd_split hlt hz'
      have hy' : y = 2 ^ z + 2 * dpow u - dpow t := by omega
      have := hall r hr (hy' ▸ hrd) hr2
      omega
    · have hv : (t - T F) / 10 = m := by omega
      rw [hv]
      exact ⟨hclean0, hmarked_of 0 (Nat.zero_le _), gam F H n 1 * p,
        by simpa using hsucc 0 (by omega), hmarked_of 1 hH⟩
  · intro hmk hnc
    obtain ⟨j, hj, hvj⟩ := hmarked _ hvle hmk
    rw [hvj] at hnc ⊢
    have hjH : j < H := lt_of_le_of_ne hj (by rintro rfl; exact hnc hcleanH)
    exact ⟨_, hsucc j hjH, hmarked_of (j + 1) hjH⟩

/-! ### The realization lemma -/

/-- **Realization** ([Anonymous][Anonymous2026SetCircuits], Lemma 7.6). If `3` divides no
numerator or denominator of `F`, then every `e` in the first-return set of `F` and every `λ`
admit an accepting witness `2 ^ z + 2 * dpow u` with `2 ^ (e + 1) ∥ u - T` and
`z ≡ 2 ^ u + 1 + λ (mod 2 ^ 2 ^ (e + 1) + 1)`. -/
theorem exists_acceptingWitness {F : Fractran} (hF : ThreeFree F) {e : ℕ}
    (he : e ∈ F.firstReturnSet) (lam : ℕ) :
    ∃ z u, IsAcceptingWitness F (2 ^ z + 2 * dpow u) ∧
      (2 ^ (e + 1) ∣ u - T F ∧ ¬2 ^ (e + 2) ∣ u - T F) ∧
      z ≡ 2 ^ u + 1 + lam [MOD 2 ^ 2 ^ (e + 1) + 1] := by
  obtain ⟨H, hH, n, h0, hk, hs⟩ := exists_run he
  have hrun := run_spec h0 hs
  have hγpos : ∀ j ≤ H, 0 < gam F H n j := fun j hj =>
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Q_pos F) _)) (Nat.pos_of_ne_zero (hrun j hj).1)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = ∑ i ∈ Finset.range (H + 1), gam F H n i := ⟨_, rfl⟩
  have hγΓ : ∀ i ≤ H, gam F H n i ≤ Γ := fun i hi => hΓ ▸
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hT := T_even (F := F)
  have hT200 : 200 ≤ T F := by rw [T]; omega
  -- the primes `q_j`
  obtain ⟨q, hqmono, hqspec⟩ := exists_prime_seq (K := K F) (by omega) (Γ + L F + T F + 5)
  have hqodd : ∀ j, Odd (q j) := fun j =>
    (hqspec j).1.odd_of_ne_two (by have := (hqspec j).2.1; omega)
  have hqγ : ∀ i ≤ H, ∀ j, gam F H n i < q j := fun i hi j => by
    have := hγΓ i hi; have := (hqspec j).2.1; omega
  have hres : ∀ j, ∃ c, j ≤ H → q j ∣ gam F H n j * c + L F ∧ ¬q j ∣ c := by
    intro j
    by_cases hj : j ≤ H
    · obtain ⟨c, h1, h2⟩ := exists_residue (hqspec j).1
        (fun h => absurd (Nat.le_of_dvd (hγpos j hj) h) (by have := hqγ j hj j; omega))
        (fun h => absurd (Nat.le_of_dvd (L_pos F) h) (by have := (hqspec j).2.1; omega))
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using hres
  -- the cofactor `g ℓ`
  obtain ⟨hd2, hd3⟩ := fermat_mod (e := e)
  set d := 2 ^ 2 ^ (e + 1) + 1 with hd
  have hd24 : Nat.Coprime 24 d := by
    have h2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have h3 : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left 3 h2, h3⟩
  obtain ⟨Qs, hQsdef⟩ : ∃ Qs, Qs = (Finset.range (H + 1)).image q := ⟨_, rfl⟩
  have hQs : ∀ s, s ∈ Qs ↔ ∃ j ≤ H, s = q j := by
    intro s
    rw [hQsdef, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩
  obtain ⟨Pq, hPq⟩ : ∃ Pq, Pq = ∏ s ∈ Qs, (2 ^ s - 1) := ⟨_, rfl⟩
  have hPd : Pq.Coprime d := hPq ▸ Nat.Coprime.prod_left fun s hs => by
    obtain ⟨j, -, rfl⟩ := (hQs s).1 hs
    exact (coprime_fermat (hqodd j)).symm
  obtain ⟨g, l, hgd, hl, hl8, hgl3, hdX⟩ := exists_cofactor (lam := lam) hd24 hPd
  obtain ⟨X, hX⟩ : ∃ X, X = Pq * (g * l) := ⟨_, rfl⟩
  -- the prime `p`
  have hK' : 0 < K F * 2 ^ (e + 2) := Nat.mul_pos (K_pos F) (by positivity)
  obtain ⟨p, hpb, hp, hp1, hpc⟩ := exists_prime_crt (H := H) hK' q c (fun j _ => (hqspec j).1)
    (fun i _ j _ h => hqmono.injective h)
    (fun j _ => Nat.Coprime.mul_right (coprime_of_mod_eq (by omega) (Or.inr (hqspec j).2.2))
      (Nat.Coprime.pow_right _ (by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact (hqodd j).not_two_dvd_nat)))
    (fun j hj => (hc j hj).2) (X + T F + 5)
  have hpK : p % K F = 1 := by
    have := hp1.of_mul_right (2 ^ (e + 2))
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < K F)] at this
  have hp2 : 2 ^ (e + 2) ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 (hp1.of_mul_left _).symm
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpS : p ∉ S F := fun h => by
    have := (coprime_of_mod_eq (by omega) (Or.inl hpK)).eq_one_of_dvd (dvd_K_of_mem_S' h)
    exact hp.one_lt.ne' this
  have hqp : ∀ j ≤ H, ¬q j ∣ p := fun j _ h => by
    have := ((Nat.prime_dvd_prime_iff_eq (hqspec j).1 hp).1 h) ▸ (hqspec j).2.2
    omega
  have hqd : ∀ j ≤ H, q j ∣ gam F H n j * p + L F := fun j hj =>
    Nat.modEq_zero_iff_dvd.1 ((((hpc j hj).mul_left (gam F H n j)).add_right (L F)).trans
      (Nat.modEq_zero_iff_dvd.2 (hc j hj).1))
  -- the exponent `A`
  obtain ⟨A, hAdef⟩ : ∃ A, A = (2 ^ p - 1) * X := ⟨_, rfl⟩
  have hpQs : p ∉ Qs := fun h => by
    obtain ⟨j, -, hj⟩ := (hQs p).1 h
    have := (hqspec j).2.2
    rw [← hj] at this
    omega
  have hA : ∀ r, Odd r → 2 ≤ r → (2 ^ r - 1 ∣ A ↔ r = p ∨ ∃ j ≤ H, r = q j) := by
    intro r hr hr2
    have hAeq : A = (∏ s ∈ insert p Qs, (2 ^ s - 1)) * (g * l) := by
      rw [Finset.prod_insert hpQs, hAdef, hX, hPq]; ring
    rw [← hQs, ← Finset.mem_insert, hAeq]
    constructor
    · intro h
      have hcop : (2 ^ r - 1).Coprime (g * l) :=
        Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left hgd (coprime_fermat hr)).symm
          ((Nat.Prime.coprime_iff_not_dvd hl).2 (not_dvd_of_mod_eight hl hl8 hr)).symm
      refine mem_of_dvd_prod (fun s hs => ?_) hr2 (hcop.dvd_of_dvd_mul_right h)
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨hp, by omega⟩
      · obtain ⟨j, -, rfl⟩ := (hQs s).1 hs
        exact ⟨(hqspec j).1, by have := (hqspec j).2.1; omega⟩
    · intro h
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ h) _
  have hP6 : Pq % 6 = 1 := by
    rw [hPq, Finset.prod_nat_mod, Finset.prod_congr rfl (g := fun _ => 1) fun s hs => by
      obtain ⟨j, -, rfl⟩ := (hQs s).1 hs
      exact two_pow_sub_one_mod_six (hqodd j)]
    simp
  have hgl6 : g * l % 6 = 5 := by
    have hg2 : g % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hd2) hgd)
    have : g * l % 2 = 1 := by rw [Nat.mul_mod, hg2, show l % 2 = 1 by omega]
    omega
  have hA6 : A % 6 = 5 := by
    rw [hAdef, hX, Nat.mul_mod, Nat.mul_mod Pq, two_pow_sub_one_mod_six hpodd, hP6, hgl6]
  have hAo : Odd A := Nat.odd_iff.2 (by omega)
  -- the numbers `u` and `z`
  obtain ⟨u, hu⟩ : ∃ u, u = T F + 10 * (gam F H n 0 * p) := ⟨_, rfl⟩
  have hpm : p ≤ gam F H n 0 * p := Nat.le_mul_of_pos_left _ (hγpos 0 (Nat.zero_le _))
  have hXp : X < p := by omega
  have hAlt : A < 2 ^ (u - 1) := by
    rw [hAdef]
    calc (2 ^ p - 1) * X ≤ 2 ^ p * X := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < 2 ^ p * 2 ^ p :=
        Nat.mul_lt_mul_of_pos_left (lt_trans hXp Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (p + p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2u : 2 ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ u + 1 - A := ⟨_, rfl⟩
  have hzA : z + A = 2 ^ u + 1 := by omega
  have hu6 : 2 ^ u % 6 = 4 :=
    two_pow_mod_six (hu ▸ hT.add ⟨5 * (gam F H n 0 * p), by ring⟩) (by omega)
  have hW := isAcceptingWitness_of_data hF hH h0 hk hs hp hpS hpK (by omega)
    (fun j _ => ⟨(hqspec j).1, (hqspec j).2.2, by have := (hqspec j).2.1; omega⟩)
    (fun i hi j _ => hqγ i hi j) hqd hqp hAo hA hu hzA (by omega)
    (Nat.dvd_of_mod_eq_zero (by omega))
  -- the side conditions
  have hγ0 : gam F H n 0 = 3 * Q F ^ H * 2 ^ e := by simp [gam, h0]
  have hut : u - T F = 2 ^ (e + 1) * (15 * Q F ^ H * p) := by
    rw [show u - T F = 10 * (gam F H n 0 * p) by omega, hγ0, pow_succ]; ring
  refine ⟨z, u, hW, ⟨⟨_, hut⟩, ?_⟩, ?_⟩
  · rw [hut, pow_succ 2 (e + 1), Nat.mul_dvd_mul_iff_left (by positivity)]
    intro h2
    have : Odd (15 * Q F ^ H * p) := ((by decide : Odd 15).mul (Q_odd.pow)).mul hpodd
    exact (Nat.not_even_iff_odd.2 this) (even_iff_two_dvd.2 h2)
  · have hdA : d ∣ A + lam := by
      have h1 := fermat_dvd_two_pow_sub_two (e := e) hp.one_lt.le hp2
      have h22 : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne_zero 2
      have : A + lam = (2 ^ p - 2) * X + (Pq * (g * l) + lam) := by
        rw [hAdef, ← hX, show 2 ^ p - 1 = 2 ^ p - 2 + 1 by omega]; ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) hdX
    rw [← hzA]
    refine (Nat.modEq_iff_dvd' (by omega)).2 ?_
    rwa [show z + A + lam - z = A + lam by omega]

end Cslib.SetCircuit.Hardness.Addr
