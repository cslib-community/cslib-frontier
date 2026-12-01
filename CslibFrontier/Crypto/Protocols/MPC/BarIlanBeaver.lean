/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Bar-Ilan–Beaver Constant-Round Unbounded Fan-In Multiplication and Secure Inversion

This module formalizes the constant-round unbounded fan-in multiplication, prefix-product, and
secure field inversion primitives of Bar-Ilan and Beaver (STOC 1989), together with their
lifting to SPDZ `AuthShare` ([DamgardPastroSmartZakarias2012]) and an end-to-end `MPC.Basic`
perfect semi-honest inversion protocol:

1. **Secure Field Inversion (`invLocalShare`, `eval_map_mul_unit_eq_uniform`, `invOnline`):**
   given nonzero secret `x` and uniform nonzero mask `r ∈ Fˣ`, opening `u = x * r` leaks no
   information about `x` (`u` is uniform over `Fˣ`) while locally scaling additive shares or
   SPDZ authenticated shares of `r` by `u⁻¹` recovers shares of `x⁻¹` (`Valid.invOnline`).
2. **Unbounded Fan-In & Prefix Products (`blindedRatio`, `blindedRatiosUnits`, `prefixProd`,
   `prefixProd_blindedRatio_mul_inv`, `eval_map_blindedRatiosUnits_eq_uniform`,
   `prefixProdShare`):** given `k` inputs `a : Fin k → F` and invertible blinding pairs
   `r : Fin k → Fˣ`, opening `d_0 = r_0 * a_0` and `d_i = r_{i-1}⁻¹ * a_i * r_i` (`i ≥ 1`)
   recovers every prefix product `∏_{j ≤ i} a_j = (∏_{j ≤ i} d_j) * r_i⁻¹` in constant rounds.
   Whenever every `a_i ≠ 0`, the opened vector `d` is uniformly distributed on `(Fin k → Fˣ)`
   independently of `a`, and lifting to `SPDZ.AuthShare` preserves `Valid alpha`.
3. **Multi-Party Inversion Protocol (`InvOp`, `invHybridSpec`, `invWorld`, `invSchedule`,
   `invProtocol`, `invFunctionality`, `invSim`, `idealJoint_eq_realJoint_invProtocol`):**
   `m`-party protocol in the random-unit-mask + shared-multiplication hybrid model computing
   additive shares of `(∑ i, x_i)⁻¹` whenever `∑ i, x_i ≠ 0`, proved output-correct and
   perfectly semi-honest private against every proper static coalition `I ≠ Finset.univ`.
4. **Negative Degeneracy Facts:** zero inputs `a_i = 0` force `blindedRatio a r i = 0`
   (breaking nonzero transcript uniformity) and zero masks fail cancellation in inversion.

## References

* Judit Bar-Ilan and Donald Beaver, "Non-Cryptographic Fault-Tolerant Computing in a Constant
  Number of Rounds of Interaction", STOC 1989.
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ

/-! ### 1. Secure Field Inversion (Algebraic, Uniformity, and SPDZ Lifting) -/

/-- Local share scaling for Bar-Ilan–Beaver inversion: given opened nonzero product `u = x * r`
and party `i`'s share `r_i` of `r`, return `u⁻¹ * r_i`. -/
def invLocalShare {F : Type*} [DivisionRing F] (u r_i : F) : F :=
  u⁻¹ * r_i

theorem inv_mul_cancel_left_field {F : Type*} [Field F] {x r : F} (hx : x ≠ 0) (hr : r ≠ 0) :
    (x * r)⁻¹ * r = x⁻¹ := by
  field_simp [hx, hr]

/-- Additive-share correctness for Bar-Ilan–Beaver inversion: if `∑ i, r_i = (r : F)` with
`r : Fˣ` and `∑ i, x_i ≠ 0`, then `∑ i, invLocalShare ((∑ i, x_i) * r) (r_i) = (∑ i, x_i)⁻¹`. -/
theorem sum_invLocalShare_eq_inv {F : Type*} [Field F] {m : ℕ}
    (x rShares : Fin m → F) (r : Fˣ) (hx : ∑ i : Fin m, x i ≠ 0)
    (hr : ∑ i : Fin m, rShares i = (r : F)) :
    ∑ i : Fin m, invLocalShare ((∑ j : Fin m, x j) * (r : F)) (rShares i) =
      (∑ j : Fin m, x j)⁻¹ := by
  simp only [invLocalShare, ← Finset.mul_sum, hr]
  exact inv_mul_cancel_left_field hx r.ne_zero

/-- Transcript uniformity of `u = x * r` over `Fˣ`: multiplying a fixed nonzero `x : F` by a
uniformly random unit `r : Fˣ` yields the uniform distribution on `Fˣ` (independent of `x`). -/
theorem eval_map_mul_unit_eq_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) :
    (PMF.uniformOfFintype Fˣ).map (fun r : Fˣ => Units.mk0 x hx * r) =
      PMF.uniformOfFintype Fˣ :=
  PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (Units.mk0 x hx))

/-- Field-valued transcript distribution of `x * (r : F)` is identical to `Units.val` applied
to `PMF.uniformOfFintype Fˣ` (completely independent of `x ≠ 0`). -/
theorem eval_map_mul_unit_val_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) :
    (PMF.uniformOfFintype Fˣ).map (fun r : Fˣ => x * (r : F)) =
      (PMF.uniformOfFintype Fˣ).map Units.val := by
  have hcomp : (fun r : Fˣ => x * (r : F)) = Units.val ∘ fun r : Fˣ => Units.mk0 x hx * r := by
    ext r; rfl
  rw [hcomp, ← PMF.map_comp, eval_map_mul_unit_eq_uniform hx]

/-- Zero input degeneracy for inversion blinding: if `x = 0`, `x * (r : F) = 0` identically
(probability `1` on `0`, breaking nonzero uniformity). -/
theorem eval_map_zero_mul_unit_eq_pure {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (PMF.uniformOfFintype Fˣ).map (fun r : Fˣ => (0 : F) * (r : F)) = PMF.pure 0 := by
  simp only [zero_mul]
  exact PMF.map_const _ _

/-- SPDZ authenticated inversion step: given public opened product `u = x * r` and authenticated
random mask share `⟨r⟩`, output `u⁻¹ • ⟨r⟩` ([DamgardPastroSmartZakarias2012]). -/
def invOnline {p n : ℕ} (u : ZMod p) (sr : AuthShare p n) : AuthShare p n :=
  u⁻¹ • sr

/-- `invOnline` preserves the SPDZ global MAC invariant `Valid alpha`. -/
theorem Valid.invOnline {p n : ℕ} {alpha : ZMod p} (u : ZMod p) {sr : AuthShare p n}
    (hsr : sr.Valid alpha) : (invOnline u sr).Valid alpha :=
  AuthShare.Valid.smul u⁻¹ hsr

/-- Exact secret recovery for `invOnline` when `x ≠ 0` and `sr.secret = (r : ZMod p)` with
`r ≠ 0`. -/
theorem secret_invOnline_eq_inv {p n : ℕ} [Fact (Nat.Prime p)]
    {x r : ZMod p} (hx : x ≠ 0) (hr : r ≠ 0) {sr : AuthShare p n}
    (hsr : sr.secret = r) : (invOnline (x * r) sr).secret = x⁻¹ := by
  simp only [invOnline, AuthShare.secret_smul, hsr]
  exact inv_mul_cancel_left_field hx hr

/-- End-to-end authenticated SPDZ inversion using a Beaver triple `(sa, sb, sc)` to multiply
`sx` and `sr`: computes `su = mulOnline sa sb sc (sx.secret - sa.secret) (sr.secret - sb.secret)`
and scales `sr` by `su.secret⁻¹`, preserving `Valid alpha` and recovering `sx.secret⁻¹` whenever
`sx.secret ≠ 0`, `sr.secret ≠ 0`, and `sc.secret = sa.secret * sb.secret`. -/
def invViaTriple {p n : ℕ} (sx sr sa sb sc : AuthShare p n) : AuthShare p n :=
  let d := sx.secret - sa.secret
  let e := sr.secret - sb.secret
  let su := AuthShare.mulOnline sa sb sc d e
  invOnline su.secret sr

theorem Valid.invViaTriple {p n : ℕ} {alpha : ZMod p} {sx sr sa sb sc : AuthShare p n}
    (hsr : sr.Valid alpha) : (invViaTriple sx sr sa sb sc).Valid alpha :=
  Valid.invOnline _ hsr

theorem secret_invViaTriple_eq_inv {p n : ℕ} [Fact (Nat.Prime p)] [NeZero n]
    {sx sr sa sb sc : AuthShare p n}
    (hx : sx.secret ≠ 0) (hr : sr.secret ≠ 0) (hc : sc.secret = sa.secret * sb.secret) :
    (invViaTriple sx sr sa sb sc).secret = sx.secret⁻¹ := by
  dsimp only [invViaTriple]
  have hsu : (AuthShare.mulOnline sa sb sc (sx.secret - sa.secret)
      (sr.secret - sb.secret)).secret = sx.secret * sr.secret :=
    AuthShare.secret_mulOnline_eq_mul sx sr sa sb sc (sx.secret - sa.secret)
      (sr.secret - sb.secret) rfl rfl hc
  rw [hsu]
  exact secret_invOnline_eq_inv hx hr rfl

/-! ### 2. Constant-Round Unbounded Fan-In and Prefix Products -/

/-- Blinded telescoping ratios for `k` field inputs `a : Fin k → F` and invertible masks
`r : Fin k → Fˣ`: `d_0 = r_0 * a_0` and `d_i = r_{i-1}⁻¹ * a_i * r_i` for `i ≥ 1`. -/
def blindedRatio {F : Type*} [Field F] {k : ℕ} (a : Fin k → F) (r : Fin k → Fˣ) (i : Fin k) :
    F :=
  if h : i.val = 0 then (r i : F) * a i
  else ((r ⟨i.val - 1, by omega⟩)⁻¹ : Fˣ) * a i * (r i : F)

/-- Unit-valued blinded telescoping ratios when all `k` inputs lie in `Fˣ`. -/
def blindedRatiosUnits {F : Type*} [Field F] {k : ℕ} (a r : Fin k → Fˣ) (i : Fin k) : Fˣ :=
  if h : i.val = 0 then r i * a i
  else (r ⟨i.val - 1, by omega⟩)⁻¹ * a i * r i

theorem blindedRatio_units_eq_val {F : Type*} [Field F] {k : ℕ} (a r : Fin k → Fˣ) (i : Fin k) :
    blindedRatio (fun j => (a j : F)) r i = (blindedRatiosUnits a r i : F) := by
  dsimp only [blindedRatio, blindedRatiosUnits]
  split_ifs <;> simp

/-- Prefix product `∏_{j ≤ i} f j` over `Fin k`. -/
def prefixProd {M : Type*} [CommMonoid M] {k : ℕ} (f : Fin k → M) (i : Fin k) : M :=
  ∏ j ∈ Finset.Iic i, f j

private theorem finset_Iic_zero {k : ℕ} (h0 : 0 < k) :
    Finset.Iic (⟨0, h0⟩ : Fin k) = {⟨0, h0⟩} := by
  ext ⟨j, hj⟩
  simp [Fin.le_def]

private theorem finset_Iic_succ {k : ℕ} (n : ℕ) (hn : n + 1 < k) :
    Finset.Iic (⟨n + 1, hn⟩ : Fin k) =
      insert ⟨n + 1, hn⟩ (Finset.Iic (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k)) := by
  ext ⟨j, hj⟩
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
  omega

private theorem notMem_Iic_succ {k : ℕ} (n : ℕ) (hn : n + 1 < k) :
    (⟨n + 1, hn⟩ : Fin k) ∉ Finset.Iic (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) := by
  simp [Fin.le_def]

/-- Core telescoping identity: `∏_{j ≤ i} d_j = (∏_{j ≤ i} a_j) * r_i` for arbitrary `a : Fin k → F`
and invertible masks `r : Fin k → Fˣ`. -/
theorem prefixProd_blindedRatio_eq {F : Type*} [Field F] {k : ℕ}
    (a : Fin k → F) (r : Fin k → Fˣ) (i : Fin k) :
    prefixProd (blindedRatio a r) i = prefixProd a i * (r i : F) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    simp only [prefixProd, finset_Iic_zero hn, Finset.prod_singleton, blindedRatio, ↓reduceDIte]
    ring
  | succ n ih =>
    have hn' : n < k := Nat.lt_of_succ_lt hn
    have hih := ih hn'
    simp only [prefixProd, finset_Iic_succ n hn,
      Finset.prod_insert (notMem_Iic_succ n hn)] at hih ⊢
    rw [hih]
    have hstep : blindedRatio a r ⟨n + 1, hn⟩ =
        ((r ⟨n, hn'⟩)⁻¹ : Fˣ) * a ⟨n + 1, hn⟩ * (r ⟨n + 1, hn⟩ : F) := by
      simp [blindedRatio]
    rw [hstep]
    have hinv : ((r ⟨n, hn'⟩)⁻¹ : Fˣ).val * (r ⟨n, hn'⟩).val = 1 :=
      Units.inv_mul (r ⟨n, hn'⟩)
    calc (((r ⟨n, hn'⟩)⁻¹ : Fˣ) * a ⟨n + 1, hn⟩ * (r ⟨n + 1, hn⟩ : F)) *
          ((∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * (r ⟨n, hn'⟩ : F))
        = (a ⟨n + 1, hn⟩ * ∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) *
            (((r ⟨n, hn'⟩)⁻¹ : Fˣ).val * (r ⟨n, hn'⟩).val) * (r ⟨n + 1, hn⟩ : F) := by
          ring
      _ = (a ⟨n + 1, hn⟩ * ∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * (r ⟨n + 1, hn⟩ : F) := by
          rw [hinv, mul_one]

/-- **Bar-Ilan–Beaver Prefix-Product Recovery:** multiplying the public prefix product
`∏_{j ≤ i} d_j` by the secret-shared mask inverse `r_i⁻¹` yields `∏_{j ≤ i} a_j`. -/
theorem prefixProd_blindedRatio_mul_inv {F : Type*} [Field F] {k : ℕ}
    (a : Fin k → F) (r : Fin k → Fˣ) (i : Fin k) :
    prefixProd (blindedRatio a r) i * ((r i)⁻¹ : Fˣ) = prefixProd a i := by
  rw [prefixProd_blindedRatio_eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    mul_one]

/-- **Unbounded Fan-In Multiplication Recovery (`k > 0`):** taking the last prefix index
`⟨k - 1, _⟩` recovers the full `k`-ary product `∏ j : Fin k, a j` in constant rounds. -/
theorem prod_blindedRatio_mul_inv {F : Type*} [Field F] {k : ℕ} (hk : 0 < k)
    (a : Fin k → F) (r : Fin k → Fˣ) :
    (∏ j : Fin k, blindedRatio a r j) * ((r ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)⁻¹ : Fˣ) =
      ∏ j : Fin k, a j := by
  have hIic : (Finset.Iic ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Finset (Fin k)) =
      Finset.univ := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    omega
  have hrec := prefixProd_blindedRatio_mul_inv a r ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  simpa [prefixProd, hIic] using hrec

private theorem prefixProd_blindedRatiosUnits_eq {F : Type*} [Field F] {k : ℕ}
    (a r : Fin k → Fˣ) (i : Fin k) :
    prefixProd (blindedRatiosUnits a r) i = prefixProd a i * r i := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    simp only [prefixProd, finset_Iic_zero hn, Finset.prod_singleton, blindedRatiosUnits,
      ↓reduceDIte]
    exact mul_comm _ _
  | succ n ih =>
    have hn' : n < k := Nat.lt_of_succ_lt hn
    have hih := ih hn'
    simp only [prefixProd, finset_Iic_succ n hn,
      Finset.prod_insert (notMem_Iic_succ n hn)] at hih ⊢
    rw [hih]
    have hstep : blindedRatiosUnits a r ⟨n + 1, hn⟩ =
        (r ⟨n, hn'⟩)⁻¹ * a ⟨n + 1, hn⟩ * r ⟨n + 1, hn⟩ := by
      simp [blindedRatiosUnits]
    rw [hstep]
    calc ((r ⟨n, hn'⟩)⁻¹ * a ⟨n + 1, hn⟩ * r ⟨n + 1, hn⟩) *
          ((∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * r ⟨n, hn'⟩)
        = (a ⟨n + 1, hn⟩ * ∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) *
            ((r ⟨n, hn'⟩)⁻¹ * r ⟨n, hn'⟩) * r ⟨n + 1, hn⟩ := by
          ac_rfl
      _ = (a ⟨n + 1, hn⟩ * ∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * r ⟨n + 1, hn⟩ := by
          rw [inv_mul_cancel, mul_one]

/-- Explicit bijection `(Fin k → Fˣ) ≃ (Fin k → Fˣ)` witnessing that for any nonzero input tuple
`a : Fin k → Fˣ`, the blinded ratio map `r ↦ blindedRatiosUnits a r` is invertible with
inverse `d ↦ (i ↦ (∏_{j ≤ i} d_j) * (∏_{j ≤ i} a_j)⁻¹)`. -/
def blindedRatiosEquiv {F : Type*} [Field F] {k : ℕ} (a : Fin k → Fˣ) :
    (Fin k → Fˣ) ≃ (Fin k → Fˣ) where
  toFun := blindedRatiosUnits a
  invFun d i := prefixProd d i * (prefixProd a i)⁻¹
  left_inv r := by
    ext i
    dsimp only
    rw [prefixProd_blindedRatiosUnits_eq, mul_comm (prefixProd a i) (r i), mul_assoc,
      mul_inv_cancel, mul_one]
  right_inv d := by
    ext ⟨n, hn⟩
    dsimp only
    cases n with
    | zero =>
      simp only [blindedRatiosUnits, ↓reduceDIte, prefixProd, finset_Iic_zero hn,
        Finset.prod_singleton, mul_assoc, inv_mul_cancel, mul_one]
    | succ n =>
      have hn' : n < k := Nat.lt_of_succ_lt hn
      have hsucc : blindedRatiosUnits a (fun i => prefixProd d i * (prefixProd a i)⁻¹)
          ⟨n + 1, hn⟩ =
          (prefixProd d ⟨n, hn'⟩ * (prefixProd a ⟨n, hn'⟩)⁻¹)⁻¹ * a ⟨n + 1, hn⟩ *
            (prefixProd d ⟨n + 1, hn⟩ * (prefixProd a ⟨n + 1, hn⟩)⁻¹) := by
        simp [blindedRatiosUnits]
      rw [hsucc]
      simp only [prefixProd, finset_Iic_succ n hn, Finset.prod_insert (notMem_Iic_succ n hn),
        mul_inv_rev, inv_inv]
      have hcomm :
          (∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * (∏ x ∈ Finset.Iic ⟨n, hn'⟩, d x)⁻¹ *
              a ⟨n + 1, hn⟩ * (d ⟨n + 1, hn⟩ * (∏ x ∈ Finset.Iic ⟨n, hn'⟩, d x) *
                ((∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x)⁻¹ * (a ⟨n + 1, hn⟩)⁻¹)) =
            d ⟨n + 1, hn⟩ *
              (((∏ x ∈ Finset.Iic ⟨n, hn'⟩, d x)⁻¹ * (∏ x ∈ Finset.Iic ⟨n, hn'⟩, d x)) *
                (((∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x) * (∏ x ∈ Finset.Iic ⟨n, hn'⟩, a x)⁻¹) *
                  (a ⟨n + 1, hn⟩ * (a ⟨n + 1, hn⟩)⁻¹))) := by
        ac_rfl
      rw [hcomm]
      simp only [inv_mul_cancel, mul_inv_cancel, mul_one]

/-- **Exact Transcript Uniformity for Bar-Ilan–Beaver Prefix Products:** whenever all `k`
inputs are nonzero (`a : Fin k → Fˣ`), the opened ratio vector `d` under uniform unit masks
`r : Fin k → Fˣ` is uniformly distributed on `Fin k → Fˣ` (completely independent of `a`). -/
theorem eval_map_blindedRatiosUnits_eq_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (a : Fin k → Fˣ) :
    (PMF.uniformOfFintype (Fin k → Fˣ)).map (blindedRatiosUnits a) =
      PMF.uniformOfFintype (Fin k → Fˣ) :=
  PMF.uniformOfFintype_map_equiv (blindedRatiosEquiv a)

/-- Field-valued transcript distribution of `blindedRatio a r` for nonzero inputs `a : Fin k → Fˣ`
is independent of `a`. -/
theorem eval_map_blindedRatio_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (a : Fin k → Fˣ) :
    (PMF.uniformOfFintype (Fin k → Fˣ)).map (fun r i => blindedRatio (fun j => (a j : F)) r i) =
      (PMF.uniformOfFintype (Fin k → Fˣ)).map (fun u i => (u i : F)) := by
  have hcomp :
      (fun r i => blindedRatio (fun j => (a j : F)) r i) =
        (fun u i => (u i : F)) ∘ blindedRatiosUnits a := by
    ext r i
    exact blindedRatio_units_eq_val a r i
  rw [hcomp, ← PMF.map_comp, eval_map_blindedRatiosUnits_eq_uniform a]

/-- Zero-input degeneracy for prefix products: if `a i = 0`, then `blindedRatio a r i = 0` for
every blinding vector `r`, distinguishing `a i = 0` from any nonzero tuple with probability `1`.
-/
theorem blindedRatio_eq_zero_of_zero {F : Type*} [Field F] {k : ℕ} (a : Fin k → F)
    (r : Fin k → Fˣ) {i : Fin k} (hai : a i = 0) :
    blindedRatio a r i = 0 := by
  dsimp only [blindedRatio]
  split_ifs <;> simp [hai]

/-- SPDZ authenticated prefix-product share: given public opened ratios `d` and authenticated
shares `srInv i` of `r_i⁻¹`, locally compute `(∏_{j ≤ i} d_j) • srInv i`. -/
def prefixProdShare {p n k : ℕ} (d : Fin k → ZMod p)
    (srInv : Fin k → AuthShare p n) (i : Fin k) : AuthShare p n :=
  prefixProd d i • srInv i

theorem Valid.prefixProdShare {p n k : ℕ} {alpha : ZMod p} (d : Fin k → ZMod p)
    (srInv : Fin k → AuthShare p n) (hsr : ∀ i : Fin k, (srInv i).Valid alpha) (i : Fin k) :
    (prefixProdShare d srInv i).Valid alpha :=
  AuthShare.Valid.smul (prefixProd d i) (hsr i)

theorem secret_prefixProdShare_eq {p n k : ℕ} [Fact (Nat.Prime p)]
    (a : Fin k → ZMod p) (r : Fin k → (ZMod p)ˣ) (srInv : Fin k → AuthShare p n)
    (hsr : ∀ i : Fin k, (srInv i).secret = ((r i)⁻¹ : (ZMod p)ˣ)) (i : Fin k) :
    (prefixProdShare (blindedRatio a r) srInv i).secret = prefixProd a i := by
  simp only [prefixProdShare, AuthShare.secret_smul, hsr i]
  exact prefixProd_blindedRatio_mul_inv a r i

/-! ### 3. `MPC.Basic` Multi-Party Secure Inversion Protocol -/

/-- Oracle operations for the Bar-Ilan–Beaver inversion hybrid model:
* `sampleMask`: samples uniform `r ∈ Fˣ` and returns uniform additive shares summing to `(r : F)`.
* `sharedMul`: `m`-party shared multiplication returning additive shares of
  `(∑ i, (q i).1) * (∑ i, (q i).2)`. -/
inductive InvOp where
  | sampleMask
  | sharedMul
  deriving DecidableEq, Repr

/-- Hybrid oracle specification for `m`-party Bar-Ilan–Beaver inversion over `F`. -/
@[reducible] def invHybridSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := InvOp
  arity _ := m
  Query op _ := match op with
    | .sampleMask => Unit
    | .sharedMul => F × F
  Answer _ _ := F

/-- Sample `m` uniform additive shares of a uniformly random invertible field element `r ∈ Fˣ`. -/
noncomputable def sampleUnitMask (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    ProbComp (Fin m → F) := do
  let r ← ProbComp.uniform Fˣ
  ProbComp.sampleAdditiveShares m (r : F)

/-- Ideal memoryless world for `invHybridSpec F m`, answering `.sampleMask` via
`sampleUnitMask F m` and `.sharedMul` via `sharedMulFunctionality m`. -/
noncomputable def invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    MultiOracleWorld (invHybridSpec F m) :=
  fun op q => match op with
    | .sampleMask => sampleUnitMask F m
    | .sharedMul => sharedMulFunctionality m q

/-- Schedule for `invProtocol F m`: `.sampleMask` oracle, `.sharedMul` oracle, and one all-to-all
broadcast round in `F`. -/
@[reducible] def invSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  .oracle .sampleMask (Function.Embedding.refl (Fin m)) ::
    .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := invHybridSpec F m) F

/-- `m`-party Bar-Ilan–Beaver secure inversion protocol over `F` in `invWorld F m`:
1. Query `.sampleMask` for additive shares `r_i` of random unit `r ∈ Fˣ`.
2. Query `.sharedMul` on `(x_i, r_i)` for additive shares `w_i` of `(∑ j, x_j) * r`.
3. Broadcast `w_i`, reconstruct `u = ∑ j, w_j`, and output `invLocalShare u r_i = u⁻¹ * r_i`. -/
noncomputable def invProtocol (F : Type) [Field F] (m : ℕ) :
    Protocol m (invHybridSpec F m) (invSchedule F m)
      (fun _ => F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := invHybridSpec F m)
      (State := fun _ => F × Unit)
      (Out := fun _ => F)
      (op := .sampleMask) (parties := Function.Embedding.refl (Fin m))
      (sc := .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
        allToAllSchedule m (spec := invHybridSpec F m) F)
      (fun _ _ => ())
      (Steps.oracle (m := m) (spec := invHybridSpec F m)
        (State := fun i => (F × Unit) ×
          (Round.oracle (spec := invHybridSpec F m) .sampleMask
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
        (sc := allToAllSchedule m (spec := invHybridSpec F m) F)
        (fun i ((x_i, _), recvMask) => (x_i, recvMask i rfl))
        (broadcastSteps m (spec := invHybridSpec F m)
          (Msg := F)
          (State := fun i => ((F × Unit) ×
              (Round.oracle (spec := invHybridSpec F m) .sampleMask
                (Function.Embedding.refl (Fin m))).Received i) ×
            (Round.oracle (spec := invHybridSpec F m) .sharedMul
              (Function.Embedding.refl (Fin m))).Received i)
          (Out := fun _ => F)
          (fun i (_, recvMul) => recvMul i rfl)
          (fun i ((_, recvMask), _) msgs =>
            invLocalShare (∑ j : Fin m, msgs j) (recvMask i rfl))))

/-- Party `i`'s `.sampleMask` oracle received record determined by share `r_i`. -/
def receivedMask {F : Type} {m : ℕ} (i : Fin m) (r_i : F) :
    (Round.oracle (spec := invHybridSpec F m) .sampleMask
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => r_i

/-- Party `i`'s `.sharedMul` oracle received record determined by share `w_i`. -/
def receivedSharedMul {F : Type} {m : ℕ} (i : Fin m) (w_i : F) :
    (Round.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => w_i

private theorem deliverOracle_mask_eq {F : Type} {m : ℕ} (rShares : Fin m → F) (i : Fin m) :
    Round.deliverOracle (spec := invHybridSpec F m) (op := .sampleMask)
      (Function.Embedding.refl (Fin m)) rShares i = receivedMask i (rShares i) :=
  Round.received_oracle_ext fun _ hs => congrArg rShares hs

private theorem deliverOracle_mul_eq {F : Type} {m : ℕ} (wShares : Fin m → F) (i : Fin m) :
    Round.deliverOracle (spec := invHybridSpec F m) (op := .sharedMul)
      (Function.Embedding.refl (Fin m)) wShares i = receivedSharedMul i (wShares i) :=
  Round.received_oracle_ext fun _ hs => congrArg wShares hs

/-- Complete `PartyView` in `invProtocol` determined by input `x_i`, mask share `r_i`,
multiplication share `w_i`, and broadcast messages `msgs`. -/
def invViewOf {F : Type} {m : ℕ} (i : Fin m) (x_i r_i w_i : F) (msgs : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i where
  input := x_i
  coins := ()
  received := (receivedMask i r_i,
    (receivedSharedMul i w_i,
     receivedScheduleOfInbox (spec := invHybridSpec F m) i msgs (allPairs m)))

private theorem evalWith_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F) :
    (invProtocol F m).evalWith (invWorld F m) x =
      (ProbComp.eval (sampleUnitMask F m)).bind fun rShares =>
        (ProbComp.eval (sharedMulFunctionality m (fun j => (x j, rShares j)))).map
          fun wShares =>
            let u : F := ∑ j : Fin m, wShares j
            (fun i => invViewOf i (x i) (rShares i) (wShares i) wShares,
             fun i => invLocalShare u (rShares i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [invProtocol, invWorld, Steps.evalWith_oracle, evalWith_broadcastSteps,
    PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind (ProbComp.eval (sampleUnitMask F m))) (funext fun rShares => ?_)
  have hq :
      (fun s : Fin m =>
        (x (Function.Embedding.refl (Fin m) s),
          Round.deliverOracle (spec := invHybridSpec F m) (op := .sampleMask)
            (Function.Embedding.refl (Fin m)) rShares (Function.Embedding.refl (Fin m) s) s
            rfl)) =
        fun s : Fin m => (x s, rShares s) := by
    ext s <;> rfl
  rw [hq]
  simp only [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (sharedMulFunctionality m
      (fun j => (x j, rShares j))))) (funext fun wShares => congrArg PMF.pure ?_)
  have hm1 : ∀ i, Round.deliverOracle (spec := invHybridSpec F m) (op := .sampleMask)
      (Function.Embedding.refl (Fin m)) rShares i = receivedMask i (rShares i) :=
    deliverOracle_mask_eq rShares
  have hm2 : ∀ i, Round.deliverOracle (spec := invHybridSpec F m) (op := .sharedMul)
      (Function.Embedding.refl (Fin m)) wShares i = receivedSharedMul i (wShares i) :=
    deliverOracle_mul_eq wShares
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl (Prod.ext (hm1 i) (Prod.ext (hm2 i) rfl))
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-- Output correctness of `invProtocol`: whenever `∑ i, x i ≠ 0` (`m > 0`), every supported
execution outputs additive shares summing to `(∑ i, x i)⁻¹`. -/
theorem sum_output_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} [NeZero m]
    (x : Fin m → F) (hx : ∑ i : Fin m, x i ≠ 0)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((invProtocol F m).evalWith (invWorld F m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i)⁻¹ := by
  rw [evalWith_invProtocol, PMF.mem_support_bind_iff] at hres
  obtain ⟨rShares, hrShares, hres⟩ := hres
  rw [PMF.mem_support_map_iff] at hres
  obtain ⟨wShares, hwShares, rfl⟩ := hres
  simp only [sampleUnitMask, pmf_norm, PMF.mem_support_bind_iff] at hrShares
  obtain ⟨r, _, hrShares⟩ := hrShares
  have hsumR : ∑ i : Fin m, rShares i = (r : F) :=
    ProbComp.sum_sampleAdditiveShares (r : F) hrShares
  have hsumW : ∑ j : Fin m, wShares j = (∑ i : Fin m, x i) * (r : F) := by
    have hs := ProbComp.sum_sampleAdditiveShares
      ((∑ i : Fin m, (x i, rShares i).fst) * ∑ i : Fin m, (x i, rShares i).snd) hwShares
    simpa [hsumR] using hs
  change ∑ i : Fin m, invLocalShare (∑ j : Fin m, wShares j) (rShares i) = _
  rw [hsumW]
  exact sum_invLocalShare_eq_inv x rShares r hx hsumR

/-- Ideal randomized inversion functionality: outputs uniform additive shares summing to
`(∑ i, x i)⁻¹`. -/
noncomputable def invFunctionality (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Functionality m (fun _ => F) (fun _ => F) :=
  fun x => ProbComp.sampleAdditiveShares m (∑ i : Fin m, x i)⁻¹

/-- Proper-coalition simulator for `invProtocol` in `invWorld F m`: samples a uniform nonzero
opened product `u : Fˣ` and uniform `m - 1` shares `wE` on `Finset.univ.erase j₀` (for an
honest party `j₀ ∉ I`), sets `w := completeSharesErase j₀ (u : F) wE`, and sets each
corrupted party `i ∈ I`'s mask share to `(u : F) * outI i`. -/
noncomputable def invSim (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) :
    CoalitionSimulator (invSchedule F m) (fun _ => F) (fun _ => Unit) (fun _ => F) I :=
  fun xI outI => do
    let u ← ProbComp.uniform Fˣ
    if hIc : (Iᶜ : Finset (Fin m)).Nonempty then
      let j₀ : Fin m := hIc.choose
      let wE ← ProbComp.uniform ((k : (Finset.univ.erase j₀ : Finset (Fin m))) → F)
      let w : Fin m → F := ProbComp.completeSharesErase j₀ (u : F) wE
      return fun i => invViewOf i.val (xI i) ((u : F) * outI i) (w i.val) w
    else
      return fun i => invViewOf i.val (xI i) ((u : F) * outI i) 0 (fun _ => 0)

/-- **Perfect Semi-Honest Privacy for `invProtocol`:** for every proper coalition
`I ≠ Finset.univ` and every nonzero-sum input tuple `x : Fin m → F` (`∑ i, x i ≠ 0`), the
ideal joint view-and-output distribution under `invFunctionality` and `invSim` equals the
real joint distribution of `invProtocol` in `invWorld F m`. -/
theorem idealJoint_eq_realJoint_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (x : Fin m → F) (hx : ∑ i : Fin m, x i ≠ 0) :
    ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
      (invProtocol F m).realJoint (invWorld F m) I x := by
  classical
  obtain ⟨j₀, hj₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have hIc : (Iᶜ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_compl.mpr hj₀⟩
  let jSim : Fin m := hIc.choose
  have hjSim : jSim ∉ I := Finset.mem_compl.mp hIc.choose_spec
  have : NeZero m := ⟨Nat.ne_of_gt jSim.pos⟩
  let E : Finset (Fin m) := Finset.univ.erase jSim
  let X : Fˣ := Units.mk0 (∑ i : Fin m, x i) hx
  let equiv : (Fˣ × (E → F) × (E → F)) ≃ ((E → F) × Fˣ × (E → F)) :=
    { toFun := fun ⟨r, rE, wE⟩ =>
        let u : Fˣ := X * r
        (fun k => (u⁻¹ : Fˣ) * rE k, u, wE)
      invFun := fun ⟨zE, u, wE⟩ =>
        let r : Fˣ := X⁻¹ * u
        (r, fun k => (u : F) * zE k, wE)
      left_inv := fun ⟨r, rE, wE⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [X]
        · ext k
          have hu : ((X * r : Fˣ) : F) * ((X * r : Fˣ)⁻¹ : Fˣ) = 1 := Units.mul_inv (X * r)
          calc ((X * r : Fˣ) : F) * (((X * r : Fˣ)⁻¹ : Fˣ) * rE k)
              = (((X * r : Fˣ) : F) * ((X * r : Fˣ)⁻¹ : Fˣ)) * rE k := by ring
            _ = rE k := by rw [hu, one_mul]
      right_inv := fun ⟨zE, u, wE⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · ext k
          have hX : X * (X⁻¹ * u) = u := by simp
          rw [hX]
          have hu : ((u⁻¹ : Fˣ) : F) * (u : F) = 1 := Units.inv_mul u
          calc ((u⁻¹ : Fˣ) : F) * ((u : F) * zE k)
              = (((u⁻¹ : Fˣ) : F) * (u : F)) * zE k := by ring
            _ = zE k := by rw [hu, one_mul]
        · simp }
  have hreal :
      (invProtocol F m).realJoint (invWorld F m) I x =
        (PMF.uniformOfFintype (Fˣ × (E → F) × (E → F))).map fun ⟨r, rE, wE⟩ =>
          let rShares := ProbComp.completeSharesErase jSim (r : F) rE
          let u : Fˣ := X * r
          let wShares := ProbComp.completeSharesErase jSim (u : F) wE
          (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
           fun i : Fin m => invLocalShare (u : F) (rShares i)) := by
    simp only [Protocol.realJoint, evalWith_invProtocol, sampleUnitMask, sharedMulFunctionality,
      ProbComp.eval_uniform, pmf_norm]
    have hstep1 :
        ∀ (r : Fˣ) (rE : E → F),
          (ProbComp.eval (ProbComp.sampleAdditiveShares m
              ((∑ i : Fin m, x i) *
                ∑ i : Fin m, ProbComp.completeSharesErase jSim (r : F) rE i))).map
            (fun wShares =>
              (fun i : I => invViewOf i.val (x i.val)
                  (ProbComp.completeSharesErase jSim (r : F) rE i.val) (wShares i.val) wShares,
               fun i : Fin m => invLocalShare (∑ j : Fin m, wShares j)
                 (ProbComp.completeSharesErase jSim (r : F) rE i))) =
          (PMF.uniformOfFintype (E → F)).map fun wE =>
            let rShares := ProbComp.completeSharesErase jSim (r : F) rE
            let u : Fˣ := X * r
            let wShares := ProbComp.completeSharesErase jSim (u : F) wE
            (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
             fun i : Fin m => invLocalShare (u : F) (rShares i)) := by
      intro r rE
      rw [ProbComp.sum_completeSharesErase,
        ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim ((∑ i, x i) * (r : F)),
        PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun wE => ?_)
      have hsumW : ∑ j : Fin m, ProbComp.completeSharesErase jSim ((∑ i, x i) * (r : F)) wE j =
          (X * r : Fˣ) := by
        rw [ProbComp.sum_completeSharesErase]
        rfl
      dsimp only [Function.comp_def]
      rw [hsumW]
      rfl
    have hstep0 :
        ∀ r : Fˣ,
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (r : F))).bind (fun rShares =>
            PMF.map (fun wShares =>
                (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
                 fun i : Fin m => invLocalShare (∑ j : Fin m, wShares j) (rShares i)))
              (ProbComp.eval (ProbComp.sampleAdditiveShares m
                ((∑ i : Fin m, x i) * ∑ i : Fin m, rShares i)))) =
          (PMF.uniformOfFintype (E → F)).bind fun rE =>
            (PMF.uniformOfFintype (E → F)).map fun wE =>
              let rShares := ProbComp.completeSharesErase jSim (r : F) rE
              let u : Fˣ := X * r
              let wShares := ProbComp.completeSharesErase jSim (u : F) wE
              (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
               fun i : Fin m => invLocalShare (u : F) (rShares i)) := by
      intro r
      rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (r : F), PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (E → F))) (funext fun rE => ?_)
      exact hstep1 r rE
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext hstep0)) ?_
    have hinner : ∀ r : Fˣ,
        ((PMF.uniformOfFintype (E → F)).bind fun rE =>
          (PMF.uniformOfFintype (E → F)).map fun wE =>
            let rShares := ProbComp.completeSharesErase jSim (r : F) rE
            let u : Fˣ := X * r
            let wShares := ProbComp.completeSharesErase jSim (u : F) wE
            (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
             fun i : Fin m => invLocalShare (u : F) (rShares i))) =
        (PMF.uniformOfFintype ((E → F) × (E → F))).map fun ⟨rE, wE⟩ =>
          let rShares := ProbComp.completeSharesErase jSim (r : F) rE
          let u : Fˣ := X * r
          let wShares := ProbComp.completeSharesErase jSim (u : F) wE
          (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (wShares i.val) wShares,
           fun i : Fin m => invLocalShare (u : F) (rShares i)) := by
      intro r
      exact PMF.uniformOfFintype_bind_map _
    simp_rw [hinner]
    rw [PMF.uniformOfFintype_bind_map]
  have hsim : invSim F m I = fun xI outI => do
      let u ← ProbComp.uniform Fˣ
      let wE ← ProbComp.uniform ((k : E) → F)
      let w : Fin m → F := ProbComp.completeSharesErase jSim (u : F) wE
      return fun i => invViewOf i.val (xI i) ((u : F) * outI i) (w i.val) w := by
    funext xI outI
    simp only [invSim]
    split_ifs
    rfl
  have hideal :
      ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
        (PMF.uniformOfFintype ((E → F) × Fˣ × (E → F))).map fun ⟨zE, u, wE⟩ =>
          let z := ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹ zE
          let w := ProbComp.completeSharesErase jSim (u : F) wE
          (fun i : I => invViewOf i.val (x i.val) ((u : F) * z i.val) (w i.val) w, z) := by
    rw [idealJoint, invFunctionality, hsim]
    simp only [Finset.restrict, pmf_norm, ProbComp.eval_uniform,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (∑ i : Fin m, x i)⁻¹]
    change (PMF.uniformOfFintype (E → F)).bind (fun zE =>
      (PMF.uniformOfFintype Fˣ).bind fun u =>
        (PMF.uniformOfFintype (E → F)).map fun wE =>
          let z := ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹ zE
          let w := ProbComp.completeSharesErase jSim (u : F) wE
          (fun i : I => invViewOf i.val (x i.val) ((u : F) * z i.val) (w i.val) w, z)) = _
    have hinner : ∀ zE : E → F,
        ((PMF.uniformOfFintype Fˣ).bind fun u =>
          (PMF.uniformOfFintype (E → F)).map fun wE =>
            let z := ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹ zE
            let w := ProbComp.completeSharesErase jSim (u : F) wE
            (fun i : I => invViewOf i.val (x i.val) ((u : F) * z i.val) (w i.val) w, z)) =
          (PMF.uniformOfFintype (Fˣ × (E → F))).map fun uw =>
            let u := uw.fst
            let wE := uw.snd
            let z := ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹ zE
            let w := ProbComp.completeSharesErase jSim (u : F) wE
            (fun i : I => invViewOf i.val (x i.val) ((u : F) * z i.val) (w i.val) w, z) := by
      intro zE
      exact PMF.uniformOfFintype_bind_map _
    simp_rw [hinner]
    rw [PMF.uniformOfFintype_bind_map]
  rw [hideal, hreal, ← PMF.uniformOfFintype_map_equiv equiv, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨r, rE, wE⟩ => ?_)
  have heq : equiv (r, rE, wE) =
      (fun k => ((X * r : Fˣ)⁻¹ : Fˣ) * rE k, X * r, wE) := rfl
  dsimp only [Function.comp_def]
  rw [heq]
  dsimp only
  have hz :
      ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹
          (fun k => ((X * r : Fˣ)⁻¹ : Fˣ) * rE k) =
        fun i => invLocalShare ((X * r : Fˣ) : F)
          (ProbComp.completeSharesErase jSim (r : F) rE i) := by
    ext i
    dsimp only [ProbComp.completeSharesErase, invLocalShare]
    have hinv : ((X * r : Fˣ) : F)⁻¹ = ((X * r : Fˣ)⁻¹ : Fˣ).val :=
      (Units.val_inv_eq_inv_val (X * r)).symm
    have hXinv : (∑ j : Fin m, x j)⁻¹ = ((X * r : Fˣ) : F)⁻¹ * (r : F) := by
      rw [Units.val_mul]
      exact (inv_mul_cancel_left_field hx r.ne_zero).symm
    by_cases hi : i = jSim
    · simp only [hi, ↓reduceDIte]
      rw [hXinv, hinv, ← Finset.mul_sum, ← mul_sub]
    · simp [hi]
  rw [hz]
  refine Prod.ext (funext fun i => ?_) rfl
  dsimp only
  refine congrArg (fun a => invViewOf i.val (x i.val) a _ _) ?_
  dsimp only [invLocalShare]
  have hu : ((X * r : Fˣ) : F) * ((X * r : Fˣ) : F)⁻¹ = 1 :=
    mul_inv_cancel₀ (X * r).ne_zero
  calc ((X * r : Fˣ) : F) * (((X * r : Fˣ) : F)⁻¹ *
        ProbComp.completeSharesErase jSim (r : F) rE i.val)
      = (((X * r : Fˣ) : F) * ((X * r : Fˣ) : F)⁻¹) *
          ProbComp.completeSharesErase jSim (r : F) rE i.val := by ring
    _ = ProbComp.completeSharesErase jSim (r : F) rE i.val := by rw [hu, one_mul]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
