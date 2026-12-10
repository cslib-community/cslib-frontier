/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap

/-!
# KOS '15-Style Column-Wise Field-VOLE Consistency Check for OT Extension

This module formalizes a fixed-instance, base-OT-hybrid **column-wise field-VOLE consistency
check**, output unmasking identity, adaptive malicious-receiver soundness bounds, and exact
malicious-sender simulation over an arbitrary finite field `F` (specializing directly to
`|F| = 2 ^ s`), motivated by the Keller–Orsini–Scholl [KellerOrsiniScholl2015] actively secure
oblivious transfer (OT) extension protocol (CRYPTO 2015, LNCS 9215, pp. 724–741 / ePrint 2015/546)
and backed by `CslibFrontier.Crypto.Protocols.VOLE.Basic`.

## Protocol overview

Given parameters `m : ℕ` (extended OTs), `κ : ℕ` (base OTs), and a finite ring or field `F`:

1. **Base-OT correlation (`kos15SenderMatrix`, `kos15ColumnVOLE`)**:
   - The sender holds a binary base-OT key `Δ : Fin κ → Bool`.
   - The honest receiver holds choice vector `x : Fin m → F`, uniform padding `x_pad : F`
     (combined into `Fin.snoc x x_pad : Fin (m + 1) → F`), and a uniform matrix
     `T : Fin κ → Fin (m + 1) → F`, submitting `(T i, T i + Fin.snoc x x_pad)` in column `i`.
   - A malicious receiver submits arbitrary column pairs `(T i, U i)` with column differences
     `d i = U i - T i`. The sender receives `Q i = if Δ i then U i else T i`.
   - Each column `i` forms a valid `VOLECorrelation F (m + 1)` under the binary key
     `kos15BitVec Δ i ∈ {0, 1}` (`kos15ColumnVOLE_valid`).
2. **Consistency check (`kos15Check`, `kos15LinComb`, `kos15CheckTags`)**:
   - On random challenge `χ : Fin m → F`, the honest receiver sends
     `x_check = kos15LinComb χ (Fin.snoc x x_pad)` and `t_check = kos15CheckTags χ T`.
   - The sender computes `kos15CheckTags χ Q` and checks `kos15Check Δ Q χ x_check t_check`:
     `∀ i, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0`.
3. **Output unmasking (`kos15Masked`, `kos15ReceiverOutput`)**:
   - For binary choices `r : Fin m → Bool` (`x = kos15BitVec r`) and any hash family
     `H : Fin m → (Fin κ → F) → L`, the sender masks `X j b` with `H j (q_j - b • Δ_vec)` and
     the receiver unmasks `Y j (r j)` with `H j t_j` (`kos15_mask_input`, `kos15_correct`).

## Scope and modeling boundaries

* **Material deviation from [KellerOrsiniScholl2015]**: Actual KOS '15 runs the base OTs over a
  binary matrix (`𝔽_2`) and aggregates the consistency check in a finite extension field
  (`𝔽_{2^κ}` / `𝔽_{2^s}`) with `O(κ)` bit communication (and its original Lemma 1 had a known
  flaw later addressed by Roy CRYPTO 2022 / Diamond 2022). Here, we formalize the cleaner
  **column-wise field-VOLE** variant where base-OT columns live in `F ^ (m + 1)` (`T, U : Fin κ →
  Fin (m + 1) → F`), `Δ : Fin κ → Bool` is binary, and the receiver sends `x_check : F` together
  with `t_check : Fin κ → F`.
* **Field-size regime**: Because `Δ` is binary while matrix entries live in `F`, the soundness
  bounds `w / |F| + 2 ^ (-w)` are non-trivial (`< 1`) over large finite fields (such as
  `|F| = 2 ^ s`) and vacuous (`≥ 1`) at `F = ZMod 2`.
* **Fixed-instance base-OT hybrid**: This module does **not** formalize a uniform PPT reduction,
  an asymptotic correlation-robustness output-phase game (see
  `CslibFrontier.Crypto.Protocols.MPC.IKNP` and `IKNP/Family` for the binary semi-honest
  correlation-robustness layer), or a UC composition theorem replacing the ideal base OTs.
* **Source verification note**: Bibliographic metadata for [KellerOrsiniScholl2015] (CRYPTO 2015,
  LNCS 9215, pp. 724–741) was verified against `references.bib`; the raw paper PDF was not opened
  locally, so specific section and theorem numbers are not cited verbatim.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15BitVec`, `Cslib.Crypto.Protocols.MPC.kos15MainRow`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderMatrix`, `Cslib.Crypto.Protocols.MPC.kos15ColDiff`:
  Boolean-to-`{0, 1}` embedding, main-row projection, sender base-OT matrix, and column difference.
* `Cslib.Crypto.Protocols.MPC.kos15LinComb`, `Cslib.Crypto.Protocols.MPC.kos15CheckTags`,
  `Cslib.Crypto.Protocols.MPC.kos15Check`, `Cslib.Crypto.Protocols.MPC.kos15BadCols`,
  `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE`: consistency check, bad-column set, and per-column
  VOLE view.
* `Cslib.Crypto.Protocols.MPC.kos15Masked`, `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput`:
  output-phase masking and receiver unmasking.
* `Cslib.Crypto.Protocols.MPC.KOS15SenderView`,
  `Cslib.Crypto.Protocols.MPC.kos15RealSenderView`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousSenderSim`: structured sender transcript and real vs.
  simulated base-OT-hybrid views.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE_valid`,
  `Cslib.Crypto.Protocols.MPC.kos15CheckTags_senderMatrix`: per-column VOLE validity and additive
  check-tag decomposition.
* `Cslib.Crypto.Protocols.MPC.kos15Check_honest`, `Cslib.Crypto.Protocols.MPC.kos15_mask_input`,
  `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput_honest`,
  `Cslib.Crypto.Protocols.MPC.kos15_correct`: honest execution passes `kos15Check`, maintains the
  row correlation, and recovers `fun j => X j (r j)`.
* `Cslib.Crypto.Protocols.MPC.kos15_selectiveFailure_bound`: for any `(T, U, χ, x_check, t_check)`,
  passing over uniform `Δ` has probability at most `2 ^ (-(kos15BadCols d χ x_check).card)`.
* `Cslib.Crypto.Protocols.MPC.kos15_inconsistent_columns_prob_eq`: if two columns disagree on
  `Fin m`, the probability over uniform `χ` that some `x_check` avoids marking either bad is
  exactly `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_honestTCheck`: with honest
  `kos15CheckTags χ T` and `Δ i₁ = Δ i₂ = true`, inconsistent columns pass with probability at
  most `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_pairs`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_of_forall_disagree`: against an
  arbitrary adaptive malicious receiver choosing `(x_check, t_check)` after seeing `χ`, `w`
  disjoint disagreeing pairs, a subset `S` disagreeing from a reference `x_ref` with at least
  `|S|` agreeing columns, or universal disagreement `≥ w` (for arbitrary `w : ℕ`) force passing
  probability at most `w / |F| + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousSender_private`: exact base-OT-hybrid simulation of
  `KOS15SenderView` against any malicious sender key `Δ` and adaptive challenge strategy `advChi`.

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724–741.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Protocol Primitives and VOLE Connection -/

section ProtocolDefinitions

/-- Embed a Boolean vector `b : Fin n → Bool` into `Fin n → F` via `false ↦ 0, true ↦ 1`. Used for
both the sender's base-OT key `Δ : Fin κ → Bool` and the receiver's choices `r : Fin m → Bool`. -/
@[expose] def kos15BitVec {n : ℕ} {F : Type*} [Zero F] [One F] (b : Fin n → Bool) : Fin n → F :=
  fun i => if b i then 1 else 0

/-- Extract the `j`-th main (non-padding) row of a column-indexed `(m + 1) × κ` matrix `M`. -/
@[expose] def kos15MainRow {m κ : ℕ} {F : Type*} (M : Fin κ → Fin (m + 1) → F) (j : Fin m) :
    Fin κ → F :=
  fun i => M i j.castSucc

/-- Matrix `Q` received by the sender from the base OTs: `Q i = if Δ i then U i else T i`. -/
@[expose] def kos15SenderMatrix {m κ : ℕ} {F : Type*}
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => if Δ i then U i else T i

/-- Column differences `d i = U i - T i` of a receiver's base-OT inputs `(T, U)`. -/
@[expose] def kos15ColDiff {m κ : ℕ} {F : Type*} [Sub F]
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => U i - T i

/-- Linear combination of a padded column `v : Fin (m + 1) → F` with challenge `χ : Fin m → F`:
`v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc`. -/
@[expose] def kos15LinComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) : F :=
  v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc

/-- Column-wise consistency-check tag vector `fun i => kos15LinComb χ (M i)` (applied to `T` for the
honest receiver's tags and to `Q` for the sender's recomputed tags). -/
@[expose] def kos15CheckTags {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (M : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (M i)

/-- Sender consistency check: for every base-OT column `i : Fin κ`,
`kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0`. -/
@[expose] def kos15Check {m κ : ℕ} {F : Type*} [Semiring F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) : Prop :=
  ∀ i : Fin κ, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0

instance {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    Decidable (kos15Check Δ Q χ x_check t_check) :=
  inferInstanceAs
    (Decidable (∀ i : Fin κ, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0))

/-- Sender's output-phase masked OT pairs `X j b + H j (q_j - b • Δ_vec)`. -/
def kos15Masked {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) : Fin m → Bool → L :=
  fun j b =>
    X j b + H j (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j)

@[simp] theorem kos15Masked_apply {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) (j : Fin m) (b : Bool) :
    kos15Masked H X Δ Q j b =
      X j b + H j (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j) := by
  rfl

/-- Receiver's output-phase unmasking `Y j (r j) - H j t_j`. -/
def kos15ReceiverOutput {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) : Fin m → L :=
  fun j => Y j (r j) - H j (kos15MainRow T j)

@[simp] theorem kos15ReceiverOutput_apply {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) (j : Fin m) :
    kos15ReceiverOutput H r T Y j = Y j (r j) - H j (kos15MainRow T j) := by
  rfl

/-- Each base-OT column `i : Fin κ` defines a length-`(m + 1)` VOLE / IT-MAC correlation
authenticating `d i = U i - T i` under the binary MAC key `kos15BitVec Δ i`. -/
def kos15ColumnVOLE {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    VOLECorrelation F (m + 1) where
  u := kos15ColDiff T U i
  v := T i
  delta := kos15BitVec Δ i
  w := kos15SenderMatrix Δ T U i

@[simp] theorem kos15ColumnVOLE_u {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).u = kos15ColDiff T U i := by
  rfl

@[simp] theorem kos15ColumnVOLE_v {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).v = T i := by
  rfl

@[simp] theorem kos15ColumnVOLE_delta {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).delta = kos15BitVec Δ i := by
  rfl

@[simp] theorem kos15ColumnVOLE_w {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).w = kos15SenderMatrix Δ T U i := by
  rfl

/-- Every column of the base-OT correlation satisfies `VOLECorrelation.Valid`. -/
theorem kos15ColumnVOLE_valid {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).Valid := by
  intro j
  cases hΔ : Δ i <;> simp [kos15ColumnVOLE, kos15ColDiff, kos15BitVec, kos15SenderMatrix, hΔ]

/-- **Additive check-tag decomposition**: in every column `i`, the sender's check tag
`kos15CheckTags χ (kos15SenderMatrix Δ T U) i` equals
`kos15CheckTags χ T i + if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0`. -/
theorem kos15CheckTags_senderMatrix {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i : Fin κ) :
    kos15CheckTags χ (kos15SenderMatrix Δ T U) i =
      kos15CheckTags χ T i +
        if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0 := by
  cases hΔ : Δ i
  · simp [kos15CheckTags, kos15SenderMatrix, hΔ]
  · simp only [kos15CheckTags, kos15SenderMatrix, kos15LinComb, kos15ColDiff, hΔ, ↓reduceIte,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    abel

end ProtocolDefinitions

/-! ### Correctness -/

section Correctness

/-- An honest receiver always passes `kos15Check`. -/
theorem kos15Check_honest {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (x : Fin m → F) (x_pad : F)
    (T : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) :
    kos15Check Δ (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)) χ
      (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) := by
  intro i
  rw [kos15CheckTags_senderMatrix]
  simp [kos15ColDiff]

/-- **Key mask-input identity**: on the chosen branch `b = r j`, the sender's mask input equals
the receiver's row `kos15MainRow T j`; on the unchosen branch `b ≠ r j`, it is shifted by
`± kos15BitVec Δ`. -/
theorem kos15_mask_input {m κ : ℕ} {F : Type*} [Ring F]
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (j : Fin m) (b : Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15BitVec r) x_pad)
    (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j) =
      if b = r j then kos15MainRow T j
      else if r j then kos15MainRow T j + kos15BitVec Δ
      else kos15MainRow T j - kos15BitVec Δ := by
  intro Q
  funext i
  cases b <;> cases hr : r j <;> cases hΔ : Δ i <;>
    simp [Q, kos15MainRow, kos15SenderMatrix, kos15BitVec, Fin.snoc_castSucc, hr, hΔ]

/-- For binary choices `r : Fin m → Bool`, an honest execution delivers `X j (r j)` to the
receiver for every `j : Fin m`. -/
theorem kos15ReceiverOutput_honest {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15BitVec r) x_pad)
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) := by
  intro Q
  funext j
  have hmask := kos15_mask_input r x_pad T Δ j (r j)
  simp only [↓reduceIte] at hmask
  simp only [kos15ReceiverOutput_apply, kos15Masked_apply, Q]
  rw [hmask, add_sub_cancel_right]

/-- **Honest correctness**: for any honest receiver with binary choices `r : Fin m → Bool`
(`x = kos15BitVec r`), padding `x_pad : F`, matrix `T`, sender key `Δ`, and challenge `χ`:
1. The receiver always passes `kos15Check`.
2. Every main entry satisfies `Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0`.
3. The output phase recovers `fun j => X j (r j)`. -/
theorem kos15_correct {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    let x : Fin m → F := kos15BitVec r
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    kos15Check Δ Q χ (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) ∧
      (∀ (i : Fin κ) (j : Fin m), Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) :=
  ⟨kos15Check_honest Δ (kos15BitVec r) x_pad T χ,
    fun i j => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ, Fin.snoc_castSucc],
    kos15ReceiverOutput_honest H X r x_pad T Δ⟩

end Correctness

/-! ### Malicious Receiver Soundness and Selective-Failure Bounds -/

section MaliciousReceiverSoundness

/-- Columns `i : Fin κ` whose linear combination `kos15LinComb χ (d i)` disagrees with `x_check`. -/
@[expose] def kos15BadCols {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) : Finset (Fin κ) :=
  Finset.univ.filter fun i => kos15LinComb χ (d i) ≠ x_check

private lemma kos15Check_eq_on_badCol {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {T U : Fin κ → Fin (m + 1) → F} {χ : Fin m → F} {x_check : F} {t_check : Fin κ → F}
    {Δ₁ Δ₂ : Fin κ → Bool}
    (h₁ : kos15Check Δ₁ (kos15SenderMatrix Δ₁ T U) χ x_check t_check)
    (h₂ : kos15Check Δ₂ (kos15SenderMatrix Δ₂ T U) χ x_check t_check)
    {i : Fin κ} (hi : i ∈ kos15BadCols (kos15ColDiff T U) χ x_check) :
    Δ₁ i = Δ₂ i := by
  have hne : kos15LinComb χ (kos15ColDiff T U i) ≠ x_check := by simpa [kos15BadCols] using hi
  have eq₁ := h₁ i
  have eq₂ := h₂ i
  rw [kos15CheckTags_senderMatrix] at eq₁ eq₂
  cases hb₁ : Δ₁ i <;> cases hb₂ : Δ₂ i
  · rfl
  · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₁
    simp only [hb₂, ↓reduceIte] at eq₂
    exact absurd (add_left_cancel (eq₁ ▸ eq₂)) hne
  · simp only [hb₁, ↓reduceIte] at eq₁
    simp only [hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₂
    exact absurd (add_left_cancel (eq₂ ▸ eq₁)) hne
  · rfl

private theorem kos15_selectiveFailure_card_le {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (Finset.univ.filter fun Δ : Fin κ → Bool =>
      kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card ≤
      2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  set Pass := Finset.univ.filter fun Δ : Fin κ → Bool =>
    kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check
  let restrict : (Fin κ → Bool) → ({i : Fin κ // i ∉ B} → Bool) := fun Δ i => Δ i.val
  have hinj : Set.InjOn restrict (Pass : Set (Fin κ → Bool)) := by
    intro Δ₁ h₁ Δ₂ h₂ hres
    simp only [Finset.mem_coe, Pass, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    funext i
    by_cases hi : i ∈ B
    · exact kos15Check_eq_on_badCol h₁ h₂ hi
    · exact congrFun hres ⟨i, hi⟩
  have hle : Pass.card ≤ (Finset.univ : Finset ({i : Fin κ // i ∉ B} → Bool)).card :=
    Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
  calc Pass.card
      ≤ Fintype.card ({i : Fin κ // i ∉ B} → Bool) := by simpa using hle
    _ = 2 ^ Fintype.card {i : Fin κ // i ∉ B} := by rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (κ - B.card) := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private theorem kos15_selectiveFailure_outerMeasure_le {m κ : ℕ} {F : Type*} [Ring F]
    [DecidableEq F] (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F)
    (t_check : Fin κ → F) :
    (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check} ≤
      (2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) : ℝ≥0∞) / (2 ^ κ : ℝ≥0∞) := by
  have h := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (α := Fin κ → Bool) (P := fun Δ => kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check)
    (A := 2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card)) (B := 2 ^ κ)
    (by positivity) (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right (2 ^ κ) (kos15_selectiveFailure_card_le T U χ x_check t_check))
  simpa [Nat.cast_pow] using h

private lemma two_pow_sub_div_eq_zpow_neg {κ k : ℕ} (hk : k ≤ κ) :
    (2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast, div_eq_iff h2k_pos.ne', ← pow_sub_mul_pow (2 : ℝ) hk]
  field_simp [hpow_ne]

/-- **Selective-failure bound on `Δ`**: for any `(T, U, χ, x_check, t_check)`, the probability over
uniform `Δ : Fin κ → Bool` that `kos15Check` passes is at most
`2 ^ (-(kos15BadCols (kos15ColDiff T U) χ x_check).card)`. -/
theorem kos15_selectiveFailure_bound {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check}).toReal ≤
      (2 : ℝ) ^ (-((kos15BadCols (kos15ColDiff T U) χ x_check).card : ℤ)) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  have hB_le : B.card ≤ κ := by simpa [Fintype.card_fin] using Finset.card_le_univ B
  have hle := kos15_selectiveFailure_outerMeasure_le T U χ x_check t_check
  ennreal_to_real at hle
  rw [← two_pow_sub_div_eq_zpow_neg hB_le]
  exact hle

private theorem exists_notMem_kos15BadCols_iff {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i₁ i₂ : Fin κ) :
    (∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check) ↔
      kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂) := by
  simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨kos15LinComb χ (d i₁), rfl, h.symm⟩⟩

private theorem kos15_inconsistent_columns_outerMeasure_eq {m κ : ℕ} {F : Type*} [Field F]
    [Fintype F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hset :
      {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} =
      {χ : Fin m → F |
        ∑ j : Fin m, χ j * (d i₁ j.castSucc - d i₂ j.castSucc) =
          d i₂ (Fin.last m) - d i₁ (Fin.last m)} := by
    ext χ
    simp only [Set.mem_ofPred_eq, kos15LinComb, mul_sub, Finset.sum_sub_distrib,
      sub_eq_sub_iff_add_eq_add]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hset]
  exact Cslib.Probability.toOuterMeasure_uniform_linearComb_eq
    (d := fun j : Fin m => d i₁ j.castSucc - d i₂ j.castSucc) (sub_ne_zero.mpr hne) _

/-- **Inconsistent-column collision probability**: if two columns `i₁, i₂` disagree on some row
`j₀ : Fin m`, the probability over uniform `χ : Fin m → F` that some `x_check` avoids marking
either `i₁` or `i₂` as bad equals `(Fintype.card F : ℝ)⁻¹`. -/
theorem kos15_inconsistent_columns_prob_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check}).toReal =
      (Fintype.card F : ℝ)⁻¹ := by
  have hset :
      {χ : Fin m → F |
        ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check} =
      {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} :=
    Set.ext fun χ => exists_notMem_kos15BadCols_iff d χ i₁ i₂
  rw [hset, kos15_inconsistent_columns_outerMeasure_eq hne]
  simp [one_div]

/-- **Malicious receiver soundness with honest `t_check`**: whenever `Δ i₁ = Δ i₂ = true` and
`d i₁` differs from `d i₂` on `Fin m`, any adaptive choice `advX χ` with honest `kos15CheckTags χ T`
passes `kos15Check` with probability at most `(Fintype.card F : ℝ)⁻¹` over uniform
`χ : Fin m → F`. -/
theorem kos15_maliciousReceiver_soundness_honestTCheck {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15CheckTags χ T)}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hsub :
      {χ : Fin m → F |
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15CheckTags χ T)} ⊆
      {χ : Fin m → F |
        ∃ x_check : F,
          i₁ ∉ kos15BadCols (kos15ColDiff T U) χ x_check ∧
          i₂ ∉ kos15BadCols (kos15ColDiff T U) χ x_check} := by
    intro χ hchk
    refine ⟨advX χ, ?_, ?_⟩
    · have h1 := hchk i₁
      rw [kos15CheckTags_senderMatrix, hΔ₁] at h1
      simp only [↓reduceIte] at h1
      simp [kos15BadCols, add_left_cancel h1]
    · have h2 := hchk i₂
      rw [kos15CheckTags_senderMatrix, hΔ₂] at h2
      simp only [↓reduceIte] at h2
      simp [kos15BadCols, add_left_cancel h2]
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)).trans (kos15_inconsistent_columns_prob_eq hne).le

/-- **Adaptive malicious receiver soundness from `w` disjoint disagreeing column pairs**:
if there are `w` pairwise-disjoint pairs `(a k, b k)` of base-OT columns such that `d (a k)` and
`d (b k)` disagree on `Fin m`, then for any adaptive malicious receiver `(advX, advT)` choosing
`(x_check, t_check)` after observing `χ`, the passing probability over uniform `(Δ, χ)` is at most
`(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_pairs {m κ w : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {a b : Fin w → Fin κ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hdisj : ∀ k l : Fin w, a k ≠ b l)
    (hne : ∀ k : Fin w, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  classical
  set d := kos15ColDiff T U
  let G : (Fin m → F) → Prop :=
    fun χ => ∀ k : Fin w, kos15LinComb χ (d (a k)) ≠ kos15LinComb χ (d (b k))
  have hw_le_κ : w ≤ κ := by
    simpa [Finset.card_image_of_injective _ ha] using Finset.card_le_univ (Finset.univ.image a)
  have htop : (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure {χ | ¬ G χ} ≤
      (w : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    have hsub : {χ | ¬ G χ} ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin w)),
          {χ | kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))} := by
      intro χ hχ
      simp only [Set.mem_ofPred_eq, G, not_forall, not_ne_iff] at hχ
      rcases hχ with ⟨k, hk⟩
      exact Set.mem_biUnion (Finset.mem_univ k) hk
    calc (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure {χ | ¬ G χ}
        ≤ (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
            (⋃ k ∈ (Finset.univ : Finset (Fin w)),
              {χ | kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))}) :=
          (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure.mono hsub
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin w)), (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
            {χ | kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))} :=
          MeasureTheory.measure_biUnion_finset_le (Finset.univ : Finset (Fin w))
            (fun k => {χ | kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))})
      _ = ∑ _k : Fin w, (1 / (Fintype.card F : ℝ≥0∞)) :=
          Finset.sum_congr rfl fun k _ => (hne k).elim fun _ hj₀ =>
            kos15_inconsistent_columns_outerMeasure_eq hj₀
      _ = (w : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
          simp [Finset.sum_const, Fintype.card_fin, div_eq_mul_inv]
  have hbot : ∀ χ : Fin m → F, G χ →
      (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)} ≤
      ((2 : ℝ≥0∞) ^ (κ - w)) / ((2 : ℝ≥0∞) ^ κ) := fun χ hχ => by
    let pick : Fin w → Fin κ := fun k => if kos15LinComb χ (d (a k)) ≠ advX χ then a k else b k
    have hpick : Function.Injective pick := fun k l hkl => by
      dsimp only [pick] at hkl
      split_ifs at hkl <;> first
        | exact ha hkl | exact hb hkl
        | exact absurd hkl (hdisj _ _) | exact absurd hkl.symm (hdisj _ _)
    have hw_le_bad : w ≤ (kos15BadCols d χ (advX χ)).card := by
      simpa [Finset.card_image_of_injective _ hpick] using
        Finset.card_le_card (s := Finset.univ.image pick)
          (t := kos15BadCols d χ (advX χ)) fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
        dsimp only [pick]
        split_ifs with hk
        · simp [kos15BadCols, hk]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbeq =>
            hχ k ((not_ne_iff.mp hk).trans hbeq.symm)⟩
    exact (kos15_selectiveFailure_outerMeasure_le T U χ (advX χ) (advT χ)).trans
      (ENNReal.div_le_div_right (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hw_le_bad κ)) _)
  have henn := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    (Equiv.prodComm (Fin κ → Bool) (Fin m → F)) G
    (fun p : (Fin κ → Bool) × (Fin m → F) =>
      kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)) htop hbot
  ennreal_to_real at henn
  simpa [two_pow_sub_div_eq_zpow_neg hw_le_κ] using henn

/-- **Malicious receiver soundness for columns disagreeing from a reference vector `x_ref`**:
if `S : Finset (Fin κ)` is a set of columns whose main rows disagree with `x_ref : Fin m → F` and
at least `S.card` columns agree with `x_ref`, then against any adaptive malicious receiver
`(advX, advT)`, the passing probability over uniform `(Δ, χ)` is at most
`(S.card : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(S.card : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F} (x_ref : Fin m → F) (S : Finset (Fin κ))
    (hS_ne : ∀ i ∈ S, ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j)
    (hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
      ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(S.card : ℤ)) := by
  set G := Finset.univ.filter fun i : Fin κ =>
    ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j
  have hSG_disj : Disjoint S G := Finset.disjoint_left.mpr fun i hiS hiG => by
    rcases hS_ne i hiS with ⟨j, hj⟩
    exact hj ((Finset.mem_filter.mp hiG).2 j)
  obtain ⟨eS⟩ : Nonempty (Fin S.card ≃ S) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨eG⟩ : Nonempty (Fin G.card ≃ G) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let a : Fin S.card → Fin κ := fun k => (eS k).val
  let b : Fin S.card → Fin κ := fun k => (eG (Fin.castLE hS_maj k)).val
  have ha : Function.Injective a := Subtype.val_injective.comp eS.injective
  have hb : Function.Injective b :=
    Subtype.val_injective.comp (eG.injective.comp (Fin.castLE_injective hS_maj))
  have hdisj : ∀ k l : Fin S.card, a k ≠ b l := fun k l h => by
    have haS : a k ∈ S := (eS k).property
    have hbG : b l ∈ G := (eG (Fin.castLE hS_maj l)).property
    exact Finset.disjoint_left.mp hSG_disj haS (h ▸ hbG)
  have hne : ∀ k : Fin S.card, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc := fun k => by
    rcases hS_ne (a k) (eS k).property with ⟨j, hj⟩
    have hbj : kos15ColDiff T U (b k) j.castSucc = x_ref j :=
      (Finset.mem_filter.mp (eG (Fin.castLE hS_maj k)).property).2 j
    exact ⟨j, by rwa [hbj]⟩
  exact kos15_maliciousReceiver_soundness_pairs ha hb hdisj hne advX advT

private lemma kos15_pair_weight_le {κ w t₀ g : ℕ}
    (ht₀ : 1 ≤ t₀) (htw : t₀ + 1 ≤ w) (hwk : t₀ + w ≤ κ) (hgt : κ - w < g) (hg : g ≤ κ) :
    κ * (κ - 1) ≤ w * g * (g - t₀) * 2 ^ (κ - g) := by
  rcases Nat.eq_zero_or_pos (κ - g) with hk0 | hkpos
  · obtain rfl : g = κ := by omega
    rw [Nat.sub_self, pow_zero, mul_one]
    exact (Nat.mul_le_mul_left g (by omega : g - 1 ≤ 2 * (g - t₀))).trans
      (by simpa [mul_left_comm, mul_assoc] using
        Nat.mul_le_mul_right (g * (g - t₀)) (by omega : 2 ≤ w))
  · set k := κ - g
    set a := g - t₀
    have h2k : 2 * k ≤ 2 ^ k := by
      cases hk : k with
      | zero => omega
      | succ m =>
        have := Nat.lt_two_pow_self (n := m)
        rw [pow_succ]
        omega
    refine (?_ : κ * (κ - 1) ≤ w * g * a * (2 * k)).trans (Nat.mul_le_mul_left _ h2k)
    have hprops : 1 ≤ a ∧ g = a + t₀ ∧ κ = a + t₀ + k ∧ k + 1 ≤ w := by omega
    rcases hprops with ⟨ha, hga, hκ, hkw⟩
    rw [hκ, hga]
    have h1 : a + t₀ ≤ w * a := calc
      a + t₀ ≤ a + (w - 1) * a := Nat.add_le_add_left (by
        calc t₀ ≤ w - 1 := by omega
          _ ≤ (w - 1) * a := Nat.le_mul_of_pos_right _ ha) a
      _ = w * a := by cases w <;> [omega; simp [Nat.succ_mul, Nat.add_comm]]
    have hA : (a + t₀) * (a + t₀) ≤ w * (a + t₀) * a * k := calc
      (a + t₀) * (a + t₀) ≤ (a + t₀) * (w * a) := Nat.mul_le_mul_left _ h1
      _ = w * (a + t₀) * a := by ring
      _ ≤ w * (a + t₀) * a * k := Nat.le_mul_of_pos_right _ hkpos
    have hB : (a + t₀) * (2 * k - 1) + k * (k - 1) ≤ w * (a + t₀) * a * k := by
      have hk1 : (2 * k - 1) + k * (k - 1) ≤ w * k :=
        (show (2 * k - 1) + k * (k - 1) ≤ k * (k + 1) by
          zify [hkpos, show 1 ≤ 2 * k by omega]
          linarith).trans
          (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hkw)
      calc (a + t₀) * (2 * k - 1) + k * (k - 1)
          ≤ (a + t₀) * (2 * k - 1) + (a + t₀) * (k * (k - 1)) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
        _ = (a + t₀) * ((2 * k - 1) + k * (k - 1)) := (Nat.mul_add _ _ _).symm
        _ ≤ (a + t₀) * (w * k) := Nat.mul_le_mul_left _ hk1
        _ ≤ (a + t₀) * (w * k) * a := Nat.le_mul_of_pos_right _ ha
        _ = w * (a + t₀) * a * k := by ring
    have hexp : (a + t₀ + k) * (a + t₀ + k - 1) ≤
        (a + t₀) * (a + t₀) + ((a + t₀) * (2 * k - 1) + k * (k - 1)) := by
      zify [show 1 ≤ a + t₀ + k by omega, show 1 ≤ 2 * k by omega, hkpos]
      linarith
    calc (a + t₀ + k) * (a + t₀ + k - 1)
        ≤ (a + t₀) * (a + t₀) + ((a + t₀) * (2 * k - 1) + k * (k - 1)) := hexp
      _ ≤ w * (a + t₀) * a * k + w * (a + t₀) * a * k := Nat.add_le_add hA hB
      _ = w * (a + t₀) * a * (2 * k) := by ring

/-- **General adaptive malicious receiver soundness without majority or `2 * w ≤ κ` assumption**:
if every candidate vector `x_ref : Fin m → F` disagrees with at least `w` base-OT columns, then
against any adaptive malicious receiver `(advX, advT)`, the passing probability over uniform
`(Δ, χ)` is at most `(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_of_forall_disagree {m κ w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F}
    (hdisagree : ∀ x_ref : Fin m → F,
      w ≤ (Finset.univ.filter fun i : Fin κ =>
        ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have hle := Cslib.Probability.PMF.toOuterMeasure_le_one
      (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F)))
      {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}
    ennreal_to_real at hle
    simpa using hle
  have hκpos : 0 < κ := Nat.pos_of_ne_zero fun h => by
    subst h
    have := hdisagree 0
    simp at this
    omega
  set d := kos15ColDiff T U
  let color : Fin κ → (Fin m → F) := fun i j => d i j.castSucc
  let C : (Fin m → F) → Finset (Fin κ) := fun c => Finset.univ.filter fun i => color i = c
  obtain ⟨cstar, hcstar_mem, hcstar_max⟩ := Finset.exists_max_image (Finset.univ.image color)
    (fun c => (C c).card) ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hκpos)).image _)
  set t₀ := (C cstar).card
  have ht₀_pos : 1 ≤ t₀ := by
    rcases Finset.mem_image.mp hcstar_mem with ⟨i₀, _, rfl⟩
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcap : ∀ c : Fin m → F, (C c).card ≤ t₀ := fun c =>
    (C c).eq_empty_or_nonempty.elim (fun h => by simp [h]) fun ⟨i, hi⟩ =>
      hcstar_max c ((Finset.mem_filter.mp hi).2 ▸ Finset.mem_image_of_mem color (Finset.mem_univ i))
  have hdis_cstar : w ≤ (Finset.univ.filter fun i : Fin κ => color i ≠ cstar).card := by
    simpa [color, Function.ne_iff] using hdisagree cstar
  have htwk : t₀ + w ≤ κ := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin κ)))
      (p := fun i => color i = cstar)
    simp only [ne_eq, Finset.card_univ, Fintype.card_fin] at hs hdis_cstar
    change t₀ + _ = κ at hs
    omega
  by_cases hwt : w ≤ t₀
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hdis_cstar
    have hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
        ∀ j : Fin m, d i j.castSucc = cstar j).card := by
      simpa [hScard, t₀, C, color, funext_iff] using hwt
    simpa [hScard] using kos15_maliciousReceiver_soundness cstar S
      (fun i hi => Function.ne_iff.mp (Finset.mem_filter.mp (hSsub hi)).2) hS_maj advX advT
  · push Not at hwt
    have hkk_pos : (0 : ℝ) < (κ * (κ - 1) : ℕ) := by exact_mod_cast Nat.mul_pos hκpos (by omega)
    let f : (Fin m → F) → ℝ := fun χ => ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
      {Δ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)}).toReal
    let P_set : (Fin m → F) → Finset (Fin κ × Fin κ) := fun χ => Finset.univ.filter fun q =>
      color q.1 ≠ color q.2 ∧ kos15LinComb χ (d q.1) = kos15LinComb χ (d q.2)
    have hpt : ∀ χ, f χ ≤ (2 : ℝ) ^ (-(w : ℤ)) +
        ((w : ℝ) / ((κ * (κ - 1) : ℕ) : ℝ)) * ((P_set χ).card : ℝ) := fun χ => by
      set G := Finset.univ.filter fun i : Fin κ => kos15LinComb χ (d i) = advX χ
      have hbad : (kos15BadCols d χ (advX χ)).card = κ - G.card := by
        have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin κ)))
          (p := fun i => kos15LinComb χ (d i) = advX χ)
        rw [Finset.card_univ, Fintype.card_fin] at hs
        exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hs)
      have hsf : f χ ≤ (2 : ℝ) ^ (-((κ - G.card : ℕ) : ℤ)) :=
        hbad ▸ kos15_selectiveFailure_bound T U χ (advX χ) (advT χ)
      by_cases hg : G.card ≤ κ - w
      · exact hsf.trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
          (le_add_of_nonneg_right (by positivity)))
      · push Not at hg
        have hP_ge : G.card * (G.card - t₀) ≤ (P_set χ).card := by
          refine le_trans ?_ (Finset.card_le_card
            (s := (G ×ˢ G).filter fun q => color q.1 ≠ color q.2) fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_product, G, P_set, Finset.mem_univ,
              true_and] at hq ⊢
            exact ⟨hq.2, hq.1.1.trans hq.1.2.symm⟩)
          calc G.card * (G.card - t₀) = ∑ _i₁ ∈ G, (G.card - t₀) := by simp
            _ ≤ ∑ i₁ ∈ G, (G.filter fun i₂ => color i₁ ≠ color i₂).card :=
                Finset.sum_le_sum fun i₁ _ => by
                  have hle : (G.filter fun i₂ => color i₁ = color i₂).card ≤ t₀ :=
                    (Finset.card_le_card fun i₂ hi => Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm⟩).trans (hcap (color i₁))
                  exact Nat.sub_le_of_le_add ((Finset.card_filter_add_card_filter_not
                    (s := G) (p := fun i₂ => color i₁ = color i₂)).ge.trans
                    (Nat.add_comm _ _ ▸ Nat.add_le_add_left hle _))
            _ = ((G ×ˢ G).filter fun q : Fin κ × Fin κ => color q.1 ≠ color q.2).card := by
                simp only [Finset.card_filter, Finset.sum_product]
        have hwt_R : ((κ * (κ - 1) : ℕ) : ℝ) ≤
            (w : ℝ) * ((P_set χ).card : ℝ) * (2 : ℝ) ^ (κ - G.card) := by
          exact_mod_cast (kos15_pair_weight_le ht₀_pos hwt htwk hg
            (by simpa [Fintype.card_fin] using Finset.card_le_univ G)).trans
            (Nat.mul_le_mul_right _ (by simpa [mul_assoc] using Nat.mul_le_mul_left w hP_ge))
        refine hsf.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
        rw [zpow_neg, zpow_natCast, div_mul_eq_mul_div, le_div_iff₀ hkk_pos,
          inv_mul_le_iff₀ (by positivity)]
        linarith
    have hP_sum : (∑ χ : Fin m → F, ((P_set χ).card : ℝ)) / (Fintype.card (Fin m → F) : ℝ) ≤
        ((κ * (κ - 1) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      set Off := (Finset.univ : Finset (Fin κ × Fin κ)).filter fun q => color q.1 ≠ color q.2
      have hswap : (∑ χ : Fin m → F, (P_set χ).card) = ∑ q ∈ Off, (Finset.univ.filter
          fun χ : Fin m → F => kos15LinComb χ (d q.1) = kos15LinComb χ (d q.2)).card := by
        simp only [P_set, Off, Finset.card_filter]
        rw [Finset.sum_comm, Finset.sum_filter]
        exact Finset.sum_congr rfl fun q _ => by by_cases hq : color q.1 ≠ color q.2 <;> simp [hq]
      have hterm : ∀ q ∈ Off, ((Finset.univ.filter fun χ : Fin m → F =>
            kos15LinComb χ (d q.1) = kos15LinComb χ (d q.2)).card : ℝ) /
          (Fintype.card (Fin m → F) : ℝ) = (Fintype.card F : ℝ)⁻¹ := fun q hq => by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hq).2
        have hprob := kos15_inconsistent_columns_outerMeasure_eq (d := d) hj₀
        ennreal_to_real at hprob
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hprob
        simpa [one_div] using hprob
      rw [← Nat.cast_sum, hswap, Nat.cast_sum, Finset.sum_div, Finset.sum_congr rfl hterm,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card (s := Off) fun q hq => Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun heq => (Finset.mem_filter.mp hq).2 (congrArg color heq)⟩).trans
        (by rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one])
    have hchi_pos : (0 : ℝ) < Fintype.card (Fin m → F) := Nat.cast_pos.mpr Fintype.card_pos
    have havg : ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal =
        (∑ χ : Fin m → F, f χ) / (Fintype.card (Fin m → F) : ℝ) := by
      simp only [f, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq,
        ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul]
      congr 1
      norm_cast
      simp only [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [havg]
    calc (∑ χ, f χ) / (Fintype.card (Fin m → F) : ℝ)
        ≤ (∑ χ, ((2 : ℝ) ^ (-(w : ℤ)) +
            ((w : ℝ) / ((κ * (κ - 1) : ℕ) : ℝ)) * ((P_set χ).card : ℝ))) /
            (Fintype.card (Fin m → F) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpt χ) hchi_pos.le
      _ = (2 : ℝ) ^ (-(w : ℤ)) + ((w : ℝ) / ((κ * (κ - 1) : ℕ) : ℝ)) *
            ((∑ χ, ((P_set χ).card : ℝ)) / (Fintype.card (Fin m → F) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hchi_pos.ne', mul_div_assoc]
      _ ≤ (2 : ℝ) ^ (-(w : ℤ)) + ((w : ℝ) / ((κ * (κ - 1) : ℕ) : ℝ)) *
            (((κ * (κ - 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by gcongr
      _ = (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
          field_simp [hkk_pos.ne']
          ring

end MaliciousReceiverSoundness

/-! ### Malicious Sender Privacy (Exact Base-OT-Hybrid Simulation) -/

section MaliciousSenderPrivacy

/-- Transcript observed by a malicious sender in the base-OT hybrid model: the received base-OT
matrix `Q`, the consistency-check scalar `xCheck`, and the consistency-check tag vector `tCheck`. -/
@[ext]
structure KOS15SenderView (m κ : ℕ) (F : Type*) where
  /-- Base-OT output matrix received by the sender (`Q i = if Δ i then U i else T i`). -/
  Q : Fin κ → Fin (m + 1) → F
  /-- Consistency-check scalar `x_check : F` sent by the receiver. -/
  xCheck : F
  /-- Consistency-check tag vector `t_check : Fin κ → F` sent by the receiver. -/
  tCheck : Fin κ → F

/-- Real distribution of the receiver's transcript seen by a malicious sender holding base-OT key
`Δ` and adaptive challenge strategy `advChi`, in the base-OT hybrid model. -/
noncomputable def kos15RealSenderView {m κ : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SenderView m κ F) := do
  let x_pad ← PMF.uniformOfFintype F
  let T ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  let χ := advChi Q
  return ⟨Q, kos15LinComb χ (Fin.snoc x x_pad), kos15CheckTags χ T⟩

/-- Explicit simulator for a malicious sender in the base-OT hybrid model: samples uniform `Q`,
computes `χ := advChi Q`, samples uniform `xCheck : F`, and solves the consistency-check equation
for `tCheck i = kos15CheckTags χ Q i - if Δ i then xCheck else 0`. -/
noncomputable def kos15MaliciousSenderSim {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SenderView m κ F) := do
  let Q ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let χ := advChi Q
  let xCheck ← PMF.uniformOfFintype F
  return ⟨Q, xCheck, fun i => kos15CheckTags χ Q i - if Δ i then xCheck else 0⟩

/-- Specification of `kos15RealSenderView` as a nested `PMF.bind`. -/
theorem kos15RealSenderView_eq {m κ : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun T =>
          let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
          let χ := advChi Q
          PMF.pure ⟨Q, kos15LinComb χ (Fin.snoc x x_pad), kos15CheckTags χ T⟩ := by
  rfl

/-- Specification of `kos15MaliciousSenderSim` as a nested `PMF.bind`. -/
theorem kos15MaliciousSenderSim_eq {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15MaliciousSenderSim Δ advChi =
      (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
        (PMF.uniformOfFintype F).bind fun xCheck =>
          PMF.pure ⟨Q, xCheck,
            fun i => kos15CheckTags (advChi Q) Q i - if Δ i then xCheck else 0⟩ := by
  rfl

private def kos15SenderMatrixEquiv {m κ : ℕ} {F : Type*} [AddGroup F]
    (x : Fin m → F) (x_pad : F) (Δ : Fin κ → Bool) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin κ → Fin (m + 1) → F) where
  toFun T := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  invFun Q i := if Δ i then Q i - Fin.snoc x x_pad else Q i
  left_inv T := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]
  right_inv Q := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]

/-- **Exact privacy against a malicious sender** (base-OT hybrid model): for every receiver input
`x : Fin m → F`, malicious sender key `Δ : Fin κ → Bool`, and adaptive challenge strategy `advChi`,
the simulated view `kos15MaliciousSenderSim Δ advChi` has the exact same `PMF` as
`kos15RealSenderView x Δ advChi`. -/
theorem kos15_maliciousSender_private {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  let mkView (Q : Fin κ → Fin (m + 1) → F) (xCheck : F) : PMF (KOS15SenderView m κ F) :=
    PMF.pure ⟨Q, xCheck, fun i => kos15CheckTags (advChi Q) Q i - if Δ i then xCheck else 0⟩
  have hreal : kos15RealSenderView x Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
          mkView Q (kos15LinComb (advChi Q) (Fin.snoc x x_pad)) := by
    rw [kos15RealSenderView_eq]
    congr 1
    funext x_pad
    have hrew : (fun T => PMF.pure
        (⟨kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad),
          kos15LinComb (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)))
            (Fin.snoc x x_pad),
          kos15CheckTags (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad))) T⟩ :
          KOS15SenderView m κ F)) =
        fun T => mkView (kos15SenderMatrixEquiv x x_pad Δ T)
          (kos15LinComb (advChi (kos15SenderMatrixEquiv x x_pad Δ T)) (Fin.snoc x x_pad)) := by
      funext T
      let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
      have ht : kos15CheckTags (advChi Q) T =
          fun i => kos15CheckTags (advChi Q) Q i -
            if Δ i then kos15LinComb (advChi Q) (Fin.snoc x x_pad) else 0 :=
        funext fun i => eq_sub_iff_add_eq.mpr (kos15Check_honest Δ x x_pad T (advChi Q) i).symm
      change PMF.pure ⟨Q, kos15LinComb (advChi Q) (Fin.snoc x x_pad), kos15CheckTags (advChi Q) T⟩ =
        mkView Q (kos15LinComb (advChi Q) (Fin.snoc x x_pad))
      rw [ht]
    rw [hrew]
    exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv (kos15SenderMatrixEquiv x x_pad Δ)
      (fun Q => mkView Q (kos15LinComb (advChi Q) (Fin.snoc x x_pad)))
  rw [hreal, kos15MaliciousSenderSim_eq]
  pmf_swap with Q
  have hlin : ∀ x_pad : F, kos15LinComb (advChi Q) (Fin.snoc x x_pad) =
      x_pad + ∑ j : Fin m, advChi Q j * x j := fun x_pad => by
    simp [kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc]
  simp_rw [hlin]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_add_right
    (∑ j : Fin m, advChi Q j * x j) (mkView Q)

end MaliciousSenderPrivacy

end Cslib.Crypto.Protocols.MPC
