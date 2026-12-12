/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Bit-packed variable layout and shift-equivariance for `CookLevin.Quasilinear`

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB`.
Repacks the variables of `CookLevin.Quasilinear.Layout.formula` so that the `τ`-bit time/wire index
occupies the low `τ` bits (`% Λ.N`) and a `poly(τ)`-bounded metadata tag occupies the high bits
(`/ Λ.N`), establishes shift-equivariance of every repeating gate family (`step`, `inSym`,
`workMove`, `sorted`), builds the resulting `PolySuccinctReduction`, and certifies polynomial-time
computability of `packedWidthR`, `packVar`, and `packedClauseAt`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.BitonicSort
open Cslib.Complexity.CookLevin.Quasilinear

/-! ### Bit-packed variable numbering on `CookLevin.Quasilinear.Layout` -/

/-- Uniform machine specification for a bit-packed quasilinear Cook–Levin reduction. -/
structure PackedSpec where
  /-- Number of work tapes in the Cook–Levin layout. -/
  k : ℕ
  /-- State bit-width of the simulated multi-tape Turing machine. -/
  S : ℕ
  /-- Additive exponent offset `κ` giving time horizon `N = 2 ^ (|x| + κ + 1)`. -/
  κ : ℕ
  /-- Encoded transition table and control data of the simulated machine. -/
  D : MachineData
  /-- Compatibility witness that `D` fits the layout on every input length `n`. -/
  fits : ∀ n, D.Fits (Layout.mk k S (n + κ))

/-- Concrete Cook–Levin `Layout` associated with `spec` on input `x`. -/
@[expose] def PackedSpec.layout (spec : PackedSpec) (x : List Bool) : Layout :=
  Layout.mk spec.k spec.S (x.length + spec.κ)

theorem layout_L_pos (Λ : Layout) : 0 < Λ.L := by
  change 0 < (schedule (Λ.κ + 1)).length
  rw [schedule, List.length_append, List.length_map, List.length_reverse, List.length_range]
  omega

private theorem layout_RB_pos (Λ : Layout) : 0 < Λ.RB := by
  unfold Layout.RB Layout.C; omega

theorem layout_P_pos (Λ : Layout) : 0 < Λ.P := by
  unfold Layout.P Layout.W Layout.τ; omega

private theorem layout_A_pos (Λ : Layout) (R : ℕ) : 0 < Λ.A R := by
  unfold Layout.A; omega

theorem layout_N_pos (Λ : Layout) : 0 < Λ.N := by
  have := Λ.two_le_N; omega

theorem layout_MAXI_pos (Λ : Layout) : 0 < Λ.MAXI := by
  have := Λ.two_le_N; unfold Layout.MAXI; nlinarith

theorem mul_add_lt_mul' {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    a * d + c < b * d := by
  have := Nat.mul_add_lt_mul_of_lt_of_lt hab hcd
  rwa [Nat.mul_comm d a] at this

private def packedHighBound (Λ : Layout) (R : ℕ) : ℕ :=
  8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R + 2)

/-- Bit width `r = τ + ⌈log₂ (packedHighBound Λ R)⌉` of packed variables. -/
def packedWidthR (Λ : Layout) (R : ℕ) : ℕ :=
  Λ.τ + Nat.clog 2 (packedHighBound Λ R)

private theorem packedHighBound_pos (Λ : Layout) (R : ℕ) : 0 < packedHighBound Λ R := by
  unfold packedHighBound; omega

/-- Packed bit width exceeds `Layout.variableBits` by at most `5`. -/
theorem packedWidthR_le_variableBits_add (Λ : Layout) (R : ℕ) :
    packedWidthR Λ R ≤ Λ.variableBits R + 5 := by
  have hN_pos := layout_N_pos Λ
  have hN_RB : Λ.N * Λ.RB ≤ Λ.AUX := by unfold Layout.AUX Layout.inner; omega
  have hN_kLP : Λ.N * (Λ.k * Λ.L * Λ.P) ≤ Λ.AUX := by
    have h1 : Λ.k * Λ.L * Λ.N * Λ.P ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_succ _)
    have heq : Λ.N * (Λ.k * Λ.L * Λ.P) = Λ.k * Λ.L * Λ.N * Λ.P := by ring
    unfold Layout.AUX Layout.inner; omega
  have hN_2 : Λ.N * 2 ≤ Λ.AUX := by
    have h1 : Λ.N ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) := by
      calc Λ.N = 1 * Λ.N * 1 := by ring
        _ ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    unfold Layout.AUX Layout.inner; omega
  have hN_aux : Λ.N * (7 * (Λ.k + 1) * Λ.A R) = 7 * Λ.MAXI * Λ.A R := by
    unfold Layout.MAXI; ring
  have hmul : Λ.N * packedHighBound Λ R ≤ 24 * (Λ.AUX + 7 * Λ.MAXI * Λ.A R) := by
    unfold packedHighBound
    have hexp : Λ.N * (8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R + 2)) =
        8 * (Λ.N * Λ.RB + Λ.N * (Λ.k * Λ.L * Λ.P) + Λ.N * (7 * (Λ.k + 1) * Λ.A R) +
          Λ.N * 2) := by ring
    rw [hexp, hN_aux]; omega
  have hvb := Λ.lt_two_pow_variableBits R
  have hclog := Nat.pow_clog_lt_mul (b := 2) (n := packedHighBound Λ R) one_lt_two
    (Nat.ne_of_gt (packedHighBound_pos Λ R))
  have hpow : 2 ^ packedWidthR Λ R < 2 ^ (Λ.variableBits R + 6) := by
    unfold packedWidthR
    rw [pow_add]
    change Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < 2 ^ (Λ.variableBits R + 6)
    have h1 : Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < Λ.N * (2 * packedHighBound Λ R) :=
      Nat.mul_lt_mul_of_pos_left hclog hN_pos
    have h2 : Λ.N * (2 * packedHighBound Λ R) = 2 * (Λ.N * packedHighBound Λ R) := by ring
    have h3 : 2 ^ (Λ.variableBits R + 6) = 64 * 2 ^ Λ.variableBits R := by rw [pow_add]; ring
    omega
  have hlt := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow
  omega

/-- Bit-packed variable numbering: puts the `τ`-bit time/wire index in the low `τ` bits (`% Λ.N`)
and a `poly(τ)`-bounded metadata tag in the high bits (`/ Λ.N`). -/
def packVar (Λ : Layout) (R : ℕ) (v : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  if v < Λ.AUX then
    let m := v % 8
    let q := v / 8
    if m = 0 then 0
    else if m = 1 then N * 8
    else if m = 2 then q / Λ.RB + N * (1 + 8 * (q % Λ.RB))
    else if m = 3 then (q / Λ.P) % N + N * (2 + 8 * ((q / Λ.P / N) * Λ.P + q % Λ.P))
    else if m = 4 then q % N + N * (3 + 8 * (q / N))
    else 0
  else
    let r := v - Λ.AUX
    let i := r % A
    let q := r / A
    let famIdx := q / M
    let inst := q % M
    if famIdx = 5 then
      (inst / k') % N + N * (4 + 8 * ((5 * k' + inst % k') * A + i))
    else
      inst % N + N * (5 + 8 * ((famIdx * (Λ.k + 1) + inst / N) * A + i))

private def unpackVar (Λ : Layout) (R : ℕ) (u : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  let low := u % N
  let high := u / N
  let tag := high % 8
  let p := high / 8
  if tag = 0 then p
  else if tag = 1 then 2 + 8 * (low * Λ.RB + p)
  else if tag = 2 then 3 + 8 * (((p / Λ.P) * N + low) * Λ.P + p % Λ.P)
  else if tag = 3 then 4 + 8 * (p * N + low)
  else if tag = 4 then
    let i := p % A
    let q' := p / A
    let j := q' % k'
    let famIdx := q' / k'
    Λ.AUX + (famIdx * M + (low * k' + j)) * A + i
  else
    let i := p % A
    let q' := p / A
    let hiInst := q' % (Λ.k + 1)
    let famIdx := q' / (Λ.k + 1)
    Λ.AUX + (famIdx * M + (hiInst * N + low)) * A + i

private def IsValidLayoutVar (Λ : Layout) (R v : ℕ) : Prop :=
  v = 0 ∨ v = 1 ∨
  (∃ t < Λ.N, ∃ f < Λ.RB, v = Λ.vRec t f) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, ∃ b < Λ.P, v = Λ.vArr j ℓ w b) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, v = Λ.vFlag j ℓ w) ∨
  (∃ fam : Family, fam ≠ .switch ∧ ∃ inst < Λ.count fam, ∃ i < Λ.A R, v = Λ.vAux R fam inst i)

theorem packVar_zero (Λ : Layout) (R : ℕ) : packVar Λ R 0 = 0 := by
  have hAUX : 0 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

theorem packVar_one (Λ : Layout) (R : ℕ) : packVar Λ R 1 = Λ.N * 8 := by
  have hAUX : 1 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

theorem packVar_vRec (Λ : Layout) (R : ℕ) {t f : ℕ} (ht : t < Λ.N) (hf : f < Λ.RB) :
    packVar Λ R (Λ.vRec t f) = t + Λ.N * (1 + 8 * f) := by
  have hlt := Λ.vRec_lt_AUX ht hf
  have hm : Λ.vRec t f % 8 = 2 := by unfold Layout.vRec; omega
  have hq : Λ.vRec t f / 8 = t * Λ.RB + f := by unfold Layout.vRec; omega
  have hdiv : (t * Λ.RB + f) / Λ.RB = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (layout_RB_pos Λ), Nat.div_eq_of_lt hf, add_zero]
  have hmod : (t * Λ.RB + f) % Λ.RB = f := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdiv, hmod]
  norm_num

theorem packVar_vArr (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) (hb : b < Λ.P) :
    packVar Λ R (Λ.vArr j ℓ w b) = w + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)) := by
  have hlt : Λ.vArr j ℓ w b < Λ.AUX := by
    have := Λ.arrAt_lt_AUX (j := j) (ℓ := ℓ + 1) (w := w) (b := b) hj (by omega) hw hb
    simpa [Layout.arrAt] using this
  have hm : Λ.vArr j ℓ w b % 8 = 3 := by unfold Layout.vArr; omega
  have hq : Λ.vArr j ℓ w b / 8 = ((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b := by
    unfold Layout.vArr; omega
  have hdivP : (((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b) / Λ.P = (j * Λ.L + ℓ) * Λ.N + w := by
    rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div (layout_P_pos Λ), Nat.div_eq_of_lt hb, add_zero]
  have hmodP : (((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b) % Λ.P = b := by
    rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hdivN : ((j * Λ.L + ℓ) * Λ.N + w) / Λ.N = j * Λ.L + ℓ := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_div (layout_N_pos Λ), Nat.div_eq_of_lt hw, add_zero]
  have hmodN : ((j * Λ.L + ℓ) * Λ.N + w) % Λ.N = w := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivP, hmodP, hdivN, hmodN]
  norm_num

theorem packVar_vFlag (Λ : Layout) (R : ℕ) {j ℓ w : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) :
    packVar Λ R (Λ.vFlag j ℓ w) = w + Λ.N * (3 + 8 * (j * Λ.L + ℓ)) := by
  have hlt := Λ.vFlag_lt_AUX hj hℓ hw
  have hm : Λ.vFlag j ℓ w % 8 = 4 := by unfold Layout.vFlag; omega
  have hq : Λ.vFlag j ℓ w / 8 = (j * Λ.L + ℓ) * Λ.N + w := by unfold Layout.vFlag; omega
  have hdivN : ((j * Λ.L + ℓ) * Λ.N + w) / Λ.N = j * Λ.L + ℓ := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_div (layout_N_pos Λ), Nat.div_eq_of_lt hw, add_zero]
  have hmodN : ((j * Λ.L + ℓ) * Λ.N + w) % Λ.N = w := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivN, hmodN]
  norm_num

private theorem packVar_vAux_workMove (Λ : Layout) (R : ℕ) {t j i : ℕ}
    (ht : t < Λ.N - 1) (hj : j < Λ.k) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) i) =
      t + Λ.N * (4 + 8 * ((5 * max Λ.k 1 + j) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R .workMove (t * Λ.k + j) i < Λ.AUX := by unfold Layout.vAux; omega
  have hk_pos : 0 < Λ.k := by omega
  have hk' : max Λ.k 1 = Λ.k := max_eq_left hk_pos
  have hinst : t * Λ.k + j < Λ.MAXI := by
    have h1 : t * Λ.k + j < (Λ.N - 1) * Λ.k := mul_add_lt_mul' ht hj
    have h2 : (Λ.N - 1) * Λ.k ≤ Λ.N * (Λ.k + 1) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
    unfold Layout.MAXI; omega
  have hsub : Λ.vAux R .workMove (t * Λ.k + j) i - Λ.AUX =
      (5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i := by
    dsimp only [Layout.vAux, Family.index]; omega
  have hmodA : ((5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i) % Λ.A R = i := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdivA : ((5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i) / Λ.A R =
      5 * Λ.MAXI + (t * Λ.k + j) := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R), Nat.div_eq_of_lt hi, add_zero]
  have hdivM : (5 * Λ.MAXI + (t * Λ.k + j)) / Λ.MAXI = 5 := by
    rw [Nat.mul_comm 5, Nat.mul_add_div (layout_MAXI_pos Λ), Nat.div_eq_of_lt hinst, add_zero]
  have hmodM : (5 * Λ.MAXI + (t * Λ.k + j)) % Λ.MAXI = t * Λ.k + j := by
    rw [Nat.mul_comm 5, Nat.mul_add_mod, Nat.mod_eq_of_lt hinst]
  have hdivk : (t * Λ.k + j) / Λ.k = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
  have hmodk : (t * Λ.k + j) % Λ.k = j := by
    rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have htN : t < Λ.N := by omega
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hk', hdivk, hmodk,
    Nat.mod_eq_of_lt htN]

private theorem packVar_vAux_ne_workMove (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) (hwm : fam ≠ .workMove) {inst i : ℕ}
    (hinst : inst < Λ.count fam) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R fam inst i) =
      inst % Λ.N + Λ.N * (5 + 8 * ((fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R fam inst i < Λ.AUX := by unfold Layout.vAux; omega
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have hne5 : fam.index ≠ 5 := by cases fam <;> first | decide | exact absurd rfl hwm
  have hsub : Λ.vAux R fam inst i - Λ.AUX = (fam.index * Λ.MAXI + inst) * Λ.A R + i := by
    unfold Layout.vAux; omega
  have hmodA : ((fam.index * Λ.MAXI + inst) * Λ.A R + i) % Λ.A R = i := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdivA : ((fam.index * Λ.MAXI + inst) * Λ.A R + i) / Λ.A R =
      fam.index * Λ.MAXI + inst := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R), Nat.div_eq_of_lt hi, add_zero]
  have hdivM : (fam.index * Λ.MAXI + inst) / Λ.MAXI = fam.index := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_div (layout_MAXI_pos Λ), Nat.div_eq_of_lt hM, add_zero]
  have hmodM : (fam.index * Λ.MAXI + inst) % Λ.MAXI = inst := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hne5]

private theorem add_mul_div_mod_N {Λ : Layout} {low high : ℕ} (hlow : low < Λ.N) :
    (low + Λ.N * high) / Λ.N = high ∧ (low + Λ.N * high) % Λ.N = low :=
  ⟨by rw [Nat.add_comm, Nat.mul_add_div (layout_N_pos Λ), Nat.div_eq_of_lt hlow, add_zero],
   by rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]⟩

private theorem unpackVar_packVar_vAux (Λ : Layout) (R : ℕ) {fam : Family} (hsw : fam ≠ .switch)
    {inst i : ℕ} (hinst : inst < Λ.count fam) (hi : i < Λ.A R) :
    unpackVar Λ R (packVar Λ R (Λ.vAux R fam inst i)) = Λ.vAux R fam inst i ∧
    packVar Λ R (Λ.vAux R fam inst i) / Λ.N < packedHighBound Λ R := by
  have hN0 := layout_N_pos Λ
  by_cases hwm : fam = .workMove
  · subst hwm
    change inst < (Λ.N - 1) * Λ.k at hinst
    have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
    have hk' : max Λ.k 1 = Λ.k := max_eq_left hk_pos
    have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
    have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
    have hinst_eq : inst = (inst / Λ.k) * Λ.k + inst % Λ.k := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod inst Λ.k).symm
    rw [hinst_eq, packVar_vAux_workMove Λ R ht hj hi]
    set t := inst / Λ.k; set j := inst % Λ.k; set p := (5 * max Λ.k 1 + j) * Λ.A R + i
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 4 + 8 * p) (by omega : t < Λ.N)
    have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R := mul_add_lt_mul' (by rw [hk']; omega) hi
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    have hp_mod : p % Λ.A R = i := by
      dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have hp_div : p / Λ.A R = 5 * max Λ.k 1 + j := by
      dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R),
        Nat.div_eq_of_lt hi, add_zero]
    have hq_mod : (5 * Λ.k + j) % Λ.k = j := by
      rw [Nat.mul_comm 5, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hq_div : (5 * Λ.k + j) / Λ.k = 5 := by
      rw [Nat.mul_comm 5, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
    unfold unpackVar Layout.vAux
    simp only [hdiv, hmod, show (4 + 8 * p) % 8 = 4 by omega, show (4 + 8 * p) / 8 = p by omega,
      hp_mod, hp_div, hk', hq_mod, hq_div, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
    rfl
  · rw [packVar_vAux_ne_workMove Λ R hsw hwm hinst hi]
    have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
    have hhi : inst / Λ.N < Λ.k + 1 := by rw [Nat.div_lt_iff_lt_mul hN0, Nat.mul_comm]; exact hM
    have hlo : inst % Λ.N < Λ.N := Nat.mod_lt _ hN0
    have hfam : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
    set p := (fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 5 + 8 * p) hlo
    have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R := mul_add_lt_mul' (mul_add_lt_mul' hfam hhi) hi
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    have hp_mod : p % Λ.A R = i := by
      dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have hp_div : p / Λ.A R = fam.index * (Λ.k + 1) + inst / Λ.N := by
      dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R),
        Nat.div_eq_of_lt hi, add_zero]
    have hq_mod : (fam.index * (Λ.k + 1) + inst / Λ.N) % (Λ.k + 1) = inst / Λ.N := by
      rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt hhi]
    have hq_div : (fam.index * (Λ.k + 1) + inst / Λ.N) / (Λ.k + 1) = fam.index := by
      rw [Nat.mul_comm fam.index, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hhi, add_zero]
    have hdm : inst / Λ.N * Λ.N + inst % Λ.N = inst := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod inst Λ.N
    unfold unpackVar Layout.vAux
    simp only [hdiv, hmod, show (5 + 8 * p) % 8 = 5 by omega, show (5 + 8 * p) / 8 = p by omega,
      hp_mod, hp_div, hq_mod, hq_div, hdm, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
      ↓reduceIte]

private theorem packVar_low_high_spec (Λ : Layout) (R : ℕ) {v : ℕ}
    (hv : IsValidLayoutVar Λ R v) :
    unpackVar Λ R (packVar Λ R v) = v ∧
    packVar Λ R v / Λ.N < packedHighBound Λ R ∧
    packVar Λ R v < 2 ^ packedWidthR Λ R := by
  have hN0 := layout_N_pos Λ
  have hlt_width : ∀ u, u / Λ.N < packedHighBound Λ R → u < 2 ^ packedWidthR Λ R := by
    intro u hu
    unfold packedWidthR; rw [pow_add]
    change u < Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R)
    have hdm := Nat.div_add_mod u Λ.N
    have hmod := Nat.mod_lt u hN0
    have hmul := Nat.mul_le_mul_left Λ.N (hu : u / Λ.N + 1 ≤ packedHighBound Λ R)
    rw [Nat.mul_add_one] at hmul
    exact (by omega : u < Λ.N * packedHighBound Λ R).trans_le
      (Nat.mul_le_mul_left Λ.N (Nat.le_pow_clog one_lt_two _))
  suffices h : unpackVar Λ R (packVar Λ R v) = v ∧ packVar Λ R v / Λ.N < packedHighBound Λ R from
    ⟨h.1, h.2, hlt_width _ h.2⟩
  rcases hv with rfl | rfl | ⟨t, ht, f, hf, rfl⟩ | ⟨j, hj, ℓ, hℓ, w, hw, b, hb, rfl⟩ |
    ⟨j, hj, ℓ, hℓ, w, hw, rfl⟩ | ⟨fam, hsw, inst, hinst, i, hi, rfl⟩
  · rw [packVar_zero]; exact ⟨by simp [unpackVar], by unfold packedHighBound; simp⟩
  · rw [packVar_one]
    have hdiv : Λ.N * 8 / Λ.N = 8 := Nat.mul_div_right 8 hN0
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    unfold unpackVar; simp only [hdiv, show (8 : ℕ) % 8 = 0 by decide, ↓reduceIte]
  · rw [packVar_vRec Λ R ht hf]
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 1 + 8 * f) ht
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    unfold unpackVar Layout.vRec
    simp only [hdiv, hmod, show (1 + 8 * f) % 8 = 1 by omega, show (1 + 8 * f) / 8 = f by omega,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  · rw [packVar_vArr Λ R hj hℓ hw hb]
    set p := (j * Λ.L + ℓ) * Λ.P + b
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 2 + 8 * p) hw
    have hp_lt : p < Λ.k * Λ.L * Λ.P := mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) hb
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    have hp_div : p / Λ.P = j * Λ.L + ℓ := by
      dsimp only [p]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div (layout_P_pos Λ),
        Nat.div_eq_of_lt hb, add_zero]
    have hp_mod : p % Λ.P = b := by
      dsimp only [p]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    unfold unpackVar Layout.vArr
    simp only [hdiv, hmod, show (2 + 8 * p) % 8 = 2 by omega, show (2 + 8 * p) / 8 = p by omega,
      hp_div, hp_mod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  · rw [packVar_vFlag Λ R hj hℓ hw]
    set jl := j * Λ.L + ℓ
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 3 + 8 * jl) hw
    have hjl_lt : jl < Λ.k * Λ.L * Λ.P :=
      (mul_add_lt_mul' hj hℓ).trans_le (Nat.le_mul_of_pos_right _ (layout_P_pos Λ))
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    unfold unpackVar Layout.vFlag
    simp only [hdiv, hmod, show (3 + 8 * jl) % 8 = 3 by omega, show (3 + 8 * jl) / 8 = jl by omega,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      ↓reduceIte]
    rfl
  · exact unpackVar_packVar_vAux Λ R hsw hinst hi

/-! ### Every variable in `Layout.famGates` is a valid layout variable -/

private def GateVarsValid (P : ℕ → Prop) (g : Gate) : Prop :=
  P g.out ∧ P g.a ∧ P g.b ∧ P g.c

private theorem gateVarsValid_mem_clause {P : ℕ → Prop} {g : Gate} (hv : GateVarsValid P g)
    {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) : P l.1 := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    all_goals first | exact hv.1 | exact hv.2.1 | exact hv.2.2.1 | exact hv.2.2.2

private theorem gateVarsValid_eqGadget {P : ℕ → Prop} {β tt : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 2 * ps.length, P (β + i)) :
    ∀ g ∈ eqGadget β tt ps, GateVarsValid P g := by
  intro g hg
  simp only [eqGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, hβ _ (by omega), h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 2 * i - 1 = β + (2 * i - 1) by omega]; exact hβ _ (by omega)

private theorem gateVarsValid_ltGadget {P : ℕ → Prop} {β ff : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (hff : P ff) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 5 * ps.length, P (β + i)) :
    ∀ g ∈ ltGadget β ff ps, GateVarsValid P g := by
  intro g hg
  simp only [ltGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ := hg
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, h0, h0⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.2, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hβ _ (by omega), ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact hff
    · rw [show β + 5 * i - 1 = β + (5 * i - 1) by omega]; exact hβ _ (by omega)
  · exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), h0⟩

private theorem gateVarsValid_addGadget {P : ℕ → Prop} {β tt vP vQ : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hP : P vP) (hQ : P vQ) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 9 * ps.length, P (β + i)) :
    ∀ g ∈ addGadget β tt vP vQ ps, GateVarsValid P g := by
  intro g hg
  simp only [addGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hp := hps _ (List.getD_mem (0, 0) hi)
  have hβk (k : ℕ) (hk : k < 9) : P (β + 9 * i + k) := by
    rw [Nat.add_assoc]; exact hβ (9 * i + k) (by omega)
  have hprev (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : P (if i = 0 then tt else β + 9 * i - d) := by
    split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - d = β + (9 * i - d) by omega]; exact hβ _ (by omega)
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hβ _ (by omega), hp.1, hprev 8 (by omega) (by omega), h0⟩
  · exact ⟨hβk 1 (by omega), hp.1, hprev 8 (by omega) (by omega), h0⟩
  · exact ⟨hβk 2 (by omega), hp.1, h0, h0⟩
  · exact ⟨hβk 3 (by omega), hp.1, hprev 5 (by omega) (by omega), h0⟩
  · exact ⟨hβk 4 (by omega), hβk 2 (by omega), hprev 5 (by omega) (by omega), h0⟩
  · exact ⟨hβk 5 (by omega), hβk 3 (by omega), hp.1, hQ⟩
  · exact ⟨hβk 6 (by omega), hβ _ (by omega), hβk 5 (by omega), hP⟩
  · exact ⟨hβk 7 (by omega), hp.2, hβk 6 (by omega), h0⟩
  · exact ⟨hβk 8 (by omega), hprev 1 (by omega) (by omega), hβk 7 (by omega), h0⟩

private theorem gateVarsValid_matchGadget {P : ℕ → Prop} {β tt : ℕ} {lits : List (ℕ × Bool)}
    (h0 : P 0) (htt : P tt) (hl : ∀ l ∈ lits, P l.1)
    (hβ : ∀ i < 2 * lits.length, P (β + i)) :
    ∀ g ∈ matchGadget β tt lits, GateVarsValid P g := by
  intro g hg
  simp only [matchGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · exact ⟨hβ _ (by omega), hl _ (List.getD_mem (0, true) hi), h0, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hi0
      · exact htt
      · rw [show β + 2 * i - 1 = β + (2 * i - 1) by omega]; exact hβ _ (by omega)
    · dsimp only; split_ifs
      · exact hl _ (List.getD_mem (0, true) hi)
      · exact hβ _ (by omega)

private theorem gateVarsValid_tableGadget {P : ℕ → Prop} {β tt ff w : ℕ}
    {pats : List (List (ℕ × Bool))}
    (h0 : P 0) (htt : P tt) (hff : P ff)
    (hpats : ∀ π ∈ pats, π.length = w ∧ ∀ l ∈ π, P l.1)
    (hβ : ∀ i < 2 * w * pats.length + pats.length, P (β + i)) :
    ∀ g ∈ tableGadget β tt ff w pats, GateVarsValid P g := by
  intro g hg
  simp only [tableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨r, hr, hg⟩ | ⟨r, hr, rfl⟩
  · have hπ := hpats _ (List.getD_mem [] hr)
    refine gateVarsValid_matchGadget h0 htt hπ.2 (fun i hi => ?_) g hg
    rw [Nat.add_assoc]
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by
      calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
        _ ≤ 2 * w * pats.length := Nat.mul_le_mul_left _ hr
    exact hβ _ (by rw [hπ.1] at hi; omega)
  · refine ⟨by rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hr0
      · exact hff
      · rw [show β + 2 * w * pats.length + r - 1 = β + (2 * w * pats.length + r - 1) by omega]
        exact hβ _ (by omega)
    · have hπ := hpats _ (List.getD_mem [] hr)
      dsimp only [matchOut]
      split_ifs with hlen0
      · exact htt
      · rw [show β + 2 * w * r + 2 * (pats.getD r []).length - 1 =
          β + (2 * w * r + 2 * (pats.getD r []).length - 1) by omega]
        have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by
          calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
            _ ≤ 2 * w * pats.length := Nat.mul_le_mul_left _ hr
        exact hβ _ (by rw [hπ.1]; omega)

private theorem isValidLayoutVar_pay0 (Λ : Layout) (R : ℕ) {j t b : ℕ}
    (hj : j < Λ.k) (ht : t < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.pay0 j t b) := by
  have hW_pos : 0 < Λ.W := by unfold Layout.W Layout.τ; omega
  have hpos : Λ.offPos j + (Λ.W - 1) < Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  have htape : Λ.offTape j + 7 < Λ.RB := by unfold Layout.offTape Layout.RB Layout.C; omega
  unfold Layout.pay0 Layout.vTT Layout.vFF
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))

private theorem isValidLayoutVar_arrAt (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ}
    (hj : j < Λ.k) (hℓ : ℓ ≤ Λ.L) (hw : w < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.arrAt j ℓ w b) := by
  unfold Layout.arrAt
  split_ifs with h0
  · exact isValidLayoutVar_pay0 Λ R hj hw hb
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ℓ - 1, by omega, w, hw, b, hb, rfl⟩)))

private theorem isValidLayoutVar_fieldLits (Λ : Layout) (R : ℕ) {t off : ℕ} {bs : List Bool}
    (ht : t < Λ.N) (hoff : off + bs.length ≤ Λ.RB) :
    ∀ l ∈ Λ.fieldLits t off bs, IsValidLayoutVar Λ R l.1 := by
  intro l hl
  simp only [Layout.fieldLits, List.mem_map, List.mem_range] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact Or.inr (Or.inr (Or.inl ⟨t, ht, off + i, by omega, rfl⟩))

private theorem isValidLayoutVar_vAux_add (Λ : Layout) (R : ℕ) {fam : Family} (hsw : fam ≠ .switch)
    {inst : ℕ} (hinst : inst < Λ.count fam) (i : ℕ) (hi : i < Λ.A R) :
    IsValidLayoutVar Λ R (Λ.vAux R fam inst 0 + i) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fam, hsw, inst, hinst, i, hi, ?_⟩))))
  unfold Layout.vAux; omega

private theorem gateVarsValid_famGates_sorted (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) {inst : ℕ} (hinst : inst < Λ.count .sorted) :
    ∀ g ∈ Λ.famGates D X .sorted inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length; set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl; have h1 : P 1 := Or.inr (Or.inl rfl)
  have hN0 := layout_N_pos Λ
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have hv := isValidLayoutVar_vAux_add Λ R (fam := .sorted) (by decide) hinst
  change inst < Λ.k * Λ.N at hinst
  have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul hN0).2 hinst
  have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ hN0
  intro g hg
  unfold Layout.famGates Layout.famDefs Layout.famCons at hg
  by_cases h0u : inst % Λ.N = 0
  · simp only [h0u, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | (rfl | rfl)
    · exact ⟨by simpa using hv 0 (by omega),
        isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0, h0⟩
    · exact ⟨hv 1 (by omega), isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0, h0⟩
    · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
    · exact ⟨h0, hv 1 (by omega), h0, h0⟩
  · simp only [h0u, ↓reduceIte, List.mem_append] at hg
    have hpair (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, P p.1 ∧ P p.2) := hl
    have hkp : ∀ p ∈ Λ.keyPairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := by
      intro p hp; simp only [Layout.keyPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega),
        isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega)⟩
    have hsp : ∀ p ∈ Λ.samePairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := by
      intro p hp; simp only [Layout.samePairs, List.mem_map, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega),
        isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega)⟩
    rcases hg with ((hg | hg) | hg) | hg
    · refine gateVarsValid_ltGadget h0 h1 hkp (fun i hi => hv i ?_) g hg
      simp only [Layout.keyPairs, List.length_map, List.length_range] at hi; omega
    · refine gateVarsValid_eqGadget h0 h0 hsp (fun i hi => ?_) g hg
      simp only [Layout.samePairs, List.length_map, List.length_range] at hi
      rw [Nat.add_assoc]; exact hv _ (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨by rw [Nat.add_assoc]; exact hv _ (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0⟩
      · exact ⟨by rw [Nat.add_assoc, Nat.add_assoc]; exact hv _ (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      have hltOut : P (ltOut (Λ.vAux R .sorted inst 0) Layout.vFF (Λ.τ + Λ.W)) := by
        unfold ltOut; split_ifs
        · exact h1
        · rw [show Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) - 1 =
            Λ.vAux R .sorted inst 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
          exact hv _ (by omega)
      have heqOut : P (eqOut (Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W)) Layout.vTT Λ.W) := by
        unfold eqOut; split_ifs
        · exact h0
        · rw [show Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
            Λ.vAux R .sorted inst 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
          exact hv _ (by omega)
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact ⟨h0, hltOut, h0, h0⟩
      · exact ⟨h0, heqOut, by rw [Nat.add_assoc]; exact hv _ (by omega), h0⟩
      · exact ⟨h0, heqOut, by rw [Nat.add_assoc, Nat.add_assoc]; exact hv _ (by omega), h0⟩
      · exact ⟨h0, isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega), heqOut, h0⟩
      · exact ⟨h0, isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega), heqOut, h0⟩

private theorem gateVarsValid_matchFamily {Λ : Layout} {R : ℕ} {fam : Family} (hsw : fam ≠ .switch)
    {inst : ℕ} (hinst : inst < Λ.count fam) {lits : List (ℕ × Bool)}
    (hlits : ∀ l ∈ lits, IsValidLayoutVar Λ R l.1) (hlen : 2 * lits.length ≤ Λ.A R) :
    ∀ g ∈ matchGadget (Λ.vAux R fam inst 0) Layout.vTT lits ++
      [Gate.mk .assert 0 (matchOut (Λ.vAux R fam inst 0) Layout.vTT lits.length) 0 0],
      GateVarsValid (IsValidLayoutVar Λ R) g := by
  have h0 : IsValidLayoutVar Λ R 0 := Or.inl rfl
  have hv := isValidLayoutVar_vAux_add Λ R hsw hinst
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact gateVarsValid_matchGadget h0 h0 hlits (fun i hi => hv i (by omega)) g hg
  · simp only [List.mem_singleton] at hg; subst hg
    refine ⟨h0, ?_, h0, h0⟩
    unfold matchOut; split_ifs with hm
    · exact h0
    · rw [show Λ.vAux R fam inst 0 + 2 * lits.length - 1 =
        Λ.vAux R fam inst 0 + (2 * lits.length - 1) by omega]
      exact hv _ (by omega)

private theorem gateVarsValid_famGates_step (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {inst : ℕ} (hinst : inst < Λ.count .step) :
    ∀ g ∈ Λ.famGates D X .step inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length; set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl; have h1 : P 1 := Or.inr (Or.inl rfl)
  have hN := Λ.two_le_N; have hC := Λ.C_le_RB
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have hv := isValidLayoutVar_vAux_add Λ R (fam := .step) (by decide) hinst
  change inst < Λ.N - 1 at hinst
  have hpats : ∀ π ∈ Λ.stepPats D inst, π.length = 2 * Λ.C ∧ ∀ l ∈ π, P l.1 := by
    intro π hπ; simp only [Layout.stepPats, List.mem_map] at hπ
    obtain ⟨bs, -, rfl⟩ := hπ
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_map, List.mem_range] at hl; obtain ⟨i, hi, rfl⟩ := hl
    dsimp only; split_ifs
    · exact Or.inr (Or.inr (Or.inl ⟨inst, by omega, i, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨inst + 1, by omega, i - Λ.C, by omega, rfl⟩))
  have hplen : (Λ.stepPats D inst).length = R := by simp [Layout.stepPats, R]
  have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact gateVarsValid_tableGadget h0 h0 h1 hpats
      (fun i hi => hv i (by rw [hplen, hmul] at hi; omega)) g hg
  · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
    refine ⟨h0, ?_, h0, h0⟩; unfold tableOut; split_ifs
    · exact h1
    · rw [show Λ.vAux R .step inst 0 + 2 * (2 * Λ.C) * (Λ.stepPats D inst).length +
          (Λ.stepPats D inst).length - 1 =
        Λ.vAux R .step inst 0 + (2 * (2 * Λ.C) * (Λ.stepPats D inst).length +
          (Λ.stepPats D inst).length - 1) by omega]
      exact hv _ (by rw [hplen, hmul]; omega)

private theorem gateVarsValid_famGates_workMove (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) {inst : ℕ} (hinst : inst < Λ.count .workMove) :
    ∀ g ∈ Λ.famGates D X .workMove inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length; set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl
  have hN := Λ.two_le_N; have hC := Λ.C_le_RB
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have hv := isValidLayoutVar_vAux_add Λ R (fam := .workMove) (by decide) hinst
  change inst < (Λ.N - 1) * Λ.k at hinst
  have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
  have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
  have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
  have hpos : Λ.offPos (inst % Λ.k) + Λ.W ≤ Λ.RB := by
    have : Λ.W * (inst % Λ.k) + Λ.W ≤ Λ.W * Λ.k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  have htape : Λ.offTape (inst % Λ.k) + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hps : ∀ p ∈ Λ.posPairs (inst / Λ.k) (inst % Λ.k), P p.1 ∧ P p.2 := by
    intro p hp; simp only [Layout.posPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩)),
      Or.inr (Or.inr (Or.inl ⟨inst / Λ.k + 1, by omega, _, by omega, rfl⟩))⟩
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · refine gateVarsValid_addGadget h0 h0
      (Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩)))
      (Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩)))
      hps (fun i hi => hv i ?_) g hg
    simp only [Layout.posPairs, List.length_map, List.length_range] at hi; omega
  · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
    refine ⟨h0, ?_, h0, h0⟩; unfold addOut; split_ifs
    · exact h0
    · rw [show Λ.vAux R .workMove inst 0 + 9 * Λ.W - 1 =
        Λ.vAux R .workMove inst 0 + (9 * Λ.W - 1) by omega]
      exact hv _ (by omega)

private theorem gateVarsValid_famGates (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) {fam : Family} {inst : ℕ} (hinst : inst < Λ.count fam) :
    ∀ g ∈ Λ.famGates D X fam inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length; set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl; have h1 : P 1 := Or.inr (Or.inl rfl)
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  intro g hg
  cases fam with
  | consts =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .consts) (by decide) hinst
    simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simpa using hv 0 (by omega), h1, h0, h0⟩
    · exact ⟨h0, h0, h0, h0⟩
    · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
  | init =>
    have hlits : ∀ l ∈ Λ.initLits D, P l.1 := by
      intro l hl
      simp only [Layout.initLits, List.mem_append, List.mem_flatMap, List.mem_range] at hl
      rcases hl with (hl | ⟨j, hj, hl⟩) | hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega) (by rw [hD.q0]; omega) l hl
      · have hoff : Λ.offPos j + Λ.W ≤ Λ.RB := by
          have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
          unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
        exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [BitString.length_lowBits]; exact hoff) l hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [Layout.length_two]; omega) l hl
    have hlen : (Λ.initLits D).length = Λ.S + Λ.k * Λ.W + 2 := by
      simp only [Layout.initLits, List.length_append, Layout.length_fieldLits, Layout.length_two,
        hD.q0]
      have hfm : ((List.range Λ.k).flatMap fun j =>
          Λ.fieldLits 0 (Λ.offPos j) (BitString.lowBits Λ.W Λ.N)).length = Λ.k * Λ.W := by
        induction Λ.k with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Layout.length_fieldLits, BitString.length_lowBits,
            Nat.succ_mul]
      omega
    exact gateVarsValid_matchFamily (by decide) hinst hlits (by omega) g hg
  | final =>
    have hlits : ∀ l ∈ Λ.finalLits D, P l.1 := by
      intro l hl; simp only [Layout.finalLits, List.mem_append] at hl
      rcases hl with hl | hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega) (by rw [hD.halt]; omega) l hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [Layout.length_two]; omega) l hl
    have hlen : (Λ.finalLits D).length = Λ.S + 2 := by
      simp only [Layout.finalLits, List.length_append, Layout.length_fieldLits, Layout.length_two,
        hD.halt]
    exact gateVarsValid_matchFamily (by decide) hinst hlits (by omega) g hg
  | step => exact gateVarsValid_famGates_step Λ D X hinst g hg
  | inSym =>
    have hlits : ∀ l ∈ Λ.inSymLits X inst, P l.1 :=
      isValidLayoutVar_fieldLits Λ R hinst (by simp only [Layout.length_two]; omega)
    have hlen : (Λ.inSymLits X inst).length = 2 := by simp [Layout.inSymLits]
    exact gateVarsValid_matchFamily (by decide) hinst hlits (by omega) g hg
  | workMove => exact gateVarsValid_famGates_workMove Λ D X hinst g hg
  | sorted => exact gateVarsValid_famGates_sorted Λ D X hinst g hg
  | switch =>
    change inst < Λ.k * Λ.L * Λ.N * Λ.P at hinst
    have hP0 := layout_P_pos Λ; have hL0 := layout_L_pos Λ
    have hb : inst % Λ.P < Λ.P := Nat.mod_lt _ hP0
    have h1i : inst / Λ.P < Λ.k * Λ.L * Λ.N := (Nat.div_lt_iff_lt_mul hP0).2 hinst
    have hw : inst / Λ.P % Λ.N < Λ.N := Nat.mod_lt _ hN0
    have h2i : inst / Λ.P / Λ.N < Λ.k * Λ.L := (Nat.div_lt_iff_lt_mul hN0).2 h1i
    have hℓ : inst / Λ.P / Λ.N % Λ.L < Λ.L := Nat.mod_lt _ hL0
    have hj : inst / Λ.P / Λ.N / Λ.L < Λ.k := (Nat.div_lt_iff_lt_mul hL0).2 h2i
    simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
      List.mem_singleton] at hg
    subst hg
    exact ⟨isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L + 1) (by omega) hw hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega)
        (partner_lt (Λ.expo_lt hℓ) hw) hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega) hw hb,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, hj, _, hℓ, _, lt_of_le_of_lt (low_le _ _) hw, rfl⟩))))⟩

private theorem isValidLayoutVar_of_mem_clauseAt (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D X i) : IsValidLayoutVar Λ D.pairs.length l.1 := by
  unfold Layout.clauseAt Layout.blockClause at hl
  split_ifs at hl with hc hb
  · rw [Layout.countAt_index] at hc
    rw [Layout.famGatesAt_index] at hl
    exact gateVarsValid_mem_clause
      (gateVarsValid_famGates Λ D X hD (by omega : i / 4 < Λ.count .switch) _
        (List.getD_mem default Nat.one_pos)) hl
  · obtain ⟨hinst, hj⟩ := hb
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hinst)
    rw [← hfam, Λ.countAt_index fam] at hinst
    rw [← hfam, Layout.famGatesAt_index] at hj hl
    exact gateVarsValid_mem_clause
      (gateVarsValid_famGates Λ D X hD hinst _ (List.getD_mem default hj)) hl
  · simp only [Layout.tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact Or.inl rfl

/-! ### Packed `PolySuccinctReduction` and satisfiability equivalence -/

/-- Packed `i`-th clause of `Layout.clauseAt` under `packVar`. -/
@[expose] def packedClauseAt (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) (i : ℕ) :
    Clause ℕ :=
  (Λ.clauseAt D X i).relabel (packVar Λ D.pairs.length)

/-- Bit-packed CNF formula matching `Layout.formula` up to `packVar` relabeling. -/
@[expose] def packedFormula (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) : CNF ℕ :=
  (List.range (2 ^ Λ.addressBits D.pairs.length)).map (packedClauseAt Λ D X)

private theorem eval_packedFormula_eq (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (a : ℕ → Bool) :
    (packedFormula Λ D X).eval a = (Λ.formula D X).eval (a ∘ packVar Λ D.pairs.length) := by
  rw [Bool.eq_iff_iff, packedFormula, Layout.formula, CNF.eval_map_eq_true_iff,
    CNF.eval_map_eq_true_iff]
  exact forall₂_congr fun i _ => by simp only [packedClauseAt, Clause.eval_relabel]

/-- Satisfiability equivalence between `packedFormula` and `Layout.formula`. -/
theorem satisfiable_packedFormula_iff (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) :
    (packedFormula Λ D X).Satisfiable ↔ (Λ.formula D X).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    rw [eval_packedFormula_eq] at ha
    exact ⟨a ∘ packVar Λ D.pairs.length, ha⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ unpackVar Λ D.pairs.length, ?_⟩
    rw [eval_packedFormula_eq, ← hσ]
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
    rw [Layout.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hval := isValidLayoutVar_of_mem_clauseAt Λ D X hD hvs
    simp only [Function.comp_apply, (packVar_low_high_spec Λ D.pairs.length hval).1]

/-! ### Polynomial-time certificates for `packedWidthR`, `packVar`, and `packedClauseAt` -/

section PackedPolyTime

attribute [local irreducible] encUnary encNat encBool

/-- Polynomial-time certificate for `schedule (spec.layout x).τ`. -/
theorem computableInPolyTime_layout_schedule (spec : PackedSpec) :
    ComputableInPolyTime (fun x => schedule (spec.layout x).τ)
      encBits (encList (encProd encUnary encUnary)) := by
  have hsch_eq : ∀ τ : ℕ, schedule τ = (List.range τ).flatMap fun d =>
      ((List.range (d + 1)).reverse.map fun e => (d + 1, e)) := by
    intro τ; induction τ with
    | zero => rfl
    | succ τ ih =>
      rw [schedule, ih, List.range_succ (n := τ), List.flatMap_append]; simp [List.range_succ]
  have h : ComputableInPolyTime
      (fun x => (List.range (spec.layout x).τ).flatMap fun d =>
        (List.range (d + 1)).reverse.map fun e => (d + 1, e))
      encBits (encList (encProd encUnary encUnary)) := by
    unfold PackedSpec.layout Layout.τ; polytime
  simpa only [← hsch_eq] using h

/-- Polynomial-time certificate for `(spec.layout x).L`. -/
theorem computableInPolyTime_layout_L (spec : PackedSpec) :
    ComputableInPolyTime (fun x => (spec.layout x).L) encBits encUnary :=
  ((ComputableInPolyTime.length (encProd encUnary encUnary)).comp
    (computableInPolyTime_layout_schedule spec)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_layout_A_unary (spec : PackedSpec) :
    ComputableInPolyTime (fun x => (spec.layout x).A spec.D.pairs.length) encBits encUnary := by
  let R := spec.D.pairs.length
  let C := spec.S + 8 + 8 * spec.k
  have hτ : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary := by
    simp only [Layout.τ, PackedSpec.layout]; polytime
  have hW : ComputableInPolyTime (fun x : List Bool => (spec.layout x).W) encBits encUnary := by
    simp only [Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have h1 : ComputableInPolyTime
      (fun x : List Bool => 2 * (spec.S + spec.k * (spec.layout x).W + 2) + 4 * C * R + R + 4)
      encBits encUnary := by
    clear hτ; polytime
  have h2 : ComputableInPolyTime
      (fun x : List Bool =>
        9 * (spec.layout x).W + 5 * ((spec.layout x).τ + (spec.layout x).W) +
          2 * (spec.layout x).W + 4) encBits encUnary := by
    clear h1; polytime
  exact (ComputableInPolyTime.unary_add' h1 h2).of_enc_eq fun x =>
    congrArg encUnary (by simp only [Layout.A, Layout.C, PackedSpec.layout, R, C]; omega)

private theorem computableInPolyTime_packedHighBound (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encNat := by
  have hL : ComputableInPolyTime (fun x => (spec.layout x).L) encBits encUnary :=
    computableInPolyTime_layout_L spec
  have hRB : ComputableInPolyTime (fun x => (spec.layout x).RB) encBits encUnary := by
    simp only [Layout.RB, Layout.C, Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have hP : ComputableInPolyTime (fun x => (spec.layout x).P) encBits encUnary := by
    simp only [Layout.P, Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have hA : ComputableInPolyTime (fun x => (spec.layout x).A spec.D.pairs.length)
      encBits encUnary := computableInPolyTime_layout_A_unary spec
  have hu : ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encUnary := by
    change ComputableInPolyTime
      (fun x => 8 * ((spec.layout x).RB + spec.k * (spec.layout x).L * (spec.layout x).P +
        7 * (spec.k + 1) * (spec.layout x).A spec.D.pairs.length + 2)) encBits encUnary
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp hu

/-- Polynomial-time certificate for `packedWidthR`. -/
theorem computableInPolyTime_packedWidthR (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedWidthR (spec.layout x) spec.D.pairs.length)
      encBits encUnary := by
  have hclog : ComputableInPolyTime
      (fun x => Nat.clog 2 (packedHighBound (spec.layout x) spec.D.pairs.length))
      encBits encUnary :=
    ComputableInPolyTime.binary_clog_two.comp (computableInPolyTime_packedHighBound spec)
  have hτ : ComputableInPolyTime (fun x => (spec.layout x).τ) encBits encUnary := by
    unfold PackedSpec.layout Layout.τ; polytime
  exact (ComputableInPolyTime.unary_add' hτ hclog).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `packVar`. -/
theorem computableInPolyTime_packVar (spec : PackedSpec) :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
        packVar (spec.layout p.1) spec.D.pairs.length p.2)
      (encProd encBits encNat) encNat := by
  let In := List Bool × ℕ
  let encIn := encProd encBits encNat
  have hL : ComputableInPolyTime (fun p : In => (spec.layout p.1).L) encIn encUnary :=
    ((computableInPolyTime_layout_L spec).comp (ComputableInPolyTime.fst _ _)).of_enc_eq
      fun _ => rfl
  have hN : ComputableInPolyTime (fun p : In => (spec.layout p.1).N) encIn encNat := by
    have hτ : ComputableInPolyTime (fun p : In => (spec.layout p.1).τ) encIn encUnary := by
      unfold PackedSpec.layout Layout.τ; polytime
    exact (ComputableInPolyTime.binary_two_pow.comp hτ).of_enc_eq fun _ => rfl
  have hRB : ComputableInPolyTime (fun p : In => (spec.layout p.1).RB) encIn encNat := by
    have hu : ComputableInPolyTime (fun p : In => (spec.layout p.1).RB) encIn encUnary := by
      unfold PackedSpec.layout Layout.RB Layout.C Layout.W Layout.τ; polytime
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have hP : ComputableInPolyTime (fun p : In => (spec.layout p.1).P) encIn encNat := by
    have hu : ComputableInPolyTime (fun p : In => (spec.layout p.1).P) encIn encUnary := by
      unfold PackedSpec.layout Layout.P Layout.W Layout.τ; polytime
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have hA : ComputableInPolyTime (fun p : In => (spec.layout p.1).A spec.D.pairs.length)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (((computableInPolyTime_layout_A_unary spec).comp
        (ComputableInPolyTime.fst encBits encNat)).of_enc_eq fun _ => rfl)
  have hM : ComputableInPolyTime (fun p : In => (spec.layout p.1).MAXI) encIn encNat := by
    clear hL hRB hP hA
    simp only [Layout.MAXI, PackedSpec.layout]; polytime
  have hAUX : ComputableInPolyTime (fun p : In => (spec.layout p.1).AUX) encIn encNat := by
    have hLB : ComputableInPolyTime (fun p : In => (spec.layout p.1).L) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp hL
    clear hL hA hM
    simp only [Layout.AUX, Layout.inner, PackedSpec.layout]; polytime
  have hbranchLT : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1; let m := p.2 % 8; let q := p.2 / 8
        if m = 0 then 0 else if m = 1 then Λ.N * 8
        else if m = 2 then q / Λ.RB + Λ.N * (1 + 8 * (q % Λ.RB))
        else if m = 3 then (q / Λ.P) % Λ.N + Λ.N * (2 + 8 * ((q / Λ.P / Λ.N) * Λ.P + q % Λ.P))
        else if m = 4 then q % Λ.N + Λ.N * (3 + 8 * (q / Λ.N)) else 0) encIn encNat := by
    clear hL hA hM hAUX; polytime
  have hbranchGE : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1; let A := Λ.A spec.D.pairs.length; let k' := max spec.k 1
        let r := p.2 - Λ.AUX; let i := r % A; let q := r / A
        let famIdx := q / Λ.MAXI; let inst := q % Λ.MAXI
        if famIdx = 5 then (inst / k') % Λ.N + Λ.N * (4 + 8 * ((5 * k' + inst % k') * A + i))
        else inst % Λ.N + Λ.N * (5 + 8 * ((famIdx * (spec.k + 1) + inst / Λ.N) * A + i)))
      encIn encNat := by
    clear hL hRB hP hbranchLT
    let k' := max spec.k 1
    have hr : ComputableInPolyTime (fun p : In => p.2 - (spec.layout p.1).AUX) encIn encNat := by
      clear hN hA hM; polytime
    have hi : ComputableInPolyTime
        (fun p : In => (p.2 - (spec.layout p.1).AUX) % (spec.layout p.1).A spec.D.pairs.length)
        encIn encNat := by clear hN hM hAUX; polytime
    have hq : ComputableInPolyTime
        (fun p : In => (p.2 - (spec.layout p.1).AUX) / (spec.layout p.1).A spec.D.pairs.length)
        encIn encNat := by clear hN hM hAUX hi; polytime
    have hfam : ComputableInPolyTime
        (fun p : In =>
          ((p.2 - (spec.layout p.1).AUX) / (spec.layout p.1).A spec.D.pairs.length) /
            (spec.layout p.1).MAXI) encIn encNat := by clear hN hA hAUX hr hi; polytime
    have hinst : ComputableInPolyTime
        (fun p : In =>
          ((p.2 - (spec.layout p.1).AUX) / (spec.layout p.1).A spec.D.pairs.length) %
            (spec.layout p.1).MAXI) encIn encNat := by clear hN hA hAUX hr hi hfam; polytime
    have hb1 : ComputableInPolyTime
        (fun p : In =>
          let Λ := spec.layout p.1; let A := Λ.A spec.D.pairs.length
          let r := p.2 - Λ.AUX; let inst := (r / A) % Λ.MAXI
          (inst / k') % Λ.N + Λ.N * (4 + 8 * ((5 * k' + inst % k') * A + r % A)))
        encIn encNat := by clear hM hAUX hr hq hfam; polytime
    have hb2 : ComputableInPolyTime
        (fun p : In =>
          let Λ := spec.layout p.1; let A := Λ.A spec.D.pairs.length
          let r := p.2 - Λ.AUX; let q := r / A
          let famIdx := q / Λ.MAXI; let inst := q % Λ.MAXI
          inst % Λ.N + Λ.N * (5 + 8 * ((famIdx * (spec.k + 1) + inst / Λ.N) * A + r % A)))
        encIn encNat := by clear hM hAUX hr hq hb1; polytime
    clear hN hA hM hAUX hr hi hq hinst
    polytime
  exact ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _) hAUX).ite
    hbranchLT hbranchGE).of_enc_eq fun p => congrArg encNat (by
      dsimp only [packVar]
      by_cases h : p.2 < (spec.layout p.1).AUX
      · simp only [h, decide_true, ↓reduceIte]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl)

/-- Polynomial-time certificates for `packedClauseAt` on both the real input `x` and blank input. -/
theorem computableInPolyTime_packedClauseAt_both (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2)
      (encProd encBits encNat) (encClause encNat) ∧
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (fun _ => none) p.2)
      (encProd encBits encNat) (encClause encNat) := by
  let R := spec.D.pairs.length
  have hκX : ComputableInPolyTime (fun x : List Bool => x.length + spec.κ) encBits encUnary := by
    polytime
  have hpv := computableInPolyTime_packVar spec
  have hpackArg : ComputableInPolyTime
      (fun q : List Bool × (ℕ × Bool) => (q.1, q.2.1))
      (encProd encBits (encProd encNat encBool)) (encProd encBits encNat) := by polytime
  have hpackLit : ComputableInPolyTime
      (fun q : List Bool × (ℕ × Bool) => (packVar (spec.layout q.1) R q.2.1, q.2.2))
      (encProd encBits (encProd encNat encBool)) (encProd encNat encBool) :=
    ((hpv.comp hpackArg).prod (by polytime)).of_enc_eq fun _ => rfl
  have hrelabel : ComputableInPolyTime
      (fun q : List Bool × Clause ℕ => q.2.relabel (packVar (spec.layout q.1) R))
      (encProd encBits (encClause encNat)) (encClause encNat) :=
    (ComputableInPolyTime.mapWith hpackLit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  have hcl_real := Layout.computableInPolyTime_clauseAt spec.k spec.S spec.D hκX
  have hnoneArg : ComputableInPolyTime
      (fun p : List Bool × ℕ => ((p.1.length + spec.κ, p.2), (none : Option Bool)))
      (encProd encBits encNat)
      (encProd (encProd encUnary encNat) (encOption encBool)) := by polytime
  have hcl_none : ComputableInPolyTime
      (fun p : List Bool × ℕ => (spec.layout p.1).clauseAt spec.D (fun _ => none) p.2)
      (encProd encBits encNat) (encClause encNat) :=
    ((Layout.computableInPolyTime_clauseAt_symbol spec.k spec.S spec.D).comp hnoneArg).of_enc_eq
      fun _ => rfl
  exact ⟨(hrelabel.comp ((ComputableInPolyTime.fst _ _).prod hcl_real)).of_enc_eq fun _ => rfl,
    (hrelabel.comp ((ComputableInPolyTime.fst _ _).prod hcl_none)).of_enc_eq fun _ => rfl⟩

end PackedPolyTime

private theorem packedSpec_clause_lt (spec : PackedSpec) (x : List Bool) (i : ℕ) (l : ℕ × Bool)
    (hl : l ∈ packedClauseAt (spec.layout x) spec.D (x[·]?) i) :
    l.1 < 2 ^ packedWidthR (spec.layout x) spec.D.pairs.length := by
  simp only [packedClauseAt, Clause.relabel, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  have hval := isValidLayoutVar_of_mem_clauseAt (spec.layout x) spec.D (x[·]?)
    (spec.fits x.length) hl₀
  exact (packVar_low_high_spec (spec.layout x) spec.D.pairs.length hval).2.2

private theorem packedSpec_variableBits_le (spec : PackedSpec) (x : List Bool) :
    packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + 5 * Nat.log 2 (x.length + 2) +
        ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
          (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5) := by
  have h1 := packedWidthR_le_variableBits_add (spec.layout x) spec.D.pairs.length
  have h2 :=
    (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec x.length
  dsimp only [PackedSpec.layout] at h1 ⊢
  omega

/-- Bit-packed quasilinear `PolySuccinctReduction` derived from `spec`. -/
noncomputable def PackedSpec.toReduction {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable) :
    PolySuccinctReduction H :=
  { addressBits := fun x => (spec.layout x).addressBits spec.D.pairs.length
    variableBits := fun x => packedWidthR (spec.layout x) spec.D.pairs.length
    clause := fun p => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2
    slack :=
      (Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
        (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5
    addressBits_polyTime :=
      Layout.computableInPolyTime_addressBits spec.k spec.S spec.D.pairs.length (by polytime)
    variableBits_polyTime := computableInPolyTime_packedWidthR spec
    clause_polyTime := (computableInPolyTime_packedClauseAt_both spec).1
    length_clause := fun x i => by
      simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
    clause_lt := packedSpec_clause_lt spec
    addressBits_le := fun x =>
      ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec
        x.length).trans (by omega)
    variableBits_le := packedSpec_variableBits_le spec
    mem_iff := hH_iff }

/-- `variableBits` of `PackedSpec.toReduction` equals `packedWidthR`. -/
theorem PackedSpec.toReduction_variableBits {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (x : List Bool) :
    (spec.toReduction hH_iff).variableBits x =
      packedWidthR (spec.layout x) spec.D.pairs.length := by rfl

/-- `formula` of `PackedSpec.toReduction` equals `packedFormula`. -/
theorem PackedSpec.toReduction_formula {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (x : List Bool) :
    (spec.toReduction hH_iff).formula x = packedFormula (spec.layout x) spec.D (x[·]?) := by rfl

/-! ### Shift-equivariance of repeating gate families -/

/-- Relabel all four wire indices of a `Gate` by `f`. -/
def gateMapVars (f : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, f g.out, f g.a, f g.b, f g.c⟩

private theorem clause_gateMapVars (f : ℕ → ℕ) (g : Gate) (s : ℕ) :
    (gateMapVars f g).clause s = (g.clause s).relabel f := by
  cases g with | mk op o a b c =>
  cases op <;> unfold Gate.clause gateMapVars Clause.relabel <;>
    simp only [reduceCtorEq, ↓reduceIte] <;>
    split_ifs <;> rfl

/-- Shift the low `τ`-bit field of a non-constant packed variable by `+ t`. -/
@[expose] def shiftPacked (N t u : ℕ) : ℕ :=
  let low := u % N
  let high := u / N
  if high % 8 = 0 then u else (t + low) + N * high

theorem shiftPacked_zero (N t : ℕ) : shiftPacked N t 0 = 0 := by
  simp [shiftPacked]

private theorem shiftPacked_const_one {N : ℕ} (hN : 0 < N) (t : ℕ) :
    shiftPacked N t (N * 8) = N * 8 := by
  unfold shiftPacked; rw [Nat.mul_div_right 8 hN]; simp

private theorem shiftPacked_add_mul {N t low high : ℕ} (hN : 0 < N) (hlow : low < N)
    (hne : high % 8 ≠ 0) :
    shiftPacked N t (low + N * high) = (t + low) + N * high := by
  unfold shiftPacked
  rw [Nat.add_comm low, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow,
    Nat.mul_add_div hN, Nat.div_eq_of_lt hlow, add_zero, ite_eq_right hne]

private theorem packVar_vRec_shift (Λ : Layout) (R : ℕ) {t b f : ℕ}
    (hb : b < Λ.N) (htb : t + b < Λ.N) (hf : f < Λ.RB) :
    packVar Λ R (Λ.vRec (t + b) f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec b f)) := by
  rw [packVar_vRec Λ R htb hf, packVar_vRec Λ R hb hf,
    shiftPacked_add_mul (layout_N_pos Λ) hb (by omega)]

private theorem map_eqGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (eqGadget β₁ tt ps₁).map (gateMapVars f₁) = (eqGadget β₂ tt ps₂).map (gateMapVars f₂) := by
  unfold eqGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (2 * i + 1) (by omega)
  have hprev : f₁ (if i = 0 then tt else β₁ + 2 * i - 1) =
      f₂ (if i = 0 then tt else β₂ + 2 * i - 1) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 2 * i - 1 = β₁ + (2 * i - 1) by omega,
        show β₂ + 2 * i - 1 = β₂ + (2 * i - 1) by omega]
      exact hβ (2 * i - 1) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hβ (2 * i) (by omega), hβ1, hprev]

private theorem map_ltGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ ff : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 5 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (ltGadget β₁ ff ps₁).map (gateMapVars f₁) = (ltGadget β₂ ff ps₂).map (gateMapVars f₂) := by
  unfold ltGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 5) : f₁ (β₁ + 5 * i + k) = f₂ (β₂ + 5 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (5 * i + k) (by omega)
  have hprev : f₁ (if i = 0 then ff else β₁ + 5 * i - 1) =
      f₂ (if i = 0 then ff else β₂ + 5 * i - 1) := by
    split_ifs with hi0
    · exact hff
    · rw [show β₁ + 5 * i - 1 = β₁ + (5 * i - 1) by omega,
        show β₂ + 5 * i - 1 = β₂ + (5 * i - 1) by omega]
      exact hβ (5 * i - 1) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hprev, hβ (5 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega),
    hβ' 3 (by omega), hβ' 4 (by omega)]

private theorem map_addGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt P₁ P₂ Q₁ Q₂ : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hP : f₁ P₁ = f₂ P₂) (hQ : f₁ Q₁ = f₂ Q₂)
    (hβ : ∀ i < 9 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (addGadget β₁ tt P₁ Q₁ ps₁).map (gateMapVars f₁) =
      (addGadget β₂ tt P₂ Q₂ ps₂).map (gateMapVars f₂) := by
  unfold addGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 9) : f₁ (β₁ + 9 * i + k) = f₂ (β₂ + 9 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (9 * i + k) (by omega)
  have hsub (d : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 8) :
      f₁ (if i = 0 then tt else β₁ + 9 * i - d) = f₂ (if i = 0 then tt else β₂ + 9 * i - d) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 9 * i - d = β₁ + (9 * i - d) by omega,
        show β₂ + 9 * i - d = β₂ + (9 * i - d) by omega]
      exact hβ (9 * i - d) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hP, hQ,
    hsub 8 (by omega) (by omega), hsub 5 (by omega) (by omega), hsub 1 (by omega) (by omega),
    hβ (9 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega), hβ' 3 (by omega), hβ' 4 (by omega),
    hβ' 5 (by omega), hβ' 6 (by omega), hβ' 7 (by omega), hβ' 8 (by omega)]

private theorem map_matchGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {l₁ l₂ : List (ℕ × Bool)} (hlen : l₁.length = l₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * l₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hl : ∀ i < l₁.length, f₁ (l₁.getD i (0, true)).1 = f₂ (l₂.getD i (0, true)).1 ∧
      (l₁.getD i (0, true)).2 = (l₂.getD i (0, true)).2) :
    (matchGadget β₁ tt l₁).map (gateMapVars f₁) =
      (matchGadget β₂ tt l₂).map (gateMapVars f₂) := by
  unfold matchGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < l₁.length := hlen ▸ hi
  have hli := hl i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (2 * i + 1) (by omega)
  have hprev : f₁ (if i = 0 then tt else β₁ + 2 * i - 1) =
      f₂ (if i = 0 then tt else β₂ + 2 * i - 1) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 2 * i - 1 = β₁ + (2 * i - 1) by omega,
        show β₂ + 2 * i - 1 = β₂ + (2 * i - 1) by omega]
      exact hβ (2 * i - 1) (by omega)
  have harg : f₁ (if (l₁.getD i (0, true)).2 then (l₁.getD i (0, true)).1 else β₁ + 2 * i) =
      f₂ (if (l₂.getD i (0, true)).2 then (l₂.getD i (0, true)).1 else β₂ + 2 * i) := by
    rw [hli.2]; split_ifs
    · exact hli.1
    · exact hβ (2 * i) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hli.1, h0, hprev, harg, hβ (2 * i) (by omega), hβ1]

private theorem map_tableGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt ff w : ℕ}
    {p₁ p₂ : List (List (ℕ × Bool))} (hlen : p₁.length = p₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 2 * w * p₁.length + p₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hp : ∀ r < p₁.length, (p₁.getD r []).length = w ∧ (p₂.getD r []).length = w ∧
      ∀ i < w, f₁ ((p₁.getD r []).getD i (0, true)).1 = f₂ ((p₂.getD r []).getD i (0, true)).1 ∧
        ((p₁.getD r []).getD i (0, true)).2 = ((p₂.getD r []).getD i (0, true)).2) :
    (tableGadget β₁ tt ff w p₁).map (gateMapVars f₁) =
      (tableGadget β₂ tt ff w p₂).map (gateMapVars f₂) := by
  unfold tableGadget
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map,
    List.map_map, hlen]
  congr 1
  · refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, hri⟩ := hp r hr1
    refine map_matchGadget_gateMapVars (hl1.trans hl2.symm) h0 htt (fun i hi => ?_)
      (fun i hi => hri i (hl1 ▸ hi))
    rw [Nat.add_assoc, Nat.add_assoc]
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by
      calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
        _ ≤ 2 * w * p₁.length := Nat.mul_le_mul_left _ hr1
    exact hβ (2 * w * r + i) (by omega)
  · refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, _⟩ := hp r hr1
    simp only [Function.comp_apply, gateMapVars, ← hlen]
    have h1 : f₁ (β₁ + 2 * w * p₁.length + r) = f₂ (β₂ + 2 * w * p₁.length + r) := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
    have h2 : f₁ (if r = 0 then ff else β₁ + 2 * w * p₁.length + r - 1) =
        f₂ (if r = 0 then ff else β₂ + 2 * w * p₁.length + r - 1) := by
      split_ifs with hr0
      · exact hff
      · rw [show β₁ + 2 * w * p₁.length + r - 1 = β₁ + (2 * w * p₁.length + r - 1) by omega,
          show β₂ + 2 * w * p₁.length + r - 1 = β₂ + (2 * w * p₁.length + r - 1) by omega]
        exact hβ _ (by omega)
    have h3 : f₁ (matchOut (β₁ + 2 * w * r) tt (p₁.getD r []).length) =
        f₂ (matchOut (β₂ + 2 * w * r) tt (p₂.getD r []).length) := by
      rw [hl1, hl2]; unfold matchOut; split_ifs with hw0
      · exact htt
      · have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by
          calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
            _ ≤ 2 * w * p₁.length := Nat.mul_le_mul_left _ hr1
        rw [show β₁ + 2 * w * r + 2 * w - 1 = β₁ + (2 * w * r + 2 * w - 1) by omega,
          show β₂ + 2 * w * r + 2 * w - 1 = β₂ + (2 * w * r + 2 * w - 1) by omega]
        exact hβ _ (by omega)
    rw [h0, h1, h2, h3]

/-- Block clause index in `Layout.clauseAt` for `fam ≠ .switch`. -/
@[expose] def blockClauseIdx (Λ : Layout) (R : ℕ) (fam : Family) (inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((fam.index * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

private theorem clauseAt_blockClauseIdx (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {fam : Family} (hfam : fam ≠ .switch) {inst gIdx s : ℕ}
    (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4) :
    Λ.clauseAt D X (blockClauseIdx Λ D.pairs.length fam inst gIdx s) =
      if gIdx < (Λ.famGates D X fam inst).length then
        ((Λ.famGates D X fam inst).getD gIdx default).clause s
      else Layout.tautClause := by
  have hM := Λ.count_le_MAXI hfam
  have h4d : (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) * 4 + s) / 4 =
      (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx := by omega
  have h4m : (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) * 4 + s) % 4 = s := by
    omega
  have hGd : ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) / Λ.G D.pairs.length =
      fam.index * Λ.MAXI + inst := by
    rw [Nat.mul_comm _ (Λ.G D.pairs.length), Nat.mul_add_div (by unfold Layout.G; omega),
      Nat.div_eq_of_lt hg, add_zero]
  have hGm : ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) % Λ.G D.pairs.length =
      gIdx := by
    rw [Nat.mul_comm _ (Λ.G D.pairs.length), Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hId : (fam.index * Λ.MAXI + inst) / Λ.MAXI = fam.index := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_div (layout_MAXI_pos Λ),
      Nat.div_eq_of_lt (by omega), add_zero]
  have hIm : (fam.index * Λ.MAXI + inst) % Λ.MAXI = inst := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold blockClauseIdx Layout.clauseAt
  rw [Λ.countAt_index .switch, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold Layout.blockClause
  rw [h4d, h4m, hGd, hGm, hId, hIm, Λ.countAt_index fam, Λ.famGatesAt_index]
  simp only [hinst, true_and]

/-- Lift gate-list shift-equivariance to clause-level `shiftPacked` relabeling. -/
theorem packedClauseAt_eq_relabel_of_gateMapVars (Λ : Layout) (D : MachineData)
    (X₁ X₂ : ℕ → Option Bool) {fam : Family} (hfam : fam ≠ .switch)
    {inst₁ inst₂ gIdx s t : ℕ} (hinst₁ : inst₁ < Λ.count fam) (hinst₂ : inst₂ < Λ.count fam)
    (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (hmap : (Λ.famGates D X₁ fam inst₁).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D X₂ fam inst₂).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v)))) :
    packedClauseAt Λ D X₁ (blockClauseIdx Λ D.pairs.length fam inst₁ gIdx s) =
      (packedClauseAt Λ D X₂ (blockClauseIdx Λ D.pairs.length fam inst₂ gIdx s)).relabel
        (shiftPacked Λ.N t) := by
  have hlen : (Λ.famGates D X₁ fam inst₁).length = (Λ.famGates D X₂ fam inst₂).length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  unfold packedClauseAt
  rw [clauseAt_blockClauseIdx Λ D X₁ hfam hinst₁ hg hs,
    clauseAt_blockClauseIdx Λ D X₂ hfam hinst₂ hg hs, hlen]
  split_ifs with hlt
  · have hget : gateMapVars (packVar Λ D.pairs.length)
        ((Λ.famGates D X₁ fam inst₁).getD gIdx default) =
      gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))
        ((Λ.famGates D X₂ fam inst₂).getD gIdx default) := by
      have heq := congrArg (fun l => l[gIdx]?) hmap
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (hlt.trans_eq hlen.symm), List.getElem?_eq_getElem hlt] at heq
      rw [List.getD_eq_getElem _ _ (hlt.trans_eq hlen.symm), List.getD_eq_getElem _ _ hlt]
      exact Option.some.inj (by simpa only [Option.map_some] using heq)
    have hcl := congrArg (fun g => g.clause s) hget
    rw [clause_gateMapVars, clause_gateMapVars] at hcl
    rw [hcl]; simp only [Clause.relabel, List.map_map]; rfl
  · simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
      packVar_zero, shiftPacked_zero, id_eq]

/-- Shift-equivariance of the `.step` gate family. -/
theorem famGates_step_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N - 1) :
    (Λ.famGates D X .step t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .step 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have h1 : packVar Λ R 1 = shiftPacked Λ.N t (packVar Λ R 1) := by
    rw [packVar_one, shiftPacked_const_one hN0]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .step t 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .step 0 0 + i)) := by
    rw [show Λ.vAux R .step t 0 + i = Λ.vAux R .step t i by unfold Layout.vAux; omega,
      show Λ.vAux R .step 0 0 + i = Λ.vAux R .step 0 i by unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) ht hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) (by change 0 < Λ.N - 1; omega) hi,
      Nat.mod_eq_of_lt (by omega : t < Λ.N), Nat.div_eq_of_lt (by omega : t < Λ.N),
      Nat.zero_mod, Nat.zero_div, shiftPacked_add_mul hN0 hN0 (by omega)]
    simp only [Nat.add_zero]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · have hplen : (Λ.stepPats D t).length = R := by simp [Layout.stepPats, R]
    have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
    refine map_tableGadget_gateMapVars (by simp [Layout.stepPats]) h0 h0 h1
      (fun i hi => hβ i (by rw [hplen, hmul] at hi; omega)) fun r hr => ?_
    have hrD : r < D.pairs.length := by simpa [Layout.stepPats] using hr
    have hget (m : ℕ) : (Λ.stepPats D m).getD r [] = (List.range (2 * Λ.C)).map fun i =>
        (if i < Λ.C then Λ.vRec m i else Λ.vRec (m + 1) (i - Λ.C),
          (D.pairs[r]'hrD).getD i false) := by
      rw [List.getD_eq_getElem?_getD, Layout.stepPats, List.getElem?_map,
        List.getElem?_eq_getElem hrD, Option.map_some, Option.getD_some]
    rw [hget t, hget 0]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, and_true]
    split_ifs
    · simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega)
    · exact packVar_vRec_shift Λ R (by omega) (by omega) (by omega)
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.stepPats, List.length_map]
    have hout : packVar Λ R (tableOut (Λ.vAux R .step t 0) Layout.vFF (2 * Λ.C) R) =
        shiftPacked Λ.N t (packVar Λ R (tableOut (Λ.vAux R .step 0 0) Layout.vFF (2 * Λ.C) R)) := by
      unfold tableOut; split_ifs
      · exact h1
      · have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
        rw [show Λ.vAux R .step t 0 + 2 * (2 * Λ.C) * R + R - 1 =
            Λ.vAux R .step t 0 + (2 * (2 * Λ.C) * R + R - 1) by omega,
          show Λ.vAux R .step 0 0 + 2 * (2 * Λ.C) * R + R - 1 =
            Λ.vAux R .step 0 0 + (2 * (2 * Λ.C) * R + R - 1) by omega]
        exact hβ _ (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the blank `.inSym` gate family. -/
theorem famGates_inSym_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N) (hXt : X t = none) :
    (Λ.famGates D X .inSym t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .inSym 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .inSym t 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .inSym 0 0 + i)) := by
    rw [show Λ.vAux R .inSym t 0 + i = Λ.vAux R .inSym t i by unfold Layout.vAux; omega,
      show Λ.vAux R .inSym 0 0 + i = Λ.vAux R .inSym 0 i by unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) ht hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hN0 hi,
      Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.zero_mod, Nat.zero_div,
      shiftPacked_add_mul hN0 hN0 (by omega)]
    simp only [Nat.add_zero]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · refine map_matchGadget_gateMapVars (by simp [Layout.inSymLits]) h0 h0
      (fun i hi => hβ i (by simp [Layout.inSymLits] at hi; omega)) fun i hi => ?_
    have hi2 : i < 2 := by simpa [Layout.inSymLits] using hi
    simp only [Layout.inSymLits, Layout.fieldLits, Layout.length_two, hXt,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2,
      Option.map_some, Option.getD_some, and_true]
    simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega)
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.inSymLits,
      Layout.length_fieldLits, Layout.length_two]
    have hout : packVar Λ R (matchOut (Λ.vAux R .inSym t 0) Layout.vTT 2) =
        shiftPacked Λ.N t (packVar Λ R (matchOut (Λ.vAux R .inSym 0 0) Layout.vTT 2)) := by
      unfold matchOut; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [show Λ.vAux R .inSym t 0 + 2 * 2 - 1 = Λ.vAux R .inSym t 0 + 3 by omega,
        show Λ.vAux R .inSym 0 0 + 2 * 2 - 1 = Λ.vAux R .inSym 0 0 + 3 by omega]
      exact hβ 3 (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the `.workMove` gate family. -/
theorem famGates_workMove_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .workMove (t * Λ.k + j)).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .workMove j).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hk_pos : 0 < Λ.k := by omega
  have hC := Λ.C_le_RB
  have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have hdiv : (t * Λ.k + j) / Λ.k = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (t * Λ.k + j) % Λ.k = j := by
    rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .workMove j 0 + i)) := by
    rw [show Λ.vAux R .workMove (t * Λ.k + j) 0 + i = Λ.vAux R .workMove (t * Λ.k + j) i by
        unfold Layout.vAux; omega,
      show Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i by
        unfold Layout.vAux; simp,
      packVar_vAux_workMove Λ R ht hj hi, packVar_vAux_workMove Λ R (by omega) hj hi,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append, hdiv, hmod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  congr 1
  · refine map_addGadget_gateMapVars (by simp [Layout.posPairs]) h0 h0
      (by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega))
      (by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega))
      (fun i hi => hβ i (by simp [Layout.posPairs] at hi; omega)) fun i hi => ?_
    have hiW : i < Λ.W := by simpa [Layout.posPairs] using hi
    simp only [Layout.posPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiW, Option.map_some, Option.getD_some]
    exact ⟨by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega),
      packVar_vRec_shift Λ R (by omega) (by omega) (by omega)⟩
  · simp only [List.map_cons, List.map_nil, gateMapVars]
    have hout : packVar Λ R (addOut (Λ.vAux R .workMove (t * Λ.k + j) 0) Layout.vTT Λ.W) =
        shiftPacked Λ.N t (packVar Λ R (addOut (Λ.vAux R .workMove j 0) Layout.vTT Λ.W)) := by
      unfold addOut; split_ifs
      · exact h0
      · rw [show Λ.vAux R .workMove (t * Λ.k + j) 0 + 9 * Λ.W - 1 =
            Λ.vAux R .workMove (t * Λ.k + j) 0 + (9 * Λ.W - 1) by omega,
          show Λ.vAux R .workMove j 0 + 9 * Λ.W - 1 =
            Λ.vAux R .workMove j 0 + (9 * Λ.W - 1) by omega]
        exact hβ _ (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the `.sorted` gate family at `u = t + 1 ≥ 1`. -/
theorem famGates_sorted_succ_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .sorted (j * Λ.N + (t + 1))).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .sorted (j * Λ.N + 1)).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hL0 := layout_L_pos Λ
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have h1 : packVar Λ R 1 = shiftPacked Λ.N t (packVar Λ R 1) := by
    rw [packVar_one, shiftPacked_const_one hN0]
  have hdiv_t : (j * Λ.N + (t + 1)) / Λ.N = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod_t : (j * Λ.N + (t + 1)) % Λ.N = t + 1 := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv_1 : (j * Λ.N + 1) / Λ.N = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod_1 : (j * Λ.N + 1) % Λ.N = 1 := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .sorted (j * Λ.N + 1) 0 + i)) := by
    rw [show Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + i =
        Λ.vAux R .sorted (j * Λ.N + (t + 1)) i by unfold Layout.vAux; omega,
      show Λ.vAux R .sorted (j * Λ.N + 1) 0 + i =
        Λ.vAux R .sorted (j * Λ.N + 1) i by unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) (mul_add_lt_mul' hj (by omega)) hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) (mul_add_lt_mul' hj (by omega)) hi,
      hmod_t, hdiv_t, hmod_1, hdiv_1, shiftPacked_add_mul hN0 (by omega) (by omega)]
  have harr (m b : ℕ) (hm : m < Λ.N) (htm : t + m < Λ.N) (hb : b < Λ.P) :
      packVar Λ R (Λ.arrAt j Λ.L (t + m) b) =
        shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L m b)) := by
    unfold Layout.arrAt; simp only [Nat.ne_of_gt hL0, ↓reduceIte]
    rw [packVar_vArr Λ R hj (by omega) htm hb, packVar_vArr Λ R hj (by omega) hm hb,
      shiftPacked_add_mul hN0 hm (by omega)]
  have hx0 : packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W)) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
  have hx1 : packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1)) := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [hmod_t, hdiv_t, hmod_1, hdiv_1]
  simp only [Nat.succ_ne_zero, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
    List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · refine map_ltGadget_gateMapVars (by simp [Layout.keyPairs]) h0 h1
      (fun i hi => hβ i (by simp [Layout.keyPairs] at hi; omega)) fun i hi => ?_
    have hiK : i < Λ.τ + Λ.W := by simpa [Layout.keyPairs] using hi
    simp only [Layout.keyPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiK, Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.sub_self]
    exact ⟨by simpa only [Nat.add_zero] using harr 0 i hN0 (by omega) (by omega),
      harr 1 i (by omega) (by omega) (by omega)⟩
  · refine map_eqGadget_gateMapVars (by simp [Layout.samePairs]) h0 h0
      (fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact hβ _ (by simp [Layout.samePairs] at hi; omega))
      fun i hi => ?_
    have hiW : i < Λ.W := by simpa [Layout.samePairs] using hi
    simp only [Layout.samePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiW, Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.sub_self]
    exact ⟨by simpa only [Nat.add_zero] using harr 0 _ hN0 (by omega) (by omega),
      harr 1 _ (by omega) (by omega) (by omega)⟩
  · simp only [List.map_cons, List.map_nil, gateMapVars]
    rw [← h0, hx0, hx1, harr 1 _ (by omega) (by omega) (by omega),
      harr 1 _ (by omega) (by omega) (by omega),
      show packVar Λ R (Λ.arrAt j Λ.L t (Λ.τ + Λ.W + 2)) =
        shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L 0 (Λ.τ + Λ.W + 2))) by
        simpa only [Nat.add_zero] using harr 0 _ hN0 (by omega) (by omega),
      show packVar Λ R (Λ.arrAt j Λ.L t (Λ.τ + Λ.W + 3)) =
        shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L 0 (Λ.τ + Λ.W + 3))) by
        simpa only [Nat.add_zero] using harr 0 _ hN0 (by omega) (by omega)]
  · have hltO : packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0) Layout.vFF
        (Λ.τ + Λ.W)) =
        shiftPacked Λ.N t (packVar Λ R
          (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF (Λ.τ + Λ.W))) := by
      unfold ltOut; split_ifs
      · exact h1
      · rw [show Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) - 1 =
            Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega,
          show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) - 1 =
            Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
        exact hβ _ (by omega)
    have heqO : packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W))
          Layout.vTT Λ.W) =
        shiftPacked Λ.N t (packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
          Layout.vTT Λ.W)) := by
      unfold eqOut; split_ifs
      · exact h0
      · rw [show Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
            Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega,
          show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
            Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
        exact hβ _ (by omega)
    simp only [List.map_cons, List.map_nil, gateMapVars]
    rw [← h0, hltO, heqO, hx0, hx1, harr 1 _ (by omega) (by omega) (by omega),
      harr 1 _ (by omega) (by omega) (by omega)]

private theorem gateVarsValid_lowLeOne_sorted (Λ : Layout) (D : MachineData) {j : ℕ}
    (hj : j < Λ.k) :
    ∀ g ∈ Λ.famGates D (fun _ => none) .sorted (j * Λ.N + 1),
      GateVarsValid (fun v => packVar Λ D.pairs.length v % Λ.N ≤ 1) g := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hL0 := layout_L_pos Λ
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 % Λ.N ≤ 1 := by rw [packVar_zero]; simp
  have h1 : packVar Λ R 1 % Λ.N ≤ 1 := by rw [packVar_one, Nat.mul_mod_right]; omega
  have hdiv1 : (j * Λ.N + 1) / Λ.N = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod1 : (j * Λ.N + 1) % Λ.N = 1 := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hinst : j * Λ.N + 1 < Λ.count .sorted := mul_add_lt_mul' hj (by omega)
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .sorted (j * Λ.N + 1) 0 + i) % Λ.N ≤ 1 := by
    rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + i = Λ.vAux R .sorted (j * Λ.N + 1) i by
        unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, hmod1,
      (add_mul_div_mod_N (Λ := Λ) (by omega : 1 < Λ.N)).2]
  have harr (w b : ℕ) (hw : w ≤ 1) (hb : b < Λ.P) : packVar Λ R (Λ.arrAt j Λ.L w b) % Λ.N ≤ 1 := by
    unfold Layout.arrAt; simp only [Nat.ne_of_gt hL0, ↓reduceIte]
    rw [packVar_vArr Λ R hj (by omega) (by omega) hb, (add_mul_div_mod_N (Λ := Λ) (by omega)).2]
    exact hw
  intro g hg
  unfold Layout.famGates Layout.famDefs Layout.famCons at hg
  rw [hmod1, hdiv1] at hg
  simp only [one_ne_zero, ↓reduceIte, List.mem_append, Nat.sub_self] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · refine gateVarsValid_ltGadget (P := fun v => packVar Λ R v % Λ.N ≤ 1) h0 h1 (fun p hp => ?_)
      (fun i hi => hβ i (by simp [Layout.keyPairs] at hi; omega)) g hg
    simp only [Layout.keyPairs, List.mem_map, List.mem_range, Nat.sub_self] at hp
    obtain ⟨b, hb, rfl⟩ := hp; exact ⟨harr 0 b (by omega) (by omega), harr 1 b le_rfl (by omega)⟩
  · refine gateVarsValid_eqGadget (P := fun v => packVar Λ R v % Λ.N ≤ 1) h0 h0 (fun p hp => ?_)
      (fun i hi => by
        rw [Nat.add_assoc]; exact hβ _ (by simp [Layout.samePairs] at hi; omega)) g hg
    simp only [Layout.samePairs, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp; exact ⟨harr 0 _ (by omega) (by omega), harr 1 _ le_rfl (by omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
        harr 1 _ le_rfl (by omega), harr 0 _ (by omega) (by omega), h0⟩
    · exact ⟨by dsimp only; rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega),
        harr 1 _ le_rfl (by omega), harr 0 _ (by omega) (by omega), h0⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    have hltO :
        packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF (Λ.τ + Λ.W)) % Λ.N ≤
          1 := by
      unfold ltOut; split_ifs
      · exact h1
      · rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) - 1 =
          Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
        exact hβ _ (by omega)
    have heqO : packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
        Layout.vTT Λ.W) % Λ.N ≤ 1 := by
      unfold eqOut; split_ifs
      · exact h0
      · rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
          Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
        exact hβ _ (by omega)
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0, hltO, h0, h0⟩
    · exact ⟨h0, heqO, by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), h0⟩
    · exact ⟨h0, heqO, by dsimp only; rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega), h0⟩
    · exact ⟨h0, harr 1 _ le_rfl (by omega), heqO, h0⟩
    · exact ⟨h0, harr 1 _ le_rfl (by omega), heqO, h0⟩

private theorem gateVarsValid_lowLeOne_step (Λ : Layout) (D : MachineData) :
    ∀ g ∈ Λ.famGates D (fun _ => none) .step 0,
      GateVarsValid (fun v => packVar Λ D.pairs.length v % Λ.N ≤ 1) g := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 % Λ.N ≤ 1 := by rw [packVar_zero]; simp
  have h1 : packVar Λ R 1 % Λ.N ≤ 1 := by rw [packVar_one, Nat.mul_mod_right]; omega
  have hinst : (0 : ℕ) < Λ.count .step := by change 0 < Λ.N - 1; omega
  have hβ (i : ℕ) (hi : i < Λ.A R) : packVar Λ R (Λ.vAux R .step 0 0 + i) % Λ.N ≤ 1 := by
    rw [show Λ.vAux R .step 0 0 + i = Λ.vAux R .step 0 i by unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, Nat.zero_mod,
      (add_mul_div_mod_N (Λ := Λ) hN0).2]; omega
  intro g hg_mem
  rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
  · simp only [Layout.famDefs] at hg_mem
    refine gateVarsValid_tableGadget (P := fun v => packVar Λ R v % Λ.N ≤ 1) h0 h0 h1
      (fun π hπ => ?_)
      (fun i hi => hβ i (by
        have hplen : (Λ.stepPats D 0).length = R := by simp [Layout.stepPats, R]
        have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
        rw [hplen, hmul] at hi; omega)) g hg_mem
    simp only [Layout.stepPats, List.mem_map] at hπ; obtain ⟨bs, -, rfl⟩ := hπ
    refine ⟨by simp, fun l' hl' => ?_⟩
    simp only [List.mem_map, List.mem_range] at hl'; obtain ⟨i, hi, rfl⟩ := hl'
    dsimp only; split_ifs
    · rw [packVar_vRec Λ R hN0 (by omega), (add_mul_div_mod_N (Λ := Λ) hN0).2]; omega
    · rw [packVar_vRec Λ R (by omega) (by omega), (add_mul_div_mod_N (Λ := Λ) (by omega)).2]
  · simp only [Layout.famCons, List.mem_singleton] at hg_mem; subst hg_mem
    refine ⟨h0, ?_, h0, h0⟩; unfold tableOut; split_ifs
    · exact h1
    · have hplen : (Λ.stepPats D 0).length = R := by simp [Layout.stepPats, R]
      have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
      rw [show Λ.vAux R .step 0 0 + 2 * (2 * Λ.C) * (Λ.stepPats D 0).length +
          (Λ.stepPats D 0).length - 1 =
        Λ.vAux R .step 0 0 + (2 * (2 * Λ.C) * (Λ.stepPats D 0).length +
          (Λ.stepPats D 0).length - 1) by omega]
      exact hβ _ (by rw [hplen, hmul]; omega)

private theorem gateVarsValid_lowLeOne_inSym (Λ : Layout) (D : MachineData) :
    ∀ g ∈ Λ.famGates D (fun _ => none) .inSym 0,
      GateVarsValid (fun v => packVar Λ D.pairs.length v % Λ.N = 0) g := by
  set R := D.pairs.length
  have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have hlow0 : packVar Λ R 0 % Λ.N = 0 := by rw [packVar_zero]; simp
  have hinst : (0 : ℕ) < Λ.count .inSym := by change 0 < Λ.N; omega
  have hβ (i : ℕ) (hi : i < Λ.A R) : packVar Λ R (Λ.vAux R .inSym 0 0 + i) % Λ.N = 0 := by
    rw [show Λ.vAux R .inSym 0 0 + i = Λ.vAux R .inSym 0 i by unfold Layout.vAux; omega,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, Nat.zero_mod,
      (add_mul_div_mod_N (Λ := Λ) hN0).2]
  intro g hg_mem
  rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
  · simp only [Layout.famDefs] at hg_mem
    refine gateVarsValid_matchGadget (P := fun v => packVar Λ R v % Λ.N = 0) hlow0 hlow0
      (fun l' hl' => ?_)
      (fun i hi => hβ i (by simp [Layout.inSymLits] at hi; omega)) g hg_mem
    simp only [Layout.inSymLits, Layout.fieldLits, List.mem_map, List.mem_range,
      Layout.length_two] at hl'
    obtain ⟨i, hi, rfl⟩ := hl'
    rw [packVar_vRec Λ R hN0 (by omega), (add_mul_div_mod_N (Λ := Λ) hN0).2]
  · simp only [Layout.famCons, List.mem_singleton] at hg_mem; subst hg_mem
    refine ⟨hlow0, ?_, hlow0, hlow0⟩
    simp only [Layout.inSymLits, Layout.length_fieldLits, Layout.length_two, matchOut,
      show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [show Λ.vAux R .inSym 0 0 + 2 * 2 - 1 = Λ.vAux R .inSym 0 0 + 3 by omega]
    exact hβ 3 (by omega)

private theorem gateVarsValid_lowLeOne_workMove (Λ : Layout) (D : MachineData) {j : ℕ}
    (hj : j < Λ.k) :
    ∀ g ∈ Λ.famGates D (fun _ => none) .workMove j,
      GateVarsValid (fun v => packVar Λ D.pairs.length v % Λ.N ≤ 1) g := by
  set R := D.pairs.length
  have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ; have hC := Λ.C_le_RB
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 % Λ.N ≤ 1 := by rw [packVar_zero]; simp
  have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  have hβ (i : ℕ) (hi : i < Λ.A R) : packVar Λ R (Λ.vAux R .workMove j 0 + i) % Λ.N ≤ 1 := by
    rw [show Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i by
        unfold Layout.vAux; simp,
      packVar_vAux_workMove Λ R (by omega) hj hi, (add_mul_div_mod_N (Λ := Λ) hN0).2]; omega
  intro g hg_mem
  unfold Layout.famGates Layout.famDefs Layout.famCons at hg_mem
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at hg_mem
  rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
  · refine gateVarsValid_addGadget (P := fun v => packVar Λ R v % Λ.N ≤ 1) h0 h0
      (by rw [packVar_vRec Λ R hN0 (by omega), (add_mul_div_mod_N (Λ := Λ) hN0).2]; omega)
      (by rw [packVar_vRec Λ R hN0 (by omega), (add_mul_div_mod_N (Λ := Λ) hN0).2]; omega)
      (fun p hp => ?_) (fun i hi => hβ i (by simp [Layout.posPairs] at hi; omega)) g hg_mem
    simp only [Layout.posPairs, List.mem_map, List.mem_range] at hp; obtain ⟨i, hi, rfl⟩ := hp
    rw [packVar_vRec Λ R hN0 (by omega), (add_mul_div_mod_N (Λ := Λ) hN0).2,
      packVar_vRec Λ R (by omega) (by omega), (add_mul_div_mod_N (Λ := Λ) (by omega)).2]
    exact ⟨by omega, le_rfl⟩
  · simp only [List.mem_singleton] at hg_mem; subst hg_mem
    refine ⟨h0, ?_, h0, h0⟩; unfold addOut; split_ifs
    · exact h0
    · rw [show Λ.vAux R .workMove j 0 + 9 * Λ.W - 1 =
        Λ.vAux R .workMove j 0 + (9 * Λ.W - 1) by omega]
      exact hβ _ (by omega)

/-- Every variable in the base template of `.step` (`t = 0`), `.inSym` (`t = 0`),
`.workMove` (`j`), or `.sorted` (`j * N + 1`) has `packVar % Λ.N ≤ 1` (and `= 0` for `.inSym`). -/
theorem packed_low_le_one_of_template (Λ : Layout) (D : MachineData) (_hD : D.Fits Λ)
    {fam : Family} {inst₀ gIdx s : ℕ} (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (htempl : (fam = .step ∧ inst₀ = 0) ∨ (fam = .inSym ∧ inst₀ = 0) ∨
      (∃ j < Λ.k, fam = .workMove ∧ inst₀ = j) ∨
      (∃ j < Λ.k, fam = .sorted ∧ inst₀ = j * Λ.N + 1))
    {l : ℕ × Bool}
    (hl : l ∈ packedClauseAt Λ D (fun _ => none)
      (blockClauseIdx Λ D.pairs.length fam inst₀ gIdx s)) :
    l.1 % Λ.N ≤ 1 ∧ (fam = .inSym → l.1 % Λ.N = 0) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hsw : fam ≠ .switch := by
    rcases htempl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hinst : inst₀ < Λ.count fam := by
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, hinst0⟩ | ⟨j, hj, rfl, hinst0⟩
    · change 0 < Λ.N - 1; omega
    · change 0 < Λ.N; omega
    · rw [hinst0]; change j < (Λ.N - 1) * Λ.k
      exact hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    · rw [hinst0]; exact mul_add_lt_mul' hj (by omega)
  unfold packedClauseAt at hl
  rw [clauseAt_blockClauseIdx Λ D _ hsw hinst hg hs] at hl
  split_ifs at hl with hlt
  · simp only [Clause.relabel, List.mem_map] at hl; obtain ⟨l₀, hl₀, rfl⟩ := hl
    dsimp only [Prod.map]
    have hg_mem := List.getD_mem default hlt
    generalize (Λ.famGates D (fun _ => none) fam inst₀).getD gIdx default = g at hl₀ hg_mem
    refine gateVarsValid_mem_clause
      (P := fun v => packVar Λ R v % Λ.N ≤ 1 ∧ (fam = .inSym → packVar Λ R v % Λ.N = 0)) ?_ hl₀
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, hinst0⟩ | ⟨j, hj, rfl, hinst0⟩
    · have hv := gateVarsValid_lowLeOne_step Λ D g hg_mem
      exact ⟨⟨hv.1, fun h => nomatch h⟩, ⟨hv.2.1, fun h => nomatch h⟩,
        ⟨hv.2.2.1, fun h => nomatch h⟩, ⟨hv.2.2.2, fun h => nomatch h⟩⟩
    · have hv := gateVarsValid_lowLeOne_inSym Λ D g hg_mem
      exact ⟨⟨by rw [hv.1]; decide, fun _ => hv.1⟩, ⟨by rw [hv.2.1]; decide, fun _ => hv.2.1⟩,
        ⟨by rw [hv.2.2.1]; decide, fun _ => hv.2.2.1⟩,
        ⟨by rw [hv.2.2.2]; decide, fun _ => hv.2.2.2⟩⟩
    · subst inst₀
      have hv := gateVarsValid_lowLeOne_workMove Λ D hj g hg_mem
      exact ⟨⟨hv.1, fun h => nomatch h⟩, ⟨hv.2.1, fun h => nomatch h⟩,
        ⟨hv.2.2.1, fun h => nomatch h⟩, ⟨hv.2.2.2, fun h => nomatch h⟩⟩
    · subst inst₀
      have hv := gateVarsValid_lowLeOne_sorted Λ D hj g hg_mem
      exact ⟨⟨hv.1, fun h => nomatch h⟩, ⟨hv.2.1, fun h => nomatch h⟩,
        ⟨hv.2.2.1, fun h => nomatch h⟩, ⟨hv.2.2.2, fun h => nomatch h⟩⟩
  · simp only [Layout.tautClause, Clause.relabel, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with ⟨_, rfl | rfl | rfl, rfl⟩ <;>
      exact ⟨by simp [packVar_zero], fun _ => by simp [packVar_zero]⟩

end Cslib.Complexity.BoundedTreewidthCircuitLB
