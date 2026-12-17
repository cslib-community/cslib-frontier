/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.ProductBand

/-!
# The product of signed-digit streams as a digit procedure

The body `prodBody pl dx dy` computes the digit at the place `t` of a signed-digit stream of the
product `streamVal x * streamVal y` of two signed-digit streams given as digit procedures at the
indices `dx` and `dy` (`Cslib.SignedDigitStream.mulApprox`). It is proved in any program whose
body at its index is `prodBody pl dx dy`, assuming the digit procedures at `dx` and `dy`.

It follows `Cslib.SignedDigitStream.mulResidue_eq_mulApprox_emod`: `mulRes` folds the band sums
of `ProductBand` from the band `maxBand t - 1` down to band `0`, keeping the residue
`Cslib.SignedDigitStream.bandFoldMod` modulo `2 ^ (bandMargin k + 4)`, which gives
`mulApprox x y t % 16`. Run at the places `t` and `t - 1`, `decodeExpr` turns the two residues
into the difference digit. The budget stays `D * t + const` as in `ProductBand`.

## Main results

* `bandsLoop_runs`: the band fold computes `bandFoldMod`.
* `mulRes_runs`: the residue of all bands at the place `t`.
* `prodBody_digitProc`: the product as a digit procedure, with budget
  `D * t + (b + 16 * D + 2000)` for `8 ≤ D`.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM Finset

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### Powers of two -/

/-- Multiply local register `i` by `2 ^ e`, counting down `e` (local register `5`). -/
@[expose] def dblLoop (i : ℕ) : Stmt :=
  .loop (.const 0) (.reg 5) (.seq (.assign i (.mul (.const 2) (.reg i)))
    (.assign 5 (.sub (.reg 5) (.const 1))))

/-- Divide the residue `A` (local register `6`) by `2 ^ e`, counting down `e`. -/
@[expose] def halfLoop : Stmt :=
  .loop (.const 0) (.reg 5) (.seq (.assign 6 (.div (.reg 6) (.const 2)))
    (.assign 5 (.sub (.reg 5) (.const 1))))

theorem dblLoop_m_runs {g : List ℕ} {B N : ℕ} {f : Frame} {v n : ℕ}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (hv : v * 2 ^ n < 2 ^ B) (hn : n < 2 ^ B) :
    P.Runs w W G (dblLoop 4) (g, { f with m := v, e := n }.regs) N
      (g, { f with m := v * 2 ^ n, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j ≤ n, v * 2 ^ j ≤ v * 2 ^ n := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 4 (.mul (.const 2) (.reg 4))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := n) (fun j => (g, { f with m := v * 2 ^ j, e := n - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by have := hle n le_rfl; frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with m := v * 2 ^ (j + 1), e := n - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm, mul_left_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with m := v * 2 ^ (j + 1), e := n - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [dblLoop] using h

theorem dblLoop_M_runs {g : List ℕ} {B N : ℕ} {f : Frame} {n : ℕ}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (hv : 2 ^ n < 2 ^ B) (hn : n < 2 ^ B) :
    P.Runs w W G (dblLoop 7) (g, { f with M := 1, e := n }.regs) N
      (g, { f with M := 2 ^ n, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j ≤ n, 2 ^ j ≤ 2 ^ n := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := n) (fun j => (g, { f with M := 2 ^ j, e := n - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with M := 2 ^ (j + 1), e := n - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with M := 2 ^ (j + 1), e := n - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [dblLoop] using h

theorem halfLoop_runs {g : List ℕ} {B N : ℕ} {f : Frame} {a n : ℕ}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (ha : a < 2 ^ B) (hn : n < 2 ^ B) :
    P.Runs w W G halfLoop (g, { f with A := a, e := n }.regs) N
      (g, { f with A := a / 2 ^ n, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j, a / 2 ^ j ≤ a := fun j => Nat.div_le_self _ _
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 6 (.div (.reg 6) (.const 2))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := n) (fun j => (g, { f with A := a / 2 ^ j, e := n - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by have := hle n; frame_bound))
    (fun j hj => by
      have h₁ := hle j
      have h₂ := hle (j + 1)
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with A := a / 2 ^ (j + 1), e := n - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, Nat.div_div_eq_div_mul]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with A := a / 2 ^ (j + 1), e := n - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [halfLoop] using h

/-! ### One band -/

theorem bandStart_eq (k : ℕ) : bandStart k = 2 ^ (k - 1) * (1 - (1 - k)) := by
  cases k <;> simp [bandStart]

theorem bandEnd_eq (k : ℕ) : bandEnd k = 2 * bandStart k + (1 - k) := by
  cases k <;> simp [bandStart, bandEnd, pow_succ]; ring

theorem bandMargin_eq (k : ℕ) : bandMargin k = 16 + bandStart k / 4 := rfl

theorem succ_le_bandStart_add (k : ℕ) : k + 1 ≤ bandStart k + 64 := by
  cases k with
  | zero => simp
  | succ k => have := (Nat.lt_two_pow_self (n := k)); simp only [bandStart]; omega

/-- The registers after band `k`: the residue `A` of the band fold, the margin, the modulus and
the bound of the offsets of band `k`, and the band counter `k`. -/
@[expose] def bandFrame (t k aux A : ℕ) : Frame where
  r0 := 0
  c1 := 0
  c2 := 0
  T := 0
  m := bandEnd k
  e := 0
  A := A
  M := 2 ^ (bandMargin k + 4)
  P := 1
  h := bandMargin k
  E := min (bandMargin k + 4) (t + bandMargin k + 1)
  be := bandEnd k
  kk := k
  aux := aux

/-- Set up band `k = kk - 1`: its start `bandStart k` and end, its margin, the residue shifted from
the margin of the band above, the modulus `2 ^ (bandMargin k + 4)` and the bound of the offsets. -/
@[expose] def bandSetup (pl : ℕ) : Stmt :=
  .seq (.assign 4 (.const 1)) <| .seq (.assign 5 (.sub (.reg 12) (.const 2))) <|
  .seq (dblLoop 4) <|
  .seq (.assign 4
    (.mul (.reg 4) (.sub (.const 1) (.sub (.const 1) (.sub (.reg 12) (.const 1)))))) <|
  .seq (.assign 11
    (.add (.mul (.const 2) (.reg 4)) (.sub (.const 1) (.sub (.reg 12) (.const 1))))) <|
  .seq (.assign 3 (.add (.const 16) (.div (.reg 4) (.const 4)))) <|
  .seq (.assign 5 (.sub (.reg 9) (.reg 3))) <| .seq halfLoop <| .seq (.assign 9 (.reg 3)) <|
  .seq (.assign 3 (.const 0)) <| .seq (.assign 7 (.const 1)) <|
  .seq (.assign 5 (.add (.reg 9) (.const 4))) <| .seq (dblLoop 7) <| .seq (.load 0 pl) <|
  .seq (.assign 10 (.sub (.add (.reg 9) (.const 4))
    (.sub (.add (.reg 9) (.const 4)) (.add (.add (.reg 0) (.reg 9)) (.const 1))))) <|
  .seq (.assign 0 (.const 0)) (.assign 8 (.const 1))

/-- One band: set it up, add its band sum, and count the band counter down. -/
@[expose] def bandBody (pl dx dy : ℕ) : Stmt :=
  .seq (bandSetup pl) <| .seq (bandLoop pl dx dy) (.assign 12 (.sub (.reg 12) (.const 1)))

theorem bandBody_runs {pl dx dy J D b B t k : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 16 ≤ J) (hJB : J < 2 ^ B) (h13 : 13 ≤ 2 ^ B)
    (hkB : 2 ^ k < 2 ^ B) (hMB : 2 ^ (bandMargin k + 4) < 2 ^ B)
    {f : Frame} (hr0 : f.r0 = 0) (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hkk : f.kk = k + 1) (haux : f.aux ≤ 64) (hf : ∀ v ∈ f.regs, v < 2 ^ B)
    (hA : f.A / 2 ^ (f.h - bandMargin k) < 2 ^ (bandMargin k + 4)) :
    P.Runs w W G (bandBody pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t, (bandFrame t k f.aux (addMod (f.A / 2 ^ (f.h - bandMargin k))
        (bandWindowSum (x g) (y g) t 4 k) (2 ^ (bandMargin k + 4)))).regs) := by
  have hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl t, f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have hfb := hf
  simp only [Frame.forall_mem_regs] at hfb
  set bs := bandStart k with hbs
  set hn := bandMargin k with hhn
  have hbs' : bs = 2 ^ (k - 1) * (1 - (1 - k)) := bandStart_eq k
  have hbe' : bandEnd k = 2 * bs + (1 - k) := bandEnd_eq k
  have hhn' : hn = 16 + bs / 4 := rfl
  have hpk : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbsk : bs ≤ 2 ^ (k - 1) := by
    rw [hbs']
    calc 2 ^ (k - 1) * (1 - (1 - k)) ≤ 2 ^ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (k - 1) := mul_one _
  have hkB' : k < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self hkB.le
  have hn4 : hn + 4 < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self hMB.le
  have hMn : 1 ≤ 2 ^ (hn + 4) := Nat.one_le_two_pow
  set a' := f.A / 2 ^ (f.h - hn) with ha'
  have ha'le : a' ≤ f.A := Nat.div_le_self _ _
  set be := bandEnd k with hbe
  set E := min (hn + 4) (t + hn + 1) with hE
  have hbek : be ≤ 2 ^ k := by rw [hbe]; cases k <;> simp [bandEnd]
  have hfs := hF { f with
    m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4),
    r0 := 0, E := E, P := 1 } (by frame_bound)
  -- the setup
  have hsetup : P.Runs w W G (bandSetup pl) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t, { f with
        m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4), r0 := 0, E := E,
        P := 1 }.regs) := by
    refine .seq (runs_assign_eq (hF f (by frame_bound)) (hF { f with m := 1 } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := 1, e := k - 1 } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD, hkk])) ?_
    refine .seq (dblLoop_m_runs (f := f) (v := 1) (n := k - 1) hF hf (by omega) (by omega)) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := 0 } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD, hkk, hbs'])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := 0, be := be } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD, hkk, hbe'])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := 0, be := be, T := hn } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD, hhn'])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := f.h - hn, be := be, T := hn } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_of_start_eq
      (halfLoop_runs (f := { f with m := bs, be := be, T := hn }) (a := f.A) (n := f.h - hn) hF
        (by frame_bound) (by omega) (by omega)) (by simp)) ?_
    refine .seq (runs_assign_eq (hF _ (by simp only [Frame.forall_mem_regs]; omega))
      (hF { f with m := bs, e := 0, be := be, T := hn, A := a', h := hn } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD, ha'])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := 0, be := be, T := 0, A := a', h := hn } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 1 } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with m := bs, e := hn + 4, be := be, T := 0, A := a', h := hn, M := 1 }
        (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_of_start_eq
      (dblLoop_M_runs (f := { f with m := bs, be := be, T := 0, A := a', h := hn })
        (n := hn + 4) hF (by frame_bound) hMB hn4) (by simp)) ?_
    refine .seq (runs_load_eq (hF _ (by frame_bound))
      (hF { f with
        m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4),
        r0 := t } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with
        m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4),
        r0 := t, E := E } (by frame_bound))
      (by
        have hEe : hn + 4 - (hn + 4 - (t + hn + 1)) = E := by omega
        simp only [Expr.eval_sub, Expr.eval_add, Expr.eval_reg, Expr.eval_const,
          Frame.getD_regs_0, Frame.getD_regs_9, Frame.write_regs_10, hEe])) ?_
    refine .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with
        m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4),
        r0 := 0, E := E } (by frame_bound))
      (by simp [-List.getD_eq_getElem?_getD])) ?_
    exact runs_assign_eq (hF _ (by frame_bound)) hfs (by simp [-List.getD_eq_getElem?_getD])
  have hkk' := succ_le_bandStart_add k
  have hloop := bandLoop_runs_band (f := { f with
      m := bs, e := 0, be := be, T := 0, A := a', h := hn, M := 2 ^ (hn + 4), r0 := 0, E := E,
      P := 1 }) (a := a') (k := k) (t := t) hg hdx hdy hx hy hR hc1 hc2 rfl rfl rfl rfl rfl rfl ht
    hJB h13 hMB (by frame_bound) hA
    (bandNeed_of hD hc2 rfl hhn' (by simp only; omega) (by simp only; omega) rfl
      (by simp only; omega) (by simp only; omega))
  refine .seq hsetup (.seq (runs_of_start_eq hloop (by simp)) (runs_assign_eq (hF _ ?_)
    (hF _ ?_) ?_))
  · have := addMod_lt (M := 2 ^ (hn + 4)) (by omega) a' (bandWindowSum (x g) (y g) t 4 k)
    simp only [Frame.forall_mem_regs]
    omega
  · have := addMod_lt (M := 2 ^ (hn + 4)) (by omega) a' (bandWindowSum (x g) (y g) t 4 k)
    simp only [bandFrame, Frame.forall_mem_regs, ← hhn, ← hbe, ← hE]
    omega
  · simp only [Expr.eval_sub, Expr.eval_reg, Expr.eval_const, Frame.getD_regs_12,
      Frame.write_regs_12, bandFrame, ← hhn, ← hbe, ← hE, hkk, hc1, hc2]
    rfl

/-! ### The band fold -/

theorem bandStart_le_of_lt_maxBand {t k : ℕ} (hk : k < maxBand t) : bandStart k ≤ t + 16 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [bandStart]
    unfold maxBand mulBaseMargin at hk
    calc 2 ^ k ≤ 2 ^ Nat.log 2 (t + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)

theorem bandFoldMod_nonneg_lt (x y : ℕ → ℤ) (t : ℕ) {rem : ℕ} (h : rem ≠ 0) :
    0 ≤ bandFoldMod x y t 4 rem ∧
      bandFoldMod x y t 4 rem < 2 ^ (4 + bandMargin (maxBand t - rem)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  simp only [bandFoldMod]
  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- One step of the band fold on natural numbers: the residue `F` of the bands above, shifted to
the margin of band `k`, plus the band sum of band `k`. -/
theorem bandFoldMod_succ_toNat (x y : ℕ → ℤ) (t rem : ℕ) (hrem : rem < maxBand t) :
    (bandFoldMod x y t 4 (rem + 1)).toNat = addMod ((bandFoldMod x y t 4 rem).toNat /
      2 ^ (bandMargin (maxBand t - (rem + 1) + 1) - bandMargin (maxBand t - (rem + 1))))
      (bandWindowSum x y t 4 (maxBand t - (rem + 1)))
      (2 ^ (bandMargin (maxBand t - (rem + 1)) + 4)) := by
  have hnn : 0 ≤ bandFoldMod x y t 4 rem := by
    rcases Nat.eq_zero_or_pos rem with rfl | h
    · simp [bandFoldMod]
    · exact (bandFoldMod_nonneg_lt x y t h.ne').1
  simp only [bandFoldMod, addMod]
  push_cast
  rw [Int.toNat_of_nonneg hnn, add_comm (4 : ℕ), add_comm (bandWindowSum x y t 4 _)]

/-- The fold over the bands `maxBand t - 1, …, 0`, counting down the band counter `kk`. -/
@[expose] def bandsLoop (pl dx dy : ℕ) : Stmt := .loop (.const 0) (.reg 12) (bandBody pl dx dy)

theorem bandFoldMod_toNat_lt (x y : ℕ → ℤ) (t : ℕ) {rem : ℕ} (h : rem ≠ 0) :
    (bandFoldMod x y t 4 rem).toNat < 2 ^ (bandMargin (maxBand t - rem) + 4) := by
  obtain ⟨h0, h1⟩ := bandFoldMod_nonneg_lt x y t h
  have : ((bandFoldMod x y t 4 rem).toNat : ℤ) < 2 ^ (bandMargin (maxBand t - rem) + 4) := by
    rw [Int.toNat_of_nonneg h0, add_comm]; exact h1
  exact_mod_cast this

theorem div_two_pow_lt_of_lt {a m m' : ℕ} (h : a < 2 ^ (m' + 4)) (hm : m ≤ m') :
    a / 2 ^ (m' - m) < 2 ^ (m + 4) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show m + 4 + (m' - m) = m' + 4 by omega]

theorem bandEnd_le_two_pow (k : ℕ) : bandEnd k ≤ 2 ^ k := by
  cases k <;> simp [bandEnd]

theorem bandFrame_bound {B t k aux A : ℕ} (hkB : 2 ^ k < 2 ^ B)
    (hMB : 2 ^ (bandMargin k + 4) < 2 ^ B) (hA : A < 2 ^ (bandMargin k + 4)) (haux : aux < 2 ^ B) :
    ∀ v ∈ (bandFrame t k aux A).regs, v < 2 ^ B := by
  have h₁ := bandEnd_le_two_pow k
  have h₂ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₃ : bandMargin k + 4 < 2 ^ (bandMargin k + 4) := Nat.lt_two_pow_self
  have h₄ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [Frame.forall_mem_regs, bandFrame]
  omega

theorem two_le_maxBand (t : ℕ) : 2 ≤ maxBand t := by simp [maxBand]

/-- The band fold: from band counter `maxBand t` and residue `0`, the registers end with the
residue `bandFoldMod` of all bands. -/
theorem bandsLoop_runs {pl dx dy J D b B t : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 16 ≤ J) (hJB : J < 2 ^ B)
    (hMB : ∀ k < maxBand t, 2 ^ (bandMargin k + 4) < 2 ^ B)
    {f : Frame} (hr0 : f.r0 = 0) (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hkk : f.kk = maxBand t) (hA : f.A = 0) (haux : f.aux ≤ 64) (hf : ∀ v ∈ f.regs, v < 2 ^ B) :
    P.Runs w W G (bandsLoop pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t,
        (bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat).regs) := by
  have hmb := two_le_maxBand t
  have hkB : ∀ k < maxBand t, 2 ^ k < 2 ^ B := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num)
      (by have := ten_add_two_mul_le_bandMargin k; omega)) (hMB k hk)
  have h64 : 64 < 2 ^ B := by
    have := hMB 0 (by omega)
    have : 2 ^ 6 ≤ 2 ^ (bandMargin 0 + 4) := Nat.pow_le_pow_right (by norm_num)
      (by simp [bandMargin, mulBaseMargin])
    omega
  let fr : ℕ → Frame := fun i => match i with
    | 0 => f
    | i + 1 => bandFrame t (maxBand t - (i + 1)) f.aux (bandFoldMod (x g) (y g) t 4 (i + 1)).toNat
  have hfr : ∀ i, i + 1 ≤ maxBand t → ∀ v ∈ (fr (i + 1)).regs, v < 2 ^ B := fun i hi =>
    bandFrame_bound (hkB _ (by omega)) (hMB _ (by omega))
      (bandFoldMod_toNat_lt _ _ _ (by omega)) (by omega)
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 12)
    (s := bandBody pl dx dy) (N := D * t + (b + 16 * D + 2000)) (n := maxBand t)
    (fun i => (write g pl t, (fr i).regs))
    (fun i hi => by
      rcases i with _ | i
      · simp [-List.getD_eq_getElem?_getD, fr, hkk]; omega
      · simp [-List.getD_eq_getElem?_getD, fr, bandFrame]; omega)
    (by
      obtain ⟨n, hn⟩ : ∃ n, maxBand t = n + 1 := ⟨maxBand t - 1, by omega⟩
      simp [-List.getD_eq_getElem?_getD, fr, bandFrame, hn])
    (hR.frame (by omega) _ (by
      obtain ⟨n, hn⟩ : ∃ n, maxBand t = n + 1 := ⟨maxBand t - 1, by omega⟩
      rw [hn]; exact hfr n (by omega)))
    (fun i hi => by
      set k := maxBand t - (i + 1) with hk
      have hsucc := bandFoldMod_succ_toNat (x g) (y g) t i hi
      rw [← hk] at hsucc
      rcases i with _ | i
      · have hb := bandBody_runs (k := k) hg hdx hdy hx hy hD hR ht hJB (by omega)
          (hkB k (by omega)) (hMB k (by omega)) hr0 hc1 hc2 hT (by omega) haux hf
          (by rw [hA, Nat.zero_div]; positivity)
        refine runs_of_end_eq hb ?_
        change _ = (write g pl t,
          (bandFrame t k f.aux (bandFoldMod (x g) (y g) t 4 (0 + 1)).toNat).regs)
        rw [hsucc, hA]
        simp [bandFoldMod]
      · have hk1 : maxBand t - (i + 1) = k + 1 := by omega
        have hb := bandBody_runs (k := k) (f := fr (i + 1)) hg hdx hdy hx hy hD hR ht hJB
          (by omega) (hkB k (by omega)) (hMB k (by omega)) rfl rfl rfl rfl
          (by simp only [fr, bandFrame]; omega) (by simpa [fr, bandFrame] using haux)
          (hfr i (by omega)) (by
            simp only [fr, bandFrame]
            have := bandFoldMod_toNat_lt (x g) (y g) t (rem := i + 1) (by omega)
            rw [hk1] at this ⊢
            exact div_two_pow_lt_of_lt this (bandMargin_mono (Nat.le_succ k)))
        refine runs_of_end_eq hb ?_
        simp only [fr, bandFrame, hk1] at hsucc ⊢
        rw [hsucc])
  obtain ⟨n, hn⟩ : ∃ n, maxBand t = n + 1 := ⟨maxBand t - 1, by omega⟩
  have e : fr (n + 1) = bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (n + 1)).toNat := by
    change bandFrame t (maxBand t - (n + 1)) _ _ = _
    rw [hn, Nat.sub_self]
  have e0 : fr 0 = f := rfl
  rw [hn] at h
  rw [hn]
  simpa only [bandsLoop, e, e0] using h

/-! ### The residue of the product -/

/-- Compute `Nat.log 2 (t + 16)` into the band counter `kk` (local register `12`), doubling `M`
(local register `7`) from `1` while `2 * M ≤ t + 16` for `t` in local register `0`. -/
@[expose] def logLoop : Stmt :=
  .loop (.mul (.const 2) (.reg 7)) (.add (.reg 0) (.const 17))
    (.seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 12 (.add (.reg 12) (.const 1))))

theorem logLoop_runs {g : List ℕ} {B N t : ℕ} {f : Frame}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (htB : t + 16 < 2 ^ B) :
    P.Runs w W G logLoop (g, { f with r0 := t, M := 1, kk := 0 }.regs) N
      (g, { f with r0 := t, M := 2 ^ Nat.log 2 (t + 16), kk := Nat.log 2 (t + 16) }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  set L := Nat.log 2 (t + 16) with hL
  have hL1 : 2 ^ L ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : t + 16 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : ∀ j ≤ L, 2 ^ j ≤ 2 ^ L := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have hjL : ∀ j ≤ L, j < 2 ^ j := fun j _ => Nat.lt_two_pow_self
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G)
    (a := .mul (.const 2) (.reg 7)) (b := .add (.reg 0) (.const 17))
    (s := .seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 12 (.add (.reg 12) (.const 1))))
    (N := N) (n := L) (fun j => (g, { f with r0 := t, M := 2 ^ j, kk := j }.regs))
    (fun j hj => by
      have := hle (j + 1) hj
      simp [-List.getD_eq_getElem?_getD, pow_succ] at this ⊢; omega)
    (by simp [-List.getD_eq_getElem?_getD, pow_succ] at hL2 ⊢; omega)
    (hF _ (by have := hjL L le_rfl; frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      have h₃ := hjL j hj.le
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with r0 := t, M := 2 ^ (j + 1), kk := j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with r0 := t, M := 2 ^ (j + 1), kk := j + 1 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD])))
  simpa [logLoop] using h

/-- The residue `bandFoldMod` of all bands of the product at the place in the place register
`pl`, in the residue register `A` (local register `6`). -/
@[expose] def mulRes (pl dx dy : ℕ) : Stmt :=
  .seq (.assign 6 (.const 0)) <| .seq (.load 0 pl) <| .seq (.assign 7 (.const 1)) <|
  .seq (.assign 12 (.const 0)) <| .seq logLoop <|
  .seq (.assign 12 (.add (.reg 12) (.const 2))) <| .seq (.assign 0 (.const 0)) (bandsLoop pl dx dy)

theorem margin_lt_of_lt_maxBand {J B t k : ℕ} (ht : t + 16 ≤ J) (hB : J / 4 + 24 ≤ B)
    (hk : k < maxBand t) : 2 ^ (bandMargin k + 4) < 2 ^ B :=
  Nat.pow_lt_pow_right (by norm_num) (by
    have := bandStart_le_of_lt_maxBand hk
    simp only [bandMargin, mulBaseMargin]
    omega)

theorem mulRes_runs {pl dx dy J D b B t : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 18 ≤ J) (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B)
    {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0) (haux : f.aux ≤ 64)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) :
    P.Runs w W G (mulRes pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t,
        (bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat).regs) := by
  have hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl t, f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have hfb := hf
  simp only [Frame.forall_mem_regs] at hfb
  set L := Nat.log 2 (t + 16) with hL
  have hL1 : 2 ^ L ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : L < 2 ^ L := Nat.lt_two_pow_self
  have hmb : maxBand t = L + 2 := rfl
  have hl := logLoop_runs (P := P) (w := w) (N := D * t + (b + 16 * D + 2000)) (t := t)
    (f := { f with A := 0 }) hF (by frame_bound) (by omega)
  replace hl : P.Runs w W G logLoop
      (write g pl t, { f with A := 0, r0 := t, M := 1, kk := 0 }.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t, { f with A := 0, r0 := t, M := 2 ^ L, kk := L }.regs) := hl
  refine .seq (runs_assign_eq (hF _ (by frame_bound)) (hF { f with A := 0 } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) <|
    .seq (runs_load_eq (hF _ (by frame_bound)) (hF { f with A := 0, r0 := t } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) <|
    .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with A := 0, r0 := t, M := 1 } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) <|
    .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with A := 0, r0 := t, M := 1, kk := 0 } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) <| .seq hl <|
    .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with A := 0, r0 := t, M := 2 ^ L, kk := L + 2 } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) <|
    .seq (runs_assign_eq (hF _ (by frame_bound))
      (hF { f with A := 0, r0 := 0, M := 2 ^ L, kk := L + 2 } (by frame_bound))
    (by simp [-List.getD_eq_getElem?_getD])) ?_
  exact bandsLoop_runs (f := { f with A := 0, r0 := 0, M := 2 ^ L, kk := L + 2 }) hg hdx hdy hx hy
    hD hR (by omega) hJB (fun k hk => margin_lt_of_lt_maxBand (by omega) hB hk) rfl hc1 hc2 hT
    hmb.symm rfl haux (by frame_bound)

/-- The residue modulo `16` of the product approximation from the band fold residue. -/
theorem bandFoldMod_toNat_div (x y : ℕ → ℤ) (t : ℕ) :
    (bandFoldMod x y t 4 (maxBand t)).toNat / 65536 = (mulApprox x y t % 16).toNat := by
  have h0 := (bandFoldMod_nonneg_lt x y t (rem := maxBand t) (by have := two_le_maxBand t; omega)).1
  have h := mulResidue_eq_mulApprox_emod x y t 4
  simp only [mulResidue, mulBaseMargin] at h
  have h16 : (0 : ℤ) ≤ mulApprox x y t % 16 := Int.emod_nonneg _ (by norm_num)
  have : (((bandFoldMod x y t 4 (maxBand t)).toNat / 65536 : ℕ) : ℤ) =
      ((mulApprox x y t % 16).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h16, Int.natCast_div, Int.toNat_of_nonneg h0]
    norm_num at h ⊢
    exact h
  exact_mod_cast this

/-! ### The digit procedure -/

/-- The frame of `14` zero registers. -/
@[expose] def zeroFrame : Frame := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The digit of the product at the place `t`: the residues modulo `16` of the product
approximation at the places `t` and `t - 1` (local registers `1` and `2`) by `mulRes`, decoded by
`decodeExpr`. Between the two, local register `13` keeps the first residue and whether `t ≠ 0`, to
move the place register back. -/
@[expose] def prodBody (pl dx dy : ℕ) : Stmt :=
  .seq (.assign 13 (.const 0)) <| .seq (mulRes pl dx dy) <| .seq (.load 0 pl) <|
  .seq (.assign 13 (.add (.div (.reg 6) (.const 65536))
    (.mul (.const 16) (.sub (.const 1) (.sub (.const 1) (.reg 0)))))) <|
  .seq (.store pl (.sub (.reg 0) (.const 1))) <| .seq (.assign 0 (.const 0)) <|
  .seq (mulRes pl dx dy) <| .seq (.assign 2 (.div (.reg 6) (.const 65536))) <|
  .seq (.load 0 pl) <| .seq (.store pl (.add (.reg 0) (.div (.reg 13) (.const 16)))) <|
  .seq (.assign 0 (.add (.reg 0) (.div (.reg 13) (.const 16)))) <|
  .seq (.assign 1 (.mod (.reg 13) (.const 16))) (.assign 0 decodeExpr)

/-- **The product of signed-digit streams as a digit procedure**: if the body at the index `p` is
`prodBody pl dx dy` and the indices `dx` and `dy` are digit procedures of `x` and `y`, then `p` is
a digit procedure of the difference digits of `Cslib.SignedDigitStream.mulApprox`, a signed-digit
stream of `streamVal x * streamVal y`. -/
theorem prodBody_digitProc {p pl dx dy J J' D b B : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ}
    (hp : P.body p = prodBody pl dx dy) (hdx : DigitProc P w W G pl dx Ok x J D b)
    (hdy : DigitProc P w W G pl dy Ok y J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hy : ∀ g, Ok g → IsSignedStream (y g)) (hvx : ∀ g, Ok g → |streamVal (x g)| ≤ 1)
    (hvy : ∀ g, Ok g → |streamVal (y g)| ≤ 1) (hD : 8 ≤ D)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G) (hW : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) (hJ : J' + 18 ≤ J) :
    DigitProc P w W G pl p Ok (fun g => diffDigit (mulApprox (x g) (y g))) J' D
      (b + 16 * D + 2000) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : RoomB W G pl J B g := roomB_of_le hW (hG g hg)
  have hFt : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl t, f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have hFt' : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl (t - 1), f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have h20 : 2 ^ 20 < 2 ^ B := by
    simpa [bandMargin, mulBaseMargin] using
      margin_lt_of_lt_maxBand (t := t) (k := 0) (by omega) hB (by have := two_le_maxBand t; omega)
  have h20' : 2 ^ 20 = 1048576 := by norm_num
  have hlt : ∀ s, (bandFoldMod (x g) (y g) s 4 (maxBand s)).toNat < 2 ^ 20 := fun s => by
    simpa [bandMargin, mulBaseMargin] using
      bandFoldMod_toNat_lt (x g) (y g) s (rem := maxBand s) (by have := two_le_maxBand s; omega)
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = (bandFoldMod (x g) (y g) (t - 1) 4 (maxBand (t - 1))).toNat :=
    ⟨_, rfl⟩
  have h₁ : A₁ < 2 ^ 20 := hA₁ ▸ hlt t
  have h₂ : A₂ < 2 ^ 20 := hA₂ ▸ hlt (t - 1)
  obtain ⟨a, ha⟩ : ∃ a, a = A₁ / 65536 + 16 * (1 - (1 - t)) := ⟨_, rfl⟩
  have hb : ∀ s aux A, aux ≤ 64 → A < 2 ^ 20 → ∀ u ∈ (bandFrame s 0 aux A).regs, u < 2 ^ B :=
    fun s aux A haux hA => bandFrame_bound (by simpa using Nat.one_lt_two_pow (n := B) (by
      by_contra h0; simp_all)) (by simpa [bandMargin, mulBaseMargin] using h20)
      (by simpa [bandMargin, mulBaseMargin] using hA) (by omega)
  obtain ⟨f₁, hf₁⟩ : ∃ f, f = bandFrame t 0 0 A₁ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f, f = bandFrame (t - 1) 0 a A₂ := ⟨_, rfl⟩
  have hb₁ : ∀ u ∈ f₁.regs, u < 2 ^ B := hf₁ ▸ hb t 0 A₁ (by omega) h₁
  have hb₂ : ∀ u ∈ f₂.regs, u < 2 ^ B := hf₂ ▸ hb (t - 1) a A₂ (by omega) h₂
  simp only [Frame.forall_mem_regs] at hb₁ hb₂
  have e₁ : f₁.r0 = 0 ∧ f₁.c1 = 0 ∧ f₁.c2 = 0 ∧ f₁.T = 0 ∧ f₁.A = A₁ := by
    subst hf₁; simp [bandFrame]
  have e₂ : f₂.c1 = 0 ∧ f₂.c2 = 0 ∧ f₂.aux = a ∧ f₂.A = A₂ := by subst hf₂; simp [bandFrame]
  have hm₁ : P.Runs w W G (mulRes pl dx dy) (write g pl t, zeroFrame.regs)
      (D * t + (b + 16 * D + 2000)) (write g pl t, f₁.regs) := by
    rw [hf₁, hA₁]
    exact mulRes_runs (f := zeroFrame) hg hdx hdy (hx g hg) (hy g hg) hD hR (by omega) hJB hB
      rfl rfl rfl (by simp [zeroFrame]) (by simp [zeroFrame, Frame.regs])
  have hN : D * (t - 1) + (b + 16 * D + 2000) ≤ D * t + (b + 16 * D + 2000) := by
    have := Nat.mul_le_mul_left D (Nat.sub_le t 1)
    omega
  have hm₂ : P.Runs w W G (mulRes pl dx dy) (write g pl (t - 1), { f₁ with aux := a }.regs)
      (D * t + (b + 16 * D + 2000)) (write g pl (t - 1), f₂.regs) := by
    rw [hf₂, hA₂]
    exact (mulRes_runs (t := t - 1) (f := { f₁ with aux := a }) hg hdx hdy (hx g hg) (hy g hg)
      hD hR (by omega) hJB hB e₁.2.1 e₁.2.2.1 e₁.2.2.2.1
      (by change a ≤ 64; omega) (by frame_bound)).mono hN
  have hrun : P.Runs w W G (prodBody pl dx dy) (write g pl t, []) (D * t + (b + 16 * D + 2000))
      (write g pl t, { f₂ with
        r0 := decodeCode (A₁ / 65536) (A₂ / 65536) t, c1 := A₁ / 65536,
        c2 := A₂ / 65536 }.regs) := by
    refine .seq (runs_assign_eq (hR t (by omega) [] (by simp) (by simp))
      (hFt zeroFrame (by simp [zeroFrame, Frame.regs])) rfl) <| .seq hm₁ <|
      .seq (runs_load_eq (hFt _ (by frame_bound))
        (hFt { f₁ with r0 := t } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD])) <|
      .seq (runs_assign_eq (hFt _ (by frame_bound))
        (hFt { f₁ with r0 := t, aux := a } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, ha, e₁])) <|
      .seq (runs_store_eq (hFt _ (by frame_bound))
        (hFt' { f₁ with r0 := t, aux := a } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, write_write])) <|
      .seq (runs_assign_eq (hFt' _ (by frame_bound))
        (hFt' { f₁ with aux := a } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, e₁])) <| .seq hm₂ <|
      .seq (runs_assign_eq (hFt' _ (by frame_bound))
        (hFt' { f₂ with c2 := A₂ / 65536 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, e₂])) <|
      .seq (runs_load_eq (hFt' _ (by frame_bound))
        (hFt' { f₂ with r0 := t - 1, c2 := A₂ / 65536 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD])) <|
      .seq (runs_store_eq (hFt' _ (by frame_bound))
        (hFt { f₂ with r0 := t - 1, c2 := A₂ / 65536 } (by frame_bound))
        (by
          simp only [Expr.eval_add, Expr.eval_reg, Expr.eval_div, Expr.eval_const,
            Frame.getD_regs_0, Frame.getD_regs_13, write_write]
          congr 1
          omega)) <|
      .seq (runs_assign_eq (hFt _ (by frame_bound))
        (hFt { f₂ with r0 := t, c2 := A₂ / 65536 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, e₂]; congr 2; omega)) <|
      .seq (runs_assign_eq (hFt _ (by frame_bound))
        (hFt { f₂ with r0 := t, c1 := A₁ / 65536, c2 := A₂ / 65536 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, e₂]; congr 2; omega))
      (runs_assign_eq (hFt _ (by frame_bound))
        (hFt _ (by have := decodeCode_lt (A₁ / 65536) (A₂ / 65536) t; frame_bound)) rfl)
  refine ⟨_, hrun, rfl, ?_⟩
  have hz : |streamVal (x g) * streamVal (y g)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hvx g hg) (hvy g hg) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hdig := diffDigit_isSignedStream hz (mulApprox_isScaledApprox (hx g hg) (hy g hg)) t
  simp only [Frame.getD_regs_0]
  rw [code_diffDigit hdig, hA₁, hA₂, bandFoldMod_toNat_div, bandFoldMod_toNat_div]

end Turing.CounterProgram.WithCalls.Digits
