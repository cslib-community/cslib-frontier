/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Line

/-!
# Fixed expressions as digit procedures

An expression of normalized streams (`Cslib.SignedDigitStream.NumExpr`) that is fixed in the
program, with leaves answered by digit procedures, is answered by one procedure per node: the
constant (`constBody`), the negation (`negBody`), the scaled sum (`avgBody` and `clipBody`), the
product (`prodBody`), and the maximum and the minimum (`selBody`). The procedures are numbered
by the paths of the nodes (`Compiled`): the node at the path `π` is the procedure `ix π`, its
operands are at `0 :: π` and `1 :: π`, and the average of a scaled sum at `2 :: π`. The
expression must be plain (`Cslib.SignedDigitStream.NumExpr.Plain`): reciprocals are not compiled,
and a scaled sum `add v r` needs `r ≤ v + 1`, so that it shifts to the left.

The places that a node can answer fall short of those of its operands by a fixed amount
(`exprNeed`), and its budget exceeds theirs by a fixed amount (`exprCost`); both add up
along the deepest path of the expression. A constant `p / q` keeps its remainder below `q` in a
register that is bounded through the places, so it loses `q - 1023` places.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.Compiled`: the bodies of the procedures of the nodes.
* `Turing.CounterProgram.WithCalls.Digits.exprNeed`,
  `Turing.CounterProgram.WithCalls.Digits.exprCost`: the places and the budget lost.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.Compiled.digitProc`: the procedure of the root answers
  the digits of the expression (`Cslib.SignedDigitStream.NumExpr.digits`).
* `Turing.CounterProgram.WithCalls.Digits.exprCost_le_mul`: the budget lost is at most linear in
  the cost of a place.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {ι : Type}

/-- `Compiled P pl ix lf π e`: the procedures numbered by `ix` answer the nodes of `e` placed at
the path `π`, with the leaf `i` answered by the procedure `lf i`. -/
@[expose] def Compiled (P : WithCalls) (pl : ℕ) (ix : List ℕ → ℕ) (lf : ι → ℕ) :
    List ℕ → NumExpr ι → Prop
  | π, .leaf i => ix π = lf i
  | π, .const p q => P.body (ix π) = constBody pl p q
  | π, .neg e => P.body (ix π) = negBody (ix (0 :: π)) ∧ Compiled P pl ix lf (0 :: π) e
  | π, .add v r a b => P.body (ix π) = clipBody pl (ix (2 :: π)) (v + 1 - r) ∧
      P.body (ix (2 :: π)) = avgBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .mul a b => P.body (ix π) = prodBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .maximum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) true ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | π, .minimum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) false ∧
      Compiled P pl ix lf (0 :: π) a ∧ Compiled P pl ix lf (1 :: π) b
  | _, .recip _ => False

/-- The places that the procedure of a constant `p / q` answers fewer than the place range: the
remainder below `q` must fit the registers. -/
@[expose] def constNeed (q : ℕ) : ℕ := q - 1023

/-- The places that the procedure of an expression answers fewer than its leaves. -/
@[expose] def exprNeed : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ q => constNeed q
  | .neg e => exprNeed e
  | .add v r a b => max (exprNeed a) (exprNeed b) + (v + 1 - r) + 10
  | .mul a b => max (exprNeed a) (exprNeed b) + 18
  | .maximum a b => max (exprNeed a) (exprNeed b) + 5
  | .minimum a b => max (exprNeed a) (exprNeed b) + 5
  | .recip _ => 0

/-- The budget that the procedure of an expression needs beyond its leaves, for the cost `D` of
a place. -/
@[expose] def exprCost (D : ℕ) : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ _ => 0
  | .neg e => exprCost D e + 1
  | .add v r a b => max (exprCost D a) (exprCost D b) + (v + 1 - r + 10) * D + 182
  | .mul a b => max (exprCost D a) (exprCost D b) + 16 * D + 2000
  | .maximum a b => max (exprCost D a) (exprCost D b) + 5 * D + 127
  | .minimum a b => max (exprCost D a) (exprCost D b) + 5 * D + 127
  | .recip _ => 0

/-- The budget of an expression grows at most linearly in the cost of a place. -/
theorem exprCost_le_mul {D : ℕ} (hD : 1 ≤ D) (e : NumExpr ι) : exprCost D e ≤ D * exprCost 1 e := by
  induction e with
  | leaf => simp [exprCost]
  | const => simp [exprCost]
  | neg e ih => simp only [exprCost]; nlinarith
  | recip => simp [exprCost]
  | add v r a b iha ihb =>
    simp only [exprCost]
    have h := max_le_max iha ihb
    rw [← mul_max_of_nonneg _ _ (Nat.zero_le D)] at h
    nlinarith
  | mul a b iha ihb | maximum a b iha ihb | minimum a b iha ihb =>
    simp only [exprCost]
    have h := max_le_max iha ihb
    rw [← mul_max_of_nonneg _ _ (Nat.zero_le D)] at h
    nlinarith

/-- A digit procedure answers equal streams. -/
theorem DigitProc.congr {pl d J D b : ℕ} {Ok : List ℕ → Prop} {x y : List ℕ → ℕ → ℤ}
    (h : DigitProc P w W G pl d Ok x J D b) (hxy : ∀ g, Ok g → x g = y g) :
    DigitProc P w W G pl d Ok y J D b := by
  intro g hg j hj
  rw [← hxy g hg]
  exact h g hg j hj

/-- A digit procedure answers at fewer places. -/
theorem DigitProc.anti {pl d J J' D b : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (h : DigitProc P w W G pl d Ok x J D b) (hJ : J' ≤ J) :
    DigitProc P w W G pl d Ok x J' D b :=
  fun g hg j hj => h g hg j (hj.trans hJ)

/-- A digit procedure answers on fewer global registers. -/
theorem DigitProc.of_imp {pl d J D b : ℕ} {Ok Ok' : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (h : DigitProc P w W G pl d Ok x J D b) (hOk : ∀ g, Ok' g → Ok g) :
    DigitProc P w W G pl d Ok' x J D b :=
  fun g hg => h g (hOk g hg)

private theorem abs_le_of_valid {x : List ℕ → ι → ℕ → Dig} {g : List ℕ} {e : NumExpr ι}
    (h : e.Valid fun i => streamVal fun j => (x g i j).val) :
    |streamVal fun j => (e.digits (x g) j).val| ≤ 1 := by
  rw [NumExpr.streamVal_digits _ h]
  exact NumExpr.abs_eval_le_one h

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **A compiled expression** is answered by the procedure of its root: if the expression is plain
with leaves `i` with `L i`, these leaves are digit procedures of their digits at the places up to
`J` within the budget `D * t + b`, the expression is valid for the values of the leaves, and the
places `J'` leave the room `exprNeed e`, then the root answers the digits of `e` at the places up
to `J'` within the budget `D * t + (b + exprCost D e)`. -/
theorem Compiled.digitProc {pl J D b B M : ℕ} {ix : List ℕ → ℕ} {lf : ι → ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ι → ℕ → Dig} {L : ι → Prop}
    (hleaf : ∀ i, L i → DigitProc P w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hD : 8 ≤ D)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hM : J + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) (hWB : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) :
    ∀ (e : NumExpr ι) (π : List ℕ) (J' : ℕ),
      e.Plain L →
      Compiled P pl ix lf π e →
      (∀ g, Ok g → e.Valid fun i => streamVal fun j => (x g i j).val) → J' + exprNeed e ≤ J →
      DigitProc P w W G pl (ix π) Ok (fun g t => (e.digits (x g) t).val) J' D
        (b + exprCost D e) := by
  have hGJ : ∀ {J'}, J' ≤ J → ∀ g, Ok g → ∀ j ≤ J', width (write g pl j) ≤ G :=
    fun hJ g hg j hj => hG g hg j (hj.trans hJ)
  have hsig : ∀ (e : NumExpr ι) g, IsSignedStream fun t => (e.digits (x g) t).val :=
    fun e g => isSignedStream_val _
  intro e
  induction e with
  | leaf i =>
    intro π J' hp hc _ hJ
    rw [show ix π = lf i from hc]
    exact (hleaf i hp).anti (by simpa [exprNeed] using hJ)
  | const p q =>
    intro π J' _ hb hv hJ g hg
    obtain ⟨hpq, hq0⟩ : p ≤ q ∧ 0 < q := hv g hg
    have hq : q ≤ J' + constNeed q + 1023 := by unfold constNeed; omega
    have hJ' : J' + constNeed q ≤ J := hJ
    have hr : |((p : ℚ) / (q : ℕ))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hq0)]
      exact_mod_cast hpq
    refine DigitProc.congr (y := fun g t => ((NumExpr.const p q).digits (x g) t).val)
      ((constBody_digitProc (w := w) (D := D) (J := J' + constNeed q)
        (b := b + exprCost D (NumExpr.const p q : NumExpr ι))
        (Ok := Ok) hb hq0 hpq hq (hGJ hJ') (by omega) hWM).anti
          (Nat.le_add_right J' _)) (fun g _ => ?_) g hg
    funext t
    simp only [NumExpr.digits, ofApprox]
    exact (toDig_val (ratStream_isSignedStream hr t)).symm
  | neg e ih =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hc⟩ := hc
    have h := ih (0 :: π) J' hp hc hv (by simpa [exprNeed] using hJ)
    have hJ' : J' ≤ J := by have := hJ; simp only [exprNeed] at this; omega
    refine (negBody_digitProc hb h (fun g _ => hsig e g) (hGJ hJ') (by omega)).congr
      fun g _ => ?_
    funext t
    exact (digits_neg_val (x g) e t).symm
  | add v r a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hrv, hpa, hpc⟩ := hp
    obtain ⟨hb, havg, hca, hcc⟩ := hc
    simp only [exprNeed] at hJ
    set s := v + 1 - r
    have ha := (iha (0 :: π) (J' + s + 10) hpa hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCost D c)) b)
    have hc' := (ihc (1 :: π) (J' + s + 10) hpc hcc (fun g hg => (hv g hg).2.1)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCost D a) _) b)
    have hav := avgBody_digitProc (J' := J' + s + 5) havg ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g)
      (fun g hg => abs_le_of_valid (hv g hg).1) (fun g hg => abs_le_of_valid (hv g hg).2.1)
      (by omega) (hGJ (by omega)) (by omega) hWM (by omega)
    have hsa : ∀ g, Ok g → IsSignedStream (diffDigit (pairAvgApprox
        (fun t => (a.digits (x g) t).val) (fun t => (c.digits (x g) t).val))) := fun g hg => by
      have h1 := abs_le_of_valid (hv g hg).1
      have h2 := abs_le_of_valid (hv g hg).2.1
      refine diffDigit_isSignedStream ?_ (pairAvgApprox_isScaledApprox (hsig a g) (hsig c g))
      rw [abs_div, abs_two]
      linarith [abs_add_le (streamVal fun t => (a.digits (x g) t).val)
        (streamVal fun t => (c.digits (x g) t).val)]
    refine ((clipBody_digitProc (J' := J') hb hav hsa (by omega) (hGJ (by omega)) (by omega) hWM
      (by omega)).mono ?_).congr fun g hg => ?_
    · simp only [exprCost, s]
      have : (v + 1 - r + 5) * D + 5 * D = (v + 1 - r + 10) * D := by ring
      omega
    · funext t
      rw [digits_add_val (x g) v r (abs_le_of_valid (hv g hg).1)
        (abs_le_of_valid (hv g hg).2.1) t]
      congr 2
      push_cast [s, Nat.cast_sub hrv]
      ring
  | mul a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeed] at hJ
    have ha := (iha (0 :: π) (J' + 18) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCost D c)) b)
    have hc' := (ihc (1 :: π) (J' + 18) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCost D a) _) b)
    refine ((prodBody_digitProc (J' := J') hb ha hc' (fun g _ => hsig a g) (fun g _ => hsig c g)
      (fun g hg => abs_le_of_valid (hv g hg).1) (fun g hg => abs_le_of_valid (hv g hg).2) hD
      (hGJ (by omega)) hWB (by omega) (by omega) le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCost]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_mul_le_one (abs_le_of_valid (hv g hg).1)
        (abs_le_of_valid (hv g hg).2)) (mulApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | maximum a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeed] at hJ
    have ha := (iha (0 :: π) (J' + 5) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCost D c)) b)
    have hc' := (ihc (1 :: π) (J' + 5) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCost D a) _) b)
    refine ((selBody_digitProc (J' := J') true hb ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g) (fun g hg => abs_le_of_valid (hv g hg).1)
      (fun g hg => abs_le_of_valid (hv g hg).2) (by omega) (hGJ (by omega)) (by omega) hWM
      le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCost]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_max_of_le_left
        (abs_le.1 (abs_le_of_valid (hv g hg).1)).1, max_le (abs_le.1 (abs_le_of_valid
          (hv g hg).1)).2 (abs_le.1 (abs_le_of_valid (hv g hg).2)).2⟩)
        (maxApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | minimum a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeed] at hJ
    have ha := (iha (0 :: π) (J' + 5) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCost D c)) b)
    have hc' := (ihc (1 :: π) (J' + 5) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCost D a) _) b)
    refine ((selBody_digitProc (J' := J') false hb ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g) (fun g hg => abs_le_of_valid (hv g hg).1)
      (fun g hg => abs_le_of_valid (hv g hg).2) (by omega) (hGJ (by omega)) (by omega) hWM
      le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCost]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_min (abs_le.1 (abs_le_of_valid
          (hv g hg).1)).1 (abs_le.1 (abs_le_of_valid (hv g hg).2)).1, min_le_of_left_le
          (abs_le.1 (abs_le_of_valid (hv g hg).1)).2⟩)
        (minApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | recip a _ =>
    intro π J' hp
    exact hp.elim

end Turing.CounterProgram.WithCalls.Digits
