/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Elementary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Terms with coefficients known at run time as digit procedures

A term of a sum of the estimator is a coefficient `± p / q` times an operand stream, or zero if a
test fails: for the increments of a row, the coefficient of a descriptor and its value operand,
kept only if the descriptor ends at the requested endpoint. The numerator and the denominator of
the coefficient depend on the descriptor and the slack of its group, and the sign on the
descriptor, so they are not constants of the program. Here they are read from global registers.

* `constVarBody`: the constant `p / q` with `p` and `q` in global registers, by long division.
  Unlike `Turing.CounterProgram.WithCalls.Digits.constBody`, the remainder lives in a frame
  register, so its width grows with `q`; the procedure calls nothing, so this width is not
  charged to any budget.
* `termBody`: the product of the constant with an operand
  (`Turing.CounterProgram.WithCalls.Digits.prodBody`), negated
  (`Turing.CounterProgram.WithCalls.Digits.negBody`) if a flag in a global register is set.
* `gateBody`: a digit procedure asked only if a test procedure (`TestProc`, a value procedure
  `ValProc` answering `0` or `1`) answers `1`, and the zero digit otherwise.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.constVarBody_digitProc`: the digits of
  `Cslib.SignedDigitStream.ratStream (p / q)`.
* `Turing.CounterProgram.WithCalls.Digits.termBody_digitProc`: the digits of the term.
* `Turing.CounterProgram.WithCalls.Digits.gateBody_digitProc`: the gated digits.
* `Turing.CounterProgram.WithCalls.Digits.branchBody_digitProc`: the digits of one of two
  procedures, chosen by a global register.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### Constants read from global registers -/

/-- The constant `p / q` with `p` in global register `pr` and `q` in global register `qr`: at
the place `t ≥ 1`, double the remainder `p % q` modulo `q` for `t - 1` times and answer the next
binary digit; at the place `0`, answer `p / q`. It calls no procedure. -/
@[expose] def constVarBody (pl pr qr : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.load 2 qr) <| .seq (.load 1 pr) <|
  .seq (.assign 1 (.mod (.reg 1) (.reg 2))) <|
  .ite (.reg 0) (.const 1)
    (.seq (.load 1 pr) (.assign 0 (.add (.div (.reg 1) (.reg 2)) (.const 6)))) <|
  .seq (.assign 0 (.sub (.reg 0) (.const 1))) <|
  .seq (.loop (.const 0) (.reg 0) (.seq (.assign 1 (.mod (.mul (.const 2) (.reg 1)) (.reg 2)))
    (.assign 0 (.sub (.reg 0) (.const 1)))))
  (.assign 0 (.add (.div (.mul (.const 2) (.reg 1)) (.reg 2)) (.const 6)))

/-- **The constant** `p / q` read from global registers, for `0 < q` and `p ≤ q`, answers the
digits of `Cslib.SignedDigitStream.ratStream (p / q)` within any budget, if three local registers
with values up to `V` fit, for a bound `V` of the places and of `q`. -/
theorem constVarBody_digitProc {c pl pr qr J D b V : ℕ} {Ok : List ℕ → Prop}
    (hc : P.body c = constVarBody pl pr qr) (hpl : pl ≠ pr ∧ pl ≠ qr)
    (hq : ∀ g, Ok g → 0 < g.getD qr 0 ∧ g.getD pr 0 ≤ g.getD qr 0 ∧ g.getD qr 0 ≤ V)
    (hJ : J + 7 ≤ V) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl c Ok
      (fun g => ratStream ((g.getD pr 0 : ℚ) / (g.getD qr 0 : ℕ))) J D b := by
  intro g hg t ht _ rfl
  rw [hc]
  obtain ⟨hq0, hpq, hqV⟩ := hq g hg
  set p := g.getD pr 0
  set q := g.getD qr 0
  set g₀ := write g pl t
  have hp₀ : g₀.getD pr 0 = p := by rw [getD_write, ite_eq_right_iff.2 fun h => absurd h hpl.1.symm]
  have hq₀ : g₀.getD qr 0 = q := by rw [getD_write, ite_eq_right_iff.2 fun h => absurd h hpl.2.symm]
  have hF : ∀ r : List ℕ, r.length ≤ 3 → (∀ v ∈ r, v ≤ V) → Fits W G (g₀, r) := fun r hl hr =>
    ⟨hG g hg t ht, width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans hWV)⟩
  have hpq' : p / q ≤ 1 := (Nat.div_le_div_right hpq).trans (Nat.div_self hq0).le
  have hmq : ∀ m, m % q ≤ V := fun m => (Nat.mod_lt m hq0).le.trans hqV
  have hd2 : ∀ m, 2 * (m % q) / q ≤ 1 := fun m =>
    Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hq0).2 (by have := Nat.mod_lt m hq0; omega))
  have hloop : ∀ k ≤ J, ∀ m < q, P.Runs w W G (.loop (.const 0) (.reg 0)
      (.seq (.assign 1 (.mod (.mul (.const 2) (.reg 1)) (.reg 2)))
        (.assign 0 (.sub (.reg 0) (.const 1))))) (g₀, [k, m, q]) (D * t + b)
      (g₀, [0, (divStep q)^[k] m, q]) := by
    intro k
    induction k with
    | zero =>
      intro _ m hm
      exact .loop_ge (hF _ (by simp) (by bound_entries)) (by simp [Expr.eval])
    | succ k ih =>
      intro hk m hm
      have hm' : divStep q m < q := Nat.mod_lt _ hq0
      refine .loop_lt (by simp [Expr.eval]) (.seq (runs_assign_eq (r' := [k + 1, divStep q m, q])
        (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
        (by simp [write, Expr.eval, divStep]))
        (runs_assign_eq (r' := [k, divStep q m, q]) (hF _ (by simp) (by bound_entries))
          (hF _ (by simp) (by bound_entries)) (by simp [write, Expr.eval])))
        (ih (by omega) _ hm')
  have r₁ : P.Runs w W G (.load 0 pl) (g₀, []) (D * t + b) (g₀, [t]) :=
    runs_load_eq (hF _ (by simp) (by simp)) (hF _ (by simp) (by bound_entries))
      (by simp [write, g₀, getD_write_self])
  have r₂ : P.Runs w W G (.load 2 qr) (g₀, [t]) (D * t + b) (g₀, [t, 0, q]) :=
    runs_load_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, hq₀])
  have r₃ : P.Runs w W G (.load 1 pr) (g₀, [t, 0, q]) (D * t + b) (g₀, [t, p, q]) :=
    runs_load_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
      (by simp [write, hp₀])
  have r₄ : P.Runs w W G (.assign 1 (.mod (.reg 1) (.reg 2))) (g₀, [t, p, q]) (D * t + b)
      (g₀, [t, p % q, q]) :=
    runs_assign_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp)
      (by have := hmq p; bound_entries)) (by simp [write, Expr.eval])
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · have r₅ : P.Runs w W G (.load 1 pr) (g₀, [0, p % q, q]) (D * 0 + b) (g₀, [0, p, q]) :=
      runs_load_eq (hF _ (by simp) (by have := hmq p; bound_entries))
        (hF _ (by simp) (by bound_entries)) (by simp [write, hp₀])
    have r₆ : P.Runs w W G (.assign 0 (.add (.div (.reg 1) (.reg 2)) (.const 6)))
        (g₀, [0, p, q]) (D * 0 + b) (g₀, [p / q + 6, p, q]) :=
      runs_assign_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
        (by simp [write, Expr.eval])
    refine ⟨_, .seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.ite_lt (by simp) (.seq r₅ r₆))))), rfl, ?_⟩
    change _ = code (ratStream ((p : ℚ) / (q : ℕ)) 0)
    rw [ratStream_natCast_div]
    simp only [code, ↓reduceIte, List.getD_cons_zero]
    have : (Nat.cast (R := ℤ) (p / q)) ≤ 1 := by exact_mod_cast hpq'
    have := Int.natCast_nonneg (p / q)
    omega
  · have hl := hloop (t - 1) (by omega) (p % q) (Nat.mod_lt _ hq0)
    rw [divStep_iterate] at hl
    have hd := hd2 (2 ^ (t - 1) * p)
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (t - 1) * p % q = m := ⟨_, rfl⟩
    have hmV : m ≤ V := hm ▸ hmq _
    rw [hm] at hl hd
    have r₅ : P.Runs w W G (.assign 0 (.sub (.reg 0) (.const 1))) (g₀, [t, p % q, q]) (D * t + b)
        (g₀, [t - 1, p % q, q]) :=
      runs_assign_eq (hF _ (by simp) (by have := hmq p; bound_entries))
        (hF _ (by simp) (by have := hmq p; bound_entries)) (by simp [write, Expr.eval])
    have r₆ : P.Runs w W G (.assign 0 (.add (.div (.mul (.const 2) (.reg 1)) (.reg 2)) (.const 6)))
        (g₀, [0, m, q]) (D * t + b) (g₀, [2 * m / q + 6, m, q]) :=
      runs_assign_eq (hF _ (by simp) (by bound_entries)) (hF _ (by simp) (by bound_entries))
        (by simp [write, Expr.eval])
    refine ⟨_, .seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.ite_ge (by simp; omega)
      (.seq r₅ (.seq hl r₆)))))), rfl, ?_⟩
    change _ = code (ratStream ((p : ℚ) / (q : ℕ)) t)
    rw [ratStream_natCast_div]
    simp only [code, Nat.pos_iff_ne_zero.1 ht0, ↓reduceIte, List.getD_cons_zero, hm]
    have : (Nat.cast (R := ℤ) (2 * m / q)) ≤ 1 := by exact_mod_cast hd
    have := Int.natCast_nonneg (2 * m / q)
    omega

/-- `|p / q| ≤ 1` as a rational, for `p ≤ q`. -/
private theorem abs_div_le_one {p q : ℕ} (hpq : p ≤ q) : |((p : ℚ) / (q : ℕ))| ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hq)]
  exact_mod_cast hpq

/-- The digits of a constant `p / q ≤ 1` times a normalized expression are the product digits of
the constant and the digits of the expression, as answered by `termBody`. -/
theorem digits_mul_const_val {ι : Type} (x : ι → ℕ → Dig) {p q : ℕ} (hpq : p ≤ q) (e : NumExpr ι)
    (he : |streamVal fun j => (e.digits x j).val| ≤ 1) (t : ℕ) :
    ((NumExpr.mul (.const p q) e).digits x t).val =
      diffDigit (mulApprox (ratStream ((p : ℚ) / (q : ℕ))) fun j => (e.digits x j).val) t := by
  have hr := abs_div_le_one hpq
  have hc : (fun j => ((NumExpr.const p q : NumExpr ι).digits x j).val) =
      ratStream ((p : ℚ) / (q : ℕ)) := by
    funext j
    simp only [NumExpr.digits, ofApprox]
    exact toDig_val (ratStream_isSignedStream hr j)
  have hcv : |streamVal (ratStream ((p : ℚ) / (q : ℕ)))| ≤ 1 := by
    rw [streamVal_ratStream hr]
    exact_mod_cast hr
  have h1 : |streamVal (ratStream ((p : ℚ) / (q : ℕ))) *
      streamVal fun j => (e.digits x j).val| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hcv he (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hd : (NumExpr.mul (.const p q) e).digits x t = ofApprox (mulApprox
      (fun j => ((NumExpr.const p q : NumExpr ι).digits x j).val)
        fun j => (e.digits x j).val) t := rfl
  rw [hd, hc]
  exact toDig_val (diffDigit_isSignedStream h1
    (mulApprox_isScaledApprox (ratStream_isSignedStream hr) (isSignedStream_val _)) t)

/-- The digits of a negated expression are the negated digits. -/
theorem digits_neg_val {ι : Type} (x : ι → ℕ → Dig) (e : NumExpr ι) (t : ℕ) :
    ((NumExpr.neg e).digits x t).val = -(e.digits x t).val :=
  toDig_val (by rw [IsSignedDigit, abs_neg]; exact isSignedStream_val _ t)

/-! ### Terms -/

/-- The numbers of the procedures of a term and of its global registers. -/
structure TermIdx where
  /-- The term: the product, negated if the flag is set. -/
  self : ℕ
  /-- The negated product. -/
  neg : ℕ
  /-- The product of the coefficient and the operand. -/
  mul : ℕ
  /-- The magnitude of the coefficient. -/
  cst : ℕ
  /-- The operand. -/
  opnd : ℕ
  /-- The global register of the numerator of the coefficient. -/
  num : ℕ
  /-- The global register of the denominator of the coefficient. -/
  den : ℕ
  /-- The global register of the sign flag: `0` for a positive term. -/
  flag : ℕ

/-- The term: the product of the coefficient and the operand, negated if the flag is not `0`. -/
@[expose] def termBody (a : TermIdx) : Stmt :=
  .seq (.load 0 a.flag) <| .ite (.reg 0) (.const 1) (.call 0 a.mul [])
    (.seq (.assign 0 (.const 0)) (.call 0 a.neg []))

/-- The digits of a term: the product digits of the coefficient `num / den` and the operand `y`,
negated if the flag is set. -/
@[expose] def termX (a : TermIdx) (y : List ℕ → ℕ → ℤ) (g : List ℕ) (j : ℕ) : ℤ :=
  let T := diffDigit (mulApprox (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g))
  if g.getD a.flag 0 = 0 then T j else -T j

/-- **A term with a coefficient read from global registers.** If the bodies at the numbers `a`
are the term, the negation, the product of the constant and the operand, and the constant, the
operand answers a normalized stream `y`, and the coefficient is at most one, then `a.self`
answers the digits of the term (`termX`) at the places up to `J'`, with `J' + 18 ≤ J`. -/
theorem termBody_digitProc {a : TermIdx} {pl J J' D b B V : ℕ} {Ok : List ℕ → Prop}
    {y : List ℕ → ℕ → ℤ}
    (hself : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (hpl : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag)
    (hy : DigitProc P w W G pl a.opnd Ok y J D b) (hys : ∀ g, Ok g → IsSignedStream (y g))
    (hyv : ∀ g, Ok g → |streamVal (y g)| ≤ 1)
    (hq : ∀ g, Ok g → 0 < g.getD a.den 0 ∧ g.getD a.num 0 ≤ g.getD a.den 0 ∧
      g.getD a.den 0 ≤ V ∧ g.getD a.flag 0 ≤ V)
    (hJV : J + 7 ≤ V) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) (hJ : J' + 18 ≤ J) :
    DigitProc P w W G pl a.self Ok (termX a y) J' D (b + 16 * D + 2008) := by
  have hc := constVarBody_digitProc (w := w) (D := D) (b := b) hcst ⟨hpl.1, hpl.2.1⟩
    (fun g hg => ⟨(hq g hg).1, (hq g hg).2.1, (hq g hg).2.2.1⟩) hJV hG hWV
  have hrs : ∀ g, Ok g → IsSignedStream
      (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) := fun g hg =>
    ratStream_isSignedStream (abs_div_le_one (hq g hg).2.1)
  have hrv : ∀ g, Ok g →
      |streamVal (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ)))| ≤ 1 := fun g hg => by
    rw [streamVal_ratStream (abs_div_le_one (hq g hg).2.1)]
    exact_mod_cast abs_div_le_one (hq g hg).2.1
  have hm := prodBody_digitProc (J' := J') hmul hc hy hrs hys hrv hyv hD hG hW hJB hB hJ
  have hms : ∀ g, Ok g → IsSignedStream (diffDigit (mulApprox
      (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g))) := fun g hg => by
    have h1 : |streamVal (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) *
        streamVal (y g)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hrv g hg) (hyv g hg) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact diffDigit_isSignedStream h1 (mulApprox_isScaledApprox (hrs g hg) (hys g hg))
  have hn := negBody_digitProc hneg hm hms (fun g hg j hj => hG g hg j (by omega))
    (by omega)
  intro g hg t ht _ rfl
  rw [hself]
  have hGt := hG g hg t (by omega)
  obtain ⟨-, -, -, hfV⟩ := hq g hg
  have hF : ∀ r : List ℕ, r.length ≤ 3 → (∀ v ∈ r, v ≤ V) → Fits W G (write g pl t, r) :=
    fun r hl hr => ⟨hGt, width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans hWV)⟩
  have hcode : ∀ d : ℤ, IsSignedDigit d → code d ≤ V := fun d hd =>
    (code_le hd).trans (by omega)
  have hfl : (write g pl t).getD a.flag 0 = g.getD a.flag 0 := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h.symm hpl.2.2]
  have hw0 : width [0] ≤ 3 := by decide
  set T := diffDigit (mulApprox (ratStream ((g.getD a.num 0 : ℚ) / (g.getD a.den 0 : ℕ))) (y g))
  have hTs : IsSignedStream T := hms g hg
  by_cases hf : g.getD a.flag 0 = 0
  · have r₂ := hm.runs_call (g := g) (r := [0]) (i := 0) (n := D * t + (b + 16 * D + 2008)) hg ht
      (hF _ (by simp) (by bound_entries)) (hF _ (by simp [write])
        (forall_mem_write (by simp) (Nat.zero_le _) (hcode _ (hTs t)))) (by omega)
    simp only [write, List.tail_cons] at r₂
    refine ⟨_, .seq (runs_load_eq (r' := [0]) (hF _ (by simp) (by simp))
      (hF _ (by simp) (by bound_entries)) (by simp [write, hfl, hf])) (.ite_lt (by simp) r₂),
      rfl, ?_⟩
    simp [termX, hf]
  · have r₃ := hn.runs_call (g := g) (r := [0]) (i := 0) (n := D * t + (b + 16 * D + 2008)) hg
      ht (hF _ (by simp) (by bound_entries)) (hF _ (by simp [write])
        (forall_mem_write (by simp) (Nat.zero_le _) (hcode _ (hTs t).neg))) (by omega)
    simp only [write, List.tail_cons] at r₃
    refine ⟨_, .seq (runs_load_eq (r' := [g.getD a.flag 0]) (hF _ (by simp) (by simp))
      (hF _ (by simp) (by bound_entries)) (by simp [write, hfl]))
      (.ite_ge (by simp; omega) (.seq (runs_assign_eq (r' := [0]) (hF _ (by simp)
        (by bound_entries)) (hF _ (by simp) (by bound_entries)) (by simp [write])) r₃)),
      rfl, ?_⟩
    simp [termX, hf]

/-! ### Gates -/

/-- `ValProc P w W G pl d Ok v J n`: procedure `d` answers the value `v`. For global registers
`g` with `Ok g` and a place `j ≤ J` in the place register `pl`, started without arguments, it
returns `v g` and ends with the same global registers, within the budget `n`. -/
@[expose] def ValProc (P : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
    (v : List ℕ → ℕ) (J n : ℕ) : Prop :=
  ∀ g, Ok g → ∀ j ≤ J, P.Triple w W G n (· = (write g pl j, [])) (P.body d)
    fun y => y.1 = write g pl j ∧ y.2.getD 0 0 = v g

/-- `TestProc P w W G pl d Ok T J n`: procedure `d` answers whether `T` holds: it answers `1` if
`T g` and `0` otherwise (`ValProc`). -/
@[expose] def TestProc (P : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
    (T : List ℕ → Bool) (J n : ℕ) : Prop :=
  ValProc P w W G pl d Ok (fun g => if T g then 1 else 0) J n

/-- Ask the test procedure `tst`; if it answers `1`, ask the digit procedure `d`, and answer the
code `6` of the zero digit otherwise. -/
@[expose] def gateBody (tst d : ℕ) : Stmt :=
  .seq (.call 0 tst []) <| .ite (.reg 0) (.const 1) (.assign 0 (.const 6))
    (.seq (.assign 0 (.const 0)) (.call 0 d []))

/-- **A gated digit.** If the body at `self` is `gateBody tst d`, the procedure `tst` tests `T` and
`d` answers the digits `x` where `T` holds, then `self` answers `x` where `T` holds and the zero
digit elsewhere. A waiting frame holds one register with a value at most `12`. -/
theorem gateBody_digitProc {self tst d pl J D b n : ℕ} {Ok : List ℕ → Prop}
    {T : List ℕ → Bool} {x : List ℕ → ℕ → ℤ}
    (hb : P.body self = gateBody tst d) (htst : TestProc P w W G pl tst Ok T J n)
    (hd : DigitProc P w W G pl d (fun g => Ok g ∧ T g) x J D b)
    (hx : ∀ g, Ok g → T g → IsSignedStream (x g))
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hW : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok (fun g j => if T g then x g j else 0) J D (max b n + 4) := by
  intro g hg t ht _ rfl
  rw [hb]
  have hGt := hG g hg t ht
  have hF : ∀ v ≤ 12, Fits W G (write g pl t, [v]) := fun v hv =>
    ⟨hGt, width_le_of_le (N := 12) (by simpa using hv) (by simpa using hW)⟩
  have hw0 : width [0] ≤ 3 := by decide
  obtain ⟨⟨g', r'⟩, hr, hg', hv⟩ := htst g hg t ht _ rfl
  dsimp only at hg' hv
  subst hg'
  have hcall : ∀ v ≤ 12, r'.getD 0 0 = v → P.Runs w W G (.call 0 tst []) (write g pl t, [])
      (D * t + (max b n + 4)) (write g pl t, [v]) := fun v hv12 hrv => by
    have := Runs.call (P := P) (w := w) (i := 0) (p := tst) (args := []) (r := [])
      (n := D * t + (max b n + 4)) ⟨hGt, by simp⟩ hr (by rw [hrv]; exact hF v hv12)
      (by simp; omega)
    simpa [write, hrv] using this
  cases hT : T g
  · have hc := hcall 0 (by omega) (by simp [hv, hT])
    refine ⟨_, .seq hc (.ite_lt (by simp) (runs_assign_eq (r' := [6]) (hF _ (by omega))
      (hF _ (by omega)) (by simp [write]))), rfl, ?_⟩
    simp [hT, code]
  · have hc := hcall 1 (by omega) (by simp [hv, hT])
    have r₂ := hd.runs_call (g := g) (r := [0]) (i := 0) (n := D * t + (max b n + 4)) ⟨hg, hT⟩ ht
      (hF _ (by omega)) (by simpa [write] using hF _ (code_le (hx g hg hT t))) (by omega)
    simp only [write, List.tail_cons] at r₂
    refine ⟨_, .seq hc (.ite_ge (by simp) (.seq (runs_assign_eq (r' := [0]) (hF _ (by omega))
      (hF _ (by omega)) (by simp [write])) r₂)), rfl, ?_⟩
    simp [hT]

/-! ### Branches -/

/-- Ask the digit procedure `d₀` if the global register `fr` holds `0`, and `d₁` otherwise. -/
@[expose] def branchBody (fr d₀ d₁ : ℕ) : Stmt :=
  .seq (.load 0 fr) <| .ite (.reg 0) (.const 1) (.call 0 d₀ [])
    (.seq (.assign 0 (.const 0)) (.call 0 d₁ []))

/-- **A branch on a global register.** If the body at `self` is `branchBody fr d₀ d₁`, `d₀`
answers the digits `x` where the global register `fr` holds `0` and `d₁` where it does not, then
`self` answers `x`. A waiting frame holds one register with a value at most `V`. -/
theorem branchBody_digitProc {self fr d₀ d₁ pl J D b V : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → ℕ → ℤ} (hb : P.body self = branchBody fr d₀ d₁) (hpl : pl ≠ fr)
    (h₀ : DigitProc P w W G pl d₀ (fun g => Ok g ∧ g.getD fr 0 = 0) x J D b)
    (h₁ : DigitProc P w W G pl d₁ (fun g => Ok g ∧ g.getD fr 0 ≠ 0) x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hfV : ∀ g, Ok g → g.getD fr 0 ≤ V) (hV : 12 ≤ V)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok x J D (b + 4) := by
  intro g hg t ht _ rfl
  rw [hb]
  have hGt := hG g hg t ht
  have hF : ∀ r : List ℕ, r.length ≤ 3 → (∀ v ∈ r, v ≤ V) → Fits W G (write g pl t, r) :=
    fun r hl hr => ⟨hGt, width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans hWV)⟩
  have hcode : code (x g t) ≤ V := (code_le (hx g hg t)).trans hV
  have hfl : (write g pl t).getD fr 0 = g.getD fr 0 := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h.symm hpl]
  have hfV' := hfV g hg
  by_cases hf : g.getD fr 0 = 0
  · have r₂ := h₀.runs_call (g := g) (r := [0]) (i := 0) (n := D * t + (b + 4)) ⟨hg, hf⟩ ht
      (hF _ (by simp) (by bound_entries)) (hF _ (by simp [write])
        (forall_mem_write (by simp) (Nat.zero_le _) hcode)) (by simp [width]; omega)
    simp only [write, List.tail_cons] at r₂
    exact ⟨_, .seq (runs_load_eq (r' := [0]) (hF _ (by simp) (by simp))
      (hF _ (by simp) (by bound_entries)) (by simp [write, hfl, hf])) (.ite_lt (by simp) r₂),
      rfl, by simp⟩
  · have r₂ := h₁.runs_call (g := g) (r := [0]) (i := 0) (n := D * t + (b + 4)) ⟨hg, hf⟩ ht
      (hF _ (by simp) (by bound_entries)) (hF _ (by simp [write])
        (forall_mem_write (by simp) (Nat.zero_le _) hcode)) (by simp [width]; omega)
    simp only [write, List.tail_cons] at r₂
    exact ⟨_, .seq (runs_load_eq (r' := [g.getD fr 0]) (hF _ (by simp) (by simp))
      (hF _ (by simp) (by bound_entries)) (by simp [write, hfl]))
      (.ite_ge (by simp; omega) (.seq (runs_assign_eq (r' := [0]) (hF _ (by simp)
        (by bound_entries)) (hF _ (by simp) (by bound_entries)) (by simp [write])) r₂)),
      rfl, by simp⟩

end Turing.CounterProgram.WithCalls.Digits
