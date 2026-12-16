/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Contribution
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Copy

/-!
# The contribution of a descriptor as a digit procedure

The leaf of the increment sum of a group (`DescriptorRead.incrementDigits`,
`Turing.CounterProgram.WithCalls.Digits.SumHyp`) answers the contribution digits of a descriptor
(`Desc.contributionDigits`). Its fields are decoded into global registers; this file assembles
the procedures that read them:

* the gated term (`gatedTerm_digitProc`, `contributionDigits_digitProc`): the endpoint test
  (`Turing.CounterProgram.WithCalls.Digits.gateBody`) and the coefficient
  `Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`
  (`Turing.CounterProgram.WithCalls.Digits.termBody`) around the value operand;
* the value operand: where the endpoint test passes, the visit prelude passes
  (`Desc.visitPrelude_of_encodedEndpoint`), and the operand is the line of the descriptor
  (`Desc.portDigits_of_visit`), chosen by the kind of the descriptor
  (`lineDispatch_digitProc`, by `Turing.CounterProgram.WithCalls.Digits.branchBody`);
* the lines of exact kind (`exactLine_digitProc`, by
  `Turing.CounterProgram.WithCalls.Digits.unitVarBody`) and of copy kind (`copyLine_digitProc`,
  by the compiled copies of `copyDigits_digitProc`).

The lines of product kind (the product port and `Turing.CounterProgram.WithCalls.Digits.scaleBody`,
`productDigits_val`) and of the other kinds (a row read) enter as digit procedures, as do the
endpoint test and the rows and detectors read by a copy.

## Main results

* `gatedTerm_digitProc`, `contributionDigits_digitProc`: the gated term answers the contribution
  digits.
* `lineDispatch_digitProc`: the line chosen by the kind.
* `exactLine_digitProc`, `copyLine_digitProc`: the lines of exact and of copy kind.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM

/-- Whether a kind is a copy. -/
@[expose] def DescKind.isCopy {S : Type} : DescKind S → Bool
  | .copy _ _ => true
  | _ => false

namespace Desc

variable {m : ℕ}

/-- A descriptor with an endpoint passes the visit prelude. -/
theorem visitPrelude_of_encodedEndpoint (D : Desc m) {port : ℕ → ℕ → Option ℕ}
    {p : EstimatorParams} {τ : RowTaskData m} {rounds N M d P : ℕ} {σ : EnvData 3}
    {lookup : RowCallData m → ℕ → Option ℕ} {x y : ℕ}
    (h : D.encodedEndpoint port p τ rounds N M d P σ lookup x = some y) :
    ∃ v, D.visitPrelude p τ M d P σ x = some v := by
  unfold encodedEndpoint at h
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v => exact ⟨v, rfl⟩

/-- At a visit, the value operand is the line of the descriptor. -/
theorem portDigits_of_visit (D : Desc m) {read : DescriptorRead m} {c : ℕ} {p : EstimatorParams}
    {τ : RowTaskData m} {rounds N M d P : ℕ} {σ : EnvData 3} {x : ℕ} {v : DescVisitData}
    (h : D.visitPrelude p τ M d P σ x = some v) :
    D.portDigits read c p τ rounds N M d P σ x = D.lineDigits read c τ rounds N d P v x := by
  rw [portDigits, h, Option.elim_some]

/-- The line of an exact descriptor. -/
theorem lineDigits_of_exact (D : Desc m) (read : DescriptorRead m) (c : ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ) (h : D.kind = .exact) :
    D.lineDigits read c τ rounds N d P v x =
      exactBinDigit c (D.exponent τ.frame.a d) (read.baseCount x (D.left % N)) := by
  rw [lineDigits, h]

/-- The line of a copy descriptor. -/
theorem lineDigits_of_copy (D : Desc m) (read : DescriptorRead m) (c : ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ) {i j : Fin (m + 1)} (h : D.kind = .copy i j) :
    D.lineDigits read c τ rounds N d P v x =
      let r : RowCallData m :=
        ⟨τ.copy P (D.exponent τ.frame.a d) i j, v.tableBudget, v.environment, D.left % N⟩
      copyDigits (decide (i = 0)) rounds (read.row r (x / (m + 1)))
        fun l => read.vector (r.sourceDetectorCall l) (x / (m + 1)) := by
  rw [lineDigits, h]

end Desc

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The gated term -/

/-- **A gated term.** Let `self` ask the test `tst` of `T` and then the term `a` (`termBody`),
whose operand `a.opnd` answers normalized digits `z` where `T` holds, and whose global registers
hold the numerator `num`, the denominator `den` and the sign flag of `neg`. Then `self` answers the
digits of `termExpr (neg g) (num g) (den g)` on `z g` where `T` holds, and zero elsewhere. -/
theorem gatedTerm_digitProc {self tst : ℕ} {a : TermIdx} {pl J J' D b B V n : ℕ}
    {Ok : List ℕ → Prop} {T : List ℕ → Bool} {z : List ℕ → ℕ → Dig} {neg : List ℕ → Bool}
    {num den : List ℕ → ℕ}
    (hself : P.body self = gateBody tst a.self) (htst : TestProc P w W G pl tst Ok T J' n)
    (hterm : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (hpl : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag)
    (hz : DigitProc P w W G pl a.opnd (fun g => Ok g ∧ T g) (fun g t => (z g t).val) J D b)
    (hzv : ∀ g, Ok g → T g → |streamVal fun t => (z g t).val| ≤ 1)
    (hregs : ∀ g, Ok g → T g → g.getD a.num 0 = num g ∧ g.getD a.den 0 = den g ∧
      g.getD a.flag 0 = if neg g then 1 else 0)
    (hq : ∀ g, Ok g → T g → 0 < den g ∧ num g ≤ den g ∧ den g ≤ V)
    (hJV : J + 7 ≤ V) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) (hJ : J' + 18 ≤ J)
    (hW12 : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok (fun g t =>
      (if T g then (termExpr (neg g) (num g) (den g)).digits (fun _ => z g) t else zeroDig).val)
      J' D (max (b + 16 * D + 2008) n + 4) := by
  have ht := termBody_digitProc (Ok := fun g => Ok g ∧ T g) (J' := J') hterm hneg hmul hcst hpl
    hz (fun g _ => isSignedStream_val (z g)) (fun g hg => hzv g hg.1 hg.2)
    (fun g hg => by
      obtain ⟨h1, h2, h3⟩ := hregs g hg.1 hg.2
      obtain ⟨q1, q2, q3⟩ := hq g hg.1 hg.2
      refine ⟨h2 ▸ q1, h1 ▸ h2 ▸ q2, h2 ▸ q3, ?_⟩
      rw [h3]
      split <;> omega)
    hJV (fun g hg => hG g hg.1) hWV hD hW hJB hB hJ
  have ht' : DigitProc P w W G pl a.self (fun g => Ok g ∧ T g)
      (fun g t => ((termExpr (neg g) (num g) (den g)).digits (fun _ => z g) t).val) J' D
      (b + 16 * D + 2008) := ht.congr fun g hg => by
    funext t
    obtain ⟨h1, h2, h3⟩ := hregs g hg.1 hg.2
    rw [termExpr_digits_val (hq g hg.1 hg.2).2.1 (z g) (hzv g hg.1 hg.2) t]
    simp only [termX, h1, h2, h3]
    cases neg g <;> simp
  refine (gateBody_digitProc hself htst ht' (fun g _ _ => isSignedStream_val _)
    (fun g hg j hj => hG g hg j (by omega)) hW12).congr fun g _ => ?_
  funext t
  split <;> simp [zeroDig]

/-- **The contribution of a descriptor** is answered by the gated term with the endpoint test,
the coefficient `Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`, and the value
operand `Desc.portDigits`, for the descriptor `dsc g` decoded from the global registers. -/
theorem contributionDigits_digitProc {m : ℕ} {self tst : ℕ} {a : TermIdx} {pl J J' D b B V n : ℕ}
    {Ok : List ℕ → Prop} (dsc : List ℕ → Desc m) (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hself : P.body self = gateBody tst a.self)
    (htst : TestProc P w W G pl tst Ok (fun g => decide ((dsc g).encodedEndpoint read.basePort p
      τ rounds N M d P' σ read.position x = some y ∧ ν = (dsc g).kind.signal)) J' n)
    (hterm : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (hpl : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag)
    (hz : DigitProc P w W G pl a.opnd (fun g => Ok g ∧ (dsc g).encodedEndpoint read.basePort p
        τ rounds N M d P' σ read.position x = some y ∧ ν = (dsc g).kind.signal)
      (fun g t => ((dsc g).portDigits read c p τ rounds N M d P' σ x t).val) J D b)
    (hzv : ∀ g, Ok g → (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (dsc g).kind.signal →
      |streamVal fun t => ((dsc g).portDigits read c p τ rounds N M d P' σ x t).val| ≤ 1)
    (hregs : ∀ g, Ok g → g.getD a.num 0 = (dsc g).scaleNum P' τ.frame.a d ∧
      g.getD a.den 0 = (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      g.getD a.flag 0 = if (dsc g).negativeTerm τ.frame.a d then 1 else 0)
    (hq : ∀ g, Ok g → 0 < (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (dsc g).scaleNum P' τ.frame.a d ≤ (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (dsc g).scaleDen ζBits margin P' τ.frame.a p.walk M d ≤ V)
    (hJV : J + 7 ≤ V) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) (hJ : J' + 18 ≤ J)
    (hW12 : 2 * (encNat 12).length + 1 ≤ W) :
    DigitProc P w W G pl self Ok (fun g t => ((dsc g).contributionDigits read p τ rounds N M d P'
      ζBits c margin σ x y ν t).val) J' D (max (b + 16 * D + 2008) n + 4) := by
  refine (gatedTerm_digitProc hself htst hterm hneg hmul hcst hpl
    (hz.of_imp fun g hg => ⟨hg.1, of_decide_eq_true hg.2⟩)
    (fun g hg hT => hzv g hg (of_decide_eq_true hT).1 (of_decide_eq_true hT).2)
    (fun g hg _ => hregs g hg) (fun g hg _ => hq g hg) hJV hG hWV hD hW hJB hB hJ
    hW12).congr fun g _ => ?_
  funext t
  by_cases h : (dsc g).encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x =
      some y ∧ ν = (dsc g).kind.signal
  · rw [(dsc g).contributionDigits_of_ends read p τ rounds N M d P' ζBits c margin σ x y ν h,
      ite_eq_left (decide_eq_true h)]
  · rw [(dsc g).contributionDigits_of_not_ends read p τ rounds N M d P' ζBits c margin σ x y ν h,
      ite_eq_right (fun h' => h (of_decide_eq_true h'))]

/-! ### The line chosen by the kind -/

/-- **The line chosen by the kind.** Three branches on the global registers `fe`, `fp` and `fc`,
which flag the exact, the product and the copy kinds, choose among the procedures `de`, `dp`,
`dc` and `dr` of the exact, the product, the copy and the other kinds. If each answers the
digits `x` for its kinds, the root `self` answers `x`. -/
theorem lineDispatch_digitProc {m : ℕ} {self s₁ s₂ fe fp fc de dp dc dr pl J D b V : ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ} (κ : List ℕ → DescKind (Fin (m + 1)))
    (hself : P.body self = branchBody fe s₁ de) (h₁ : P.body s₁ = branchBody fp s₂ dp)
    (h₂ : P.body s₂ = branchBody fc dr dc) (hpl : pl ≠ fe ∧ pl ≠ fp ∧ pl ≠ fc)
    (hflags : ∀ g, Ok g → g.getD fe 0 = (if κ g = .exact then 1 else 0) ∧
      g.getD fp 0 = (if κ g = .product then 1 else 0) ∧
      g.getD fc 0 = (if (κ g).isCopy then 1 else 0))
    (he : DigitProc P w W G pl de (fun g => Ok g ∧ κ g = .exact) x J D b)
    (hp : DigitProc P w W G pl dp (fun g => Ok g ∧ κ g = .product) x J D b)
    (hc : DigitProc P w W G pl dc (fun g => Ok g ∧ (κ g).isCopy) x J D b)
    (hr : DigitProc P w W G pl dr
      (fun g => Ok g ∧ κ g ≠ .exact ∧ κ g ≠ .product ∧ (κ g).isCopy = false) x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hV : 12 ≤ V)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok x J D (b + 12) := by
  have hf1 : ∀ g, Ok g → ∀ f ∈ [fe, fp, fc], g.getD f 0 ≤ V := fun g hg f hf => by
    obtain ⟨h1, h2, h3⟩ := hflags g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [h1]; split <;> omega
    · rw [h2]; split <;> omega
    · rw [h3]; split <;> omega
  have k₂ : DigitProc P w W G pl s₂
      (fun g => (Ok g ∧ g.getD fe 0 = 0) ∧ g.getD fp 0 = 0) x J D (b + 4) :=
    branchBody_digitProc h₂ hpl.2.2
      (hr.of_imp fun g hg => by
        obtain ⟨h1, h2, h3⟩ := hflags g hg.1.1.1
        refine ⟨hg.1.1.1, ?_, ?_, ?_⟩
        · intro h; rw [h1, ite_eq_left h] at hg; exact absurd hg.1.1.2 one_ne_zero
        · intro h; rw [h2, ite_eq_left h] at hg; exact absurd hg.1.2 one_ne_zero
        · cases hk : (κ g).isCopy
          · rfl
          · rw [h3, hk, ite_eq_left rfl] at hg; exact absurd hg.2 one_ne_zero)
      (hc.of_imp fun g hg => by
        obtain ⟨-, -, h3⟩ := hflags g hg.1.1.1
        refine ⟨hg.1.1.1, ?_⟩
        cases hk : (κ g).isCopy
        · rw [h3, hk] at hg; exact absurd rfl hg.2
        · rfl)
      (fun g hg => hx g hg.1.1) (fun g hg => hf1 g hg.1.1 fc (by simp)) hV
      (fun g hg => hG g hg.1.1) hWV
  have k₁ : DigitProc P w W G pl s₁ (fun g => Ok g ∧ g.getD fe 0 = 0) x J D (b + 4 + 4) :=
    branchBody_digitProc h₁ hpl.2.1 k₂
      ((hp.mono (Nat.le_add_right b 4)).of_imp fun g hg => by
        obtain ⟨-, h2, -⟩ := hflags g hg.1.1
        refine ⟨hg.1.1, ?_⟩
        by_contra h
        rw [h2, ite_eq_right h] at hg; exact hg.2 rfl)
      (fun g hg => hx g hg.1) (fun g hg => hf1 g hg.1 fp (by simp)) hV
      (fun g hg => hG g hg.1) hWV
  exact (branchBody_digitProc hself hpl.1 k₁
    ((he.mono (by omega)).of_imp fun g hg => by
      obtain ⟨h1, -, -⟩ := hflags g hg.1
      refine ⟨hg.1, ?_⟩
      by_contra h
      rw [h1, ite_eq_right h] at hg; exact hg.2 rfl)
    hx (fun g hg => hf1 g hg fe (by simp)) hV hG hWV).mono (by omega)

/-! ### Exact lines -/

/-- **An exact line** is a single digit at a place read from a global register
(`unitVarBody`): the flag `fr` is set for the base entries of the bin, and the place `pr` is `c`
or `c - 3` by the exponent `k g`. -/
theorem exactLine_digitProc {self pl fr pr c J D b V : ℕ} {Ok : List ℕ → Prop}
    {k n : List ℕ → ℕ} (hself : P.body self = unitVarBody pl fr pr) (hpl : pl ≠ fr ∧ pl ≠ pr)
    (hregs : ∀ g, Ok g → g.getD fr 0 = (if k g = 0 ∧ n g = 2 ∨ k g = 1 ∧ n g = 1 then 1 else 0) ∧
      g.getD pr 0 = if k g = 0 then c else c - 3)
    (hc : c ≤ V) (hJ : J + 7 ≤ V) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWV : 2 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g t => (exactBinDigit c (k g) (n g) t).val) J D b := by
  refine (unitVarBody_digitProc hself hpl (fun g hg => ?_) hJ hG hWV).congr fun g hg => ?_
  · obtain ⟨h1, h2⟩ := hregs g hg
    rw [h1, h2]
    constructor <;> split <;> omega
  · funext t
    obtain ⟨h1, h2⟩ := hregs g hg
    rw [exactBinDigit_val]
    simp only [unitVarX, h1, h2, List.getD_cons_zero, List.getD_cons_succ]

/-! ### Copy lines -/

/-- **A copy line** branches on the global register `fz`, which flags the copies other than the
primary one, between the two compiled copy expressions, with the value leaves answered by `lv`
and the detector leaves `l` by `ld l`. -/
theorem copyLine_digitProc {self fz pl J J' D b B M V lv : ℕ} {ix₀ ix₁ : List ℕ → ℕ}
    {ld : ℕ → ℕ} {Ok : List ℕ → Prop} {value : List ℕ → ℕ → Dig}
    {detector : List ℕ → ℕ → ℕ → Dig} {primary : List ℕ → Bool} (rounds : ℕ)
    (hself : P.body self = branchBody fz (ix₀ []) (ix₁ []))
    (h₀ : Compiled P pl ix₀ (fun o => o.elim lv ld) [] (copyExpr true rounds))
    (h₁ : Compiled P pl ix₁ (fun o => o.elim lv ld) [] (copyExpr false rounds))
    (hfz : ∀ g, Ok g → g.getD fz 0 = if primary g then 0 else 1) (hpl : pl ≠ fz)
    (hvalue : DigitProc P w W G pl lv Ok (fun g t => (value g t).val) J D b)
    (hdet : ∀ l < rounds, DigitProc P w W G pl (ld l) (fun g => Ok g ∧ primary g = false)
      (fun g t => (detector g l t).val) J D b)
    (hvn : ∀ g, Ok g → |streamVal fun t => (value g t).val| ≤ 1)
    (hdn : ∀ g, Ok g → primary g = false → ∀ l < rounds,
      |streamVal fun t => (detector g l t).val| ≤ 1)
    (hD : 8 ≤ D) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hM : J + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) (hWB : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B) (hV : 12 ≤ V)
    (hWV : 3 * (2 * (encNat V).length + 1) ≤ W)
    (hJ : J' + max (exprNeed (copyExpr true rounds)) (exprNeed (copyExpr false rounds)) ≤ J) :
    DigitProc P w W G pl self Ok
      (fun g t => (copyDigits (primary g) rounds (value g) (detector g) t).val) J' D
      (b + max (exprCost D (copyExpr true rounds)) (exprCost D (copyExpr false rounds)) + 4) := by
  have hp₀ : ∀ g, Ok g → g.getD fz 0 = 0 → primary g = true := fun g hg h => by
    rw [hfz g hg] at h; cases hq : primary g <;> simp_all
  have hp₁ : ∀ g, Ok g → g.getD fz 0 ≠ 0 → primary g = false := fun g hg h => by
    rw [hfz g hg] at h; cases hq : primary g <;> simp_all
  have c₀ := copyDigits_digitProc (Ok := fun g => Ok g ∧ g.getD fz 0 = 0) (detector := detector)
    true rounds h₀ (hvalue.of_imp fun g hg => hg.1) (fun h => absurd h (by simp))
    (fun g hg => hvn g hg.1) (fun h => absurd h (by simp)) hD (fun g hg => hG g hg.1) hM hWM
    hWB hJB hB (J' := J') (by omega)
  have c₁ := copyDigits_digitProc (Ok := fun g => Ok g ∧ g.getD fz 0 ≠ 0) (detector := detector)
    false rounds h₁ (hvalue.of_imp fun g hg => hg.1)
    (fun _ l hl => (hdet l hl).of_imp fun g hg => ⟨hg.1, hp₁ g hg.1 hg.2⟩)
    (fun g hg => hvn g hg.1) (fun _ g hg l hl => hdn g hg.1 (hp₁ g hg.1 hg.2) l hl) hD
    (fun g hg => hG g hg.1) hM hWM hWB hJB hB (J' := J') (by omega)
  have hfV : ∀ g, Ok g → g.getD fz 0 ≤ V := fun g hg => by rw [hfz g hg]; split <;> omega
  refine branchBody_digitProc hself hpl
    ((c₀.mono (by omega)).congr fun g hg => by rw [hp₀ g hg.1 hg.2])
    ((c₁.mono (by omega)).congr fun g hg => by rw [hp₁ g hg.1 hg.2])
    (fun g _ => isSignedStream_val _) hfV hV (fun g hg j hj => hG g hg j (by omega)) hWV

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
