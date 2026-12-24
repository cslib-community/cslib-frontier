/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Globals
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.ProductBand

/-!
# Decoding a descriptor into global registers

The leaf of the increment sum of a group asks the contribution of the descriptor whose number is
in a global register (`Desc.ofNat`). The procedures that answer it read the fields of the
descriptor and the coefficient of its term from global registers. `decodeBody` computes them from
the number of the descriptor and the parameters of the row, and `clearBody` sets them back to
zero; together with `Turing.CounterProgram.WithCalls.Digits.setBody` they set the fields around
the procedures of the contribution.

Besides the fields of the descriptor, the decoding writes its exponent, the steps of its word,
the numerator and the denominator of its coefficient (`Desc.scaleNum`, `Desc.scaleDen`), the flag
of a negative term (`Desc.negativeTerm`), the flags of the exact, the product and the copy kinds,
the symbols of a copy kind with the flag of a copy other than the primary one, and the place of
the digit of an exact line. The sides `sideData` and the powers of two in the coefficient are
computed by iterations, whose lengths are the exponents.

## Main definitions

* `DecodeIdx`: the global registers of the inputs and of the fields.
* `DecodeIdx.fields`: the fields of a descriptor, and `DecodeIdx.decoded`: the global registers
  with them written.
* `decodeBody`, `clearBody`: the bodies; `decodeHead` and `decodeIters`: the parts of
  `decodeBody` between the loads and the stores.

## Main results

* `decodeBody_setGlobals`, `clearBody_setGlobals`: the decoding writes the fields and the clearing
  restores the global registers.
* `runs_decodeHead`, `runs_decodeIters`, `runs_decodeStores`: the runs of the parts of
  `decodeBody`.
* `decodeStores_eval`: the stores compute the fields of the descriptor.
* `getD_decoded`: the fields in the decoded global registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-- Whether a kind is a copy. -/
@[expose] def DescKind.isCopy {S : Type} : DescKind S → Bool
  | .copy _ _ => true
  | _ => false

/-- The symbols of a copy kind, and zeros for the other kinds. -/
@[expose] def DescKind.copySymbols {m : ℕ} : DescKind (Fin (m + 1)) → ℕ × ℕ
  | .copy i j => (i, j)
  | _ => (0, 0)

/-- The number of a kind. -/
theorem kindEquiv_val {m : ℕ} (κ : DescKind (Fin (m + 1))) :
    (kindEquiv m κ).val = match κ with
      | .prep => 0
      | .direct => 1
      | .product => 2
      | .neg => 3
      | .exact => 4
      | .copy i j => 5 + (j.val + (m + 1) * i.val) := by
  cases κ <;> rfl

/-- The global registers of the decoding of a descriptor: those of the inputs, which are the
number of the descriptor and the parameters of the row, and those of the fields that the
decoding writes. -/
structure DecodeIdx where
  /-- The number of the descriptor. -/
  idx : ℕ
  /-- The number `N` of ports. -/
  ports : ℕ
  /-- The slack `d` of the group. -/
  slack : ℕ
  /-- The exponent `a` of the task. -/
  task : ℕ
  /-- The prime `P`. -/
  prime : ℕ
  /-- The budget `M`. -/
  budget : ℕ
  /-- The steps of the walks per unit of slack. -/
  walk : ℕ
  /-- The bits `ζBits` of the walk parameter. -/
  zeta : ℕ
  /-- The margin of the clamp exponent. -/
  margin : ℕ
  /-- The exponent `c` of the port unit. -/
  unit : ℕ
  /-- The sign bit. -/
  sign : ℕ
  /-- The number of the kind (`kindEquiv`). -/
  kind : ℕ
  /-- The offset. -/
  offset : ℕ
  /-- The number of the difference. -/
  diff : ℕ
  /-- The first port. -/
  left : ℕ
  /-- The second port. -/
  right : ℕ
  /-- The number of the word. -/
  word : ℕ
  /-- The exponent of the line (`Desc.exponent`). -/
  exponent : ℕ
  /-- The steps of the word (`Desc.steps`). -/
  steps : ℕ
  /-- The numerator of the coefficient (`Desc.scaleNum`). -/
  num : ℕ
  /-- The denominator of the coefficient (`Desc.scaleDen`). -/
  den : ℕ
  /-- The flag of a negative term (`Desc.negativeTerm`). -/
  neg : ℕ
  /-- The flag of the exact kind. -/
  exact : ℕ
  /-- The flag of the product kind. -/
  product : ℕ
  /-- The flag of the copy kinds. -/
  copy : ℕ
  /-- The first symbol of a copy kind. -/
  first : ℕ
  /-- The second symbol of a copy kind. -/
  second : ℕ
  /-- The flag of a copy other than the primary one. -/
  rest : ℕ
  /-- The place of the digit of an exact line. -/
  place : ℕ

namespace DecodeIdx

variable (R : DecodeIdx)

/-- The global registers of the inputs, in the order of the local registers of `decodeBody`. -/
@[expose] def inputs : List ℕ :=
  [R.idx, R.ports, R.slack, R.task, R.prime, R.budget, R.walk, R.zeta, R.margin, R.unit]

/-- The global registers of the fields. -/
@[expose] def outputs : List ℕ :=
  [R.sign, R.kind, R.offset, R.diff, R.left, R.right, R.word, R.exponent, R.steps, R.num, R.den,
    R.neg, R.exact, R.product, R.copy, R.first, R.second, R.rest, R.place]

/-- The fields of a descriptor of a group of slack `d` of a task of exponent `a`, with their
global registers. -/
@[expose] def fields {m : ℕ} (D : Desc m) (P a M walk ζBits margin c d : ℕ) : List (ℕ × ℕ) :=
  [(R.sign, if D.sign then 1 else 0), (R.kind, (kindEquiv m D.kind).val), (R.offset, D.offset),
    (R.diff, D.diff), (R.left, D.left), (R.right, D.right), (R.word, D.word),
    (R.exponent, D.exponent a d), (R.steps, D.steps walk a M d), (R.num, D.scaleNum P a d),
    (R.den, D.scaleDen ζBits margin P a walk M d),
    (R.neg, if D.negativeTerm a d then 1 else 0), (R.exact, if D.kind = .exact then 1 else 0),
    (R.product, if D.kind = .product then 1 else 0), (R.copy, if D.kind.isCopy then 1 else 0),
    (R.first, D.kind.copySymbols.1), (R.second, D.kind.copySymbols.2),
    (R.rest, if D.kind.copySymbols.1 = 0 then 0 else 1),
    (R.place, if D.exponent a d = 0 then c else c - 3)]

/-- The descriptor whose number is in the global registers. -/
@[expose] def desc (m : ℕ) (g : List ℕ) : Desc m :=
  Desc.ofNat m (g.getD R.ports 0) (g.getD R.slack 0) (g.getD R.idx 0)

/-- The fields of the descriptor of the global registers. -/
@[expose] def fieldsAt (m : ℕ) (g : List ℕ) : List (ℕ × ℕ) :=
  R.fields (R.desc m g) (g.getD R.prime 0) (g.getD R.task 0) (g.getD R.budget 0)
    (g.getD R.walk 0) (g.getD R.zeta 0) (g.getD R.margin 0) (g.getD R.unit 0) (g.getD R.slack 0)

/-- The global registers with the fields of their descriptor written. -/
@[expose] def decoded (m : ℕ) (g : List ℕ) : List ℕ := writes g (R.fieldsAt m g)

theorem map_fst_fields {m : ℕ} (D : Desc m) (P a M walk ζBits margin c d : ℕ) :
    (R.fields D P a M walk ζBits margin c d).map Prod.fst = R.outputs := rfl

/-- **The fields in the decoded global registers**, if the registers of the fields are
distinct. -/
theorem getD_decoded {m : ℕ} {g : List ℕ} {o v : ℕ} (hnd : R.outputs.Nodup)
    (h : (o, v) ∈ R.fieldsAt m g) : (R.decoded m g).getD o 0 = v :=
  getD_writes_of_mem (by rwa [fieldsAt, map_fst_fields]) h

end DecodeIdx

/-! ### The bodies -/

/-- The fields as expressions of the local registers of `decodeBody`: `0`–`9` hold the inputs,
`10` the number of the kind, `11` the number of the descriptor without the sign and the kind,
`12` the exponent, `13` the steps, `14` the exponent of the clamp unit of the walk, `15` and `16`
the sides at the exponents `a` and `max a k`, and `17`–`19` the powers of two of the
coefficient. -/
@[expose] def decodeStores (m : ℕ) (R : DecodeIdx) : List (ℕ × Expr) :=
  let d2 : Expr := .mul (.const 2) (.reg 2)
  let c₃ : Expr := .div (.reg 11) d2
  let c₄ : Expr := .div c₃ (.reg 2)
  let c₅ : Expr := .div c₄ (.reg 1)
  let prep : Expr := .sub (.const 1) (.reg 10)
  let eqK (q : ℕ) : Expr :=
    .sub (.const 1) (.add (.sub (.reg 10) (.const q)) (.sub (.const q) (.reg 10)))
  let cpy : Expr := .sub (.const 1) (.sub (.const 5) (.reg 10))
  let sgn : Expr := .mod (.reg 0) (.const 2)
  [(R.sign, sgn), (R.kind, .reg 10), (R.offset, .mod (.reg 11) d2), (R.diff, .mod c₃ (.reg 2)),
    (R.left, .mod c₄ (.reg 1)), (R.right, .mod c₅ (.reg 1)), (R.word, .div c₅ (.reg 1)),
    (R.exponent, .reg 12), (R.steps, .reg 13),
    (R.num, .add prep (.mul (.sub (.const 1) prep) (.mul (.pow (.reg 15) 4) (.reg 17)))),
    (R.den, .add (.mul prep (.reg 19))
      (.mul (.sub (.const 1) prep) (.mul (.pow (.reg 16) 4) (.reg 18)))),
    (R.neg, .sub (.const 1) (.add (.sub sgn (eqK 3)) (.sub (eqK 3) sgn))),
    (R.exact, eqK 4), (R.product, eqK 2), (R.copy, cpy),
    (R.first, .mul cpy (.div (.sub (.reg 10) (.const 5)) (.const (m + 1)))),
    (R.second, .mul cpy (.mod (.sub (.reg 10) (.const 5)) (.const (m + 1)))),
    (R.rest, .sub (.const 1) (.sub (.const 1)
      (.mul cpy (.div (.sub (.reg 10) (.const 5)) (.const (m + 1)))))),
    (R.place, .add (.mul (.sub (.const 1) (.reg 12)) (.reg 9))
      (.mul (.sub (.const 1) (.sub (.const 1) (.reg 12))) (.sub (.reg 9) (.const 3))))]

/-- **The head of the decoding** with the symbols `0, …, m`, after the inputs are loaded: compute
the number of the kind, the number of the descriptor without the sign and the kind, the exponent,
the steps and the exponent of the clamp unit into local registers `10`–`14`, and start register
`15` at the prime. Local register `20` is created for the counter of the iterations. -/
@[expose] def decodeHead (m : ℕ) : Stmt :=
  let K : Expr := .const (kindCount m)
  let c₁ : Expr := .div (.reg 0) (.const 2)
  let k : Expr := .reg 12
  .seq (.assign 20 (.const 0)) <|
  .seq (.assign 10 (.mod c₁ K)) <| .seq (.assign 11 (.div c₁ K)) <|
  .seq (.assign 12 (.sub (.add (.reg 3) (.mod (.reg 11) (.mul (.const 2) (.reg 2)))) (.reg 2))) <|
  .seq (.assign 13 (
    let h : Expr := .mul (.const 4) (.add (.sub (.reg 3) k) (.sub k (.reg 3)))
    let cut : Expr := .mul (.const 2) (.add (.const 1) h)
    let last : Expr := .sub (.reg 5) (.add (.reg 2) (.sub cut (.reg 2)))
    let dif : Expr := .mod (.div (.reg 11) (.mul (.const 2) (.reg 2))) (.reg 2)
    .mul (.const 2) (.mul (.reg 6) (.sub (.reg 5) (.add (.sub (.sub last (.const 1)) dif)
      (.const 1)))))) <|
  .seq (.assign 14 (.add (.add (.add (.const 4) (.reg 8)) (.mul (.const 3) (.reg 2)))
    (.mul (.const 8) (.reg 13)))) <|
  .assign 15 (.reg 4)

/-- **The iterations of the decoding**: the sides at the exponents `a` and `max a k` into local
registers `15` and `16`, and the powers of two of the coefficient into `17`–`19`, counted by
register `20`. -/
@[expose] def decodeIters : Stmt :=
  let k : Expr := .reg 12
  let half (i : ℕ) : Expr := .div (.add (.reg i) (.const 1)) (.const 2)
  let dbl (i : ℕ) : Expr := .mul (.reg i) (.const 2)
  .seq (iterStmt 15 20 (.reg 3) (half 15)) <|
  .seq (.assign 16 (.reg 4)) <|
  .seq (iterStmt 16 20 (.add (.reg 3) (.sub k (.reg 3))) (half 16)) <|
  .seq (.assign 17 (.const 1)) <|
  .seq (iterStmt 17 20 (.mul (.const 4) (.sub (.reg 3) k)) (dbl 17)) <|
  .seq (.assign 18 (.const 1)) <|
  .seq (iterStmt 18 20 (.add (.reg 14) (.mul (.const 4) (.sub k (.reg 3)))) (dbl 18)) <|
  .seq (.assign 19 (.const 1)) <| iterStmt 19 20 (.add (.reg 14) (.reg 7)) (dbl 19)

/-- **The decoding of a descriptor** with the symbols `0, …, m`: load the inputs, run the head and
the iterations, and store the fields. -/
@[expose] def decodeBody (m : ℕ) (R : DecodeIdx) : Stmt :=
  .seq (loadsStmt 0 R.inputs) <| .seq (decodeHead m) <| .seq decodeIters <|
  .seq (storesStmt (decodeStores m R)) (.assign 0 (.const 0))

/-- Set the fields back to zero. -/
@[expose] def clearBody (R : DecodeIdx) : Stmt :=
  .seq (storesStmt (R.outputs.map fun o => (o, .const 0))) (.assign 0 (.const 0))

/-! ### The values of the expressions -/

/-- The kind flags and symbols, from the number `kn` of the kind of a descriptor. -/
private theorem kind_values {m : ℕ} (D : Desc m) (a d S p X Y : ℕ) :
    let kn := (kindEquiv m D.kind).val
    let e₃ := 1 - ((kn - 3) + (3 - kn))
    let s := if D.sign then 1 else 0
    let cpy := 1 - (5 - kn)
    (1 - kn) + (1 - (1 - kn)) * (S ^ 4 * p) = (if (D.line a d).isNone then 1 else S ^ 4 * p) ∧
    (1 - kn) * X + (1 - (1 - kn)) * Y = (if (D.line a d).isNone then X else Y) ∧
    1 - ((s - e₃) + (e₃ - s)) = (if D.negativeTerm a d then 1 else 0) ∧
    1 - ((kn - 4) + (4 - kn)) = (if D.kind = .exact then 1 else 0) ∧
    1 - ((kn - 2) + (2 - kn)) = (if D.kind = .product then 1 else 0) ∧
    cpy = (if D.kind.isCopy then 1 else 0) ∧
    cpy * ((kn - 5) / (m + 1)) = D.kind.copySymbols.1 ∧
    cpy * ((kn - 5) % (m + 1)) = D.kind.copySymbols.2 := by
  intro kn e₃ s cpy
  obtain ⟨sign, κ, offset, diff, left, right, word⟩ := D
  simp only [kn, e₃, s, cpy, kindEquiv_val, Desc.negativeTerm, Desc.line]
  cases κ with
  | copy i j =>
    have hj := j.isLt
    have hK : 5 ≤ 5 + (j.val + (m + 1) * i.val) := by omega
    generalize hK' : 5 + (j.val + (m + 1) * i.val) = K at hK
    simp only [DescKind.line, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      DescKind.isCopy, DescKind.copySymbols, reduceCtorEq]
    simp (disch := omega) only [Nat.sub_eq_zero_of_le, Nat.sub_zero, zero_mul, zero_add,
      one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try first | trivial | (cases sign <;> simp; done)
    · rw [show 5 + (j.val + (m + 1) * i.val) - 5 = j.val + (m + 1) * i.val by omega,
        Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hj, zero_add]
    · rw [show 5 + (j.val + (m + 1) * i.val) - 5 = j.val + (m + 1) * i.val by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  | _ => cases sign <;> simp [DescKind.line, DescKind.isCopy, DescKind.copySymbols]

/-- The local registers at the end of `decodeBody`: the inputs, the number of the kind and the
offset, the exponent and the steps of the descriptor, and the derived values that the stores
read. -/
def decodeLocals (m : ℕ) (i N d a P M l ζ mg c : ℕ) : List ℕ :=
  let D := Desc.ofNat m N d i
  let k := D.exponent a d
  let u := 4 + mg + 3 * d + 8 * D.steps l a M d
  [i, N, d, a, P, M, l, ζ, mg, c, (i / 2) % kindCount m, (i / 2) / kindCount m, k,
    D.steps l a M d, u, sideData P a, sideData P (max a k), 2 ^ (4 * (a - k)),
    2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ), u + ζ]

/-- **The stores of `decodeBody` write the fields** of the descriptor of the number `i`, when
they are evaluated at the local registers that the head and the iterations of `decodeBody`
leave. -/
theorem decodeStores_eval (m : ℕ) (R : DecodeIdx) (i N d a P M l ζ mg c : ℕ) :
    (decodeStores m R).map (fun q => (q.1, q.2.eval (decodeLocals m i N d a P M l ζ mg c))) =
      R.fields (Desc.ofNat m N d i) P a M l ζ mg c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := kind_values (Desc.ofNat m N d i) a d
    (sideData P a) (2 ^ (4 * (a - (Desc.ofNat m N d i).exponent a d)))
    (2 ^ (4 + mg + 3 * d + 8 * (Desc.ofNat m N d i).steps l a M d + ζ))
    (sideData P (max a ((Desc.ofNat m N d i).exponent a d)) ^ 4 *
      2 ^ (4 + mg + 3 * d + 8 * (Desc.ofNat m N d i).steps l a M d +
        4 * ((Desc.ofNat m N d i).exponent a d - a)))
  have hkn : (kindEquiv m (Desc.ofNat m N d i).kind).val = (i / 2) % kindCount m := by
    simp [Desc.ofNat]
  have hs : (if (Desc.ofNat m N d i).sign then 1 else 0) = i % 2 := by
    simp only [Desc.ofNat, decide_eq_true_eq]
    split <;> omega
  rw [hkn, hs] at h₃
  rw [hkn] at h₁ h₂ h₄ h₅ h₆ h₇ h₈
  simp only [decodeStores, decodeLocals, List.map_cons, List.map_nil, DecodeIdx.fields,
    Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_div, Expr.eval_mod, Expr.eval_const,
    Expr.eval_reg, Expr.eval_pow, List.getD_cons_zero, List.getD_cons_succ, hs, hkn,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  and_intros
  all_goals first | rfl | assumption |
    (rw [h₇]; split <;> omega) | (split <;> omega) |
    (split <;> [simp_all; simp (disch := omega) only [Nat.sub_eq_zero_of_le, Nat.sub_zero,
      zero_mul, one_mul, zero_add]])

/-- The expression of the steps in `decodeBody` computes `Desc.steps`. -/
private theorem steps_eval {m : ℕ} (D : Desc m) (d a M l c₂ : ℕ) (hd : D.diff = c₂ / (2 * d) % d) :
    2 * (l * (M - ((M - (d + (2 * (1 + 4 * ((a - D.exponent a d) + (D.exponent a d - a))) - d))
      - 1 - c₂ / (2 * d) % d) + 1))) = D.steps l a M d := by
  simp only [Desc.steps, Cslib.LogSpaceEstimation.slackSteps, Cslib.LogSpaceEstimation.slackBudget,
    Cslib.LogSpaceEstimation.lastBudget, Cslib.LogSpaceEstimation.scaleCutoff, lineOffset, hd]
  congr 2
  omega


/-- Doubling iterated from `1`. -/
private theorem iterate_double (n : ℕ) : (fun x => x * 2)^[n] 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

/-- Halving iterated from `P` stays at most `P`. -/
private theorem iterate_half_le (P n : ℕ) : (fun x => (x + 1) / 2)^[n] P ≤ P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    omega

namespace DecodeIdx

variable (R : DecodeIdx)

/-- The values that the decoding computes from the global registers `g` are at most `V`: the
exponent of the line, the powers of two of the coefficient and the fields. -/
@[expose] def Bounded (m V : ℕ) (g : List ℕ) : Prop :=
  let D := R.desc m g
  let a := g.getD R.task 0
  let d := g.getD R.slack 0
  let k := D.exponent a d
  let u := 4 + g.getD R.margin 0 + 3 * d + 8 * D.steps (g.getD R.walk 0) a (g.getD R.budget 0) d
  k ≤ V ∧ 2 ^ (4 * (a - k)) ≤ V ∧ 2 ^ (u + 4 * (k - a)) ≤ V ∧ 2 ^ (u + g.getD R.zeta 0) ≤ V ∧
    ∀ q ∈ R.fieldsAt m g, q.2 ≤ V

end DecodeIdx

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

private theorem getD_le_of_forall {g : List ℕ} {V : ℕ} (h : ∀ v ∈ g, v ≤ V) (x : ℕ) :
    g.getD x 0 ≤ V := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : g[x]? with
  | none => exact Nat.zero_le _
  | some v => exact h v (List.mem_of_getElem? hx)

/-- **The head of the decoding** computes the number of the kind, the number without the sign and
the kind, the exponent, the steps and the exponent of the clamp unit from the inputs, at global
registers `g` at which local registers of length at most `21` and values at most `V` fit. -/
theorem runs_decodeHead {m V i N d a pr M l ζ mg c k stp u n : ℕ} {g : List ℕ}
    (hF : ∀ r : List ℕ, r.length ≤ 21 → (∀ v ∈ r, v ≤ V) → Fits W G (g, r))
    (hV : ∀ v ∈ [i, N, d, a, pr, M, l, ζ, mg, c, k, u], v ≤ V)
    (hk : (Desc.ofNat m N d i).exponent a d = k) (hstp : (Desc.ofNat m N d i).steps l a M d = stp)
    (hu : 4 + mg + 3 * d + 8 * stp = u) :
    P.Runs w W G (decodeHead m) (g, [i, N, d, a, pr, M, l, ζ, mg, c]) n
      (g, [i, N, d, a, pr, M, l, ζ, mg, c, (i / 2) % kindCount m, (i / 2) / kindCount m, k, stp,
        u, pr, 0, 0, 0, 0, 0]) := by
  subst hk hstp hu
  set D := Desc.ofNat m N d i
  set kn := (i / 2) % kindCount m
  set c₂ := (i / 2) / kindCount m
  set k := D.exponent a d
  set stp := D.steps l a M d
  set u := 4 + mg + 3 * d + 8 * stp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hV
  obtain ⟨hi, hN, hd, ha, hp, hM, hl, hζ, hm, hc, hk, hu⟩ := hV
  have hkn : kn ≤ V := (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hi)
  have hc₂ : c₂ ≤ V := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hi)
  have hA {s : ℕ} {e : Expr} {r r' : List ℕ} (hr : r.length ≤ 21) (hrv : ∀ v ∈ r, v ≤ V)
      (hr' : r'.length ≤ 21) (hrv' : ∀ v ∈ r', v ≤ V) (h : write r s (e.eval r) = r') :
      P.Runs w W G (.assign s e) (g, r) n (g, r') :=
    runs_assign_eq (hF r hr hrv) (hF r' hr' hrv') h
  refine .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    ?_ ?_ ?_ ?_ rfl) <|
    .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      ?_ ?_ ?_ ?_ rfl) <|
    .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      ?_ ?_ ?_ ?_ rfl) <|
    .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, 0, 0, 0, 0, 0, 0, 0, 0])
      ?_ ?_ ?_ ?_ rfl) <|
    .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, 0, 0, 0, 0, 0, 0, 0])
      ?_ ?_ ?_ ?_ ((congrArg (write _ 13) (steps_eval D d a M l c₂ rfl)).trans (by rfl))) <|
    .seq (hA (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, 0, 0, 0, 0, 0, 0])
      ?_ ?_ ?_ ?_ rfl) <|
    hA ?_ ?_ ?_ ?_ rfl
  all_goals first | bound_entries | simp

/-- **The iterations of the decoding** compute the sides at the exponents `a` and `max a k` and the
powers of two of the coefficient, at global registers `g` at which local registers of length at
most `21` and values at most `V` fit. -/
theorem runs_decodeIters {V i N d a pr M l ζ mg c kn c₂ k stp u n : ℕ} {g : List ℕ}
    (hF : ∀ r : List ℕ, r.length ≤ 21 → (∀ v ∈ r, v ≤ V) → Fits W G (g, r))
    (hV : ∀ v ∈ [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, 2 ^ (4 * (a - k)),
      2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ)], v ≤ V) :
    P.Runs w W G decodeIters
      (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, pr, 0, 0, 0, 0, 0]) n
      (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sideData pr a,
        sideData pr (max a k), 2 ^ (4 * (a - k)), 2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ), u + ζ]) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hV
  obtain ⟨hi, hN, hd, ha, hp, hM, hl, hζ, hm, hc, hkn, hc₂, hk, hstp, hu, hp₁, hp₂, hp₃⟩ := hV
  have h₁ : 4 * (a - k) < 2 ^ (4 * (a - k)) := Nat.lt_two_pow_self
  have h₂ : u + 4 * (k - a) < 2 ^ (u + 4 * (k - a)) := Nat.lt_two_pow_self
  have h₃ : u + ζ < 2 ^ (u + ζ) := Nat.lt_two_pow_self
  have hsA : sideData pr a ≤ pr := iterate_half_le pr a
  have hsAK : sideData pr (max a k) ≤ pr := iterate_half_le pr _
  set mk := max a k
  set sA := sideData pr a
  set sK := sideData pr mk
  set n₁ := 4 * (a - k)
  set n₂ := u + 4 * (k - a)
  set n₃ := u + ζ
  have hw2 : ∀ {r : List ℕ} {x y : ℕ} {p q : ℕ}, (∀ v ∈ r, v ≤ V) → x ≤ V → y ≤ V →
      ∀ v ∈ write (write r p x) q y, v ≤ V := fun hr hx hy =>
    forall_mem_write (forall_mem_write hr (Nat.zero_le _) hx) (Nat.zero_le _) hy
  have hFit {r : List ℕ} (hr : r.length ≤ 21) (hrv : ∀ v ∈ r, v ≤ V) := hF r hr hrv
  refine .seq (runs_of_end_eq
      (y' := (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, 0, 0, 0, 0, a]))
      (runs_iterStmt (φ := fun x => (x + 1) / 2) (m := a) (by decide) (by simp)
        (fun _ _ => rfl) (fun _ _ => rfl) (hFit ?_ ?_)
        (fun _ hk' _ hk'' => hFit (by simp [length_write]) (hw2 ?_ (by omega) ?_))) rfl) <|
    .seq (runs_assign_eq
      (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, pr, 0, 0, 0, a])
      (hFit ?_ ?_) (hFit ?_ ?_) rfl) <|
    .seq (runs_of_end_eq
      (y' := (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 0, 0, 0, mk]))
      (runs_iterStmt (φ := fun x => (x + 1) / 2) (m := mk) (by decide) (by simp)
        (fun _ _ => by change a + (k - a) = mk; omega) (fun _ _ => rfl) (hFit ?_ ?_)
        (fun _ hk' _ hk'' => hFit (by simp [length_write]) (hw2 ?_ (by omega) ?_))) rfl) <|
    .seq (runs_assign_eq
      (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 1, 0, 0, mk])
      (hFit ?_ ?_) (hFit ?_ ?_) rfl) <|
    .seq (runs_of_end_eq
      (y' := (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 2 ^ n₁, 0, 0, n₁]))
      (runs_iterStmt (φ := fun x => x * 2) (m := n₁) (by decide) (by simp)
        (fun _ _ => rfl) (fun _ _ => rfl) (hFit ?_ ?_)
        (fun _ hk' _ hk'' => hFit (by simp [length_write]) (hw2 ?_ (by omega) ?_)))
      (by simp only [List.getD_cons_zero, List.getD_cons_succ, iterate_double]; rfl)) <|
    .seq (runs_assign_eq
      (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 2 ^ n₁, 1, 0, n₁])
      (hFit ?_ ?_) (hFit ?_ ?_) rfl) <|
    .seq (runs_of_end_eq
      (y' := (g, [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 2 ^ n₁, 2 ^ n₂, 0,
        n₂]))
      (runs_iterStmt (φ := fun x => x * 2) (m := n₂) (by decide) (by simp)
        (fun _ _ => rfl) (fun _ _ => rfl) (hFit ?_ ?_)
        (fun _ hk' _ hk'' => hFit (by simp [length_write]) (hw2 ?_ (by omega) ?_)))
      (by simp only [List.getD_cons_zero, List.getD_cons_succ, iterate_double]; rfl)) <|
    .seq (runs_assign_eq
      (r' := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sA, sK, 2 ^ n₁, 2 ^ n₂, 1, n₂])
      (hFit ?_ ?_) (hFit ?_ ?_) rfl) <|
    runs_of_end_eq (runs_iterStmt (φ := fun x => x * 2) (m := n₃) (by decide) (by simp)
        (fun _ _ => rfl) (fun _ _ => rfl) (hFit ?_ ?_)
        (fun _ hk' _ hk'' => hFit (by simp [length_write]) (hw2 ?_ (by omega) ?_)))
      (by simp only [List.getD_cons_zero, List.getD_cons_succ, iterate_double]; rfl)
  all_goals try simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
    List.length_nil]
  all_goals first
    | omega
    | bound_entries
    | exact (iterate_half_le _ _).trans (by omega)
    | (rw [iterate_double]; exact (Nat.pow_le_pow_right (by norm_num) hk'').trans (by omega))

/-- **The stores of the decoding** write the fields `f` that the stores compute from the local
registers `r`, at global registers of length `L`, and then clear local register `0`. -/
theorem runs_decodeStores {m V L n : ℕ} {R : DecodeIdx} {g r : List ℕ} {f : List (ℕ × ℕ)}
    (hFB : ∀ g' : List ℕ, g'.length = L → (∀ v ∈ g', v ≤ V) → ∀ r : List ℕ, r.length ≤ 21 →
      (∀ v ∈ r, v ≤ V) → Fits W G (g', r))
    (hgl : g.length = L) (hgV : ∀ v ∈ g, v ≤ V) (hr : r.length = 21) (hrV : ∀ v ∈ r, v ≤ V)
    (hf : (decodeStores m R).map (fun q => (q.1, q.2.eval r)) = f) (hfL : ∀ q ∈ f, q.1 < L)
    (hfV : ∀ q ∈ f, q.2 ≤ V) :
    P.Runs w W G (.seq (storesStmt (decodeStores m R)) (.assign 0 (.const 0))) (g, r) n
      (writes g f, write r 0 0) := by
  have hmem : ∀ q ∈ decodeStores m R, (q.1, q.2.eval r) ∈ f := fun q hq =>
    hf ▸ List.mem_map_of_mem (f := fun q : ℕ × Expr => (q.1, q.2.eval r)) hq
  have r₁ := runs_storesStmt (P := P) (w := w) (n := n)
    (Base := fun g' => g'.length = L ∧ ∀ v ∈ g', v ≤ V) (hFB g hgl hgV r hr.le hrV).2
    (fun g' hg' => (hFB g' hg'.1 hg'.2 [] (by simp) (by simp)).1) (decodeStores m R) g
    ⟨hgl, hgV⟩ fun g' hg' q hq => ⟨by
      rw [length_write, hg'.1]
      have := hfL _ (hmem q hq)
      omega, forall_mem_write hg'.2 (Nat.zero_le _) (hfV _ (hmem q hq))⟩
  rw [hf] at r₁
  have hl : (writes g f).length = L := by rw [length_writes fun q hq => hgl ▸ hfL q hq, hgl]
  have hv : ∀ v ∈ writes g f, v ≤ V := forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hgV hfV
  exact .seq r₁ (runs_assign_eq (hFB _ hl hv r hr.le hrV) (hFB _ hl hv _
    (by rw [length_write, hr]; omega) (forall_mem_write hrV (Nat.zero_le _) (Nat.zero_le _))) rfl)

/-- **The decoding writes the fields.** From global registers of length `L` with values at most
`V`, for which the decoded values are at most `V`, `decodeBody` writes the fields of the
descriptor (`DecodeIdx.decoded`). It makes no calls, so it needs no budget. -/
theorem decodeBody_setGlobals {m st pl J n V L : ℕ} {R : DecodeIdx} {Ok : List ℕ → Prop}
    (hb : P.body st = decodeBody m R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ R.Bounded m V g)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs) (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : 21 * (2 * (encNat V).length + 1) ≤ W) :
    SetGlobals P w W G pl st Ok (fun g => g) (R.decoded m) J n := by
  intro g hg j hj _ rfl
  rw [hb]
  obtain ⟨hL, hgV, hbd⟩ := hOk g hg
  have hget := getD_le_of_forall hgV
  simp only [DecodeIdx.inputs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hplI
  obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉⟩ := hplI
  have hrd : ∀ x, pl ≠ x → (write g pl j).getD x 0 = g.getD x 0 := fun x hx =>
    getD_write_ne (Ne.symm hx)
  have hiV := hget R.idx
  have hNV := hget R.ports
  have hdV := hget R.slack
  have haV := hget R.task
  have hPV := hget R.prime
  have hMV := hget R.budget
  have hlV := hget R.walk
  have hζV := hget R.zeta
  have hmV := hget R.margin
  have hcV := hget R.unit
  simp only [DecodeIdx.Bounded, DecodeIdx.desc, DecodeIdx.fieldsAt] at hbd
  set i := g.getD R.idx 0
  set N := g.getD R.ports 0
  set d := g.getD R.slack 0
  set a := g.getD R.task 0
  set pr := g.getD R.prime 0
  set M := g.getD R.budget 0
  set l := g.getD R.walk 0
  set ζ := g.getD R.zeta 0
  set mg := g.getD R.margin 0
  set c := g.getD R.unit 0
  set D := Desc.ofNat m N d i
  set kn := (i / 2) % kindCount m
  set c₂ := (i / 2) / kindCount m
  set k := D.exponent a d
  set stp := D.steps l a M d
  set u := 4 + mg + 3 * d + 8 * stp with hu
  obtain ⟨hkV, hp₁, hp₂, hp₃, hfV⟩ := hbd
  have hknV : kn ≤ V := (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hiV)
  have hc₂V : c₂ ≤ V := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hiV)
  have h₂ : u + 4 * (k - a) < 2 ^ (u + 4 * (k - a)) := Nat.lt_two_pow_self
  have h₃ : u + ζ < 2 ^ (u + ζ) := Nat.lt_two_pow_self
  have hsA : sideData pr a ≤ pr := iterate_half_le pr a
  have hsAK : sideData pr (max a k) ≤ pr := iterate_half_le pr _
  have hlen : (write g pl j).length = L := by rw [length_write, hL]; omega
  have hB₀ : ∀ v ∈ write g pl j, v ≤ V := forall_mem_write hgV (Nat.zero_le _) (hj.trans hJ)
  have hFB : ∀ g' : List ℕ, g'.length = L → (∀ v ∈ g', v ≤ V) → ∀ r : List ℕ, r.length ≤ 21 →
      (∀ v ∈ r, v ≤ V) → Fits W G (g', r) := fun g' hl hv r hr hrv =>
    ⟨width_le_of_le hv (hl ▸ hG), width_le_of_le hrv ((Nat.mul_le_mul_right _ hr).trans hW)⟩
  have r₀ : P.Runs w W G (loadsStmt 0 R.inputs) (write g pl j, []) n
      (write g pl j, [i, N, d, a, pr, M, l, ζ, mg, c]) := by
    have := runs_loadsStmt (P := P) (w := w) (W := W) (V := V) (n := n)
      (width_le_of_le hB₀ (hlen ▸ hG)) R.inputs [] (by simp) (fun x _ => getD_le_of_forall hB₀ x)
      (by simp only [DecodeIdx.inputs, List.length_nil, List.length_cons]; omega)
    simpa [DecodeIdx.inputs, hrd _ q₀, hrd _ q₁, hrd _ q₂, hrd _ q₃, hrd _ q₄, hrd _ q₅, hrd _ q₆,
      hrd _ q₇, hrd _ q₈, hrd _ q₉] using this
  set rF : List ℕ := [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, sideData pr a,
    sideData pr (max a k), 2 ^ (4 * (a - k)), 2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ), u + ζ]
  have hfin : (decodeStores m R).map (fun q => (q.1, q.2.eval rF)) =
      R.fieldsAt m g := decodeStores_eval m R i N d a pr M l ζ mg c
  have hkey : ∀ q ∈ R.fieldsAt m g, q.1 ∈ R.outputs := fun q hq => by
    rw [← R.map_fst_fields D pr a M l ζ mg c d]
    exact List.mem_map_of_mem hq
  have hV₁ : ∀ v ∈ [i, N, d, a, pr, M, l, ζ, mg, c, k, u], v ≤ V := by bound_entries
  have hV₂ : ∀ v ∈ [i, N, d, a, pr, M, l, ζ, mg, c, kn, c₂, k, stp, u, 2 ^ (4 * (a - k)),
      2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ)], v ≤ V := by bound_entries
  have hrF : ∀ v ∈ rF, v ≤ V := by
    simp only [rF]
    bound_entries
  refine ⟨_, .seq r₀ (.seq (runs_decodeHead (hFB _ hlen hB₀) hV₁ rfl rfl rfl)
    (.seq (runs_decodeIters (hFB _ hlen hB₀) hV₂) (runs_decodeStores hFB hlen hB₀ rfl hrF
      hfin (fun q hq => hout _ (hkey q hq)) hfV))), ?_, rfl⟩
  change _ = write (writes g (R.fieldsAt m g)) pl j
  rw [writes_write_comm]
  rwa [DecodeIdx.fieldsAt, DecodeIdx.map_fst_fields]

/-- **The clearing restores the global registers**, if the fields held zeros. -/
theorem clearBody_setGlobals {m cl pl J n V L : ℕ} {R : DecodeIdx} {Ok : List ℕ → Prop}
    (hb : P.body cl = clearBody R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
      ∀ q ∈ R.fieldsAt m g, q.2 ≤ V)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplO : pl ∉ R.outputs) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 3 ≤ W) :
    SetGlobals P w W G pl cl Ok (R.decoded m) (fun g => g) J n := by
  intro g hg j hj _ rfl
  rw [hb]
  obtain ⟨hL, hgV, hz, hfV⟩ := hOk g hg
  have hkey : ∀ q ∈ R.fieldsAt m g, q.1 ∈ R.outputs := fun q hq => by
    rw [← R.map_fst_fields]
    exact List.mem_map_of_mem hq
  have hjV : j ≤ V := hj.trans hJ
  have hdl : (R.decoded m g).length = L := by
    rw [DecodeIdx.decoded, length_writes fun q hq => by have := hout _ (hkey q hq); omega, hL]
  have hdV : ∀ v ∈ R.decoded m g, v ≤ V := forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hgV hfV
  have hB : (write (R.decoded m g) pl j).length = L ∧ ∀ v ∈ write (R.decoded m g) pl j, v ≤ V :=
    ⟨by rw [length_write, hdl]; omega, forall_mem_write hdV (Nat.zero_le _) hjV⟩
  have hzeros : (R.outputs.map fun o => (o, Expr.const 0)).map (fun q => (q.1, q.2.eval [])) =
      (R.fieldsAt m g).map fun q => (q.1, 0) := rfl
  have r₁ := runs_storesStmt (P := P) (w := w) (n := n)
    (W := W) (G := G) (Base := fun g' => g'.length = L ∧ ∀ v ∈ g', v ≤ V) (r := [])
    (by simp)
    (fun g' hg' => width_le_of_le hg'.2 (hg'.1 ▸ hG)) (R.outputs.map fun o => (o, .const 0))
    (write (R.decoded m g) pl j) hB fun g' hg' q hq => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      refine ⟨?_, forall_mem_write hg'.2 (Nat.zero_le _) (Nat.zero_le _)⟩
      rw [length_write, hg'.1]
      have := hout o ho
      omega
  rw [hzeros, writes_write_comm (by
      change pl ∉ (R.fieldsAt m g).map Prod.fst
      rwa [DecodeIdx.fieldsAt, DecodeIdx.map_fst_fields]), DecodeIdx.decoded,
    writes_zeros fun q hq => ⟨by have := hout _ (hkey q hq); omega, hz _ (hkey q hq)⟩] at r₁
  have hBg : (write g pl j).length = L ∧ ∀ v ∈ write g pl j, v ≤ V :=
    ⟨by rw [length_write, hL]; omega, forall_mem_write hgV (Nat.zero_le _) hjV⟩
  refine ⟨_, .seq r₁ (.assign ⟨width_le_of_le hBg.2 (hBg.1 ▸ hG), by simp⟩
    ⟨width_le_of_le hBg.2 (hBg.1 ▸ hG), by simp [write]; omega⟩), rfl, by simp [write]⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
