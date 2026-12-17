/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall

/-!
# The arguments of the row calls of a descriptor

A line reads rows of child tasks of its task (`DescKind.firstRowTask`, `RowTaskData.right`). A
procedure that reads them passes their arguments through the row-call interface
(`RowArgIdx.call`). This file computes the arguments of a child task from those of its task by
expressions of a counter program (`RowTaskArgs.directExpr`, `negativeExpr`, `preparationExpr`,
`leftExpr`, `rightExpr`, `copyExpr`), and writes the arguments of the two calls of a product
descriptor (`Desc.firstRowCall`, `Desc.secondRowCall`) into registers (`productArgsBody`): the
tasks of the two factors, the budget of the descriptor (`Desc.budget`) and the two ports.

The environment of the calls is the environment moved by the word of the descriptor, and the
suffix stacks are the stacks of the task. The caller moves the environment registers before the
calls (`RowCallIdx.Stores.left`, `RowCallIdx.Stores.right`: the factors keep the stacks).

## Main definitions

* `RowTaskArgs.directExpr`, …, `RowTaskArgs.copyExpr`: the arguments of the child tasks.
* `RowTaskArgs.leftKindExpr`: the kind of the left factor of a product.
* `productArgsBody`, `productArgsClearBody`: write the arguments of the two calls of a product
  descriptor, and clear them.

## Main results

* `RowTaskArgs.eval_directExpr`, …, `RowTaskArgs.eval_copyExpr`: the expressions compute the
  arguments of the child tasks.
* `productArgs_writes`: the written registers hold the arguments of the two calls;
  `productArgsBody_setGlobals`, `productArgsClearBody_setGlobals`: the bodies write and clear
  them.
* `Desc.firstRowCall_eq_call`, `Desc.secondRowCall_eq_call`: the calls of the registers are the
  calls of a product descriptor.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-- The third role, as a number. -/
private theorem val_third : ∀ s t : Fin 3, (Fin.third s t).val = (6 - (s.val + t.val)) % 3 := by
  decide

namespace RowTaskArgs

variable {m : ℕ}

/-! ### The arguments of the child tasks -/

/-- The fields in the local registers `i`, …, `i + 7`. -/
@[expose] def regs (i : ℕ) : RowTaskArgs Expr :=
  ⟨.reg i, .reg (i + 1), .reg (i + 2), .reg (i + 3), .reg (i + 4), .reg (i + 5), .reg (i + 6),
    .reg (i + 7)⟩

theorem map_eval_regs (x : RowTaskArgs ℕ) (rest : List ℕ) :
    (regs 0).map (·.eval (x.toList ++ rest)) = x := rfl

/-- The larger of two values. -/
@[expose] def maxExpr (a b : Expr) : Expr := .add a (.sub b a)

/-- The source role. -/
@[expose] def sourceExpr (x : RowTaskArgs Expr) : Expr := .mod x.roles (.const 3)

/-- The terminal role. -/
@[expose] def terminalExpr (x : RowTaskArgs Expr) : Expr :=
  .mod (.div x.roles (.const 3)) (.const 3)

/-- The third role. -/
@[expose] def thirdExpr (x : RowTaskArgs Expr) : Expr :=
  .mod (.sub (.const 6) (.add (sourceExpr x) (terminalExpr x))) (.const 3)

/-- The bin at the exponent `k` (`RowTaskData.direct`). -/
@[expose] def directExpr (x : RowTaskArgs Expr) (k : Expr) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, k, maxExpr x.a k, x.stage, .const 0, x.sourceLength,
    x.terminalLength⟩

/-- The negative correction (`RowTaskData.negative`). -/
@[expose] def negativeExpr (x : RowTaskArgs Expr) (rounds : ℕ) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, x.stage, maxExpr x.a x.stage, x.stage,
    .const (3 + 5 * (rounds - 1)), x.sourceLength, x.terminalLength⟩

/-- The preparation (`RowTaskData.preparation`). -/
@[expose] def preparationExpr (x : RowTaskArgs Expr) : RowTaskArgs Expr :=
  ⟨.add (.mod x.roles (.const 9)) (.const 9), x.u, x.a, x.t, x.stage, x.kind, x.sourceLength,
    x.terminalLength⟩

/-- The left factor of a product with the kind of code `κ` (`RowTaskData.left`). -/
@[expose] def leftExpr (x : RowTaskArgs Expr) (κ : Expr) : RowTaskArgs Expr :=
  ⟨.add (sourceExpr x) (.mul (.const 3) (thirdExpr x)), x.u, x.stage, x.stage, x.stage, κ,
    x.sourceLength, .const 0⟩

/-- The right factor of a product at the exponent `k` (`RowTaskData.right`). -/
@[expose] def rightExpr (x : RowTaskArgs Expr) (k : Expr) : RowTaskArgs Expr :=
  ⟨.add (thirdExpr x) (.mul (.const 3) (terminalExpr x)), x.stage, k, maxExpr x.a k, x.stage,
    .const 0, .const 0, x.terminalLength⟩

/-- The bin of the copies at the exponent `k` with the second symbol `j` (`RowTaskData.copy`).
The symbols themselves are pushed onto the suffix stacks. -/
@[expose] def copyExpr (x : RowTaskArgs Expr) (k j : Expr) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, k, maxExpr x.a k, .sub x.stage (.const 1),
    .add (.const 1) (.mul (.const 5) j), .add x.sourceLength (.const 1),
    .add x.terminalLength (.const 1)⟩

/-- The code of the kind of the left factors of a kind of code `c` that has one: the code
of `RowKind.leftFactor`, by indicators of the residue of `c` modulo `5`. -/
@[expose] def leftKindExpr (rounds : ℕ) (c : Expr) : Expr :=
  let q : Expr := .mod c (.const 5)
  let ge (n : ℕ) : Expr := .sub (.const 1) (.sub (.const n) q)
  let is1 : Expr := .sub (ge 1) (ge 2)
  let is4 : Expr := ge 4
  .add (.mul is1 (.const (3 + 5 * (rounds - 1))))
    (.add (.mul is4 (.sub c (.const 7)))
      (.mul (.sub (.sub (.const 1) is1) is4) (.sub c (.const 5))))

theorem eval_leftKindExpr (rounds : ℕ) (c : Expr) (r : List ℕ) {κ κ' : RowKind (Fin (m + 1))}
    (hc : c.eval r = RowCall.kindCode κ) (h : κ.leftFactor rounds = some κ') :
    (leftKindExpr rounds c).eval r = RowCall.kindCode κ' := by
  simp only [leftKindExpr, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_mod,
    Expr.eval_const, hc]
  rcases κ with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowKind.leftFactor, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [RowCall.kindCode, Nat.add_mul_mod_self_left] <;> norm_num <;> omega

/-- Read the fields of the task of the stored arguments. -/
private theorem fields_of_eq {x : RowTaskArgs Expr} {r : List ℕ} {τ : RowTaskData m}
    (hx : x.map (·.eval r) = .ofTask τ) :
    x.roles.eval r = τ.frame.source + 3 * τ.frame.terminal + 9 * τ.prep.toNat ∧
      x.u.eval r = τ.frame.u ∧ x.a.eval r = τ.frame.a ∧ x.t.eval r = τ.frame.t ∧
      x.stage.eval r = τ.stage ∧ x.kind.eval r = RowCall.kindCode τ.kind ∧
      x.sourceLength.eval r = τ.frame.ss.length ∧ x.terminalLength.eval r = τ.frame.st.length := by
  simp only [map, ofTask, RowTaskArgs.mk.injEq] at hx
  exact hx

/-- The roles of the stored arguments. -/
private theorem roles_eval (s t : Fin 3) (p : Bool) :
    (s + 3 * t + 9 * p.toNat : ℕ) % 9 = s + 3 * t ∧ (s + 3 * t + 9 * p.toNat : ℕ) % 3 = s ∧
      (s + 3 * t + 9 * p.toNat : ℕ) / 3 % 3 = t := by
  have := s.isLt
  have := t.isLt
  have := Bool.toNat_le p
  omega

variable {x : RowTaskArgs Expr} {r : List ℕ} {τ : RowTaskData m}

theorem eval_directExpr (hx : x.map (·.eval r) = .ofTask τ) (k : Expr) :
    (x.directExpr k).map (·.eval r) = .ofTask (τ.direct (k.eval r)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, directExpr, maxExpr, ofTask, RowTaskData.direct, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5, h7, h8,
    Bool.toNat_false, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_negativeExpr (hx : x.map (·.eval r) = .ofTask τ) (rounds : ℕ) :
    (x.negativeExpr rounds).map (·.eval r) = .ofTask (τ.negative rounds) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, negativeExpr, maxExpr, ofTask, RowTaskData.negative, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5, h7, h8,
    Bool.toNat_false, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_preparationExpr (hx : x.map (·.eval r) = .ofTask τ) :
    x.preparationExpr.map (·.eval r) = .ofTask τ.preparation := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, preparationExpr, ofTask, RowTaskData.preparation, Expr.eval_mod,
    Expr.eval_add, Expr.eval_const, h1, h2, h3, h4, h5, h6, h7, h8, Bool.toNat_true,
    RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem eval_leftExpr (hx : x.map (·.eval r) = .ofTask τ) {κ : Expr}
    {κ' : RowKind (Fin (m + 1))} (hκ : κ.eval r = RowCall.kindCode κ') :
    (x.leftExpr κ).map (·.eval r) = .ofTask (τ.left κ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, leftExpr, thirdExpr, sourceExpr, terminalExpr, ofTask, RowTaskData.left,
    Expr.eval_mod, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_div, Expr.eval_const,
    h1, h2, h5, h7, hκ, Bool.toNat_false, List.length_nil, val_third, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem eval_rightExpr (hx : x.map (·.eval r) = .ofTask τ) (k : Expr) :
    (x.rightExpr k).map (·.eval r) = .ofTask (τ.right (k.eval r)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, rightExpr, maxExpr, thirdExpr, sourceExpr, terminalExpr, ofTask,
    RowTaskData.right, RowFrameData.childFrame, Expr.eval_mod, Expr.eval_add, Expr.eval_mul,
    Expr.eval_sub, Expr.eval_div, Expr.eval_const, h1, h3, h5, h8, Bool.toNat_false,
    List.length_nil, val_third, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_copyExpr (hx : x.map (·.eval r) = .ofTask τ) (P : ℕ) (k j : Expr)
    (i j' : Fin (m + 1)) (hj : j.eval r = j') :
    (x.copyExpr k j).map (·.eval r) = .ofTask (τ.copy P (k.eval r) i j') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, copyExpr, maxExpr, ofTask, RowTaskData.copy, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5,
    h7, h8, hj, Bool.toNat_false, List.length_cons, RowCall.kindCode, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, trivial, trivial, trivial⟩

/-! ### Writing arguments -/

/-- The pairs of the registers `A` and the values `v` of the fields. -/
@[expose] def zip {β : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) : List (ℕ × β) :=
  [(A.roles, v.roles), (A.u, v.u), (A.a, v.a), (A.t, v.t), (A.stage, v.stage), (A.kind, v.kind),
    (A.sourceLength, v.sourceLength), (A.terminalLength, v.terminalLength)]

theorem map_zip {β γ : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) (f : β → γ) :
    (A.zip v).map (fun p => (p.1, f p.2)) = A.zip (v.map f) := rfl

theorem map_fst_zip {β : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) :
    (A.zip v).map Prod.fst = A.toList := rfl

/-- Writes with distinct registers that contain the fields `v` at the registers `A` leave `v` in
the registers. -/
theorem map_getD_writes {A : RowTaskArgs ℕ} {v : RowTaskArgs ℕ} {g : List ℕ}
    {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) (h : ∀ q ∈ A.zip v, q ∈ l) :
    A.map (fun i => (writes g l).getD i 0) = v := by
  simp only [zip, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [map, getD_writes_of_mem hnd h1, getD_writes_of_mem hnd h2, getD_writes_of_mem hnd h3,
    getD_writes_of_mem hnd h4, getD_writes_of_mem hnd h5, getD_writes_of_mem hnd h6,
    getD_writes_of_mem hnd h7, getD_writes_of_mem hnd h8]

end RowTaskArgs

/-! ### The stored suffixes of the factors -/

namespace RowCallIdx

variable {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ σ' : EnvData 3} {g g' : List ℕ}

/-- The left factor of a product keeps the suffix stacks of its task. -/
theorem Stores.left (h : Y.Stores τ σ g) (κ : RowKind (Fin (m + 1)))
    (henv : ∀ j, g'.getD (Y.env j) 0 = RowCall.channelCode (σ' j))
    (hsfx : ∀ r ∈ Y.stackRegs, g'.getD r 0 = g.getD r 0) : Y.Stores (τ.left κ) σ' g' := by
  obtain ⟨-, ss, st, hss, hst, hgs, hgt⟩ := h
  exact ⟨henv, ss, τ.frame.st ++ st, hss, hst, by rw [hsfx _ (by simp [stackRegs]), hgs]; rfl,
    by rw [hsfx _ (by simp [stackRegs]), hgt]; rfl⟩

/-- The right factor of a product keeps the suffix stacks of its task. -/
theorem Stores.right (h : Y.Stores τ σ g) (k : ℕ)
    (henv : ∀ j, g'.getD (Y.env j) 0 = RowCall.channelCode (σ' j))
    (hsfx : ∀ r ∈ Y.stackRegs, g'.getD r 0 = g.getD r 0) : Y.Stores (τ.right k) σ' g' := by
  obtain ⟨-, ss, st, hss, hst, hgs, hgt⟩ := h
  exact ⟨henv, τ.frame.ss ++ ss, st, hss, hst, by rw [hsfx _ (by simp [stackRegs]), hgs]; rfl,
    by rw [hsfx _ (by simp [stackRegs]), hgt]; rfl⟩

end RowCallIdx

/-! ### The arguments of the calls of a product descriptor -/

/-- The global registers loaded by `productArgsBody`, in the order of its local registers: the
fields of the task (`0`–`7`), the exponent (`8`), the budget (`9`) and the slack (`10`) of the row,
the difference (`11`), the sign (`12`) and the two ports (`13`, `14`) of the descriptor and the
number of ports (`15`). -/
@[expose] def productArgsIns (A : RowArgIdx) (R : DecodeIdx) : List ℕ :=
  A.task.toList ++ [R.exponent, R.budget, R.slack, R.diff, R.sign, R.left, R.right, R.ports]

/-- The budget of the descriptor (`Desc.budget`) from the local registers of `productArgsBody`. -/
@[expose] def productBudgetExpr : Expr :=
  let a : Expr := .reg 2
  let k : Expr := .reg 8
  let h : Expr := .mul (.const 4) (.add (.sub a k) (.sub k a))
  let cut : Expr := .mul (.const 2) (.add (.const 1) h)
  let last : Expr := .sub (.reg 9) (.add (.reg 10) (.sub cut (.reg 10)))
  .add (.sub (.sub last (.const 1)) (.reg 11)) (.reg 12)

/-- The stores of `productArgsBody`: the arguments of the left call into `AL` and those of the
right call into `AR`. -/
@[expose] def productArgsStores (rounds : ℕ) (AL AR : RowArgIdx) : List (ℕ × Expr) :=
  let x := RowTaskArgs.regs 0
  AL.task.zip (x.leftExpr (RowTaskArgs.leftKindExpr rounds (.reg 5))) ++
    [(AL.budget, productBudgetExpr), (AL.port, .mod (.reg 13) (.reg 15))] ++
    AR.task.zip (x.rightExpr (.reg 8)) ++
    [(AR.budget, productBudgetExpr), (AR.port, .mod (.reg 14) (.reg 15))]

/-- Write the arguments of the two calls of a product descriptor, from the arguments of the
task in `A` and the decoded descriptor in `R`. -/
@[expose] def productArgsBody (rounds : ℕ) (A AL AR : RowArgIdx) (R : DecodeIdx) : Stmt :=
  loadStoreBody (productArgsIns A R) (productArgsStores rounds AL AR)

/-- The registers written by `productArgsBody`. -/
@[expose] def productArgsOutputs (AL AR : RowArgIdx) : List ℕ :=
  AL.task.toList ++ [AL.budget, AL.port] ++ AR.task.toList ++ [AR.budget, AR.port]

theorem map_fst_productArgsStores (rounds : ℕ) (AL AR : RowArgIdx) :
    (productArgsStores rounds AL AR).map Prod.fst = productArgsOutputs AL AR := by
  simp [productArgsStores, productArgsOutputs, RowTaskArgs.map_fst_zip]

/-- The budget expression computes `Desc.budget`. -/
theorem eval_productBudgetExpr {m : ℕ} (D : Desc m) (x : RowTaskArgs ℕ) (a M d N : ℕ)
    (ha : x.a = a) :
    productBudgetExpr.eval (x.toList ++ [D.exponent a d, M, d, D.diff,
      if D.sign then 1 else 0, D.left, D.right, N]) = D.budget a M d := by
  simp only [productBudgetExpr, RowTaskArgs.toList, ha, Desc.budget,
    Cslib.LogSpaceEstimation.slackBudget, Cslib.LogSpaceEstimation.lastBudget,
    Cslib.LogSpaceEstimation.scaleCutoff, lineOffset, Expr.eval_add, Expr.eval_sub,
    Expr.eval_mul, Expr.eval_reg, Expr.eval_const, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  omega

/-- **The arguments of the calls of a product descriptor.** If the registers `A` hold the
arguments of the task `τ`, and the decoded registers hold the descriptor `D` of a row of budget
`M` and slack `d` with `N` ports, then the writes of `productArgsBody` put the arguments of the
left factor `τ.left κ` and of the right factor at the exponent of `D` into `AL` and `AR`, with the
budget of `D` and its two ports. -/
theorem productArgs_writes {m rounds N M d : ℕ} {A AL AR : RowArgIdx} {R : DecodeIdx}
    {D : Desc m} {τ : RowTaskData m} {κ : RowKind (Fin (m + 1))} {g : List ℕ}
    (hnd : (productArgsOutputs AL AR).Nodup)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hκ : τ.kind.leftFactor rounds = some κ)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hr : g.getD R.right 0 = D.right) (hN : g.getD R.ports 0 = N) :
    let g' := writes g (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g)
    (AL.task.map fun i => g'.getD i 0) = .ofTask (τ.left κ) ∧
      g'.getD AL.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AL.port 0 = D.left % N ∧
      (AR.task.map fun i => g'.getD i 0) = .ofTask (τ.right (D.exponent τ.frame.a d)) ∧
      g'.getD AR.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AR.port 0 = D.right % N := by
  intro g'
  set x := A.task.map fun i => g.getD i 0 with hxdef
  have hloc : (productArgsIns A R).map (g.getD · 0) = x.toList ++
      [D.exponent τ.frame.a d, M, d, D.diff, if D.sign then 1 else 0, D.left, D.right, N] := by
    simp only [productArgsIns, List.map_append, hk, hM, hd, hdiff, hs, hl, hr, hN, List.map_cons,
      List.map_nil]
    rfl
  set r := (productArgsIns A R).map (g.getD · 0)
  have hx : (RowTaskArgs.regs 0).map (·.eval r) = .ofTask τ := by
    rw [hloc, RowTaskArgs.map_eval_regs, ht]
  have hxa : x.a = τ.frame.a := by rw [ht]; rfl
  have hW : (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g).map
      Prod.fst = productArgsOutputs AL AR := by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_productArgsStores rounds AL AR
  have hnd' := hW ▸ hnd
  have hmem : ∀ q ∈ productArgsStores rounds AL AR, (q.1, q.2.eval r) ∈
      loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g :=
    fun q hq => List.mem_map.2 ⟨q, hq, rfl⟩
  have hbud : productBudgetExpr.eval r = D.budget τ.frame.a M d := by
    rw [hloc, eval_productBudgetExpr D x _ M d N hxa]
  have hkind : (RowTaskArgs.leftKindExpr rounds (.reg 5)).eval r = RowCall.kindCode κ :=
    RowTaskArgs.eval_leftKindExpr rounds _ r (κ := τ.kind)
      (by rw [hloc]; exact congrArg RowTaskArgs.kind ht) hκ
  have hreg8 : (Expr.reg 8).eval r = D.exponent τ.frame.a d := by rw [hloc]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← RowTaskArgs.eval_leftExpr hx hkind]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (by simp [productArgsStores, hp])
  · rw [getD_writes_of_mem hnd' (hmem (AL.budget, productBudgetExpr) (by simp [productArgsStores])),
      hbud]
  · rw [getD_writes_of_mem hnd' (hmem (AL.port, .mod (.reg 13) (.reg 15))
      (by simp [productArgsStores]))]
    simp [hloc, RowTaskArgs.toList]
  · rw [← hreg8, ← RowTaskArgs.eval_rightExpr hx]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (by simp [productArgsStores, hp])
  · rw [getD_writes_of_mem hnd' (hmem (AR.budget, productBudgetExpr) (by simp [productArgsStores])),
      hbud]
  · rw [getD_writes_of_mem hnd' (hmem (AR.port, .mod (.reg 14) (.reg 15))
      (by simp [productArgsStores]))]
    simp [hloc, RowTaskArgs.toList]

/-- The global registers after `productArgsBody`. -/
@[expose] def productArgsAt (rounds : ℕ) (A AL AR : RowArgIdx) (R : DecodeIdx) (g : List ℕ) :
    List ℕ :=
  writes g (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g)

/-- Set the registers of the arguments of the two calls back to zero. -/
@[expose] def productArgsClearBody (AL AR : RowArgIdx) : Stmt :=
  loadStoreBody [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The arguments are written** by `productArgsBody`. -/
theorem productArgsBody_setGlobals {rounds st pl J n V L : ℕ} {A AL AR : RowArgIdx}
    {R : DecodeIdx} {Ok : List ℕ → Prop} (hb : P.body st = productArgsBody rounds A AL AR R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧
      ∀ q ∈ loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g, q.2 ≤ V)
    (hout : ∀ o ∈ productArgsOutputs AL AR, o < L) (hpl : pl < L)
    (hplI : pl ∉ productArgsIns A R) (hplO : pl ∉ productArgsOutputs AL AR) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 17 * (2 * (encNat V).length + 1) ≤ W) :
    SetGlobals P w W G pl st Ok (fun g => g) (productArgsAt rounds A AL AR R) J n :=
  loadStoreBody_setGlobals hb hOk
    (fun q hq => hout _ (map_fst_productArgsStores rounds AL AR ▸ List.mem_map_of_mem hq)) hpl
    hplI (by rwa [map_fst_productArgsStores]) hJ hG
    (by simpa [productArgsIns, RowTaskArgs.toList] using hW)

/-- **The arguments are cleared** by `productArgsClearBody`, if their registers held zeros
before `productArgsBody`. -/
theorem productArgsClearBody_setGlobals {rounds cl pl J n V L : ℕ} {A AL AR : RowArgIdx}
    {R : DecodeIdx} {Ok : List ℕ → Prop} (hb : P.body cl = productArgsClearBody AL AR)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧
      (∀ o ∈ productArgsOutputs AL AR, g.getD o 0 = 0) ∧
      ∀ q ∈ loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g, q.2 ≤ V)
    (hout : ∀ o ∈ productArgsOutputs AL AR, o < L) (hpl : pl < L)
    (hplO : pl ∉ productArgsOutputs AL AR) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 2 * (2 * (encNat V).length + 1) ≤ W) :
    SetGlobals P w W G pl cl Ok (productArgsAt rounds A AL AR R) (fun g => g) J n := by
  have hkeys : ∀ g, (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR)
      g).map Prod.fst = productArgsOutputs AL AR := fun g => by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_productArgsStores rounds AL AR
  have hback : ∀ g, Ok g → writes (productArgsAt rounds A AL AR R g)
      (loadStoreWrites [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))
        (productArgsAt rounds A AL AR R g)) = g := fun g hg => by
    obtain ⟨hL, -, hz, -⟩ := hOk g hg
    have hl : loadStoreWrites [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))
        (productArgsAt rounds A AL AR R g) =
        (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g).map
          fun p => (p.1, 0) := by
      rw [← hkeys g]
      simp [loadStoreWrites, Function.comp_def]
    rw [hl, productArgsAt]
    refine writes_zeros fun p hp => ?_
    have hm : p.1 ∈ productArgsOutputs AL AR := hkeys g ▸ List.mem_map_of_mem hp
    exact ⟨hL ▸ hout _ hm, hz _ hm⟩
  intro g hg
  have h := loadStoreBody_setGlobals (P := P) (w := w) (W := W) (G := G) (n := n) (J := J)
    (V := V) (L := L) (A := productArgsAt rounds A AL AR R) (Ok := Ok) hb (fun g hg => by
      obtain ⟨hL, hV, hz, hq⟩ := hOk g hg
      refine ⟨?_, ?_, ?_⟩
      · rw [productArgsAt, length_writes fun q hq' => ?_, hL]
        rw [hL]; exact hout _ (hkeys g ▸ List.mem_map_of_mem hq')
      · exact forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hV hq
      · simp [loadStoreWrites])
    (by simpa using hout) hpl (by simp) (by simpa [Function.comp_def] using hplO) hJ hG
    (by simpa using (Nat.mul_le_mul_right _ (show 1 ≤ 2 by norm_num)).trans hW) g hg
  simpa only [hback g hg] using h

/-! ### The calls of a product descriptor -/

namespace Desc

variable {m : ℕ} {Y : RowCallIdx} {AL AR : RowArgIdx} {g : List ℕ}

/-- **The first call of a product descriptor is the call of the registers** that hold the
arguments of the left factor, the budget of the descriptor and its first port, at global
registers that store the moved environment. -/
theorem firstRowCall_eq_call (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {v : DescVisitData} {κ : RowKind (Fin (m + 1))}
    (hk : D.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    (hv : D.visitContext p τ M d P σ = some v)
    (ht : (AL.task.map fun i => g.getD i 0) = .ofTask (τ.left κ))
    (hM : g.getD AL.budget 0 = D.budget τ.frame.a M d) (hp : g.getD AL.port 0 = D.left % N)
    (hs : Y.Stores (τ.left κ) v.environment g) :
    D.firstRowCall p τ rounds N M d P σ = some (AL.call m Y g) := by
  have hb : v.tableBudget = D.budget τ.frame.a M d := by
    unfold visitContext at hv
    split at hv
    · cases hv; rfl
    · cases hv
  rw [RowArgIdx.call_of_stores ht hM hp hs, firstRowCall, hv]
  simp only [hk, DescKind.firstRowTask, RowTaskData.resolveLeft, hκ, Option.map_some]
  rw [← hb]
  rfl

/-- **The second call of a product descriptor is the call of the registers** that hold the
arguments of the right factor, the budget of the descriptor and its second port, at global
registers that store the moved environment. -/
theorem secondRowCall_eq_call (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {v : DescVisitData} {κ : RowKind (Fin (m + 1))}
    (hk : D.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    (hv : D.visitContext p τ M d P σ = some v)
    (ht : (AR.task.map fun i => g.getD i 0) = .ofTask (τ.right (D.exponent τ.frame.a d)))
    (hM : g.getD AR.budget 0 = D.budget τ.frame.a M d) (hp : g.getD AR.port 0 = D.right % N)
    (hs : Y.Stores (τ.right (D.exponent τ.frame.a d)) v.environment g) :
    D.secondRowCall p τ rounds N M d P σ = some (AR.call m Y g) := by
  have hb : v.tableBudget = D.budget τ.frame.a M d := by
    unfold visitContext at hv
    split at hv
    · cases hv; rfl
    · cases hv
  rw [RowArgIdx.call_of_stores ht hM hp hs, secondRowCall_of_product _ _ _ _ _ _ _ _ _ hk,
    firstRowCall, hv]
  simp only [hk, DescKind.firstRowTask, RowTaskData.resolveLeft, hκ, Option.map_some]
  rw [← hb]
  rfl

end Desc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
