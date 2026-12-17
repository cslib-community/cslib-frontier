/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData

/-!
# Row calls passed in registers

A procedure that answers something about a row call (`RowCallData`: a task, a budget, an
environment and a port) receives the call in two parts: small arguments, and global registers
shared by all procedures.

* The arguments are the *task code* (`RowCall.taskCode`: the roles, the preparation bit, the
  exponents, the stage, the kind and the lengths of the two suffixes), the budget `M` and the port.
* The global registers (`RowCallIdx`) hold the environment, one channel per register
  (`RowCall.channelCode`, three levels of `Nat.pair`), the cursor, and the two suffix stacks in one
  register `sfx` (`RowCall.stacksCode`: a pair of base-`(m + 2)` numbers whose lowest digit is the
  last pushed symbol).

The suffixes of a task are the top symbols of the stacks, as many as the lengths in its code. A
child task that drops a suffix (the factors `RowTaskData.left` and `RowTaskData.right`) gets
length zero, and a copy pushes one symbol on each stack, so the stacks are only pushed and popped.

`RowCall.ofArgs` decodes the arguments and the registers into the call. All codes are total and
invert the encodings (`RowCall.ofArgs_of_stores`).

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCallIdx`: the global
  registers of a row call.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.taskCode`: the code of
  a task without its suffixes.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs`: the row call
  of a task code, a budget and a port at the global registers.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCallIdx.Stores`: the global
  registers store an environment and the suffixes of a task.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowArgIdx.call`: the row call
  of arguments that a caller has put into registers.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs_of_stores`: the
  call decoded from the code of a task at registers that store it is the call of the task.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs_congr`: the call
  depends only on the environment and suffix registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Matrix.HierarchyParams.H4RankEnvironment
open Matrix

attribute [-simp] List.getD_eq_getElem?_getD

namespace RowCall

/-! ### Environments -/

/-- The code of a vector of four naturals. -/
@[expose] def vecCode (v : VecData) : ℕ :=
  Nat.pair (Nat.pair (v 0) (v 1)) (Nat.pair (v 2) (v 3))

/-- The vector of a code. -/
@[expose] def vecOfCode (n : ℕ) : VecData :=
  ![n.unpair.1.unpair.1, n.unpair.1.unpair.2, n.unpair.2.unpair.1, n.unpair.2.unpair.2]

@[simp] theorem vecOfCode_vecCode (v : VecData) : vecOfCode (vecCode v) = v := by
  funext i
  fin_cases i <;> simp [vecOfCode, vecCode]

@[simp] theorem vecCode_vecOfCode (n : ℕ) : vecCode (vecOfCode n) = n := by
  simp [vecCode, vecOfCode]

/-- The code of a channel: the codes of its offset and frame vectors. -/
@[expose] def channelCode (c : ChannelData) : ℕ :=
  Nat.pair (vecCode c.1) (vecCode c.2)

/-- The channel of a code. -/
@[expose] def channelOfCode (n : ℕ) : ChannelData :=
  (vecOfCode n.unpair.1, vecOfCode n.unpair.2)

@[simp] theorem channelOfCode_channelCode (c : ChannelData) :
    channelOfCode (channelCode c) = c := by
  simp [channelOfCode, channelCode]

@[simp] theorem channelCode_channelOfCode (n : ℕ) : channelCode (channelOfCode n) = n := by
  simp [channelOfCode, channelCode]

/-- The channels are the numbers. -/
@[expose] def channelEquiv : ChannelData ≃ ℕ where
  toFun := channelCode
  invFun := channelOfCode
  left_inv := channelOfCode_channelCode
  right_inv := channelCode_channelOfCode

theorem channelCode_injective : Function.Injective channelCode :=
  channelEquiv.injective

/-! ### Suffix stacks -/

/-- The code of a stack of symbols at most `m`, the head lowest: base `m + 2` with digits
`s + 1`. Pushing `s` onto the stack of code `c` gives the code `s + 1 + (m + 2) * c`. -/
@[expose] def suffixCode (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | s :: l => s + 1 + (m + 2) * suffixCode m l

/-- The stack of a code. -/
@[expose] def suffixOfCode (m n : ℕ) : List ℕ :=
  if h : n = 0 then [] else (n % (m + 2) - 1) :: suffixOfCode m (n / (m + 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

theorem suffixOfCode_suffixCode {m : ℕ} :
    ∀ {l : List ℕ}, (∀ s ∈ l, s ≤ m) → suffixOfCode m (suffixCode m l) = l
  | [], _ => by simp [suffixCode, suffixOfCode]
  | s :: l, h => by
    have hs := h s (List.mem_cons_self ..)
    have hmod : (s + 1 + (m + 2) * suffixCode m l) % (m + 2) = s + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (s + 1 + (m + 2) * suffixCode m l) / (m + 2) = suffixCode m l := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hne : s + 1 + (m + 2) * suffixCode m l ≠ 0 := by omega
    rw [suffixCode, suffixOfCode]
    simp only [hne, ↓reduceDIte]
    rw [hmod, hdiv,
      suffixOfCode_suffixCode fun t ht => h t (List.mem_cons_of_mem _ ht)]
    rfl

/-- The code of the two suffix stacks. -/
@[expose] def stacksCode (m : ℕ) (ss st : List ℕ) : ℕ :=
  Nat.pair (suffixCode m ss) (suffixCode m st)

/-! ### Kinds and tasks -/

/-- The code of a kind: the constructor modulo `5`, the payload above. -/
@[expose] def kindCode {m : ℕ} : RowKind (Fin (m + 1)) → ℕ
  | .bin => 0
  | .copyBin j => 1 + 5 * j
  | .pilotCorr i => 2 + 5 * i
  | .corr i => 3 + 5 * i
  | .score i => 4 + 5 * i

/-- The kind of a code. -/
@[expose] def kindOfCode (m n : ℕ) : RowKind (Fin (m + 1)) :=
  match n % 5 with
  | 0 => .bin
  | 1 => .copyBin (Fin.ofNat (m + 1) (n / 5))
  | 2 => .pilotCorr (n / 5)
  | 3 => .corr (n / 5)
  | _ => .score (n / 5)

@[simp] theorem kindOfCode_kindCode {m : ℕ} (κ : RowKind (Fin (m + 1))) :
    kindOfCode m (kindCode κ) = κ := by
  have h5 : ∀ r i, r < 5 → (r + 5 * i) % 5 = r ∧ (r + 5 * i) / 5 = i := fun r i hr =>
    ⟨by omega, by omega⟩
  cases κ with
  | bin => rfl
  | copyBin j =>
    obtain ⟨h1, h2⟩ := h5 1 j (by omega)
    simp only [kindOfCode, kindCode, h1, h2, Fin.ofNat_val_eq_self]
  | pilotCorr i =>
    obtain ⟨h1, h2⟩ := h5 2 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]
  | corr i =>
    obtain ⟨h1, h2⟩ := h5 3 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]
  | score i =>
    obtain ⟨h1, h2⟩ := h5 4 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]

/-- The code of a task without its suffixes: its roles and preparation bit, its exponents, its
stage, its kind and the lengths of its two suffixes. -/
@[expose] def taskCode {m : ℕ} (τ : RowTaskData m) : ℕ :=
  Nat.pair (τ.frame.source + 3 * τ.frame.terminal + 9 * τ.prep.toNat)
    (Nat.pair τ.frame.u (Nat.pair τ.frame.a (Nat.pair τ.frame.t
      (Nat.pair τ.stage (Nat.pair (kindCode τ.kind)
        (Nat.pair τ.frame.ss.length τ.frame.st.length))))))

/-- The task of a code whose suffixes are the tops of the stacks `ss` and `st`. -/
@[expose] def taskOfCode (m n : ℕ) (ss st : List ℕ) : RowTaskData m :=
  let h := n.unpair.1
  let r₁ := n.unpair.2
  let r₂ := r₁.unpair.2
  let r₃ := r₂.unpair.2
  let r₄ := r₃.unpair.2
  let r₅ := r₄.unpair.2
  let r₆ := r₅.unpair.2
  ⟨⟨Fin.ofNat 3 h, Fin.ofNat 3 (h / 3), r₁.unpair.1, r₂.unpair.1, r₃.unpair.1,
      ss.take r₆.unpair.1, st.take r₆.unpair.2⟩,
    r₄.unpair.1, kindOfCode m r₅.unpair.1, decide (h / 9 = 1)⟩

theorem taskOfCode_taskCode {m : ℕ} (τ : RowTaskData m) (ss' st' : List ℕ) :
    taskOfCode m (taskCode τ) (τ.frame.ss ++ ss') (τ.frame.st ++ st') = τ := by
  obtain ⟨⟨s, t, u, a, t', ss, st⟩, stage, κ, prep⟩ := τ
  have hs := s.isLt
  have ht := t.isLt
  have hp : prep.toNat ≤ 1 := Bool.toNat_le prep
  simp only [taskOfCode, taskCode, Nat.unpair_pair, List.take_left', kindOfCode_kindCode]
  have h1 : Fin.ofNat 3 (s + 3 * t + 9 * prep.toNat) = s := Fin.ext <| by
    simp only [Fin.val_ofNat]; omega
  have h2 : Fin.ofNat 3 ((s + 3 * t + 9 * prep.toNat) / 3) = t := Fin.ext <| by
    simp only [Fin.val_ofNat]; omega
  have h3 : decide ((s + 3 * t + 9 * prep.toNat : ℕ) / 9 = 1) = prep := by
    cases prep <;> simp <;> omega
  rw [h1, h2, h3]

end RowCall

/-- The global registers of a row call: the three channels of the environment, the cursor and the
two suffix stacks. -/
structure RowCallIdx where
  /-- The register of each channel of the environment. -/
  env : Fin 3 → ℕ
  /-- The cursor. -/
  cur : ℕ
  /-- The two suffix stacks (`RowCall.stacksCode`). -/
  sfx : ℕ

namespace RowCallIdx

/-- The environment in the global registers. -/
@[expose] def envAt (Y : RowCallIdx) (g : List ℕ) : EnvData 3 :=
  fun j => RowCall.channelOfCode (g.getD (Y.env j) 0)

/-- The cursor in the global registers. -/
@[expose] def curAt (Y : RowCallIdx) (g : List ℕ) : ℕ :=
  g.getD Y.cur 0

/-- The global registers store the environment `σ` and stacks whose tops are the suffixes of the
task `τ`, with symbols at most `m`. -/
@[expose] def Stores {m : ℕ} (Y : RowCallIdx) (τ : RowTaskData m) (σ : EnvData 3)
    (g : List ℕ) : Prop :=
  (∀ j, g.getD (Y.env j) 0 = RowCall.channelCode (σ j)) ∧
    ∃ ss st : List ℕ, (∀ s ∈ τ.frame.ss ++ ss, s ≤ m) ∧ (∀ s ∈ τ.frame.st ++ st, s ≤ m) ∧
      g.getD Y.sfx 0 = RowCall.stacksCode m (τ.frame.ss ++ ss) (τ.frame.st ++ st)

theorem envAt_of_stores {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ : EnvData 3}
    {g : List ℕ} (h : Y.Stores τ σ g) : Y.envAt g = σ :=
  funext fun j => by rw [envAt, h.1 j, RowCall.channelOfCode_channelCode]

end RowCallIdx

namespace RowCall

/-- **The row call of the arguments.** The task of the code `task` with suffixes on top of the
stacks in the register `Y.sfx`, the budget `M`, the environment in the registers `Y.env` and the
port `port`. -/
@[expose] def ofArgs (m : ℕ) (Y : RowCallIdx) (task M port : ℕ) (g : List ℕ) : RowCallData m :=
  let s := (g.getD Y.sfx 0).unpair
  ⟨taskOfCode m task (suffixOfCode m s.1) (suffixOfCode m s.2), M, Y.envAt g, port⟩

/-- At registers that store a task and an environment, the call of the task's code is the call of
the task. -/
theorem ofArgs_of_stores {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ : EnvData 3}
    {g : List ℕ} (h : Y.Stores τ σ g) (M port : ℕ) :
    ofArgs m Y (taskCode τ) M port g = ⟨τ, M, σ, port⟩ := by
  have he := RowCallIdx.envAt_of_stores h
  obtain ⟨-, ss, st, hss, hst, hg⟩ := h
  simp only [ofArgs]
  rw [he, hg, stacksCode, Nat.unpair_pair,
    suffixOfCode_suffixCode hss, suffixOfCode_suffixCode hst, taskOfCode_taskCode]

/-- The call depends only on the registers of the environment and of the suffix stacks. -/
theorem ofArgs_congr {m : ℕ} {Y : RowCallIdx} {task M port : ℕ} {g g' : List ℕ}
    (henv : ∀ j, g.getD (Y.env j) 0 = g'.getD (Y.env j) 0)
    (hsfx : g.getD Y.sfx 0 = g'.getD Y.sfx 0) :
    ofArgs m Y task M port g = ofArgs m Y task M port g' := by
  have he : Y.envAt g = Y.envAt g' := funext fun j => by rw [RowCallIdx.envAt, henv j]; rfl
  rw [ofArgs, ofArgs, hsfx, he]

@[simp] theorem ofArgs_clock (m : ℕ) (Y : RowCallIdx) (task M port : ℕ) (g : List ℕ) :
    (ofArgs m Y task M port g).clock = M := rfl

@[simp] theorem ofArgs_port (m : ℕ) (Y : RowCallIdx) (task M port : ℕ) (g : List ℕ) :
    (ofArgs m Y task M port g).port = port := rfl

@[simp] theorem ofArgs_environment (m : ℕ) (Y : RowCallIdx) (task M port : ℕ) (g : List ℕ) :
    (ofArgs m Y task M port g).environment = Y.envAt g := rfl

end RowCall

/-- Registers that hold the arguments of a row call: the task code, the budget and the port. -/
structure RowArgIdx where
  /-- The task code (`RowCall.taskCode`). -/
  task : ℕ
  /-- The budget. -/
  budget : ℕ
  /-- The port. -/
  port : ℕ

namespace RowArgIdx

/-- The row call of the arguments in the registers `A` at the global registers `Y`. -/
@[expose] def call (A : RowArgIdx) (m : ℕ) (Y : RowCallIdx) (g : List ℕ) : RowCallData m :=
  RowCall.ofArgs m Y (g.getD A.task 0) (g.getD A.budget 0) (g.getD A.port 0) g

/-- The registers the call reads. -/
@[expose] def regs (A : RowArgIdx) (Y : RowCallIdx) : List ℕ :=
  [A.task, A.budget, A.port, Y.sfx, Y.env 0, Y.env 1, Y.env 2]

/-- The call depends only on the registers it reads. -/
theorem call_congr {A : RowArgIdx} {m : ℕ} {Y : RowCallIdx} {g g' : List ℕ}
    (h : ∀ r ∈ A.regs Y, g'.getD r 0 = g.getD r 0) : A.call m Y g' = A.call m Y g := by
  simp only [regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [call, call, h1, h2, h3]
  refine RowCall.ofArgs_congr (fun j => ?_) h4
  fin_cases j
  · exact h5
  · exact h6
  · exact h7

end RowArgIdx

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
