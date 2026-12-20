/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon, Michael Wehar
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One round of the alphabet-reduction machine

A configuration `c'` of `Turing.MultiTapeTM.alphabetReduce tm ι b` on input `x` represents a
configuration `c` of `tm` on input `x.map ι` (`Turing.MultiTapeTM.AlphabetReduction.Represents`)
when both are in the same state of `tm`, at the start of a round, with the same input head
position and the output of `c` mapped back by `ι`, and each work tape of `c'` holds the blocks of
the corresponding work tape of `c`, with its head on the first cell of the block of the head of
`c`.

## Main results

* `Turing.MultiTapeTM.AlphabetReduction.represents_init`: initial configurations represent each
  other.
* `Turing.MultiTapeTM.AlphabetReduction.round`: from a represented running configuration, a round
  of `3 * w` steps reaches a configuration representing the next one, or halts with its output.
-/

@[expose] public section

namespace Turing.MultiTapeTM.AlphabetReduction

variable {k w : ℕ} {Γ Q : Type*}

/-- The tape `T` holds the blocks of the cells of `G`. -/
def BlockRel (b : BlockCode Γ w) (T : ℤ → Option Bool) (G : ℤ → Option Γ) : Prop :=
  ∀ (p : ℤ) (r : Fin w), T (w * p + r) = b.enc (G p) r

/-- The tape `T` with the cells from `m` on of the block starting at `base` rewritten by the write
instruction `wr`. -/
def blockTape (b : BlockCode Γ w) (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ))
    (m : ℕ) : ℤ → Option Bool :=
  match wr with
  | none => T
  | some a => fun z =>
    if h : base + m ≤ z ∧ (z - base).toNat < w then b.enc a ⟨(z - base).toNat, h.2⟩ else T z

/-- How far a head of `tm` moving by `d` has moved after `c` steps of the move phase. -/
def disp (w c : ℕ) : SignType → ℤ
  | .neg => -(min c (w - 1) : ℕ)
  | .zero => (min c 1 : ℕ)
  | .pos => c

variable [NeZero w] {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ} {b : BlockCode Γ w} {x : List Bool}

/-- The configuration `c'` represents the configuration `c` of `tm`; see the module docstring. -/
structure Represents (b : BlockCode Γ w) (ι : Bool ↪ Γ) (c : Cfg k Γ Q (x.map ι))
    (c' : Cfg k Bool (State k w Γ Q) x) : Prop where
  state : c'.state = c.state.map fun q => .read q 0 emptyBuf
  inputPos : (c'.inputPos : ℕ) = c.inputPos
  workTapes : ∀ i, BlockRel b (c'.workTapes i) (c.workTapes i)
  workTapePos : ∀ i, c'.workTapePos i = w * c.workTapePos i
  output : c'.output = c.output.filterMap (Function.partialInv ι)

/-- The configuration `c'` represents `c`, or both have halted with corresponding outputs. -/
def Sim (b : BlockCode Γ w) (ι : Bool ↪ Γ) (c : Cfg k Γ Q (x.map ι))
    (c' : Cfg k Bool (State k w Γ Q) x) : Prop :=
  Represents b ι c c' ∨
    c.state = none ∧ c'.state = none ∧ c'.output = c.output.filterMap (Function.partialInv ι)

lemma represents_init : Represents b ι (tm.initCfg (x.map ι)) ((tm.alphabetReduce ι b).initCfg x) :=
  { state := rfl
    inputPos := rfl
    workTapes := fun i p r => by simp [MultiTapeNTM.initCfg, b.enc_none]
    workTapePos := fun i => by simp [MultiTapeNTM.initCfg]
    output := rfl }

omit [NeZero w] in
/-- The input symbols of configurations with the same input head position. -/
lemma inputSymbol_eq_map {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x}
    (h : (c'.inputPos : ℕ) = c.inputPos) : c.inputSymbol = c'.inputSymbol.map ι := by
  unfold Cfg.inputSymbol
  by_cases h₀ : (c'.inputPos : ℕ) = 0
  · simp [Fin.ext_iff, h₀, ← h]
  by_cases h₁ : (c'.inputPos : ℕ) = x.length + 1
  · simp [Fin.ext_iff, h₁, ← h]
  · simp [Fin.ext_iff, h₀, h₁, ← h]

/-- A step of the simulator from a running configuration. -/
lemma step_eq (c' : Cfg k Bool (State k w Γ Q) x) {s : State k w Γ Q} (hs : c'.state = some s) :
    (tm.alphabetReduce ι b).step c' =
      (transition tm ι b s c'.inputSymbol c'.workTapeSymbols).apply c' := by
  rw [step_of_state hs, alphabetReduce, tr_ofTr]

/-! ### The read phase -/

/-- The configuration about to read cell `j` of each block, from the start `c'` of the round. -/
def readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    Cfg k Bool (State k w Γ Q) x :=
  { c' with
    state := some (.read q ⟨j, hj⟩ fun i r =>
      if r.val < j then c'.workTapes i (c'.workTapePos i + r) else none)
    workTapePos := fun i => c'.workTapePos i + j }

lemma readCfg_zero (c' : Cfg k Bool (State k w Γ Q) x) {q : Q}
    (h : c'.state = some (.read q 0 emptyBuf)) :
    readCfg c' q 0 (NeZero.pos w) = c' := by
  refine Cfg.ext ?_ rfl rfl (funext fun i => by simp [readCfg]) rfl
  simp only [readCfg, h]
  rfl

lemma step_readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j + 1 < w) :
    (tm.alphabetReduce ι b).step (readCfg c' q j (by omega)) = readCfg c' q (j + 1) hj := by
  rw [step_eq _ rfl]
  simp only [transition, hj, ↓reduceDIte]
  refine Cfg.ext ?_ (by simp [readCfg]) (by simp [readCfg]) (funext fun i => ?_)
    (by simp [readCfg])
  · simp only [Action.apply_state, readCfg, Option.some.injEq, State.read.injEq, true_and]
    funext i r
    by_cases hr : r = ⟨j, by omega⟩
    · subst hr
      simp [Cfg.workTapeSymbols]
    · have : r.val ≠ j := fun h => hr (Fin.ext h)
      simp only [ne_eq, hr, not_false_eq_true, Function.update_of_ne]
      congr 1
      exact propext (by omega)
  · simp [readCfg, SignType.cast]
    omega

lemma runFrom_readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    (tm.alphabetReduce ι b).runFrom (readCfg c' q 0 (NeZero.pos w)) j = readCfg c' q j hj := by
  induction j with
  | zero => rfl
  | succ j ih => rw [runFrom_succ, ih (by omega), step_readCfg]

/-- A run, its first step first. -/
lemma runFrom_succ' {k : ℕ} {S St : Type*} {inp : List S} {M : MultiTapeTM k S St}
    (cfg : Cfg k S St inp) (t : ℕ) : M.runFrom cfg (t + 1) = M.runFrom (M.step cfg) t :=
  Function.iterate_succ_apply _ _ _

/-- A run of no steps. -/
lemma runFrom_zero' {k : ℕ} {S St : Type*} {inp : List S} {M : MultiTapeTM k S St}
    (cfg : Cfg k S St inp) : M.runFrom cfg 0 = cfg :=
  rfl

/-! ### Writing the new blocks -/

omit [NeZero w] in
/-- The block of `T` from `base` with all its cells rewritten, read on the original tape: none
of them is past the end of the block. -/
lemma blockTape_width (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ)) :
    blockTape b T base wr w = T := by
  cases wr with
  | none => rfl
  | some a =>
    funext z
    simp only [blockTape]
    split_ifs with h
    · omega
    · rfl

/-- The work tape after a write instruction at a position. -/
def applyWrite {S : Type*} (T : ℤ → Option S) (pos : ℤ) : Option (Option S) → ℤ → Option S
  | none => T
  | some s => Function.update T pos s

omit [NeZero w] in
lemma apply_workTapes {S St : Type*} {inp : List S} (a : Action k S St) (cfg : Cfg k S St inp)
    (i : Fin k) :
    (a.apply cfg).workTapes i =
      applyWrite (cfg.workTapes i) (cfg.workTapePos i) (a.workTapes i).1 := by
  simp only [Action.apply_workTapes]
  split <;> simp_all [applyWrite]

omit [NeZero w] in
/-- Writing cell `m` of a block. -/
lemma applyWrite_writeCell (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ)) (m : ℕ)
    (hm : m < w) :
    applyWrite (blockTape b T base wr (m + 1)) (base + m) (writeCell b wr ⟨m, hm⟩) =
      blockTape b T base wr m := by
  cases wr with
  | none => rfl
  | some a =>
    funext z
    simp only [applyWrite, writeCell, Option.map_some, blockTape]
    by_cases hz : z = base + m
    · subst hz
      simp only [Function.update_self]
      split_ifs with h
      · congr
        omega
      · omega
    · rw [Function.update_of_ne hz]
      split_ifs <;> first | rfl | omega

/-- A configuration after the decision step of a round that started at `c'`: in state `s`, with
input head `ip`, output `out`, the cells from `m` on of each new block written, and heads at
`pos`. -/
def postCfg (b : BlockCode Γ w) (c' : Cfg k Bool (State k w Γ Q) x) (s : Option (State k w Γ Q))
    (ip : Fin (x.length + 2)) (out : List Bool) (wr : Fin k → Option (Option Γ)) (m : ℕ)
    (pos : Fin k → ℤ) : Cfg k Bool (State k w Γ Q) x :=
  ⟨s, ip, fun i => blockTape b (c'.workTapes i) (c'.workTapePos i) (wr i) m, pos, out⟩

lemma step_write (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (j : ℕ) (hj : j < w)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step
        (postCfg b c' (some (.write q' ⟨j, hj⟩ wr d)) ip out wr (j + 1)
          fun i => c'.workTapePos i + j) =
      postCfg b c' (some (afterWrite q' ⟨j, hj⟩ wr d)) ip out wr j
        fun i => c'.workTapePos i + j - 1 := by
  rw [step_eq _ rfl]
  refine Cfg.ext rfl (by simp [transition, postCfg]) (funext fun i => ?_)
    (funext fun i => by simp [transition, postCfg, SignType.cast]; omega)
    (by simp [transition, postCfg])
  rw [apply_workTapes]
  exact applyWrite_writeCell _ _ _ _ hj

lemma runFrom_write (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (wr : Fin k → Option (Option Γ))
    (d : Fin k → SignType) (ip : Fin (x.length + 2)) (out : List Bool) (j : ℕ) (hj : j < w) :
    (tm.alphabetReduce ι b).runFrom
        (postCfg b c' (some (.write q' ⟨j, hj⟩ wr d)) ip out wr (j + 1)
          fun i => c'.workTapePos i + j) (j + 1) =
      postCfg b c' (some (.move q' 0 d)) ip out wr 0 fun i => c'.workTapePos i - 1 := by
  induction j with
  | zero =>
    rw [runFrom_one, step_write]
    simp [afterWrite]
  | succ j ih =>
    rw [runFrom_succ', step_write]
    have hw : afterWrite q' ⟨j + 1, hj⟩ wr d = .write q' ⟨j, by omega⟩ wr d := by
      simp [afterWrite]
    have hp : (fun i => c'.workTapePos i + ((j + 1 : ℕ) : ℤ) - 1) =
        fun i => c'.workTapePos i + (j : ℤ) := by
      funext i
      push_cast
      ring
    rw [hw, hp, ih (by omega)]

/-! ### Moving the heads -/

/-- The configuration after `c` steps of the move phase. -/
def moveCfg (b : BlockCode Γ w) (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (c : ℕ)
    (hc : c < w + 1) (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType)
    (ip : Fin (x.length + 2)) (out : List Bool) : Cfg k Bool (State k w Γ Q) x :=
  postCfg b c' (some (.move q' ⟨c, hc⟩ d)) ip out wr 0
    fun i => c'.workTapePos i - 1 + disp w c (d i)

omit [NeZero w] in
lemma disp_succ (c : ℕ) (hc : c < w + 1) (s : SignType) :
    disp w c s + (moveStep w ⟨c, hc⟩ s : ℤ) = disp w (c + 1) s := by
  cases s <;> simp only [disp, moveStep] <;> (try split_ifs) <;> simp [SignType.cast] <;> omega

lemma step_moveCfg (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (c : ℕ) (hc : c < w)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step (moveCfg b c' q' c (by omega) wr d ip out) =
      moveCfg b c' q' (c + 1) (by omega) wr d ip out := by
  rw [step_eq _ rfl]
  refine Cfg.ext ?_ (by simp [transition, moveCfg, postCfg])
    (by simp [transition, moveCfg, postCfg])
    (funext fun i => ?_) (by simp [transition, moveCfg, postCfg])
  · simp [transition, moveCfg, postCfg, show c ≠ w by omega]
  · simp only [moveCfg, postCfg, transition, Action.apply_workTapePos]
    rw [← disp_succ c (by omega)]
    ring

lemma runFrom_moveCfg (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) (c : ℕ) (hc : c < w + 1) :
    (tm.alphabetReduce ι b).runFrom (moveCfg b c' q' 0 (by omega) wr d ip out) c =
      moveCfg b c' q' c hc wr d ip out := by
  induction c with
  | zero => rfl
  | succ c ih => rw [runFrom_succ, ih (by omega), step_moveCfg c' q' c (by omega)]

lemma step_moveCfg_last (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step (moveCfg b c' q' w (by omega) wr d ip out) =
      postCfg b c' (some (.read q' 0 emptyBuf)) ip out wr 0
        fun i => c'.workTapePos i - 1 + disp w (w + 1) (d i) := by
  rw [step_eq _ rfl]
  refine Cfg.ext ?_ (by simp [transition, moveCfg, postCfg])
    (by simp [transition, moveCfg, postCfg])
    (funext fun i => ?_) (by simp [transition, moveCfg, postCfg])
  · simp [transition, moveCfg, postCfg]
  · simp only [moveCfg, postCfg, transition, Action.apply_workTapePos]
    rw [← disp_succ w (by omega)]
    ring

/-! ### The decision step -/

omit [NeZero w] in
lemma readCfg_inputSymbol (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    (readCfg c' q j hj).inputSymbol = c'.inputSymbol :=
  rfl

/-- The decision step of a round: it reads the last cell of each block, takes the action `a` of
`tm`, and writes the last cell of each new block. -/
lemma step_decide {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x} {q : Q}
    (hR : Represents b ι c c') (n : ℕ) (hn : n + 1 = w) (a : Action k Γ Q)
    (ha : a = tm.tr q c.inputSymbol c.workTapeSymbols) :
    (tm.alphabetReduce ι b).step (readCfg c' q n (by omega)) =
      postCfg b c'
        (a.state.map fun q' => afterWrite q' ⟨n, by omega⟩ (fun i => (a.workTapes i).1)
          fun i => (a.workTapes i).2)
        (moveInputPos c'.inputPos a.inputTape)
        (c'.output ++ (a.output.bind (Function.partialInv ι)).toList)
        (fun i => (a.workTapes i).1) n (fun i => c'.workTapePos i + n - 1) := by
  have hbuf : ∀ i, Function.update
      (fun r : Fin w => if r.val < n then c'.workTapes i (c'.workTapePos i + r) else none)
      ⟨n, by omega⟩ (c'.workTapes i (c'.workTapePos i + n)) = b.enc (c.workTapeSymbols i) := by
    intro i
    funext r
    have hblock := hR.workTapes i (c.workTapePos i) r
    rw [← hR.workTapePos i] at hblock
    by_cases hr : r = ⟨n, by omega⟩
    · subst hr
      simpa [Cfg.workTapeSymbols] using hblock
    · have hlt : r.val < n := by
        have := r.isLt
        have : r.val ≠ n := fun h => hr (Fin.ext h)
        omega
      simpa [Function.update_of_ne hr, hlt, Cfg.workTapeSymbols] using hblock
  have hact :
      tm.tr q (c'.inputSymbol.map ι) (fun i => b.dec (b.enc (c.workTapeSymbols i))) = a := by
    simp only [BlockCode.dec_enc, ha, inputSymbol_eq_map hR.inputPos]
  rw [step_eq _ rfl]
  have hlast : ¬(n + 1 < w) := by omega
  simp only [transition, hlast, ↓reduceDIte, readCfg_inputSymbol]
  rw [show (readCfg c' q n (by omega)).workTapeSymbols =
      fun i => c'.workTapes i (c'.workTapePos i + n) from rfl]
  simp only [readCfg, hbuf, hact]
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · rw [apply_workTapes]
    have := applyWrite_writeCell (b := b) (c'.workTapes i) (c'.workTapePos i) (a.workTapes i).1 n
      (by omega)
    rw [hn, blockTape_width] at this
    exact this
  · simp [postCfg, SignType.cast]
    omega

lemma runFrom_afterDecision (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) (n : ℕ) (hn : n < w) :
    (tm.alphabetReduce ι b).runFrom
        (postCfg b c' (some (afterWrite q' ⟨n, hn⟩ wr d)) ip out wr n
          fun i => c'.workTapePos i + n - 1) n =
      postCfg b c' (some (.move q' 0 d)) ip out wr 0 fun i => c'.workTapePos i - 1 := by
  cases n with
  | zero =>
    change postCfg b c' (some (afterWrite q' ⟨0, hn⟩ wr d)) ip out wr 0
      (fun i => c'.workTapePos i + ((0 : ℕ) : ℤ) - 1) = _
    simp [afterWrite]
  | succ j =>
    have hw : afterWrite q' ⟨j + 1, hn⟩ wr d = .write q' ⟨j, by omega⟩ wr d := by
      simp [afterWrite]
    have hp : (fun i => c'.workTapePos i + ((j + 1 : ℕ) : ℤ) - 1) =
        fun i => c'.workTapePos i + (j : ℤ) := by
      funext i
      push_cast
      ring
    rw [hw, hp, runFrom_write]

omit [NeZero w] in
lemma moveCfg_zero (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    moveCfg b c' q' 0 (by omega) wr d ip out =
      postCfg b c' (some (.move q' 0 d)) ip out wr 0 fun i => c'.workTapePos i - 1 := by
  simp only [moveCfg]
  congr 2
  funext i
  cases d i <;> simp [disp]

/-! ### A whole round -/

omit [NeZero w] in
lemma eq_of_mem_block {p p' : ℤ} {r : ℕ} (hr : r < w) (h₁ : w * p ≤ w * p' + r)
    (h₂ : w * p' + r - w * p < w) : p' = p := by
  rcases lt_trichotomy p' p with h | h | h
  · have : w * p' + w ≤ w * p := by nlinarith
    have : (r : ℤ) < w := by exact_mod_cast hr
    linarith
  · exact h
  · have : w * p + w ≤ w * p' := by nlinarith
    have : (0 : ℤ) ≤ r := by positivity
    linarith

omit [NeZero w] in
/-- Rewriting a whole block of a tape holding blocks. -/
lemma blockRel_blockTape {T : ℤ → Option Bool} {G : ℤ → Option Γ} (h : BlockRel b T G) (p : ℤ)
    (wr : Option (Option Γ)) :
    BlockRel b (blockTape b T (w * p) wr 0) (applyWrite G p wr) := by
  intro p' r
  cases wr with
  | none => exact h p' r
  | some a =>
    simp only [blockTape, applyWrite]
    have hr : (r : ℤ) < w := by exact_mod_cast r.isLt
    split_ifs with hc
    · have hz0 : 0 ≤ w * p' + r - w * p := by linarith [hc.1]
      have hz : (((w * p' + r - w * p).toNat : ℕ) : ℤ) = w * p' + r - w * p :=
        Int.toNat_of_nonneg hz0
      have hlt : w * p' + r - w * p < w := by
        have := hc.2
        omega
      obtain rfl := eq_of_mem_block r.isLt (by linarith [hc.1]) hlt
      simp only [Function.update_self]
      congr
      omega
    · have hp : p' ≠ p := by
        rintro rfl
        apply hc
        refine ⟨by simp, ?_⟩
        simp
      rw [Function.update_of_ne hp]
      exact h p' r

omit [NeZero w] in
lemma disp_full (hw : 0 < w) (s : SignType) : disp w (w + 1) s - 1 = w * (s : ℤ) := by
  cases s with
  | zero => simp [disp, SignType.cast]
  | neg => simp [disp, SignType.cast]; omega
  | pos => simp [disp, SignType.cast]

omit [NeZero w] in
lemma filterMap_toList (ι : Bool ↪ Γ) (o : Option Γ) :
    o.toList.filterMap (Function.partialInv ι) = (o.bind (Function.partialInv ι)).toList := by
  cases o with
  | none => rfl
  | some a => cases h : Function.partialInv ι a <;> simp [h]

/-- **One round.** From a configuration representing a running configuration `c` of `tm`, the
simulator reaches in `3 * w` steps a configuration representing the next configuration of `tm`,
or halts with the corresponding output when `tm` halts. -/
theorem round {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x} {q : Q}
    (hR : Represents b ι c c') (hq : c.state = some q) :
    Sim b ι (tm.step c) ((tm.alphabetReduce ι b).runFrom c' (3 * w)) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = w := ⟨w - 1, by have := NeZero.pos w; omega⟩
  have hc' : c'.state = some (.read q 0 emptyBuf) := by rw [hR.state, hq]; rfl
  set a := tm.tr q c.inputSymbol c.workTapeSymbols with ha
  rw [show 3 * w = n + (1 + (n + (w + 1))) by omega, runFrom_add, ← readCfg_zero c' hc',
    runFrom_readCfg c' q n (by omega), runFrom_add, runFrom_one, step_decide hR n hn a ha,
    step_of_state hq, ← ha]
  have hout : c'.output ++ (a.output.bind (Function.partialInv ι)).toList =
      (a.apply c).output.filterMap (Function.partialInv ι) := by
    simp [hR.output, List.filterMap_append, filterMap_toList]
  cases hs : a.state with
  | none =>
    right
    rw [runFrom_eq_of_halt _ _ (Nat.zero_le _) (by simp [postCfg, runFrom_zero']),
      runFrom_zero']
    exact ⟨by simp [hs], by simp [postCfg], by simpa [postCfg] using hout⟩
  | some q' =>
    left
    simp only [Option.map_some]
    rw [runFrom_add, runFrom_afterDecision, ← moveCfg_zero, runFrom_add,
      runFrom_moveCfg _ _ _ _ _ _ w (by omega), runFrom_one, step_moveCfg_last]
    refine ⟨by simp [postCfg, hs], ?_, fun i => ?_, fun i => ?_, by simpa [postCfg] using hout⟩
    · have h₁ := val_moveInputPos_eq c'.inputPos a.inputTape
      have h₂ := val_moveInputPos_eq c.inputPos a.inputTape
      simp only [List.length_map] at h₂
      simp only [postCfg, Action.apply_inputPos]
      have := hR.inputPos
      omega
    · simp only [postCfg]
      rw [apply_workTapes, hR.workTapePos i]
      exact blockRel_blockTape (hR.workTapes i) _ _
    · simp only [postCfg, Action.apply_workTapePos, hR.workTapePos i]
      have := disp_full (NeZero.pos w) (a.workTapes i).2
      linarith

/-! ### Whole runs -/

/-- **The simulation.** After `t` steps of `tm` and `3 * w * t` steps of the simulator, the
configurations still correspond. -/
theorem sim_runFrom {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x}
    (h : Sim b ι c c') (t : ℕ) :
    Sim b ι (tm.runFrom c t) ((tm.alphabetReduce ι b).runFrom c' (3 * w * t)) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [runFrom_succ, show 3 * w * (t + 1) = 3 * w * t + 3 * w by ring, runFrom_add]
    rcases ih with hR | ⟨hs, hs', hout⟩
    · cases hq : (tm.runFrom c t).state with
      | some q => exact round hR hq
      | none =>
        have hs' : ((tm.alphabetReduce ι b).runFrom c' (3 * w * t)).state = none := by
          rw [hR.state, hq]
          rfl
        right
        rw [step_of_halt hq, runFrom_eq_of_halt _ ((tm.alphabetReduce ι b).runFrom c' (3 * w * t))
          (Nat.zero_le _) hs']
        exact ⟨hq, hs', hR.output⟩
    · right
      rw [step_of_halt hs, runFrom_eq_of_halt _ ((tm.alphabetReduce ι b).runFrom c' (3 * w * t))
        (Nat.zero_le _) hs']
      exact ⟨hs, hs', hout⟩

end Turing.MultiTapeTM.AlphabetReduction
