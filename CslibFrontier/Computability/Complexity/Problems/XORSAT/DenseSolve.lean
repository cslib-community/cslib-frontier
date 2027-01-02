/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic-time unique solver for dense binary linear systems

Extends `Cslib.Complexity.XORSAT.Dense` from satisfiability (`decide`) to a unique-solution solver
`Cslib.Complexity.XORSAT.Dense.solve` on a native multi-tape Turing machine.

Given a dense `𝔽₂`-linear system `q : Dense.Input` with `m = q.rows.length` equations in
`n = q.width` variables, `solve q` performs `n` rounds of `Dense.step`, emits the first pivot row
`pivotRow (step^[i] q.rows)` of each round, checks consistency of `step^[n] q.rows`, and—when
every column has a pivot and the residual system is consistent—recovers the unique solution by
back-substitution (`backSub`).

Using linear-time `ZipTransducer` passes for `List.zipWith Bool.xor`, `BitString.listDot`, and
unary/bitstring length comparison, together with `streamFold_sum` / `streamFold_pair_sum` and
`iterate_unary_stream_sum`, each column step runs in `O((m + 1) * (w + 1))` time (where `w` is the
maximum row width), giving total native multi-tape Turing time `O((m + n + 1) * (n + 1) ^ 2)` on
every well-formed `m × n` system.

## Main definitions

* `Cslib.Complexity.XORSAT.Dense.pivotRow`: first row with leading bit `true`.
* `Cslib.Complexity.XORSAT.Dense.pivots`: the `q.width` pivot options collected during elimination.
* `Cslib.Complexity.XORSAT.Dense.backSub`: back-substitution recovering a bit vector from full-rank
  pivots.
* `Cslib.Complexity.XORSAT.Dense.solve`: returns `some a` iff `q` is well-formed and has unique
  solution `a`.
* `Cslib.Complexity.XORSAT.Dense.maxRowWidth`: maximum coefficient-word length across `F`.

## Main results

* `Cslib.Complexity.XORSAT.Dense.solve_eq_some_iff`: exact characterization of `solve q = some a`
  as well-formedness plus unique satisfiability by `a`.
* `Cslib.Complexity.XORSAT.Dense.computableInO_solve`: native multi-tape Turing
  `ComputableInOWithOutput` certificate for `solve` in time
  `O((n + 1) * (m + n + 1) * (n + w + 1))`, simplifying to `O((m + n + 1) * (n + 1) ^ 2)`
  whenever `Width n F` (`solve_time_le_of_width`).
-/

public section

namespace Cslib.Complexity.XORSAT.Dense

open Turing.MultiTapeTM Cslib.BitString

/-! ### Functional solver definitions -/

/-- The first row in `F` whose leading coefficient is `true`. -/
@[expose] def pivotRow (F : System) : Option Row :=
  F.find? fun e => e.coeffs.headD false

/-- Collect the pivot row (if any) at each of the `q.width` elimination columns. -/
@[expose] def pivots (q : Input) : List (Option Row) :=
  (List.range q.width).map fun i => pivotRow (step^[i] q.rows)

/-- One back-substitution step given the already solved suffix `sol` and a pivot row `p`. -/
@[expose] def backSubStep (sol : List Bool) (p : Row) : List Bool :=
  (p.rhs ^^ listDot p.coeffs.tail sol) :: sol

/-- Back-substitution over a list of column pivots in forward column order `0, …, n - 1`.
Returns `some a` when every column has a pivot, and `none` otherwise. -/
@[expose] def backSub (ps : List (Option Row)) : Option (List Bool) :=
  if ps.all Option.isSome then
    some (ps.reverse.foldl (fun sol o =>
      match o with
      | some p => backSubStep sol p
      | none => false :: sol) [])
  else none

/-- Solve a dense `𝔽₂`-linear system when it is well-formed and has a unique solution. -/
@[expose] def solve (q : Input) : Option (List Bool) :=
  if decide q then backSub (pivots q) else none

/-- Maximum coefficient-word length appearing in a system `F`. -/
@[expose] def maxRowWidth (F : System) : ℕ :=
  listMax (fun e : Row => e.coeffs.length) F

/-! ### Algebraic correctness -/

private theorem dot_cons_eq (e : Row) (b : Bool) (a : List Bool) :
    listDot e.coeffs (b :: a) =
      ((e.coeffs.headD false && b) ^^ listDot e.coeffs.tail a) := by
  cases h : e.coeffs with
  | nil => simp [listDot_nil_left]
  | cons c cs =>
    simp only [List.headD_cons, List.tail_cons, listDot_cons, Bool.add_eq_xor, Bool.mul_eq_and]

private theorem holds_step_of_holds {n : ℕ} {F : System} (hF : Width (n + 1) F)
    {b : Bool} {a : List Bool} (h : Holds F (b :: a)) : Holds (step F) a := by
  cases hfind : F.find? (fun r => r.coeffs.headD false) with
  | none =>
    have hz (r : Row) (hr : r ∈ F) : r.coeffs.headD false = false :=
      Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    simp only [clear, hz r hr, Bool.false_eq_true, ↓reduceIte]
    have hh := h r hr
    rw [dot_cons_eq, hz r hr] at hh
    simpa using hh
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hfind
    have hp : p.coeffs.headD false = true :=
      List.find?_some (p := fun r : Row => r.coeffs.headD false) hfind
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have hcl : clear (Option.getD (F.find? fun r => r.coeffs.headD false) ⟨[], false⟩) r =
        clear p r := by rw [hfind, Option.getD_some]
    rw [hcl]
    exact (clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm) b a hp (h p hpmem)).mpr (h r hr)

private theorem lift_step_solution {n : ℕ} {F : System} (hF : Width (n + 1) F)
    {a : List Bool} (h : Holds (step F) a) :
    ∃ b : Bool, Holds F (b :: a) := by
  cases hfind : F.find? (fun r => r.coeffs.headD false) with
  | none =>
    have hz (r : Row) (hr : r ∈ F) : r.coeffs.headD false = false :=
      Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)
    refine ⟨false, fun r hr => ?_⟩
    have hr' : clear (Option.getD (F.find? fun r => r.coeffs.headD false) ⟨[], false⟩) r ∈
        step F := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hh := h _ hr'
    simp only [clear, hz r hr, Bool.false_eq_true, ↓reduceIte] at hh
    rw [dot_cons_eq, hz r hr]
    simpa using hh
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hfind
    have hp : p.coeffs.headD false = true :=
      List.find?_some (p := fun r : Row => r.coeffs.headD false) hfind
    let b := p.rhs ^^ listDot p.coeffs.tail a
    have hpa : listDot p.coeffs (b :: a) = p.rhs := by
      rw [dot_cons_eq, hp]
      dsimp only [b]
      cases p.rhs <;> cases listDot p.coeffs.tail a <;> rfl
    refine ⟨b, fun r hr => ?_⟩
    have hr' : clear p r ∈ step F := by
      simpa only [step, hfind, Option.getD_some] using List.mem_map.mpr ⟨r, hr, rfl⟩
    exact (clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm) b a hp hpa).mp (h _ hr')

private theorem lift_step_two_solutions {F : System}
    (hnone : pivotRow F = none) {a : List Bool} (h : Holds (step F) a) :
    Holds F (false :: a) ∧ Holds F (true :: a) := by
  have hz (r : Row) (hr : r ∈ F) : r.coeffs.headD false = false :=
    Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hnone r hr)
  constructor <;> intro r hr <;>
  · have hr' : clear (Option.getD (F.find? fun r => r.coeffs.headD false) ⟨[], false⟩) r ∈
        step F := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hh := h _ hr'
    simp only [clear, hz r hr, Bool.false_eq_true, ↓reduceIte] at hh
    rw [dot_cons_eq, hz r hr]
    simpa using hh

private theorem backSub_foldl_eq_of_holds {n : ℕ} :
    ∀ {F : System}, Width n F →
      ∀ {a : List Bool}, a.length = n → Holds F a →
        (∀ i < n, (pivotRow (step^[i] F)).isSome = true) →
        ((List.range n).map fun i => pivotRow (step^[i] F)).reverse.foldl
          (fun sol o =>
            match o with | some p => backSubStep sol p | none => false :: sol) [] = a := by
  induction n with
  | zero =>
    intro F _ a ha _ _
    simp [List.eq_nil_of_length_eq_zero ha]
  | succ n ih =>
    intro F hF a ha hH hpiv
    cases a with
    | nil => simp at ha
    | cons b a' =>
      have ha' : a'.length = n := by simpa using ha
      have hH' : Holds (step F) a' := holds_step_of_holds hF hH
      have hpiv0 : (pivotRow F).isSome = true := by simpa using hpiv 0 (Nat.succ_pos n)
      cases hp0 : pivotRow F with
      | none => simp [hp0] at hpiv0
      | some p =>
        have hpmem : p ∈ F := List.mem_of_find?_eq_some hp0
        have hphead : p.coeffs.headD false = true :=
          List.find?_some (p := fun r : Row => r.coeffs.headD false) hp0
        have hstep_map :
            (List.range (n + 1)).map (fun i => pivotRow (step^[i] F)) =
              some p :: (List.range n).map (fun i => pivotRow (step^[i] (step F))) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.iterate_zero_apply, hp0, List.cons.injEq, true_and]
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply, Function.iterate_succ_apply]
        rw [hstep_map, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hih := ih (width_step hF) ha' hH' fun i hi => by
          simpa only [Function.iterate_succ_apply] using hpiv (i + 1) (Nat.succ_lt_succ hi)
        rw [hih]
        dsimp only [backSubStep]
        have hpa := hH p hpmem
        rw [dot_cons_eq, hphead, Bool.true_and] at hpa
        congr 1
        rw [← hpa]
        cases b <;> cases listDot p.coeffs.tail a' <;> rfl

private theorem exists_ne_of_pivotRow_none {n : ℕ} :
    ∀ {F : System}, Width n F →
      ∀ {a : List Bool}, a.length = n → Holds F a →
        ∀ i < n, pivotRow (step^[i] F) = none →
          ∃ b : List Bool, b.length = n ∧ Holds F b ∧ b ≠ a := by
  induction n with
  | zero => intro _ _ _ _ _ hi; omega
  | succ n ih =>
    intro F hF a ha hH i hi hnone
    cases a with
    | nil => simp at ha
    | cons x a' =>
      have ha' : a'.length = n := by simpa using ha
      have hH' : Holds (step F) a' := holds_step_of_holds hF hH
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply] at hnone
        have ⟨hf, ht⟩ := lift_step_two_solutions hnone hH'
        cases x
        · exact ⟨true :: a', by simp [ha'], ht, by simp⟩
        · exact ⟨false :: a', by simp [ha'], hf, by simp⟩
      | succ j =>
        simp only [Function.iterate_succ_apply] at hnone
        obtain ⟨b', hb'len, hb'H, hb'ne⟩ :=
          ih (width_step hF) ha' hH' j (Nat.lt_of_succ_lt_succ hi) hnone
        obtain ⟨y, hyH⟩ := lift_step_solution hF hb'H
        refine ⟨y :: b', by simp [hb'len], hyH, ?_⟩
        intro heq
        exact hb'ne (List.cons.inj heq).2

/-- Exact algebraic specification of `solve`: `solve q = some a` if and only if `q` is well-formed
and `a` is the unique solution of length `q.width`. -/
theorem solve_eq_some_iff (q : Input) (a : List Bool) :
    solve q = some a ↔
      Width q.width q.rows ∧ a.length = q.width ∧ Holds q.rows a ∧
        ∀ b, b.length = q.width → Holds q.rows b → b = a := by
  constructor
  · intro h
    unfold solve at h
    split at h
    · rename_i hdec
      obtain ⟨hW, a₀, ha₀len, ha₀H⟩ := (decide_eq_true_iff q).mp hdec
      unfold backSub at h
      split at h
      · rename_i hall
        have hpiv : ∀ i < q.width, (pivotRow (step^[i] q.rows)).isSome = true := by
          intro i hi
          exact List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        have hfold := backSub_foldl_eq_of_holds hW ha₀len ha₀H hpiv
        have haeq : a₀ = a := hfold.symm.trans (Option.some.inj h)
        subst haeq
        refine ⟨hW, ha₀len, ha₀H, fun b hblen hbH => ?_⟩
        exact (backSub_foldl_eq_of_holds hW hblen hbH hpiv).symm.trans hfold
      · simp at h
    · simp at h
  · rintro ⟨hW, halen, hH, huniq⟩
    have hdec : decide q = true := (decide_eq_true_iff q).mpr ⟨hW, a, halen, hH⟩
    have hpiv : ∀ i < q.width, (pivotRow (step^[i] q.rows)).isSome = true := by
      intro i hi
      cases hp : pivotRow (step^[i] q.rows) with
      | none =>
        obtain ⟨b, hblen, hbH, hbne⟩ := exists_ne_of_pivotRow_none hW halen hH i hi hp
        exact absurd (huniq b hblen hbH) hbne
      | some _ => rfl
    have hall : (pivots q).all Option.isSome = true := by
      rw [List.all_eq_true]
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
      exact hpiv i (List.mem_range.mp hi)
    simp only [solve, hdec, ↓reduceIte, backSub, hall, Option.some.injEq]
    exact backSub_foldl_eq_of_holds hW halen hH hpiv

/-! ### Width and encoding-length lemmas -/

/-- Every row in `F` has coefficient length at most `maxRowWidth F`. -/
theorem length_coeffs_le_maxRowWidth {F : System} {e : Row} (he : e ∈ F) :
    e.coeffs.length ≤ maxRowWidth F :=
  le_listMax (f := fun e : Row => e.coeffs.length) he

/-- A width-`n` system has `maxRowWidth F ≤ n`. -/
theorem maxRowWidth_le_of_width {n : ℕ} {F : System} (hW : Width n F) :
    maxRowWidth F ≤ n :=
  listMax_le fun e he => (hW e he).le

private theorem maxRowWidth_step_le (F : System) : maxRowWidth (step F) ≤ maxRowWidth F := by
  refine listMax_le fun e he => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact (length_clear_le _ r).trans (length_coeffs_le_maxRowWidth hr)

private theorem maxRowWidth_iterate_step_le (i : ℕ) (F : System) :
    maxRowWidth (step^[i] F) ≤ maxRowWidth F := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (maxRowWidth_step_le _).trans ih

private theorem length_step (F : System) : (step F).length = F.length := by simp [step]

private theorem length_iterate_step (i : ℕ) (F : System) : (step^[i] F).length = F.length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', length_step, ih]

/-- Exact encoded bit-length of a dense `𝔽₂` row. -/
theorem length_encRow_eq (e : Row) : (encRow e).length = 2 * e.coeffs.length + 2 := by
  rw [encRow_apply, length_encProd, encBits_apply, encBool_apply, List.length_singleton]

/-- Upper bound on the encoded bit-length of any row in `F`. -/
theorem length_encRow_le_of_mem {F : System} {e : Row} (he : e ∈ F) :
    (encRow e).length ≤ 2 * maxRowWidth F + 2 := by
  rw [length_encRow_eq]
  have := length_coeffs_le_maxRowWidth he
  omega

/-- Upper bound on the encoded bit-length of a dense `𝔽₂` linear system `F`. -/
theorem length_encSystem_le (F : System) :
    (encSystem F).length ≤ F.length * (4 * maxRowWidth F + 5) :=
  (length_encList_le_mul encRow (l := F) le_rfl fun _ he => length_encRow_le_of_mem he).trans
    (Nat.mul_le_mul_left _ (by omega))

private theorem length_encSystem_le_five_mul (F : System) {W : ℕ} (hW : maxRowWidth F ≤ W) :
    (encSystem F).length ≤ 5 * ((F.length + 1) * (W + 1)) := by
  have hs := length_encSystem_le F
  have h1 : 4 * maxRowWidth F + 5 ≤ 5 * (W + 1) := by omega
  calc (encSystem F).length ≤ F.length * (4 * maxRowWidth F + 5) := hs
    _ ≤ F.length * (5 * (W + 1)) := Nat.mul_le_mul_left _ h1
    _ = 5 * (F.length * (W + 1)) := by ring
    _ ≤ 5 * ((F.length + 1) * (W + 1)) :=
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem length_encInput_eq (q : Input) :
    (encInput q).length = 2 * q.width + 1 + (encSystem q.rows).length := by
  rw [encInput_apply, length_encProd, encUnary_apply, List.length_replicate]

/-! ### Linear-time `ZipTransducer` primitives -/

private def xorZipT : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some a, some b) => ((), [a ^^ b])
    | _ => ((), [])
  final _ := []
  length_step_le _ p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem xorZipT_run (u v : List Bool) :
    xorZipT.run () u v = List.zipWith Bool.xor u v := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv => rw [ZipTransducer.run_nil_cons]; simpa [xorZipT] using ihv
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [xorZipT, List.zipWith_nil_right] using ih []
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      simpa [xorZipT] using ih v

private theorem computableInO_zipWithXor :
    ComputableInOWithOutput (fun p : List Bool × List Bool => List.zipWith Bool.xor p.1 p.2)
      (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (xorZipT.computableInDegree fun p => by
    simp only [encBits_apply]
    exact (xorZipT_run p.1 p.2).symm).inO_one

private def dotZipT : ZipTransducer Bool where
  q₀ := false
  step acc
    | (some a, some b) => (acc ^^ (a && b), [])
    | _ => (acc, [])
  final acc := [acc]
  length_step_le _ p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem dotZipT_run_nil_left (acc : Bool) (v : List Bool) :
    dotZipT.run acc [] v = [acc] := by
  induction v with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ v ih => rw [ZipTransducer.run_nil_cons]; simpa [dotZipT] using ih

private theorem dotZipT_run_nil_right (acc : Bool) (u : List Bool) :
    dotZipT.run acc u [] = [acc] := by
  induction u with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ u ih => rw [ZipTransducer.run_cons_nil]; simpa [dotZipT] using ih

private theorem dotZipT_run (acc : Bool) (u v : List Bool) :
    dotZipT.run acc u v = [acc ^^ listDot u v] := by
  induction u generalizing acc v with
  | nil => rw [dotZipT_run_nil_left, listDot_nil_left, Bool.xor_false]
  | cons a u ih =>
    cases v with
    | nil => rw [dotZipT_run_nil_right, listDot_nil_right, Bool.xor_false]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hstep : dotZipT.step acc (some a, some b) = (acc ^^ (a && b), []) := rfl
      rw [hstep, List.nil_append, ih, listDot_cons, Bool.add_eq_xor, Bool.mul_eq_and]
      congr 1
      cases acc <;> cases a <;> cases b <;> cases listDot u v <;> rfl

private theorem computableInO_listDot :
    ComputableInOWithOutput (fun p : List Bool × List Bool => listDot p.1 p.2)
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (dotZipT.computableInDegree fun p => by
    simp only [encBool_apply, encBits_apply]
    simpa [dotZipT] using (dotZipT_run false p.1 p.2).symm).inO_one

private def sameLenZipT : ZipTransducer Bool where
  q₀ := true
  step ok
    | (some _, some _) => (ok, [])
    | (none, none) => (ok, [])
    | _ => (false, [])
  final ok := [ok]
  length_step_le _ p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem sameLenZipT_run_false (u v : List Bool) :
    sameLenZipT.run false u v = [false] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons _ v ihv => rw [ZipTransducer.run_nil_cons]; simpa [sameLenZipT] using ihv
  | cons _ u ihu =>
    cases v with
    | nil => rw [ZipTransducer.run_cons_nil]; simpa [sameLenZipT] using ihu []
    | cons _ v => rw [ZipTransducer.run_cons_cons]; simpa [sameLenZipT] using ihu v

private theorem sameLenZipT_run (u v : List Bool) :
    sameLenZipT.run true u v = [Decidable.decide (u.length = v.length)] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons _ v =>
      rw [ZipTransducer.run_nil_cons]
      simpa [sameLenZipT] using sameLenZipT_run_false [] v
  | cons _ u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [sameLenZipT] using sameLenZipT_run_false u []
    | cons _ v =>
      rw [ZipTransducer.run_cons_cons]
      simpa [sameLenZipT] using ih v

private theorem computableInO_sameLen :
    ComputableInOWithOutput (fun p : List Bool × ℕ => Decidable.decide (p.1.length = p.2))
      (encProd encBits encUnary) encBool
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length) :=
  (sameLenZipT.computableInDegree fun p => by
    simp only [encBool_apply, encBits_apply, encUnary_apply]
    simpa [sameLenZipT, List.length_replicate] using
      (sameLenZipT_run p.1 (List.replicate p.2 true)).symm).inO_one

private def headDZipT : ZipTransducer (Option Bool) where
  q₀ := none
  step
    | some b, _ => (some b, [])
    | none, (some b, _) => (some b, [])
    | none, (none, _) => (none, [])
  final o := [o.getD false]
  length_step_le q p := by cases q <;> rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem headDZipT_run_some (b : Bool) (u : List Bool) :
    headDZipT.run (some b) u [] = [b] := by
  induction u with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ u ih => rw [ZipTransducer.run_cons_nil]; simpa [headDZipT] using ih

private theorem headDZipT_run (u : List Bool) :
    headDZipT.run none u [] = [u.headD false] := by
  cases u with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b u =>
    rw [ZipTransducer.run_cons_nil]
    simpa [headDZipT] using headDZipT_run_some b u

private theorem computableInO_bitsHeadD :
    ComputableInOWithOutput (fun u : List Bool => u.headD false) encBits encBool
      (fun u => u.length) (fun u => u.length) := by
  have hz : ComputableInOWithOutput (fun p : List Bool × Unit => p.1.headD false)
      (encProd encBits encUnit) encBool
      (fun p => (encProd encBits encUnit p).length)
      (fun p => (encProd encBits encUnit p).length) :=
    (headDZipT.computableInDegree fun p => by
      simp only [encBool_apply, encBits_apply, encUnit_apply]
      exact (headDZipT_run p.1).symm).inO_one
  have hpair := ComputableInOWithOutput.id'.prod
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnit) ())
  refine (hz.comp hpair).mono 4 (fun u => ?_) (fun u => ?_) <;>
    · simp only [length_encProd, encBits_apply, encUnit_apply, List.length_nil]
      omega

private theorem computableInO_bitsTail :
    ComputableInOWithOutput (fun u : List Bool => u.tail) encBits encBits
      (fun u => u.length) (fun u => u.length) := by
  have h := ComputableInOWithOutput.bitsDrop' (encIn := encBits)
    (ComputableInOWithOutput.id' (encMid := encBits))
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) 1)
  have heq : (fun u : List Bool => u.drop 1) = List.tail := by
    funext u; cases u <;> rfl
  rw [heq] at h
  exact h.mono 2 (fun u => by simp [encBits_apply]; omega)
    (fun u => by simp [encBits_apply]; omega)

private theorem computableInO_bitsCons :
    ComputableInOWithOutput (fun p : Bool × List Bool => p.1 :: p.2)
      (encProd encBool encBits) encBits
      (fun p => (encProd encBool encBits p).length)
      (fun p => (encProd encBool encBits p).length) :=
  (ComputableInOWithOutput.append (enc₂ := encBits) (encOut := encBits)
    (ComputableInOWithOutput.fst encBool encBits)
    (ComputableInOWithOutput.snd encBool encBits)
    fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)

private theorem streamEmit_const_nil {σ α : Type*} (next : σ × α → σ) (s : σ) (xs : List α) :
    streamEmit next (fun _ => []) s xs = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [streamEmit, ih]

private theorem encList_eq_flatMap {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    encList enc l = l.flatMap (fun a => delimit (enc a)) := by
  induction l with
  | nil => exact encList_nil enc
  | cons a l ih => rw [encList_cons, ih, List.flatMap_cons]

/-! ### Linear-time row operations and single-pass column elimination -/

private theorem computableInO_rowCoeffs :
    ComputableInOWithOutput (fun e : Row => e.coeffs) encRow encBits
      (fun e => (encRow e).length) (fun e => (encRow e).length) :=
  (ComputableInOWithOutput.fst encBits encBool).comp_linear
    (ComputableInOWithOutput.of_eq (f := fun e : Row => (e.coeffs, e.rhs))
      (encIn := encRow) (encMid := encProd encBits encBool) fun _ => rfl)

private theorem computableInO_rowRhs :
    ComputableInOWithOutput (fun e : Row => e.rhs) encRow encBool
      (fun e => (encRow e).length) (fun e => (encRow e).length) :=
  (ComputableInOWithOutput.snd encBits encBool).comp_linear
    (ComputableInOWithOutput.of_eq (f := fun e : Row => (e.coeffs, e.rhs))
      (encIn := encRow) (encMid := encProd encBits encBool) fun _ => rfl)

private theorem computableInO_mkRow :
    ComputableInOWithOutput (fun p : List Bool × Bool => Row.mk p.1 p.2)
      (encProd encBits encBool) encRow
      (fun p => (encProd encBits encBool p).length)
      (fun p => (encProd encBits encBool p).length) :=
  ComputableInOWithOutput.of_eq fun _ => rfl

private theorem computableInO_xorBool :
    ComputableInOWithOutput (fun p : Bool × Bool => p.1 ^^ p.2)
      (encProd encBool encBool) encBool
      (fun p => (encProd encBool encBool p).length)
      (fun p => (encProd encBool encBool p).length) := by
  have h1 := ComputableInOWithOutput.fst encBool encBool
  have h2 := ComputableInOWithOutput.snd encBool encBool
  have hnot2 := ComputableInOWithOutput.not' h2
  have hite := ComputableInOWithOutput.ite h1 hnot2 h2
  have heq : (fun p : Bool × Bool => if p.1 then !p.2 else p.2) = fun p => p.1 ^^ p.2 := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [heq] at hite
  exact hite.mono 4 (fun p => by split <;> omega) (fun p => by split <;> omega)

private theorem scale_le {c K a b d : ℕ} (h : a ≤ K * b) : c * a ≤ (c * K + d) * b :=
  (Nat.mul_le_mul_left c h).trans <| by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right b (by omega)

private theorem mul_three_le {a b c d : ℕ} (h : a * b ≤ d) : a * (c * b) ≤ c * d := by
  rw [← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h

private theorem pairLin {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : ComputableInOWithOutput f encA encB (fun a => (encA a).length) (fun a => (encA a).length))
    (hg : ComputableInOWithOutput g encA encC
      (fun a => (encA a).length) (fun a => (encA a).length)) :
    ComputableInOWithOutput (fun a => (f a, g a)) encA (encProd encB encC)
      (fun a => (encA a).length) (fun a => (encA a).length) := by
  have hp := hf.prod hg
  exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_clear :
    ComputableInOWithOutput (fun p : Row × Row => clear p.1 p.2)
      (encProd encRow encRow) encRow
      (fun p => (encProd encRow encRow p).length)
      (fun p => (encProd encRow encRow p).length) := by
  have hp1 := ComputableInOWithOutput.fst encRow encRow
  have hp2 := ComputableInOWithOutput.snd encRow encRow
  have hc1 := computableInO_rowCoeffs.comp_linear hp1
  have hc2 := computableInO_rowCoeffs.comp_linear hp2
  have hr1 := computableInO_rowRhs.comp_linear hp1
  have hr2 := computableInO_rowRhs.comp_linear hp2
  have hcond := computableInO_bitsHeadD.comp_linear hc2
  have ht1 := computableInO_bitsTail.comp_linear hc1
  have ht2 := computableInO_bitsTail.comp_linear hc2
  have hxorC := computableInO_zipWithXor.comp_linear (pairLin ht2 ht1)
  have hxorR := computableInO_xorBool.comp_linear (pairLin hr2 hr1)
  have hthen := computableInO_mkRow.comp_linear (pairLin hxorC hxorR)
  have helse := computableInO_mkRow.comp_linear (pairLin ht2 hr2)
  exact (ComputableInOWithOutput.ite hcond hthen helse).mono 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)

/-! ### Reusable streaming-fold and iteration complexity combinators -/

private theorem streamFoldList_inO {α σ : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {init : σ} {next : σ × α → σ} {g : List α → σ} {W : List α → ℕ} {cA cS : ℕ}
    (hnext : ComputableInOWithOutput next (encProd encS encA) encS
      (fun p => (encProd encS encA p).length) (fun p => (encProd encS encA p).length))
    (hg : ∀ xs, g xs = streamState init next xs xs.length)
    (hA : ∀ xs (j : ℕ) (hj : j < xs.length), (encA xs[j]).length ≤ cA * (W xs + 1))
    (hS : ∀ xs (j : ℕ), j ≤ xs.length →
      (encS (streamState init next xs j)).length ≤ cS * (W xs + 1)) :
    ComputableInOWithOutput g (encList encA) encS
      (fun xs => (xs.length + 1) * (W xs + 1)) (fun xs => W xs + 1) := by
  obtain ⟨cN, hN, -⟩ := hnext
  obtain ⟨cI, hI, -⟩ := ComputableInOWithOutput.constZero (encIn := encList encA) (encMid := encS)
    init
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd encS encA) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.id' (encMid := encS)
  let B := 2 * cS + cA + 2
  have hPair : ∀ xs (j : ℕ) (hj : j < xs.length),
      (encProd encS encA (streamState init next xs j, xs[j])).length ≤ B * (W xs + 1) := by
    intro xs j hj
    have hs := hS xs j hj.le
    have ha := hA xs j hj
    rw [length_encProd]
    dsimp only [B]
    nlinarith
  let R := (cN + cE) * (B + 1) + 4 * cS + 2 * cA + 6
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_sum
    (g := g) (encIn := encList encA) (encOut := encS)
    (encA := encA) (encS := encS) (encE := encUnit) (encF := encS)
    frameValueReader (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    id (fun xs => encList_eq_flatMap encA xs)
    hI hN hE hF
    (fun xs => by simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, id_eq, hg])
    (roundCost := fun xs _ => R * (W xs + 1))
    (sMax := fun xs => R * (W xs + 1))
    (lMax := fun xs => (cS + cA + 1) * (W xs + 1))
    (fun xs j hj => by
      simp only [id_eq] at hj ⊢
      have hp := hPair xs j hj
      have hs0 := hS xs j hj.le
      have hs1 := hS xs (j + 1) hj
      have ha := hA xs j hj
      have h1 : (cN + cE) * ((encProd encS encA (streamState init next xs j, xs[j])).length + 1) ≤
          (cN + cE) * ((B + 1) * (W xs + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      dsimp only [R]
      nlinarith)
    (fun xs j hj => by
      simp only [id_eq] at hj ⊢
      have hp := hPair xs j hj
      have h1 : (cN + cE) * ((encProd encS encA (streamState init next xs j, xs[j])).length + 1) ≤
          (cN + cE) * ((B + 1) * (W xs + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      dsimp only [R]
      nlinarith)
    (fun xs j hj => by
      simp only [id_eq] at hj ⊢
      exact (hS xs j hj).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun xs j hj => by
      simp only [id_eq] at hj ⊢
      exact (hA xs j hj).trans (Nat.mul_le_mul_right _ (by omega)))
  let K := cI * (2 * cA + 2) + cF * (cS + 1) + R + 3 * cA + cS + 4
  refine ComputableInOWithOutput.of_bounds hc (c * K + (cS + 2)) ?_ ?_ ?_
  · intro xs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, id_eq]
    have hL : (encList encA xs).length ≤ (2 * cA + 1) * ((xs.length + 1) * (W xs + 1)) := by
      have hm := length_encList_le_mul encA (l := xs) le_rfl fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        exact hA xs j hj
      calc (encList encA xs).length ≤ xs.length * (2 * (cA * (W xs + 1)) + 1) := hm
        _ ≤ xs.length * ((2 * cA + 1) * (W xs + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (2 * cA + 1) * (xs.length * (W xs + 1)) := by ring
        _ ≤ (2 * cA + 1) * ((xs.length + 1) * (W xs + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    set M := (xs.length + 1) * (W xs + 1)
    have hW1 : W xs + 1 ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hM1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hfin := hS xs xs.length le_rfl
    have hI' : cI * ((encList encA xs).length + 1) ≤ cI * ((2 * cA + 2) * (M + 1)) :=
      Nat.mul_le_mul_left cI (by nlinarith)
    have hF' : cF * ((encS (streamState init next xs xs.length)).length + 1) ≤
        cF * ((cS + 1) * (M + 1)) := Nat.mul_le_mul_left cF (by nlinarith)
    have hR' : xs.length * (R * (W xs + 1)) ≤ R * (M + 1) := by
      have h1 : xs.length * (W xs + 1) ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ _)
      calc xs.length * (R * (W xs + 1)) = R * (xs.length * (W xs + 1)) := by ring
        _ ≤ R * (M + 1) := Nat.mul_le_mul_left R (h1.trans (Nat.le_succ _))
    have hK : K * (M + 1) = cI * ((2 * cA + 2) * (M + 1)) + cF * ((cS + 1) * (M + 1)) +
        R * (M + 1) + (3 * cA + cS + 4) * (M + 1) := by
      dsimp only [K]
      ring
    exact scale_le (K := K) (by nlinarith)
  · intro xs
    simp only [id_eq]
    have hfin := hS xs xs.length le_rfl
    have hI' : cI * (0 + 1) ≤ cI * ((2 * cA + 2) * (W xs + 1 + 1)) :=
      Nat.mul_le_mul_left cI (by nlinarith)
    have hF' : cF * ((encS (streamState init next xs xs.length)).length + 1) ≤
        cF * ((cS + 1) * (W xs + 1 + 1)) := Nat.mul_le_mul_left cF (by nlinarith)
    have hK : K * (W xs + 1 + 1) = cI * ((2 * cA + 2) * (W xs + 1 + 1)) +
        cF * ((cS + 1) * (W xs + 1 + 1)) + R * (W xs + 1 + 1) +
        (3 * cA + cS + 4) * (W xs + 1 + 1) := by
      dsimp only [K]
      ring
    exact scale_le (K := K) (by nlinarith)
  · intro xs
    have hfin := hS xs xs.length le_rfl
    rw [hg xs]
    calc (encS (streamState init next xs xs.length)).length ≤ cS * (W xs + 1) := hfin
      _ ≤ (c * K + (cS + 2)) * (W xs + 1 + 1) :=
          Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem streamFoldPair_inO {α σ ε β γ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} {encE : ε ↪ List Bool} {encF : γ ↪ List Bool} {encOut : β ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → γ} {g : σ × List α → β}
    {W S_out : σ × List α → ℕ} {cA cS cOut : ℕ}
    (hnext : ComputableInOWithOutput next (encProd encS encA) encS
      (fun p => (encProd encS encA p).length) (fun p => (encProd encS encA p).length))
    (hemit : ComputableInOWithOutput emit (encProd encS encA) encE
      (fun p => (encProd encS encA p).length) (fun p => (encProd encS encA p).length))
    (hfin : ComputableInOWithOutput finish encS encF
      (fun s => (encS s).length) (fun s => (encS s).length))
    (hg : ∀ p, encOut (g p) = streamEmit next (fun q => encE (emit q)) p.1 p.2 ++
      encF (finish (streamState p.1 next p.2 p.2.length)))
    (hA : ∀ p (j : ℕ) (hj : j < p.2.length), (encA p.2[j]).length ≤ cA * (W p + 1))
    (hS : ∀ p (j : ℕ), j ≤ p.2.length →
      (encS (streamState p.1 next p.2 j)).length ≤ cS * (W p + 1))
    (hW_le_S : ∀ p, W p + 1 ≤ S_out p)
    (hOut : ∀ p, (encOut (g p)).length ≤ cOut * (S_out p + 1)) :
    ComputableInOWithOutput g (encProd encS (encList encA)) encOut
      (fun p => (p.2.length + 1) * (W p + 1)) S_out := by
  obtain ⟨cN, hN, -⟩ := hnext
  obtain ⟨cE, hE, -⟩ := hemit
  obtain ⟨cF, hF, -⟩ := hfin
  let B := 2 * cS + cA + 2
  have hPair : ∀ p (j : ℕ) (hj : j < p.2.length),
      (encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length ≤ B * (W p + 1) := by
    intro p j hj
    have hs := hS p j hj.le
    have ha := hA p j hj
    rw [length_encProd]
    dsimp only [B]
    nlinarith
  let R := (cN + cE) * (B + 1) + 4 * cS + 2 * cA + 6
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encProd encS (encList encA)) (encOut := encOut)
    (encA := encA) (encS := encS) (encE := encE) (encF := encF)
    frameValueReader (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun p => by rw [encProd_apply, encList_eq_flatMap])
    hN hE hF hg
    (roundCost := fun p _ => R * (W p + 1))
    (sMax := fun p => R * (W p + 1))
    (lMax := fun p => (cS + cA + 1) * (W p + 1))
    (fun p j hj => by
      have hp := hPair p j hj
      have hs0 := hS p j hj.le
      have hs1 := hS p (j + 1) hj
      have ha := hA p j hj
      have h1 : (cN + cE) * ((encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length + 1) ≤
          (cN + cE) * ((B + 1) * (W p + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      dsimp only [R]
      nlinarith)
    (fun p j hj => by
      have hp := hPair p j hj
      have h1 : (cN + cE) * ((encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length + 1) ≤
          (cN + cE) * ((B + 1) * (W p + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      dsimp only [R]
      nlinarith)
    (fun p j hj => (hS p j hj).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun p j hj => (hA p j hj).trans (Nat.mul_le_mul_right _ (by omega)))
  let K := cF * (cS + 1) + R + 3 * cS + 3 * cA + 5
  refine ComputableInOWithOutput.of_bounds hc (c * K + (cOut + 2)) ?_ ?_ ?_
  · intro p
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    set M := (p.2.length + 1) * (W p + 1)
    have hW1 : W p + 1 ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hM1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hL : (encList encA p.2).length ≤ (2 * cA + 1) * M := by
      have hm := length_encList_le_mul encA (l := p.2) le_rfl fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        exact hA p j hj
      calc (encList encA p.2).length ≤ p.2.length * (2 * (cA * (W p + 1)) + 1) := hm
        _ ≤ p.2.length * ((2 * cA + 1) * (W p + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (2 * cA + 1) * (p.2.length * (W p + 1)) := by ring
        _ ≤ (2 * cA + 1) * M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hS0 : (encS p.1).length ≤ cS * (W p + 1) := by
      simpa [streamState] using hS p 0 (Nat.zero_le _)
    have hIn : (encProd encS (encList encA) p).length ≤ (2 * cS + 2 * cA + 2) * M := by
      rw [length_encProd]
      nlinarith
    have hfinS := hS p p.2.length le_rfl
    have hF' : cF * ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ≤
        cF * ((cS + 1) * (M + 1)) := Nat.mul_le_mul_left cF (by nlinarith)
    have hR' : p.2.length * (R * (W p + 1)) ≤ R * (M + 1) := by
      have h1 : p.2.length * (W p + 1) ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ _)
      calc p.2.length * (R * (W p + 1)) = R * (p.2.length * (W p + 1)) := by ring
        _ ≤ R * (M + 1) := Nat.mul_le_mul_left R (h1.trans (Nat.le_succ _))
    have hK : K * (M + 1) = cF * ((cS + 1) * (M + 1)) + R * (M + 1) +
        (3 * cS + 3 * cA + 5) * (M + 1) := by
      dsimp only [K]
      ring
    exact scale_le (K := K) (by nlinarith)
  · intro p
    have hWS := hW_le_S p
    have hfinS := hS p p.2.length le_rfl
    have hF' : cF * ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ≤
        cF * ((cS + 1) * (S_out p + 1)) := Nat.mul_le_mul_left cF (by nlinarith)
    have hR' : R * (W p + 1) ≤ R * (S_out p + 1) :=
      Nat.mul_le_mul_left R (hWS.trans (Nat.le_succ _))
    have hK : K * (S_out p + 1) = cF * ((cS + 1) * (S_out p + 1)) + R * (S_out p + 1) +
        (3 * cS + 3 * cA + 5) * (S_out p + 1) := by
      dsimp only [K]
      ring
    exact scale_le (K := K) (by nlinarith)
  · intro p
    exact (hOut p).trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInO_pivotRow :
    ComputableInOWithOutput pivotRow encSystem (encSilentOption encRow)
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => maxRowWidth F + 1) := by
  let next : Option Row × Row → Option Row :=
    fun p => if p.1.isSome then p.1 else if p.2.coeffs.headD false then some p.2 else none
  have hnextO : ComputableInOWithOutput next
      (encProd (encSilentOption encRow) encRow) (encSilentOption encRow)
      (fun p => (encProd (encSilentOption encRow) encRow p).length)
      (fun p => (encProd (encSilentOption encRow) encRow p).length) := by
    have hp1 := ComputableInOWithOutput.fst (encSilentOption encRow) encRow
    have hp2 := ComputableInOWithOutput.snd (encSilentOption encRow) encRow
    have hisSome := ComputableInOWithOutput.optionIsSome hp1
    have hhead := computableInO_bitsHeadD.comp_linear (computableInO_rowCoeffs.comp_linear hp2)
    have hsome2 := (ComputableInOWithOutput.some' (enc := encRow)).comp_linear hp2
    have hnone := ComputableInOWithOutput.constZero
      (encIn := encProd (encSilentOption encRow) encRow)
      (encMid := encSilentOption encRow) (none : Option Row)
    have hinner := ComputableInOWithOutput.ite hhead hsome2 hnone
    exact (ComputableInOWithOutput.ite hisSome hp1 hinner).mono 6
      (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hst : ∀ (F : System) (j : ℕ),
      streamState (none : Option Row) next F j =
        (F.take j).find? fun e => e.coeffs.headD false := by
    intro F j
    have hfold : ∀ (G : System) (acc : Option Row),
        G.foldl (fun s a => next (s, a)) acc =
          match acc with
          | some p => some p
          | none => G.find? fun e => e.coeffs.headD false := by
      intro G
      induction G with
      | nil =>
        intro acc
        cases acc <;> rfl
      | cons e G ih =>
        intro acc
        cases acc with
        | some p =>
          rw [List.foldl_cons]
          exact ih (some p)
        | none =>
          rw [List.foldl_cons, List.find?_cons]
          cases he : e.coeffs.headD false
          · have hstep : next (none, e) = none := by
              simp only [next, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, he]
            rw [hstep]
            exact ih none
          · have hstep : next (none, e) = some e := by
              simp only [next, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, he, ↓reduceIte]
            rw [hstep]
            exact ih (some e)
    exact hfold (F.take j) none
  refine streamFoldList_inO (cA := 2) (cS := 3) hnextO
    (fun F => by rw [hst, List.take_length]; rfl)
    (fun F j hj => by
      have h := length_encRow_le_of_mem (List.getElem_mem hj)
      omega)
    (fun F j _ => by
      rw [hst]
      cases hf : (F.take j).find? fun e => e.coeffs.headD false with
      | none => simp
      | some p =>
        have hlen := length_encRow_le_of_mem (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
        simp only [encSilentOption_some, List.length_cons]
        omega)

private theorem computableInO_mapClear :
    ComputableInOWithOutput (fun p : Row × System => p.2.map (clear p.1))
      (encProd encRow encSystem) encSystem
      (fun p => (p.2.length + 1) * (p.1.coeffs.length + maxRowWidth p.2 + 1))
      (fun p => (p.2.length + 1) * (p.1.coeffs.length + maxRowWidth p.2 + 1)) := by
  have hemitO : ComputableInOWithOutput (fun q : Row × Row => [clear q.1 q.2])
      (encProd encRow encRow) encSystem
      (fun q => (encProd encRow encRow q).length)
      (fun q => (encProd encRow encRow q).length) := by
    have hnil := ComputableInOWithOutput.constZero (encIn := encProd encRow encRow)
      (encMid := encSystem) ([] : System)
    have hpair : ComputableInOWithOutput (fun q : Row × Row => (clear q.1 q.2, ([] : System)))
        (encProd encRow encRow) (encProd encRow encSystem)
        (fun q => (encProd encRow encRow q).length)
        (fun q => (encProd encRow encRow q).length) :=
      (computableInO_clear.prod hnil).mono 2 (fun _ => by omega) (fun _ => by omega)
    exact ((ComputableInOWithOutput.cons' (enc := encRow)).comp_linear hpair).of_enc_eq fun _ => rfl
  have hfinUnit : ComputableInOWithOutput (fun _ : Row => ()) encRow encUnit
      (fun s => (encRow s).length) (fun s => (encRow s).length) :=
    (ComputableInOWithOutput.constZero (encIn := encRow) (encMid := encUnit) ()).mono 1
      (fun _ => by omega) (fun _ => Nat.zero_le _)
  refine streamFoldPair_inO (cA := 2) (cS := 2) (cOut := 5)
    (ComputableInOWithOutput.fst encRow encRow) hemitO hfinUnit
    (fun p => by
      simp only [encUnit_apply, List.append_nil]
      rcases p with ⟨r, F⟩
      induction F with
      | nil => exact encList_nil encRow
      | cons e F ih =>
        rw [List.map_cons, encSystem, encList_cons, streamEmit, ih]
        simp only [encSystem, encList_cons, encList_nil, List.append_nil])
    (fun p j hj => by
      have h := length_encRow_le_of_mem (List.getElem_mem hj)
      omega)
    (fun p j _ => by
      have hst : ∀ G : System, G.foldl (fun s _ => s) p.1 = p.1 := by
        intro G
        induction G with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [streamState, hst, length_encRow_eq]
      omega)
    (fun p => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (fun p => by
      have hW : maxRowWidth (p.2.map (clear p.1)) ≤ p.1.coeffs.length + maxRowWidth p.2 := by
        refine listMax_le fun e he => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact ((length_clear_le _ r).trans (length_coeffs_le_maxRowWidth hr)).trans (by omega)
      have hmap := length_encSystem_le_five_mul (p.2.map (clear p.1)) hW
      rw [List.length_map] at hmap
      exact hmap.trans (Nat.mul_le_mul_left 5 (Nat.le_succ _)))

private theorem computableInO_step :
    ComputableInOWithOutput step encSystem encSystem
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) := by
  have hpiv := ComputableInOWithOutput.optionGetD ⟨[], false⟩ computableInO_pivotRow
  have hpair := hpiv.prod (ComputableInOWithOutput.id' (encMid := encSystem))
  have hp_le (F : System) : ((pivotRow F).getD ⟨[], false⟩).coeffs.length ≤ maxRowWidth F := by
    cases hf : pivotRow F with
    | none => simp
    | some p => exact length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hf)
  have h2 (F : System) :
      (F.length + 1) * (((pivotRow F).getD ⟨[], false⟩).coeffs.length + maxRowWidth F + 1) ≤
        2 * ((F.length + 1) * (maxRowWidth F + 1)) := by
    have hp := hp_le F
    calc _ ≤ (F.length + 1) * (2 * (maxRowWidth F + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((F.length + 1) * (maxRowWidth F + 1)) := by ring
  refine (computableInO_mapClear.comp hpair).mono 12 (fun F => ?_) (fun F => ?_)
  · have hsys := length_encSystem_le_five_mul F le_rfl
    have h2F := h2 F
    dsimp only at h2F ⊢
    omega
  · have hsys := length_encSystem_le_five_mul F le_rfl
    have h2F := h2 F
    have hW : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only at h2F ⊢
    omega

/-! ### Multi-round elimination and consistency in `O((n + 1) * (m + 1) * (w + 1))` -/

private theorem computableInO_allNotRhs :
    ComputableInOWithOutput (fun F : System => F.all fun e => !e.rhs) encSystem encBool
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) (fun F => maxRowWidth F + 1) := by
  have hnextO : ComputableInOWithOutput (fun p : Bool × Row => p.1 && !p.2.rhs)
      (encProd encBool encRow) encBool
      (fun p => (encProd encBool encRow p).length)
      (fun p => (encProd encBool encRow p).length) := by
    have h1 := ComputableInOWithOutput.fst encBool encRow
    have h2 := computableInO_rowRhs.comp_linear (ComputableInOWithOutput.snd encBool encRow)
    exact (ComputableInOWithOutput.and' h1 (ComputableInOWithOutput.not' h2)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hfold : ∀ (G : System) (b : Bool),
      G.foldl (fun s a => s && !a.rhs) b = (b && G.all fun e => !e.rhs) := by
    intro G
    induction G with
    | nil =>
      intro b
      simp
    | cons e G ih =>
      intro b
      simp [ih, Bool.and_assoc]
  refine streamFoldList_inO (init := true) (cA := 2) (cS := 1) hnextO
    (fun F => by simp [streamState, hfold])
    (fun F j hj => by
      have h := length_encRow_le_of_mem (List.getElem_mem hj)
      omega)
    (fun _ _ _ => by simp [encBool_apply])

private theorem computableInO_swapInput :
    ComputableInOWithOutput (fun q : Input => (q.rows, q.width))
      encInput (encProd encSystem encUnary)
      (fun q => (encInput q).length) (fun q => (encInput q).length) := by
  have hpair : ComputableInOWithOutput (fun q : Input => (q.width, q.rows))
      encInput (encProd encUnary encSystem)
      (fun q => (encInput q).length) (fun q => (encInput q).length) :=
    ComputableInOWithOutput.of_eq fun _ => rfl
  have h1 := (ComputableInOWithOutput.snd encUnary encSystem).comp_linear hpair
  have h2 := (ComputableInOWithOutput.fst encUnary encSystem).comp_linear hpair
  exact (h1.prod h2).mono 2 (fun _ => by omega) (fun _ => by omega)

private theorem iterateStep_inO {β : Type} {encOut : β ↪ List Bool}
    {emit finish : System → List Bool} {g : Input → β} {S_out : Input → ℕ} {cOut : ℕ}
    (hemit : ComputableInOWithOutput emit encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)))
    (hfin : ComputableInOWithOutput finish encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)))
    (hEq : ∀ q : Input,
      encOut (g q) = ((List.range q.width).map fun i => emit (step^[i] q.rows)).flatten ++
        finish (step^[q.width] q.rows))
    (hS_ge : ∀ q : Input, (q.rows.length + 1) * (maxRowWidth q.rows + 1) + q.width ≤ S_out q)
    (hOut : ∀ q : Input, (encOut (g q)).length ≤ cOut * (S_out q + 1)) :
    ComputableInOWithOutput g encInput encOut
      (fun q => (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)))
      S_out := by
  obtain ⟨cN, hN, -⟩ := computableInO_step
  obtain ⟨cE, hE, -⟩ := hemit
  obtain ⟨cF, hF, -⟩ := hfin
  have hbound (F : System) (j : ℕ) :
      ((step^[j] F).length + 1) * (maxRowWidth (step^[j] F) + 1) ≤
        (F.length + 1) * (maxRowWidth F + 1) ∧
      (encSystem (step^[j] F)).length ≤ 5 * ((F.length + 1) * (maxRowWidth F + 1)) := by
    have hL := length_iterate_step j F
    have hW := maxRowWidth_iterate_step_le j F
    refine ⟨by rw [hL]; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
    simpa only [hL] using length_encSystem_le_five_mul (step^[j] F) hW
  let R := 2 * cN + 2 * cE + 15
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (enc := encSystem) (f := step) (emit := emit) (finish := finish) hN hE hF
    (R := fun x _ => R * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (Q := fun x => R * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (B := fun x => 5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (fun x i _ => by
      have hb1 := hbound x.1 i
      have hb2 := hbound x.1 (i + 1)
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      dsimp only [R]
      nlinarith)
    (fun x i _ => by
      have hb1 := hbound x.1 i
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      dsimp only [R]
      nlinarith)
    (fun x i _ => (hbound x.1 i).2)
  have hiterO : ComputableInOWithOutput (fun x : System × ℕ => g ⟨x.2, x.1⟩)
      (encProd encSystem encUnary) encOut
      (fun x => (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
      (fun x => S_out ⟨x.2, x.1⟩) := by
    obtain ⟨k, Q, hQ, tm, htm⟩ := hc
    let K := 2 * cF + R + 15
    refine ComputableInOWithOutput.of_bounds
      (⟨k, Q, hQ, tm, fun x => by
          have hx : encOut (g ⟨x.2, x.1⟩) =
              ((List.range x.2).map fun i => emit (step^[i] x.1)).flatten ++
                finish (step^[x.2] x.1) := hEq ⟨x.2, x.1⟩
          have h := htm x
          dsimp only at h ⊢
          rw [encBits_apply, ← hx] at h
          exact h⟩ :
        ComputableInTimeAndSpace (fun x : System × ℕ => g ⟨x.2, x.1⟩)
          (encProd encSystem encUnary) encOut _ _)
      (c * K + (cOut + 2)) ?_ ?_ ?_
    · intro x
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hfinB := hbound x.1 x.2
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hM : (x.1.length + 1) * (maxRowWidth x.1 + 1) ≤
          (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hmul := mul_three_le (c := R)
        (Nat.mul_le_mul_right ((x.1.length + 1) * (maxRowWidth x.1 + 1)) (Nat.le_succ x.2))
      refine scale_le (K := K) ?_
      dsimp only [K]
      nlinarith
    · intro x
      have hfinB := hbound x.1 x.2
      have hS := hS_ge ⟨x.2, x.1⟩
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      refine scale_le (K := K) ?_
      dsimp only [K]
      nlinarith
    · intro x
      exact (hOut ⟨x.2, x.1⟩).trans (Nat.mul_le_mul_right _ (by omega))
  refine (hiterO.comp computableInO_swapInput).mono 10 (fun q => ?_) (fun q => ?_)
  · rcases q with ⟨w, F⟩
    have hsys := length_encSystem_le_five_mul F le_rfl
    have hlen := length_encInput_eq ⟨w, F⟩
    have hpos : 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hq : w ≤ (w + 1) * ((F.length + 1) * (maxRowWidth F + 1)) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)
    have hM : (F.length + 1) * (maxRowWidth F + 1) ≤
        (w + 1) * ((F.length + 1) * (maxRowWidth F + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only at hlen ⊢
    nlinarith
  · rcases q with ⟨w, F⟩
    have hsys := length_encSystem_le_five_mul F le_rfl
    have hlen := length_encInput_eq ⟨w, F⟩
    have hS := hS_ge ⟨w, F⟩
    dsimp only at hlen hS ⊢
    omega

private theorem computableInO_pivots :
    ComputableInOWithOutput pivots encInput (encList (encSilentOption encRow))
      (fun q => (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)))
      (fun q => (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  have hemitO : ComputableInOWithOutput
      (fun F : System => delimit (encSilentOption encRow (pivotRow F))) encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) := by
    have h0 := ComputableInOWithOutput.delimit'
      ((ComputableInOWithOutput.of_eq (f := fun o : Option Row => encSilentOption encRow o)
        (encIn := encSilentOption encRow) (encMid := encBits) fun _ => rfl).comp_linear
        computableInO_pivotRow)
    exact h0.mono 1 (fun _ => by omega) fun F => by
      have h1 : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
  have hfinO : ComputableInOWithOutput (fun _ : System => ([] : List Bool)) encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) :=
    (ComputableInOWithOutput.constZero (encIn := encSystem) (encMid := encBits) []).mono 5
      (fun F => by
        have := length_encSystem_le_five_mul F le_rfl
        omega)
      (fun _ => by omega)
  refine iterateStep_inO (cOut := 7) hemitO hfinO
    (fun q => by
      rw [pivots, encList_eq_flatMap, List.append_nil, List.flatMap_def, List.map_map]
      rfl)
    (fun q => by
      have h1 : (q.rows.length + 1) * (maxRowWidth q.rows + 1) ≤
          (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun q => by
      have hlen : (encList (encSilentOption encRow) (pivots q)).length ≤
          q.width * (2 * (2 * maxRowWidth q.rows + 3) + 1) := by
        refine length_encList_le_mul (encSilentOption encRow) (by simp [pivots]) fun o ho => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
        cases hp : pivotRow (step^[i] q.rows) with
        | none => simp
        | some p =>
          have hpW := (length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hp)).trans
            (maxRowWidth_iterate_step_le i q.rows)
          simp only [encSilentOption_some, List.length_cons, length_encRow_eq]
          omega
      have h7 : 2 * (2 * maxRowWidth q.rows + 3) + 1 ≤ 7 * (maxRowWidth q.rows + 1) := by omega
      have hqw : q.width * (maxRowWidth q.rows + 1) ≤
          (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) :=
        Nat.mul_le_mul_right (maxRowWidth q.rows + 1) (by omega)
      calc (encList (encSilentOption encRow) (pivots q)).length
          ≤ q.width * (7 * (maxRowWidth q.rows + 1)) := hlen.trans (Nat.mul_le_mul_left _ h7)
        _ = 7 * (q.width * (maxRowWidth q.rows + 1)) := by ring
        _ ≤ 7 * ((q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) + q.width + 1) :=
            Nat.mul_le_mul_left 7 (by omega))

private theorem computableInO_consistent :
    ComputableInOWithOutput (fun q : Input => (step^[q.width] q.rows).all fun e => !e.rhs)
      encInput encBool
      (fun q => (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)))
      (fun q => (q.rows.length + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  have hemitO : ComputableInOWithOutput (fun _ : System => ([] : List Bool)) encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) :=
    (ComputableInOWithOutput.constZero (encIn := encSystem) (encMid := encBits) []).mono 5
      (fun F => by
        have := length_encSystem_le_five_mul F le_rfl
        omega)
      (fun _ => by omega)
  have hfinO : ComputableInOWithOutput (fun F : System => encBool (F.all fun e => !e.rhs))
      encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) :=
    ((ComputableInOWithOutput.of_eq (f := encBool) (encIn := encBool) (encMid := encBits)
      fun _ => rfl).comp_linear computableInO_allNotRhs).mono 1 (fun _ => by omega) fun F => by
        have h1 : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
  refine iterateStep_inO (cOut := 1) hemitO hfinO
    (fun q => by rw [List.map_const', List.flatten_replicate_nil, List.nil_append])
    (fun _ => le_rfl)
    (fun _ => by simp [encBool_apply])

private theorem computableInO_widthOk :
    ComputableInOWithOutput
      (fun q : Input => q.rows.all fun e => Decidable.decide (e.coeffs.length = q.width))
      encInput encBool
      (fun q => (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1))
      (fun q => (q.rows.length + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  let next : (ℕ × Bool) × Row → ℕ × Bool :=
    fun p => (p.1.1, p.1.2 && Decidable.decide (p.2.coeffs.length = p.1.1))
  have hnextO : ComputableInOWithOutput next
      (encProd (encProd encUnary encBool) encRow) (encProd encUnary encBool)
      (fun p => (encProd (encProd encUnary encBool) encRow p).length)
      (fun p => (encProd (encProd encUnary encBool) encRow p).length) := by
    have hp1 := ComputableInOWithOutput.fst (encProd encUnary encBool) encRow
    have hp2 := ComputableInOWithOutput.snd (encProd encUnary encBool) encRow
    have hwidth := (ComputableInOWithOutput.fst encUnary encBool).comp_linear hp1
    have hok := (ComputableInOWithOutput.snd encUnary encBool).comp_linear hp1
    have hsame := computableInO_sameLen.comp_linear
      (pairLin (computableInO_rowCoeffs.comp_linear hp2) hwidth)
    have hand : ComputableInOWithOutput
        (fun p : (ℕ × Bool) × Row => p.1.2 && Decidable.decide (p.2.coeffs.length = p.1.1))
        (encProd (encProd encUnary encBool) encRow) encBool
        (fun p => (encProd (encProd encUnary encBool) encRow p).length)
        (fun p => (encProd (encProd encUnary encBool) encRow p).length) :=
      (ComputableInOWithOutput.and' hok hsame).mono 2 (fun _ => by omega) (fun _ => by omega)
    exact pairLin hwidth hand
  have hfold : ∀ (n : ℕ) (G : System) (b : Bool),
      G.foldl (fun s a => next (s, a)) (n, b) =
        (n, b && G.all fun e => Decidable.decide (e.coeffs.length = n)) := by
    intro n G
    induction G with
    | nil =>
      intro b
      simp
    | cons e G ih =>
      intro b
      simp [next, ih, Bool.and_assoc]
  have hst (p : (ℕ × Bool) × System) (j : ℕ) :
      streamState p.1 next p.2 j =
        (p.1.1, p.1.2 && (p.2.take j).all fun e => Decidable.decide (e.coeffs.length = p.1.1)) := by
    rcases p with ⟨⟨n, b⟩, F⟩
    simpa [streamState] using hfold n (F.take j) b
  have hemitUnit : ComputableInOWithOutput (fun _ : (ℕ × Bool) × Row => ())
      (encProd (encProd encUnary encBool) encRow) encUnit
      (fun p => (encProd (encProd encUnary encBool) encRow p).length)
      (fun p => (encProd (encProd encUnary encBool) encRow p).length) :=
    (ComputableInOWithOutput.constZero
      (encIn := encProd (encProd encUnary encBool) encRow) (encMid := encUnit) ()).mono 1
      (fun _ => by omega) (fun _ => Nat.zero_le _)
  have hfoldO : ComputableInOWithOutput
      (fun p : (ℕ × Bool) × System =>
        p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))
      (encProd (encProd encUnary encBool) encSystem) encBool
      (fun p => (p.2.length + 1) * (p.1.1 + maxRowWidth p.2 + 1))
      (fun p => p.1.1 + maxRowWidth p.2 + 1) :=
    streamFoldPair_inO (cA := 2) (cS := 2) (cOut := 1) hnextO hemitUnit
      (ComputableInOWithOutput.snd encUnary encBool)
      (fun p => by
        simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, hst, List.take_length])
      (fun p j hj => by
        have h := length_encRow_le_of_mem (List.getElem_mem hj)
        omega)
      (fun p j _ => by
        rw [hst]
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
        omega)
      (fun _ => le_rfl)
      (fun _ => by simp [encBool_apply])
  have hprep : ComputableInOWithOutput (fun q : Input => ((q.width, true), q.rows))
      encInput (encProd (encProd encUnary encBool) encSystem)
      (fun q => (encInput q).length) (fun q => (encInput q).length) := by
    have hpair : ComputableInOWithOutput (fun q : Input => (q.width, q.rows))
        encInput (encProd encUnary encSystem)
        (fun q => (encInput q).length) (fun q => (encInput q).length) :=
      ComputableInOWithOutput.of_eq fun _ => rfl
    have hw := (ComputableInOWithOutput.fst encUnary encSystem).comp_linear hpair
    have hr := (ComputableInOWithOutput.snd encUnary encSystem).comp_linear hpair
    have ht := ComputableInOWithOutput.constZero (encIn := encInput) (encMid := encBool) true
    exact ((hw.prod ht).prod hr).mono 3 (fun _ => by omega) (fun _ => by omega)
  have hcomp := (hfoldO.comp hprep).of_enc_eq (encC := encBool)
    (g := fun q : Input => q.rows.all fun e => Decidable.decide (e.coeffs.length = q.width))
    fun q => by simp
  refine hcomp.mono 10 (fun q => ?_) (fun q => ?_)
  · have hsys := length_encSystem_le_five_mul q.rows (W := q.width + maxRowWidth q.rows) (by omega)
    have hlen := length_encInput_eq q
    have hW1 : q.width + maxRowWidth q.rows + 1 ≤
        (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    nlinarith
  · have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    have hW : maxRowWidth q.rows + 1 ≤ (q.rows.length + 1) * (maxRowWidth q.rows + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only
    omega

private theorem computableInO_decide_cubic :
    ComputableInOWithOutput decide encInput encBool
      (fun q => (q.width + 1) * (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1))
      (fun q => (q.rows.length + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  have h : ComputableInOWithOutput decide encInput encBool _ _ :=
    ComputableInOWithOutput.and' computableInO_widthOk computableInO_consistent
  refine h.mono 4 (fun q => ?_) (fun q => ?_)
  · have h1 : (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1) ≤
        (q.width + 1) * (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1) := by
      calc _ = 1 * ((q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1)) := by ring
        _ ≤ (q.width + 1) * ((q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1)) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ = _ := by ring
    have h2 : (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)) ≤
        (q.width + 1) * (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  · omega

/-! ### Back-substitution complexity -/

private def optRowWidth (o : Option Row) : ℕ :=
  match o with | some r => r.coeffs.length | none => 0

private def maxOptWidth (ps : List (Option Row)) : ℕ :=
  listMax optRowWidth ps

private theorem length_optRow_le_maxOptWidth {ps : List (Option Row)} {o : Option Row}
    (ho : o ∈ ps) : (encSilentOption encRow o).length ≤ 2 * maxOptWidth ps + 3 := by
  have hval : optRowWidth o ≤ maxOptWidth ps := le_listMax ho
  cases o with
  | none => simp
  | some r =>
    simp only [encSilentOption_some, List.length_cons, length_encRow_eq]
    simp only [optRowWidth] at hval
    omega

private theorem length_encList_optRow_le_seven (ps : List (Option Row)) {W : ℕ}
    (hW : maxOptWidth ps ≤ W) :
    (encList (encSilentOption encRow) ps).length ≤ 7 * ((ps.length + 1) * (W + 1)) := by
  have hlen := length_encList_le_mul (encSilentOption encRow) (l := ps) le_rfl fun _ ho =>
    length_optRow_le_maxOptWidth ho
  have h1 : 2 * (2 * maxOptWidth ps + 3) + 1 ≤ 7 * (W + 1) := by omega
  calc (encList (encSilentOption encRow) ps).length
      ≤ ps.length * (7 * (W + 1)) := hlen.trans (Nat.mul_le_mul_left _ h1)
    _ = 7 * (ps.length * (W + 1)) := by ring
    _ ≤ 7 * ((ps.length + 1) * (W + 1)) :=
        Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem maxOptWidth_reverse (ps : List (Option Row)) :
    maxOptWidth ps.reverse = maxOptWidth ps := by
  apply le_antisymm
  · exact listMax_le fun o ho => le_listMax (List.mem_reverse.mp ho)
  · exact listMax_le fun o ho => le_listMax (List.mem_reverse.mpr ho)

private theorem maxOptWidth_pivots_le (q : Input) :
    maxOptWidth (pivots q) ≤ maxRowWidth q.rows := by
  refine listMax_le fun o ho => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
  cases hp : pivotRow (step^[i] q.rows) with
  | none => exact Nat.zero_le _
  | some r =>
    exact (length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hp)).trans
      (maxRowWidth_iterate_step_le i q.rows)

private theorem computableInO_allIsSome :
    ComputableInOWithOutput (fun ps : List (Option Row) => ps.all Option.isSome)
      (encList (encSilentOption encRow)) encBool
      (fun ps => (ps.length + 1) * (maxOptWidth ps + 1))
      (fun ps => maxOptWidth ps + 1) := by
  have hnextO : ComputableInOWithOutput (fun p : Bool × Option Row => p.1 && p.2.isSome)
      (encProd encBool (encSilentOption encRow)) encBool
      (fun p => (encProd encBool (encSilentOption encRow) p).length)
      (fun p => (encProd encBool (encSilentOption encRow) p).length) := by
    have h1 := ComputableInOWithOutput.fst encBool (encSilentOption encRow)
    have h2 := ComputableInOWithOutput.optionIsSome
      (ComputableInOWithOutput.snd encBool (encSilentOption encRow))
    exact (ComputableInOWithOutput.and' h1 h2).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfold : ∀ (G : List (Option Row)) (b : Bool),
      G.foldl (fun s a => s && a.isSome) b = (b && G.all Option.isSome) := by
    intro G
    induction G with
    | nil =>
      intro b
      simp
    | cons o G ih =>
      intro b
      simp [ih, Bool.and_assoc]
  refine streamFoldList_inO (init := true) (cA := 3) (cS := 1) hnextO
    (fun ps => by simp [streamState, hfold])
    (fun ps j hj => by
      have h := length_optRow_le_maxOptWidth (List.getElem_mem hj)
      omega)
    (fun _ _ _ => by simp [encBool_apply])

private theorem computableInO_reverseOptRow :
    ComputableInOWithOutput (fun ps : List (Option Row) => ps.reverse)
      (encList (encSilentOption encRow)) (encList (encSilentOption encRow))
      (fun ps => (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)))
      (fun ps => (ps.length + 1) * (maxOptWidth ps + 1)) := by
  let encO := encSilentOption encRow
  let revStep : List (Option Row) → Option Row → List (Option Row) := fun acc o => o :: acc
  have hstep : ComputableInOWithOutput (fun p : List (Option Row) × Option Row => revStep p.1 p.2)
      (encProd (encList encO) encO) (encList encO)
      (fun p => (encProd (encList encO) encO p).length)
      (fun p => (encProd (encList encO) encO p).length) :=
    (ComputableInOWithOutput.cons' (enc := encO)).comp_linear
      (pairLin (ComputableInOWithOutput.snd (encList encO) encO)
        (ComputableInOWithOutput.fst (encList encO) encO))
  have hrev_eq : (fun ps : List (Option Row) => ps.foldl revStep []) = List.reverse := by
    funext ps
    have aux : ∀ (G acc : List (Option Row)), G.foldl revStep acc = G.reverse ++ acc := by
      intro G
      induction G with
      | nil =>
        intro acc
        simp
      | cons o G ih =>
        intro acc
        simp [revStep, ih]
    simpa using aux ps []
  have hlen_state (ps : List (Option Row)) (i : ℕ) :
      (encList encO ((ps.take i).foldl revStep [])).length ≤ (encList encO ps).length := by
    rw [congrFun hrev_eq (ps.take i)]
    have hrevLen :
        (encList encO (ps.take i).reverse).length = (encList encO (ps.take i)).length := by
      simp only [encList_eq_flatMap, List.flatMap_def, List.length_flatten, List.map_map]
      exact ((List.reverse_perm _).map _).sum_eq
    rw [hrevLen]
    have hsplit : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
    conv_rhs => rw [hsplit, encList_append, List.length_append]
    exact Nat.le_add_right _ _
  have hfold := ComputableInOWithOutput.foldl
    (encIn := encList encO) (encA := encO) (encB := encList encO) (encL := encList encO)
    (list := id) (init := fun _ => ([] : List (Option Row))) (step := revStep)
    ComputableInOWithOutput.id' (ComputableInOWithOutput.constZero []) hstep
    (R := fun ps => 3 * (encList encO ps).length + 2)
    (Q := fun ps => 3 * (encList encO ps).length + 2)
    (B := fun ps => (encList encO ps).length)
    (fun ps i hi => by
      simp only [id_eq] at hi ⊢
      have hs := hlen_state ps i
      have ha := length_le_encList_of_mem encO (List.getElem_mem hi)
      simp only [length_encProd]
      omega)
    (fun ps i hi => by
      simp only [id_eq] at hi ⊢
      have hs := hlen_state ps i
      have ha := length_le_encList_of_mem encO (List.getElem_mem hi)
      simp only [length_encProd]
      omega)
    (fun ps i _ => by
      simp only [id_eq]
      exact hlen_state ps i)
  rw [show (fun x : List (Option Row) => (id x).foldl revStep []) = List.reverse from hrev_eq]
    at hfold
  refine hfold.mono 60 (fun ps => ?_) (fun ps => ?_)
  · have hL : (encList encO ps).length ≤ 7 * ((ps.length + 1) * (maxOptWidth ps + 1)) :=
      length_encList_optRow_le_seven ps le_rfl
    set A := (ps.length + 1) * (maxOptWidth ps + 1)
    have hA1 : 1 ≤ A := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hA_le : A ≤ (ps.length + 1) * A := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hstepBound : (ps.length + 1) * (3 * (encList encO ps).length + 2 +
        (encList encO ps).length + (encList encO ps).length) ≤ 37 * ((ps.length + 1) * A) := by
      calc _ ≤ (ps.length + 1) * (37 * A) := Nat.mul_le_mul_left _ (by omega)
        _ = 37 * ((ps.length + 1) * A) := by ring
    dsimp only [id_eq]
    omega
  · have hL : (encList encO ps).length ≤ 7 * ((ps.length + 1) * (maxOptWidth ps + 1)) :=
      length_encList_optRow_le_seven ps le_rfl
    have hA1 : 1 ≤ (ps.length + 1) * (maxOptWidth ps + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [id_eq]
    omega

private theorem computableInO_backSubFold :
    ComputableInOWithOutput
      (fun ps : List (Option Row) =>
        ps.foldl
          (fun sol o => match o with | some p => backSubStep sol p | none => false :: sol) [])
      (encList (encSilentOption encRow)) encBits
      (fun ps => (ps.length + 1) * (ps.length + maxOptWidth ps + 1))
      (fun ps => ps.length + maxOptWidth ps + 1) := by
  let encO := encSilentOption encRow
  let next : List Bool × Option Row → List Bool :=
    fun p => match p.2 with | some r => backSubStep p.1 r | none => false :: p.1
  have hnextO : ComputableInOWithOutput next (encProd encBits encO) encBits
      (fun p => (encProd encBits encO p).length)
      (fun p => (encProd encBits encO p).length) := by
    have hp1 := ComputableInOWithOutput.fst encBits encO
    have hp2 := ComputableInOWithOutput.snd encBits encO
    have hrow := ComputableInOWithOutput.optionGetD ⟨[], false⟩ hp2
    have hdot := computableInO_listDot.comp_linear
      (pairLin (computableInO_bitsTail.comp_linear (computableInO_rowCoeffs.comp_linear hrow)) hp1)
    have hbit := computableInO_xorBool.comp_linear
      (pairLin (computableInO_rowRhs.comp_linear hrow) hdot)
    have hthen := computableInO_bitsCons.comp_linear (pairLin hbit hp1)
    have hfalse := ComputableInOWithOutput.constZero (encIn := encProd encBits encO)
      (encMid := encBool) false
    have hfalsePair : ComputableInOWithOutput (fun p : List Bool × Option Row => (false, p.1))
        (encProd encBits encO) (encProd encBool encBits)
        (fun p => (encProd encBits encO p).length)
        (fun p => (encProd encBits encO p).length) :=
      (hfalse.prod hp1).mono 2 (fun _ => by omega) (fun _ => by omega)
    have helse := computableInO_bitsCons.comp_linear hfalsePair
    have hite := (ComputableInOWithOutput.ite (ComputableInOWithOutput.optionIsSome hp2)
      hthen helse).of_enc_eq (g := next) fun p => by rcases p with ⟨sol, _ | r⟩ <;> rfl
    exact hite.mono 8 (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hSlen : ∀ (ps : List (Option Row)) (j : ℕ), j ≤ ps.length →
      (streamState ([] : List Bool) next ps j).length = j := by
    intro ps j hj
    have aux : ∀ (G : List (Option Row)) (acc : List Bool),
        (G.foldl (fun s a => next (s, a)) acc).length = acc.length + G.length := by
      intro G
      induction G with
      | nil =>
        intro acc
        simp
      | cons o G ih =>
        intro acc
        have hn : (next (acc, o)).length = acc.length + 1 := by
          cases o <;> simp [next, backSubStep]
        rw [List.foldl_cons, ih, hn, List.length_cons]
        omega
    rw [streamState, aux, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hj]
  refine streamFoldList_inO (init := ([] : List Bool)) (cA := 3) (cS := 1) hnextO
    (fun ps => by simp [streamState, next])
    (fun ps j hj => by
      have h := length_optRow_le_maxOptWidth (List.getElem_mem hj)
      omega)
    (fun ps j hj => by
      have h := hSlen ps j hj
      simp only [encBits_apply, h]
      omega)

private theorem computableInO_backSub :
    ComputableInOWithOutput backSub
      (encList (encSilentOption encRow)) (encSilentOption encBits)
      (fun ps => (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)))
      (fun ps => (ps.length + 1) * (maxOptWidth ps + 1)) := by
  have hthen : ComputableInOWithOutput
      (fun ps : List (Option Row) =>
        some (ps.reverse.foldl (fun sol o =>
          match o with | some p => backSubStep sol p | none => false :: sol) []))
      (encList (encSilentOption encRow)) (encSilentOption encBits)
      (fun ps => (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)))
      (fun ps => (ps.length + 1) * (maxOptWidth ps + 1)) := by
    have hcomp := computableInO_backSubFold.comp computableInO_reverseOptRow
    refine ((ComputableInOWithOutput.some' (enc := encBits)).comp_linear hcomp).mono 4
      (fun ps => ?_) (fun ps => ?_)
    · simp only [List.length_reverse, maxOptWidth_reverse]
      have h1 : (ps.length + 1) * (ps.length + maxOptWidth ps + 1) ≤
          (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        have : 1 ≤ ps.length + 1 := Nat.succ_pos _
        have : 1 ≤ maxOptWidth ps + 1 := Nat.succ_pos _
        nlinarith
      omega
    · simp only [List.length_reverse, maxOptWidth_reverse]
      have h1 : ps.length + maxOptWidth ps + 1 ≤ (ps.length + 1) * (maxOptWidth ps + 1) := by
        have : 1 ≤ ps.length + 1 := Nat.succ_pos _
        have : 1 ≤ maxOptWidth ps + 1 := Nat.succ_pos _
        nlinarith
      omega
  have helse := ComputableInOWithOutput.constZero
    (encIn := encList (encSilentOption encRow)) (encMid := encSilentOption encBits)
    (none : Option (List Bool))
  refine (ComputableInOWithOutput.ite computableInO_allIsSome hthen helse).mono 12
    (fun ps => ?_) (fun ps => ?_)
  · have hL := length_encList_optRow_le_seven ps le_rfl
    have h1 : (ps.length + 1) * (maxOptWidth ps + 1) ≤
        (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    split_ifs <;> omega
  · have h1 : maxOptWidth ps + 1 ≤ (ps.length + 1) * (maxOptWidth ps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    split_ifs <;> omega

/-- **Native multi-tape Turing complexity of `Dense.solve`.**
Solves any `m × n` binary linear system of maximum row width `w` in time
`O((n + 1) * (m + n + 1) * (n + w + 1))` and workspace
`O((m + n + 1) * (w + 1) + n)`. -/
theorem computableInO_solve :
    ComputableInOWithOutput solve encInput (encSilentOption encBits)
      (fun q => (q.width + 1) * (q.rows.length + q.width + 1) * (q.width + maxRowWidth q.rows + 1))
      (fun q => (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  have hthen := computableInO_backSub.comp computableInO_pivots
  have helse := ComputableInOWithOutput.constZero
    (encIn := encInput) (encMid := encSilentOption encBits) (none : Option (List Bool))
  refine (ComputableInOWithOutput.ite computableInO_decide_cubic hthen helse).mono 12
    (fun q => ?_) (fun q => ?_)
  · have hplen : (pivots q).length = q.width := by simp [pivots]
    have hpW : maxOptWidth (pivots q) ≤ maxRowWidth q.rows := maxOptWidth_pivots_le q
    have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    rw [hplen]
    set n := q.width + 1
    set m := q.rows.length + 1
    set w := maxRowWidth q.rows + 1
    set B := n * (q.rows.length + q.width + 1) * (q.width + maxRowWidth q.rows + 1)
    have h1 : n * m * (q.width + maxRowWidth q.rows + 1) ≤ B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h2 : n * (m * w) ≤ B := by
      dsimp only [B]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left n (Nat.mul_le_mul (by omega) (by omega))
    have h3 : n * (n * (maxOptWidth (pivots q) + 1)) ≤ B := by
      dsimp only [B]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left n (Nat.mul_le_mul (by omega) (by omega))
    have hmW : m * w ≤ B :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h2
    have hqB : q.width ≤ B := by
      have : 1 ≤ (q.rows.length + q.width + 1) * (q.width + maxRowWidth q.rows + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      dsimp only [B]
      rw [Nat.mul_assoc]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ this)
    split_ifs <;> omega
  · have hplen : (pivots q).length = q.width := by simp [pivots]
    have hpW : maxOptWidth (pivots q) ≤ maxRowWidth q.rows := maxOptWidth_pivots_le q
    rw [hplen]
    have h1 : (q.rows.length + 1) * (maxRowWidth q.rows + 1) ≤
        (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (q.width + 1) * (maxOptWidth (pivots q) + 1) ≤
        (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    split_ifs <;> omega

/-- On any well-formed `m × n` system (`Width n q.rows`), the time bound of `computableInO_solve`
is at most `2 * (m + n + 1) * (n + 1) ^ 2`. -/
theorem solve_time_le_of_width {q : Input} (hW : Width q.width q.rows) :
    (q.width + 1) * (q.rows.length + q.width + 1) * (q.width + maxRowWidth q.rows + 1) ≤
      2 * (q.rows.length + q.width + 1) * (q.width + 1) ^ 2 := by
  have hm := maxRowWidth_le_of_width hW
  have h1 : q.width + maxRowWidth q.rows + 1 ≤ 2 * (q.width + 1) := by omega
  calc (q.width + 1) * (q.rows.length + q.width + 1) * (q.width + maxRowWidth q.rows + 1)
      ≤ (q.width + 1) * (q.rows.length + q.width + 1) * (2 * (q.width + 1)) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 * (q.rows.length + q.width + 1) * (q.width + 1) ^ 2 := by ring

end Cslib.Complexity.XORSAT.Dense
