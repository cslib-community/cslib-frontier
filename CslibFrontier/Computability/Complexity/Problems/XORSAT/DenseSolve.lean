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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Tactic.EncLen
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
  F.foldl (fun acc e => max acc e.coeffs.length) 0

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

private theorem maxRowWidth_foldl_ge (F : System) (init : ℕ) :
    init ≤ F.foldl (fun acc e => max acc e.coeffs.length) init := by
  induction F generalizing init with
  | nil => exact le_rfl
  | cons e F ih => exact (le_max_left init e.coeffs.length).trans (ih _)

private theorem maxRowWidth_foldl_le (F : System) {init B : ℕ} (hi : init ≤ B)
    (hF : ∀ e ∈ F, e.coeffs.length ≤ B) :
    F.foldl (fun acc e => max acc e.coeffs.length) init ≤ B := by
  induction F generalizing init with
  | nil => exact hi
  | cons e F ih =>
    exact ih (max_le hi (hF e (List.mem_cons_self ..))) fun r hr =>
      hF r (List.mem_cons_of_mem _ hr)

/-- Every row in `F` has coefficient length at most `maxRowWidth F`. -/
theorem length_coeffs_le_maxRowWidth {F : System} {e : Row} (he : e ∈ F) :
    e.coeffs.length ≤ maxRowWidth F := by
  unfold maxRowWidth
  induction F with
  | nil => cases he
  | cons r F ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · simpa using maxRowWidth_foldl_ge F (max 0 e.coeffs.length)
    · have hmono : ∀ (G : System) (a b : ℕ), a ≤ b →
          G.foldl (fun acc x => max acc x.coeffs.length) a ≤
            G.foldl (fun acc x => max acc x.coeffs.length) b := by
        intro G
        induction G with
        | nil => intro _ _ h; exact h
        | cons x G ihG => intro a b h; exact ihG _ _ (max_le_max_right _ h)
      exact (ih hmem).trans (hmono F 0 _ (Nat.zero_le _))

/-- A width-`n` system has `maxRowWidth F ≤ n`. -/
theorem maxRowWidth_le_of_width {n : ℕ} {F : System} (hW : Width n F) :
    maxRowWidth F ≤ n :=
  maxRowWidth_foldl_le F (Nat.zero_le n) fun e he => (hW e he).le

private theorem maxRowWidth_step_le (F : System) : maxRowWidth (step F) ≤ maxRowWidth F := by
  refine maxRowWidth_foldl_le (step F) (Nat.zero_le _) fun e he => ?_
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
    (encSystem F).length ≤ F.length * (4 * maxRowWidth F + 5) := by
  induction F with
  | nil => simp [encSystem]
  | cons e F ih =>
    have he := length_encRow_le_of_mem (F := e :: F) (List.mem_cons_self ..)
    have hF' : maxRowWidth F ≤ maxRowWidth (e :: F) :=
      maxRowWidth_foldl_le F (Nat.zero_le _) fun r hr =>
        length_coeffs_le_maxRowWidth (List.mem_cons_of_mem _ hr)
    have hmul : F.length * (4 * maxRowWidth F + 5) ≤ F.length * (4 * maxRowWidth (e :: F) + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [encSystem, encList_cons, List.length_append, length_delimit, List.length_cons]
    nlinarith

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
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [heq] at hite
  exact hite.mono 4 (fun p => by split <;> omega) (fun p => by split <;> omega)

private theorem scale_le {c K a b d : ℕ} (h : a ≤ K * b) : c * a ≤ (c * K + d) * b :=
  (Nat.mul_le_mul_left c h).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right b (by omega))

private theorem mul_three_le {a b c d : ℕ} (h : a * b ≤ d) : a * (c * b) ≤ c * d := by
  rw [← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]; exact Nat.mul_le_mul_left c h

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
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cI, hI, -⟩ := ComputableInOWithOutput.constZero (encIn := encSystem)
    (encMid := encSilentOption encRow) (none : Option Row)
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd (encSilentOption encRow) encRow) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.id' (encMid := encSilentOption encRow)
  have hstreamState_eq : ∀ (F : System) (j : ℕ),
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
      | nil => intro acc; cases acc <;> rfl
      | cons e G ih =>
        intro acc
        cases acc with
        | some p => rw [List.foldl_cons]; exact ih (some p)
        | none =>
          rw [List.foldl_cons, List.find?_cons]
          cases he : e.coeffs.headD false
          · have : next (none, e) = none := by
              simp only [next, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, he]
            rw [this]; exact ih none
          · have : next (none, e) = some e := by
              simp only [next, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, he, ↓reduceIte]
            rw [this]; exact ih (some e)
    exact hfold (F.take j) none
  have hSlen : ∀ (F : System) (j : ℕ), j ≤ F.length →
      (encSilentOption encRow (streamState none next F j)).length ≤ 2 * maxRowWidth F + 3 := by
    intro F j _
    rw [hstreamState_eq]
    cases hf : (F.take j).find? fun e => e.coeffs.headD false with
    | none => simp
    | some p =>
      have hlen := length_encRow_le_of_mem (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
      simp only [encSilentOption_some, List.length_cons]; omega
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_sum
    (g := pivotRow) (encIn := encSystem) (encOut := encSilentOption encRow)
    (encA := encRow) (encS := encSilentOption encRow) (encE := encUnit)
    (encF := encSilentOption encRow)
    frameValueReader (fun a => delimit (encRow a)) (fun a => delimit_ne_nil (encRow a))
    (fun a rest => read_frameValueReader (encRow a) rest)
    id (fun F => encList_eq_flatMap encRow F)
    hI hN hE hF
    (fun F => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, id_eq, hstreamState_eq,
        List.take_length, pivotRow])
    (roundCost := fun F _ => (10 * cN + 10 * cE + 20) * (maxRowWidth F + 1))
    (sMax := fun F => (10 * cN + 10 * cE + 20) * (maxRowWidth F + 1))
    (lMax := fun F => 2 * maxRowWidth F + 3)
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      have hs0 := hSlen F j hj.le; have hs1 := hSlen F (j + 1) hj
      have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd (encSilentOption encRow) encRow
          (streamState none next F j, F[j])).length ≤ 6 * maxRowWidth F + 9 := by
        simp only [length_encProd]; omega
      nlinarith)
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      have hs0 := hSlen F j hj.le; have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd (encSilentOption encRow) encRow
          (streamState none next F j, F[j])).length ≤ 6 * maxRowWidth F + 9 := by
        simp only [length_encProd]; omega
      nlinarith)
    (fun F j hj => by simp only [id_eq] at hj ⊢; exact hSlen F j hj)
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      exact (length_encRow_le_of_mem (List.getElem_mem hj)).trans (by omega))
  let K := 6 * cI + 4 * cF + 10 * cN + 10 * cE + 30
  refine ComputableInOWithOutput.of_bounds hc (c * K + 4) ?_ ?_ ?_
  · intro F
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, id_eq]
    have hsys := length_encSystem_le_five_mul F le_rfl
    have hfin := hSlen F F.length le_rfl
    have hprod : F.length * (maxRowWidth F + 1) ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hW : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hmul := mul_three_le (c := 10 * cN + 10 * cE + 20) hprod
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro F
    simp only [id_eq]; have hfin := hSlen F F.length le_rfl
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro F
    have hfin := hSlen F F.length le_rfl
    rw [hstreamState_eq, List.take_length] at hfin
    change (encSilentOption encRow (pivotRow F)).length ≤ _
    exact (hfin.trans (by omega : 2 * maxRowWidth F + 3 ≤ 4 * (maxRowWidth F + 1 + 1))).trans
      (Nat.mul_le_mul_right _ (by omega))

private theorem computableInO_mapClear :
    ComputableInOWithOutput (fun p : Row × System => p.2.map (clear p.1))
      (encProd encRow encSystem) encSystem
      (fun p => (p.2.length + 1) * (p.1.coeffs.length + maxRowWidth p.2 + 1))
      (fun p => (p.2.length + 1) * (p.1.coeffs.length + maxRowWidth p.2 + 1)) := by
  have hnextO := ComputableInOWithOutput.fst encRow encRow
  have hemitO : ComputableInOWithOutput (fun q : Row × Row => [clear q.1 q.2])
      (encProd encRow encRow) encSystem
      (fun q => (encProd encRow encRow q).length)
      (fun q => (encProd encRow encRow q).length) := by
    have hcons := ComputableInOWithOutput.cons' (enc := encRow)
    have hnil := ComputableInOWithOutput.constZero (encIn := encProd encRow encRow)
      (encMid := encSystem) ([] : System)
    have hpair : ComputableInOWithOutput (fun q : Row × Row => (clear q.1 q.2, ([] : System)))
        (encProd encRow encRow) (encProd encRow encSystem)
        (fun q => (encProd encRow encRow q).length)
        (fun q => (encProd encRow encRow q).length) :=
      (computableInO_clear.prod hnil).mono 2 (fun _ => by omega) (fun _ => by omega)
    exact (hcons.comp_linear hpair).of_enc_eq fun _ => rfl
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cE, hE, -⟩ := hemitO
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.constZero (encIn := encRow) (encMid := encUnit) ()
  have hst (p : Row × System) (j : ℕ) :
      streamState p.1 (fun q : Row × Row => q.1) p.2 j = p.1 := by
    simp [streamState]
  have hemit_eq (p : Row × System) :
      encSystem (p.2.map (clear p.1)) =
        streamEmit (fun q : Row × Row => q.1) (fun q => encSystem [clear q.1 q.2]) p.1 p.2 ++
          encUnit () := by
    simp only [encUnit_apply, List.append_nil]
    rcases p with ⟨r, F⟩
    induction F with
    | nil => exact encList_nil encRow
    | cons e F ih =>
      rw [List.map_cons, encSystem, encList_cons, streamEmit, ih]
      simp only [encSystem, encList_cons, encList_nil, List.append_nil]
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun p : Row × System => p.2.map (clear p.1))
    (encIn := encProd encRow encSystem) (encOut := encSystem)
    (encA := encRow) (encS := encRow) (encE := encSystem) (encF := encUnit)
    frameValueReader (fun a => delimit (encRow a)) (fun a => delimit_ne_nil (encRow a))
    (fun a rest => read_frameValueReader (encRow a) rest)
    Prod.fst Prod.snd (fun p => by rw [encProd_apply, encSystem, encList_eq_flatMap])
    hN hE hF (fun p => hemit_eq p)
    (roundCost := fun p _ => (8 * cN + 8 * cE + 25) * (p.1.coeffs.length + maxRowWidth p.2 + 1))
    (sMax := fun p => (8 * cN + 8 * cE + 25) * (p.1.coeffs.length + maxRowWidth p.2 + 1))
    (lMax := fun p => 2 * (p.1.coeffs.length + maxRowWidth p.2) + 4)
    (fun p j hj => by
      rw [hst p j, hst p (j + 1)]
      have h1 := length_encRow_eq p.1; have h2 := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd encRow encRow (p.1, p.2[j])).length ≤
          4 * p.1.coeffs.length + 2 * maxRowWidth p.2 + 7 := by simp only [length_encProd]; omega
      nlinarith)
    (fun p j hj => by
      rw [hst p j]
      have h1 := length_encRow_eq p.1; have h2 := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd encRow encRow (p.1, p.2[j])).length ≤
          4 * p.1.coeffs.length + 2 * maxRowWidth p.2 + 7 := by simp only [length_encProd]; omega
      nlinarith)
    (fun p j _ => by rw [hst p j, length_encRow_eq]; omega)
    (fun p j hj => (length_encRow_le_of_mem (List.getElem_mem hj)).trans (by omega))
  let K := 4 * cF + 8 * cN + 8 * cE + 40
  refine ComputableInOWithOutput.of_bounds hc (c * K + 6) ?_ ?_ ?_
  · intro p
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsys := length_encSystem_le_five_mul p.2
      (W := p.1.coeffs.length + maxRowWidth p.2) (by omega)
    have h1 := length_encRow_eq p.1
    have hlen : (encProd encRow encSystem p).length ≤
        4 * p.1.coeffs.length + 5 +
          5 * ((p.2.length + 1) * (p.1.coeffs.length + maxRowWidth p.2 + 1)) := by
      simp only [length_encProd]; omega
    set W := p.1.coeffs.length + maxRowWidth p.2 + 1
    set M := (p.2.length + 1) * W
    have hW1 : W ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hpW : p.2.length * W ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hfin : (encRow (streamState p.1 Prod.fst p.2 p.2.length)).length =
        2 * p.1.coeffs.length + 2 := by rw [hst, length_encRow_eq]
    have hmul := mul_three_le (c := 8 * cN + 8 * cE + 25) hpW
    have hcF : cF * ((encRow (streamState p.1 Prod.fst p.2 p.2.length)).length + 1) ≤
        cF * (4 * (M + 1)) := Nat.mul_le_mul_left cF (by omega)
    have hK : K * (M + 1) =
        cF * (4 * (M + 1)) + (8 * cN + 8 * cE + 25) * (M + 1) + 15 * (M + 1) := by
      dsimp only [K]; ring
    have h2 : (8 * cN + 8 * cE + 25) * M ≤ (8 * cN + 8 * cE + 25) * (M + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h3 : (encProd encRow encSystem p).length +
        (2 * (p.1.coeffs.length + maxRowWidth p.2) + 4) + 1 ≤ 15 * (M + 1) := by omega
    exact scale_le (by linarith)
  · intro p
    set W := p.1.coeffs.length + maxRowWidth p.2 + 1
    set M := (p.2.length + 1) * W
    have hW1 : W ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hK : K * (M + 1) =
        cF * (4 * (M + 1)) + (8 * cN + 8 * cE + 25) * (M + 1) + 15 * (M + 1) := by
      dsimp only [K]; ring
    have h1 : cF * (0 + 1) ≤ cF * (4 * (M + 1)) := Nat.mul_le_mul_left cF (by omega)
    have h2 : (8 * cN + 8 * cE + 25) * W ≤ (8 * cN + 8 * cE + 25) * (M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * (p.1.coeffs.length + maxRowWidth p.2) + 4 + 1 ≤ 15 * (M + 1) := by omega
    exact scale_le (by dsimp only; linarith)
  · intro p
    have hW : maxRowWidth (p.2.map (clear p.1)) ≤ p.1.coeffs.length + maxRowWidth p.2 := by
      refine maxRowWidth_foldl_le _ (Nat.zero_le _) fun e he => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      exact ((length_clear_le _ r).trans (length_coeffs_le_maxRowWidth hr)).trans (by omega)
    have hmap := length_encSystem_le_five_mul (p.2.map (clear p.1)) hW
    rw [List.length_map] at hmap
    exact (hmap.trans (Nat.mul_le_mul_left 5 (Nat.le_succ _))).trans
      (Nat.mul_le_mul_right _ (by omega))

private theorem computableInO_step :
    ComputableInOWithOutput step encSystem encSystem
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => (F.length + 1) * (maxRowWidth F + 1)) := by
  have hpiv : ComputableInOWithOutput (fun F : System => (pivotRow F).getD ⟨[], false⟩)
      encSystem encRow
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => maxRowWidth F + 1) :=
    ComputableInOWithOutput.optionGetD ⟨[], false⟩ computableInO_pivotRow
  have hpair := hpiv.prod (ComputableInOWithOutput.id' (encMid := encSystem))
  refine (computableInO_mapClear.comp hpair).mono 12 (fun F => ?_) (fun F => ?_)
  · have hsys := length_encSystem_le_five_mul F le_rfl
    have hp : ((pivotRow F).getD ⟨[], false⟩).coeffs.length ≤ maxRowWidth F := by
      cases hf : pivotRow F with
      | none => simp
      | some p => exact length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hf)
    have h2 : (F.length + 1) * (((pivotRow F).getD ⟨[], false⟩).coeffs.length + maxRowWidth F + 1) ≤
        2 * ((F.length + 1) * (maxRowWidth F + 1)) := by
      calc _ ≤ (F.length + 1) * (2 * (maxRowWidth F + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((F.length + 1) * (maxRowWidth F + 1)) := by ring
    dsimp only at h2 ⊢; omega
  · have hsys := length_encSystem_le_five_mul F le_rfl
    have hp : ((pivotRow F).getD ⟨[], false⟩).coeffs.length ≤ maxRowWidth F := by
      cases hf : pivotRow F with
      | none => simp
      | some p => exact length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hf)
    have h2 : (F.length + 1) * (((pivotRow F).getD ⟨[], false⟩).coeffs.length + maxRowWidth F + 1) ≤
        2 * ((F.length + 1) * (maxRowWidth F + 1)) := by
      calc _ ≤ (F.length + 1) * (2 * (maxRowWidth F + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((F.length + 1) * (maxRowWidth F + 1)) := by ring
    have hW : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only at h2 ⊢; omega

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
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cI, hI, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encSystem) (encMid := encBool) true
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd encBool encRow) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.id' (encMid := encBool)
  have hfold : ∀ (G : System) (b : Bool),
      G.foldl (fun s a => s && !a.rhs) b = (b && G.all fun e => !e.rhs) := by
    intro G
    induction G with
    | nil => intro b; simp
    | cons e G ih => intro b; simp [ih, Bool.and_assoc]
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_sum
    (g := fun F : System => F.all fun e => !e.rhs)
    (encIn := encSystem) (encOut := encBool)
    (encA := encRow) (encS := encBool) (encE := encUnit) (encF := encBool)
    frameValueReader (fun a => delimit (encRow a)) (fun a => delimit_ne_nil (encRow a))
    (fun a rest => read_frameValueReader (encRow a) rest)
    id (fun F => encList_eq_flatMap encRow F)
    hI hN hE hF
    (fun F => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append,
        id_eq, streamState, List.take_length, hfold, Bool.true_and])
    (roundCost := fun F _ => (6 * cN + 6 * cE + 15) * (maxRowWidth F + 1))
    (sMax := fun F => (6 * cN + 6 * cE + 15) * (maxRowWidth F + 1))
    (lMax := fun F => 2 * maxRowWidth F + 3)
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hlen : (encProd encBool encRow (streamState true (fun p => p.1 && !p.2.rhs) F j,
          F[j])).length = 3 + (encRow F[j]).length := by
        simp only [length_encProd, encBool_apply, List.length_singleton]
      simp only [encBool_apply, List.length_singleton]; nlinarith)
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hlen : (encProd encBool encRow (streamState true (fun p => p.1 && !p.2.rhs) F j,
          F[j])).length = 3 + (encRow F[j]).length := by
        simp only [length_encProd, encBool_apply, List.length_singleton]
      nlinarith)
    (fun _ _ _ => by simp [encBool_apply])
    (fun F j hj => by
      simp only [id_eq] at hj ⊢
      exact (length_encRow_le_of_mem (List.getElem_mem hj)).trans (by omega))
  let K := 6 * cI + 3 * cF + 6 * cN + 6 * cE + 25
  refine ComputableInOWithOutput.of_bounds hc (c * K + 2) ?_ ?_ ?_
  · intro F
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, id_eq, encBool_apply,
      List.length_singleton]
    have hsys := length_encSystem_le_five_mul F le_rfl
    have hW : maxRowWidth F + 1 ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hFW : F.length * (maxRowWidth F + 1) ≤ (F.length + 1) * (maxRowWidth F + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmul := mul_three_le (c := 6 * cN + 6 * cE + 15) hFW
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro F
    simp only [id_eq, encBool_apply, List.length_singleton]
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro F
    simp only [encBool_apply, List.length_singleton]
    exact (by omega : 1 ≤ 2 * (maxRowWidth F + 1 + 1)).trans (Nat.mul_le_mul_right _ (by omega))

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

private theorem computableInO_pivots :
    ComputableInOWithOutput pivots encInput (encList (encSilentOption encRow))
      (fun q => (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)))
      (fun q => (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  have hemitO : ComputableInOWithOutput
      (fun F : System => delimit (encSilentOption encRow (pivotRow F)))
      encSystem encBits
      (fun F => (F.length + 1) * (maxRowWidth F + 1))
      (fun F => maxRowWidth F + 1) :=
    ComputableInOWithOutput.delimit'
      ((ComputableInOWithOutput.of_eq (f := fun o : Option Row => encSilentOption encRow o)
        (encIn := encSilentOption encRow) (encMid := encBits) fun _ => rfl).comp_linear
        computableInO_pivotRow)
  obtain ⟨cN, hN, -⟩ := computableInO_step
  obtain ⟨cE, hE, -⟩ := hemitO
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encSystem) (encMid := encBits) []
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (enc := encSystem) (f := step)
    (emit := fun F => delimit (encSilentOption encRow (pivotRow F)))
    (finish := fun _ => [])
    hN hE hF
    (R := fun x _ => (2 * cN + 2 * cE + 15) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (Q := fun x => (2 * cN + 2 * cE + 5) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (B := fun x => 5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (fun x i _ => by
      have hbound (j : ℕ) :
          ((step^[j] x.1).length + 1) * (maxRowWidth (step^[j] x.1) + 1) ≤
            (x.1.length + 1) * (maxRowWidth x.1 + 1) ∧
          (encSystem (step^[j] x.1)).length ≤ 5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) := by
        have hL := length_iterate_step j x.1
        have hW := maxRowWidth_iterate_step_le j x.1
        refine ⟨by rw [hL]; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
        simpa only [hL] using length_encSystem_le_five_mul (step^[j] x.1) hW
      have hb1 := hbound i
      have hb2 := hbound (i + 1)
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => by
      have hL := length_iterate_step i x.1
      have hW := maxRowWidth_iterate_step_le i x.1
      have h1 : ((step^[i] x.1).length + 1) * (maxRowWidth (step^[i] x.1) + 1) ≤
          (x.1.length + 1) * (maxRowWidth x.1 + 1) := by
        rw [hL]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 : maxRowWidth (step^[i] x.1) + 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        (by omega : maxRowWidth (step^[i] x.1) + 1 ≤ maxRowWidth x.1 + 1).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => by
      simpa only [length_iterate_step] using
        length_encSystem_le_five_mul (step^[i] x.1) (maxRowWidth_iterate_step_le i x.1))
  have hiterO : ComputableInOWithOutput
      (fun x : System × ℕ => (List.range x.2).map fun i => pivotRow (step^[i] x.1))
      (encProd encSystem encUnary) (encList (encSilentOption encRow))
      (fun x => (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
      (fun x => (x.1.length + x.2 + 1) * (maxRowWidth x.1 + 1)) := by
    have hEq : ∀ x : System × ℕ,
        encList (encSilentOption encRow)
          ((List.range x.2).map fun i => pivotRow (step^[i] x.1)) =
        encBits (((List.range x.2).map fun i =>
          delimit (encSilentOption encRow (pivotRow (step^[i] x.1)))).flatten ++ []) := fun x => by
      rw [encBits_apply, encList_eq_flatMap, List.append_nil, List.flatMap_def, List.map_map]
      rfl
    obtain ⟨k, Q, hQ, tm, htm⟩ := hc
    let K := 6 * cF + 2 * cN + 2 * cE + 25
    refine ComputableInOWithOutput.of_bounds
      (⟨k, Q, hQ, tm, fun x => by rw [hEq x]; exact htm x⟩ :
        ComputableInTimeAndSpace
          (fun x : System × ℕ => (List.range x.2).map fun i => pivotRow (step^[i] x.1))
          (encProd encSystem encUnary) (encList (encSilentOption encRow)) _ _)
      (c * K + 10) ?_ ?_ ?_
    · intro x
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hfin : (encSystem (step^[x.2] x.1)).length ≤
          5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) := by
        simpa only [length_iterate_step] using
          length_encSystem_le_five_mul (step^[x.2] x.1) (maxRowWidth_iterate_step_le x.2 x.1)
      have hM : (x.1.length + 1) * (maxRowWidth x.1 + 1) ≤
          (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hmul := mul_three_le (c := 2 * cN + 2 * cE + 15)
        (Nat.mul_le_mul_right ((x.1.length + 1) * (maxRowWidth x.1 + 1)) (Nat.le_succ x.2))
      exact scale_le (by dsimp only [K]; nlinarith)
    · intro x
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hS : (x.1.length + 1) * (maxRowWidth x.1 + 1) ≤
          (x.1.length + x.2 + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact scale_le (by dsimp only [K]; nlinarith)
    · intro x
      have hlen : (encList (encSilentOption encRow)
          ((List.range x.2).map fun i => pivotRow (step^[i] x.1))).length ≤
          x.2 * (4 * maxRowWidth x.1 + 7) := by
        rw [encList_eq_flatMap, List.flatMap_def, List.map_map, List.length_flatten, List.map_map]
        have hmap : ∀ a ∈ (List.range x.2).map (fun i =>
            (delimit (encSilentOption encRow (pivotRow (step^[i] x.1)))).length),
            a ≤ 4 * maxRowWidth x.1 + 7 := by
          intro a ha
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          rw [length_delimit]
          cases hp : pivotRow (step^[i] x.1) with
          | none => simp
          | some p =>
            have hpW : p.coeffs.length ≤ maxRowWidth x.1 :=
              (length_coeffs_le_maxRowWidth (List.mem_of_find?_eq_some hp)).trans
                (maxRowWidth_iterate_step_le i x.1)
            simp only [encSilentOption_some, List.length_cons, length_encRow_eq]; omega
        exact (List.sum_le_length_nsmul _ _ hmap).trans (by simp)
      have h7 : 4 * maxRowWidth x.1 + 7 ≤ 7 * (maxRowWidth x.1 + 1) := by omega
      have h1 : x.2 * (4 * maxRowWidth x.1 + 7) ≤
          7 * ((x.1.length + x.2 + 1) * (maxRowWidth x.1 + 1)) := by
        calc x.2 * (4 * maxRowWidth x.1 + 7)
            ≤ x.2 * (7 * (maxRowWidth x.1 + 1)) := Nat.mul_le_mul_left _ h7
          _ = 7 * (x.2 * (maxRowWidth x.1 + 1)) := by ring
          _ ≤ 7 * ((x.1.length + x.2 + 1) * (maxRowWidth x.1 + 1)) :=
              Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ (by omega))
      exact (hlen.trans (h1.trans (Nat.mul_le_mul_left 7 (Nat.le_succ _)))).trans
        (Nat.mul_le_mul_right _ (by omega))
  refine (hiterO.comp computableInO_swapInput).mono 10 (fun q => ?_) (fun q => ?_)
  · have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    have hpos : 1 ≤ (q.rows.length + 1) * (maxRowWidth q.rows + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hq : q.width ≤ (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)
    have hM : (q.rows.length + 1) * (maxRowWidth q.rows + 1) ≤
        (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only; nlinarith
  · have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    have hS : (q.rows.length + 1) * (maxRowWidth q.rows + 1) ≤
        (q.rows.length + q.width + 1) * (maxRowWidth q.rows + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only; omega

private theorem computableInO_consistent :
    ComputableInOWithOutput (fun q : Input => (step^[q.width] q.rows).all fun e => !e.rhs)
      encInput encBool
      (fun q => (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)))
      (fun q => (q.rows.length + 1) * (maxRowWidth q.rows + 1) + q.width) := by
  obtain ⟨cN, hN, -⟩ := computableInO_step
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encSystem) (encMid := encBits) []
  obtain ⟨cF, hF, -⟩ := computableInO_allNotRhs
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (enc := encSystem) (f := step)
    (emit := fun _ => [])
    (finish := fun F => encBool (F.all fun e => !e.rhs))
    hN hE hF
    (R := fun x _ => (2 * cN + 6 * cE + 15) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (Q := fun x => (2 * cN + 6 * cE + 5) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (B := fun x => 5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
    (fun x i _ => by
      have hbound (j : ℕ) :
          ((step^[j] x.1).length + 1) * (maxRowWidth (step^[j] x.1) + 1) ≤
            (x.1.length + 1) * (maxRowWidth x.1 + 1) ∧
          (encSystem (step^[j] x.1)).length ≤ 5 * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) := by
        have hL := length_iterate_step j x.1; have hW := maxRowWidth_iterate_step_le j x.1
        refine ⟨by rw [hL]; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
        simpa only [hL] using length_encSystem_le_five_mul (step^[j] x.1) hW
      have hb1 := hbound i; have hb2 := hbound (i + 1)
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => by
      have hL := length_iterate_step i x.1; have hW := maxRowWidth_iterate_step_le i x.1
      have h1 : ((step^[i] x.1).length + 1) * (maxRowWidth (step^[i] x.1) + 1) ≤
          (x.1.length + 1) * (maxRowWidth x.1 + 1) := by
        rw [hL]; exact Nat.mul_le_mul_left _ (by omega)
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => by
      simpa only [length_iterate_step] using
        length_encSystem_le_five_mul (step^[i] x.1) (maxRowWidth_iterate_step_le i x.1))
  have hiterO : ComputableInOWithOutput
      (fun x : System × ℕ => (step^[x.2] x.1).all fun e => !e.rhs)
      (encProd encSystem encUnary) encBool
      (fun x => (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)))
      (fun x => (x.1.length + 1) * (maxRowWidth x.1 + 1)) := by
    have hEq : ∀ x : System × ℕ,
        encBool ((step^[x.2] x.1).all fun e => !e.rhs) =
        encBits (((List.range x.2).map fun _ => ([] : List Bool)).flatten ++
          encBool ((step^[x.2] x.1).all fun e => !e.rhs)) := fun x => by
      rw [encBits_apply, List.map_const', List.flatten_replicate_nil, List.nil_append]
    obtain ⟨k, Q, hQ, tm, htm⟩ := hc
    let K := 2 * cF + 2 * cN + 6 * cE + 25
    refine ComputableInOWithOutput.of_bounds
      (⟨k, Q, hQ, tm, fun x => by rw [hEq x]; exact htm x⟩ :
        ComputableInTimeAndSpace
          (fun x : System × ℕ => (step^[x.2] x.1).all fun e => !e.rhs)
          (encProd encSystem encUnary) encBool _ _)
      (c * K + 2) ?_ ?_ ?_
    · intro x
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hfin : ((step^[x.2] x.1).length + 1) * (maxRowWidth (step^[x.2] x.1) + 1) ≤
          (x.1.length + 1) * (maxRowWidth x.1 + 1) := by
        rw [length_iterate_step]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (maxRowWidth_iterate_step_le x.2 x.1) 1)
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hM : (x.1.length + 1) * (maxRowWidth x.1 + 1) ≤
          (x.2 + 1) * ((x.1.length + 1) * (maxRowWidth x.1 + 1)) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hmul := mul_three_le (c := 2 * cN + 6 * cE + 15)
        (Nat.mul_le_mul_right ((x.1.length + 1) * (maxRowWidth x.1 + 1)) (Nat.le_succ x.2))
      exact scale_le (by dsimp only [K]; nlinarith)
    · intro x
      have hW : maxRowWidth (step^[x.2] x.1) + 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        (Nat.add_le_add_right (maxRowWidth_iterate_step_le x.2 x.1) 1).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hpos : 1 ≤ (x.1.length + 1) * (maxRowWidth x.1 + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact scale_le (by dsimp only [K]; nlinarith)
    · intro x
      simp only [encBool_apply, List.length_singleton]
      exact (by omega : 1 ≤ 2 * ((x.1.length + 1) * (maxRowWidth x.1 + 1) + 1)).trans
        (Nat.mul_le_mul_right _ (by omega))
  refine (hiterO.comp computableInO_swapInput).mono 10 (fun q => ?_) (fun q => ?_)
  · have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    have hpos : 1 ≤ (q.rows.length + 1) * (maxRowWidth q.rows + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hq : q.width ≤ (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)
    have hM : (q.rows.length + 1) * (maxRowWidth q.rows + 1) ≤
        (q.width + 1) * ((q.rows.length + 1) * (maxRowWidth q.rows + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only; nlinarith
  · have hsys := length_encSystem_le_five_mul q.rows le_rfl
    have hlen := length_encInput_eq q
    dsimp only; omega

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
    have hcoeffs := computableInO_rowCoeffs.comp_linear hp2
    have hsame := computableInO_sameLen.comp_linear (pairLin hcoeffs hwidth)
    have hand : ComputableInOWithOutput
        (fun p : (ℕ × Bool) × Row => p.1.2 && Decidable.decide (p.2.coeffs.length = p.1.1))
        (encProd (encProd encUnary encBool) encRow) encBool
        (fun p => (encProd (encProd encUnary encBool) encRow p).length)
        (fun p => (encProd (encProd encUnary encBool) encRow p).length) :=
      (ComputableInOWithOutput.and' hok hsame).mono 2 (fun _ => by omega) (fun _ => by omega)
    exact pairLin hwidth hand
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd (encProd encUnary encBool) encRow) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.snd encUnary encBool
  have hfold : ∀ (n : ℕ) (G : System) (b : Bool),
      G.foldl (fun s a => next (s, a)) (n, b) =
        (n, b && G.all fun e => Decidable.decide (e.coeffs.length = n)) := by
    intro n G
    induction G with
    | nil => intro b; simp
    | cons e G ih => intro b; simp [next, ih, Bool.and_assoc]
  have hst (p : (ℕ × Bool) × System) (j : ℕ) :
      streamState p.1 next p.2 j =
        (p.1.1, p.1.2 && (p.2.take j).all fun e => Decidable.decide (e.coeffs.length = p.1.1)) := by
    rcases p with ⟨⟨n, b⟩, F⟩; simpa [streamState] using hfold n (F.take j) b
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun p : (ℕ × Bool) × System =>
      p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))
    (encIn := encProd (encProd encUnary encBool) encSystem) (encOut := encBool)
    (encA := encRow) (encS := encProd encUnary encBool) (encE := encUnit) (encF := encBool)
    frameValueReader (fun a => delimit (encRow a)) (fun a => delimit_ne_nil (encRow a))
    (fun a rest => read_frameValueReader (encRow a) rest)
    Prod.fst Prod.snd (fun p => by rw [encProd_apply, encSystem, encList_eq_flatMap])
    hN hE hF
    (fun p => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, hst, List.take_length])
    (roundCost := fun p _ => (8 * cN + 8 * cE + 25) * (p.1.1 + maxRowWidth p.2 + 1))
    (sMax := fun p => (8 * cN + 8 * cE + 25) * (p.1.1 + maxRowWidth p.2 + 1))
    (lMax := fun p => 2 * (p.1.1 + maxRowWidth p.2) + 4)
    (fun p j hj => by
      rw [hst p j, hst p (j + 1)]
      have hs (b : Bool) : (encProd encUnary encBool (p.1.1, b)).length = 2 * p.1.1 + 2 := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
      have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd (encProd encUnary encBool) encRow
          ((p.1.1, p.1.2 && (p.2.take j).all fun e => Decidable.decide (e.coeffs.length = p.1.1)),
            p.2[j])).length ≤ 4 * p.1.1 + 2 * maxRowWidth p.2 + 7 := by
        simp only [length_encProd, hs]; omega
      rw [hs, hs]; nlinarith)
    (fun p j hj => by
      rw [hst p j]
      have hs (b : Bool) : (encProd encUnary encBool (p.1.1, b)).length = 2 * p.1.1 + 2 := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
      have ha := length_encRow_le_of_mem (List.getElem_mem hj)
      have hp : (encProd (encProd encUnary encBool) encRow
          ((p.1.1, p.1.2 && (p.2.take j).all fun e => Decidable.decide (e.coeffs.length = p.1.1)),
            p.2[j])).length ≤ 4 * p.1.1 + 2 * maxRowWidth p.2 + 7 := by
        simp only [length_encProd, hs]; omega
      nlinarith)
    (fun p j _ => by
      rw [hst p j]
      simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton]; omega)
    (fun p j hj => (length_encRow_le_of_mem (List.getElem_mem hj)).trans (by omega))
  have hfoldO : ComputableInOWithOutput
      (fun p : (ℕ × Bool) × System =>
        p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))
      (encProd (encProd encUnary encBool) encSystem) encBool
      (fun p => (p.2.length + 1) * (p.1.1 + maxRowWidth p.2 + 1))
      (fun p => p.1.1 + maxRowWidth p.2 + 1) := by
    let K := 3 * cF + 8 * cN + 8 * cE + 40
    refine ComputableInOWithOutput.of_bounds hc (c * K + 2) ?_ ?_ ?_
    · intro p
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hst, List.take_length]
      have hfin : (encProd encUnary encBool
          (p.1.1, p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))).length =
          2 * p.1.1 + 2 := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
      have hsys := length_encSystem_le_five_mul p.2 (W := p.1.1 + maxRowWidth p.2) (by omega)
      have hin : (encProd (encProd encUnary encBool) encSystem p).length ≤
          4 * p.1.1 + 5 + 5 * ((p.2.length + 1) * (p.1.1 + maxRowWidth p.2 + 1)) := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]; omega
      set W := p.1.1 + maxRowWidth p.2 + 1
      set M := (p.2.length + 1) * W
      have hW1 : W ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hpW : p.2.length * W ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hmul := mul_three_le (c := 8 * cN + 8 * cE + 25) hpW
      have hcF : cF * ((encProd encUnary encBool (p.1.1, p.1.2 &&
          p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))).length + 1) ≤
          cF * (3 * (M + 1)) := Nat.mul_le_mul_left cF (by omega)
      have hK : K * (M + 1) =
          cF * (3 * (M + 1)) + (8 * cN + 8 * cE + 25) * (M + 1) + 15 * (M + 1) := by
        dsimp only [K]; ring
      have h2 : (8 * cN + 8 * cE + 25) * M ≤ (8 * cN + 8 * cE + 25) * (M + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h3 : (encProd (encProd encUnary encBool) encSystem p).length +
          (2 * (p.1.1 + maxRowWidth p.2) + 4) + 1 ≤ 15 * (M + 1) := by omega
      exact scale_le (by linarith)
    · intro p
      simp only [hst, List.take_length]
      have hfin : (encProd encUnary encBool
          (p.1.1, p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1))).length =
          2 * p.1.1 + 2 := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBool_apply,
          List.length_singleton]
      exact scale_le (by dsimp only [K]; nlinarith)
    · intro p
      simp only [encBool_apply, List.length_singleton]
      exact (by omega : 1 ≤ 2 * (p.1.1 + maxRowWidth p.2 + 1 + 1)).trans
        (Nat.mul_le_mul_right _ (by omega))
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
  have hcomp : ComputableInOWithOutput
      (fun q : Input => q.rows.all fun e => Decidable.decide (e.coeffs.length = q.width))
      encInput encBool
      (fun q => (encInput q).length + (q.rows.length + 1) * (q.width + maxRowWidth q.rows + 1))
      (fun q => (encInput q).length + (q.width + maxRowWidth q.rows + 1)) := by
    have hc0 := hfoldO.comp hprep
    have hfun : ((fun p : (ℕ × Bool) × System =>
        p.1.2 && p.2.all fun e => Decidable.decide (e.coeffs.length = p.1.1)) ∘
        fun q : Input => ((q.width, true), q.rows)) =
        fun q : Input => q.rows.all fun e => Decidable.decide (e.coeffs.length = q.width) := by
      funext q; simp
    rw [hfun] at hc0
    exact hc0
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
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  · omega

/-! ### Back-substitution complexity -/

private def optRowWidth (o : Option Row) : ℕ :=
  match o with | some r => r.coeffs.length | none => 0

private def maxOptWidth (ps : List (Option Row)) : ℕ :=
  ps.foldl (fun acc o => max acc (optRowWidth o)) 0

private theorem maxOptWidth_foldl_ge (ps : List (Option Row)) (init : ℕ) :
    init ≤ ps.foldl (fun acc o => max acc (optRowWidth o)) init := by
  induction ps generalizing init with
  | nil => exact le_rfl
  | cons o ps ih => exact (le_max_left _ _).trans (ih _)

private theorem maxOptWidth_foldl_le (ps : List (Option Row)) {init B : ℕ} (hi : init ≤ B)
    (hps : ∀ o ∈ ps, optRowWidth o ≤ B) :
    ps.foldl (fun acc o => max acc (optRowWidth o)) init ≤ B := by
  induction ps generalizing init with
  | nil => exact hi
  | cons o ps ih =>
    exact ih (max_le hi (hps o (List.mem_cons_self ..))) fun x hx =>
      hps x (List.mem_cons_of_mem _ hx)

private theorem optRowWidth_le_maxOptWidth {ps : List (Option Row)} {o : Option Row}
    (ho : o ∈ ps) : optRowWidth o ≤ maxOptWidth ps := by
  unfold maxOptWidth
  induction ps with
  | nil => cases ho
  | cons x ps ih =>
    rcases List.mem_cons.mp ho with rfl | hmem
    · simpa using maxOptWidth_foldl_ge ps (max 0 (optRowWidth o))
    · have hmono : ∀ (G : List (Option Row)) (a b : ℕ), a ≤ b →
          G.foldl (fun acc y => max acc (optRowWidth y)) a ≤
            G.foldl (fun acc y => max acc (optRowWidth y)) b := by
        intro G; induction G with
        | nil => intro _ _ h; exact h
        | cons y G ihG => intro a b h; exact ihG _ _ (max_le_max_right _ h)
      exact (ih hmem).trans (hmono ps 0 _ (Nat.zero_le _))

private theorem length_optRow_le_maxOptWidth {ps : List (Option Row)} {o : Option Row}
    (ho : o ∈ ps) : (encSilentOption encRow o).length ≤ 2 * maxOptWidth ps + 3 := by
  have hval := optRowWidth_le_maxOptWidth ho
  cases o with
  | none => simp
  | some r =>
    simp only [encSilentOption_some, List.length_cons, length_encRow_eq]
    simp only [optRowWidth] at hval; omega

private theorem length_encList_optRow_le_seven (ps : List (Option Row)) {W : ℕ}
    (hW : maxOptWidth ps ≤ W) :
    (encList (encSilentOption encRow) ps).length ≤ 7 * ((ps.length + 1) * (W + 1)) := by
  have hlen :
      (encList (encSilentOption encRow) ps).length ≤ ps.length * (4 * maxOptWidth ps + 7) := by
    rw [encList_eq_flatMap, List.flatMap_def, List.length_flatten, List.map_map]
    have hmap : ∀ a ∈ ps.map (fun o => (delimit (encSilentOption encRow o)).length),
        a ≤ 4 * maxOptWidth ps + 7 := by
      intro a ha
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
      have hle := length_optRow_le_maxOptWidth ho
      rw [length_delimit]; omega
    exact (List.sum_le_length_nsmul _ _ hmap).trans (by simp)
  have h1 : 4 * maxOptWidth ps + 7 ≤ 7 * (W + 1) := by omega
  calc (encList (encSilentOption encRow) ps).length
      ≤ ps.length * (4 * maxOptWidth ps + 7) := hlen
    _ ≤ ps.length * (7 * (W + 1)) := Nat.mul_le_mul_left _ h1
    _ = 7 * (ps.length * (W + 1)) := by ring
    _ ≤ 7 * ((ps.length + 1) * (W + 1)) :=
        Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem maxOptWidth_reverse (ps : List (Option Row)) :
    maxOptWidth ps.reverse = maxOptWidth ps := by
  apply le_antisymm
  · exact maxOptWidth_foldl_le ps.reverse (Nat.zero_le _) fun o ho =>
      optRowWidth_le_maxOptWidth (List.mem_reverse.mp ho)
  · exact maxOptWidth_foldl_le ps (Nat.zero_le _) fun o ho =>
      optRowWidth_le_maxOptWidth (List.mem_reverse.mpr ho)

private theorem maxOptWidth_pivots_le (q : Input) :
    maxOptWidth (pivots q) ≤ maxRowWidth q.rows := by
  refine maxOptWidth_foldl_le (pivots q) (Nat.zero_le _) fun o ho => ?_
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
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cI, hI, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encList (encSilentOption encRow)) (encMid := encBool) true
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd encBool (encSilentOption encRow)) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.id' (encMid := encBool)
  have hfold : ∀ (G : List (Option Row)) (b : Bool),
      G.foldl (fun s a => s && a.isSome) b = (b && G.all Option.isSome) := by
    intro G; induction G with
    | nil => intro b; simp
    | cons o G ih => intro b; simp [ih, Bool.and_assoc]
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_sum
    (g := fun ps : List (Option Row) => ps.all Option.isSome)
    (encIn := encList (encSilentOption encRow)) (encOut := encBool)
    (encA := encSilentOption encRow) (encS := encBool) (encE := encUnit) (encF := encBool)
    frameValueReader (fun a => delimit (encSilentOption encRow a))
    (fun a => delimit_ne_nil (encSilentOption encRow a))
    (fun a rest => read_frameValueReader (encSilentOption encRow a) rest)
    id (fun ps => encList_eq_flatMap (encSilentOption encRow) ps)
    hI hN hE hF
    (fun ps => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append,
        id_eq, streamState, List.take_length, hfold, Bool.true_and])
    (roundCost := fun ps _ => (7 * cN + 7 * cE + 15) * (maxOptWidth ps + 1))
    (sMax := fun ps => (7 * cN + 7 * cE + 15) * (maxOptWidth ps + 1))
    (lMax := fun ps => 2 * maxOptWidth ps + 4)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      have ha := length_optRow_le_maxOptWidth (List.getElem_mem hj)
      have hp : (encProd encBool (encSilentOption encRow)
          (streamState true (fun p => p.1 && p.2.isSome) ps j, ps[j])).length ≤
          2 * maxOptWidth ps + 6 := by
        simp only [length_encProd, encBool_apply, List.length_singleton]; omega
      simp only [encBool_apply, List.length_singleton]; nlinarith)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      have ha := length_optRow_le_maxOptWidth (List.getElem_mem hj)
      have hp : (encProd encBool (encSilentOption encRow)
          (streamState true (fun p => p.1 && p.2.isSome) ps j, ps[j])).length ≤
          2 * maxOptWidth ps + 6 := by
        simp only [length_encProd, encBool_apply, List.length_singleton]; omega
      nlinarith)
    (fun _ _ _ => by simp [encBool_apply])
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      exact (length_optRow_le_maxOptWidth (List.getElem_mem hj)).trans (by omega))
  let K := 8 * cI + 3 * cF + 7 * cN + 7 * cE + 30
  refine ComputableInOWithOutput.of_bounds hc (c * K + 2) ?_ ?_ ?_
  · intro ps
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, id_eq, encBool_apply,
      List.length_singleton]
    have hL := length_encList_optRow_le_seven ps le_rfl
    have h1 : maxOptWidth ps + 1 ≤ (ps.length + 1) * (maxOptWidth ps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : ps.length * (maxOptWidth ps + 1) ≤ (ps.length + 1) * (maxOptWidth ps + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmul := mul_three_le (c := 7 * cN + 7 * cE + 15) h2
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro ps
    simp only [id_eq, encBool_apply, List.length_singleton]
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro ps
    simp only [encBool_apply, List.length_singleton]
    exact (by omega : 1 ≤ 2 * (maxOptWidth ps + 1 + 1)).trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInO_reverseOptRow :
    ComputableInOWithOutput (fun ps : List (Option Row) => ps.reverse)
      (encList (encSilentOption encRow)) (encList (encSilentOption encRow))
      (fun ps => (ps.length + 1) * ((ps.length + 1) * (maxOptWidth ps + 1)))
      (fun ps => (ps.length + 1) * (maxOptWidth ps + 1)) := by
  let encO := encSilentOption encRow
  let step : List (Option Row) → Option Row → List (Option Row) := fun acc o => o :: acc
  have hstep : ComputableInOWithOutput (fun p : List (Option Row) × Option Row => step p.1 p.2)
      (encProd (encList encO) encO) (encList encO)
      (fun p => (encProd (encList encO) encO p).length)
      (fun p => (encProd (encList encO) encO p).length) := by
    have h1 := ComputableInOWithOutput.snd (encList encO) encO
    have h2 := ComputableInOWithOutput.fst (encList encO) encO
    exact (ComputableInOWithOutput.cons' (enc := encO)).comp_linear (pairLin h1 h2)
  have hrev_eq : (fun ps : List (Option Row) => ps.foldl step []) = List.reverse := by
    funext ps
    have aux : ∀ (G acc : List (Option Row)), G.foldl step acc = G.reverse ++ acc := by
      intro G; induction G with
      | nil => intro acc; simp
      | cons o G ih => intro acc; simp [step, ih]
    simpa using aux ps []
  have hlen_state (ps : List (Option Row)) (i : ℕ) :
      (encList encO ((ps.take i).foldl step [])).length ≤ (encList encO ps).length := by
    have hrf := congrFun hrev_eq (ps.take i); rw [hrf]
    have hperm : (ps.take i).reverse.Perm (ps.take i) := List.reverse_perm _
    have hrevLen :
        (encList encO (ps.take i).reverse).length = (encList encO (ps.take i)).length := by
      simp only [encList_eq_flatMap, List.flatMap_def, List.length_flatten, List.map_map]
      exact (hperm.map _).sum_eq
    rw [hrevLen]
    have hsplit : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
    conv_rhs => rw [hsplit, encList_append, List.length_append]
    exact Nat.le_add_right _ _
  have hfold := ComputableInOWithOutput.foldl
    (encIn := encList encO) (encA := encO) (encB := encList encO) (encL := encList encO)
    (list := id) (init := fun _ => ([] : List (Option Row))) (step := step)
    ComputableInOWithOutput.id' (ComputableInOWithOutput.constZero []) hstep
    (R := fun ps => 3 * (encList encO ps).length + 2)
    (Q := fun ps => 3 * (encList encO ps).length + 2)
    (B := fun ps => (encList encO ps).length)
    (fun ps i hi => by
      simp only [id_eq] at hi ⊢
      have hs := hlen_state ps i; have ha := length_le_encList_of_mem encO (List.getElem_mem hi)
      simp only [length_encProd]; omega)
    (fun ps i hi => by
      simp only [id_eq] at hi ⊢
      have hs := hlen_state ps i; have ha := length_le_encList_of_mem encO (List.getElem_mem hi)
      simp only [length_encProd]; omega)
    (fun ps i _ => by simp only [id_eq]; exact hlen_state ps i)
  rw [show (fun x : List (Option Row) => (id x).foldl step []) = List.reverse from hrev_eq]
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
    dsimp only [id_eq]; omega
  · have hL : (encList encO ps).length ≤ 7 * ((ps.length + 1) * (maxOptWidth ps + 1)) :=
      length_encList_optRow_le_seven ps le_rfl
    have hA1 : 1 ≤ (ps.length + 1) * (maxOptWidth ps + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [id_eq]; omega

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
    have hcond := ComputableInOWithOutput.optionIsSome hp2
    have hrow := ComputableInOWithOutput.optionGetD ⟨[], false⟩ hp2
    have htail := computableInO_bitsTail.comp_linear (computableInO_rowCoeffs.comp_linear hrow)
    have hrhs := computableInO_rowRhs.comp_linear hrow
    have hdot := computableInO_listDot.comp_linear (pairLin htail hp1)
    have hbit := computableInO_xorBool.comp_linear (pairLin hrhs hdot)
    have hthen := computableInO_bitsCons.comp_linear (pairLin hbit hp1)
    have hfalse := ComputableInOWithOutput.constZero (encIn := encProd encBits encO)
      (encMid := encBool) false
    have hpairFalse : ComputableInOWithOutput (fun p : List Bool × Option Row => (false, p.1))
        (encProd encBits encO) (encProd encBool encBits)
        (fun p => (encProd encBits encO p).length)
        (fun p => (encProd encBits encO p).length) :=
      (hfalse.prod hp1).mono 2 (fun _ => by omega) (fun _ => by omega)
    have helse := computableInO_bitsCons.comp_linear hpairFalse
    have hite := (ComputableInOWithOutput.ite hcond hthen helse).of_enc_eq (g := next) fun p => by
      rcases p with ⟨sol, _ | r⟩ <;> rfl
    exact hite.mono 8 (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  obtain ⟨cN, hN, -⟩ := hnextO
  obtain ⟨cI, hI, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encList encO) (encMid := encBits) ([] : List Bool)
  obtain ⟨cE, hE, -⟩ := ComputableInOWithOutput.constZero
    (encIn := encProd encBits encO) (encMid := encUnit) ()
  obtain ⟨cF, hF, -⟩ := ComputableInOWithOutput.id' (encMid := encBits)
  have hSlen : ∀ (ps : List (Option Row)) (j : ℕ), j ≤ ps.length →
      (streamState ([] : List Bool) next ps j).length = j := by
    intro ps j hj
    have aux : ∀ (G : List (Option Row)) (acc : List Bool),
        (G.foldl (fun s a => next (s, a)) acc).length = acc.length + G.length := by
      intro G; induction G with
      | nil => intro acc; simp
      | cons o G ih =>
        intro acc
        have hn : (next (acc, o)).length = acc.length + 1 := by
          cases o <;> simp [next, backSubStep]
        rw [List.foldl_cons, ih, hn, List.length_cons]; omega
    rw [streamState, aux, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hj]
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_sum
    (g := fun ps : List (Option Row) =>
      ps.foldl (fun sol o => match o with | some p => backSubStep sol p | none => false :: sol) [])
    (encIn := encList encO) (encOut := encBits)
    (encA := encO) (encS := encBits) (encE := encUnit) (encF := encBits)
    frameValueReader (fun a => delimit (encO a)) (fun a => delimit_ne_nil (encO a))
    (fun a rest => read_frameValueReader (encO a) rest)
    id (fun ps => encList_eq_flatMap encO ps)
    hI hN hE hF
    (fun ps => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append,
        id_eq, streamState, List.take_length]; rfl)
    (roundCost := fun ps _ => (6 * cN + 6 * cE + 25) * (ps.length + maxOptWidth ps + 1))
    (sMax := fun ps => (6 * cN + 6 * cE + 25) * (ps.length + maxOptWidth ps + 1))
    (lMax := fun ps => ps.length + 2 * maxOptWidth ps + 3)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      have hs0 : (encBits (streamState [] next ps j)).length = j := by simpa using hSlen ps j hj.le
      have hs1 : (encBits (streamState [] next ps (j + 1))).length = j + 1 := by
        simpa using hSlen ps (j + 1) hj
      have ha : (encO ps[j]).length ≤ 2 * maxOptWidth ps + 3 :=
        length_optRow_le_maxOptWidth (List.getElem_mem hj)
      have hp : (encProd encBits encO (streamState [] next ps j, ps[j])).length ≤
          2 * ps.length + 2 * maxOptWidth ps + 4 := by simp only [length_encProd, hs0]; omega
      nlinarith)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      have hs0 : (encBits (streamState [] next ps j)).length = j := by simpa using hSlen ps j hj.le
      have ha : (encO ps[j]).length ≤ 2 * maxOptWidth ps + 3 :=
        length_optRow_le_maxOptWidth (List.getElem_mem hj)
      have hp : (encProd encBits encO (streamState [] next ps j, ps[j])).length ≤
          2 * ps.length + 2 * maxOptWidth ps + 4 := by simp only [length_encProd, hs0]; omega
      nlinarith)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢; have hs := hSlen ps j hj; simp only [encBits_apply]; omega)
    (fun ps j hj => by
      simp only [id_eq] at hj ⊢
      exact (length_optRow_le_maxOptWidth (List.getElem_mem hj)).trans (by omega))
  let K := 8 * cI + 2 * cF + 6 * cN + 6 * cE + 40
  refine ComputableInOWithOutput.of_bounds hc (c * K + 2) ?_ ?_ ?_
  · intro ps
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, id_eq]
    have hfin : (encBits (streamState [] next ps ps.length)).length = ps.length := by
      simpa using hSlen ps ps.length le_rfl
    have hL : (encList encO ps).length ≤
        7 * ((ps.length + 1) * (ps.length + maxOptWidth ps + 1)) :=
      length_encList_optRow_le_seven ps (W := ps.length + maxOptWidth ps) (by omega)
    set W := ps.length + maxOptWidth ps + 1
    set M := (ps.length + 1) * W
    have hW1 : W ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hpW : ps.length * W ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmul := mul_three_le (c := 6 * cN + 6 * cE + 25) hpW
    have hcI : cI * ((encList encO ps).length + 1) ≤ cI * (8 * (M + 1)) :=
      Nat.mul_le_mul_left cI (by omega)
    have hcF : cF * ((encBits (streamState [] next ps ps.length)).length + 1) ≤
        cF * (2 * (M + 1)) := Nat.mul_le_mul_left cF (by omega)
    have hK : K * (M + 1) =
        cI * (8 * (M + 1)) + cF * (2 * (M + 1)) + (6 * cN + 6 * cE + 25) * (M + 1) +
          15 * (M + 1) := by
      dsimp only [K]; ring
    have h2 : (6 * cN + 6 * cE + 25) * M ≤ (6 * cN + 6 * cE + 25) * (M + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h3 : (encList encO ps).length + (ps.length + 2 * maxOptWidth ps + 3) + 1 ≤
        15 * (M + 1) := by omega
    exact scale_le (by linarith)
  · intro ps
    simp only [id_eq]
    have hfin : (encBits (streamState [] next ps ps.length)).length = ps.length := by
      simpa using hSlen ps ps.length le_rfl
    exact scale_le (by dsimp only [K]; nlinarith)
  · intro ps
    have hfin : (streamState [] next ps ps.length).length = ps.length := hSlen ps ps.length le_rfl
    have hEq : (ps.foldl (fun sol o =>
        match o with | some p => backSubStep sol p | none => false :: sol) []).length =
        ps.length := by
      simpa [streamState, next] using hfin
    simp only [encBits_apply, hEq]
    exact (by omega : ps.length ≤ 2 * (ps.length + maxOptWidth ps + 1 + 1)).trans
      (Nat.mul_le_mul_right _ (by omega))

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
