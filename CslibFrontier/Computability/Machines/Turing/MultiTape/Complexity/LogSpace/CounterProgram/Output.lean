/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram

/-!
# Counter programs with output

A counter program (`Turing.CounterProgram`) emits bits with its `emit` instructions. This file
records what a run emits: `P.ReachesOut w Q s s' out` says that the program reaches `s'` from `s`
on the input `w`, passing only through configurations satisfying `Q`, and emits `out` on the way.
Reachability without emissions (`Turing.CounterProgram.Reaches`) through assignments, comparisons
and reads emits nothing (`Turing.CounterProgram.Reaches.reachesOut`). A counting loop
(`Turing.CounterProgram.forCode`) emits, in order, what its body emits for each value of the
counter (`Turing.CounterProgram.reachesOut_forCode`); a loop counting a run of `true` bits of the
input emits nothing (`Turing.CounterProgram.reachesOut_count`). A program that reaches a halt,
emitting the encoding of the value of a function, computes the function in logarithmic space if its
registers stay polynomially bounded (`Turing.CounterProgram.computableInLogSpace_of_reachesOut`):
this is the form of a logarithmic-space transducer.

## Main definitions

* `Turing.CounterProgram.Active`: the configurations at instructions other than halts, with
  bounded registers.
* `Turing.CounterProgram.ReachesOut`: reachability, with the bits emitted on the way.
* `Turing.CounterProgram.forCode`: the code of a counting loop.
* `Turing.CounterProgram.blocksCode`: a fixed list of blocks at successive labels.

## Main results

* `Turing.CounterProgram.reachesOut_blocksCode`: sequence block outputs and preserve an invariant.
* `Turing.CounterProgram.reachesOut_forCode`: a counting loop emits what its body emits for each
  value of the counter.
* `Turing.CounterProgram.reachesOut_forCode_emit`: a counting loop whose body emits a constant
  bit `bit` writes `List.replicate N bit`.
* `Turing.CounterProgram.reachesOut_nestedForCode_state`,
  `Turing.CounterProgram.reachesOut_nestedForCode`: nested counting loops over an `N × N` grid
  (optionally carrying bounded scratch state) emit the row-by-row concatenation of their body
  outputs.
* `Turing.CounterProgram.reachesOut_count`: a loop counting a run of `true` bits of the input.
* `Turing.CounterProgram.computableInLogSpace_of_reachesOut`: counter programs with output and
  polynomially bounded registers compute functions in logarithmic space.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.5][Sipser2013]
-/

@[expose] public section

namespace Turing

namespace CounterProgram

open Instr Expr

variable {P : CounterProgram} {w : List Bool}

variable (P) in
/-- The configurations at instructions other than halts, with all registers at most `B`. -/
def Active (B : ℕ) (s : Config) : Prop := (P.instr s.label).halts = false ∧ ∀ r ∈ s.regs, r ≤ B

variable (P w) in
/-- `P.ReachesOut w Q s s' out`: from `s`, the program reaches `s'` on the input `w`, every
configuration before `s'` satisfies `Q`, and the bits emitted before `s'` are `out`. -/
def ReachesOut (Q : Config → Prop) (s s' : Config) (out : List Bool) : Prop :=
  ∃ t, (P.step w)^[t] s = s' ∧ (∀ t' < t, Q ((P.step w)^[t'] s)) ∧
    out = ((List.range t).map fun i => P.emitted ((P.step w)^[i] s)).flatten

variable {Q : Config → Prop} {s s' s'' : Config} {out out' : List Bool}

namespace ReachesOut

theorem refl (s : Config) : P.ReachesOut w Q s s [] :=
  ⟨0, rfl, fun _ h => absurd h (by omega), rfl⟩

theorem trans (h : P.ReachesOut w Q s s' out) (h' : P.ReachesOut w Q s' s'' out') :
    P.ReachesOut w Q s s'' (out ++ out') := by
  obtain ⟨t, rfl, ht, rfl⟩ := h
  obtain ⟨t', rfl, ht', rfl⟩ := h'
  refine ⟨t' + t, by rw [Function.iterate_add_apply], fun u hu => ?_, ?_⟩
  · rcases lt_or_ge u t with hlt | hge
    · exact ht u hlt
    · have := ht' (u - t) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hge] at this
  · rw [Nat.add_comm t' t, List.range_add, List.map_append, List.flatten_append, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [Nat.add_comm t i, Function.iterate_add_apply]

theorem head (hs : Q s) (h : P.ReachesOut w Q (P.step w s) s' out) :
    P.ReachesOut w Q s s' (P.emitted s ++ out) :=
  (show P.ReachesOut w Q s (P.step w s) (P.emitted s) from
    ⟨1, rfl, fun t ht => by rw [show t = 0 by omega]; exact hs, by simp⟩).trans h

theorem mono {Q' : Config → Prop} (h : P.ReachesOut w Q s s' out) (hQ : ∀ s, Q s → Q' s) :
    P.ReachesOut w Q' s s' out :=
  let ⟨t, ht, hQt, hout⟩ := h
  ⟨t, ht, fun u hu => hQ _ (hQt u hu), hout⟩

theorem of_eq (h : P.ReachesOut w Q s s' out) (h' : out = out') : P.ReachesOut w Q s s' out' :=
  h' ▸ h

end ReachesOut

/-- Concatenate fixed blocks, placing each after the declared lengths of its predecessors. -/
def blocksCode {α : Type*} (code : α → ℕ → List Instr) (len : α → ℕ) :
    ℕ → List α → List Instr
  | _, [] => []
  | b, x :: xs => code x b ++ blocksCode code len (b + len x) xs

/-- The length of a sequence of blocks is the sum of their declared lengths. -/
theorem length_blocksCode {α : Type*} (code : α → ℕ → List Instr) (len : α → ℕ)
    (hlen : ∀ x b, (code x b).length = len x) :
    ∀ b xs, (blocksCode code len b xs).length = (xs.map len).sum
  | _, [] => rfl
  | b, x :: xs => by
    rw [blocksCode, List.length_append, hlen, length_blocksCode code len hlen,
      List.map_cons, List.sum_cons]

/-- A fixed list of blocks emits their words in order and preserves a register invariant.
Each block's actual length must agree with its declared length at every starting label.
Sequencing inserts no transitions between the supplied block runs. The empty list has a
zero-step run; a zero-length block still requires its own reachability proof. -/
theorem reachesOut_blocksCode {α : Type*} (code : α → ℕ → List Instr) (len : α → ℕ)
    (hlen : ∀ x b, (code x b).length = len x) (out : α → List Bool)
    (Inv : List ℕ → Prop) {xs : List α}
    (hblock : ∀ x ∈ xs, ∀ b regs, P.CodeAt b (code x b) → Inv regs →
      ∃ regs', P.ReachesOut w Q ⟨b, regs⟩ ⟨b + len x, regs'⟩ (out x) ∧ Inv regs')
    (b : ℕ) (regs : List ℕ) (hcode : P.CodeAt b (blocksCode code len b xs))
    (hInv : Inv regs) :
    ∃ regs', P.ReachesOut w Q ⟨b, regs⟩ ⟨b + (xs.map len).sum, regs'⟩
      (xs.flatMap out) ∧ Inv regs' := by
  induction xs generalizing b regs with
  | nil => exact ⟨regs, by simpa using ReachesOut.refl _, hInv⟩
  | cons x xs ih =>
    rw [blocksCode, codeAt_append, hlen] at hcode
    obtain ⟨regs₁, hr₁, hI₁⟩ := hblock x List.mem_cons_self b regs hcode.1 hInv
    obtain ⟨regs₂, hr₂, hI₂⟩ := ih
      (fun y hy => hblock y (List.mem_cons_of_mem _ hy)) _ regs₁ hcode.2 hI₁
    refine ⟨regs₂, ?_, hI₂⟩
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, List.flatMap_cons]
    exact hr₁.trans hr₂

/-- Reachability through assignments, comparisons and reads emits nothing. -/
theorem Reaches.reachesOut {B : ℕ} (h : P.Reaches w (P.Running B) s s') :
    P.ReachesOut w (P.Active B) s s' [] := by
  obtain ⟨t, rfl, ht⟩ := h
  refine ⟨t, rfl, fun u hu => ⟨?_, (ht u hu).2⟩, ?_⟩
  · have := (ht u hu).1
    revert this
    cases P.instr ((P.step w)^[u] s).label <;> simp [IsStep, Instr.halts]
  · symm
    simp only [List.flatten_eq_nil_iff, List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    have := (ht i hi).1
    simp only [emitted]
    revert this
    cases P.instr ((P.step w)^[i] s).label <;> simp [IsStep, Instr.emitted]

variable {B : ℕ} {regs : List ℕ}

/-- Four values bounded by `B`, in the form `∀ r ∈ regs, r ≤ B` in which the stepping lemmas take
the bound on the registers of a four-register program. -/
theorem forall_mem_four_le {a₀ a₁ a₂ a₃ : ℕ} (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B)
    (h₃ : a₃ ≤ B) : ∀ r ∈ [a₀, a₁, a₂, a₃], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem ReachesOut.assign {c i : ℕ} {e : Expr} {next : ℕ} (hc : P.instr c = .assign i e next)
    (hB : ∀ r ∈ regs, r ≤ B)
    (h : P.ReachesOut w (P.Active B) ⟨next, regs.set i (e.eval regs)⟩ s' out) :
    P.ReachesOut w (P.Active B) ⟨c, regs⟩ s' out := by
  have := ReachesOut.head (Q := P.Active B) (s := ⟨c, regs⟩) ⟨by rw [hc]; rfl, hB⟩
    (by rwa [P.step_assign w hc])
  simpa [emitted, hc, Instr.emitted] using this

theorem ReachesOut.lt {c : ℕ} {x y : Expr} {yes no : ℕ} (hc : P.instr c = .lt x y yes no)
    (hB : ∀ r ∈ regs, r ≤ B)
    (h : P.ReachesOut w (P.Active B) ⟨if x.eval regs < y.eval regs then yes else no, regs⟩ s'
      out) :
    P.ReachesOut w (P.Active B) ⟨c, regs⟩ s' out := by
  have := ReachesOut.head (Q := P.Active B) (s := ⟨c, regs⟩) ⟨by rw [hc]; rfl, hB⟩
    (by rwa [P.step_lt w hc])
  simpa [emitted, hc, Instr.emitted] using this

theorem ReachesOut.read {c : ℕ} {e : Expr} {onTrue onFalse onEnd : ℕ}
    (hc : P.instr c = .read e onTrue onFalse onEnd) (hB : ∀ r ∈ regs, r ≤ B)
    (h : P.ReachesOut w (P.Active B) ⟨readLabel onTrue onFalse onEnd w[e.eval regs]?, regs⟩ s'
      out) :
    P.ReachesOut w (P.Active B) ⟨c, regs⟩ s' out := by
  have := ReachesOut.head (Q := P.Active B) (s := ⟨c, regs⟩) ⟨by rw [hc]; rfl, hB⟩
    (by rwa [P.step_read w hc])
  simpa [emitted, hc, Instr.emitted] using this

theorem step_emit {s : Config} {b : Bool} {next : ℕ} (h : P.instr s.label = .emit b next) :
    P.step w s = ⟨next, s.regs⟩ := by
  have : P.halted s = false := by simp [halted, h, Instr.halts]
  simp [step, QueryMachine.step, toQueryMachine, this, exec, h, Instr.exec]

theorem ReachesOut.emit {c : ℕ} {b : Bool} {next : ℕ} (hc : P.instr c = .emit b next)
    (hB : ∀ r ∈ regs, r ≤ B) (h : P.ReachesOut w (P.Active B) ⟨next, regs⟩ s' out) :
    P.ReachesOut w (P.Active B) ⟨c, regs⟩ s' (b :: out) := by
  have := ReachesOut.head (Q := P.Active B) (s := ⟨c, regs⟩) ⟨by rw [hc]; rfl, hB⟩
    (by rwa [step_emit (s := ⟨c, regs⟩) hc])
  simpa [emitted, hc, Instr.emitted] using this

/-! ### Counting loops -/

/-- The code of a counting loop, placed at the label `b`: register `u` counts from `0` while its
value is less than that of `bound`, running the body at `body` for each value; the body continues
at `b + 2`, and the loop exits to `exit`. -/
def forCode (b u : ℕ) (bound : Expr) (body exit : ℕ) : List Instr :=
  [.assign u (const 0) (b + 1),
   .lt (reg u) bound body exit,
   .assign u (add (reg u) (const 1)) (b + 1)]

/-- **A counting loop emits what its body emits for each value of the counter.** The invariant
`Inv k` holds of the registers when the counter has the value `k`; it fixes the value `N` of the
bound and keeps the registers at most `B`. If the body, run on registers satisfying `Inv k` for
`k < N`, continues at `b + 2` with the counter unchanged, emitting `o k`, and the incremented
registers satisfy `Inv (k + 1)`, then the loop exits with registers satisfying `Inv N`, emitting
`o 0 ++ ⋯ ++ o (N - 1)`. -/
theorem reachesOut_forCode {b u body exit N : ℕ} {bound : Expr}
    (hP : P.CodeAt b (forCode b u bound body exit)) (Inv : ℕ → List ℕ → Prop)
    (o : ℕ → List Bool) (hNB : N ≤ B)
    (hInv : ∀ k regs, Inv k regs →
      regs.getD u 0 = k ∧ bound.eval regs = N ∧ u < regs.length ∧ ∀ r ∈ regs, r ≤ B)
    (hbody : ∀ k < N, ∀ regs, Inv k regs → ∃ regs',
      P.ReachesOut w (P.Active B) ⟨body, regs⟩ ⟨b + 2, regs'⟩ (o k) ∧ regs'.getD u 0 = k ∧
        (∀ r ∈ regs', r ≤ B) ∧ Inv (k + 1) (regs'.set u (k + 1)))
    (regs : List ℕ) (hB : ∀ r ∈ regs, r ≤ B) (h0 : Inv 0 (regs.set u 0)) :
    ∃ regs', P.ReachesOut w (P.Active B) ⟨b, regs⟩ ⟨exit, regs'⟩ ((List.range N).flatMap o) ∧
      Inv N regs' := by
  simp only [forCode, codeAt_cons] at hP
  obtain ⟨h₀, h₁, h₂, -⟩ := hP
  rw [show b + 1 + 1 = b + 2 by omega] at h₂
  have loop : ∀ e k regs, N - k = e → k ≤ N → Inv k regs → ∃ regs',
      P.ReachesOut w (P.Active B) ⟨b + 1, regs⟩ ⟨exit, regs'⟩
        ((List.range' k (N - k)).flatMap o) ∧ Inv N regs' := by
    intro e
    induction e with
    | zero =>
      intro k regs he hk hinv
      obtain ⟨hu, hN, -, hB'⟩ := hInv k regs hinv
      have hkN : k = N := by omega
      subst hkN
      refine ⟨regs, ReachesOut.lt h₁ hB' ?_, hinv⟩
      simp only [eval_reg, hu, hN, lt_irrefl, ↓reduceIte, Nat.sub_self, List.range'_zero,
        List.flatMap_nil]
      exact ReachesOut.refl _
    | succ e ih =>
      intro k regs he hk hinv
      obtain ⟨hu, hN, hlen, hB'⟩ := hInv k regs hinv
      have hkN : k < N := by omega
      obtain ⟨regs₁, hreach₁, hu₁, hB₁, hinv₁⟩ := hbody k hkN regs hinv
      obtain ⟨regs₂, hreach₂, hinv₂⟩ := ih (k + 1) (regs₁.set u (k + 1)) (by omega) hkN hinv₁
      refine ⟨regs₂, ?_, hinv₂⟩
      rw [show N - k = (N - (k + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
      refine ReachesOut.lt h₁ hB' ?_
      simp only [eval_reg, hu, hN, hkN, ↓reduceIte]
      refine hreach₁.trans (ReachesOut.assign h₂ hB₁ ?_)
      simp only [eval_add, eval_reg, eval_const, hu₁]
      exact hreach₂
  obtain ⟨regs', hreach, hinv⟩ := loop N 0 (regs.set u 0) (by omega) (Nat.zero_le _) h0
  refine ⟨regs', ReachesOut.assign h₀ hB ?_, hinv⟩
  rw [List.range_eq_range']
  simpa using hreach

private theorem lt_length_of_getD_set {u : ℕ} (f : ℕ → List ℕ)
    (hget : ∀ k, (f k).getD u 0 = k) (hset : ∀ k k', (f k).set u k' = f k') (k : ℕ) :
    u < (f k).length := by
  have h1 : u < (f 1).length := by
    by_contra h
    have h0 := hget 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)] at h0
    cases h0
  simpa only [← hset 1 k, List.length_set] using h1

private theorem bound_le_of_getD_set {u N : ℕ} (f : ℕ → List ℕ)
    (hget : ∀ k, (f k).getD u 0 = k) (hset : ∀ k k', (f k).set u k' = f k')
    (hreg : ∀ r ∈ f N, r ≤ B) : N ≤ B := by
  have hmem : (f N).getD u 0 ∈ f N := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt_length_of_getD_set f hget hset N), Option.getD_some]
    exact List.getElem_mem _
  rw [hget N] at hmem
  exact hreg _ hmem

/-- **A counting loop emitting a constant bit**: a loop at `b` over register `u` whose body at
`body` emits `bit` and returns to `b + 2` writes `List.replicate N bit` and exits at `exit`. -/
theorem reachesOut_forCode_emit {b u body exit N : ℕ} {bound : Expr} {bit : Bool}
    (mkRegs : ℕ → List ℕ)
    (hcode : P.CodeAt b (forCode b u bound body exit))
    (hbody : P.instr body = emit bit (b + 2))
    (hget : ∀ k, (mkRegs k).getD u 0 = k)
    (hset : ∀ k k', (mkRegs k).set u k' = mkRegs k')
    (hN : ∀ k, bound.eval (mkRegs k) = N)
    (hreg : ∀ {k}, k ≤ N → ∀ z ∈ mkRegs k, z ≤ B)
    {k₀ : ℕ} (hk₀ : ∀ z ∈ mkRegs k₀, z ≤ B) :
    P.ReachesOut w (P.Active B) ⟨b, mkRegs k₀⟩ ⟨exit, mkRegs N⟩ (List.replicate N bit) := by
  have hNB : N ≤ B := bound_le_of_getD_set mkRegs hget hset (hreg le_rfl)
  obtain ⟨_, hreach, rfl, -⟩ := reachesOut_forCode (w := w) (B := B) (N := N)
    (o := fun _ => [bit]) hcode (fun k regs => regs = mkRegs k ∧ k ≤ N) hNB
    (by
      rintro k _ ⟨rfl, hk⟩
      exact ⟨hget k, hN k, lt_length_of_getD_set mkRegs hget hset k, hreg hk⟩)
    (by
      rintro k hk _ ⟨rfl, -⟩
      exact ⟨_, ReachesOut.emit hbody (hreg hk.le) (ReachesOut.refl _), hget k, hreg hk.le,
        hset k (k + 1), by omega⟩)
    (mkRegs k₀) hk₀ ⟨hset k₀ 0, Nat.zero_le _⟩
  simpa only [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] using hreach

/-- **Nested `forCode` loops over an `N × N` grid with scratch state**: an outer loop at `b₁` over
register `u₁` running an inner loop at `b₂` over register `u₂` whose body at `body` returns to
`b₂ + 2` while updating scratch state `y : S` (preserving `PS y`) and emitting `o r c`, emits
`(List.range N).flatMap fun r => (List.range N).flatMap (o r)` and exits at `exit`. -/
theorem reachesOut_nestedForCode_state {S : Type*} {PS : S → Prop} {b₁ b₂ u₁ u₂ body exit N : ℕ}
    {bound : Expr} (mkRegs : ℕ → ℕ → S → List ℕ) (o : ℕ → ℕ → List Bool)
    (hcode₁ : P.CodeAt b₁ (forCode b₁ u₁ bound b₂ exit))
    (hcode₂ : P.CodeAt b₂ (forCode b₂ u₂ bound body (b₁ + 2)))
    (hget₁ : ∀ r c y, (mkRegs r c y).getD u₁ 0 = r)
    (hset₁ : ∀ r c y r', (mkRegs r c y).set u₁ r' = mkRegs r' c y)
    (hget₂ : ∀ r c y, (mkRegs r c y).getD u₂ 0 = c)
    (hset₂ : ∀ r c y c', (mkRegs r c y).set u₂ c' = mkRegs r c' y)
    (hN : ∀ r c y, bound.eval (mkRegs r c y) = N)
    (hreg : ∀ {r c y}, r ≤ N → c ≤ N → PS y → ∀ z ∈ mkRegs r c y, z ≤ B)
    (hbody : ∀ r < N, ∀ c < N, ∀ y, PS y → ∃ y', PS y' ∧
      P.ReachesOut w (P.Active B) ⟨body, mkRegs r c y⟩ ⟨b₂ + 2, mkRegs r c y'⟩ (o r c))
    {r₀ : ℕ} {y₀ : S} (hy₀ : PS y₀) (hr₀ : ∀ z ∈ mkRegs r₀ 0 y₀, z ≤ B) :
    ∃ regs, P.ReachesOut w (P.Active B) ⟨b₁, mkRegs r₀ 0 y₀⟩ ⟨exit, regs⟩
      ((List.range N).flatMap fun r => (List.range N).flatMap (o r)) ∧
      ∀ x ∈ regs, x ≤ B := by
  have hlen₁ (r c y) : u₁ < (mkRegs r c y).length :=
    lt_length_of_getD_set (fun r' => mkRegs r' c y) (fun r' => hget₁ r' c y)
      (fun r₁ r₂ => hset₁ r₁ c y r₂) r
  have hlen₂ (r c y) : u₂ < (mkRegs r c y).length :=
    lt_length_of_getD_set (fun c' => mkRegs r c' y) (fun c' => hget₂ r c' y)
      (fun c₁ c₂ => hset₂ r c₁ y c₂) c
  have hNB : N ≤ B := bound_le_of_getD_set (fun r => mkRegs r 0 y₀)
    (fun r => hget₁ r 0 y₀) (fun r₁ r₂ => hset₁ r₁ 0 y₀ r₂) (hreg le_rfl (Nat.zero_le _) hy₀)
  obtain ⟨regs, hreach, x, y, rfl, -, hx, hy⟩ := reachesOut_forCode (w := w) (B := B) (N := N)
    (o := fun r => (List.range N).flatMap (o r)) hcode₁
    (fun r regs => ∃ x y, regs = mkRegs r x y ∧ r ≤ N ∧ x ≤ N ∧ PS y) hNB
    (by
      rintro r _ ⟨x, y, rfl, hr, hx, hy⟩
      exact ⟨hget₁ r x y, hN r x y, hlen₁ r x y, hreg hr hx hy⟩)
    (by
      rintro r hr _ ⟨x, y, rfl, -, hx, hy⟩
      obtain ⟨_, hreach, y', rfl, -, hy'⟩ := reachesOut_forCode (w := w) (B := B) (N := N)
        (o := o r) hcode₂ (fun c regs => ∃ y, regs = mkRegs r c y ∧ c ≤ N ∧ PS y) hNB
        (by
          rintro c _ ⟨y, rfl, hc, hy⟩
          exact ⟨hget₂ r c y, hN r c y, hlen₂ r c y, hreg hr.le hc hy⟩)
        (by
          rintro c hc _ ⟨y, rfl, -, hy⟩
          obtain ⟨y', hy', hreach⟩ := hbody r hr c hc y hy
          exact ⟨_, hreach, hget₂ r c y', hreg hr.le hc.le hy', y', hset₂ r c y' (c + 1),
            by omega, hy'⟩)
        (mkRegs r x y) (hreg hr.le hx hy) ⟨y, hset₂ r x y 0, Nat.zero_le _, hy⟩
      exact ⟨_, hreach, hget₁ r N y', hreg hr.le le_rfl hy', N, y', hset₁ r N y' (r + 1),
        by omega, le_rfl, hy'⟩)
    (mkRegs r₀ 0 y₀) hr₀ ⟨0, y₀, hset₁ r₀ 0 y₀ 0, Nat.zero_le _, Nat.zero_le _, hy₀⟩
  exact ⟨_, hreach, hreg le_rfl hx hy⟩

/-- **Nested `forCode` loops over an `N × N` grid**: an outer loop at `b₁` over register `u₁`
running an inner loop at `b₂` over register `u₂` whose body at `body` returns to `b₂ + 2` while
preserving `mkRegs r c` and emitting `o r c`, emits
`(List.range N).flatMap fun r => (List.range N).flatMap (o r)` and exits at `exit`. -/
theorem reachesOut_nestedForCode {b₁ b₂ u₁ u₂ body exit N : ℕ} {bound : Expr}
    (mkRegs : ℕ → ℕ → List ℕ) (o : ℕ → ℕ → List Bool)
    (hcode₁ : P.CodeAt b₁ (forCode b₁ u₁ bound b₂ exit))
    (hcode₂ : P.CodeAt b₂ (forCode b₂ u₂ bound body (b₁ + 2)))
    (hget₁ : ∀ r c, (mkRegs r c).getD u₁ 0 = r)
    (hset₁ : ∀ r c r', (mkRegs r c).set u₁ r' = mkRegs r' c)
    (hget₂ : ∀ r c, (mkRegs r c).getD u₂ 0 = c)
    (hset₂ : ∀ r c c', (mkRegs r c).set u₂ c' = mkRegs r c')
    (hN : ∀ r c, bound.eval (mkRegs r c) = N)
    (hreg : ∀ {r c}, r ≤ N → c ≤ N → ∀ z ∈ mkRegs r c, z ≤ B)
    (hbody : ∀ r < N, ∀ c < N,
      P.ReachesOut w (P.Active B) ⟨body, mkRegs r c⟩ ⟨b₂ + 2, mkRegs r c⟩ (o r c))
    {r₀ : ℕ} (hr₀ : ∀ z ∈ mkRegs r₀ 0, z ≤ B) :
    ∃ regs, P.ReachesOut w (P.Active B) ⟨b₁, mkRegs r₀ 0⟩ ⟨exit, regs⟩
      ((List.range N).flatMap fun r => (List.range N).flatMap (o r)) ∧
      ∀ x ∈ regs, x ≤ B :=
  reachesOut_nestedForCode_state (PS := fun _ : Unit => True) (fun r c _ => mkRegs r c) o
    hcode₁ hcode₂ (fun r c _ => hget₁ r c) (fun r c _ => hset₁ r c)
    (fun r c _ => hget₂ r c) (fun r c _ => hset₂ r c) (fun r c _ => hN r c)
    (fun hr hc _ => hreg hr hc) (fun r hr c hc _ _ => ⟨(), trivial, hbody r hr c hc⟩)
    (y₀ := ()) trivial hr₀

/-- **A read-and-count loop.** Label `c` reads the input at `e`; on `true`, label `c + 1`
increments register `u` and returns to `c`, and on anything else the loop exits to `exit`. The
registers `ρ j` are those after `j` increments. If the read is `true` exactly below `n` on the
registers `ρ j`, then from any `ρ j` with `j ≤ n` the loop exits with the registers `ρ n`, emitting
nothing. -/
theorem reachesOut_count {c u exit n : ℕ} {e : Expr} (ρ : ℕ → List ℕ)
    (hc : P.instr c = read e (c + 1) exit exit)
    (hc' : P.instr (c + 1) = assign u (add (reg u) (const 1)) c)
    (hρ : ∀ j < n, (ρ j).set u ((add (reg u) (const 1)).eval (ρ j)) = ρ (j + 1))
    (hB : ∀ j ≤ n, ∀ r ∈ ρ j, r ≤ B) (htrue : ∀ j < n, w[e.eval (ρ j)]? = some true)
    (hend : w[e.eval (ρ n)]? ≠ some true) :
    ∀ j ≤ n, P.ReachesOut w (P.Active B) ⟨c, ρ j⟩ ⟨exit, ρ n⟩ [] := by
  intro j hj
  induction h : n - j generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    refine ReachesOut.read hc (hB j hj) ?_
    have hexit : readLabel (c + 1) exit exit w[e.eval (ρ j)]? = exit := by
      match hw : w[e.eval (ρ j)]? with
      | none => rfl
      | some false => rfl
      | some true => exact absurd hw hend
    rw [hexit]
    exact ReachesOut.refl _
  | succ _ ih =>
    refine ReachesOut.read hc (hB j hj) ?_
    rw [htrue j (by omega)]
    refine ReachesOut.assign hc' (hB j hj) ?_
    rw [hρ j (by omega)]
    exact ih (j + 1) (by omega) (by omega)

/-! ### Logarithmic space -/

/-- **Counter programs with output run in logarithmic space.** If on every encoded input `enc a`
the program reaches a halting instruction with final word `fin`, passing only through
configurations at other instructions with registers at most `(n + 1) ^ d`, where `n` is the
length of the input, if the bits emitted on the way followed by `fin` are `encOut (f a)`, and if
the registers of the halting configuration are at most `(n + 1) ^ d` too, then `f` is computable
in logarithmic space. -/
theorem computableInLogSpace_of_reachesOut (P : CounterProgram) {α β : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} (d : ℕ)
    (h : ∀ a, ∃ s out fin, P.ReachesOut (enc a) (P.Active (((enc a).length + 1) ^ d)) P.init s out ∧
      P.instr s.label = .halt fin ∧ encOut (f a) = out ++ fin ∧
      ∀ r ∈ s.regs, r ≤ ((enc a).length + 1) ^ d) :
    MultiTapeTM.ComputableInLogSpace f enc encOut := by
  choose s out fin hs using h
  choose t ht hpre hout using fun a => (hs a).1
  have hrun (a : α) (u : ℕ) : P.run (enc a) u = (P.step (enc a))^[u] P.init := rfl
  refine P.computableInLogSpace t (fun a => ?_) (fun a u hu => ?_) (fun a => ?_)
    ⟨d, fun a u hu => ?_⟩
  · rw [hrun, ht, halted, (hs a).2.1]
    rfl
  · rw [hrun]
    exact (hpre a u hu).1
  · rw [(hs a).2.2.1,
      P.toQueryMachine.output_eq_of_not_halted _ (fun i hi => (hpre a i hi).1), hout a]
    change _ = _ ++ P.finish ((P.step (enc a))^[t a] P.init)
    rw [ht, finish, (hs a).2.1]
    rfl
  · rcases lt_or_eq_of_le hu with hlt | rfl
    · exact (hpre a u hlt).2
    · rw [hrun, ht]
      exact (hs a).2.2.2

end CounterProgram

end Turing
