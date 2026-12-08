/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output

/-!
# Reading the header of an encoded connectivity instance

Logarithmic-space reductions from directed `s`–`t` connectivity read the unary header
`1^n 0 1^s 0 1^t 0` of the encoding `Cslib.Complexity.encSTCON` into three registers before
they read the adjacency matrix by address. `Cslib.Complexity.STCONInstance.headerCode` is that
code, for counter programs with output, and `Cslib.Complexity.STCONInstance.reachesOut_headerCode`
says that it stores `n`, `s` and `t` in the registers `0`, `1` and `2`, emitting nothing.

## Main definitions

* `Cslib.Complexity.STCONInstance.headerCode`: the code reading the header.

## Main results

* `Cslib.Complexity.STCONInstance.reachesOut_headerCode`: the header is read into the registers
  `0`, `1` and `2`.
* `Cslib.Complexity.STCONInstance.regs_le`: the registers `[n, s, t, r, c]` of such a writer are
  bounded once `n`, the row and the column are.
* `Cslib.Complexity.reachesOut_nestedForCode`: nested `forCode` loops running over an `N × N` grid
  emit the row-by-row concatenation of their body outputs.
-/

@[expose] public section

namespace Cslib.Complexity

namespace STCONInstance

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Instr
  _root_.Turing.CounterProgram.Expr

/-- **The code reading the header**, placed at the label `b`: it counts the three unary blocks
into the registers `0`, `1` and `2`, which start at `0`, and continues at `b + 6`. -/
def headerCode (b : ℕ) : List Instr :=
  [read (reg 0) (b + 1) (b + 2) (b + 2),
   assign 0 (add (reg 0) (const 1)) b,
   read (add (add (reg 0) (const 1)) (reg 1)) (b + 3) (b + 4) (b + 4),
   assign 1 (add (reg 1) (const 1)) (b + 2),
   read (add (add (add (add (reg 0) (const 1)) (reg 1)) (const 1)) (reg 2)) (b + 5) (b + 6)
     (b + 6),
   assign 2 (add (reg 2) (const 1)) (b + 4)]

variable (I : STCONInstance) {P : CounterProgram} {B : ℕ}

/-- **The registers `[n, s, t, r, c]` of a writer are bounded** by `B` once `n`, the row `r` and
the column `c` are, since the terminals are below `n`. -/
theorem regs_le {r c : ℕ} (hn : I.n ≤ B) (hr : r ≤ B) (hc : c ≤ B) :
    ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c], x ≤ B := by
  have := I.s.isLt
  have := I.t.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **The header is read**: from the registers `0, 0, 0` followed by `rest`, the code stores `n`,
`s` and `t` in the registers `0`, `1` and `2`, emitting nothing, while every register stays at
most `B`. -/
theorem reachesOut_headerCode {b : ℕ} (hP : P.CodeAt b (headerCode b)) {rest : List ℕ}
    (hB : I.n ≤ B) (hrest : ∀ r ∈ rest, r ≤ B) :
    P.ReachesOut I.encode (P.Active B) (b, 0 :: 0 :: 0 :: rest)
      (b + 6, I.n :: I.s :: I.t :: rest) [] := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hi (i : ℕ) (h : i < 6) := hP i (by simpa [headerCode] using h)
  have hbd {x y z : ℕ} (hx : x ≤ I.n) (hy : y ≤ I.n) (hz : z ≤ I.n) :
      ∀ r ∈ x :: y :: z :: rest, r ≤ B := by
    simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, hrest⟩ <;> omega
  have hn := reachesOut_count (w := I.encode) (B := B) (n := I.n) (u := 0) (c := b)
    (fun j => j :: 0 :: 0 :: rest) (hi 0 (by omega)) (hi 1 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd hj (by omega) (by omega))
    (fun j hj => by simp [I.getElem?_encode_n hj.le, hj])
    (by simp [I.getElem?_encode_n le_rfl]) 0 (Nat.zero_le _)
  have hs' := reachesOut_count (w := I.encode) (B := B) (n := I.s) (u := 1) (c := b + 2)
    (fun j => I.n :: j :: 0 :: rest) (hi 2 (by omega)) (hi 3 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd le_rfl (by omega) (by omega))
    (fun j hj => by simp [I.getElem?_encode_s hj.le, hj])
    (by simp [I.getElem?_encode_s le_rfl]) 0 (Nat.zero_le _)
  have ht' := reachesOut_count (w := I.encode) (B := B) (n := I.t) (u := 2) (c := b + 2 + 2)
    (fun j => I.n :: I.s :: j :: rest) (hi 4 (by omega)) (hi 5 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd le_rfl (by omega) (by omega))
    (fun j hj => by simp [I.getElem?_encode_t hj.le, hj])
    (by simp [I.getElem?_encode_t le_rfl]) 0 (Nat.zero_le _)
  exact (hn.trans (hs'.trans ht')).of_eq rfl

end STCONInstance

open _root_.Turing _root_.Turing.CounterProgram in
/-- **Nested `forCode` loops over an `N × N` grid**: an outer loop at `b₁` over register `u₁`
running an inner loop at `b₂` over register `u₂` whose body at `body` returns to `b₂ + 2` while
preserving `mkRegs r c` and emitting `o r c`, emits
`(List.range N).flatMap fun r => (List.range N).flatMap (o r)` and exits at `exit`. -/
theorem reachesOut_nestedForCode {P : CounterProgram} {w : List Bool}
    {B b₁ b₂ u₁ u₂ body exit N : ℕ} {bound : Expr} (mkRegs : ℕ → ℕ → List ℕ)
    (o : ℕ → ℕ → List Bool)
    (hcode₁ : P.CodeAt b₁ (forCode b₁ u₁ bound b₂ exit))
    (hcode₂ : P.CodeAt b₂ (forCode b₂ u₂ bound body (b₁ + 2)))
    (hNB : N ≤ B)
    (hget₁ : ∀ r c, (mkRegs r c).getD u₁ 0 = r)
    (hset₁ : ∀ r c r', (mkRegs r c).set u₁ r' = mkRegs r' c)
    (hget₂ : ∀ r c, (mkRegs r c).getD u₂ 0 = c)
    (hset₂ : ∀ r c c', (mkRegs r c).set u₂ c' = mkRegs r c')
    (hlen₁ : ∀ r c, u₁ < (mkRegs r c).length)
    (hlen₂ : ∀ r c, u₂ < (mkRegs r c).length)
    (hN : ∀ r c, bound.eval (mkRegs r c) = N)
    (hreg : ∀ {r c}, r ≤ N → c ≤ N → ∀ z ∈ mkRegs r c, z ≤ B)
    (hbody : ∀ r < N, ∀ c < N,
      P.ReachesOut w (P.Active B) (body, mkRegs r c) (b₂ + 2, mkRegs r c) (o r c))
    {r₀ : ℕ} (hr₀ : ∀ z ∈ mkRegs r₀ 0, z ≤ B) :
    ∃ regs, P.ReachesOut w (P.Active B) (b₁, mkRegs r₀ 0) (exit, regs)
      ((List.range N).flatMap fun r => (List.range N).flatMap (o r)) ∧
      ∀ x ∈ regs, x ≤ B := by
  obtain ⟨regs, hreach, x, rfl, -, hx⟩ := reachesOut_forCode (w := w) (B := B) (N := N)
    (o := fun r => (List.range N).flatMap (o r)) hcode₁
    (fun r regs => ∃ x, regs = mkRegs r x ∧ r ≤ N ∧ x ≤ N) hNB
    (by
      rintro r _ ⟨x, rfl, hr, hx⟩
      exact ⟨hget₁ r x, hN r x, hlen₁ r x, hreg hr hx⟩)
    (by
      rintro r hr _ ⟨x, rfl, -, hx⟩
      obtain ⟨_, hreach, rfl, -⟩ := reachesOut_forCode (w := w) (B := B) (N := N) (o := o r) hcode₂
        (fun c regs => regs = mkRegs r c ∧ c ≤ N) hNB
        (by
          rintro c _ ⟨rfl, hc⟩
          exact ⟨hget₂ r c, hN r c, hlen₂ r c, hreg hr.le hc⟩)
        (by
          rintro c hc _ ⟨rfl, -⟩
          exact ⟨_, hbody r hr c hc, hget₂ r c, hreg hr.le hc.le, hset₂ r c (c + 1), by omega⟩)
        (mkRegs r x) (hreg hr.le hx) ⟨hset₂ r x 0, Nat.zero_le _⟩
      exact ⟨_, hreach, hget₁ r N, hreg hr.le le_rfl, N, hset₁ r N (r + 1), by omega, le_rfl⟩)
    (mkRegs r₀ 0) hr₀ ⟨0, hset₁ r₀ 0 0, Nat.zero_le _, Nat.zero_le _⟩
  exact ⟨_, hreach, hreg le_rfl hx⟩

end Cslib.Complexity
