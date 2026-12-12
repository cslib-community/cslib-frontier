/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
public import CslibFrontier.Computability.Circuit.Boolean.DepthTime
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Shared De Morgan full-adder and carry-save gate kit for uniform TCⁱ / ACⁱ[q] compilation

Lightweight gate-primitive module for uniform TCⁱ, ACⁱ[q], and NC circuit compilers:

## Main definitions

* `Cslib.Circuits.Boolean.UniformTC.fullAdderGate`: closed-form 15-gate 1-bit De Morgan full adder.
* `Cslib.Circuits.Boolean.UniformTC.traceWordVal`: unsigned `w`-bit word read from a circuit trace.

## Main results

* `Cslib.Circuits.Boolean.getD_evalCode_const`, `Cslib.Circuits.Boolean.getD_evalCode_not`,
  `Cslib.Circuits.Boolean.getD_evalCode_and`, `Cslib.Circuits.Boolean.getD_evalCode_or`,
  `Cslib.Circuits.Boolean.getD_wireDepthsCode_const`,
  `Cslib.Circuits.Boolean.getD_wireDepthsCode_not`,
  `Cslib.Circuits.Boolean.getD_wireDepthsCode_and`,
  `Cslib.Circuits.Boolean.getD_wireDepthsCode_or`: single-gate De Morgan trace and depth getters.
* `Cslib.Circuits.Boolean.UniformTC.fullAdderGate_wf`,
  `Cslib.Circuits.Boolean.UniformTC.eval_fullAdderGate`,
  `Cslib.Circuits.Boolean.UniformTC.depth_fullAdderGate`: well-formedness, exact evaluation, and
  depth bounds for `fullAdderGate`.
* `Cslib.Circuits.Boolean.UniformTC.traceWordVal_eq_zero`,
  `Cslib.Circuits.Boolean.UniformTC.traceWordVal_bit0`,
  `Cslib.Circuits.Boolean.UniformTC.traceWordVal_csa42_mod`: carry-save word-value lemmas including
  the 4-to-2 CSA reduction step modulo `2 ^ w`.
-/

public section

namespace Cslib.Circuits.Boolean

/-! ### Single-gate De Morgan trace and depth getters -/

/-- A constant gate at index `j` writes `b` to trace wire `n + j`. -/
theorem getD_evalCode_const {n j : ℕ} {b : Bool} {x : List Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature x.length 0 gs)
    (hx : x.length = n) (hget : gs[j]? = some (.const b, [])) :
    (evalCode interpretation false x gs).getD (n + j) false = b := by
  have h := getD_evalCode interpretation false x hwf hget
  rwa [hx] at h

/-- A negation gate at index `j` writes `!tr[a]` to trace wire `n + j`. -/
theorem getD_evalCode_not {n j a : ℕ} {x : List Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature x.length 0 gs)
    (hx : x.length = n) (hget : gs[j]? = some (.not, [a])) :
    (evalCode interpretation false x gs).getD (n + j) false =
      !(evalCode interpretation false x gs).getD a false := by
  have h := getD_evalCode interpretation false x hwf hget
  rwa [hx] at h

/-- A conjunction gate at index `j` writes `tr[a] && tr[b]` to trace wire `n + j`. -/
theorem getD_evalCode_and {n j a b : ℕ} {x : List Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature x.length 0 gs)
    (hx : x.length = n) (hget : gs[j]? = some (.and, [a, b])) :
    (evalCode interpretation false x gs).getD (n + j) false =
      ((evalCode interpretation false x gs).getD a false &&
        (evalCode interpretation false x gs).getD b false) := by
  have h := getD_evalCode interpretation false x hwf hget
  rwa [hx] at h

/-- A disjunction gate at index `j` writes `tr[a] || tr[b]` to trace wire `n + j`. -/
theorem getD_evalCode_or {n j a b : ℕ} {x : List Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature x.length 0 gs)
    (hx : x.length = n) (hget : gs[j]? = some (.or, [a, b])) :
    (evalCode interpretation false x gs).getD (n + j) false =
      ((evalCode interpretation false x gs).getD a false ||
        (evalCode interpretation false x gs).getD b false) := by
  have h := getD_evalCode interpretation false x hwf hget
  rwa [hx] at h

private theorem depthInterpretation_unary (values : Fin (signature.Arity Op.not) → ℕ) :
    depthInterpretation (σ := signature) 1 Op.not values = values 0 + 1 := by
  simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
  rfl

private theorem depthInterpretation_bin {op : Op} (h : signature.Arity op = 2)
    (values : Fin (signature.Arity op) → ℕ) :
    depthInterpretation (σ := signature) 1 op values =
      max (values ⟨0, by omega⟩) (values ⟨1, by omega⟩) + 1 := by
  cases op with
  | const _ => cases h
  | not => cases h
  | and | or =>
    simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
    rfl

/-- A constant gate at index `j` has wire depth `1` at `n + j`. -/
theorem getD_wireDepthsCode_const {n j : ℕ} {b : Bool} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hget : gs[j]? = some (.const b, [])) :
    (wireDepthsCode n gs).getD (n + j) 0 = 1 := by
  have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using hwf) hget
  rw [List.length_replicate] at h
  exact h

/-- A negation gate at index `j` has wire depth `wd[a] + 1` at `n + j`. -/
theorem getD_wireDepthsCode_not {n j a : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hget : gs[j]? = some (.not, [a])) :
    (wireDepthsCode n gs).getD (n + j) 0 = (wireDepthsCode n gs).getD a 0 + 1 := by
  have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using hwf) hget
  rw [List.length_replicate] at h
  exact h.trans (depthInterpretation_unary _)

/-- A conjunction gate at index `j` has wire depth `max wd[a] wd[b] + 1` at `n + j`. -/
theorem getD_wireDepthsCode_and {n j a b : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hget : gs[j]? = some (.and, [a, b])) :
    (wireDepthsCode n gs).getD (n + j) 0 =
      max ((wireDepthsCode n gs).getD a 0) ((wireDepthsCode n gs).getD b 0) + 1 := by
  have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using hwf) hget
  rw [List.length_replicate] at h
  exact h.trans (depthInterpretation_bin rfl _)

/-- A disjunction gate at index `j` has wire depth `max wd[a] wd[b] + 1` at `n + j`. -/
theorem getD_wireDepthsCode_or {n j a b : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hget : gs[j]? = some (.or, [a, b])) :
    (wireDepthsCode n gs).getD (n + j) 0 =
      max ((wireDepthsCode n gs).getD a 0) ((wireDepthsCode n gs).getD b 0) + 1 := by
  have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using hwf) hget
  rw [List.length_replicate] at h
  exact h.trans (depthInterpretation_bin rfl _)

namespace UniformTC

/-! ### 15-gate 1-bit full adder primitive -/

/-- Closed-form 15-gate De Morgan 1-bit full adder at base wire `baseA` on earlier wires `a, b, c`:
offset `9` outputs `(a ^^ b) ^^ c` (depth `≤ max(a,b,c) + 6`) and offset `14` outputs
`maj3 a b c` (depth `≤ max(a,b,c) + 3`). -/
@[expose] def fullAdderGate (baseA a b c : ℕ) : ℕ → Op × List ℕ
  | 0 => (.not, [a])
  | 1 => (.not, [b])
  | 2 => (.and, [a, baseA + 1])
  | 3 => (.and, [baseA, b])
  | 4 => (.or, [baseA + 2, baseA + 3])
  | 5 => (.not, [baseA + 4])
  | 6 => (.not, [c])
  | 7 => (.and, [baseA + 4, baseA + 6])
  | 8 => (.and, [baseA + 5, c])
  | 9 => (.or, [baseA + 7, baseA + 8])
  | 10 => (.and, [a, b])
  | 11 => (.and, [a, c])
  | 12 => (.and, [b, c])
  | 13 => (.or, [baseA + 11, baseA + 12])
  | _ => (.or, [baseA + 10, baseA + 13])

/-- Every gate `off < 15` of `fullAdderGate baseA a b c` has valid arity and earlier input wires. -/
theorem fullAdderGate_wf {baseA a b c off : ℕ}
    (ha : a < baseA) (hb : b < baseA) (hc : c < baseA) (hoff : off < 15) :
    let g := fullAdderGate baseA a b c off
    g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < baseA + off := by
  have : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 ∨
      off = 8 ∨ off = 9 ∨ off = 10 ∨ off = 11 ∨ off = 12 ∨ off = 13 ∨ off = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    exact ⟨rfl, fun w hw => by
      simp only [fullAdderGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega⟩

/-- Exact trace evaluation of `fullAdderGate`: offset `9` computes `(a ^^ b) ^^ c` and offset `14`
computes `maj3 a b c`. -/
theorem eval_fullAdderGate {n baseA a b c : ℕ} {x : List Bool}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature x.length 0 gs)
    (hx : x.length = n) (hbase : n ≤ baseA)
    (hget : ∀ off < 15, gs[baseA - n + off]? = some (fullAdderGate baseA a b c off)) :
    let tr := evalCode interpretation false x gs
    tr.getD (baseA + 9) false =
      ((tr.getD a false ^^ tr.getD b false) ^^ tr.getD c false) ∧
    tr.getD (baseA + 14) false =
      maj3 (tr.getD a false) (tr.getD b false) (tr.getD c false) := by
  intro tr
  have hnot (off u : ℕ) (hoff : off < 15) (heq : fullAdderGate baseA a b c off = (.not, [u])) :
      tr.getD (baseA + off) false = !tr.getD u false := by
    have h := getD_evalCode_not hwf hx (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have hand (off u v : ℕ) (hoff : off < 15)
      (heq : fullAdderGate baseA a b c off = (.and, [u, v])) :
      tr.getD (baseA + off) false = (tr.getD u false && tr.getD v false) := by
    have h := getD_evalCode_and hwf hx (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have hor (off u v : ℕ) (hoff : off < 15)
      (heq : fullAdderGate baseA a b c off = (.or, [u, v])) :
      tr.getD (baseA + off) false = (tr.getD u false || tr.getD v false) := by
    have h := getD_evalCode_or hwf hx (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have h0 : tr.getD baseA false = !tr.getD a false := by
    simpa only [add_zero] using hnot 0 a (by decide) rfl
  have h1 := hnot 1 b (by decide) rfl
  have h2 := hand 2 a (baseA + 1) (by decide) rfl
  have h3 := hand 3 baseA b (by decide) rfl
  have h4 := hor 4 (baseA + 2) (baseA + 3) (by decide) rfl
  have h5 := hnot 5 (baseA + 4) (by decide) rfl
  have h6 := hnot 6 c (by decide) rfl
  have h7 := hand 7 (baseA + 4) (baseA + 6) (by decide) rfl
  have h8 := hand 8 (baseA + 5) c (by decide) rfl
  have h9 := hor 9 (baseA + 7) (baseA + 8) (by decide) rfl
  have h10 := hand 10 a b (by decide) rfl
  have h11 := hand 11 a c (by decide) rfl
  have h12 := hand 12 b c (by decide) rfl
  have h13 := hor 13 (baseA + 11) (baseA + 12) (by decide) rfl
  have h14 := hor 14 (baseA + 10) (baseA + 13) (by decide) rfl
  constructor
  · rw [h9, h7, h8, h5, h6, h4, h2, h3, h0, h1]
    cases tr.getD a false <;> cases tr.getD b false <;> cases tr.getD c false <;> rfl
  · rw [h14, h10, h13, h11, h12, maj3]

/-- Wire depth bounds for `fullAdderGate`: offset `9` adds at most `6` and offset `14` adds at
most `3` over `max(wd[a], wd[b], wd[c])`. -/
theorem depth_fullAdderGate {n baseA a b c : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hbase : n ≤ baseA)
    (hget : ∀ off < 15, gs[baseA - n + off]? = some (fullAdderGate baseA a b c off)) :
    let wd := wireDepthsCode n gs
    wd.getD (baseA + 9) 0 ≤ max (max (wd.getD a 0) (wd.getD b 0)) (wd.getD c 0) + 6 ∧
    wd.getD (baseA + 14) 0 ≤ max (max (wd.getD a 0) (wd.getD b 0)) (wd.getD c 0) + 3 := by
  intro wd
  have hnot (off u : ℕ) (hoff : off < 15) (heq : fullAdderGate baseA a b c off = (.not, [u])) :
      wd.getD (baseA + off) 0 = wd.getD u 0 + 1 := by
    have h := getD_wireDepthsCode_not hwf (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have hand (off u v : ℕ) (hoff : off < 15)
      (heq : fullAdderGate baseA a b c off = (.and, [u, v])) :
      wd.getD (baseA + off) 0 = max (wd.getD u 0) (wd.getD v 0) + 1 := by
    have h := getD_wireDepthsCode_and hwf (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have hor (off u v : ℕ) (hoff : off < 15)
      (heq : fullAdderGate baseA a b c off = (.or, [u, v])) :
      wd.getD (baseA + off) 0 = max (wd.getD u 0) (wd.getD v 0) + 1 := by
    have h := getD_wireDepthsCode_or hwf (heq ▸ hget off hoff)
    rwa [show n + (baseA - n + off) = baseA + off by omega] at h
  have h0 : wd.getD baseA 0 = wd.getD a 0 + 1 := by
    simpa only [add_zero] using hnot 0 a (by decide) rfl
  have h1 := hnot 1 b (by decide) rfl
  have h2 := hand 2 a (baseA + 1) (by decide) rfl
  have h3 := hand 3 baseA b (by decide) rfl
  have h4 := hor 4 (baseA + 2) (baseA + 3) (by decide) rfl
  have h5 := hnot 5 (baseA + 4) (by decide) rfl
  have h6 := hnot 6 c (by decide) rfl
  have h7 := hand 7 (baseA + 4) (baseA + 6) (by decide) rfl
  have h8 := hand 8 (baseA + 5) c (by decide) rfl
  have h9 := hor 9 (baseA + 7) (baseA + 8) (by decide) rfl
  have h10 := hand 10 a b (by decide) rfl
  have h11 := hand 11 a c (by decide) rfl
  have h12 := hand 12 b c (by decide) rfl
  have h13 := hor 13 (baseA + 11) (baseA + 12) (by decide) rfl
  have h14 := hor 14 (baseA + 10) (baseA + 13) (by decide) rfl
  omega

/-! ### Binary word-value and carry-save trace helpers -/

/-- Unsigned `w`-bit integer read from a circuit trace `tr` at wire positions
`wire 0, …, wire (w - 1)`. -/
@[expose] def traceWordVal (tr : List Bool) (w : ℕ) (wire : ℕ → ℕ) : ℕ :=
  (BitString.equivFin w fun b : Fin w => tr.getD (wire b.val) false : ℕ)

/-- If every wire `wire b` (`b < w`) evaluates to `false`, the trace word value is `0`. -/
theorem traceWordVal_eq_zero {tr : List Bool} {w : ℕ} {wire : ℕ → ℕ}
    (h : ∀ b < w, tr.getD (wire b) false = false) :
    traceWordVal tr w wire = 0 := by
  have hbits : (fun b : Fin w => tr.getD (wire b.val) false) = fun _ => false :=
    funext fun b => h b.val b.isLt
  dsimp only [traceWordVal]; rw [hbits]; exact BitString.val_equivFin_false w

/-- If every bit above position `0` is `false` and `0 < w`, `traceWordVal` equals bit `0`. -/
theorem traceWordVal_bit0 {tr : List Bool} {w : ℕ} {wire : ℕ → ℕ} (hw : 0 < w)
    (hhi : ∀ b < w, b ≠ 0 → tr.getD (wire b) false = false) :
    traceWordVal tr w wire = (tr.getD (wire 0) false).toNat := by
  dsimp only [traceWordVal]
  rw [BitString.val_equivFin_eq_sum, Finset.sum_eq_single ⟨0, hw⟩]
  · simp only [pow_zero, mul_one]
  · intro b _ hb
    rw [hhi b.val b.isLt (fun h => hb (Fin.ext h))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One 4-to-2 carry-save adder tree node over a circuit trace `tr` of word width `w`:
two full-adder layers (`s1, c1` then `s2, c2`, with carries shifted left by one bit and bit `0`
tied to `false`) preserve the sum modulo `2 ^ w`. -/
theorem traceWordVal_csa42_mod {tr : List Bool} {w : ℕ}
    {a1 b1 a2 b2 s1 c1 s2 c2 out0 out1 : ℕ → ℕ}
    (hlay0 : ∀ b < w,
      tr.getD (s1 b) false =
        ((tr.getD (a1 b) false ^^ tr.getD (b1 b) false) ^^ tr.getD (a2 b) false) ∧
      tr.getD (c1 b) false =
        maj3 (tr.getD (a1 b) false) (tr.getD (b1 b) false) (tr.getD (a2 b) false))
    (hlay1 : ∀ b < w,
      tr.getD (s2 b) false =
        ((tr.getD (s1 b) false ^^ (if b = 0 then false else tr.getD (c1 (b - 1)) false)) ^^
          tr.getD (b2 b) false) ∧
      tr.getD (c2 b) false =
        maj3 (tr.getD (s1 b) false) (if b = 0 then false else tr.getD (c1 (b - 1)) false)
          (tr.getD (b2 b) false))
    (hout0 : ∀ b < w, tr.getD (out0 b) false = tr.getD (s2 b) false)
    (hout1 : ∀ b < w,
      tr.getD (out1 b) false = if b = 0 then false else tr.getD (c2 (b - 1)) false) :
    (traceWordVal tr w out0 + traceWordVal tr w out1) % 2 ^ w =
      ((traceWordVal tr w a1 + traceWordVal tr w b1) +
        (traceWordVal tr w a2 + traceWordVal tr w b2)) % 2 ^ w := by
  let rd (f : ℕ → ℕ) : BitString w := fun b => tr.getD (f b.val) false
  let C1 : BitString w := fun b => if b.val = 0 then false else tr.getD (c1 (b.val - 1)) false
  have hS1 : rd s1 = csaSum (rd a1) (rd b1) (rd a2) := funext fun b => (hlay0 b.val b.isLt).1
  have hC1 : C1 = csaCarry (rd a1) (rd b1) (rd a2) := funext fun b => by
    dsimp only [C1, csaCarry, rd]
    split_ifs with hb0 hpos hpos <;> first | omega | rfl | exact (hlay0 (b.val - 1) (by omega)).2
  have hO0 : rd out0 = csaSum (rd s1) C1 (rd b2) :=
    funext fun b => (hout0 b.val b.isLt).trans (hlay1 b.val b.isLt).1
  have hO1 : rd out1 = csaCarry (rd s1) C1 (rd b2) := funext fun b => by
    dsimp only [csaCarry, rd]
    rw [hout1 b.val b.isLt]
    split_ifs with hb0 hpos hpos <;> first | omega | rfl | exact (hlay1 (b.val - 1) (by omega)).2
  dsimp only [traceWordVal]
  change ((BitString.equivFin w (rd out0) : ℕ) + (BitString.equivFin w (rd out1) : ℕ)) % 2 ^ w =
    (((BitString.equivFin w (rd a1) : ℕ) + (BitString.equivFin w (rd b1) : ℕ)) +
      ((BitString.equivFin w (rd a2) : ℕ) + (BitString.equivFin w (rd b2) : ℕ))) % 2 ^ w
  rw [hO0, hO1, val_csaSum_add_val_csaCarry_mod, hS1, hC1,
    Nat.add_mod ((BitString.equivFin w _ : ℕ) + _),
    val_csaSum_add_val_csaCarry_mod, ← Nat.add_mod, Nat.add_assoc]

end UniformTC

end Cslib.Circuits.Boolean
