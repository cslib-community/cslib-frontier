/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Undirected s–t connectivity in `L/poly` via Universal Traversal Sequences (AKLLR 1979)

This module gives the direct Aleliunas–Karp–Lipton–Lovász–Rackoff [AleliunasEtAl1979] proof that
undirected `s`–`t` connectivity belongs to **`L/poly`**, bypassing Reingold's deterministic
log-space algorithm (`USTCON_mem_L`) entirely:

1. **Polynomial-length unary-port UTS advice (`utsDeg`, `utsAdviceLen`, `encodePortSeq`,
   `utsAdvice`):**
   For input bit-length `m`, set `d := Nat.sqrt m + 2`, so every `USTCONInstance` of encoded length
   `m` satisfies `I.n ≤ d`. Taking a component-universal traversal sequence `σ : List (Fin d)` from
   `exists_componentUniversalTraversalSequence d d`, encoding each port `p : Fin d` in unary as
   `1^p 0` (`≤ d` bits), and padding with trailing `false` bits yields a non-uniform advice string
   `utsAdvice m` of exact polynomially bounded length
   `utsAdviceLen m := 8 * d ^ 6 * (Nat.clog 2 (d * d + 2) + 1)`.
2. **Deterministic log-space traversal verifier (`utsWalkProgram`, `runAdviceWalk`):**
   A fixed 8-register `Turing.CounterProgram` reads
   `encProd encBits encBits (adv, x) = frame adv ++ x`,
   parses and validates that `x` is a well-formed `encUSTCON I` (positive `n`, `s < n`, `t < n`,
   symmetric zero-diagonal `n × n` adjacency matrix, exact length), and streams the unary ports of
   `adv` to walk `I.toRotationMap d hd` from `I.s`, accepting if and only if `I.t` is visited.
   Every register stays at most the input length, placing the verifier language in
   `L (encProd encBits encBits)` via `Turing.CounterProgram.computableInLogSpace_of_reaches`.
3. **Direct `USTCON ∈ L/poly` (`USTCON_mem_LWithAdvice_of_universalTraversal`,
   `USTCON_image_mem_LPoly_of_universalTraversal`):**
   Combining the component-UTS characterization
   `USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS` with the log-space verifier proves
   `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen` and hence `encUSTCON '' USTCON ∈ LPoly`.

Note: This proves the AKLLR non-uniform containment for undirected connectivity (`USTCON ∈ L/poly`)
directly from universal traversal sequences; the general randomized log-space advice inclusions
`RL ⊆ L/poly` and `BPL ⊆ L/poly` remain open in this library.

## Main definitions

* `Cslib.Complexity.utsDeg`, `Cslib.Complexity.utsAdviceLen`: degree parameter and exact
  polynomially bounded advice-length schedule for unary-encoded UTS advice.
* `Cslib.Complexity.encodePortSeq`: unary `1^p 0` bit encoding of a port-label sequence.
* `Cslib.Complexity.runAdviceWalk`: pure functional semantics of the unary-port advice walk on a
  `USTCONInstance`.

## Main results

* `Cslib.Complexity.polynomiallyBounded_utsAdviceLen`: `utsAdviceLen` is polynomially bounded.
* `Cslib.Complexity.USTCON_mem_LWithAdvice_of_universalTraversal`:
  `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen`.
* `Cslib.Complexity.USTCON_image_mem_LPoly_of_universalTraversal`:
  **`USTCON ∈ L/poly`** proved directly from polynomial-length Universal Traversal Sequences
  [AleliunasEtAl1979].

## References

* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*][AleliunasEtAl1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 21.4][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Turing CounterProgram Instr Expr MultiTapeTM

/-! ### Part 1: Unary port encoding, advice schedule, and pure walk semantics -/

/-- Degree parameter `d(m) := Nat.sqrt m + 2` for `USTCON` inputs of encoded length `m`. -/
@[expose] def utsDeg (m : ℕ) : ℕ :=
  Nat.sqrt m + 2

/-- Exact advice bit-length schedule for unary-encoded component-universal traversal sequences
at input bit-length `m`. -/
@[expose] def utsAdviceLen (m : ℕ) : ℕ :=
  8 * utsDeg m ^ 6 * (Nat.clog 2 (utsDeg m * utsDeg m + 2) + 1)

/-- Unary bit encoding of a port-label sequence `σ : List (Fin d)`: each port `p` is written as
`p` ones followed by a single `false` delimiter (`p + 1 ≤ d` bits). -/
@[expose] def encodePortSeq {d : ℕ} (σ : List (Fin d)) : List Bool :=
  σ.flatMap fun p => List.replicate p.val true ++ [false]

theorem length_encodePortSeq_le {d : ℕ} (σ : List (Fin d)) :
    (encodePortSeq σ).length ≤ σ.length * d := by
  induction σ with
  | nil => simp [encodePortSeq]
  | cons p tl ih =>
    simp only [encodePortSeq, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_mul, one_mul] at ih ⊢
    have hp : p.val + 1 ≤ d := p.isLt
    omega

/-- `utsAdviceLen` is polynomially bounded in the input bit-length `m`. -/
theorem polynomiallyBounded_utsAdviceLen : PolynomiallyBounded utsAdviceLen := by
  have hdeg : PolynomiallyBounded utsDeg := by
    refine PolynomiallyBounded.of_forall_le 2 1 fun m => ?_
    have hsq : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
    dsimp only [utsDeg]
    rw [pow_one]
    omega
  have harg : PolynomiallyBounded fun m => utsDeg m * utsDeg m + 2 :=
    (hdeg.mul hdeg).add (PolynomiallyBounded.const 2)
  have hclog : PolynomiallyBounded fun m => Nat.clog 2 (utsDeg m * utsDeg m + 2) + 1 :=
    (polynomiallyBounded_clog_two harg).add (PolynomiallyBounded.const 1)
  have hpow : PolynomiallyBounded fun m => 8 * utsDeg m ^ 6 :=
    (PolynomiallyBounded.const 8).mul (hdeg.pow 6)
  exact hpow.mul hclog

/-- Every `USTCONInstance` has `I.n ≤ utsDeg I.encode.length`. -/
theorem USTCONInstance.n_le_utsDeg_length (I : USTCONInstance) :
    I.n ≤ utsDeg I.encode.length := by
  have hlen : I.encode.length = I.n + I.s + I.t + 3 + I.n * I.n := I.toSTCONInstance.length_encode
  have hsq : I.n * I.n ≤ I.encode.length := by omega
  have hle : I.n ≤ Nat.sqrt I.encode.length := Nat.le_sqrt.mpr hsq
  dsimp only [utsDeg]
  omega

/-- Pure functional semantics of the unary-port advice walk on `I : USTCONInstance`, starting at
vertex `v` with current port accumulator `p` and remaining advice bits `adv`. -/
@[expose] def runAdviceWalk (I : USTCONInstance) : ℕ → ℕ → List Bool → Bool
  | v, p, adv =>
    if v = I.t.val then true
    else
      match adv with
      | [] => false
      | true :: rest => runAdviceWalk I v (p + 1) rest
      | false :: rest =>
        let v' :=
          if hp : p < I.n then
            if hv : v < I.n then
              if I.adj ⟨v, hv⟩ ⟨p, hp⟩ then p else v
            else v
          else v
        runAdviceWalk I v' 0 rest

/-- **Soundness of `runAdviceWalk`**: for any advice bitstring `adv`, accepting from any vertex
reachable from `I.s` implies `I ∈ USTCON`. -/
theorem runAdviceWalk_sound (I : USTCONInstance) :
    ∀ (adv : List Bool) (v p : ℕ) (hv : v < I.n),
      I.graph.Reachable I.s ⟨v, hv⟩ →
      runAdviceWalk I v p adv = true →
      I ∈ USTCON
  | adv, v, p, hv, hreach, hacc => by
    unfold runAdviceWalk at hacc
    by_cases hvt : v = I.t.val
    · have hveq : (⟨v, hv⟩ : Fin I.n) = I.t := Fin.ext hvt
      change I.graph.Reachable I.s I.t
      rwa [← hveq]
    · simp only [hvt, ↓reduceIte] at hacc
      cases adv with
      | nil => cases hacc
      | cons b rest =>
        cases b with
        | true => exact runAdviceWalk_sound I rest v (p + 1) hv hreach hacc
        | false =>
          dsimp only at hacc
          by_cases hp : p < I.n
          · simp only [hp, ↓reduceDIte, hv] at hacc
            by_cases hadj : I.adj ⟨v, hv⟩ ⟨p, hp⟩ = true
            · simp only [hadj, ↓reduceIte] at hacc
              exact runAdviceWalk_sound I rest p 0 hp
                (hreach.trans (SimpleGraph.Adj.reachable hadj)) hacc
            · have hf : I.adj ⟨v, hv⟩ ⟨p, hp⟩ = false := Bool.eq_false_iff.mpr hadj
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hacc
              exact runAdviceWalk_sound I rest v 0 hv hreach hacc
          · simp only [hp, ↓reduceDIte] at hacc
            exact runAdviceWalk_sound I rest v 0 hv hreach hacc

private theorem runAdviceWalk_replicate_true (I : USTCONInstance) (v : ℕ) (hvt : v ≠ I.t.val) :
    ∀ (k p : ℕ) (rest : List Bool),
      runAdviceWalk I v p (List.replicate k true ++ rest) = runAdviceWalk I v (p + k) rest
  | 0, p, rest => by simp
  | k + 1, p, rest => by
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold runAdviceWalk
    simp only [hvt, ↓reduceIte]
    rw [runAdviceWalk_replicate_true I v hvt k (p + 1) rest,
      show p + 1 + k = p + (k + 1) by omega]

/-- **Completeness of `runAdviceWalk`**: if walking `σ : List (Fin d)` on `I.toRotationMap d hd`
from `v` reaches `I.t`, then `runAdviceWalk` accepts `encodePortSeq σ ++ pad` for any trailing
padding `pad`. -/
theorem runAdviceWalk_complete_of_walkAt (I : USTCONInstance) {d : ℕ} (hd : I.n ≤ d)
    (pad : List Bool) :
    ∀ (σ : List (Fin d)) (v : Fin I.n),
      (∃ i ≤ σ.length, (I.toRotationMap d hd).walkAt (v,
          fun j : Fin σ.length => σ[j.val]) i = I.t) →
      runAdviceWalk I v.val 0 (encodePortSeq σ ++ pad) = true
  | [], v, ⟨i, hi, hit⟩ => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hvt : v = I.t := hit
    unfold runAdviceWalk
    simp [hvt]
  | q :: tl, v, ⟨i, hi, hit⟩ => by
    by_cases hvt : v.val = I.t.val
    · unfold runAdviceWalk; simp [hvt]
    · cases i with
      | zero =>
        have : v = I.t := hit
        exact absurd (congrArg Fin.val this) hvt
      | succ i =>
        have hi' : i ≤ tl.length := by simp at hi; omega
        have hstep_walk : ∀ m ≤ tl.length,
            (I.toRotationMap d hd).walkAt
              (v, fun j : Fin (q :: tl).length => (q :: tl)[j.val]) (m + 1) =
            (I.toRotationMap d hd).walkAt
              ((I.toRotationMap d hd).neighbor v q, fun j : Fin tl.length => tl[j.val]) m := by
          intro m hm
          induction m with
          | zero =>
            rw [(I.toRotationMap d hd).walkAt_succ_of_lt _ (by simp)]
            rfl
          | succ m ihm =>
            have hlt1 : m + 1 < (q :: tl).length := by simp; omega
            have hlt2 : m < tl.length := by omega
            rw [(I.toRotationMap d hd).walkAt_succ_of_lt _ hlt1,
              (I.toRotationMap d hd).walkAt_succ_of_lt _ hlt2, ihm hlt2.le]
            rfl
        rw [hstep_walk i hi'] at hit
        simp only [encodePortSeq, List.flatMap_cons, List.append_assoc]
        rw [runAdviceWalk_replicate_true I v.val hvt q.val 0, Nat.zero_add]
        conv_lhs => unfold runAdviceWalk
        simp only [hvt, ↓reduceIte, List.cons_append]
        have hnext_val :
            (if hp : q.val < I.n then
              if hv : v.val < I.n then
                if I.adj ⟨v.val, hv⟩ ⟨q.val, hp⟩ then q.val else v.val
              else v.val
            else v.val) = ((I.toRotationMap d hd).neighbor v q).val := by
          rw [USTCONInstance.neighbor_toRotationMap]
          by_cases hp : q.val < I.n
          · simp only [hp, ↓reduceDIte, v.isLt, Fin.eta]
            cases I.adj v ⟨q.val, hp⟩ <;> rfl
          · simp only [hp, ↓reduceDIte]
        rw [hnext_val]
        exact runAdviceWalk_complete_of_walkAt I hd pad tl
          ((I.toRotationMap d hd).neighbor v q) ⟨i, hi', hit⟩

/-- Non-uniform UTS advice string at input bit-length `m`, padded with `false` to exact length
`utsAdviceLen m`. -/
private noncomputable def utsAdvice (m : ℕ) : List Bool :=
  let d := utsDeg m
  let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  encodePortSeq σ ++ List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false

private theorem length_utsAdvice (m : ℕ) : (utsAdvice m).length = utsAdviceLen m := by
  let d := utsDeg m
  let hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
  let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  have hlen_le : (encodePortSeq σ).length ≤ utsAdviceLen m := by
    have h1 := length_encodePortSeq_le σ
    have h2 : σ.length ≤ 8 * d ^ 2 * d ^ 3 * (Nat.clog 2 (d * d + 2) + 1) := hspec.1
    calc (encodePortSeq σ).length
        ≤ σ.length * d := h1
      _ ≤ (8 * d ^ 2 * d ^ 3 * (Nat.clog 2 (d * d + 2) + 1)) * d := Nat.mul_le_mul_right d h2
      _ = 8 * d ^ 6 * (Nat.clog 2 (d * d + 2) + 1) := by ring
  change (encodePortSeq σ ++
      List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false).length = utsAdviceLen m
  rw [List.length_append, List.length_replicate]
  omega

private theorem mem_USTCON_iff_runAdviceWalk_utsAdvice (I : USTCONInstance) :
    I ∈ USTCON ↔ runAdviceWalk I I.s.val 0 (utsAdvice I.encode.length) = true := by
  constructor
  · intro hI
    let m := I.encode.length
    let d := utsDeg m
    let hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
    let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
    have hnd : I.n ≤ d := I.n_le_utsDeg_length
    have hwalk := (I.mem_USTCON_iff_exists_walkAt_of_componentUTS hnd
      (fun k hk => hspec.2 k (hk.trans hnd))).mp hI
    exact runAdviceWalk_complete_of_walkAt I hnd
      (List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false) σ I.s hwalk
  · intro hacc
    exact runAdviceWalk_sound I (utsAdvice I.encode.length) I.s.val 0 I.s.isLt
      (SimpleGraph.Reachable.refl I.s) hacc

/-! ### Part 2: Deterministic log-space counter program verifier for `(adv, x)` -/

/-- The decider language evaluated by `utsWalkProgram`: `true` iff `p.2 = encUSTCON I` for a
`USTCONInstance` `I` on which `runAdviceWalk I I.s 0 p.1 = true`. -/
private noncomputable def utsDecider (p : List Bool × List Bool) : Bool :=
  open Classical in
  if h : ∃ I : USTCONInstance, p.2 = encUSTCON I then
    runAdviceWalk h.choose h.choose.s.val 0 p.1
  else
    false

private def xOffExpr : Expr :=
  add (mul (const 2) (reg 0)) (const 1)

private def matEntryExpr (a b : Expr) : Expr :=
  add (reg 7) (add (mul a (reg 1)) b)

/-- Eight-register deterministic log-space counter program deciding `utsDecider` on
`encProd encBits encBits (adv, x) = frame adv ++ x`.
Registers: `0 = advLen`, `1 = n`, `2 = s`, `3 = t`, `4 = u / v`, `5 = w / j`, `6 = p`, `7 = hdr`. -/
private def utsWalkProgram : CounterProgram where
  code :=
    [read (mul (const 2) (reg 0)) 1 2 35,
     assign 0 (add (reg 0) (const 1)) 0,
     read (add xOffExpr (reg 1)) 3 4 35,
     assign 1 (add (reg 1) (const 1)) 2,
     lt (const 0) (reg 1) 5 35,
     read (add (add xOffExpr (add (reg 1) (const 1))) (reg 2)) 6 7 35,
     assign 2 (add (reg 2) (const 1)) 5,
     lt (reg 2) (reg 1) 8 35,
     read (add (add xOffExpr (add (add (reg 1) (reg 2)) (const 2))) (reg 3)) 9 10 35,
     assign 3 (add (reg 3) (const 1)) 8,
     lt (reg 3) (reg 1) 11 35,
     assign 7 (add xOffExpr (add (add (add (reg 1) (reg 2)) (reg 3)) (const 3))) 12,
     lt (reg 4) (reg 1) 13 21,
     assign 5 (const 0) 14,
     lt (reg 5) (reg 1) 15 20,
     read (matEntryExpr (reg 4) (reg 5)) 16 18 35,
     lt (const 0) (eqB (reg 4) (reg 5)) 35 17,
     read (matEntryExpr (reg 5) (reg 4)) 19 35 35,
     read (matEntryExpr (reg 5) (reg 4)) 35 19 35,
     assign 5 (add (reg 5) (const 1)) 14,
     assign 4 (add (reg 4) (const 1)) 12,
     read (add (reg 7) (mul (reg 1) (reg 1))) 35 35 22,
     assign 4 (reg 2) 23,
     assign 5 (const 0) 24,
     assign 6 (const 0) 25,
     lt (const 0) (eqB (reg 4) (reg 3)) 34 26,
     lt (reg 5) (reg 0) 27 35,
     read (add (mul (const 2) (reg 5)) (const 1)) 28 29 35,
     assign 6 (add (reg 6) (const 1)) 33,
     lt (reg 6) (reg 1) 30 32,
     read (matEntryExpr (reg 4) (reg 6)) 31 32 32,
     assign 4 (reg 6) 32,
     assign 6 (const 0) 33,
     assign 5 (add (reg 5) (const 1)) 25,
     accept,
     reject]
  registers := 8

section ProgramVerification

private theorem bounded8 {B r0 r1 r2 r3 r4 r5 r6 r7 : ℕ}
    (h0 : r0 ≤ B) (h1 : r1 ≤ B) (h2 : r2 ≤ B) (h3 : r3 ≤ B)
    (h4 : r4 ≤ B) (h5 : r5 ≤ B) (h6 : r6 ≤ B) (h7 : r7 ≤ B) :
    ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem getElem?_pair_marker (adv x : List Bool) {j : ℕ} (hj : j < adv.length) :
    (delimit adv ++ x)[2 * j]? = some true := by
  rw [List.getElem?_append_left (by rw [length_delimit]; omega), getElem?_delimit_two_mul hj]

private theorem getElem?_pair_adv (adv x : List Bool) {j : ℕ} (hj : j < adv.length) :
    (delimit adv ++ x)[2 * j + 1]? = some adv[j] := by
  rw [List.getElem?_append_left (by rw [length_delimit]; omega),
    getElem?_delimit_two_mul_add_one hj, List.getElem?_eq_getElem hj]

/-- Phase 1: scanning `frame adv` leaves `reg 0 = adv.length` at label `2`. -/
private theorem reaches_scanFrame (adv x : List Bool) {B : ℕ} (hB : adv.length ≤ B) :
    ∀ k ≤ adv.length,
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        (0, [k, 0, 0, 0, 0, 0, 0, 0]) (2, [adv.length, 0, 0, 0, 0, 0, 0, 0]) := by
  intro k hk
  induction hrem : adv.length - k generalizing k with
  | zero =>
    obtain rfl : k = adv.length := by omega
    refine Reaches.read (show utsWalkProgram.instr 0 = _ from rfl)
      (bounded8 hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [eval_mul, eval_const, eval_reg, List.getD_cons_zero,
      getElem?_delimit_append_length, readLabel]
    exact Reaches.refl _
  | succ m ih =>
    have hlt : k < adv.length := by omega
    refine Reaches.read (show utsWalkProgram.instr 0 = _ from rfl)
      (bounded8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) ?_
    simp only [eval_mul, eval_const, eval_reg, List.getD_cons_zero,
      getElem?_pair_marker adv x hlt, readLabel]
    refine Reaches.assign (show utsWalkProgram.instr 1 = _ from rfl)
      (bounded8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) ?_
    simpa using ih (k + 1) (by omega) (by omega)

/-- Generic unary scan loop at label `c` (`c + 1` increments register `r`), reading
`x[off + k]?`. -/
private theorem reaches_scanUnary {w : List Bool} {B c r onFalse : ℕ} {e : Expr}
    (hread : utsWalkProgram.instr c = read e (c + 1) onFalse 35)
    (hinc : utsWalkProgram.instr (c + 1) = assign r (add (reg r) (const 1)) c)
    (regs : ℕ → List ℕ)
    (hset : ∀ k, (regs k).set r ((regs k).getD r 0 + 1) = regs (k + 1))
    (heval : ∀ k, w[e.eval (regs k)]? = (w.drop (e.eval (regs 0)))[k]?)
    (hbound : ∀ k ≤ (w.drop (e.eval (regs 0))).length, ∀ rv ∈ regs k, rv ≤ B) :
    (∃ k, (∀ i < k, (w.drop (e.eval (regs 0)))[i]? = some true) ∧
          (w.drop (e.eval (regs 0)))[k]? = some false ∧
          utsWalkProgram.Reaches w (utsWalkProgram.Running B) (c, regs 0) (onFalse, regs k)) ∨
    (∃ k ≤ (w.drop (e.eval (regs 0))).length,
          (∀ i < k, (w.drop (e.eval (regs 0)))[i]? = some true) ∧
          (w.drop (e.eval (regs 0)))[k]? = none ∧
          utsWalkProgram.Reaches w (utsWalkProgram.Running B) (c, regs 0) (35, regs k)) := by
  set tail := w.drop (e.eval (regs 0))
  suffices h : ∀ k ≤ tail.length,
      (∀ i < k, tail[i]? = some true) →
      (∃ m, (∀ i < m, tail[i]? = some true) ∧ tail[m]? = some false ∧
            utsWalkProgram.Reaches w (utsWalkProgram.Running B) (c, regs k) (onFalse, regs m)) ∨
      (∃ m ≤ tail.length, (∀ i < m, tail[i]? = some true) ∧ tail[m]? = none ∧
            utsWalkProgram.Reaches w (utsWalkProgram.Running B) (c, regs k) (35, regs m)) by
    exact h 0 (Nat.zero_le _) (fun _ hi => absurd hi (by omega))
  intro k hk hpre
  induction hrem : tail.length - k generalizing k with
  | zero =>
    have hkeq : k = tail.length := by omega
    have hnone : tail[k]? = none := List.getElem?_eq_none (by omega)
    refine Or.inr ⟨k, hk, hpre, hnone, ?_⟩
    refine Reaches.read hread (hbound k hk) ?_
    simp only [heval k, hnone, readLabel]
    exact Reaches.refl _
  | succ rem ih =>
    have hlt : k < tail.length := by omega
    have hsome : tail[k]? = some tail[k] := List.getElem?_eq_getElem hlt
    cases hb : tail[k] with
    | false =>
      have hfl : tail[k]? = some false := by rw [hsome, hb]
      refine Or.inl ⟨k, hpre, hfl, ?_⟩
      refine Reaches.read hread (hbound k hk) ?_
      simp only [heval k, hfl, readLabel]
      exact Reaches.refl _
    | true =>
      have htr : tail[k]? = some true := by rw [hsome, hb]
      have hstep : utsWalkProgram.Reaches w (utsWalkProgram.Running B) (c, regs k)
          (c, regs (k + 1)) := by
        refine Reaches.read hread (hbound k hk) ?_
        simp only [heval k, htr, readLabel]
        refine Reaches.assign hinc (hbound k hk) ?_
        simp only [eval_add, eval_reg, eval_const, hset k]
        exact Reaches.refl _
      have hpre' : ∀ i < k + 1, tail[i]? = some true := fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | rfl
        · exact hpre i hlt'
        · exact htr
      rcases ih (k + 1) (by omega) hpre' (by omega) with
        ⟨m, hm1, hm2, hm3⟩ | ⟨m, hm0, hm1, hm2, hm3⟩
      · exact Or.inl ⟨m, hm1, hm2, hstep.trans hm3⟩
      · exact Or.inr ⟨m, hm0, hm1, hm2, hstep.trans hm3⟩

/-- Phase 3 inner loop: validates row `u` across columns `w, …, n - 1`. -/
private theorem reaches_checkRow (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) (u : ℕ) (hu : u < n) :
    ∀ w ≤ n,
      (∀ w' < w,
        ∃ b : Bool, x[n + s + t + 3 + (u * n + w')]? = some b ∧
          (b = true → u ≠ w') ∧
          x[n + s + t + 3 + (w' * n + u)]? = some b) →
      ((∀ w' < n,
          ∃ b : Bool, x[n + s + t + 3 + (u * n + w')]? = some b ∧
            (b = true → u ≠ w') ∧
            x[n + s + t + 3 + (w' * n + u)]? = some b) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          (14, [adv.length, n, s, t, u, w, 0, hdr])
          (20, [adv.length, n, s, t, u, n, 0, hdr])) ∨
      ((¬ ∀ w' < n,
          ∃ b : Bool, x[n + s + t + 3 + (u * n + w')]? = some b ∧
            (b = true → u ≠ w') ∧
            x[n + s + t + 3 + (w' * n + u)]? = some b) ∧
        ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            (14, [adv.length, n, s, t, u, w, 0, hdr]) (35, regs)) := by
  intro w hw hpre
  induction hrem : n - w generalizing w with
  | zero =>
    obtain rfl : w = n := by omega
    refine Or.inl ⟨hpre, ?_⟩
    refine Reaches.lt (show utsWalkProgram.instr 14 = _ from rfl)
      (bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) hB.2.1 (by omega) hB.2.2.2.2) ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
    exact Reaches.refl _
  | succ rem ih =>
    have hw_lt : w < n := by omega
    have hb : ∀ r ∈ [adv.length, n, s, t, u, w, 0, hdr], r ≤ B :=
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
    have hidx1 : hdr + (u * n + w) = 2 * adv.length + 1 + (n + s + t + 3 + (u * n + w)) := by
      omega
    have hidx2 : hdr + (w * n + u) = 2 * adv.length + 1 + (n + s + t + 3 + (w * n + u)) := by
      omega
    have hstep14 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        (14, [adv.length, n, s, t, u, w, 0, hdr]) (15, [adv.length, n, s, t, u, w, 0, hdr]) := by
      refine Reaches.lt (show utsWalkProgram.instr 14 = _ from rfl) hb ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hw_lt, ↓reduceIte]
      exact Reaches.refl _
    cases h1 : x[n + s + t + 3 + (u * n + w)]? with
    | none =>
      refine Or.inr ⟨(fun hall => by obtain ⟨b, hb1, -⟩ := hall w hw_lt; rw [h1] at hb1; cases hb1),
        [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
      refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
      simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
      exact Reaches.refl _
    | some b =>
      cases b with
      | true =>
        by_cases huw : u = w
        · refine Or.inr ⟨(fun hall => by
            obtain ⟨b, hb1, hne, -⟩ := hall w hw_lt
            rw [h1] at hb1; injection hb1 with hbEq; subst hbEq
            exact hne rfl huw),
            [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
          refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
          simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
          refine Reaches.lt (show utsWalkProgram.instr 16 = _ from rfl) hb ?_
          simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
            huw, decide_true, Bool.toNat_true, Nat.zero_lt_one, ↓reduceIte]
          exact Reaches.refl _
        · cases h2 : x[n + s + t + 3 + (w * n + u)]? with
          | none =>
            refine Or.inr ⟨(fun hall => by
              obtain ⟨b, hb1, -, hb2⟩ := hall w hw_lt
              rw [h2] at hb2; cases hb2),
              [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
            refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
            refine Reaches.lt (show utsWalkProgram.instr 16 = _ from rfl) hb ?_
            simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
              huw, decide_false, Bool.toNat_false, lt_irrefl, ↓reduceIte]
            refine Reaches.read (show utsWalkProgram.instr 17 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
            exact Reaches.refl _
          | some b2 =>
            cases b2 with
            | false =>
              refine Or.inr ⟨(fun hall => by
                obtain ⟨b, hb1, -, hb2⟩ := hall w hw_lt
                rw [h1] at hb1; rw [h2] at hb2
                injection hb1 with hbEq1; injection hb2 with hbEq2
                rw [← hbEq1] at hbEq2; cases hbEq2),
                [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
              refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
              simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
              refine Reaches.lt (show utsWalkProgram.instr 16 = _ from rfl) hb ?_
              simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
                huw, decide_false, Bool.toNat_false, lt_irrefl, ↓reduceIte]
              refine Reaches.read (show utsWalkProgram.instr 17 = _ from rfl) hb ?_
              simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
              exact Reaches.refl _
            | true =>
              have hstep_next : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
                  (14, [adv.length, n, s, t, u, w, 0, hdr])
                  (14, [adv.length, n, s, t, u, w + 1, 0, hdr]) := by
                refine hstep14.trans ?_
                refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
                simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                  List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
                refine Reaches.lt (show utsWalkProgram.instr 16 = _ from rfl) hb ?_
                simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
                  huw, decide_false, Bool.toNat_false, lt_irrefl, ↓reduceIte]
                refine Reaches.read (show utsWalkProgram.instr 17 = _ from rfl) hb ?_
                simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                  List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
                refine Reaches.assign (show utsWalkProgram.instr 19 = _ from rfl) hb ?_
                simpa using Reaches.refl _
              have hpre' : ∀ w' < w + 1,
                  ∃ b : Bool, x[n + s + t + 3 + (u * n + w')]? = some b ∧
                    (b = true → u ≠ w') ∧ x[n + s + t + 3 + (w' * n + u)]? = some b := by
                intro w' hw'
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw') with hlt' | rfl
                · exact hpre w' hlt'
                · exact ⟨true, h1, fun _ => huw, h2⟩
              rcases ih (w + 1) (by omega) hpre' (by omega) with
                ⟨hall, hreach⟩ | ⟨hnall, regs, hregs, hreach⟩
              · exact Or.inl ⟨hall, hstep_next.trans hreach⟩
              · exact Or.inr ⟨hnall, regs, hregs, hstep_next.trans hreach⟩
      | false =>
        cases h2 : x[n + s + t + 3 + (w * n + u)]? with
        | none =>
          refine Or.inr ⟨(fun hall => by
            obtain ⟨b, hb1, -, hb2⟩ := hall w hw_lt; rw [h2] at hb2; cases hb2),
            [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
          refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
          simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
          refine Reaches.read (show utsWalkProgram.instr 18 = _ from rfl) hb ?_
          simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
          exact Reaches.refl _
        | some b2 =>
          cases b2 with
          | true =>
            refine Or.inr ⟨(fun hall => by
              obtain ⟨b, hb1, -, hb2⟩ := hall w hw_lt
              rw [h1] at hb1; rw [h2] at hb2
              injection hb1 with hbEq1; injection hb2 with hbEq2
              rw [← hbEq1] at hbEq2; cases hbEq2),
              [adv.length, n, s, t, u, w, 0, hdr], hb, hstep14.trans ?_⟩
            refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
            refine Reaches.read (show utsWalkProgram.instr 18 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
            exact Reaches.refl _
          | false =>
            have hstep_next : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
                (14, [adv.length, n, s, t, u, w, 0, hdr])
                (14, [adv.length, n, s, t, u, w + 1, 0, hdr]) := by
              refine hstep14.trans ?_
              refine Reaches.read (show utsWalkProgram.instr 15 = _ from rfl) hb ?_
              simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                List.getD_cons_succ, hidx1, getElem?_delimit_append_boundary, h1, readLabel]
              refine Reaches.read (show utsWalkProgram.instr 18 = _ from rfl) hb ?_
              simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                List.getD_cons_succ, hidx2, getElem?_delimit_append_boundary, h2, readLabel]
              refine Reaches.assign (show utsWalkProgram.instr 19 = _ from rfl) hb ?_
              simpa using Reaches.refl _
            have hpre' : ∀ w' < w + 1,
                ∃ b : Bool, x[n + s + t + 3 + (u * n + w')]? = some b ∧
                  (b = true → u ≠ w') ∧ x[n + s + t + 3 + (w' * n + u)]? = some b := by
              intro w' hw'
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw') with hlt' | rfl
              · exact hpre w' hlt'
              · exact ⟨false, h1, (fun h => by cases h), h2⟩
            rcases ih (w + 1) (by omega) hpre' (by omega) with
              ⟨hall, hreach⟩ | ⟨hnall, regs, hregs, hreach⟩
            · exact Or.inl ⟨hall, hstep_next.trans hreach⟩
            · exact Or.inr ⟨hnall, regs, hregs, hstep_next.trans hreach⟩

/-- Phase 3 outer loop: validates rows `u, …, n - 1` of the adjacency matrix. -/
private theorem reaches_checkMatrix (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) :
    ∀ u w : ℕ, u ≤ n → w ≤ n →
      (∀ u' < u, ∀ w' < n,
        ∃ b : Bool, x[n + s + t + 3 + (u' * n + w')]? = some b ∧
          (b = true → u' ≠ w') ∧
          x[n + s + t + 3 + (w' * n + u')]? = some b) →
      ((∀ u' < n, ∀ w' < n,
          ∃ b : Bool, x[n + s + t + 3 + (u' * n + w')]? = some b ∧
            (b = true → u' ≠ w') ∧
            x[n + s + t + 3 + (w' * n + u')]? = some b) ∧
        ∃ w', w' ≤ n ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            (12, [adv.length, n, s, t, u, w, 0, hdr])
            (21, [adv.length, n, s, t, n, w', 0, hdr])) ∨
      ((¬ ∀ u' < n, ∀ w' < n,
          ∃ b : Bool, x[n + s + t + 3 + (u' * n + w')]? = some b ∧
            (b = true → u' ≠ w') ∧
            x[n + s + t + 3 + (w' * n + u')]? = some b) ∧
        ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            (12, [adv.length, n, s, t, u, w, 0, hdr]) (35, regs)) := by
  intro u w hu hw hpre
  induction hrem : n - u generalizing u w with
  | zero =>
    obtain rfl : u = n := by omega
    refine Or.inl ⟨hpre, w, hw, ?_⟩
    refine Reaches.lt (show utsWalkProgram.instr 12 = _ from rfl)
      (bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.1 (by omega) (by omega) hB.2.2.2.2) ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
    exact Reaches.refl _
  | succ rem ih =>
    have hu_lt : u < n := by omega
    have hb12 : ∀ r ∈ [adv.length, n, s, t, u, w, 0, hdr], r ≤ B :=
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
    have hstep12 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        (12, [adv.length, n, s, t, u, w, 0, hdr]) (14, [adv.length, n, s, t, u, 0, 0, hdr]) := by
      refine Reaches.lt (show utsWalkProgram.instr 12 = _ from rfl) hb12 ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hu_lt, ↓reduceIte]
      refine Reaches.assign (show utsWalkProgram.instr 13 = _ from rfl) hb12 ?_
      simpa using Reaches.refl _
    rcases reaches_checkRow adv x hhdr hB u hu_lt 0 (Nat.zero_le _)
        (fun _ h => absurd h (by omega)) with
      ⟨hrow, hreach_row⟩ | ⟨hnrow, regs, hregs, hreach_row⟩
    · have hstep20 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          (20, [adv.length, n, s, t, u, n, 0, hdr])
          (12, [adv.length, n, s, t, u + 1, n, 0, hdr]) := by
        refine Reaches.assign (show utsWalkProgram.instr 20 = _ from rfl)
          (bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) hB.2.1 (by omega) hB.2.2.2.2) ?_
        simpa using Reaches.refl _
      have hpre' : ∀ u' < u + 1, ∀ w' < n,
          ∃ b : Bool, x[n + s + t + 3 + (u' * n + w')]? = some b ∧
            (b = true → u' ≠ w') ∧ x[n + s + t + 3 + (w' * n + u')]? = some b := by
        intro u' hu'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu') with hlt' | rfl
        · exact hpre u' hlt'
        · exact hrow
      rcases ih (u + 1) n (by omega) le_rfl hpre' (by omega) with
        ⟨hall, w', hw', hrest⟩ | ⟨hnall, regs, hregs, hrest⟩
      · exact Or.inl ⟨hall, w', hw', (hstep12.trans hreach_row).trans (hstep20.trans hrest)⟩
      · exact Or.inr ⟨hnall, regs, hregs, (hstep12.trans hreach_row).trans (hstep20.trans hrest)⟩
    · exact Or.inr ⟨fun hall => hnrow (hall u hu_lt), regs, hregs, hstep12.trans hreach_row⟩

private theorem length_encUSTCON (I : USTCONInstance) :
    (encUSTCON I).length = I.n + I.s + I.t + 3 + I.n * I.n :=
  I.toSTCONInstance.length_encode

private theorem getElem?_encUSTCON_n (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.n) :
    (encUSTCON I)[i]? = some (decide (i < I.n)) :=
  I.toSTCONInstance.getElem?_encode_n hi

private theorem getElem?_encUSTCON_s (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.s) :
    (encUSTCON I)[I.n + 1 + i]? = some (decide (i < I.s)) :=
  I.toSTCONInstance.getElem?_encode_s hi

private theorem getElem?_encUSTCON_t (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.t) :
    (encUSTCON I)[I.n + I.s + 2 + i]? = some (decide (i < I.t)) := by
  have h : (encUSTCON I)[I.n + 1 + I.s + 1 + i]? = some (decide (i < I.t)) :=
    I.toSTCONInstance.getElem?_encode_t hi
  rwa [show I.n + 1 + I.s + 1 + i = I.n + I.s + 2 + i by omega] at h

private theorem getElem?_encUSTCON_matrix (I : USTCONInstance) {a b : ℕ}
    (ha : a < I.n) (hb : b < I.n) :
    (encUSTCON I)[I.n + I.s + I.t + 3 + (a * I.n + b)]? = some (I.adj ⟨a, ha⟩ ⟨b, hb⟩) :=
  I.toSTCONInstance.getElem?_encode_matrix ha hb

private theorem ustcon_n_eq {I : USTCONInstance} {n : ℕ}
    (hn_bits : ∀ i < n, (encUSTCON I)[i]? = some true) (hn_sep : (encUSTCON I)[n]? = some false) :
    I.n = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hn_bits I.n hlt
    have h2 := getElem?_encUSTCON_n I le_rfl
    rw [h1] at h2; simp at h2
  · have h1 := getElem?_encUSTCON_n I hgt.le
    rw [hn_sep] at h1; simp [hgt] at h1

private theorem ustcon_s_eq {I : USTCONInstance} {n s : ℕ} (hIn : I.n = n)
    (hs_bits : ∀ i < s, (encUSTCON I)[n + 1 + i]? = some true)
    (hs_sep : (encUSTCON I)[n + 1 + s]? = some false) :
    I.s.val = s := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hs_bits I.s.val hlt
    have h2 := getElem?_encUSTCON_s I le_rfl
    rw [show I.n + 1 + I.s.val = n + 1 + I.s.val by omega, h1] at h2; simp at h2
  · have h1 := getElem?_encUSTCON_s I hgt.le
    rw [show I.n + 1 + s = n + 1 + s by omega, hs_sep] at h1; simp [hgt] at h1

private theorem ustcon_t_eq {I : USTCONInstance} {n s t : ℕ} (hIn : I.n = n) (hIs : I.s.val = s)
    (ht_bits : ∀ i < t, (encUSTCON I)[n + s + 2 + i]? = some true)
    (ht_sep : (encUSTCON I)[n + s + 2 + t]? = some false) :
    I.t.val = t := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := ht_bits I.t.val hlt
    have h2 := getElem?_encUSTCON_t I le_rfl
    rw [show I.n + I.s.val + 2 + I.t.val = n + s + 2 + I.t.val by omega, h1] at h2; simp at h2
  · have h1 := getElem?_encUSTCON_t I hgt.le
    rw [show I.n + I.s.val + 2 + t = n + s + 2 + t by omega, ht_sep] at h1; simp [hgt] at h1

/-- Reconstructing `I : USTCONInstance` from a bitstring `x` that passed Phases 2–3. -/
private theorem eq_encUSTCON_of_valid {x : List Bool} {n s t : ℕ}
    (hn_pos : 0 < n) (hs : s < n) (ht : t < n)
    (hn_bits : ∀ i < n, x[i]? = some true) (hn_sep : x[n]? = some false)
    (hs_bits : ∀ i < s, x[n + 1 + i]? = some true) (hs_sep : x[n + 1 + s]? = some false)
    (ht_bits : ∀ i < t, x[n + s + 2 + i]? = some true) (ht_sep : x[n + s + 2 + t]? = some false)
    (hmat : ∀ u < n, ∀ w < n,
      ∃ b : Bool, x[n + s + t + 3 + (u * n + w)]? = some b ∧
        (b = true → u ≠ w) ∧ x[n + s + t + 3 + (w * n + u)]? = some b)
    (hend : x[n + s + t + 3 + n * n]? = none) :
    ∃ I : USTCONInstance, x = encUSTCON I ∧ I.n = n ∧ I.s.val = s ∧ I.t.val = t := by
  let adj : Fin n → Fin n → Bool := fun a b => x.getD (n + s + t + 3 + (a.val * n + b.val)) false
  have hadj_get : ∀ a b : Fin n, x[n + s + t + 3 + (a.val * n + b.val)]? = some (adj a b) := by
    intro a b
    obtain ⟨bit, hbit, -⟩ := hmat a.val a.isLt b.val b.isLt
    have : adj a b = bit := by
      dsimp only [adj]
      rw [List.getD_eq_getElem?_getD, hbit]
      rfl
    rw [this, hbit]
  have hsymm : ∀ a b : Fin n, adj a b = adj b a := by
    intro a b
    obtain ⟨bit, hbit1, -, hbit2⟩ := hmat a.val a.isLt b.val b.isLt
    have h1 := hadj_get a b
    have h2 := hadj_get b a
    rw [hbit1] at h1; rw [hbit2] at h2
    injection h1 with e1; injection h2 with e2
    rw [← e1, ← e2]
  have hloop : ∀ a : Fin n, adj a a = false := by
    intro a
    obtain ⟨bit, hbit1, hne, -⟩ := hmat a.val a.isLt a.val a.isLt
    have h1 := hadj_get a a
    rw [hbit1] at h1
    injection h1 with e1
    cases h : adj a a
    · rfl
    · rw [h] at e1; exact absurd rfl (hne e1)
  let I : USTCONInstance := ⟨n, adj, hsymm, hloop, ⟨s, hs⟩, ⟨t, ht⟩⟩
  have hx_len : x.length = n + s + t + 3 + n * n := by
    have hle : x.length ≤ n + s + t + 3 + n * n := List.getElem?_eq_none_iff.mp hend
    obtain ⟨bit, hlast, -⟩ := hmat (n - 1) (by omega) (n - 1) (by omega)
    have hlt_last : n + s + t + 3 + ((n - 1) * n + (n - 1)) < x.length :=
      List.getElem?_eq_some_iff.mp hlast |>.1
    have hprod : (n - 1) * n + (n - 1) + 1 = n * n := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  refine ⟨I, ?_, rfl, rfl, rfl⟩
  have hI_len : (encUSTCON I).length = n + s + t + 3 + n * n := length_encUSTCON I
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have hEq : x[i]? = (encUSTCON I)[i]? := by
    by_cases h1 : i < n
    · rw [hn_bits i h1, getElem?_encUSTCON_n I h1.le]
      simp [I, h1]
    · by_cases h2 : i = n
      · subst h2
        rw [hn_sep, getElem?_encUSTCON_n I le_rfl]
        simp [I]
      · by_cases h3 : i < n + 1 + s
        · have hj : i - (n + 1) < s := by omega
          have heq : n + 1 + (i - (n + 1)) = i := by omega
          rw [← heq, hs_bits _ hj, getElem?_encUSTCON_s I hj.le]
          simp [I, hj]
        · by_cases h4 : i = n + 1 + s
          · subst h4
            rw [hs_sep, getElem?_encUSTCON_s I le_rfl]
            simp [I]
          · by_cases h5 : i < n + s + 2 + t
            · have hj : i - (n + s + 2) < t := by omega
              have heq1 : n + s + 2 + (i - (n + s + 2)) = i := by omega
              rw [← heq1, ht_bits _ hj, getElem?_encUSTCON_t I hj.le]
              simp [I, hj]
            · by_cases h6 : i = n + s + 2 + t
              · subst h6
                rw [ht_sep, getElem?_encUSTCON_t I le_rfl]
                simp [I]
              · have hmat_idx : i - (n + s + t + 3) < n * n := by omega
                let q := (i - (n + s + t + 3)) / n
                let r := (i - (n + s + t + 3)) % n
                have hq : q < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hr : r < n := Nat.mod_lt _ hn_pos
                have hqr : q * n + r = i - (n + s + t + 3) := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod _ n
                have hi_eq : n + s + t + 3 + (q * n + r) = i := by omega
                rw [← hi_eq, hadj_get ⟨q, hq⟩ ⟨r, hr⟩, getElem?_encUSTCON_matrix I hq hr]
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
  exact Option.some.inj hEq

/-- Phase 4: the walk loop from label `25` matches `runAdviceWalk I v p (adv.drop j)` exactly. -/
private theorem reaches_walkLoop (adv : List Bool) (I : USTCONInstance) {B : ℕ}
    (hB : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B) :
    ∀ (j v p : ℕ), j ≤ adv.length → v < I.n → p ≤ j →
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
          (25, [adv.length, I.n, I.s, I.t, v, j, p, 2 * adv.length + 1 + (I.n + I.s + I.t + 3)])
          (if runAdviceWalk I v p (adv.drop j) then 34 else 35, regs) := by
  set hdr := 2 * adv.length + 1 + (I.n + I.s + I.t + 3)
  intro j v p hj hv hp
  induction hrem : adv.length - j generalizing j v p with
  | zero =>
    obtain rfl : j = adv.length := by omega
    have hb : ∀ r ∈ [adv.length, I.n, I.s, I.t, v, adv.length, p, hdr], r ≤ B :=
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) hB.1 (by omega) hB.2.2.2.2
    refine ⟨[adv.length, I.n, I.s, I.t, v, adv.length, p, hdr], hb, ?_⟩
    by_cases hvt : v = I.t.val
    · have hrun : runAdviceWalk I v p (adv.drop adv.length) = true := by
        unfold runAdviceWalk; simp [hvt]
      rw [hrun]
      simp only [↓reduceIte]
      refine Reaches.lt (show utsWalkProgram.instr 25 = _ from rfl) hb ?_
      simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hvt,
        decide_true, Bool.toNat_true, Nat.zero_lt_one, ↓reduceIte]
      exact Reaches.refl _
    · have hrun : runAdviceWalk I v p (adv.drop adv.length) = false := by
        unfold runAdviceWalk; simp [hvt]
      rw [hrun]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Reaches.lt (show utsWalkProgram.instr 25 = _ from rfl) hb ?_
      simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hvt,
        decide_false, Bool.toNat_false, lt_irrefl, ↓reduceIte]
      refine Reaches.lt (show utsWalkProgram.instr 26 = _ from rfl) hb ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
      exact Reaches.refl _
  | succ rem ih =>
    have hj_lt : j < adv.length := by omega
    have hb : ∀ r ∈ [adv.length, I.n, I.s, I.t, v, j, p, hdr], r ≤ B :=
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
    by_cases hvt : v = I.t.val
    · refine ⟨[adv.length, I.n, I.s, I.t, v, j, p, hdr], hb, ?_⟩
      have hrun : runAdviceWalk I v p (adv.drop j) = true := by
        unfold runAdviceWalk; simp [hvt]
      rw [hrun]
      simp only [↓reduceIte]
      refine Reaches.lt (show utsWalkProgram.instr 25 = _ from rfl) hb ?_
      simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hvt,
        decide_true, Bool.toNat_true, Nat.zero_lt_one, ↓reduceIte]
      exact Reaches.refl _
    · have hdrop : adv.drop j = adv[j] :: adv.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have hstep27 : utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
          (25, [adv.length, I.n, I.s, I.t, v, j, p, hdr])
          (27, [adv.length, I.n, I.s, I.t, v, j, p, hdr]) := by
        refine Reaches.lt (show utsWalkProgram.instr 25 = _ from rfl) hb ?_
        simp only [eval_const, eval_eqB, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hvt,
          decide_false, Bool.toNat_false, lt_irrefl, ↓reduceIte]
        refine Reaches.lt (show utsWalkProgram.instr 26 = _ from rfl) hb ?_
        simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hj_lt, ↓reduceIte]
        exact Reaches.refl _
      cases hbit : adv[j] with
      | true =>
        obtain ⟨regs, hregs, hnext⟩ := ih (j + 1) v (p + 1) (by omega) hv (by omega) (by omega)
        refine ⟨regs, hregs, ?_⟩
        have hrun_eq : runAdviceWalk I v p (adv.drop j) =
            runAdviceWalk I v (p + 1) (adv.drop (j + 1)) := by
          conv_lhs => unfold runAdviceWalk
          simp only [hvt, ↓reduceIte, hdrop, hbit]
        rw [hrun_eq]
        refine hstep27.trans ?_
        refine Reaches.read (show utsWalkProgram.instr 27 = _ from rfl) hb ?_
        simp only [eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ, getElem?_pair_adv adv (encUSTCON I) hj_lt, hbit, readLabel]
        refine Reaches.assign (show utsWalkProgram.instr 28 = _ from rfl) hb ?_
        have hb' : ∀ r ∈ [adv.length, I.n, I.s, I.t, v, j, p + 1, hdr], r ≤ B :=
          bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
        refine Reaches.assign (show utsWalkProgram.instr 33 = _ from rfl) (by simpa using hb') ?_
        simpa using hnext
      | false =>
        by_cases hpn : p < I.n
        · have hmat_idx : hdr + (v * I.n + p) =
              2 * adv.length + 1 + (I.n + I.s + I.t + 3 + (v * I.n + p)) := by omega
          have hmat_bit : (delimit adv ++ encUSTCON I)[hdr + (v * I.n + p)]? =
              some (I.adj ⟨v, hv⟩ ⟨p, hpn⟩) := by
            rw [hmat_idx, getElem?_delimit_append_boundary]
            exact I.toSTCONInstance.getElem?_encode_matrix hv hpn
          cases hadj : I.adj ⟨v, hv⟩ ⟨p, hpn⟩ with
          | true =>
            obtain ⟨regs, hregs, hnext⟩ := ih (j + 1) p 0 (by omega) hpn (Nat.zero_le _) (by omega)
            refine ⟨regs, hregs, ?_⟩
            have hrun_eq : runAdviceWalk I v p (adv.drop j) =
                runAdviceWalk I p 0 (adv.drop (j + 1)) := by
              conv_lhs => unfold runAdviceWalk
              simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, hv, ↓reduceDIte, hadj]
            rw [hrun_eq]
            refine hstep27.trans ?_
            refine Reaches.read (show utsWalkProgram.instr 27 = _ from rfl) hb ?_
            simp only [eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, getElem?_pair_adv adv (encUSTCON I) hj_lt, hbit, readLabel]
            refine Reaches.lt (show utsWalkProgram.instr 29 = _ from rfl) hb ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hpn, ↓reduceIte]
            refine Reaches.read (show utsWalkProgram.instr 30 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hmat_bit, hadj, readLabel]
            refine Reaches.assign (show utsWalkProgram.instr 31 = _ from rfl) hb ?_
            have hb1 : ∀ r ∈ [adv.length, I.n, I.s, I.t, p, j, p, hdr], r ≤ B :=
              bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
            refine Reaches.assign (show utsWalkProgram.instr 32 = _ from rfl)
              (by simpa using hb1) ?_
            have hb2 : ∀ r ∈ [adv.length, I.n, I.s, I.t, p, j, 0, hdr], r ≤ B :=
              bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
            refine Reaches.assign (show utsWalkProgram.instr 33 = _ from rfl)
              (by simpa using hb2) ?_
            simpa using hnext
          | false =>
            obtain ⟨regs, hregs, hnext⟩ := ih (j + 1) v 0 (by omega) hv (Nat.zero_le _) (by omega)
            refine ⟨regs, hregs, ?_⟩
            have hrun_eq : runAdviceWalk I v p (adv.drop j) =
                runAdviceWalk I v 0 (adv.drop (j + 1)) := by
              conv_lhs => unfold runAdviceWalk
              simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, hv, ↓reduceDIte, hadj,
                Bool.false_eq_true]
            rw [hrun_eq]
            refine hstep27.trans ?_
            refine Reaches.read (show utsWalkProgram.instr 27 = _ from rfl) hb ?_
            simp only [eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, getElem?_pair_adv adv (encUSTCON I) hj_lt, hbit, readLabel]
            refine Reaches.lt (show utsWalkProgram.instr 29 = _ from rfl) hb ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hpn, ↓reduceIte]
            refine Reaches.read (show utsWalkProgram.instr 30 = _ from rfl) hb ?_
            simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, hmat_bit, hadj, readLabel]
            refine Reaches.assign (show utsWalkProgram.instr 32 = _ from rfl) hb ?_
            have hb2 : ∀ r ∈ [adv.length, I.n, I.s, I.t, v, j, 0, hdr], r ≤ B :=
              bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
            refine Reaches.assign (show utsWalkProgram.instr 33 = _ from rfl)
              (by simpa using hb2) ?_
            simpa using hnext
        · obtain ⟨regs, hregs, hnext⟩ := ih (j + 1) v 0 (by omega) hv (Nat.zero_le _) (by omega)
          refine ⟨regs, hregs, ?_⟩
          have hrun_eq : runAdviceWalk I v p (adv.drop j) =
              runAdviceWalk I v 0 (adv.drop (j + 1)) := by
            conv_lhs => unfold runAdviceWalk
            simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, ↓reduceDIte]
          rw [hrun_eq]
          refine hstep27.trans ?_
          refine Reaches.read (show utsWalkProgram.instr 27 = _ from rfl) hb ?_
          simp only [eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, getElem?_pair_adv adv (encUSTCON I) hj_lt, hbit, readLabel]
          refine Reaches.lt (show utsWalkProgram.instr 29 = _ from rfl) hb ?_
          simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hpn, ↓reduceIte]
          refine Reaches.assign (show utsWalkProgram.instr 32 = _ from rfl) hb ?_
          have hb2 : ∀ r ∈ [adv.length, I.n, I.s, I.t, v, j, 0, hdr], r ≤ B :=
            bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
          refine Reaches.assign (show utsWalkProgram.instr 33 = _ from rfl)
            (by simpa using hb2) ?_
          simpa using hnext

/-- Complete correctness proof of `utsWalkProgram`: on every pair `(adv, x)`, it halts with
`encBool (utsDecider (adv, x))`, keeping all 8 registers at most the encoded pair length + 1. -/
private theorem computableInLogSpace_utsDecider :
    ComputableInLogSpace utsDecider (encProd encBits encBits) encBool := by
  classical
  refine utsWalkProgram.computableInLogSpace_of_reaches 1 fun ⟨adv, x⟩ => ?_
  set w := encProd encBits encBits (adv, x)
  have hw_eq : w = delimit adv ++ x := rfl
  have hw_len : w.length = 2 * adv.length + 1 + x.length := by
    rw [hw_eq, List.length_append, length_delimit]
  set B := (w.length + 1) ^ 1
  have hB_eq : B = w.length + 1 := pow_one _
  have hadv_le : adv.length ≤ B := by omega
  have hx_le : x.length ≤ B := by omega
  have hreject : ∀ regs, (∀ r ∈ regs, r ≤ B) →
      (¬ ∃ I : USTCONInstance, x = encUSTCON I) →
      utsWalkProgram.Reaches w (utsWalkProgram.Running B) utsWalkProgram.init (35, regs) →
      ∃ s, utsWalkProgram.Reaches w (utsWalkProgram.Running B) utsWalkProgram.init s ∧
        utsWalkProgram.instr s.1 = halt (encBool (utsDecider (adv, x))) ∧
        ∀ r ∈ s.2, r ≤ B := fun regs hregs hnot hreach => by
    have hdec : utsDecider (adv, x) = false := by simp [utsDecider, hnot]
    refine ⟨(35, regs), hreach, ?_, hregs⟩
    rw [hdec]; rfl
  have hphase1 : utsWalkProgram.Reaches w (utsWalkProgram.Running B) utsWalkProgram.init
      (2, [adv.length, 0, 0, 0, 0, 0, 0, 0]) := by
    simpa [CounterProgram.init, utsWalkProgram, hw_eq] using
      reaches_scanFrame adv x hadv_le 0 (Nat.zero_le _)
  -- Scan n (labels 2..3)
  have hscanN := reaches_scanUnary (w := w) (B := B) (c := 2) (r := 1) (onFalse := 4)
    (e := add xOffExpr (reg 1)) rfl rfl (fun k => [adv.length, k, 0, 0, 0, 0, 0, 0])
    (fun k => by simp)
    (fun k => by
      simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ, Nat.add_zero, hw_eq, getElem?_delimit_append_boundary]
      rw [List.getElem?_drop, getElem?_delimit_append_boundary])
    (fun k hk => by
      have hk' : k ≤ x.length := by
        simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ, Nat.add_zero, List.length_drop, hw_len] at hk
        omega
      exact bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
  have hdrop0 : w.drop ((add xOffExpr (reg 1)).eval [adv.length, 0, 0, 0, 0, 0, 0, 0]) = x := by
    simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_zero, hw_eq]
    rw [← length_delimit adv, List.drop_left]
  rw [hdrop0] at hscanN
  rcases hscanN with ⟨n, hn_bits, hn_sep, hreachN⟩ | ⟨k, hk, _, hk_none, hreachN⟩
  · have hn_lt_x : n < x.length := (List.getElem?_eq_some_iff.mp hn_sep).1
    have hb4 : ∀ r ∈ [adv.length, n, 0, 0, 0, 0, 0, 0], r ≤ B :=
      bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hn_pos : 0 < n
    · have hstep4 : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
          (4, [adv.length, n, 0, 0, 0, 0, 0, 0]) (5, [adv.length, n, 0, 0, 0, 0, 0, 0]) := by
        refine Reaches.lt (show utsWalkProgram.instr 4 = _ from rfl) hb4 ?_
        simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hn_pos,
          ↓reduceIte]
        exact Reaches.refl _
      -- Scan s (labels 5..6)
      have hscanS := reaches_scanUnary (w := w) (B := B) (c := 5) (r := 2) (onFalse := 7)
        (e := add (add xOffExpr (add (reg 1) (const 1))) (reg 2)) rfl rfl
        (fun k => [adv.length, n, k, 0, 0, 0, 0, 0]) (fun k => by simp)
        (fun k => by
          simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, Nat.add_zero, hw_eq, List.getElem?_drop])
        (fun k hk => by
          have hk' : k ≤ x.length := by
            simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, Nat.add_zero, List.length_drop, hw_len] at hk
            omega
          exact bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega))
      have hdropS :
          w.drop ((add (add xOffExpr (add (reg 1) (const 1))) (reg 2)).eval
            [adv.length, n, 0, 0, 0, 0, 0, 0]) = x.drop (n + 1) := by
        simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ, Nat.add_zero, hw_eq]
        rw [← List.drop_drop, ← length_delimit adv, List.drop_left]
      rw [hdropS] at hscanS
      rcases hscanS with ⟨s, hs_bits, hs_sep, hreachS⟩ | ⟨k, hk, hk_bits, hk_none, hreachS⟩
      · simp only [List.getElem?_drop] at hs_bits hs_sep
        have hs_lt_x : n + 1 + s < x.length := (List.getElem?_eq_some_iff.mp hs_sep).1
        have hb7 : ∀ r ∈ [adv.length, n, s, 0, 0, 0, 0, 0], r ≤ B :=
          bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)
        by_cases hs_lt : s < n
        · have hstep7 : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
              (7, [adv.length, n, s, 0, 0, 0, 0, 0]) (8, [adv.length, n, s, 0, 0, 0, 0, 0]) := by
            refine Reaches.lt (show utsWalkProgram.instr 7 = _ from rfl) hb7 ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hs_lt, ↓reduceIte]
            exact Reaches.refl _
          -- Scan t (labels 8..9)
          have hscanT := reaches_scanUnary (w := w) (B := B) (c := 8) (r := 3) (onFalse := 10)
            (e := add (add xOffExpr (add (add (reg 1) (reg 2)) (const 2))) (reg 3)) rfl rfl
            (fun k => [adv.length, n, s, k, 0, 0, 0, 0]) (fun k => by simp)
            (fun k => by
              simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
                List.getD_cons_succ, Nat.add_zero, hw_eq, List.getElem?_drop])
            (fun k hk => by
              have hk' : k ≤ x.length := by
                simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
                  List.getD_cons_succ, Nat.add_zero, List.length_drop, hw_len] at hk
                omega
              exact bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega))
          have hdropT :
              w.drop ((add (add xOffExpr (add (add (reg 1) (reg 2)) (const 2))) (reg 3)).eval
                [adv.length, n, s, 0, 0, 0, 0, 0]) = x.drop (n + s + 2) := by
            simp only [xOffExpr, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
              List.getD_cons_succ, Nat.add_zero, hw_eq]
            rw [← List.drop_drop, ← length_delimit adv, List.drop_left]
          rw [hdropT] at hscanT
          rcases hscanT with ⟨t, ht_bits, ht_sep, hreachT⟩ | ⟨k, hk, hk_bits, hk_none, hreachT⟩
          · simp only [List.getElem?_drop] at ht_bits ht_sep
            have ht_lt_x : n + s + 2 + t < x.length := (List.getElem?_eq_some_iff.mp ht_sep).1
            have hb10 : ∀ r ∈ [adv.length, n, s, t, 0, 0, 0, 0], r ≤ B :=
              bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
            by_cases ht_lt : t < n
            · set hdr := 2 * adv.length + 1 + (n + s + t + 3)
              have hhdr_le : hdr ≤ B := by omega
              have hstep10 : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
                  (10, [adv.length, n, s, t, 0, 0, 0, 0])
                  (12, [adv.length, n, s, t, 0, 0, 0, hdr]) := by
                refine Reaches.lt (show utsWalkProgram.instr 10 = _ from rfl) hb10 ?_
                simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, ht_lt, ↓reduceIte]
                refine Reaches.assign (show utsWalkProgram.instr 11 = _ from rfl) hb10 ?_
                simpa [xOffExpr, hdr] using Reaches.refl _
              have hto12 : utsWalkProgram.Reaches w (utsWalkProgram.Running B) utsWalkProgram.init
                  (12, [adv.length, n, s, t, 0, 0, 0, hdr]) :=
                (((((hphase1.trans hreachN).trans hstep4).trans hreachS).trans hstep7).trans
                  hreachT).trans hstep10
              have hB5 : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B :=
                ⟨hadv_le, by omega, by omega, by omega, hhdr_le⟩
              rcases reaches_checkMatrix adv x (rfl : hdr = _) hB5 0 0 (Nat.zero_le _)
                  (Nat.zero_le _) (fun _ h => absurd h (by omega)) with
                ⟨hmat, w', hw', hreachM⟩ | ⟨hnmat, regs, hregs, hreachM⟩
              · have hb21 : ∀ r ∈ [adv.length, n, s, t, n, w', 0, hdr], r ≤ B :=
                  bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    hhdr_le
                have hend_idx : hdr + n * n = 2 * adv.length + 1 + (n + s + t + 3 + n * n) := by
                  omega
                cases hend : x[n + s + t + 3 + n * n]? with
                | none =>
                  obtain ⟨I, hIx, hIn, hIs, hIt⟩ := eq_encUSTCON_of_valid hn_pos hs_lt ht_lt
                    hn_bits hn_sep hs_bits hs_sep ht_bits ht_sep hmat hend
                  have hto25 : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
                      (21, [adv.length, n, s, t, n, w', 0, hdr])
                      (25, [adv.length, n, s, t, s, 0, 0, hdr]) := by
                    refine Reaches.read (show utsWalkProgram.instr 21 = _ from rfl) hb21 ?_
                    simp only [eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                      List.getD_cons_succ, hw_eq, hend_idx, getElem?_delimit_append_boundary, hend,
                      readLabel]
                    refine Reaches.assign (show utsWalkProgram.instr 22 = _ from rfl) hb21 ?_
                    have hb23 : ∀ r ∈ [adv.length, n, s, t, s, w', 0, hdr], r ≤ B :=
                      bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by omega) hhdr_le
                    refine Reaches.assign (show utsWalkProgram.instr 23 = _ from rfl)
                      (by simpa using hb23) ?_
                    have hb24 : ∀ r ∈ [adv.length, n, s, t, s, 0, 0, hdr], r ≤ B :=
                      bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by omega) hhdr_le
                    refine Reaches.assign (show utsWalkProgram.instr 24 = _ from rfl)
                      (by simpa using hb24) ?_
                    simpa using Reaches.refl _
                  have hB5I : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
                      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B :=
                    ⟨hB5.1, by omega, by omega, by omega, by omega⟩
                  obtain ⟨regs, hregs, hwalk⟩ := reaches_walkLoop adv I hB5I 0 I.s.val 0
                    (Nat.zero_le _) I.s.isLt (Nat.zero_le _)
                  rw [List.drop_zero] at hwalk
                  have hwalk' : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
                      (25, [adv.length, n, s, t, s, 0, 0, hdr])
                      (if runAdviceWalk I I.s.val 0 adv then 34 else 35, regs) := by
                    simpa only [hw_eq, hIx, hIn, hIs, hIt, hdr] using hwalk
                  have hdec : utsDecider (adv, x) = runAdviceWalk I I.s.val 0 adv := by
                    have hex : ∃ J : USTCONInstance, x = encUSTCON J := ⟨I, hIx⟩
                    simp only [utsDecider, hex, ↓reduceDIte]
                    have huniq : hex.choose = I :=
                      encUSTCON.injective (hex.choose_spec.symm.trans hIx)
                    rw [huniq]
                  refine ⟨(_, regs), (hto12.trans hreachM).trans (hto25.trans hwalk'), ?_, hregs⟩
                  rw [hdec]
                  cases runAdviceWalk I I.s.val 0 adv <;> rfl
                | some bit =>
                  refine hreject [adv.length, n, s, t, n, w', 0, hdr] hb21 ?_
                    ((hto12.trans hreachM).trans ?_)
                  · rintro ⟨I, rfl⟩
                    have hIn := ustcon_n_eq hn_bits hn_sep
                    have hIs := ustcon_s_eq hIn hs_bits hs_sep
                    have hIt := ustcon_t_eq hIn hIs ht_bits ht_sep
                    have hlenI : (encUSTCON I).length = n + s + t + 3 + n * n := by
                      have h := length_encUSTCON I
                      have hmul : I.n * I.n = n * n := by rw [hIn]
                      omega
                    have hnone : (encUSTCON I)[n + s + t + 3 + n * n]? = none :=
                      List.getElem?_eq_none (by omega)
                    rw [hnone] at hend; cases hend
                  · refine Reaches.read (show utsWalkProgram.instr 21 = _ from rfl) hb21 ?_
                    simp only [eval_add, eval_mul, eval_reg, List.getD_cons_zero,
                      List.getD_cons_succ, hw_eq, hend_idx, getElem?_delimit_append_boundary, hend]
                    cases bit <;> exact Reaches.refl _
              · refine hreject regs hregs ?_ (hto12.trans hreachM)
                rintro ⟨I, rfl⟩
                have hIn := ustcon_n_eq hn_bits hn_sep
                have hIs := ustcon_s_eq hIn hs_bits hs_sep
                have hIt := ustcon_t_eq hIn hIs ht_bits ht_sep
                apply hnmat
                intro u hu v hv
                have huI : u < I.n := by omega
                have hvI : v < I.n := by omega
                refine ⟨I.adj ⟨u, huI⟩ ⟨v, hvI⟩, ?_, ?_, ?_⟩
                · simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I huI hvI
                · intro htrue huv
                  subst huv
                  have := I.loopless ⟨u, huI⟩
                  rw [htrue] at this; cases this
                · rw [I.symm]
                  simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I hvI huI
            · refine hreject [adv.length, n, s, t, 0, 0, 0, 0] hb10 ?_
                (((((hphase1.trans hreachN).trans hstep4).trans hreachS).trans hstep7).trans
                  (hreachT.trans ?_))
              · rintro ⟨I, rfl⟩
                have hIn := ustcon_n_eq hn_bits hn_sep
                have hIs := ustcon_s_eq hIn hs_bits hs_sep
                have hIt := ustcon_t_eq hIn hIs ht_bits ht_sep
                have := I.t.isLt
                omega
              · refine Reaches.lt (show utsWalkProgram.instr 10 = _ from rfl) hb10 ?_
                simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, ht_lt, ↓reduceIte]
                exact Reaches.refl _
          · simp only [List.length_drop, List.getElem?_drop] at hk hk_bits hk_none
            refine hreject [adv.length, n, s, k, 0, 0, 0, 0]
              (bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)) ?_
              (((((hphase1.trans hreachN).trans hstep4).trans hreachS).trans hstep7).trans hreachT)
            rintro ⟨I, rfl⟩
            have hIn := ustcon_n_eq hn_bits hn_sep
            have hIs := ustcon_s_eq hIn hs_bits hs_sep
            have hlt_len : n + s + 2 + I.t < (encUSTCON I).length := by
              rw [length_encUSTCON]; omega
            have hge_len : (encUSTCON I).length ≤ n + s + 2 + k :=
              List.getElem?_eq_none_iff.mp hk_none
            have h1 := getElem?_encUSTCON_t I le_rfl
            have h2 := hk_bits I.t.val (by omega)
            rw [show I.n + I.s.val + 2 + I.t.val = n + s + 2 + I.t.val by omega, h2] at h1
            simp at h1
        · refine hreject [adv.length, n, s, 0, 0, 0, 0, 0] hb7 ?_
            (((hphase1.trans hreachN).trans hstep4).trans (hreachS.trans ?_))
          · rintro ⟨I, rfl⟩
            have hIn := ustcon_n_eq hn_bits hn_sep
            have hIs := ustcon_s_eq hIn hs_bits hs_sep
            have := I.s.isLt
            omega
          · refine Reaches.lt (show utsWalkProgram.instr 7 = _ from rfl) hb7 ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hs_lt, ↓reduceIte]
            exact Reaches.refl _
      · simp only [List.length_drop, List.getElem?_drop] at hk hk_bits hk_none
        refine hreject [adv.length, n, k, 0, 0, 0, 0, 0]
          (bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)) ?_
          (((hphase1.trans hreachN).trans hstep4).trans hreachS)
        rintro ⟨I, rfl⟩
        have hIn := ustcon_n_eq hn_bits hn_sep
        have hlt_len : n + 1 + I.s < (encUSTCON I).length := by
          rw [length_encUSTCON]; omega
        have hge_len : (encUSTCON I).length ≤ n + 1 + k :=
          List.getElem?_eq_none_iff.mp hk_none
        have h1 := getElem?_encUSTCON_s I le_rfl
        have h2 := hk_bits I.s.val (by omega)
        rw [show I.n + 1 + I.s.val = n + 1 + I.s.val by omega, h2] at h1
        simp at h1
    · refine hreject [adv.length, n, 0, 0, 0, 0, 0, 0] hb4 ?_
        ((hphase1.trans hreachN).trans ?_)
      · rintro ⟨I, rfl⟩
        have hn0 : n = 0 := by omega
        subst hn0
        have h1 := getElem?_encUSTCON_n I (Nat.zero_le I.n)
        rw [hn_sep] at h1
        have hpos := I.n_pos
        simp [hpos] at h1
      · refine Reaches.lt (show utsWalkProgram.instr 4 = _ from rfl) hb4 ?_
        simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hn_pos,
          ↓reduceIte]
        exact Reaches.refl _
  · refine hreject [adv.length, k, 0, 0, 0, 0, 0, 0]
      (bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) ?_
      (hphase1.trans hreachN)
    rintro ⟨I, rfl⟩
    have hlt_len : I.n < (encUSTCON I).length := by
      rw [length_encUSTCON]; omega
    have hge_len : (encUSTCON I).length ≤ k := List.getElem?_eq_none_iff.mp hk_none
    have h1 := getElem?_encUSTCON_n I le_rfl
    have h2 := (by assumption : ∀ i < k, (encUSTCON I)[i]? = some true) I.n (by omega)
    rw [h2] at h1
    simp at h1

end ProgramVerification

/-! ### Part 3: Direct `USTCON ∈ L/poly` from Universal Traversal Sequences -/

/-- **Undirected `s`–`t` connectivity in `L/utsAdviceLen`** via polynomial-length Universal
Traversal Sequences [AleliunasEtAl1979], proved directly without Reingold's `USTCON ∈ L`. -/
theorem USTCON_mem_LWithAdvice_of_universalTraversal :
    encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen := by
  refine ⟨utsAdvice, length_utsAdvice, {p | utsDecider p = true},
    ⟨utsDecider, computableInLogSpace_utsDecider, fun _ => Iff.rfl⟩, fun x => ?_⟩
  change x ∈ encUSTCON '' USTCON ↔ utsDecider (utsAdvice x.length, x) = true
  by_cases hx : ∃ I : USTCONInstance, x = encUSTCON I
  · obtain ⟨I, rfl⟩ := hx
    have hdec : utsDecider (utsAdvice (encUSTCON I).length, encUSTCON I) =
        runAdviceWalk I I.s.val 0 (utsAdvice (encUSTCON I).length) := by
      have hex : ∃ J : USTCONInstance, encUSTCON I = encUSTCON J := ⟨I, rfl⟩
      simp only [utsDecider, hex, ↓reduceDIte]
      have huniq : hex.choose = I := encUSTCON.injective hex.choose_spec.symm
      rw [huniq]
    rw [hdec]
    change encUSTCON I ∈ encUSTCON '' USTCON ↔
      runAdviceWalk I I.s.val 0 (utsAdvice I.encode.length) = true
    rw [← mem_USTCON_iff_runAdviceWalk_utsAdvice I]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      rwa [encUSTCON.injective hEq] at hJ
    · exact fun hI => ⟨I, hI, rfl⟩
  · have hdec : utsDecider (utsAdvice x.length, x) = false := by simp [utsDecider, hx]
    rw [hdec]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨I, -, rfl⟩
    exact hx ⟨I, rfl⟩

/-- **Aleliunas–Karp–Lipton–Lovász–Rackoff Theorem (`USTCON ∈ L/poly`)** [AleliunasEtAl1979]:
the encoded undirected `s`–`t` connectivity language belongs to `L/poly`, proved directly from
polynomial-length Universal Traversal Sequences and a deterministic log-space traversal verifier
(independent of Reingold's `USTCON ∈ L`; general `RL ⊆ L/poly` and `BPL ⊆ L/poly` remain open). -/
theorem USTCON_image_mem_LPoly_of_universalTraversal :
    encUSTCON '' USTCON ∈ LPoly :=
  ⟨utsAdviceLen, polynomiallyBounded_utsAdviceLen, USTCON_mem_LWithAdvice_of_universalTraversal⟩

end Cslib.Complexity
