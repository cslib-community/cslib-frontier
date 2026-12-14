/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.MatrixPowerIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Doubly-efficient deterministic honest prover for repeated matrix squaring

This module constructs a computable, division-free, deterministic honest prover
(`MatrixPower.honestReply`, `MatrixPower.honestProver`) for the repeated-squaring word verifier
`MatrixPower.wordVerifier`:

1. **Repeated matrix squaring modulo `p`.** Given a family `F : MatrixPower.Family I`, the prover
   evaluates `F.evalBase` on all Boolean points `(binaryWord m i, binaryWord m j)` to tabulate
   `M₀ mod p` in row-major order, then repeatedly squares the `2 ^ m × 2 ^ m` matrix table
   `t - 1 - ℓ` times modulo `p`.
2. **Division-free sumcheck and line polynomials.** From the level matrix `N = M ^ 2 ^ (t - 1 - ℓ)`,
   the prover tabulates `Ñ(u, c)` and `Ñ(c, v)` over `c ∈ {0, 1} ^ m`, computes the three
   coefficients of `Sumcheck.roundPoly (summandAt N (u, v)) r` without field division, and
   computes the `2 * m + 1` coefficients of `restrictLine left right (table N)` by multiplying
   `2 * m` linear factors modulo `p`.
3. **Perfect completeness and `2 ^ O(m)` native runtime.** `MatrixPower.honestProver` achieves
   `acceptProb = 1` on every true claim (`MatrixPower.acceptProb_wordVerifier_honestReply`). Under
   the exact same `F.IsPolyTime encI` efficiency hypothesis used by the verifier, each reply is
   computable in native multi-tape `ComputableInO` time and space
   `C * 2 ^ (D * F.dim a.index) * (|encReplyInput| + 1) ^ D`
   (`MatrixPower.exists_computableInO_honestReply`), and total prover work summed over all rounds
   of any interaction is `C_tot * 2 ^ (D_tot * F.dim a.index) * (|encInstance| + 1) ^ D_tot`
   (`MatrixPower.exists_proverTime_honestReply`, `MatrixPower.exists_doublyEfficient_wordVerifier`).

These results are original intermediate steps towards interactive proofs for bounded-space
computation (#892); the bounded-space theorem itself is not claimed here.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.honestReply`: the computable deterministic honest prover reply.
* `Cslib.Interactive.GKR.MatrixPower.honestProver`: the deterministic `Prover.ofHistoryFun` prover.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.length_honestReply_le`: unconditional reply-length bound.
* `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_honestReply`: perfect completeness.
* `Cslib.Interactive.GKR.MatrixPower.support_run_wordVerifier_honestProver_bounds`: transcript and
  message-length bounds on every interaction.
* `Cslib.Interactive.GKR.MatrixPower.exists_computableInO_honestReply`: `2 ^ O(m)` per-message
  native multi-tape `ComputableInO` time and space bound.
* `Cslib.Interactive.GKR.MatrixPower.exists_proverTime_honestReply`: combined completeness,
  per-message, and total-interaction prover runtime certificate.
* `Cslib.Interactive.GKR.MatrixPower.exists_doublyEfficient_wordVerifier`: full doubly-efficient
  repeated-squaring protocol (poly-time verifier, `2 ^ O(m)`-time honest prover, completeness `1`,
  and soundness `≤ 1 / 4`).

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR.MatrixPower

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM
open Cslib.Complexity.Interaction (History encReplyInput)
open scoped ENNReal

variable {I : Type}

/-! ### Computable modular matrix powering and polynomial coefficients -/

/-- Compute `min N (2 ^ k)` by repeated unary doubling capped at `N`. -/
private def boundedTwoPow (N k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc _ => min N (2 * acc)) (min N 1)

/-- Tabulate the base matrix `F.matrix ι mod max p 1` in row-major order as a list of length
`N * N`, querying `F.evalBase` on Boolean points `(binaryWord m i, binaryWord m j)`. -/
private def baseMatrixMod (F : Family I) (ι : I) (p N : ℕ) : List ℕ :=
  let m := F.dim ι
  let q := max p 1
  (List.range (N * N)).map fun idx =>
    let i := idx / N
    let j := idx % N
    F.evalBase ι p ((binaryWord m i ++ binaryWord m j).map Bool.toNat) % q

/-- Square a row-major `N × N` matrix list modulo `max p 1`. -/
private def matSquareMod (p N : ℕ) (A : List ℕ) : List ℕ :=
  let q := max p 1
  (List.range (N * N)).map fun idx =>
    let i := idx / N
    let j := idx % N
    (List.range N).foldl (fun acc k =>
      (acc + A.getD (i * N + k) 0 * A.getD (k * N + j) 0) % q) 0

/-- Repeatedly square an `N × N` matrix list `r` times modulo `max p 1`. -/
private def matPowTwoPowMod (p N : ℕ) (A : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc _ => matSquareMod p N acc) A

/-- Tabulate `c ↦ M̃(w, c)` (`isCol = false`) or `c ↦ M̃(c, w)` (`isCol = true`) for `c < N`
modulo `max p 1`. -/
private def sliceTableMod (isCol : Bool) (p m N : ℕ) (A w : List ℕ) : List ℕ :=
  let q := max p 1
  let inds := (List.range N).map fun idx => evalIndicatorMod q (binaryWord m idx) w
  (List.range N).map fun c =>
    (List.range N).foldl (fun acc idx =>
      (acc + A.getD (if isCol then c * N + idx else idx * N + c) 0 * inds.getD idx 0) % q) 0

/-- Evaluate the linear factor `f(r, bit, suf)` modulo `max p 1` for a single multilinear table
`T`, bit `bit`, suffix index `sIdx`, prefix count `P`, suffix count `S`, and precomputed prefix
indicators `prefInds`. -/
private def evalSliceMod (p P S sIdx bit : ℕ) (T prefInds : List ℕ) : ℕ :=
  let q := max p 1
  (List.range P).foldl (fun acc pIdx =>
    (acc + T.getD ((2 * pIdx + bit) * S + sIdx) 0 * prefInds.getD pIdx 0) % q) 0

/-- Division-free three-coefficient list `[c₀, c₁, c₂]` modulo `max p 1` for round `k` of sumcheck
on the product of two multilinear tables `R` and `C` of size `N`. -/
private def sumcheckProdCoeffs (p m k N : ℕ) (R C zs : List ℕ) : List ℕ :=
  let q := max p 1
  let P := boundedTwoPow N k
  let S := boundedTwoPow N (m - (k + 1))
  let prefInds := (List.range P).map fun pIdx => evalIndicatorMod q (binaryWord k pIdx) zs
  let c0 := (List.range S).foldl (fun acc sIdx =>
    let f0 := evalSliceMod p P S sIdx 0 R prefInds
    let g0 := evalSliceMod p P S sIdx 0 C prefInds
    (acc + f0 * g0) % q) 0
  let c1 := (List.range S).foldl (fun acc sIdx =>
    let f0 := evalSliceMod p P S sIdx 0 R prefInds
    let df := subModNat q (evalSliceMod p P S sIdx 1 R prefInds) f0
    let g0 := evalSliceMod p P S sIdx 0 C prefInds
    let dg := subModNat q (evalSliceMod p P S sIdx 1 C prefInds) g0
    (acc + (f0 * dg + df * g0)) % q) 0
  let c2 := (List.range S).foldl (fun acc sIdx =>
    let f0 := evalSliceMod p P S sIdx 0 R prefInds
    let df := subModNat q (evalSliceMod p P S sIdx 1 R prefInds) f0
    let g0 := evalSliceMod p P S sIdx 0 C prefInds
    let dg := subModNat q (evalSliceMod p P S sIdx 1 C prefInds) g0
    (acc + df * dg) % q) 0
  [c0, c1, c2]

/-- Multiply a coefficient list by the linear polynomial `c₀ + c₁ X` modulo `q`. -/
private def mulLinearMod (q c₀ c₁ : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).map fun d =>
    (c₀ * cs.getD d 0 + if d = 0 then 0 else c₁ * cs.getD (d - 1) 0) % q

/-- Coefficients of the restriction of `indicatorPoly a` to the line through `y` and `w`, modulo
`max p 1`. -/
private def lineIndicatorCoeffs (p k : ℕ) (a : List Bool) (y w : List ℕ) : List ℕ :=
  let q := max p 1
  (List.range k).foldl (fun cs j =>
    let yj := y.getD j 0
    let wj := w.getD j 0
    if a.getD j false then
      mulLinearMod q (yj % q) (subModNat q wj yj) cs
    else
      mulLinearMod q (subModNat q 1 yj) (subModNat q yj wj) cs) [1 % q]

/-- Coefficients of `restrictLine y w W` modulo `max p 1`, summing over `idx < M`. -/
private def linePolyCoeffs (p k M : ℕ) (W y w : List ℕ) : List ℕ :=
  let q := max p 1
  (List.range M).foldl (fun acc idx =>
    let coeff := W.getD idx 0 % q
    let term := Polynomial.scaleCoeffListMod q coeff
      (lineIndicatorCoeffs p k (binaryWord k idx) y w)
    Polynomial.addCoeffListMod q acc term) (List.replicate (k + 1) 0)

/-- Honest prover reply parameterized by an explicit unary table size `N` (`2 ^ F.dim a.index` on
real runs). -/
private def honestReplyWithSize (F : Family I) (a : Instance I) (h : History)
    (_ : List Bool) (N : ℕ) : List Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let cs := historyChallenges h
  let ℓ := cs.length / (m + 1)
  let j := cs.length % (m + 1)
  if h.length % 2 = 1 || t ≤ ℓ then []
  else
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) cs ℓ
    let zs := cs.drop ((m + 1) * ℓ)
    let mat := matPowTwoPowMod p N (baseMatrixMod F a.index p N) (t - 1 - ℓ)
    if j < m then
      let R := sliceTableMod false p m N mat (pt.take m)
      let C := sliceTableMod true p m N mat ((pt.drop m).take m)
      encodeResidues p (sumcheckProdCoeffs p m j N R C zs)
    else
      encodeResidues p (linePolyCoeffs p (m + m) (N * N) mat
        (pt.take m ++ zs) (zs ++ (pt.drop m).take m))

/-- **The computable deterministic honest prover reply** after the history `h`: empty on challenge
announcements or past level `t`; on the `j`-th request of level `ℓ < t`, the encoded sumcheck
round polynomial (`j < m`) or line-restriction polynomial (`j = m`) for `M ^ 2 ^ (t - 1 - ℓ)`
modulo `modulus F a.index`. -/
def honestReply (F : Family I) (a : Instance I) (h : History) (q : List Bool) : List Bool :=
  honestReplyWithSize F a h q (2 ^ F.dim a.index)

/-- The deterministic prover of `honestReply`, whose state is the history. -/
noncomputable abbrev honestProver (F : Family I) (a : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (honestReply F a)

/-! ### Basic size and value bounds -/

private theorem boundedTwoPow_eq {N k : ℕ} (h : 2 ^ k ≤ N) : boundedTwoPow N k = 2 ^ k := by
  unfold boundedTwoPow
  induction k with
  | zero => exact Nat.min_eq_right (by simpa using h)
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hk : 2 ^ k ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans h
    rw [ih hk, Nat.min_eq_right (show 2 * 2 ^ k ≤ N by rw [Nat.mul_comm, ← pow_succ]; exact h),
      Nat.mul_comm, ← pow_succ]

private theorem foldl_add_mod_lt {α : Type} {q : ℕ} (hq : 0 < q) (xs : List α) (f : α → ℕ)
    {init : ℕ} (hi : init < q) :
    xs.foldl (fun acc x => (acc + f x) % q) init < q := by
  induction xs generalizing init with
  | nil => exact hi
  | cons a xs ih =>
    rw [List.foldl_cons]
    exact ih (Nat.mod_lt _ hq)

private theorem foldl_add_mod_natCast {α : Type} {p : ℕ} [NeZero p] (xs : List α) (f : α → ℕ)
    (init : ℕ) :
    ((xs.foldl (fun acc x => (acc + f x) % max p 1) init : ℕ) : ZMod p) =
      (init : ZMod p) + (xs.map fun x => (f x : ZMod p)).sum := by
  have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [hmax, ZMod.natCast_mod, Nat.cast_add, List.map_cons, List.sum_cons]
    ring

private theorem foldl_range_add_mod_natCast {p : ℕ} [NeZero p] (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).foldl (fun acc k => (acc + f k) % max p 1) 0 : ℕ) : ZMod p) =
      ∑ k ∈ Finset.range n, (f k : ZMod p) := by
  rw [foldl_add_mod_natCast, Nat.cast_zero, zero_add,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem length_baseMatrixMod (F : Family I) (ι : I) (p N : ℕ) :
    (baseMatrixMod F ι p N).length = N * N := by
  simp [baseMatrixMod]

private theorem mem_baseMatrixMod_lt (F : Family I) (ι : I) (p N : ℕ) {v : ℕ}
    (hv : v ∈ baseMatrixMod F ι p N) : v < max p 1 := by
  simp only [baseMatrixMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem length_matSquareMod (p N : ℕ) (A : List ℕ) :
    (matSquareMod p N A).length = N * N := by
  simp [matSquareMod]

private theorem mem_matSquareMod_lt (p N : ℕ) (A : List ℕ) {v : ℕ}
    (hv : v ∈ matSquareMod p N A) : v < max p 1 := by
  simp only [matSquareMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact foldl_add_mod_lt (by omega) _ _ (by omega)

private theorem length_sumcheckProdCoeffs (p m k N : ℕ) (R C zs : List ℕ) :
    (sumcheckProdCoeffs p m k N R C zs).length = 3 := rfl

private theorem mem_sumcheckProdCoeffs_lt (p m k N : ℕ) (R C zs : List ℕ) {v : ℕ}
    (hv : v ∈ sumcheckProdCoeffs p m k N R C zs) : v < max p 1 := by
  simp only [sumcheckProdCoeffs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> exact foldl_add_mod_lt (by omega) _ _ (by omega)

private theorem length_mulLinearMod (q c₀ c₁ : ℕ) (cs : List ℕ) :
    (mulLinearMod q c₀ c₁ cs).length = cs.length + 1 := by
  simp [mulLinearMod]

private theorem mem_mulLinearMod_lt {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) (cs : List ℕ) {v : ℕ}
    (hv : v ∈ mulLinearMod q c₀ c₁ cs) : v < q := by
  simp only [mulLinearMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ hq

private theorem lineIndicatorCoeffs_spec (p k : ℕ) (a : List Bool) (y w : List ℕ) :
    (lineIndicatorCoeffs p k a y w).length = k + 1 ∧
      ∀ v ∈ lineIndicatorCoeffs p k a y w, v < max p 1 := by
  unfold lineIndicatorCoeffs
  induction k with
  | zero =>
    refine ⟨rfl, fun v hv => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hv
    subst hv
    exact Nat.mod_lt _ (by omega)
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · exact ⟨by rw [length_mulLinearMod, ih.1], fun v hv => mem_mulLinearMod_lt (by omega) _ _ _ hv⟩
    · exact ⟨by rw [length_mulLinearMod, ih.1], fun v hv => mem_mulLinearMod_lt (by omega) _ _ _ hv⟩

private theorem linePolyCoeffs_spec (p k M : ℕ) (W y w : List ℕ) :
    (linePolyCoeffs p k M W y w).length = k + 1 ∧
      ∀ v ∈ linePolyCoeffs p k M W y w, v < max p 1 := by
  unfold linePolyCoeffs
  induction M with
  | zero =>
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.mem_replicate] at hv
    omega
  | succ M ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (Polynomial.scaleCoeffListMod (max p 1) (W.getD M 0 % max p 1)
        (lineIndicatorCoeffs p k (binaryWord k M) y w)).length = k + 1 := by
      rw [Polynomial.scaleCoeffListMod_length, (lineIndicatorCoeffs_spec p k _ y w).1]
    refine ⟨by rw [Polynomial.addCoeffListMod_length, ih.1, hlen, max_self],
      fun v hv => ?_⟩
    have hv' := Polynomial.addCoeffListMod_lt (max p 1) _ _ hv
    simpa only [max_eq_left (le_max_right p 1)] using hv'

private theorem length_encodeResidues {p : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    (encodeResidues p l).length = l.length * elemWidth p := by
  induction l with
  | nil => simp [encodeResidues]
  | cons a l ih =>
    have ha : a < 2 ^ elemWidth p :=
      (hl a List.mem_cons_self).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
    rw [encodeResidues, List.flatMap_cons, List.length_append, length_binaryWord ha]
    have ih' := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    simp only [encodeResidues] at ih'
    rw [ih', List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Every reply of `honestReply` has length at most `(2 * m + 3) * elemWidth p`. -/
theorem length_honestReply_le (F : Family I) (a : Instance I) (h : History) (q : List Bool) :
    (honestReply F a h q).length ≤ (2 * F.dim a.index + 3) * elemWidth (modulus F a.index) := by
  have hmax : max (modulus F a.index) 1 = modulus F a.index :=
    max_eq_left (modulus_spec F a.index).1.one_le
  unfold honestReply honestReplyWithSize
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · rw [length_encodeResidues _ (fun c hc => hmax ▸ mem_sumcheckProdCoeffs_lt _ _ _ _ _ _ _ hc),
      length_sumcheckProdCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [length_encodeResidues _ (fun c hc => hmax ▸ (linePolyCoeffs_spec ..).2 c hc),
      (linePolyCoeffs_spec ..).1]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Algebraic correctness and perfect completeness -/

private theorem binaryValue_append (w₁ w₂ : List Bool) :
    binaryValue (w₁ ++ w₂) = binaryValue w₁ * 2 ^ w₂.length + binaryValue w₂ := by
  induction w₂ using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w₂ b ih =>
    rw [← List.append_assoc, binaryValue_snoc, ih, binaryValue_snoc, List.length_append,
      List.length_singleton, Nat.pow_succ]
    ring

/-- Interpret a row-major list `A` as a `2 ^ m × 2 ^ m` matrix over `ZMod p`. -/
private def matOfList (p m : ℕ) (A : List ℕ) :
    Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p) :=
  fun u v =>
    ((A.getD (binaryValue (List.ofFn u) * 2 ^ m + binaryValue (List.ofFn v)) 0 : ℕ) : ZMod p)

private theorem table_matOfList (p m : ℕ) (A : List ℕ) :
    table (matOfList p m A) = tableFn p (m + m) A := by
  funext x
  simp only [table, matOfList, tableFn]
  congr 2
  have happ : List.ofFn x = List.ofFn (x ∘ Fin.castAdd m) ++ List.ofFn (x ∘ Fin.natAdd m) := by
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := x)).symm
  rw [happ, binaryValue_append, List.length_ofFn]

private theorem matOfList_baseMatrixMod (F : Family I) (ι : I) (p : ℕ) [hp : Fact p.Prime] :
    matOfList p (F.dim ι) (baseMatrixMod F ι p (2 ^ F.dim ι)) =
      (F.matrix ι).map (Nat.cast : ℕ → ZMod p) := by
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  funext u v
  dsimp only [matOfList, baseMatrixMod]
  set i := binaryValue (List.ofFn u)
  set j := binaryValue (List.ofFn v)
  have hi : i < 2 ^ F.dim ι := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hj : j < 2 ^ F.dim ι := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn v)
  have hidx : i * 2 ^ F.dim ι + j < 2 ^ F.dim ι * 2 ^ F.dim ι := by
    have : (i + 1) * 2 ^ F.dim ι ≤ 2 ^ F.dim ι * 2 ^ F.dim ι := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this
    omega
  have hdiv : (i * 2 ^ F.dim ι + j) / 2 ^ F.dim ι = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hj, zero_add]
  have hmod : (i * 2 ^ F.dim ι + j) % 2 ^ F.dim ι = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hwi : binaryWord (F.dim ι) i = List.ofFn u := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn u)
  have hwj : binaryWord (F.dim ι) j = List.ofFn v := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn v)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, hdiv, hmod, hwi, hwj, hmax, ZMod.natCast_mod]
  rw [F.evalBase_spec ι p hp.out, vecOfList_map_toNat p (by simp),
    ofList_append (by simp) (by simp), ofList_ofFn, ofList_ofFn, eval_multilinearExtension,
    table_append]

private theorem matOfList_matSquareMod {p m : ℕ} [NeZero p] (A : List ℕ) :
    matOfList p m (matSquareMod p (2 ^ m) A) = matOfList p m A * matOfList p m A := by
  funext u v
  set i := binaryValue (List.ofFn u)
  set j := binaryValue (List.ofFn v)
  have hi : i < 2 ^ m := by simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hj : j < 2 ^ m := by simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn v)
  have hidx : i * 2 ^ m + j < 2 ^ m * 2 ^ m := by
    have : (i + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this
    omega
  have hdiv : (i * 2 ^ m + j) / 2 ^ m = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hj, zero_add]
  have hmod : (i * 2 ^ m + j) % 2 ^ m = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  dsimp only [matOfList, matSquareMod]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, hdiv, hmod]
  rw [foldl_range_add_mod_natCast, Matrix.mul_apply]
  have hsum := sum_binaryWord m fun w =>
    ((A.getD (i * 2 ^ m + binaryValue w) 0 * A.getD (binaryValue w * 2 ^ m + j) 0 : ℕ) : ZMod p)
  simp only [binaryValue_binaryWord, Nat.cast_mul] at hsum
  simp_rw [Nat.cast_mul]
  exact hsum

private theorem matOfList_matPowTwoPowMod {p m : ℕ} [NeZero p] (A : List ℕ) :
    ∀ r, matOfList p m (matPowTwoPowMod p (2 ^ m) A r) = matOfList p m A ^ 2 ^ r
  | 0 => by simp [matPowTwoPowMod]
  | r + 1 => by
    unfold matPowTwoPowMod
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      matOfList_matSquareMod]
    change matOfList p m (matPowTwoPowMod p (2 ^ m) A r) *
        matOfList p m (matPowTwoPowMod p (2 ^ m) A r) = _
    rw [matOfList_matPowTwoPowMod A r, pow_succ, pow_mul, sq]

private theorem tableFn_sliceTableMod {p m : ℕ} [NeZero p] (isCol : Bool) (A w : List ℕ)
    (c : Fin m → Bool) :
    tableFn p m (sliceTableMod isCol p m (2 ^ m) A w) c =
      eval (if isCol then Fin.append (bitPoint c) (vecOfList p m w)
          else Fin.append (vecOfList p m w) (bitPoint c))
        (multilinearExtension (table (matOfList p m A))) := by
  have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
  set ic := binaryValue (List.ofFn c)
  have hic : ic < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn c)
  dsimp only [tableFn, sliceTableMod]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hic]
  simp only [Option.map_some, Option.getD_some]
  rw [foldl_range_add_mod_natCast]
  have hsum := sum_binaryWord m fun bits =>
    ((A.getD (if isCol then ic * 2 ^ m + binaryValue bits
        else binaryValue bits * 2 ^ m + ic) 0 : ℕ) :
      ZMod p) * ((evalIndicatorMod p bits w : ℕ) : ZMod p)
  simp only [binaryValue_binaryWord] at hsum
  have hstep :
      ∑ idx ∈ Finset.range (2 ^ m),
        ((A.getD (if isCol then ic * 2 ^ m + idx else idx * 2 ^ m + ic) 0 *
          ((List.range (2 ^ m)).map fun x =>
            evalIndicatorMod (max p 1) (binaryWord m x) w).getD idx 0 : ℕ) : ZMod p) =
      ∑ b : Fin m → Bool,
        (if isCol then matOfList p m A c b else matOfList p m A b c) *
          eval (vecOfList p m w) (indicatorPoly b) := by
    calc _ = ∑ idx ∈ Finset.range (2 ^ m),
          ((A.getD (if isCol then ic * 2 ^ m + idx else idx * 2 ^ m + ic) 0 : ℕ) : ZMod p) *
            ((evalIndicatorMod p (binaryWord m idx) w : ℕ) : ZMod p) := by
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hidx' := Finset.mem_range.mp hidx
          simp [hmax, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx']
      _ = _ := by
          rw [hsum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [natCast_evalIndicatorMod]
          cases isCol <;> rfl
  rw [hstep]
  cases isCol
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      (eval_multilinearExtension_table_append_bitPoint_right (matOfList p m A)
        (vecOfList p m w) c).symm
  · simpa only [↓reduceIte] using
      (eval_multilinearExtension_table_append_bitPoint_left (matOfList p m A)
        c (vecOfList p m w)).symm

private theorem multilinearExtension_rowTableMod {p m : ℕ} [NeZero p] (A u : List ℕ) :
    multilinearExtension (tableFn p m (sliceTableMod false p m (2 ^ m) A u)) =
      rowPoly (matOfList p m A) (vecOfList p m u) := by
  unfold rowPoly
  congr 1
  funext c
  simpa only [Bool.false_eq_true, ↓reduceIte] using tableFn_sliceTableMod false A u c

private theorem multilinearExtension_colTableMod {p m : ℕ} [NeZero p] (A v : List ℕ) :
    multilinearExtension (tableFn p m (sliceTableMod true p m (2 ^ m) A v)) =
      colPoly (matOfList p m A) (vecOfList p m v) := by
  unfold colPoly
  congr 1
  funext c
  simpa only [↓reduceIte] using tableFn_sliceTableMod true A v c

/-- Split a length-`m` Boolean vector around position `k < m` into prefix, bit `k`, and suffix. -/
private def splitAtEquiv {m k : ℕ} (hk : k < m) :
    (Fin m → Bool) ≃ (Fin k → Bool) × Bool × (Fin (m - (k + 1)) → Bool) where
  toFun a :=
    (fun j => a ⟨j.val, by omega⟩, a ⟨k, hk⟩, fun j => a ⟨k + 1 + j.val, by omega⟩)
  invFun t j :=
    if h1 : j.val < k then t.1 ⟨j.val, h1⟩
    else if h2 : j.val = k then t.2.1
    else t.2.2 ⟨j.val - (k + 1), by omega⟩
  left_inv a := by
    funext j
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1
      exact Fin.ext h2.symm
    · congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv t := by
    rcases t with ⟨pref, bit, suf⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
    · simp [j.isLt]
    · simp
    · have h1 : ¬ k + 1 + j.val < k := by omega
      have h2 : ¬ k + 1 + j.val = k := by omega
      simp [h1, h2]

private theorem ofFn_splitAtEquiv_symm {m k : ℕ} (hk : k < m)
    (pref : Fin k → Bool) (bit : Bool) (suf : Fin (m - (k + 1)) → Bool) :
    List.ofFn ((splitAtEquiv hk).symm (pref, bit, suf)) =
      List.ofFn pref ++ [bit] ++ List.ofFn suf := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  simp only [List.getElem_ofFn, splitAtEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : j < k
  · rw [dite_eq_left h1, List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    simp
  · by_cases h2 : j = k
    · subst h2
      rw [dite_eq_right h1, dite_eq_left rfl, List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]
      simp
    · rw [dite_eq_right h1, dite_eq_right h2, List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.length_singleton, List.getElem_ofFn]

private theorem binaryValue_splitAtEquiv_symm {m k : ℕ} (hk : k < m)
    (pref : Fin k → Bool) (bit : Bool) (suf : Fin (m - (k + 1)) → Bool) :
    binaryValue (List.ofFn ((splitAtEquiv hk).symm (pref, bit, suf))) =
      (2 * binaryValue (List.ofFn pref) + bit.toNat) * 2 ^ (m - (k + 1)) +
        binaryValue (List.ofFn suf) := by
  rw [ofFn_splitAtEquiv_symm hk, binaryValue_append, binaryValue_snoc, List.length_ofFn]

private theorem evalSliceMod_natCast {p m k : ℕ} [NeZero p] (hk : k < m)
    (T zs : List ℕ) (bit : Bool) (suf : Fin (m - (k + 1)) → Bool) :
    let q := max p 1
    let P := 2 ^ k
    let S := 2 ^ (m - (k + 1))
    let prefInds := (List.range P).map fun pIdx => evalIndicatorMod q (binaryWord k pIdx) zs
    ((evalSliceMod p P S (binaryValue (List.ofFn suf)) bit.toNat T prefInds : ℕ) : ZMod p) =
      ∑ pref : Fin k → Bool,
        tableFn p m T ((splitAtEquiv hk).symm (pref, bit, suf)) *
          eval (vecOfList p k zs) (indicatorPoly pref) := by
  have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
  dsimp only [evalSliceMod]
  rw [foldl_range_add_mod_natCast]
  have hsum := sum_binaryWord k fun w =>
    ((T.getD ((2 * binaryValue w + bit.toNat) * 2 ^ (m - (k + 1)) +
      binaryValue (List.ofFn suf)) 0 : ℕ) : ZMod p) *
      ((evalIndicatorMod p w zs : ℕ) : ZMod p)
  simp only [binaryValue_binaryWord] at hsum
  calc ∑ pIdx ∈ Finset.range (2 ^ k),
        ((T.getD ((2 * pIdx + bit.toNat) * 2 ^ (m - (k + 1)) + binaryValue (List.ofFn suf)) 0 *
          ((List.range (2 ^ k)).map fun x =>
            evalIndicatorMod (max p 1) (binaryWord k x) zs).getD pIdx 0 : ℕ) : ZMod p)
      = ∑ pIdx ∈ Finset.range (2 ^ k),
          ((T.getD ((2 * pIdx + bit.toNat) * 2 ^ (m - (k + 1)) + binaryValue (List.ofFn suf)) 0 :
            ℕ) : ZMod p) * ((evalIndicatorMod p (binaryWord k pIdx) zs : ℕ) : ZMod p) := by
        refine Finset.sum_congr rfl fun pIdx hpIdx => ?_
        have hp' := Finset.mem_range.mp hpIdx
        simp [hmax, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp']
    _ = ∑ pref : Fin k → Bool,
          tableFn p m T ((splitAtEquiv hk).symm (pref, bit, suf)) *
            eval (vecOfList p k zs) (indicatorPoly pref) := by
        rw [hsum]
        refine Finset.sum_congr rfl fun pref _ => ?_
        rw [natCast_evalIndicatorMod, tableFn, binaryValue_splitAtEquiv_symm hk]

private theorem aeval_indicatorPoly_splitAt_eq {p m k : ℕ} [Fact p.Prime] (hk : k < m)
    (r : Fin k → ZMod p) (pref : Fin k → Bool) (bit : Bool) :
    let f : Fin m → Polynomial (ZMod p) := fun j =>
      if h1 : j.val < k then
        Polynomial.C (if pref ⟨j.val, h1⟩ then r ⟨j.val, h1⟩ else 1 - r ⟨j.val, h1⟩)
      else if j.val = k then if bit then Polynomial.X else 1 - Polynomial.X
      else 1
    ∏ j : Fin m, f j =
      Polynomial.C (eval r (indicatorPoly pref)) *
        (if bit then Polynomial.X else 1 - Polynomial.X) := by
  intro f
  have hsplit : (Finset.univ : Finset (Fin m)) =
      (Finset.univ.filter fun j : Fin m => j.val < k) ∪
        ({⟨k, hk⟩} ∪ Finset.univ.filter fun j : Fin m => k < j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Fin.ext_iff, true_and, true_iff]
    omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hj1 hj2
    omega), Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hj1 hj2
    omega)]
  have hlow : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), f j =
      Polynomial.C (eval r (indicatorPoly pref)) := by
    rw [eval_indicatorPoly_apply, map_prod]
    refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun j hj => by simp [f, (Finset.mem_filter.mp hj).2])
  have hhi : ∏ j ∈ Finset.univ.filter (fun j : Fin m => k < j.val), f j = 1 :=
    Finset.prod_eq_one fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 : ¬ j.val < k := by omega
      have h2 : ¬ j.val = k := by omega
      simp [f, h1, h2]
  rw [hlow, hhi, mul_one, Finset.prod_singleton]
  simp [f]

private theorem aeval_indicatorPoly_splitAt {p m k : ℕ} [Fact p.Prime] (hk : k < m)
    (r : Fin k → ZMod p) (suf : Fin (m - (k + 1)) → Bool)
    (pref : Fin k → Bool) (bit : Bool) (suf' : Fin (m - (k + 1)) → Bool) :
    let φ : Fin m → Polynomial (ZMod p) := fun j =>
      if h : j.val < k then Polynomial.C (r ⟨j.val, h⟩)
      else if h2 : j.val = k then Polynomial.X
      else Polynomial.C (if suf ⟨j.val - (k + 1), by omega⟩ then 1 else 0)
    MvPolynomial.aeval φ
        (indicatorPoly (R := ZMod p) ((splitAtEquiv hk).symm (pref, bit, suf'))) =
      if suf' = suf then
        Polynomial.C (eval r (indicatorPoly pref)) *
          (if bit then Polynomial.X else 1 - Polynomial.X)
      else 0 := by
  intro φ
  rw [indicatorPoly, map_prod]
  have hfac (j : Fin m) :
      MvPolynomial.aeval φ (if ((splitAtEquiv hk).symm (pref, bit, suf')) j then
          (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod p)) else 1 - MvPolynomial.X j) =
        if h1 : j.val < k then
          Polynomial.C (if pref ⟨j.val, h1⟩ then r ⟨j.val, h1⟩ else 1 - r ⟨j.val, h1⟩)
        else if h2 : j.val = k then
          if bit then Polynomial.X else 1 - Polynomial.X
        else if suf' ⟨j.val - (k + 1), by omega⟩ = suf ⟨j.val - (k + 1), by omega⟩ then 1
        else 0 := by
    by_cases h1 : j.val < k
    · simp only [splitAtEquiv, Equiv.coe_fn_symm_mk, h1, ↓reduceDIte]
      cases pref ⟨j.val, h1⟩ <;> simp [φ, h1]
    · by_cases h2 : j.val = k
      · simp only [splitAtEquiv, Equiv.coe_fn_symm_mk, h2, ↓reduceDIte]
        cases bit <;> simp [φ, h2]
      · simp only [splitAtEquiv, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
        cases hs1 : suf' ⟨j.val - (k + 1), by omega⟩ <;>
          cases hs2 : suf ⟨j.val - (k + 1), by omega⟩ <;>
          simp [φ, h1, h2, hs2]
  simp_rw [hfac]
  by_cases hs : suf' = suf
  · subst hs
    simpa only [↓reduceIte, dite_eq_ite] using aeval_indicatorPoly_splitAt_eq hk r pref bit
  · simp only [hs, ↓reduceIte]
    have hex : ∃ i : Fin (m - (k + 1)), suf' i ≠ suf i := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (i := ⟨k + 1 + i.val, by omega⟩) (Finset.mem_univ _) ?_
    have h1 : ¬ k + 1 + i.val < k := by omega
    have h2 : ¬ k + 1 + i.val = k := by omega
    simp [h1, h2, hi]

private theorem aeval_multilinearExtension_splitAt {p m k : ℕ} [hp : Fact p.Prime] (hk : k < m)
    (T zs : List ℕ) (suf : Fin (m - (k + 1)) → Bool) :
    let q := max p 1
    let P := 2 ^ k
    let S := 2 ^ (m - (k + 1))
    let prefInds := (List.range P).map fun pIdx => evalIndicatorMod q (binaryWord k pIdx) zs
    let f0 := evalSliceMod p P S (binaryValue (List.ofFn suf)) 0 T prefInds
    let f1 := evalSliceMod p P S (binaryValue (List.ofFn suf)) 1 T prefInds
    let φ : Fin m → Polynomial (ZMod p) := fun j =>
      if h : j.val < k then Polynomial.C (vecOfList p k zs ⟨j.val, h⟩)
      else if h2 : j.val = k then Polynomial.X
      else Polynomial.C (if suf ⟨j.val - (k + 1), by omega⟩ then 1 else 0)
    MvPolynomial.aeval φ (multilinearExtension (tableFn p m T)) =
      Polynomial.C (f0 : ZMod p) +
        Polynomial.C ((subModNat q f1 f0 : ℕ) : ZMod p) * Polynomial.X := by
  intro q P S prefInds f0 f1 φ
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  have hφ : ∀ pref bit suf',
      MvPolynomial.aeval φ
          (indicatorPoly (R := ZMod p) ((splitAtEquiv hk).symm (pref, bit, suf'))) =
        if suf' = suf then
          Polynomial.C (eval (vecOfList p k zs) (indicatorPoly pref)) *
            (if bit then Polynomial.X else 1 - Polynomial.X)
        else 0 := fun pref bit suf' =>
    aeval_indicatorPoly_splitAt hk (vecOfList p k zs) suf pref bit suf'
  rw [multilinearExtension, map_sum]
  rw [← Fintype.sum_equiv (splitAtEquiv hk).symm _ _ fun _ => rfl]
  simp_rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, hφ, Fintype.sum_prod_type]
  have hcollapse : ∀ (pref : Fin k → Bool) (bit : Bool),
      ∑ suf' : Fin (m - (k + 1)) → Bool,
        Polynomial.C (tableFn p m T ((splitAtEquiv hk).symm (pref, bit, suf'))) *
          (if suf' = suf then Polynomial.C (eval (vecOfList p k zs) (indicatorPoly pref)) *
            (if bit then Polynomial.X else 1 - Polynomial.X) else 0) =
      Polynomial.C (tableFn p m T ((splitAtEquiv hk).symm (pref, bit, suf)) *
          eval (vecOfList p k zs) (indicatorPoly pref)) *
        (if bit then Polynomial.X else 1 - Polynomial.X) := fun pref bit => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← mul_assoc, ← map_mul]
  simp_rw [hcollapse, Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
  have hf0 : (f0 : ZMod p) = ∑ pref : Fin k → Bool,
      tableFn p m T ((splitAtEquiv hk).symm (pref, false, suf)) *
        eval (vecOfList p k zs) (indicatorPoly pref) := by
    simpa [f0, Bool.toNat_false] using evalSliceMod_natCast hk T zs false suf
  have hf1 : (f1 : ZMod p) = ∑ pref : Fin k → Bool,
      tableFn p m T ((splitAtEquiv hk).symm (pref, true, suf)) *
        eval (vecOfList p k zs) (indicatorPoly pref) := by
    simpa [f1, Bool.toNat_true] using evalSliceMod_natCast hk T zs true suf
  have hq : q = p := hmax
  rw [← hf0, ← hf1, hq, natCast_subModNat, map_sub]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private theorem ofNatCoeffList_sumcheckProdCoeffs {p m k : ℕ} [hp : Fact p.Prime] (hk : k < m)
    (R C zs : List ℕ) :
    Polynomial.ofNatCoeffList p (sumcheckProdCoeffs p m k (2 ^ m) R C zs) =
      Sumcheck.roundPoly
        (multilinearExtension (tableFn p m R) * multilinearExtension (tableFn p m C))
        (vecOfList p k zs) := by
  have hP : boundedTwoPow (2 ^ m) k = 2 ^ k :=
    boundedTwoPow_eq (Nat.pow_le_pow_right (by decide) hk.le)
  have hS : boundedTwoPow (2 ^ m) (m - (k + 1)) = 2 ^ (m - (k + 1)) :=
    boundedTwoPow_eq (Nat.pow_le_pow_right (by decide) (by omega))
  unfold sumcheckProdCoeffs
  simp only [hP, hS]
  set P := 2 ^ k
  set S := 2 ^ (m - (k + 1))
  set prefInds := (List.range P).map fun pIdx => evalIndicatorMod (max p 1) (binaryWord k pIdx) zs
  have hof : Polynomial.ofNatCoeffList p
      [(List.range S).foldl (fun acc sIdx =>
          (acc + evalSliceMod p P S sIdx 0 R prefInds *
            evalSliceMod p P S sIdx 0 C prefInds) % max p 1) 0,
       (List.range S).foldl (fun acc sIdx =>
          (acc + (evalSliceMod p P S sIdx 0 R prefInds *
              subModNat (max p 1) (evalSliceMod p P S sIdx 1 C prefInds)
                (evalSliceMod p P S sIdx 0 C prefInds) +
            subModNat (max p 1) (evalSliceMod p P S sIdx 1 R prefInds)
              (evalSliceMod p P S sIdx 0 R prefInds) *
              evalSliceMod p P S sIdx 0 C prefInds)) % max p 1) 0,
       (List.range S).foldl (fun acc sIdx =>
          (acc + subModNat (max p 1) (evalSliceMod p P S sIdx 1 R prefInds)
              (evalSliceMod p P S sIdx 0 R prefInds) *
            subModNat (max p 1) (evalSliceMod p P S sIdx 1 C prefInds)
              (evalSliceMod p P S sIdx 0 C prefInds)) % max p 1) 0] =
      ∑ sIdx ∈ Finset.range S,
        (Polynomial.C (evalSliceMod p P S sIdx 0 R prefInds : ZMod p) +
          Polynomial.C ((subModNat (max p 1) (evalSliceMod p P S sIdx 1 R prefInds)
            (evalSliceMod p P S sIdx 0 R prefInds) : ℕ) : ZMod p) * Polynomial.X) *
        (Polynomial.C (evalSliceMod p P S sIdx 0 C prefInds : ZMod p) +
          Polynomial.C ((subModNat (max p 1) (evalSliceMod p P S sIdx 1 C prefInds)
            (evalSliceMod p P S sIdx 0 C prefInds) : ℕ) : ZMod p) * Polynomial.X) := by
    simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
      Polynomial.ofCoeffList_nil, mul_zero, add_zero, foldl_range_add_mod_natCast, map_sum,
      mul_add, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sIdx _ => ?_
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring
  rw [hof]
  have hsum := sum_binaryWord (m - (k + 1)) fun w =>
    let sIdx := binaryValue w
    (Polynomial.C (evalSliceMod p P S sIdx 0 R prefInds : ZMod p) +
      Polynomial.C ((subModNat (max p 1) (evalSliceMod p P S sIdx 1 R prefInds)
        (evalSliceMod p P S sIdx 0 R prefInds) : ℕ) : ZMod p) * Polynomial.X) *
    (Polynomial.C (evalSliceMod p P S sIdx 0 C prefInds : ZMod p) +
      Polynomial.C ((subModNat (max p 1) (evalSliceMod p P S sIdx 1 C prefInds)
        (evalSliceMod p P S sIdx 0 C prefInds) : ℕ) : ZMod p) * Polynomial.X)
  simp only [binaryValue_binaryWord] at hsum
  rw [hsum, Sumcheck.roundPoly]
  refine Finset.sum_congr rfl fun suf _ => ?_
  rw [map_mul, aeval_multilinearExtension_splitAt hk R zs suf,
    aeval_multilinearExtension_splitAt hk C zs suf]

private theorem ofNatCoeffList_mulLinearMod {p : ℕ} [NeZero p] (c₀ c₁ : ℕ) (cs : List ℕ) :
    Polynomial.ofNatCoeffList p (mulLinearMod (max p 1) c₀ c₁ cs) =
      (Polynomial.C (c₀ : ZMod p) + Polynomial.C (c₁ : ZMod p) * Polynomial.X) *
        Polynomial.ofNatCoeffList p cs := by
  have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
  have hgetD (l : List ℕ) (d : ℕ) :
      (l.map (Nat.cast : ℕ → ZMod p)).getD d 0 = (l.getD d 0 : ZMod p) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[d]? <;> simp
  ext d
  simp only [Polynomial.ofNatCoeffList, mulLinearMod, hmax, Polynomial.coeff_ofCoeffList,
    add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, hgetD]
  cases d with
  | zero =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.succ_pos _),
      Polynomial.coeff_X_mul_zero]
    simp [ZMod.natCast_mod]
  | succ d =>
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_ofCoeffList, hgetD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hd : d + 1 < cs.length + 1
    · rw [List.getElem?_range hd]
      simp [ZMod.natCast_mod]
    · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp

private theorem ofNatCoeffList_lineIndicatorCoeffs {p k : ℕ} [hp : Fact p.Prime]
    (a : Fin k → Bool) (y w : List ℕ) :
    Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k (List.ofFn a) y w) =
      ∏ j : Fin k,
        if a j then
          Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
            Polynomial.C (vecOfList p k y j)
        else
          1 - (Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
            Polynomial.C (vecOfList p k y j)) := by
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  have hprefix : ∀ n (hn : n ≤ k),
      Polynomial.ofNatCoeffList p
        ((List.range n).foldl (fun cs j =>
          let yj := y.getD j 0
          let wj := w.getD j 0
          if (List.ofFn a).getD j false then
            mulLinearMod (max p 1) (yj % max p 1) (subModNat (max p 1) wj yj) cs
          else
            mulLinearMod (max p 1) (subModNat (max p 1) 1 yj) (subModNat (max p 1) yj wj) cs)
          [1 % max p 1]) =
        ∏ j : Fin n,
          if a ⟨j.val, by omega⟩ then
            Polynomial.C (vecOfList p k w ⟨j.val, by omega⟩ -
              vecOfList p k y ⟨j.val, by omega⟩) * Polynomial.X +
              Polynomial.C (vecOfList p k y ⟨j.val, by omega⟩)
          else
            1 - (Polynomial.C (vecOfList p k w ⟨j.val, by omega⟩ -
              vecOfList p k y ⟨j.val, by omega⟩) * Polynomial.X +
              Polynomial.C (vecOfList p k y ⟨j.val, by omega⟩)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_singleton, hmax, ZMod.natCast_mod]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.prod_univ_castSucc]
      have hget : (List.ofFn a).getD n false = a ⟨n, by omega⟩ := by
        simp [List.getD_eq_getElem?_getD, show n < k by omega]
      rw [hget]
      cases ha : a ⟨n, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ofNatCoeffList_mulLinearMod, ih (Nat.le_of_succ_le hn)]
        simp only [hmax, natCast_subModNat, vecOfList, Nat.cast_one, Fin.val_castSucc, Fin.val_last,
          ha, Bool.false_eq_true, ↓reduceIte, map_sub, map_one]
        ring
      · simp only [↓reduceIte]
        rw [ofNatCoeffList_mulLinearMod, ih (Nat.le_of_succ_le hn)]
        simp only [hmax, ZMod.natCast_mod, natCast_subModNat, vecOfList, Fin.val_castSucc,
          Fin.val_last, ha, ↓reduceIte, map_sub]
        ring
  simpa [lineIndicatorCoeffs] using hprefix k le_rfl

private theorem ofNatCoeffList_linePolyCoeffs {p k : ℕ} [hp : Fact p.Prime] (W y w : List ℕ) :
    Polynomial.ofNatCoeffList p (linePolyCoeffs p k (2 ^ k) W y w) =
      restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) := by
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  have hfold : ∀ n,
      Polynomial.ofNatCoeffList p
        ((List.range n).foldl (fun acc idx =>
          Polynomial.addCoeffListMod (max p 1) acc
            (Polynomial.scaleCoeffListMod (max p 1) (W.getD idx 0 % max p 1)
              (lineIndicatorCoeffs p k (binaryWord k idx) y w)))
          (List.replicate (k + 1) 0)) =
        ∑ idx ∈ Finset.range n,
          Polynomial.C ((W.getD idx 0 : ℕ) : ZMod p) *
            Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k (binaryWord k idx) y w) := by
    intro n
    induction n with
    | zero =>
      simp [Polynomial.ofNatCoeffList, List.map_replicate]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      set acc := (List.range n).foldl (fun acc idx =>
        Polynomial.addCoeffListMod (max p 1) acc
          (Polynomial.scaleCoeffListMod (max p 1) (W.getD idx 0 % max p 1)
            (lineIndicatorCoeffs p k (binaryWord k idx) y w))) (List.replicate (k + 1) 0)
      rw [show Polynomial.addCoeffListMod (max p 1) acc
            (Polynomial.scaleCoeffListMod (max p 1) (W.getD n 0 % max p 1)
              (lineIndicatorCoeffs p k (binaryWord k n) y w)) =
          Polynomial.addCoeffListMod p acc
            (Polynomial.scaleCoeffListMod p (W.getD n 0 % p)
              (lineIndicatorCoeffs p k (binaryWord k n) y w)) by rw [hmax],
        Polynomial.ofNatCoeffList_addCoeffListMod, Polynomial.ofNatCoeffList_scaleCoeffListMod,
        Polynomial.smul_eq_C_mul, ZMod.natCast_mod, ih]
  rw [linePolyCoeffs, hfold]
  have hsum := sum_binaryWord k fun bits =>
    Polynomial.C ((W.getD (binaryValue bits) 0 : ℕ) : ZMod p) *
      Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k bits y w)
  simp only [binaryValue_binaryWord] at hsum
  rw [hsum, restrictLine, multilinearExtension, eval₂_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval₂_mul, eval₂_C, indicatorPoly, eval₂_prod, ofNatCoeffList_lineIndicatorCoeffs]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases a j <;> simp

private theorem historyChallenges_div_mod {h : History} {m ℓ k : ℕ} (hk : k ≤ m)
    (hlen : h.length = 2 * ((m + 1) * ℓ + k)) :
    (historyChallenges h).length / (m + 1) = ℓ ∧
      (historyChallenges h).length % (m + 1) = k ∧ h.length % 2 = 0 := by
  have hcs : (historyChallenges h).length = (m + 1) * ℓ + k := by
    rw [length_historyChallenges, hlen]
    omega
  refine ⟨?_, ?_, by omega⟩
  · rw [hcs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  · rw [hcs, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem honestReply_active (F : Family I) (a : Instance I) {h : History} {ℓ k : ℕ}
    (hℓ : ℓ < F.steps a.index) (hk : k ≤ F.dim a.index)
    (hlen : h.length = 2 * ((F.dim a.index + 1) * ℓ + k)) :
    let p := modulus F a.index
    let m := F.dim a.index
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ
    let zs := (historyChallenges h).drop ((m + 1) * ℓ)
    let mat := matPowTwoPowMod p (2 ^ m) (baseMatrixMod F a.index p (2 ^ m))
      (F.steps a.index - 1 - ℓ)
    honestReply F a h [] =
      if k < m then
        encodeResidues p (sumcheckProdCoeffs p m k (2 ^ m)
          (sliceTableMod false p m (2 ^ m) mat (pt.take m))
          (sliceTableMod true p m (2 ^ m) mat ((pt.drop m).take m)) zs)
      else
        encodeResidues p (linePolyCoeffs p (m + m) (2 ^ m * 2 ^ m) mat
          (pt.take m ++ zs) (zs ++ (pt.drop m).take m)) := by
  obtain ⟨hdiv, hmod, hpar⟩ := historyChallenges_div_mod hk hlen
  have hnotle : ¬ F.steps a.index ≤ ℓ := by omega
  simp only [honestReply, honestReplyWithSize, hdiv, hmod, hpar, hnotle, zero_ne_one,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- **Perfect completeness of the computable honest prover**: on every true entry claim,
`honestProver F a` is accepted by `wordVerifier F a` with probability `1`. -/
theorem acceptProb_wordVerifier_honestReply (F : Family I) (a : Instance I) (ha : a.Holds F) :
    acceptProb (wordVerifier F a) (honestProver F a) = 1 := by
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hmax : max (modulus F a.index) 1 = modulus F a.index := max_eq_left hp.out.one_le
  refine acceptProb_wordVerifier_of_honestHistory F a ha (honestReply F a) ?_ ?_
  · intro h ℓ k hℓ hk hlen _
    have hrep := honestReply_active F a hℓ hk.le hlen
    simp only [hk, ↓reduceIte] at hrep
    refine ⟨_, (length_sumcheckProdCoeffs ..).le,
      fun c hc => by simpa only [hmax] using mem_sumcheckProdCoeffs_lt _ _ _ _ _ _ _ hc, hrep, ?_⟩
    rw [ofNatCoeffList_sumcheckProdCoeffs hk, multilinearExtension_rowTableMod,
      multilinearExtension_colTableMod, matOfList_matPowTwoPowMod, matOfList_baseMatrixMod,
      vecOfList_take_castAdd, vecOfList_drop_natAdd]
    rfl
  · intro h ℓ hℓ hlen _
    have hrep := honestReply_active F a hℓ le_rfl hlen
    simp only [lt_self_iff_false, ↓reduceIte] at hrep
    refine ⟨_, (linePolyCoeffs_spec ..).1.le,
      fun c hc => by simpa only [hmax] using (linePolyCoeffs_spec ..).2 c hc, hrep, ?_⟩
    rw [← Nat.pow_add, ofNatCoeffList_linePolyCoeffs, ← table_matOfList,
      matOfList_matPowTwoPowMod, matOfList_baseMatrixMod]

/-- Every execution of `wordVerifier F a` against `honestProver F a` exchanges at most
`2 * F.steps a.index * (F.dim a.index + 1)` messages, with every verifier message bounded by
`(encNat (modulus F a.index)).length` and every prover reply bounded by
`(2 * F.dim a.index + 3) * elemWidth (modulus F a.index)`. -/
theorem support_run_wordVerifier_honestProver_bounds (F : Family I) (a : Instance I)
    {out : Bool × History}
    (hout : out ∈ ((honestProver F a).run (wordVerifier F a) []).support) :
    out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
      ∀ e ∈ out.2, e.1.length ≤ (encNat (modulus F a.index)).length ∧
        e.2.length ≤ (2 * F.dim a.index + 3) * elemWidth (modulus F a.index) :=
  support_run_wordVerifier_ofHistoryFun_bounds F a (honestReply F a)
    (fun h msg => length_honestReply_le F a h msg) hout

/-! ### Polynomial-time certificates on padded inputs and `2 ^ O(m)` prover time -/

section Runtime

open ComputableInPolyTime

attribute [local fun_prop]
  lineMod_pt elemWidth_pt binaryWord_polyTime computableInPolyTime_evalIndicatorMod
  computableInPolyTime_subModNat binary_max' addCoeffListMod scaleCoeffListMod

@[local fun_prop]
private lemma boundedTwoPow_pt {α : Type} {enc : α ↪ List Bool} {N k : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => boundedTwoPow (N x) (k x)) enc encUnary := by
  unfold boundedTwoPow
  have hinit0 : ComputableInPolyTime (fun x => (N x, 1)) enc (encProd encUnary encUnary) := by
    polytime
  have hstep0 : ComputableInPolyTime (fun u : (ℕ × ℕ) × ℕ => (u.1.1, 2 * u.1.2))
      (encProd (encProd encUnary encUnary) encUnary) (encProd encUnary encUnary) := by
    polytime
  exact foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (bound acc _ : ℕ) => min bound (2 * acc))
    hN (range.comp hk) (unary_min.comp hinit0) (unary_min.comp hstep0)
    (fun x acc => acc ≤ N x) (fun _ => Nat.min_le_left _ _) (fun _ _ _ _ _ => Nat.min_le_left _ _)
    (size := fun x => (encUnary (N x)).length) hN.polyBounded_length fun _ _ h => by
      simpa only [encUnary_apply, List.length_replicate] using h

private def historyChallengesFold (h : History) : List ℕ :=
  (h.foldl (fun (st : Bool × List ℕ) (e : List Bool × List Bool) =>
    if st.1 then (false, Decoder.nat.decode e.1 :: st.2) else (true, st.2)) (false, [])).2.reverse

private theorem historyChallengesFold_eq (h : History) :
    historyChallengesFold h = historyChallenges h := by
  suffices ∀ (h : History) (acc : List ℕ),
      (h.foldl (fun (st : Bool × List ℕ) (e : List Bool × List Bool) =>
        if st.1 then (false, Decoder.nat.decode e.1 :: st.2) else (true, st.2))
        (false, acc)).2.reverse = acc.reverse ++ historyChallenges h by
    simpa [historyChallengesFold] using this h []
  intro h
  induction h using historyChallenges.induct with
  | case1 x q w h ih =>
    intro acc
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, historyChallenges, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
  | case2 h hne =>
    intro acc
    rcases h with _ | ⟨x, _ | ⟨y, h⟩⟩
    · simp [historyChallenges]
    · simp [historyChallenges]
    · exact absurd rfl (hne x y.1 y.2 h)

private lemma historyChallenges_pt :
    ComputableInPolyTime historyChallenges (encList (encProd encBits encBits)) encNatList := by
  let encH := encList (encProd encBits encBits)
  let encSt := encProd encBool encNatList
  have hstep : ComputableInPolyTime
      (fun p : (Bool × List ℕ) × (List Bool × List Bool) =>
        if p.1.1 then (false, Decoder.nat.decode p.2.1 :: p.1.2) else (true, p.1.2))
      (encProd encSt (encProd encBits encBits)) encSt := by
    have _hdec : ComputableInPolyTime
        (fun p : (Bool × List ℕ) × (List Bool × List Bool) => Decoder.nat.decode p.2.1)
        (encProd encSt (encProd encBits encBits)) encNat :=
      bitsToNat.comp (by polytime)
    polytime
  have hfold := (foldl_spec (encIn := encH) (encA := encProd encBits encBits) (encB := encSt)
    (encL := encH) (list := id) (init := fun _ => (false, []))
    (step := fun (st : Bool × List ℕ) (e : List Bool × List Bool) =>
      if st.1 then (false, Decoder.nat.decode e.1 :: st.2) else (true, st.2))
    id' (by polytime) hstep
    (fun _ pre acc => (encNatList acc.2).length ≤ (encH pre).length)
    (fun _ => by simp)
    (fun _ pre acc e _ hpre => by
      dsimp only [encNatList] at hpre ⊢
      split_ifs
      · have h1 := length_encNat_ofBits_le e.1
        change (encList encNat (ofBits e.1 :: acc.2)).length ≤ (encH (pre ++ [e])).length
        have h2 : (encH (pre ++ [e])).length =
            (encH pre).length + (2 * (2 * e.1.length + 1 + e.2.length) + 1) := by
          simp only [encH, encList_append, encList_cons, encList_nil, List.length_append,
            List.length_nil, add_zero, length_delimit, length_encProd, encBits_apply]
        enc_len
      · have hsub : (encH pre).length ≤ (encH (pre ++ [e])).length :=
          length_encList_sublist _ (List.sublist_append_left pre [e])
        exact hpre.trans hsub)
    (size := fun h => (encH h).length + 4) (by growth_poly)
    (fun h pre acc hpre hinv => by
      have hsub : (encH pre).length ≤ (encH h).length := length_encList_sublist _ hpre.sublist
      enc_len [encSt])).1
  have hrev : ComputableInPolyTime historyChallengesFold encH encNatList := by
    unfold historyChallengesFold
    exact (listReverse encNat).comp (by polytime)
  exact hrev.of_enc_eq fun h => congrArg encNatList (historyChallengesFold_eq h).symm

private theorem levelPoint_eq_foldl (p m : ℕ) (pt cs : List ℕ) :
    ∀ ℓ, levelPoint p m pt cs ℓ =
      (List.range ℓ).foldl (fun cur i =>
        nextPoint p m cur ((cs.drop ((m + 1) * i)).take (m + 1))) pt
  | 0 => rfl
  | ℓ + 1 => by
    rw [levelPoint, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      levelPoint_eq_foldl p m pt cs ℓ]

@[local fun_prop]
private lemma levelPoint_pt {α : Type} {enc : α ↪ List Bool} {p m ℓ : α → ℕ} {pt cs : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary)
    (hpt : ComputableInPolyTime pt enc encNatList) (hcs : ComputableInPolyTime cs enc encNatList)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => levelPoint (p x) (m x) (pt x) (cs x) (ℓ x)) enc encNatList := by
  let encP := encProd (encProd encNat encUnary) encNatList
  have hpar : ComputableInPolyTime (fun x => ((p x, m x), cs x)) enc encP := by polytime
  have hstep : ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
        nextPoint u.1.1.1.1 u.1.1.1.2 u.1.2
          ((u.1.1.2.drop ((u.1.1.1.2 + 1) * u.2)).take (u.1.1.1.2 + 1)))
      (encProd (encProd encP encNatList) encUnary) encNatList := by
    polytime [nextPoint]
  have hMod := hp.polyBounded_length
  have hPt := hpt.polyBounded_length
  have hM := hm.polyBounded_length
  have hfold := foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × List ℕ) (cur : List ℕ) (i : ℕ) =>
      nextPoint par.1.1 par.1.2 cur ((par.2.drop ((par.1.2 + 1) * i)).take (par.1.2 + 1)))
    hpar (range.comp hℓ) hpt hstep
    (fun x cur => cur.length ≤ (pt x).length + (m x + m x) ∧
      ∀ v ∈ cur, (encNat v).length ≤ (encNat (p x)).length + (encNatList (pt x)).length + 1)
    (fun x => ⟨Nat.le_add_right _ _, fun v hv => by
      have h1 : (encNat v).length ≤ (encNatList (pt x)).length :=
        SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) (pt x) v hv
      omega⟩)
    (fun x _ _ _ _ => ⟨by
      dsimp only [nextPoint]
      rw [length_lineMod]
      omega, fun v hv => by
      rcases Nat.eq_zero_or_pos (p x) with hp0 | hppos
      · simp only [nextPoint, lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
        rw [hv.2]
        simp [encNat_apply]
      · have hlt := mem_lineMod_lt hppos _ _ _ v hv
        have hle : (encNat v).length ≤ (encNat (p x)).length := by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hlt.le
        omega⟩)
    (size := fun x => ((encNatList (pt x)).length + (m x + m x)) *
      (2 * ((encNat (p x)).length + (encNatList (pt x)).length + 1) + 1))
    (by growth_poly)
    (fun x cur hcur => (length_encList_le_mul encNat hcur.1 hcur.2).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (pt x)) _)))
  exact hfold.of_enc_eq fun x => congrArg encNatList (levelPoint_eq_foldl ..)

private lemma baseMatrixMod_pt (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI)
    {α : Type} {enc : α ↪ List Bool} {ι : α → I} {p N : α → ℕ}
    (hι : ComputableInPolyTime ι enc encI) (hp : ComputableInPolyTime p enc encNat)
    (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun x => baseMatrixMod F (ι x) (p x) (N x)) enc encNatList := by
  unfold baseMatrixMod
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp (by polytime)) ?_
  let E := encProd enc encUnary
  have hbits : ComputableInPolyTime
      (fun u : α × ℕ => binaryWord (F.dim (ι u.1)) (u.2 / N u.1) ++
        binaryWord (F.dim (ι u.1)) (u.2 % N u.1)) E encBits := by
    have _hm : ComputableInPolyTime (fun u : α × ℕ => F.dim (ι u.1)) E encUnary :=
      hF.dim.comp (by polytime)
    have _hi : ComputableInPolyTime (fun u : α × ℕ => u.2 / N u.1) E encNat :=
      unary_to_binary.comp (by polytime)
    have _hj : ComputableInPolyTime (fun u : α × ℕ => u.2 % N u.1) E encNat :=
      unary_to_binary.comp (by polytime)
    polytime
  have _hpt : ComputableInPolyTime
      (fun u : α × ℕ => (binaryWord (F.dim (ι u.1)) (u.2 / N u.1) ++
        binaryWord (F.dim (ι u.1)) (u.2 % N u.1)).map Bool.toNat) E encNatList :=
    (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp hbits)
  have harg : ComputableInPolyTime
      (fun u : α × ℕ => (ι u.1, (p u.1,
        (binaryWord (F.dim (ι u.1)) (u.2 / N u.1) ++
          binaryWord (F.dim (ι u.1)) (u.2 % N u.1)).map Bool.toNat)))
      E (encProd encI (encProd encNat encNatList)) := by polytime
  have _hev := hF.evalBase.comp harg
  polytime

@[local fun_prop]
private lemma matSquareMod_pt {α : Type} {enc : α ↪ List Bool} {p N : α → ℕ} {A : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hN : ComputableInPolyTime N enc encUnary)
    (hA : ComputableInPolyTime A enc encNatList) :
    ComputableInPolyTime (fun x => matSquareMod (p x) (N x) (A x)) enc encNatList := by
  unfold matSquareMod
  have hNN : ComputableInPolyTime (fun x => N x * N x) enc encUnary := by polytime
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp hNN) ?_
  let E := encProd enc encUnary
  let encP := encProd (encProd (encProd encNat encUnary) (encProd encUnary encUnary)) encNatList
  have hpar : ComputableInPolyTime
      (fun u : α × ℕ => (((max (p u.1) 1, N u.1), (u.2 / N u.1, u.2 % N u.1)), A u.1)) E encP := by
    polytime
  have hN' : ComputableInPolyTime (fun u : α × ℕ => N u.1) E encUnary := by polytime
  have hq' : ComputableInPolyTime (fun u : α × ℕ => max (p u.1) 1) E encNat := by polytime
  exact foldlWith_nat_le (encA := encUnary) (encL := encList encUnary)
    (step := fun par acc k =>
      (acc + par.2.getD (par.1.2.1 * par.1.1.2 + k) 0 *
        par.2.getD (k * par.1.1.2 + par.1.2.2) 0) % par.1.1.1)
    hpar (range.comp hN') (const 0) hq' (by polytime)
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)

private lemma matPowTwoPowMod_pt {α : Type} {enc : α ↪ List Bool} {p N r : α → ℕ} {A : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hN : ComputableInPolyTime N enc encUnary)
    (hA : ComputableInPolyTime A enc encNatList) (hr : ComputableInPolyTime r enc encUnary)
    (hAlen : ∀ x, (A x).length = N x * N x)
    (hAlt : ∀ x, ∀ v ∈ A x, v < max (p x) 1) :
    ComputableInPolyTime (fun x => matPowTwoPowMod (p x) (N x) (A x) (r x)) enc encNatList := by
  unfold matPowTwoPowMod
  have hq : ComputableInPolyTime (fun x => max (p x) 1) enc encNat := by polytime
  have hpar : ComputableInPolyTime (fun x => (p x, N x)) enc (encProd encNat encUnary) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List ℕ) × ℕ => matSquareMod u.1.1.1 u.1.1.2 u.1.2)
      (encProd (encProd (encProd encNat encUnary) encNatList) encUnary) encNatList :=
    matSquareMod_pt (by polytime) (by polytime) (by polytime)
  have hQ := hq.polyBounded_length
  have hNb := hN.polyBounded_length
  exact foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : ℕ × ℕ) (acc : List ℕ) (_ : ℕ) => matSquareMod par.1 par.2 acc)
    hpar (range.comp hr) hA hstep
    (fun x acc => acc.length = N x * N x ∧ ∀ v ∈ acc, v < max (p x) 1)
    (fun x => ⟨hAlen x, hAlt x⟩)
    (fun x _ _ _ _ => ⟨length_matSquareMod .., fun v hv => mem_matSquareMod_lt _ _ _ hv⟩)
    (size := fun x => (N x * N x) * (2 * (encNat (max (p x) 1)).length + 1))
    (by growth_poly)
    (fun x acc hacc => length_encList_le_mul encNat hacc.1.le fun v hv => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hacc.2 v hv).le)

@[local fun_prop]
private lemma sliceTableMod_pt {α : Type} {enc : α ↪ List Bool} (isCol : Bool)
    {p m N : α → ℕ} {A w : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hA : ComputableInPolyTime A enc encNatList)
    (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => sliceTableMod isCol (p x) (m x) (N x) (A x) (w x)) enc encNatList := by
  unfold sliceTableMod
  have _hinds : ComputableInPolyTime
      (fun x => (List.range (N x)).map fun idx =>
        evalIndicatorMod (max (p x) 1) (binaryWord (m x) idx) (w x)) enc encNatList := by
    refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp hN) ?_
    have _hidx : ComputableInPolyTime (fun u : α × ℕ => u.2) (encProd enc encUnary) encNat :=
      unary_to_binary.comp (by polytime)
    polytime
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp hN) ?_
  let E := encProd enc encUnary
  let encP := encProd (encProd (encProd encNat encUnary) encUnary) (encProd encNatList encNatList)
  have hpar : ComputableInPolyTime
      (fun x : α × ℕ => (((max (p x.1) 1, N x.1), x.2), (A x.1,
        (List.range (N x.1)).map fun idx =>
          evalIndicatorMod (max (p x.1) 1) (binaryWord (m x.1) idx) (w x.1)))) E encP := by
    polytime
  have hN' : ComputableInPolyTime (fun u : α × ℕ => N u.1) E encUnary := by polytime
  have hq' : ComputableInPolyTime (fun u : α × ℕ => max (p u.1) 1) E encNat := by polytime
  exact foldlWith_nat_le (encA := encUnary) (encL := encList encUnary)
    (step := fun par acc idx =>
      (acc + par.2.1.getD
        (if isCol then par.1.2 * par.1.1.2 + idx else idx * par.1.1.2 + par.1.2) 0 *
        par.2.2.getD idx 0) % par.1.1.1)
    hpar (range.comp hN') (const 0) hq' (by cases isCol <;> polytime)
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)

@[local fun_prop]
private lemma evalSliceMod_pt {α : Type} {enc : α ↪ List Bool}
    {p P S sIdx bit : α → ℕ} {T prefInds : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hP : ComputableInPolyTime P enc encUnary) (hS : ComputableInPolyTime S enc encUnary)
    (hsIdx : ComputableInPolyTime sIdx enc encUnary) (hbit : ComputableInPolyTime bit enc encUnary)
    (hT : ComputableInPolyTime T enc encNatList)
    (hpref : ComputableInPolyTime prefInds enc encNatList) :
    ComputableInPolyTime
      (fun x => evalSliceMod (p x) (P x) (S x) (sIdx x) (bit x) (T x) (prefInds x)) enc encNat := by
  unfold evalSliceMod
  let encP := encProd (encProd (encProd encNat encUnary) (encProd encUnary encUnary))
    (encProd encNatList encNatList)
  have hpar : ComputableInPolyTime
      (fun x => (((max (p x) 1, S x), (sIdx x, bit x)), (T x, prefInds x))) enc encP := by
    polytime
  exact foldlWith_nat_le (encA := encUnary) (encL := encList encUnary)
    (step := fun par acc pIdx =>
      (acc + par.2.1.getD ((2 * pIdx + par.1.2.2) * par.1.1.2 + par.1.2.1) 0 *
        par.2.2.getD pIdx 0) % par.1.1.1)
    hpar (range.comp hP) (const 0) (by polytime) (by polytime)
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)

@[local fun_prop]
private lemma sumcheckProdCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p m k N : α → ℕ}
    {R C zs : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hR : ComputableInPolyTime R enc encNatList)
    (hC : ComputableInPolyTime C enc encNatList) (hzs : ComputableInPolyTime zs enc encNatList) :
    ComputableInPolyTime
      (fun x => sumcheckProdCoeffs (p x) (m x) (k x) (N x) (R x) (C x) (zs x)) enc encNatList := by
  unfold sumcheckProdCoeffs
  have hP : ComputableInPolyTime (fun x => boundedTwoPow (N x) (k x)) enc encUnary := by polytime
  have hS : ComputableInPolyTime (fun x => boundedTwoPow (N x) (m x - (k x + 1))) enc encUnary := by
    polytime
  have _hpref : ComputableInPolyTime
      (fun x => (List.range (boundedTwoPow (N x) (k x))).map fun pIdx =>
        evalIndicatorMod (max (p x) 1) (binaryWord (k x) pIdx) (zs x)) enc encNatList := by
    refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp hP) ?_
    have _hpIdx : ComputableInPolyTime (fun u : α × ℕ => u.2) (encProd enc encUnary) encNat :=
      unary_to_binary.comp (by polytime)
    polytime
  let encP := encProd (encProd (encProd encNat encUnary) encUnary)
    (encProd (encProd encNatList encNatList) encNatList)
  have hpar : ComputableInPolyTime (fun x =>
      (((p x, boundedTwoPow (N x) (k x)), boundedTwoPow (N x) (m x - (k x + 1))),
        ((R x, C x), (List.range (boundedTwoPow (N x) (k x))).map fun pIdx =>
          evalIndicatorMod (max (p x) 1) (binaryWord (k x) pIdx) (zs x)))) enc encP := by
    polytime
  let Q := encProd (encProd encP encNat) encUnary
  let T := ((((ℕ × ℕ) × ℕ) × ((List ℕ × List ℕ) × List ℕ)) × ℕ) × ℕ
  have hfold (comb : ℕ → ℕ → ℕ → ℕ → ℕ)
      (hcomb : ComputableInPolyTime (fun u : T =>
        let f0 := evalSliceMod u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.2 0 u.1.1.2.1.1 u.1.1.2.2
        let df := subModNat (max u.1.1.1.1.1 1)
          (evalSliceMod u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.2 1 u.1.1.2.1.1 u.1.1.2.2) f0
        let g0 := evalSliceMod u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.2 0 u.1.1.2.1.2 u.1.1.2.2
        let dg := subModNat (max u.1.1.1.1.1 1)
          (evalSliceMod u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.2 1 u.1.1.2.1.2 u.1.1.2.2) g0
        (u.1.2 + comb f0 df g0 dg) % max u.1.1.1.1.1 1) Q encNat) :=
    foldlWith_nat_le (encA := encUnary) (encL := encList encUnary)
      (step := fun par acc sIdx =>
        let f0 := evalSliceMod par.1.1.1 par.1.1.2 par.1.2 sIdx 0 par.2.1.1 par.2.2
        let df := subModNat (max par.1.1.1 1)
          (evalSliceMod par.1.1.1 par.1.1.2 par.1.2 sIdx 1 par.2.1.1 par.2.2) f0
        let g0 := evalSliceMod par.1.1.1 par.1.1.2 par.1.2 sIdx 0 par.2.1.2 par.2.2
        let dg := subModNat (max par.1.1.1 1)
          (evalSliceMod par.1.1.1 par.1.1.2 par.1.2 sIdx 1 par.2.1.2 par.2.2) g0
        (acc + comb f0 df g0 dg) % max par.1.1.1 1)
      hpar (range.comp hS) (const 0) (by polytime) hcomb
      (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ => (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)
  have _hc0 := hfold (fun f0 _ g0 _ => f0 * g0) (by polytime)
  have _hc1 := hfold (fun f0 df g0 dg => f0 * dg + df * g0) (by polytime)
  have _hc2 := hfold (fun _ df _ dg => df * dg) (by polytime)
  polytime

@[local fun_prop]
private lemma mulLinearMod_pt {α : Type} {enc : α ↪ List Bool} {q c₀ c₁ : α → ℕ}
    {cs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hc₀ : ComputableInPolyTime c₀ enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => mulLinearMod (q x) (c₀ x) (c₁ x) (cs x)) enc encNatList := by
  unfold mulLinearMod
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp (by polytime)) ?_
  have _hd : ComputableInPolyTime (fun u : α × ℕ => u.2) (encProd enc encUnary) encNat :=
    unary_to_binary.comp (by polytime)
  polytime

@[local fun_prop]
private lemma lineIndicatorCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k : α → ℕ}
    {a : α → List Bool} {y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (ha : ComputableInPolyTime a enc encBits)
    (hy : ComputableInPolyTime y enc encNatList) (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => lineIndicatorCoeffs (p x) (k x) (a x) (y x) (w x)) enc encNatList := by
  unfold lineIndicatorCoeffs
  have hq : ComputableInPolyTime (fun x => max (p x) 1) enc encNat := by polytime
  let encP := encProd (encProd encNat encBits) (encProd encNatList encNatList)
  have hpar : ComputableInPolyTime (fun x => ((max (p x) 1, a x), (y x, w x))) enc encP := by
    polytime
  have hstep : ComputableInPolyTime
      (fun u : (((ℕ × List Bool) × (List ℕ × List ℕ)) × List ℕ) × ℕ =>
        let q := u.1.1.1.1
        let yj := u.1.1.2.1.getD u.2 0
        let wj := u.1.1.2.2.getD u.2 0
        if u.1.1.1.2.getD u.2 false then
          mulLinearMod q (yj % q) (subModNat q wj yj) u.1.2
        else
          mulLinearMod q (subModNat q 1 yj) (subModNat q yj wj) u.1.2)
      (encProd (encProd encP encNatList) encUnary) encNatList := by
    have hbit : ComputableInPolyTime
        (fun u : (((ℕ × List Bool) × (List ℕ × List ℕ)) × List ℕ) × ℕ =>
          u.1.1.1.2.getD u.2 false) (encProd (encProd encP encNatList) encUnary) encBool :=
      listGetDWithInput (bitsToList.comp (by polytime)) (by polytime) false
    exact hbit.ite
      (mulLinearMod_pt (by polytime) (by polytime) (by polytime) (by polytime))
      (mulLinearMod_pt (by polytime) (by polytime) (by polytime) (by polytime))
  have hQ := hq.polyBounded_length
  have hK := hk.polyBounded_length
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × List Bool) × (List ℕ × List ℕ)) (cs : List ℕ) (j : ℕ) =>
      let q := par.1.1
      let yj := par.2.1.getD j 0
      let wj := par.2.2.getD j 0
      if par.1.2.getD j false then
        mulLinearMod q (yj % q) (subModNat q wj yj) cs
      else
        mulLinearMod q (subModNat q 1 yj) (subModNat q yj wj) cs)
    hpar (range.comp hk) (by polytime) hstep
    (fun x pre cs => cs.length = pre.length + 1 ∧ ∀ v ∈ cs, v < max (p x) 1)
    (fun x => ⟨rfl, fun v hv => by
      simp only [List.mem_singleton] at hv
      subst hv
      exact Nat.mod_lt _ (by omega)⟩)
    (fun x pre cs j _ hinv => by
      dsimp only
      split_ifs
      · exact ⟨by rw [length_mulLinearMod, hinv.1, List.length_append, List.length_singleton],
          fun v hv => mem_mulLinearMod_lt (by omega) _ _ _ hv⟩
      · exact ⟨by rw [length_mulLinearMod, hinv.1, List.length_append, List.length_singleton],
          fun v hv => mem_mulLinearMod_lt (by omega) _ _ _ hv⟩)
    (size := fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) (by growth_poly)
    (fun x pre cs hpre hinv => by
      have hlen : cs.length ≤ k x + 1 := by
        have := hpre.sublist.length_le
        simp only [Function.comp_apply, List.length_range] at this
        omega
      exact length_encList_le_mul encNat hlen fun v hv => by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hinv.2 v hv).le)).1

@[local fun_prop]
private lemma linePolyCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k M : α → ℕ}
    {W y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hW : ComputableInPolyTime W enc encNatList) (hy : ComputableInPolyTime y enc encNatList)
    (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => linePolyCoeffs (p x) (k x) (M x) (W x) (y x) (w x)) enc encNatList := by
  have hq : ComputableInPolyTime (fun x => max (p x) 1) enc encNat := by polytime
  let encP := encProd (encProd encNat encUnary) (encProd encNatList (encProd encNatList encNatList))
  have hpar : ComputableInPolyTime (fun x => ((p x, k x), (W x, (y x, w x)))) enc encP := by
    polytime
  have hinit : ComputableInPolyTime (fun x => List.replicate (k x + 1) 0) enc encNatList :=
    replicate (encA := encNat) (by polytime) (const 0)
  have hstep : ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) × List ℕ) × ℕ =>
        let q := max u.1.1.1.1 1
        Polynomial.addCoeffListMod q u.1.2
          (Polynomial.scaleCoeffListMod q (u.1.1.2.1.getD u.2 0 % q)
            (lineIndicatorCoeffs u.1.1.1.1 u.1.1.1.2 (binaryWord u.1.1.1.2 u.2)
              u.1.1.2.2.1 u.1.1.2.2.2)))
      (encProd (encProd encP encNatList) encUnary) encNatList := by
    have _hidx : ComputableInPolyTime
        (fun u : (((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) × List ℕ) × ℕ => u.2)
        (encProd (encProd encP encNatList) encUnary) encNat :=
      unary_to_binary.comp (by polytime)
    exact addCoeffListMod (by polytime) (by polytime)
      (scaleCoeffListMod (by polytime) (by polytime)
        (lineIndicatorCoeffs_pt (by polytime) (by polytime) (by polytime) (by polytime)
          (by polytime)))
  have hQ := hq.polyBounded_length
  have hK := hk.polyBounded_length
  have hSize : PolyBounded (fun x => (enc x).length)
      (fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) := by
    growth_poly
  have hfold := foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (acc : List ℕ) (idx : ℕ) =>
      let q := max par.1.1 1
      Polynomial.addCoeffListMod q acc
        (Polynomial.scaleCoeffListMod q (par.2.1.getD idx 0 % q)
          (lineIndicatorCoeffs par.1.1 par.1.2 (binaryWord par.1.2 idx) par.2.2.1 par.2.2.2)))
    hpar (range.comp hM) hinit hstep
    (fun x acc => acc.length = k x + 1 ∧ ∀ v ∈ acc, v < max (p x) 1)
    (fun x => ⟨List.length_replicate, fun v hv => by
      simp only [List.mem_replicate] at hv
      omega⟩)
    (fun x acc idx _ hinv => by
      have hlen : (Polynomial.scaleCoeffListMod (max (p x) 1) ((W x).getD idx 0 % max (p x) 1)
          (lineIndicatorCoeffs (p x) (k x) (binaryWord (k x) idx) (y x) (w x))).length =
          k x + 1 := by
        rw [Polynomial.scaleCoeffListMod_length, (lineIndicatorCoeffs_spec ..).1]
      refine ⟨by rw [Polynomial.addCoeffListMod_length, hinv.1, hlen, max_self], fun v hv => ?_⟩
      have hv' := Polynomial.addCoeffListMod_lt (max (p x) 1) _ _ hv
      simpa only [max_eq_left (le_max_right (p x) 1)] using hv')
    hSize
    (fun x acc hacc => length_encList_le_mul encNat hacc.1.le fun v hv => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hacc.2 v hv).le)
  exact hfold.of_enc_eq fun x => rfl

@[local fun_prop]
private lemma encodeResidues_pt {α : Type} {enc : α ↪ List Bool} {p : α → ℕ} {l : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hl : ComputableInPolyTime l enc encNatList) :
    ComputableInPolyTime (fun x => encodeResidues (p x) (l x)) enc encBits := by
  unfold encodeResidues
  exact flatMapToBitsWithInput hl (by polytime)

private lemma honestReplyWithSize_pt (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ComputableInPolyTime
      (fun x : (Instance I × (History × List Bool)) × ℕ =>
        honestReplyWithSize F x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encProd (encReplyInput (encInstance I encI)) encUnary) encBits := by
  let E := encProd (encReplyInput (encInstance I encI)) encUnary
  let X := (Instance I × (History × List Bool)) × ℕ
  have h1 := fst (encReplyInput (encInstance I encI)) encUnary
  have ha : ComputableInPolyTime (fun x : X => x.1.1) E (encInstance I encI) :=
    (fst (encInstance I encI) _).comp h1
  have hh : ComputableInPolyTime (fun x : X => x.1.2.1) E (encList (encProd encBits encBits)) :=
    (fst (encList (encProd encBits encBits)) encBits).comp ((snd (encInstance I encI) _).comp h1)
  have hN : ComputableInPolyTime (fun x : X => x.2) E encUnary :=
    snd (encReplyInput (encInstance I encI)) encUnary
  have hι := encInstance_index_polyTime I encI ha
  have hp : ComputableInPolyTime (fun x : X => modulus F x.1.1.index) E encNat :=
    (modulus_polyTime F hF).comp ha
  have hm : ComputableInPolyTime (fun x : X => F.dim x.1.1.index) E encUnary := hF.dim.comp hι
  have ht : ComputableInPolyTime (fun x : X => F.steps x.1.1.index) E encUnary := hF.steps.comp hι
  have hcs : ComputableInPolyTime (fun x : X => historyChallenges x.1.2.1) E encNatList :=
    historyChallenges_pt.comp hh
  let ℓf (x : X) := (historyChallenges x.1.2.1).length / (F.dim x.1.1.index + 1)
  let jf (x : X) := (historyChallenges x.1.2.1).length % (F.dim x.1.1.index + 1)
  let ptf (x : X) := levelPoint (modulus F x.1.1.index) (F.dim x.1.1.index)
    ((x.1.1.row ++ x.1.1.col).map Bool.toNat) (historyChallenges x.1.2.1) (ℓf x)
  let zsf (x : X) := (historyChallenges x.1.2.1).drop ((F.dim x.1.1.index + 1) * ℓf x)
  have hℓ : ComputableInPolyTime ℓf E encUnary := by polytime
  have hj : ComputableInPolyTime jf E encUnary := by polytime
  have _hmod2 : ComputableInPolyTime (fun x : X => x.1.2.1.length % 2) E encNat :=
    unary_to_binary.comp (by polytime)
  have hcond1 : ComputableInPolyTime
      (fun x : X => decide (x.1.2.1.length % 2 = 1) || decide (F.steps x.1.1.index ≤ ℓf x))
      E encBool := by polytime
  have hcond2 : ComputableInPolyTime (fun x : X => decide (jf x < F.dim x.1.1.index)) E encBool :=
    by polytime
  have hstart : ComputableInPolyTime (fun x : X => (x.1.1.row ++ x.1.1.col).map Bool.toNat)
      E encNatList :=
    (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp (by polytime))
  have hpt : ComputableInPolyTime ptf E encNatList := levelPoint_pt hp hm hstart hcs hℓ
  have hzs : ComputableInPolyTime zsf E encNatList := by polytime
  have hr : ComputableInPolyTime (fun x : X => F.steps x.1.1.index - 1 - ℓf x) E encUnary := by
    polytime
  have hu : ComputableInPolyTime (fun x : X => (ptf x).take (F.dim x.1.1.index)) E encNatList := by
    polytime
  have hv : ComputableInPolyTime
      (fun x : X => ((ptf x).drop (F.dim x.1.1.index)).take (F.dim x.1.1.index)) E encNatList := by
    polytime
  have h2m : ComputableInPolyTime (fun x : X => F.dim x.1.1.index + F.dim x.1.1.index) E encUnary :=
    by polytime
  have hNN : ComputableInPolyTime (fun x : X => x.2 * x.2) E encUnary := by polytime
  have hy : ComputableInPolyTime (fun x : X => (ptf x).take (F.dim x.1.1.index) ++ zsf x)
      E encNatList := by polytime
  have hw : ComputableInPolyTime
      (fun x : X => zsf x ++ ((ptf x).drop (F.dim x.1.1.index)).take (F.dim x.1.1.index))
      E encNatList := by polytime
  have hbase := baseMatrixMod_pt F hF hι hp hN
  have hmat := matPowTwoPowMod_pt hp hN hbase hr
    (fun x => length_baseMatrixMod F x.1.1.index (modulus F x.1.1.index) x.2)
    (fun x _ hv => mem_baseMatrixMod_lt F x.1.1.index (modulus F x.1.1.index) x.2 hv)
  have hR := sliceTableMod_pt false hp hm hN hmat hu
  have hC := sliceTableMod_pt true hp hm hN hmat hv
  have hsc := encodeResidues_pt hp (sumcheckProdCoeffs_pt hp hm hj hN hR hC hzs)
  have hln := encodeResidues_pt hp (linePolyCoeffs_pt hp h2m hNN hmat hy hw)
  exact (hcond1.ite (const []) (ite_decide hcond2 hsc hln)).of_enc_eq fun _ => rfl

/-- **Per-message `2 ^ O(m)` prover runtime**: under `F.IsPolyTime encI`, `honestReply F` is
computable in native multi-tape `ComputableInO` time and space
`C * 2 ^ (D * F.dim a.index) * (|encReplyInput| + 1) ^ D`. -/
theorem exists_computableInO_honestReply (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ C D : ℕ, ComputableInO
      (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
      (encReplyInput (encInstance I encI)) encBits
      (fun x => C * 2 ^ (D * F.dim x.1.index) *
        ((encReplyInput (encInstance I encI) x).length + 1) ^ D)
      (fun x => C * 2 ^ (D * F.dim x.1.index) *
        ((encReplyInput (encInstance I encI) x).length + 1) ^ D) := by
  have hν : ComputableInPolyTime (fun x : Instance I × (History × List Bool) => F.dim x.1.index)
      (encReplyInput (encInstance I encI)) encUnary :=
    hF.dim.comp (encInstance_index_polyTime I encI (fst _ _))
  exact (honestReplyWithSize_pt F hF).exists_computableInO_pad hν

private theorem encReplyInput_prefix_length_le (F : Family I) {encI : I ↪ List Bool}
    (a : Instance I) {h : History}
    (hlen : h.length ≤ 2 * F.steps a.index * (F.dim a.index + 1))
    (he : ∀ e ∈ h, e.1.length ≤ (encNat (modulus F a.index)).length ∧
      e.2.length ≤ (2 * F.dim a.index + 3) * elemWidth (modulus F a.index))
    (k : Fin h.length) :
    (encReplyInput (encInstance I encI) (a, h.take k.val, (h[k.val]).1)).length ≤
      2 * (encInstance I encI a).length + 1 +
        2 * (2 * F.steps a.index * (F.dim a.index + 1) *
          (2 * (2 * (encNat (modulus F a.index)).length + 1 +
            (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) + 1)) + 1 +
        (encNat (modulus F a.index)).length := by
  have hkmem : h[k.val] ∈ h := List.getElem_mem k.isLt
  have hmsg : (h[k.val]).1.length ≤ (encNat (modulus F a.index)).length := (he _ hkmem).1
  have htake_len : (h.take k.val).length ≤ 2 * F.steps a.index * (F.dim a.index + 1) :=
    ((List.length_take_le k.val h).trans k.isLt.le).trans hlen
  have htake_elem : ∀ e ∈ h.take k.val,
      (encProd encBits encBits e).length ≤
        2 * (encNat (modulus F a.index)).length + 1 +
          (2 * F.dim a.index + 3) * elemWidth (modulus F a.index) := by
    intro e hm
    have hm' := he e (List.mem_of_mem_take hm)
    enc_len
  have hhist := length_encList_le_mul (encProd encBits encBits) htake_len htake_elem
  enc_len [encReplyInput]

/-- **Complete `2 ^ O(m)`-time honest prover certificate**: combines perfect completeness,
per-message `ComputableInO` runtime, reply-length bound, and total prover time summed over all
rounds of every execution against `wordVerifier F`. -/
theorem exists_proverTime_honestReply (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ (time : Instance I × (History × List Bool) → ℕ) (C D C_tot D_tot : ℕ),
      ComputableInO
        (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
        (encReplyInput (encInstance I encI)) encBits time time ∧
      (∀ (a : Instance I) (h : History) (msg : List Bool),
        time (a, h, msg) ≤ C * 2 ^ (D * F.dim a.index) *
          ((encReplyInput (encInstance I encI) (a, h, msg)).length + 1) ^ D ∧
        (honestReply F a h msg).length ≤
          (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) ∧
      (∀ (a : Instance I) (out : Bool × History),
        out ∈ ((honestProver F a).run (wordVerifier F a) []).support →
        out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
        (∑ k : Fin out.2.length, time (a, out.2.take k.val, (out.2[k.val]).1)) ≤
          C_tot * 2 ^ (D_tot * F.dim a.index) * ((encInstance I encI a).length + 1) ^ D_tot) ∧
      (∀ a : Instance I, a.Holds F → acceptProb (wordVerifier F a) (honestProver F a) = 1) := by
  obtain ⟨C, D, hcomp⟩ := exists_computableInO_honestReply F hF
  let E := encInstance I encI
  let time (x : Instance I × (History × List Bool)) : ℕ :=
    C * 2 ^ (D * F.dim x.1.index) * ((encReplyInput E x).length + 1) ^ D
  have hm_pt : ComputableInPolyTime (fun a : Instance I => F.dim a.index) E encUnary :=
    hF.dim.comp (encInstance_index_polyTime I encI id')
  have ht_pt : ComputableInPolyTime (fun a : Instance I => F.steps a.index) E encUnary :=
    hF.steps.comp (encInstance_index_polyTime I encI id')
  have hp_pt : ComputableInPolyTime (fun a : Instance I => modulus F a.index) E encNat :=
    modulus_polyTime F hF
  have hw_pt : ComputableInPolyTime (fun a : Instance I => elemWidth (modulus F a.index)) E
      encUnary := elemWidth_pt hp_pt
  have _hM := hm_pt.polyBounded_length
  have _hT := ht_pt.polyBounded_length
  have _hP := hp_pt.polyBounded_length
  have _hW := hw_pt.polyBounded_length
  let B_in (a : Instance I) : ℕ :=
    2 * (E a).length + 1 +
      2 * (2 * F.steps a.index * (F.dim a.index + 1) *
        (2 * (2 * (encNat (modulus F a.index)).length + 1 +
          (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) + 1)) + 1 +
      (encNat (modulus F a.index)).length + 1
  have hTotPoly : PolyBounded (fun a => (E a).length)
      (fun a => 2 * F.steps a.index * (F.dim a.index + 1) * (C * (B_in a) ^ D)) := by
    growth_poly
  obtain ⟨C_tot, D_tot, hC_tot⟩ := hTotPoly.exists_le
  refine ⟨time, C, D, C_tot, max D D_tot, hcomp,
    fun a h msg => ⟨le_rfl, length_honestReply_le F a h msg⟩, fun a out hout => ?_,
    fun a ha => acceptProb_wordVerifier_honestReply F a ha⟩
  obtain ⟨hlen, he⟩ := support_run_wordVerifier_honestProver_bounds F a hout
  refine ⟨hlen, ?_⟩
  have hterm : ∀ k : Fin out.2.length,
      time (a, out.2.take k.val, (out.2[k.val]).1) ≤
        C * 2 ^ (D * F.dim a.index) * (B_in a) ^ D := fun k => by
    have hle := encReplyInput_prefix_length_le (encI := encI) F a hlen he k
    have hle' : (encReplyInput E (a, out.2.take k.val, (out.2[k.val]).1)).length + 1 ≤ B_in a := by
      dsimp only [E, B_in] at hle ⊢
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle' D)
  calc ∑ k : Fin out.2.length, time (a, out.2.take k.val, (out.2[k.val]).1)
      ≤ ∑ _ : Fin out.2.length, C * 2 ^ (D * F.dim a.index) * (B_in a) ^ D :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = out.2.length * (C * 2 ^ (D * F.dim a.index) * (B_in a) ^ D) := by
        simp [Finset.sum_const]
    _ ≤ (2 * F.steps a.index * (F.dim a.index + 1)) *
          (C * 2 ^ (D * F.dim a.index) * (B_in a) ^ D) := Nat.mul_le_mul_right _ hlen
    _ = 2 ^ (D * F.dim a.index) *
          (2 * F.steps a.index * (F.dim a.index + 1) * (C * (B_in a) ^ D)) := by ring
    _ ≤ 2 ^ (D * F.dim a.index) * (C_tot * ((E a).length + 1) ^ D_tot) :=
        Nat.mul_le_mul_left _ (hC_tot a)
    _ = C_tot * 2 ^ (D * F.dim a.index) * ((E a).length + 1) ^ D_tot := by ring
    _ ≤ C_tot * 2 ^ (max D D_tot * F.dim a.index) * ((E a).length + 1) ^ max D D_tot := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_
        · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
        · exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)

/-- **Doubly-efficient repeated-squaring interactive proof**: for any matrix family `F` with row
sums at most `1` satisfying `F.IsPolyTime encI`, `wordVerifier F` is strict oracle-polynomial-time,
achieves soundness at most `1 / 4` against all stateful provers on false claims, and achieves
completeness `1` on true claims with the explicit deterministic honest prover `honestProver F`
whose per-message and total-interaction native multi-tape runtimes are `2 ^ O(F.dim a.index)`
times a polynomial in the encoded input length. -/
theorem exists_doublyEfficient_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι u, ∑ v, F.matrix ι u v ≤ 1) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) ∧
      (∀ a : Instance I, ¬ a.Holds F → ∀ P : Complexity.Prover Unit,
        acceptProb (wordVerifier F a) P ≤ 1 / 4) ∧
      ∃ (time : Instance I × (History × List Bool) → ℕ) (C D C_tot D_tot : ℕ),
        ComputableInO
          (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
          (encReplyInput (encInstance I encI)) encBits time time ∧
        (∀ (a : Instance I) (h : History) (msg : List Bool),
          time (a, h, msg) ≤ C * 2 ^ (D * F.dim a.index) *
            ((encReplyInput (encInstance I encI) (a, h, msg)).length + 1) ^ D ∧
          (honestReply F a h msg).length ≤
            (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) ∧
        (∀ (a : Instance I) (out : Bool × History),
          out ∈ ((honestProver F a).run (wordVerifier F a) []).support →
          out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
          (∑ k : Fin out.2.length, time (a, out.2.take k.val, (out.2[k.val]).1)) ≤
            C_tot * 2 ^ (D_tot * F.dim a.index) * ((encInstance I encI a).length + 1) ^ D_tot) ∧
        (∀ a : Instance I, a.Holds F →
          acceptProb (wordVerifier F a) (honestProver F a) = 1) :=
  ⟨isOraclePPTOn_wordVerifier F hF,
    fun a ha P => acceptProb_wordVerifier_le_quarter F a (hrow a.index) ha P,
    exists_proverTime_honestReply F hF⟩

end Runtime

end Cslib.Interactive.GKR.MatrixPower
