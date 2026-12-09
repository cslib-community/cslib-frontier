/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.CheckedDecoders
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr

/-!
# `E ^ NP ⊄ ACC⁰` at polynomial size

A step toward Williams's lower bound for `E ^ NP` ([Williams2014], Theorem 1.2, Section 5), and
not that theorem: `E ^ NP` is not contained in `ACC⁰`, the class of polynomial size. Williams's
Theorem 1.2 is stronger in size: for every depth `d` and modulus `m` there are an `ε > 0` and a
language in `E ^ NP` with no depth-`d` circuits of size `2 ^ n ^ ε` with `MOD_m` gates (open under
#889). Here the size is polynomial, and a single language has no such circuits of any depth or
modulus. The proof is assembled from:

* the quasilinear succinct reduction of `NTIME (2 ^ n)` to 3-SAT with a polynomial-time clause
  function (`Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`,
  [Williams2014], Fact 3.1);
* its compression into checked `AC⁰[m]` decoders under `P ⊆ ACC⁰`
  (`Cslib.Circuits.Boolean.SymAnd.exists_checkedDecoders`, [Williams2014], Lemma 3.1);
* the hard-witness theorem for checked decoders, from Williams's `ACC⁰-SAT` algorithm and the
  nondeterministic time hierarchy (`Cslib.Circuits.Boolean.SymAnd.exists_hard_checkedACC0Witness`,
  [Williams2014], Theorems 3.2 and 4.1);
* the witness language of the reduction, which is in `E ^ NP`
  (`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage_mem_ENP`).

If `E ^ NP ⊆ ACC⁰`, then `P ⊆ ACC⁰` gives a depth `d` and modulus `m` for all of `P/poly`
(`exists_uniform_depth_ACC0_of_P_subset_ACC0`). The decoders of the reduction of the hard
language `H` are then checked `AC⁰[m]` circuits, and the witness language has small `AC⁰[m]`
circuits, which compute satisfying assignments of the formulas of all `x ∈ H`, contradicting the
hard-witness theorem at a large length.

The step from the decoders to the formulas is a private lemma, `exists_hard_formula`: if `P` has
`AC⁰[m]` circuits of depth `d` and quasi-polynomial size, some language in `NTIME (2 ^ n)` has a
succinct reduction whose formulas at hard instances have no satisfying assignment computed by
`AC⁰[m]` circuits of depth `d + 1` with short codes. The lower bounds for `NEXP` and `NQuasiP` use
its form for De Morgan witnesses, which only needs circuits for circuit evaluation.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_hard_formula_deMorgan`: if circuit evaluation has `AC⁰[m]`
  circuits of constant depth and quasi-polynomial size (as `P ⊆ ACC⁰` gives, at polynomial size),
  some language in `NTIME (2 ^ n)` has a succinct reduction whose formulas at hard instances have
  no satisfying assignment computed by De Morgan circuits of size `c * 2 ^ Nat.nthRoot r |x|`.
* `Cslib.Circuits.Boolean.SymAnd.not_forall_ENP_mem_ACC0`: `E ^ NP ⊄ ACC⁰`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Fact 3.1,
  Lemma 3.1, Theorems 1.2, 3.2 and 4.1][Williams2014]
-/

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-! ### The bits of a clause -/

/-- The bits of a clause for variables of `r` bits: for each literal, its variable in binary of
width `r`, most significant bit first, then its sign. -/
private def clauseOutputBits (r : ℕ) (c : Clause ℕ) : List Bool :=
  c.flatMap fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]

/-- The bits of a clause are polynomial-time from the width in unary and the clause. -/
private theorem computableInPolyTime_clauseOutputBits {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    {c : α → Clause ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun z => clauseOutputBits (r z) (c z)) enc encBits :=
  ComputableInPolyTime.listToBits.comp <| flatMapWithInput hc <| by
    have := ComputableInPolyTime.bitsToList.comp <| Cslib.Complexity.binaryWord_polyTime
      (w := fun q : α × (ℕ × Bool) => r q.1) (a := fun q => q.2.1)
      (input := encProd enc (encProd encNat encBool)) (by polytime) (by polytime)
    polytime

/-- The bits at a position of block `j` of a clause over variables below `2 ^ r`. -/
private theorem getD_clauseOutputBits {r : ℕ} {c : Clause ℕ} (hcr : ∀ l ∈ c, l.1 < 2 ^ r)
    {j i : ℕ} (hj : j < c.length) (hi : i ≤ r) :
    (clauseOutputBits r c).getD (j * (r + 1) + i) false =
      (Cslib.BitString.binaryWord r c[j].1 ++ [c[j].2]).getD i false := by
  simp only [clauseOutputBits, List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add c (fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]) (r + 1)
    (fun l hl => by simp [Cslib.BitString.length_binaryWord (hcr l hl)]) hj (by omega)]

/-- **A decoder computing the bits of a clause decodes that clause**: if the outputs of `D` at
`b` are the bits of a three-literal clause `c` over variables below `2 ^ r`, the clause it
decodes at `b`, with variables numbered in binary, is `c`. -/
private theorem relabel_clauseExt (m : ℕ) {q r : ℕ}
    (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    {c : Clause ℕ} (hc : c.length = 3) (hcr : ∀ l ∈ c, l.1 < 2 ^ r) (b : BitString q)
    (hD : ∀ w : Fin (3 * (r + 1)),
      D.eval (Unbounded.extInterpretation (modGate m)) b w = (clauseOutputBits r c).getD w false) :
    (clauseExt m D b).relabel variableIndex = c := by
  refine List.ext_getElem (by simp [clauseExt, hc]) fun j h₁ h₂ => ?_
  have hj : j < 3 := by simpa [clauseExt] using h₁
  have hl := hcr _ (List.getElem_mem h₂)
  have hlen := Cslib.BitString.length_binaryWord hl
  simp only [Clause.relabel, List.getElem_map, clauseExt, List.getElem_ofFn, Prod.map]
  refine Prod.ext ?_ ?_
  · simp only [variableIndex]
    have hbits : (List.ofFn fun i : Fin r => D.eval (Unbounded.extInterpretation (modGate m)) b
        (SuccinctVerifier.addressWire r ⟨j, hj⟩ i)) =
        Cslib.BitString.binaryWord r c[j].1 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn, hD, SuccinctVerifier.addressWire]
      dsimp only
      rw [getD_clauseOutputBits hcr h₂ (by simp at hi₁; omega : i ≤ r)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        List.getElem?_eq_getElem hi₂]
    rw [hbits, Cslib.BitString.binaryValue_binaryWord]
  · simp only [id]
    rw [hD, SuccinctVerifier.signWire]
    dsimp only
    rw [getD_clauseOutputBits hcr h₂ le_rfl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
    rfl

/-! ### The lower bound -/

/-- Reading a variable in binary and back. -/
private theorem binaryWord_variableIndex {r : ℕ} (y : BitString r) :
    BitString.ofList r (Cslib.BitString.binaryWord r (variableIndex y)) = y := by
  have h := Cslib.BitString.binaryWord_binaryValue (List.ofFn y)
  rw [List.length_ofFn] at h
  rw [variableIndex, h, BitString.ofList_ofFn]

/-- **A decoder of the clauses of `R` at `x` decodes the formula of `x`**: if the outputs of `D` at
every address are the bits of the clause of `R` there, the 3-CNF of `D` holds on an assignment `τ`
of the `r`-bit variables exactly when the formula of `x` holds on the assignment that gives the
variable numbered `v` the value of `τ` on the bits of `v`. -/
private theorem eval_toCNFExt_iff (m : ℕ) {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) {x : List Bool}
    {D : Circuit Unbounded.extSignature (R.addressBits x) (3 * (R.variableBits x + 1))}
    (hD : ∀ (b : BitString (R.addressBits x)) (w : Fin (3 * (R.variableBits x + 1))),
      D.eval (Unbounded.extInterpretation (modGate m)) b w =
        (clauseOutputBits (R.variableBits x)
          (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false)
    (τ : BitString (R.variableBits x) → Bool) :
    (toCNFExt m D).eval τ = true ↔
      (R.formula x).eval (fun v => τ (BitString.ofList _
        (Cslib.BitString.binaryWord (R.variableBits x) v))) = true := by
  have hclause (b : BitString (R.addressBits x)) :
      (clauseExt m D b).eval τ = (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b))).eval
        (fun v => τ (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v))) := by
    rw [← relabel_clauseExt m D (R.length_clause _ _) (R.clause_lt _ _) b (hD b),
      Clause.eval_relabel]
    congr 1
    funext y
    simp only [Function.comp_apply, binaryWord_variableIndex]
  rw [eval_toCNFExt_eq_true_iff, CookLevin.Quasilinear.PolySuccinctReduction.formula,
    CNF.eval_map_eq_true_iff]
  simp only [hclause, List.mem_range]
  refine ⟨fun h i hi => ?_, fun h b => h _ ?_⟩
  · have h' := h (BitString.ofList _ (Cslib.BitString.binaryWord (R.addressBits x) i))
    rwa [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hi),
      Cslib.BitString.binaryValue_binaryWord] at h'
  · simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn b)

/-- **A hard language with hard formulas** ([Williams2014], proof of Theorems 1.1 and 1.2): if
every language in `P` has `AC⁰[m]` circuits of depth `d` and quasi-polynomial size, then some `H` in
`NTIME (2 ^ n)` has a quasilinear succinct reduction `R` whose formulas, at instances `x ∈ H` of
every large length, are satisfied by no assignment computed by an `AC⁰[m]` circuit of depth `d + 1`
and code length at most `2 ^ Nat.nthRoot r_w |x|`, with variables read in binary. -/
private theorem exists_hard_formula {d m : ℕ} (hm : 2 ≤ m)
    (huniform : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → ∃ s : ℕ → ℕ,
      QuasipolynomiallyBounded s ∧ ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ s n) :
    ∃ (r_w : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ W : Circuit Unbounded.extSignature (R.variableBits x) 1, W.depth ≤ d + 1 →
          (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length →
          (R.formula x).eval (fun v => W.eval (Unbounded.extInterpretation (modGate m))
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  obtain ⟨r_w, H, hrw, hH, hhard⟩ :=
    exists_hard_checkedACC0Witness (d + 5) (d + 2) (d + 1) (show 0 < m by omega)
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH
  -- the bits of the clauses, and their checked decoders
  have hJ : ComputableInPolyTime (fun x => 3 * (R.variableBits x + 1)) encBits encUnary := by
    have := R.variableBits_polyTime
    fun_prop
  have hF : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        clauseOutputBits (R.variableBits p.1) (R.clause (p.1, Cslib.BitString.binaryValue p.2)))
      (encProd encBits encBits) encBits :=
    computableInPolyTime_clauseOutputBits (by polytime) (by polytime)
  obtain ⟨D, hsound, hcomp⟩ :=
    exists_checkedDecoders (show 0 < m by omega) huniform R.addressBits_polyTime hJ hF
  have hiff (x e : List Bool) (h : ⟨R.addressBits x, D.check (x, e)⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) :=
    eval_toCNFExt_iff m R (D := D.decoder (x, e)) fun b w => hsound x e h b w
  -- the hard instance
  have hsoundH : ∀ x e, e.length = D.certLength x →
      ⟨R.addressBits x, D.check (x, e)⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
      (toCNFExt m (D.decoder (x, e))).Satisfiable → x ∈ H := by
    rintro x e - hunsat ⟨τ, hτ⟩
    exact (R.mem_iff x).2 ⟨_, (hiff x e hunsat τ).1 hτ⟩
  refine ⟨r_w, H, R, hrw, hH, fun N₀ => ?_⟩
  obtain ⟨x, hxH, hx, hnoW⟩ := hhard D (5 + R.slack)
    R.addressBits_polyTime R.addressBits_polyTime R.variableBits_polyTime
    R.addressBits_le_mul R.addressBits_le_mul hsoundH N₀
  obtain ⟨e, he, hunsat⟩ := hcomp x
  refine ⟨x, hxH, hx, fun W hWd hWl => ?_⟩
  rw [← Bool.not_eq_true]
  exact fun hsat => hnoW ⟨e, he, hunsat, W, hWd, hWl, (hiff x e hunsat _).2 hsat⟩

/-- **The code length of a witness fits below `2 ^ Nat.nthRoot r n`**: for `0 < r`, if a variable
count is at most a polynomial in `n` and a size is at most `c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n`,
then a quasi-polynomial of degree `k₀` in their sum is eventually at most `2 ^ Nat.nthRoot r n`. -/
private theorem eventually_two_pow_log_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r)
    (c₀ k₀ a c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ V S : ℕ, V ≤ a * (n + 1) ^ k →
      S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n →
      2 ^ (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ≤ 2 ^ Nat.nthRoot r n := by
  have hR : 0 < (k₀ + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
  filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot hR 1 k,
    eventually_ge_atTop ((a + c + 1 + c₀ * 2 ^ k₀) ^ ((k₀ + 1) * r))] with n hpoly hn V S hV hS
  have htn : Nat.nthRoot ((k₀ + 1) * r) n ^ ((k₀ + 1) * r) ≤ n :=
    Nat.pow_nthRoot_le_iff.2 (Or.inl hR.ne')
  have hMt : a + c + 1 + c₀ * 2 ^ k₀ ≤ Nat.nthRoot ((k₀ + 1) * r) n :=
    (Nat.le_nthRoot_iff hR.ne').2 hn
  generalize Nat.nthRoot ((k₀ + 1) * r) n = t at hpoly hS htn hMt
  have hsum : V + S ≤ 2 ^ (a + c + t) := by
    rw [pow_add]
    calc V + S ≤ a * 2 ^ t + c * 2 ^ t :=
          Nat.add_le_add (hV.trans (Nat.mul_le_mul_left _ (by simpa using hpoly))) hS
      _ = (a + c) * 2 ^ t := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ (a + c) * 2 ^ t := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hlog : Nat.log 2 (V + S) + 1 ≤ 2 * t := by
    have := (Nat.log_mono_right (b := 2) hsum).trans (Nat.log_pow (by norm_num) _).le
    omega
  have hexp : c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ t ^ (k₀ + 1) :=
    calc c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ c₀ * (2 * t) ^ k₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
      _ = c₀ * 2 ^ k₀ * t ^ k₀ := by rw [mul_pow, mul_assoc]
      _ ≤ t * t ^ k₀ := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ (k₀ + 1) := (pow_succ' _ _).symm
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.le_nthRoot_iff hr.ne').2 ?_)
  calc (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ^ r
      ≤ (t ^ (k₀ + 1)) ^ r := Nat.pow_le_pow_left hexp r
    _ = t ^ ((k₀ + 1) * r) := (pow_mul _ _ _).symm
    _ ≤ n := htn

/-- **A hard language with hard formulas for De Morgan witnesses** ([Williams2014], proof of
Theorems 1.1 and 1.2): if `circuitEvalLanguage` has `AC⁰[m]` circuits of depth `d` and
quasi-polynomial size, then for some `r > 0` there is a language `H` in `NTIME (2 ^ n)` with a
quasilinear succinct reduction `R` such that, for every `c` and every length bound, some instance
`x ∈ H` of at least that length has a formula that no De Morgan circuit of size at most
`c * 2 ^ Nat.nthRoot r |x|` satisfies, with variables read in binary. The circuits for circuit
evaluation give every language in `P` such circuits of depth `d + 1`
(`exists_circuits_of_circuitEval_circuits`), and turn small De Morgan witnesses into `AC⁰[m]`
witnesses with short codes (`Unbounded.exists_computes_code_le`), so that
`exists_hard_formula` applies. It is used with an easy-witness lemma for `NEXP` or `NQuasiP`. -/
public theorem exists_hard_formula_deMorgan {d m : ℕ} (hm : 2 ≤ m) {s : ℕ → ℕ}
    (hs : QuasipolynomiallyBounded s)
    (hEval : ∀ N, ∃ C : Circuit Unbounded.extSignature N 1,
      C.Computes (Unbounded.extInterpretation (modGate m)) (single (circuitEvalLanguage.slice N)) ∧
      C.depth ≤ d ∧ C.size ≤ s N) :
    ∃ (r : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ c N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ C : Circuit signature (R.variableBits x) 1,
          C.size ≤ c * 2 ^ Nat.nthRoot r x.length →
          (R.formula x).eval (fun v => C.eval interpretation
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  obtain ⟨t, htm, htq, hst⟩ := hs.exists_monotone
  replace hEval : ∀ N, ∃ C : Circuit Unbounded.extSignature N 1,
      C.Computes (Unbounded.extInterpretation (modGate m)) (single (circuitEvalLanguage.slice N)) ∧
      C.depth ≤ d ∧ C.size ≤ t N := fun N =>
    let ⟨C, hC, hd, hsize⟩ := hEval N
    ⟨C, hC, hd, hsize.trans (hst N)⟩
  -- every language in `P` has quasi-polynomial-size circuits of depth `d + 1`
  obtain ⟨r_w, H, R, hrw, hH, hhard⟩ := exists_hard_formula (d := d + 1) hm fun L hL => by
    obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.1
      (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn hL))
    refine ⟨fun n => t (n + 124 * (p n + 1) * (n + p n + 2)) + 2,
      (htq.comp_polynomiallyBounded (by fun_prop)).add (.const 2), fun n => ?_⟩
    exact exists_circuits_of_circuitEval_circuits htm hEval (fun k => ⟨C k, hC k⟩) n
  -- the code length of the witnesses
  obtain ⟨c₁, hW⟩ := Unbounded.exists_computes_code_le (by omega : 0 < m) htm hEval
  have hcodeQ : QuasipolynomiallyBounded fun n =>
      c₁ * (249 * (n + 1) ^ 2 + t (249 * (n + 1) ^ 2)) ^ 3 :=
    (QuasipolynomiallyBounded.const c₁).mul
      (((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add
        (htq.comp_polynomiallyBounded (by fun_prop))).pow 3)
  obtain ⟨c₀, k₀, hcode⟩ := hcodeQ.exists_le_two_pow_log_succ
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  refine ⟨(k₀ + 1) * r_w, H, R, Nat.mul_pos (Nat.succ_pos _) hrw, hH, fun c N₀ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (eventually_two_pow_log_pow_le_two_pow_nthRoot hrw c₀ k₀ cr c kr)
  obtain ⟨x, hxH, hx, hno⟩ := hhard (max N₀ N₁)
  refine ⟨x, hxH, (le_max_left _ _).trans hx, fun C hCs => ?_⟩
  obtain ⟨W, hWc, hWd, hWl⟩ := hW C
  have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
    simpa [encUnary_apply] using hr_le x
  have hlen := (hWl.trans (hcode (R.variableBits x + C.size))).trans
    (hN₁ _ ((le_max_right _ _).trans hx) _ _ hr hCs)
  have hWC (y : BitString (R.variableBits x)) :
      W.eval (Unbounded.extInterpretation (modGate m)) y 0 = C.eval interpretation y 0 :=
    congrFun (hWc y) 0
  simpa only [hWC] using hno W (hWd.trans (Nat.le_succ _)) hlen

/-- A step toward [Williams2014], Theorem 1.2, at polynomial size, and not that theorem: some
language in `E ^ NP` has no polynomial-size circuits of any constant depth over negation,
unbounded fan-in conjunction and disjunction, and `MOD_m` gates, for any modulus `m ≥ 2`.
Williams's Theorem 1.2 is an exponential size-depth tradeoff: for every depth `d` and modulus `m`
there are an `ε > 0` and a language in `E ^ NP` with no depth-`d` circuits of size `2 ^ n ^ ε`
with `MOD_m` gates (open under #889). This theorem has polynomial size instead, and one language
for every depth and modulus. If `E ^ NP ⊆ ACC⁰`, the witness language
of the reduction of `exists_hard_formula`, which is in `E ^ NP`, has small `AC⁰[m]` circuits, and
with the instance hardwired they compute a satisfying assignment of its formula. -/
public theorem not_forall_ENP_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits → L ∈ ACC0 := by
  intro hall
  obtain ⟨d, m, hm, huniform⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 fun L hL =>
    hall L (E_subset_ENP encBits (P_subset_E hL))
  obtain ⟨r_w, H, R, hrw, -, hhard⟩ := exists_hard_formula hm fun L hL =>
    let ⟨s, hs, h⟩ := huniform L (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn hL))
    ⟨s, .of_polynomiallyBounded hs, h⟩
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  -- small circuits for the witness language, with `delimit x` hardwired
  obtain ⟨s, hs, hW⟩ := huniform R.witnessLanguage
    (ACC0_subset_PPoly (hall _ R.witnessLanguage_mem_ENP))
  obtain ⟨cs, ks, hs_le⟩ := polynomiallyBounded_iff_le.1 hs
  obtain ⟨c, hWc⟩ := Unbounded.exists_hardwirePrefix_code_le (by omega : 0 < m) hW
  let N : ℕ → ℕ := fun n => 2 * n + 1 + cr * (n + 1) ^ kr
  let B : ℕ → ℕ := fun n => c * (N n + cs * (N n + 1) ^ ks + 1) ^ 3
  have hB : PolynomiallyBounded B := by dsimp only [B, N]; fun_prop
  obtain ⟨cB, kB, hB_le⟩ := polynomiallyBounded_iff_le.1 hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hrw cB kB)
  obtain ⟨x, hxH, hx, hno⟩ := hhard N₀
  obtain ⟨W, hWe, hWd, hWl⟩ := hWc (delimit x) (R.variableBits x)
  have hlen : (Circuit.encCode Unbounded.encExtOp W.code).length ≤
      2 ^ Nat.nthRoot r_w x.length := by
    have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
      have := hr_le x
      simpa [encUnary_apply] using this
    have hN : (delimit x).length + R.variableBits x ≤ N x.length := by
      dsimp only [N]; rw [length_delimit]; gcongr
    have hsN := (hs_le ((delimit x).length + R.variableBits x)).trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hN 1) ks))
    calc (Circuit.encCode Unbounded.encExtOp W.code).length
        ≤ c * ((delimit x).length + R.variableBits x +
            s ((delimit x).length + R.variableBits x) + 1) ^ 3 := hWl
      _ ≤ B x.length := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 3)
          omega
      _ ≤ cB * (x.length + 1) ^ kB := hB_le _
      _ ≤ 2 ^ Nat.nthRoot r_w x.length := hN₀ _ hx
  have hfalse := hno W hWd hlen
  have hsat := SAT.eval_witnessBit (show R.formula x ∈ SAT from (R.mem_iff x).1 hxH)
  have hEq : (R.formula x).eval (fun v => W.eval (Unbounded.extInterpretation (modGate m))
      (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) =
      (R.formula x).eval (fun v => SAT.witnessBit (R.formula x, v)) := by
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, b, hvb⟩ := CNF.mem_vars.1 hv
    rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hlt := R.clause_lt x i _ hvb
    refine Bool.eq_iff_iff.2
      ((hWe _).trans ((R.delimit_append_mem_witnessLanguage_iff x _).trans ?_))
    rw [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
      Cslib.BitString.binaryValue_binaryWord]
  rw [hEq, hsat] at hfalse
  exact Bool.noConfusion hfalse

end Cslib.Circuits.Boolean.SymAnd
