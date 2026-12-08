/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.CheckedDecoders
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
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
`AC⁰[m]` circuits of depth `d`, some language in `NTIME (2 ^ n)` has a succinct reduction whose
formulas at hard instances have no satisfying assignment computed by small `AC⁰[m]` circuits of
depth `d + 1`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_hard_formula_deMorgan`: if `P ⊆ ACC⁰`, some language in
  `NTIME (2 ^ n)` has a succinct reduction whose formulas at hard instances have no satisfying
  assignment computed by De Morgan circuits of size `c * 2 ^ Nat.nthRoot r |x|`.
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
    ComputableInPolyTime (fun z => clauseOutputBits (r z) (c z)) enc encBits := by
  unfold clauseOutputBits
  have hbody : ComputableInPolyTime
      (fun q : α × (ℕ × Bool) => Cslib.BitString.binaryWord (r q.1) q.2.1 ++ [q.2.2])
      (encProd enc (encProd encNat encBool)) (encList encBool) := by
    have hw := Cslib.Complexity.binaryWord_polyTime (hr.comp (fst _ _))
      ((fst encNat encBool).comp (snd _ _))
    exact listAppend' (ComputableInPolyTime.bitsToList.comp hw)
      (cons' ((snd encNat encBool).comp (snd _ _)) (const []))
  exact ComputableInPolyTime.listToBits.comp (flatMapWithInput hc hbody)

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
every language in `P` has polynomial-size `AC⁰[m]` circuits of depth `d`, then some `H` in
`NTIME (2 ^ n)` has a quasilinear succinct reduction `R` whose formulas, at instances `x ∈ H` of
every large length, are satisfied by no assignment computed by an `AC⁰[m]` circuit of depth `d + 1`
and code length at most `2 ^ Nat.nthRoot r_w |x|`, with variables read in binary. -/
private theorem exists_hard_formula {d m : ℕ} (hm : 2 ≤ m)
    (huniform : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → ∃ s : ℕ → ℕ,
      PolynomiallyBounded s ∧ ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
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
    computableInPolyTime_clauseOutputBits (R.variableBits_polyTime.comp (fst _ _))
      (R.clause_polyTime.comp ((fst _ _).prod
        (ComputableInPolyTime.bitsBinaryValue.comp (snd _ _))))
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
count is at most a polynomial in `n` and a size is at most `b * 2 ^ Nat.nthRoot (2 * r) n`, a
polynomial in their sum is eventually at most `2 ^ Nat.nthRoot r n`. -/
private theorem eventually_mul_add_add_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r)
    (c₀ k₀ a b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ V S : ℕ, V ≤ a * (n + 1) ^ k → S ≤ b * 2 ^ Nat.nthRoot (2 * r) n →
      c₀ * (V + S + 1) ^ k₀ ≤ 2 ^ Nat.nthRoot r n := by
  filter_upwards [Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot hr
    (c₀ * (a + b + 1) ^ k₀) (k * k₀) k₀] with n hn V S hV hS
  refine le_trans ?_ hn
  have hX : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hY : 1 ≤ 2 ^ Nat.nthRoot (2 * r) n := Nat.one_le_two_pow
  have hVS : V + S + 1 ≤ (a + b + 1) * (n + 1) ^ k * 2 ^ Nat.nthRoot (2 * r) n := by
    generalize (n + 1) ^ k = X at *
    generalize 2 ^ Nat.nthRoot (2 * r) n = Y at *
    nlinarith [Nat.mul_le_mul_left (a * X) hY, Nat.mul_le_mul_left (b * Y) hX,
      Nat.mul_le_mul hX hY]
  calc c₀ * (V + S + 1) ^ k₀
      ≤ c₀ * ((a + b + 1) * (n + 1) ^ k * 2 ^ Nat.nthRoot (2 * r) n) ^ k₀ := by gcongr
    _ = _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (Nat.nthRoot (2 * r) n) k₀]
        ring

/-- **A hard language with hard formulas for De Morgan witnesses** ([Williams2014], proof of
Theorems 1.1 and 1.2): if `P ⊆ ACC⁰`, then for some `r > 0` there is a language `H` in
`NTIME (2 ^ n)` with a quasilinear succinct reduction `R` such that, for every `c` and every
length bound, some instance `x ∈ H` of at least that length has a formula that no De Morgan circuit
of size at most `c * 2 ^ Nat.nthRoot r |x|` satisfies, with variables read in binary. This is
`exists_hard_formula` for the satisfying assignments computed by small De Morgan circuits, which
the `AC⁰[m]` circuits for circuit evaluation turn into small `AC⁰[m]` circuits of depth `d + 1`
(`Unbounded.exists_computes_code_le`); it is used with an easy-witness lemma for `NEXP` or
`NQuasiP`. -/
public theorem exists_hard_formula_deMorgan
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) :
    ∃ (r : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ c N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ C : Circuit signature (R.variableBits x) 1,
          C.size ≤ c * 2 ^ Nat.nthRoot r x.length →
          (R.formula x).eval (fun v => C.eval interpretation
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  obtain ⟨d, m, hm, huniform⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 hP
  obtain ⟨r_w, H, R, hrw, hH, hhard⟩ := exists_hard_formula hm fun L hL =>
    huniform L (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn hL))
  refine ⟨2 * r_w, H, R, by omega, hH, fun c N₀ => ?_⟩
  -- `AC⁰[m]` circuits for circuit evaluation, and the code length of the witnesses
  obtain ⟨sE, hsE, hU⟩ := huniform circuitEvalLanguage
    (ACC0_subset_PPoly (hP _ circuitEvalLanguage_mem_P))
  obtain ⟨c₀, k₀, hW⟩ := Unbounded.exists_computes_code_le (by omega : 0 < m) hsE hU
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (eventually_mul_add_add_pow_le_two_pow_nthRoot hrw c₀ k₀ cr c kr)
  obtain ⟨x, hxH, hx, hno⟩ := hhard (max N₀ N₁)
  refine ⟨x, hxH, (le_max_left _ _).trans hx, fun C hCs => ?_⟩
  obtain ⟨W, hWc, hWd, hWl⟩ := hW C
  have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
    simpa [encUnary_apply] using hr_le x
  have hlen := hWl.trans (hN₁ _ ((le_max_right _ _).trans hx) _ _ hr hCs)
  have hWC (y : BitString (R.variableBits x)) :
      W.eval (Unbounded.extInterpretation (modGate m)) y 0 = C.eval interpretation y 0 :=
    congrFun (hWc y) 0
  simpa only [hWC] using hno W hWd hlen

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
    huniform L (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn hL))
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  -- small circuits for the witness language, with `delimit x` hardwired
  obtain ⟨s, hs, hW⟩ := huniform R.witnessLanguage
    (ACC0_subset_PPoly (hall _ R.witnessLanguage_mem_ENP))
  obtain ⟨c, k, hWc⟩ := Unbounded.exists_hardwirePrefix_code_le (by omega : 0 < m) hs hW
  let B : ℕ → ℕ := fun n => c * (2 * n + 1 + cr * (n + 1) ^ kr + 1) ^ k
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  obtain ⟨cB, kB, hB_le⟩ := polynomiallyBounded_iff_le.1 hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hrw cB kB)
  obtain ⟨x, hxH, hx, hno⟩ := hhard N₀
  obtain ⟨W, hWe, hWd, hWl⟩ := hWc (delimit x) (R.variableBits x)
  have hlen : (Circuit.encCode Unbounded.encExtOp W.code).length ≤
      2 ^ Nat.nthRoot r_w x.length := by
    have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
      have := hr_le x
      simpa [encUnary_apply] using this
    calc (Circuit.encCode Unbounded.encExtOp W.code).length
        ≤ c * ((delimit x).length + R.variableBits x + 1) ^ k := hWl
      _ ≤ B x.length := by dsimp only [B]; rw [length_delimit]; gcongr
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
