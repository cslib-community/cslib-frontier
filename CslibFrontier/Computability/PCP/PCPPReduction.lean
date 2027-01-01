/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.PCP.LocalTest.Property
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# PCPP reductions for Boolean circuits and generic 3-query 3-OR query reduction

Formalizes **Definition 7.17** and **Exercise 7.12** from
[O'Donnell, *Analysis of Boolean Functions*, §7.2 & §7.5, pp. 182–183, 197][ODonnell2014]:

* **Definition 7.17** (`Cslib.PCP.PCPPCheck`, `Cslib.PCP.PCPPDesc`, `Cslib.PCP.PCPPReduction`):
  explicit list-based description of a non-adaptive PCPP system (listing for each outcome of the
  tester's randomness which input/proof positions are queried and the truth table of the acceptance
  predicate), its exact semantics as a `Cslib.PCP.LocalTest`, and the uniform multi-tape Turing
  machine interface for a PCPP reduction mapping a De Morgan Boolean circuit `C` to a PCPP system
  for `{w | C(w) = 1}` in time and space `poly(size(C), ℓ)`.
* **Exercise 7.12** (`Cslib.PCP.toThreeORPCPP`, `Cslib.PCP.computableInPolyTime_toThreeORPCPP`,
  `Cslib.PCP.PCPPReduction.toThreeOR`): given any `r`-query (`r ≥ 1`) PCPP reduction `R₁` with
  proof length `ℓ₁` and rejection rate `λ > 0`, constructs a 3-query PCPP reduction `R₂` whose
  checks are all logical ORs of exactly three literals (`PCPPDesc.AllThreeOR`), with proof length
  at most `ℓ₁ + r * 2 ^ r * m` (where `m = (R₁.reduce c).checks.length` is the number of checks of
  `R₁`'s output) and rejection rate at least `λ / (r * 2 ^ r)`.

## Main definitions

* `Cslib.PCP.PCPPCheck`, `Cslib.PCP.PCPPDesc`: explicit description of a PCPP system.
* `Cslib.PCP.encPCPPCheck`, `Cslib.PCP.encPCPPDesc`: binary encodings for multi-tape TMs.
* `Cslib.PCP.PCPPDesc.WellFormed`, `Cslib.PCP.PCPPDesc.toLocalTest`,
  `Cslib.PCP.PCPPDesc.IsPCPPFor`: well-formedness and `LocalTest`/`IsPCPP` semantics.
* `Cslib.PCP.threeORTable`, `Cslib.PCP.threeORCheck`, `Cslib.PCP.PCPPCheck.IsThreeOR`,
  `Cslib.PCP.PCPPDesc.AllThreeOR`: exact 3-literal logical-OR predicate characterization.
* `Cslib.PCP.circuitProperty`, `Cslib.PCP.PCPPReduction`: Definition 7.17.
* `Cslib.PCP.toThreeORPCPP`, `Cslib.PCP.PCPPReduction.toThreeOR`: Exercise 7.12 transformation.

## Main results

* `Cslib.PCP.isPCPPFor_toThreeORPCPP`: Exercise 7.12 completeness, soundness, proof-length, and
  3-OR preservation on any well-formed `PCPPDesc`.
* `Cslib.PCP.computableInPolyTime_toThreeORPCPP`: `toThreeORPCPP` is computable in polynomial time
  on a deterministic multi-tape Turing machine.
* `Cslib.PCP.PCPPReduction.toThreeOR`: full Exercise 7.12 transformation on `PCPPReduction`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.2 (Definition 7.17, pp. 182–183) and
  §7.5 (Exercise 7.12, p. 197)][ODonnell2014]
-/

public section

namespace Cslib.PCP

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped BigOperators

/-! ### Explicit PCPP system descriptions and binary encodings (Definition 7.17) -/

/-- Explicit description of a single non-adaptive check of a PCPP system: `queries` lists the
queried positions in `{0, ..., n + ℓ - 1}` (the first `n` are input bits and the remaining `ℓ` are
proof bits), and `truthTable` lists the `2 ^ r` Boolean outputs of the acceptance predicate indexed
by `BitString.equivFin r`. -/
structure PCPPCheck where
  /-- Queried bit indices in `{0, ..., n + ℓ - 1}`. -/
  queries : List ℕ
  /-- Truth table of the `r`-ary Boolean acceptance predicate, indexed by `BitString.equivFin r`. -/
  truthTable : List Bool
  deriving DecidableEq

/-- Explicit description of a PCPP system [O'Donnell, §7.2, pp. 182–183][ODonnell2014]: input
length `numInputs`, proof length `proofLen`, query arity `arity`, and the list `checks` of checks
(one per outcome of the tester's uniform randomness). -/
structure PCPPDesc where
  /-- Number of input bits `n`. -/
  numInputs : ℕ
  /-- Proof length `ℓ`. -/
  proofLen : ℕ
  /-- Number of queried bits `r` per check. -/
  arity : ℕ
  /-- List of checks, one per outcome of the tester's randomness. -/
  checks : List PCPPCheck
  deriving DecidableEq

/-- Binary encoding of a `PCPPCheck` as `(queries, truthTable)`. -/
@[expose]
def encPCPPCheck : PCPPCheck ↪ List Bool where
  toFun chk := encProd (encList encNat) encBits (chk.queries, chk.truthTable)
  inj' a b h := by
    have h' := (encProd (encList encNat) encBits).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Binary encoding of a `PCPPDesc` as `((numInputs, proofLen), (arity, checks))`. -/
@[expose]
def encPCPPDesc : PCPPDesc ↪ List Bool where
  toFun d :=
    encProd (encProd encNat encNat) (encProd encNat (encList encPCPPCheck))
      ((d.numInputs, d.proofLen), (d.arity, d.checks))
  inj' a b h := by
    have h' := (encProd (encProd encNat encNat)
      (encProd encNat (encList encPCPPCheck))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1.1, h'.1.2, h'.2.1, h'.2.2]

/-- Well-formedness of a `PCPPDesc`: at least one check, every check queries exactly `d.arity`
in-range positions `< d.numInputs + d.proofLen`, and every truth table has length `2 ^ d.arity`. -/
@[expose]
def PCPPDesc.WellFormed (d : PCPPDesc) : Prop :=
  d.checks ≠ [] ∧
    ∀ chk ∈ d.checks,
      chk.queries.length = d.arity ∧
      (∀ p ∈ chk.queries, p < d.numInputs + d.proofLen) ∧
      chk.truthTable.length = 2 ^ d.arity

/-- Read a combined input-and-proof word at a global position `p < n + ℓ`. -/
@[expose]
def evalPos {n ℓ : ℕ} (w : Fin n → Bool) (pf : Fin ℓ → Bool) (p : ℕ) : Bool :=
  if h : p < n then w ⟨p, h⟩
  else if h' : p - n < ℓ then pf ⟨p - n, h'⟩
  else false

/-- Semantics of a well-formed `PCPPDesc` as a `Cslib.PCP.LocalTest`. -/
@[expose]
def PCPPDesc.toLocalTest (d : PCPPDesc) (hwf : d.WellFormed) :
    LocalTest (Fin d.numInputs ⊕ Fin d.proofLen) (Fin d.checks.length) (Fin d.arity) Bool where
  query idx i :=
    have hchk := hwf.2 d.checks[idx.val] (List.getElem_mem idx.isLt)
    have hi : i.val < d.checks[idx.val].queries.length := by rw [hchk.1]; exact i.isLt
    let p := d.checks[idx.val].queries[i.val]
    have hp : p < d.numInputs + d.proofLen := hchk.2.1 p (List.getElem_mem hi)
    if h : p < d.numInputs then Sum.inl ⟨p, h⟩
    else Sum.inr ⟨p - d.numInputs, by omega⟩
  Accepts idx a :=
    d.checks[idx.val].truthTable.getD (BitString.equivFin d.arity a).val false = true

/-- A `PCPPDesc` is a valid PCPP system for `C` with rejection rate `lam` if it is well-formed and
its induced `LocalTest` satisfies `LocalTest.IsPCPP C lam`. -/
@[expose]
def PCPPDesc.IsPCPPFor (d : PCPPDesc) (C : Set (Fin d.numInputs → Bool)) (lam : ℝ) : Prop :=
  ∃ hwf : d.WellFormed, (d.toLocalTest hwf).IsPCPP C lam

/-- Reading the `i`-th queried position of `d.toLocalTest hwf` on `Sum.elim w pf` equals
`evalPos w pf (chk.queries.getD i 0)`. -/
theorem PCPPDesc.toLocalTest_query_elim (d : PCPPDesc) (hwf : d.WellFormed)
    (w : Fin d.numInputs → Bool) (pf : Fin d.proofLen → Bool)
    (idx : Fin d.checks.length) (i : Fin d.arity) :
    Sum.elim w pf ((d.toLocalTest hwf).query idx i) =
      evalPos w pf (d.checks[idx.val].queries.getD i.val 0) := by
  have hchk := hwf.2 d.checks[idx.val] (List.getElem_mem idx.isLt)
  have hi : i.val < d.checks[idx.val].queries.length := by rw [hchk.1]; exact i.isLt
  have hp : d.checks[idx.val].queries[i.val] < d.numInputs + d.proofLen :=
    hchk.2.1 _ (List.getElem_mem hi)
  simp only [toLocalTest, evalPos, List.getD_eq_getElem _ 0 hi]
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

/-- The string property `{w | C(w) = true}` decided by a single-output De Morgan circuit `c`
[O'Donnell, eq. (7.2), p. 182][ODonnell2014]. -/
@[expose]
def circuitProperty (c : Σ n, Circuit signature n 1) : Set (Fin c.1 → Bool) :=
  {w | c.2.eval Boolean.interpretation w 0 = true}

/-- **Definition 7.17 (PCPP reduction for Boolean circuits)** [O'Donnell, §7.2,
pp. 182–183][ODonnell2014]: a uniform multi-tape Turing machine algorithm taking a single-output De
Morgan circuit `c` and outputting the explicit description `reduce c : PCPPDesc` of an `r`-query,
proof-length-`≤ ℓ c`, rejection-rate-`lam` PCPP system for `circuitProperty c`, running in time and
space `poly(size(c), ℓ c)`. -/
structure PCPPReduction (r : ℕ) (ℓ : (Σ n, Circuit signature n 1) → ℕ) (lam : ℝ) where
  /-- Maps a single-output De Morgan circuit to the explicit description of a PCPP system. -/
  reduce : (Σ n, Circuit signature n 1) → PCPPDesc
  /-- The output PCPP targets the input length `c.1` of `c`. -/
  numInputs_eq : ∀ c, (reduce c).numInputs = c.1
  /-- Every check in the output PCPP makes exactly `r` queries. -/
  arity_eq : ∀ c, (reduce c).arity = r
  /-- The output PCPP proof length is at most `ℓ c`. -/
  proofLen_le : ∀ c, (reduce c).proofLen ≤ ℓ c
  /-- For every circuit `c`, `reduce c` is a valid PCPP for `circuitProperty c` with rate `lam`. -/
  isPCPP : ∀ c,
    (reduce c).IsPCPPFor {w | w ∘ Fin.cast (numInputs_eq c).symm ∈ circuitProperty c} lam
  /-- Uniform deterministic multi-tape TM bound: `reduce` runs in time and space
  `O((|encCircuit 1 c| + ℓ c + 1) ^ D)`. -/
  computable : ∃ C D : ℕ,
    ComputableInOWithOutput reduce (encCircuit 1) encPCPPDesc
      (fun c => C * ((encCircuit 1 c).length + ℓ c + 1) ^ D)
      (fun c => C * ((encCircuit 1 c).length + ℓ c + 1) ^ D)

/-! ### Exact 3-literal logical-OR checks -/

/-- Length-8 truth table of the 3-literal logical OR `(a 0 = b₀) ∨ (a 1 = b₁) ∨ (a 2 = b₂)` on
`Fin 3 → Bool`, indexed by `BitString.equivFin 3`. -/
@[expose]
def threeORTable (b₀ b₁ b₂ : Bool) : List Bool :=
  (List.range 8).map fun k =>
    (k.testBit 0 == b₀) || (k.testBit 1 == b₁) || (k.testBit 2 == b₂)

/-- Construct a 3-query logical-OR check querying `(p₀, p₁, p₂)` with literal polarities
`(b₀, b₁, b₂)`. -/
@[expose]
def threeORCheck (p₀ p₁ p₂ : ℕ) (b₀ b₁ b₂ : Bool) : PCPPCheck :=
  ⟨[p₀, p₁, p₂], threeORTable b₀ b₁ b₂⟩

/-- A `PCPPCheck` is a **3-OR check** if it queries 3 bits and its predicate is a logical OR of
three literals `(a 0 = b₀) ∨ (a 1 = b₁) ∨ (a 2 = b₂)`. -/
@[expose]
def PCPPCheck.IsThreeOR (chk : PCPPCheck) : Prop :=
  chk.queries.length = 3 ∧ ∃ b₀ b₁ b₂ : Bool, chk.truthTable = threeORTable b₀ b₁ b₂

/-- Every check in a `PCPPDesc` is a 3-literal logical OR. -/
@[expose]
def PCPPDesc.AllThreeOR (d : PCPPDesc) : Prop :=
  d.arity = 3 ∧ ∀ chk ∈ d.checks, chk.IsThreeOR

private theorem length_threeORTable (b₀ b₁ b₂ : Bool) : (threeORTable b₀ b₁ b₂).length = 8 := by
  simp [threeORTable]

private theorem isThreeOR_threeORCheck (p₀ p₁ p₂ : ℕ) (b₀ b₁ b₂ : Bool) :
    (threeORCheck p₀ p₁ p₂ b₀ b₁ b₂).IsThreeOR :=
  ⟨rfl, b₀, b₁, b₂, rfl⟩

/-- Entry `(equivFin 3 a).val` of `threeORTable b₀ b₁ b₂` is `true` iff some literal matches. -/
theorem getD_threeORTable (b₀ b₁ b₂ : Bool) (a : Fin 3 → Bool) :
    (threeORTable b₀ b₁ b₂).getD (BitString.equivFin 3 a).val false = true ↔
      a 0 = b₀ ∨ a 1 = b₁ ∨ a 2 = b₂ := by
  have hlt : (BitString.equivFin 3 a).val < 8 := (BitString.equivFin 3 a).isLt
  have hlen : (BitString.equivFin 3 a).val < (threeORTable b₀ b₁ b₂).length := by
    rw [length_threeORTable]
    exact hlt
  rw [List.getD_eq_getElem _ false hlen]
  simp only [threeORTable, List.getElem_map, List.getElem_range]
  have h0 : (BitString.equivFin 3 a : ℕ).testBit 0 = a 0 := BitString.testBit_equivFin a 0
  have h1 : (BitString.equivFin 3 a : ℕ).testBit 1 = a 1 := BitString.testBit_equivFin a 1
  have h2 : (BitString.equivFin 3 a : ℕ).testBit 2 = a 2 := BitString.testBit_equivFin a 2
  rw [h0, h1, h2]
  simp [Bool.or_eq_true, or_assoc]

/-- Direct evaluation of a `PCPPCheck` against a global bit assignment `σ : ℕ → Bool`. -/
@[expose]
def PCPPCheck.passesOn (chk : PCPPCheck) (σ : ℕ → Bool) : Prop :=
  chk.truthTable.getD
    (BitString.equivFin chk.queries.length fun i => σ (chk.queries.getD i.val 0)).val false = true

/-- Decidability of `PCPPCheck.passesOn`. -/
instance (chk : PCPPCheck) (σ : ℕ → Bool) : Decidable (chk.passesOn σ) :=
  inferInstanceAs (Decidable (_ = true))

private theorem passesOn_threeORCheck (p₀ p₁ p₂ : ℕ) (b₀ b₁ b₂ : Bool) (σ : ℕ → Bool) :
    (threeORCheck p₀ p₁ p₂ b₀ b₁ b₂).passesOn σ ↔
      σ p₀ = b₀ ∨ σ p₁ = b₁ ∨ σ p₂ = b₂ := by
  have h := getD_threeORTable b₀ b₁ b₂ fun i : Fin 3 => σ ([p₀, p₁, p₂].getD i.val 0)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ] at h
  exact h

private theorem val_equivFin_congr {m n : ℕ} (h : m = n) (f : ℕ → Bool) :
    (BitString.equivFin m fun i => f i.val).val = (BitString.equivFin n fun i => f i.val).val := by
  subst h; rfl

/-- A check in `d.toLocalTest hwf` passes on `Sum.elim w pf` iff the corresponding `PCPPCheck`
passes on `evalPos w pf`. -/
theorem passes_toLocalTest_iff (d : PCPPDesc) (hwf : d.WellFormed)
    (w : Fin d.numInputs → Bool) (pf : Fin d.proofLen → Bool) (idx : Fin d.checks.length) :
    (d.toLocalTest hwf).Passes (Sum.elim w pf) idx ↔
      d.checks[idx.val].passesOn (evalPos w pf) := by
  have hlen : d.arity = d.checks[idx.val].queries.length :=
    (hwf.2 d.checks[idx.val] (List.getElem_mem idx.isLt)).1.symm
  have hfn : (fun i : Fin d.arity => Sum.elim w pf ((d.toLocalTest hwf).query idx i)) =
      fun i => evalPos w pf (d.checks[idx.val].queries.getD i.val 0) :=
    funext fun i => d.toLocalTest_query_elim hwf w pf idx i
  change (d.toLocalTest hwf).Accepts idx
      (fun i => Sum.elim w pf ((d.toLocalTest hwf).query idx i)) ↔ _
  rw [hfn]
  simp only [PCPPDesc.toLocalTest, PCPPCheck.passesOn]
  rw [val_equivFin_congr hlen fun k => evalPos w pf (d.checks[idx.val].queries.getD k 0)]

/-- The acceptance probability of `d.toLocalTest hwf` equals the fraction of checks in `d.checks`
that pass on `evalPos w pf`. -/
theorem acceptProb_toLocalTest_eq_countP (d : PCPPDesc) (hwf : d.WellFormed)
    (w : Fin d.numInputs → Bool) (pf : Fin d.proofLen → Bool) :
    (d.toLocalTest hwf).acceptProb (Sum.elim w pf) =
      (d.checks.countP (fun chk => decide (chk.passesOn (evalPos w pf))) : ℝ) /
        d.checks.length := by
  classical
  rw [LocalTest.acceptProb, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  have hsum : (∑ idx : Fin d.checks.length,
      if (d.toLocalTest hwf).Passes (Sum.elim w pf) idx then (1 : ℝ) else 0) =
      (∑ idx : Fin d.checks.length,
        if decide (d.checks[idx.val].passesOn (evalPos w pf)) = true then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun idx _ => by
      simp only [passes_toLocalTest_iff, decide_eq_true_eq]
  rw [hsum, Finset.sum_boole]
  congr 1
  have hall : (List.finRange d.checks.length).toFinset = Finset.univ := by
    ext x
    simp
  have hcnt := ((List.nodup_finRange d.checks.length).card_eq_countP
    (P := fun idx : Fin d.checks.length =>
      decide (d.checks[idx.val].passesOn (evalPos w pf)))).symm
  rw [hall] at hcnt
  rw [← hcnt]
  have hmap : d.checks = (List.finRange d.checks.length).map fun idx => d.checks[idx.val] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  conv_rhs => rw [hmap, List.countP_map]
  rfl

/-! ### Exercise 7.12: Splitting an `r`-query check into exact 3-OR checks -/

/-- Non-recursive Tseitin splitting of a clause `lits : List (ℕ × Bool)` of width `k ≥ 1` into
exactly `max 1 (k - 2)` exact-3-OR checks, using fresh auxiliary variables in
`[auxStart, auxStart + (k - 3))`. -/
@[expose]
def splitClauseChecks (auxStart : ℕ) (lits : List (ℕ × Bool)) : List PCPPCheck :=
  let k := lits.length
  let l0 := lits.getD 0 (0, false)
  let l1 := lits.getD 1 (0, false)
  let l2 := lits.getD 2 (0, false)
  if k ≤ 1 then [threeORCheck l0.1 l0.1 l0.1 l0.2 l0.2 l0.2]
  else if k = 2 then [threeORCheck l0.1 l1.1 l1.1 l0.2 l1.2 l1.2]
  else if k = 3 then [threeORCheck l0.1 l1.1 l2.1 l0.2 l1.2 l2.2]
  else
    (List.range (k - 2)).map fun t =>
      if t = 0 then
        threeORCheck l0.1 l1.1 auxStart l0.2 l1.2 true
      else if t + 1 = k - 2 then
        let lm2 := lits.getD (k - 2) (0, false)
        let lm1 := lits.getD (k - 1) (0, false)
        threeORCheck (auxStart + t - 1) lm2.1 lm1.1 false lm2.2 lm1.2
      else
        let lt1 := lits.getD (t + 1) (0, false)
        threeORCheck (auxStart + t - 1) lt1.1 (auxStart + t) false lt1.2 true

private theorem length_splitClauseChecks (auxStart : ℕ) (lits : List (ℕ × Bool)) :
    (splitClauseChecks auxStart lits).length = max 1 (lits.length - 2) := by
  unfold splitClauseChecks
  dsimp only
  split_ifs <;> simp only [List.length_singleton, List.length_map, List.length_range] <;> omega

private theorem isThreeOR_of_mem_splitClauseChecks {auxStart : ℕ} {lits : List (ℕ × Bool)}
    {chk : PCPPCheck} (hchk : chk ∈ splitClauseChecks auxStart lits) : chk.IsThreeOR := by
  unfold splitClauseChecks at hchk
  dsimp only at hchk
  split_ifs at hchk
  · rw [List.mem_singleton.mp hchk]; exact isThreeOR_threeORCheck _ _ _ _ _ _
  · rw [List.mem_singleton.mp hchk]; exact isThreeOR_threeORCheck _ _ _ _ _ _
  · rw [List.mem_singleton.mp hchk]; exact isThreeOR_threeORCheck _ _ _ _ _ _
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hchk
    split_ifs <;> exact isThreeOR_threeORCheck _ _ _ _ _ _

private theorem queries_lt_of_mem_splitClauseChecks {auxStart bound : ℕ} {lits : List (ℕ × Bool)}
    (hlits : 0 < lits.length) (horig : ∀ l ∈ lits, l.1 < bound)
    (haux : auxStart + (lits.length - 3) ≤ bound)
    {chk : PCPPCheck} (hchk : chk ∈ splitClauseChecks auxStart lits)
    {p : ℕ} (hp : p ∈ chk.queries) : p < bound := by
  have hget : ∀ i < lits.length, (lits.getD i (0, false)).1 < bound := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact horig _ (List.getElem_mem hi)
  unfold splitClauseChecks at hchk
  dsimp only at hchk
  split_ifs at hchk with h1 h2 h3
  · rw [List.mem_singleton.mp hchk] at hp
    simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact hget 0 hlits
  · rw [List.mem_singleton.mp hchk] at hp
    simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hget 0 hlits
    · exact hget 1 (by omega)
    · exact hget 1 (by omega)
  · rw [List.mem_singleton.mp hchk] at hp
    simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hget 0 hlits
    · exact hget 1 (by omega)
    · exact hget 2 (by omega)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hchk
    rw [List.mem_range] at ht
    split_ifs at hp with ht0 htl
    · simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hget 0 (by omega)
      · exact hget 1 (by omega)
      · omega
    · simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · omega
      · exact hget (lits.length - 2) (by omega)
      · exact hget (lits.length - 1) (by omega)
    · simp only [threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · omega
      · exact hget (t + 1) (by omega)
      · omega

private theorem splitClauseChecks_aux_true_of_false {auxStart : ℕ} {lits : List (ℕ × Bool)}
    {σ : ℕ → Bool} (hk : 4 ≤ lits.length)
    (hfalse : ∀ i < lits.length, σ (lits.getD i (0, false)).1 ≠ (lits.getD i (0, false)).2)
    (hall : ∀ chk ∈ splitClauseChecks auxStart lits, chk.passesOn σ) :
    ∀ t < lits.length - 3, σ (auxStart + t) = true := by
  have hmem_t : ∀ t < lits.length - 2,
      (if t = 0 then
          threeORCheck (lits.getD 0 (0, false)).1 (lits.getD 1 (0, false)).1 auxStart
            (lits.getD 0 (0, false)).2 (lits.getD 1 (0, false)).2 true
        else if t + 1 = lits.length - 2 then
          threeORCheck (auxStart + t - 1) (lits.getD (lits.length - 2) (0, false)).1
            (lits.getD (lits.length - 1) (0, false)).1 false
            (lits.getD (lits.length - 2) (0, false)).2 (lits.getD (lits.length - 1) (0, false)).2
        else
          threeORCheck (auxStart + t - 1) (lits.getD (t + 1) (0, false)).1 (auxStart + t) false
            (lits.getD (t + 1) (0, false)).2 true).passesOn σ := by
    intro t ht
    apply hall
    unfold splitClauseChecks
    dsimp only
    have hne1 : ¬(lits.length ≤ 1) := by omega
    have hne2 : ¬(lits.length = 2) := by omega
    have hne3 : ¬(lits.length = 3) := by omega
    simp only [hne1, hne2, hne3, ↓reduceIte]
    exact List.mem_map_of_mem (List.mem_range.mpr ht)
  intro t
  induction t with
  | zero =>
    intro _
    have h := hmem_t 0 (by omega)
    simp only [↓reduceIte, passesOn_threeORCheck] at h
    rcases h with h | h | h
    · exact absurd h (hfalse 0 (by omega))
    · exact absurd h (hfalse 1 (by omega))
    · simpa using h
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have h := hmem_t (t + 1) (by omega)
    have hne0 : ¬(t + 1 = 0) := by omega
    have hnel : ¬(t + 1 + 1 = lits.length - 2) := by omega
    simp only [hne0, hnel, ↓reduceIte, passesOn_threeORCheck] at h
    have hsub : auxStart + (t + 1) - 1 = auxStart + t := by omega
    rw [hsub, hprev] at h
    rcases h with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (hfalse (t + 2) (by omega))
    · exact h

/-- **Soundness of `splitClauseChecks`**: if every check in `splitClauseChecks auxStart lits`
passes on `σ`, then some literal in `lits` (`lits.length ≥ 1`) is satisfied by `σ`. -/
private theorem exists_lit_of_forall_splitClauseChecks {auxStart : ℕ} {lits : List (ℕ × Bool)}
    {σ : ℕ → Bool} (hlits : 0 < lits.length)
    (hall : ∀ chk ∈ splitClauseChecks auxStart lits, chk.passesOn σ) :
    ∃ i < lits.length, σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2 := by
  by_contra! hfalse
  by_cases hk : lits.length ≤ 3
  · unfold splitClauseChecks at hall
    dsimp only at hall
    split_ifs at hall with h1 h2 h3
    · have h := (passesOn_threeORCheck _ _ _ _ _ _ _).mp (hall _ List.mem_cons_self)
      rcases h with h | h | h <;> exact hfalse 0 hlits h
    · have h := (passesOn_threeORCheck _ _ _ _ _ _ _).mp (hall _ List.mem_cons_self)
      rcases h with h | h | h
      · exact hfalse 0 hlits h
      · exact hfalse 1 (by omega) h
      · exact hfalse 1 (by omega) h
    · have h := (passesOn_threeORCheck _ _ _ _ _ _ _).mp (hall _ List.mem_cons_self)
      rcases h with h | h | h
      · exact hfalse 0 hlits h
      · exact hfalse 1 (by omega) h
      · exact hfalse 2 (by omega) h
    · omega
  · have haux := splitClauseChecks_aux_true_of_false (by omega) hfalse hall (lits.length - 4)
      (by omega)
    have hlast : (threeORCheck (auxStart + (lits.length - 3) - 1)
        (lits.getD (lits.length - 2) (0, false)).1 (lits.getD (lits.length - 1) (0, false)).1 false
        (lits.getD (lits.length - 2) (0, false)).2
        (lits.getD (lits.length - 1) (0, false)).2).passesOn σ := by
      apply hall
      unfold splitClauseChecks
      dsimp only
      have hne1 : ¬(lits.length ≤ 1) := by omega
      have hne2 : ¬(lits.length = 2) := by omega
      have hne3 : ¬(lits.length = 3) := by omega
      simp only [hne1, hne2, hne3, ↓reduceIte]
      have hmem := List.mem_map_of_mem
        (f := fun t => if t = 0 then
            threeORCheck (lits.getD 0 (0, false)).1 (lits.getD 1 (0, false)).1 auxStart
              (lits.getD 0 (0, false)).2 (lits.getD 1 (0, false)).2 true
          else if t + 1 = lits.length - 2 then
            threeORCheck (auxStart + t - 1) (lits.getD (lits.length - 2) (0, false)).1
              (lits.getD (lits.length - 1) (0, false)).1 false
              (lits.getD (lits.length - 2) (0, false)).2 (lits.getD (lits.length - 1) (0, false)).2
          else
            threeORCheck (auxStart + t - 1) (lits.getD (t + 1) (0, false)).1 (auxStart + t) false
              (lits.getD (t + 1) (0, false)).2 true)
        (List.mem_range.mpr (by omega : lits.length - 3 < lits.length - 2))
      have hne0 : ¬(lits.length - 3 = 0) := by omega
      have heql : lits.length - 3 + 1 = lits.length - 2 := by omega
      simpa only [hne0, heql, ↓reduceIte] using hmem
    rw [passesOn_threeORCheck] at hlast
    have hsub : auxStart + (lits.length - 3) - 1 = auxStart + (lits.length - 4) := by omega
    rw [hsub, haux] at hlast
    rcases hlast with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (hfalse (lits.length - 2) (by omega))
    · exact absurd h (hfalse (lits.length - 1) (by omega))

private theorem splitClauseChecks_step_witness {auxStart t : ℕ} {lits : List (ℕ × Bool)}
    {σ : ℕ → Bool} (hk : 4 ≤ lits.length) (ht : t < lits.length - 2)
    (hsat : ∃ i < lits.length, σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2)
    (hwit : ∀ s < lits.length - 3,
      σ (auxStart + s) =
        !(decide (∃ i ≤ s + 1, i < lits.length ∧
          σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2))) :
    (if t = 0 then
        threeORCheck (lits.getD 0 (0, false)).1 (lits.getD 1 (0, false)).1 auxStart
          (lits.getD 0 (0, false)).2 (lits.getD 1 (0, false)).2 true
      else if t + 1 = lits.length - 2 then
        threeORCheck (auxStart + t - 1) (lits.getD (lits.length - 2) (0, false)).1
          (lits.getD (lits.length - 1) (0, false)).1 false
          (lits.getD (lits.length - 2) (0, false)).2 (lits.getD (lits.length - 1) (0, false)).2
      else
        threeORCheck (auxStart + t - 1) (lits.getD (t + 1) (0, false)).1 (auxStart + t) false
          (lits.getD (t + 1) (0, false)).2 true).passesOn σ := by
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := hsat
  split_ifs with ht0 htl
  · rw [passesOn_threeORCheck]
    by_cases hp0 : ∃ i ≤ 1, i < lits.length ∧
        σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2
    · obtain ⟨i, hi1, _, hieq⟩ := hp0
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Or.inl hieq
      · exact Or.inr (Or.inl hieq)
    · right; right
      have hw0 := hwit 0 (by omega)
      simp only [Nat.add_zero, Nat.zero_add, decide_eq_false hp0, Bool.not_false] at hw0
      exact hw0
  · rw [passesOn_threeORCheck]
    by_cases hi : i₀ ≤ t
    · left
      have hw := hwit (t - 1) (by omega)
      have hsub : auxStart + t - 1 = auxStart + (t - 1) := by omega
      have hp : ∃ i ≤ t - 1 + 1, i < lits.length ∧
          σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2 :=
        ⟨i₀, by omega, hi₀_lt, hi₀_eq⟩
      rw [hsub, hw, decide_eq_true hp]; rfl
    · rcases (by omega : i₀ = lits.length - 2 ∨ i₀ = lits.length - 1) with rfl | rfl
      · exact Or.inr (Or.inl hi₀_eq)
      · exact Or.inr (Or.inr hi₀_eq)
  · rw [passesOn_threeORCheck]
    by_cases hprev : ∃ i ≤ t, i < lits.length ∧
        σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2
    · left
      have hw := hwit (t - 1) (by omega)
      have hsub : auxStart + t - 1 = auxStart + (t - 1) := by omega
      have hp : ∃ i ≤ t - 1 + 1, i < lits.length ∧
          σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2 := by
        obtain ⟨i, hi1, hi2, hi3⟩ := hprev
        exact ⟨i, by omega, hi2, hi3⟩
      rw [hsub, hw, decide_eq_true hp]; rfl
    · by_cases hcur : σ (lits.getD (t + 1) (0, false)).1 = (lits.getD (t + 1) (0, false)).2
      · exact Or.inr (Or.inl hcur)
      · right; right
        have hw := hwit t (by omega)
        have hnot : ¬∃ i ≤ t + 1, i < lits.length ∧
            σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2 := by
          rintro ⟨i, hi1, hi2, hi3⟩
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
          · exact hcur hi3
          · exact hprev ⟨i, by omega, hi2, hi3⟩
        rw [hw, decide_eq_false hnot]; rfl

/-- **Completeness of `splitClauseChecks`** with the closed-form prefix-satisfaction witness. -/
private theorem forall_splitClauseChecks_of_witness {auxStart : ℕ} {lits : List (ℕ × Bool)}
    {σ : ℕ → Bool}
    (hsat : ∃ i < lits.length, σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2)
    (hwit : ∀ t < lits.length - 3,
      σ (auxStart + t) =
        !(decide (∃ i ≤ t + 1, i < lits.length ∧
          σ (lits.getD i (0, false)).1 = (lits.getD i (0, false)).2))) :
    ∀ chk ∈ splitClauseChecks auxStart lits, chk.passesOn σ := by
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := hsat
  intro chk hchk
  unfold splitClauseChecks at hchk
  dsimp only at hchk
  split_ifs at hchk with h1 h2 h3
  · rw [List.mem_singleton.mp hchk, passesOn_threeORCheck]
    have hi : i₀ = 0 := by omega
    subst hi; exact Or.inl hi₀_eq
  · rw [List.mem_singleton.mp hchk, passesOn_threeORCheck]
    rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl
    · exact Or.inl hi₀_eq
    · exact Or.inr (Or.inl hi₀_eq)
  · rw [List.mem_singleton.mp hchk, passesOn_threeORCheck]
    rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) with rfl | rfl | rfl
    · exact Or.inl hi₀_eq
    · exact Or.inr (Or.inl hi₀_eq)
    · exact Or.inr (Or.inr hi₀_eq)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hchk
    exact splitClauseChecks_step_witness (by omega) (List.mem_range.mp ht)
      ⟨i₀, hi₀_lt, hi₀_eq⟩ hwit

/-- Tautological exact-3-OR check `(σ p = true) ∨ (σ p = false) ∨ (σ p = true)`. -/
@[expose]
def tautThreeORCheck (p : ℕ) : PCPPCheck :=
  threeORCheck p p p true false true

private theorem passesOn_tautThreeORCheck (p : ℕ) (σ : ℕ → Bool) :
    (tautThreeORCheck p).passesOn σ := by
  rw [tautThreeORCheck, passesOn_threeORCheck]
  cases σ p <;> simp

/-- Expand a single `PCPPCheck` into `max 1 (chk.queries.length - 2) * chk.truthTable.length`
exact-3-OR checks, allocating `(chk.queries.length - 3) * chk.truthTable.length` fresh auxiliary
variables starting at `auxBase`. -/
@[expose]
def expandCheckToThreeOR (auxBase : ℕ) (chk : PCPPCheck) : List PCPPCheck :=
  let r := chk.queries.length
  let k := max 1 (r - 2)
  let p0 := chk.queries.getD 0 0
  chk.truthTable.zipIdx.flatMap fun entry =>
    if entry.1 then
      List.replicate k (tautThreeORCheck p0)
    else
      let lits := chk.queries.zipIdx.map fun q => (q.1, !(entry.2.testBit q.2))
      splitClauseChecks (auxBase + entry.2 * (r - 3)) lits

/-- **Exercise 7.12 transformation** [O'Donnell, §7.5, p. 197][ODonnell2014]: converts any
`r`-query (`r ≥ 1`) `PCPPDesc` into a 3-query exact-3-OR `PCPPDesc`. -/
@[expose]
def toThreeORPCPP (d : PCPPDesc) : PCPPDesc :=
  let chk0 := d.checks.getD 0 ⟨[], []⟩
  let rEff := chk0.queries.length
  let ttLen := chk0.truthTable.length
  let auxPerCheck := (rEff - 3) * ttLen
  let base := d.numInputs + d.proofLen
  let newChecks := d.checks.zipIdx.flatMap fun entry =>
    expandCheckToThreeOR (base + entry.2 * auxPerCheck) entry.1
  ⟨d.numInputs, d.proofLen + d.checks.length * auxPerCheck, 3, newChecks⟩

private theorem length_expandCheckToThreeOR (auxBase : ℕ) (chk : PCPPCheck) :
    (expandCheckToThreeOR auxBase chk).length =
      chk.truthTable.length * max 1 (chk.queries.length - 2) := by
  unfold expandCheckToThreeOR
  rw [List.length_flatMap]
  have hmap : ∀ entry ∈ chk.truthTable.zipIdx,
      (if entry.1 then List.replicate (max 1 (chk.queries.length - 2))
          (tautThreeORCheck (chk.queries.getD 0 0))
        else splitClauseChecks (auxBase + entry.2 * (chk.queries.length - 3))
          (chk.queries.zipIdx.map fun q => (q.1, !(entry.2.testBit q.2)))).length =
        max 1 (chk.queries.length - 2) := fun entry _ => by
    split_ifs
    · simp
    · simp [length_splitClauseChecks]
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_zipIdx]

/-- Every check produced by `toThreeORPCPP` is a 3-literal logical OR. -/
theorem allThreeOR_toThreeORPCPP (d : PCPPDesc) : (toThreeORPCPP d).AllThreeOR := by
  refine ⟨rfl, fun chk hchk => ?_⟩
  unfold toThreeORPCPP at hchk
  obtain ⟨entry, _, hmem⟩ := List.mem_flatMap.mp hchk
  unfold expandCheckToThreeOR at hmem
  obtain ⟨te, _, hmem'⟩ := List.mem_flatMap.mp hmem
  split_ifs at hmem'
  · rw [(List.mem_replicate.mp hmem').2]
    exact isThreeOR_threeORCheck _ _ _ _ _ _
  · exact isThreeOR_of_mem_splitClauseChecks hmem'

/-- Proof-length bound of Exercise 7.12:
`(toThreeORPCPP d).proofLen ≤ d.proofLen + d.arity * 2 ^ d.arity * d.checks.length`. -/
theorem proofLen_toThreeORPCPP_le {d : PCPPDesc} (hwf : d.WellFormed) :
    (toThreeORPCPP d).proofLen ≤ d.proofLen + d.arity * 2 ^ d.arity * d.checks.length := by
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have hchk0 := hwf.2 d.checks[0] (List.getElem_mem h0)
  have hget0 : d.checks.getD 0 ⟨[], []⟩ = d.checks[0] := List.getD_eq_getElem _ _ h0
  simp only [toThreeORPCPP, hget0, hchk0.1, hchk0.2.2]
  have hle : (d.arity - 3) * 2 ^ d.arity ≤ d.arity * 2 ^ d.arity :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hmul : d.checks.length * ((d.arity - 3) * 2 ^ d.arity) ≤
      d.arity * 2 ^ d.arity * d.checks.length := by
    rw [Nat.mul_comm d.checks.length]
    exact Nat.mul_le_mul_right _ hle
  omega

/-- Exact check count of `toThreeORPCPP d` for a well-formed `d`. -/
theorem length_checks_toThreeORPCPP {d : PCPPDesc} (hwf : d.WellFormed) :
    (toThreeORPCPP d).checks.length =
      d.checks.length * (2 ^ d.arity * max 1 (d.arity - 2)) := by
  unfold toThreeORPCPP
  rw [List.length_flatMap]
  have hmap : ∀ entry ∈ d.checks.zipIdx,
      (expandCheckToThreeOR
        (d.numInputs + d.proofLen + entry.2 *
          (((d.checks.getD 0 ⟨[], []⟩).queries.length - 3) *
            (d.checks.getD 0 ⟨[], []⟩).truthTable.length))
        entry.1).length = 2 ^ d.arity * max 1 (d.arity - 2) := by
    intro entry hentry
    have hmem : entry.1 ∈ d.checks :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hentry)
    have hchk := hwf.2 entry.1 hmem
    rw [length_expandCheckToThreeOR, hchk.1, hchk.2.2]
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_zipIdx]

/-- Well-formedness of `toThreeORPCPP d` when `d` is well-formed and `1 ≤ d.arity`. -/
theorem wellFormed_toThreeORPCPP {d : PCPPDesc} (hwf : d.WellFormed) (hr : 1 ≤ d.arity) :
    (toThreeORPCPP d).WellFormed := by
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have hchk0 := hwf.2 d.checks[0] (List.getElem_mem h0)
  have hget0 : d.checks.getD 0 ⟨[], []⟩ = d.checks[0] := List.getD_eq_getElem _ _ h0
  have hne : (toThreeORPCPP d).checks ≠ [] := by
    intro hnil
    have hlen := length_checks_toThreeORPCPP hwf
    rw [hnil, List.length_nil] at hlen
    have hpos : 0 < d.checks.length * (2 ^ d.arity * max 1 (d.arity - 2)) :=
      Nat.mul_pos h0 (Nat.mul_pos (Nat.two_pow_pos d.arity) (by omega))
    omega
  refine ⟨hne, fun chk hchk => ?_⟩
  have h3or := (allThreeOR_toThreeORPCPP d).2 chk hchk
  obtain ⟨b₀, b₁, b₂, htt⟩ := h3or.2
  refine ⟨h3or.1, fun p hp => ?_, by rw [htt, length_threeORTable]; rfl⟩
  unfold toThreeORPCPP at hchk ⊢
  simp only [hget0, hchk0.1, hchk0.2.2] at hchk ⊢
  obtain ⟨⟨c, j⟩, hcj, hmem⟩ := List.mem_flatMap.mp hchk
  obtain ⟨hj_lt, hc_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hcj)
  dsimp only at hc_eq
  have hc_wf := hwf.2 c (by rw [← hc_eq]; exact List.getElem_mem hj_lt)
  unfold expandCheckToThreeOR at hmem
  obtain ⟨⟨out, a⟩, hoa, hmem'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨ha_lt, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hoa)
  rw [hc_wf.2.2] at ha_lt
  split_ifs at hmem'
  · rw [(List.mem_replicate.mp hmem').2] at hp
    simp only [tautThreeORCheck, threeORCheck, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hq0 : 0 < c.queries.length := by rw [hc_wf.1]; omega
    have hp0 : c.queries.getD 0 0 < d.numInputs + d.proofLen := by
      rw [List.getD_eq_getElem _ 0 hq0]
      exact hc_wf.2.1 _ (List.getElem_mem hq0)
    rcases hp with rfl | rfl | rfl <;> omega
  · refine queries_lt_of_mem_splitClauseChecks ?_ ?_ ?_ hmem' hp
    · simp only [List.length_map, List.length_zipIdx, hc_wf.1]; omega
    · intro l hl
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
      have hqm : q.1 ∈ c.queries := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)
      have := hc_wf.2.1 q.1 hqm
      omega
    · simp only [List.length_map, List.length_zipIdx, hc_wf.1]
      have h1 : (a + 1) * (d.arity - 3) ≤ 2 ^ d.arity * (d.arity - 3) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha_lt)
      have h2 : (j + 1) * ((d.arity - 3) * 2 ^ d.arity) ≤
          d.checks.length * ((d.arity - 3) * 2 ^ d.arity) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj_lt)
      have h3 : a * (d.arity - 3) + (d.arity - 3) = (a + 1) * (d.arity - 3) := by ring
      have h4 : j * ((d.arity - 3) * 2 ^ d.arity) + (d.arity - 3) * 2 ^ d.arity =
          (j + 1) * ((d.arity - 3) * 2 ^ d.arity) := by ring
      have h5 : 2 ^ d.arity * (d.arity - 3) = (d.arity - 3) * 2 ^ d.arity := Nat.mul_comm _ _
      omega

private theorem evalPos_extend_of_lt {n ℓ₁ ℓ₂ : ℕ} (w : Fin n → Bool) (pf₁ : Fin ℓ₁ → Bool)
    (pf₂ : Fin (ℓ₁ + ℓ₂) → Bool)
    (hagree : ∀ k : Fin ℓ₁, pf₂ ⟨k.val, by omega⟩ = pf₁ k)
    {p : ℕ} (hp : p < n + ℓ₁) :
    evalPos w pf₂ p = evalPos w pf₁ p := by
  simp only [evalPos]
  split_ifs with h1 h2 h3 <;> first | rfl | omega | exact hagree ⟨p - n, by omega⟩

private theorem exists_failing_expanded_of_failing {d : PCPPDesc} (hwf : d.WellFormed)
    (hr : 1 ≤ d.arity) (w : Fin d.numInputs → Bool) (pf : Fin (toThreeORPCPP d).proofLen → Bool)
    (j : Fin d.checks.length)
    (hfail : ¬d.checks[j.val].passesOn (evalPos w fun k : Fin d.proofLen =>
      pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩)) :
    ∃ chk ∈ expandCheckToThreeOR
        (d.numInputs + d.proofLen + j.val * ((d.arity - 3) * 2 ^ d.arity)) d.checks[j.val],
      ¬chk.passesOn (evalPos w pf) := by
  have hc_wf := hwf.2 d.checks[j.val] (List.getElem_mem j.isLt)
  let pf₁ : Fin d.proofLen → Bool := fun k => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩
  let aVec : Fin d.checks[j.val].queries.length → Bool :=
    fun i => evalPos w pf₁ (d.checks[j.val].queries.getD i.val 0)
  let a : ℕ := (BitString.equivFin d.checks[j.val].queries.length aVec).val
  have ha_lt : a < d.checks[j.val].truthTable.length := by
    rw [hc_wf.2.2, ← hc_wf.1]
    exact (BitString.equivFin _ aVec).isLt
  have hout_false : d.checks[j.val].truthTable[a] = false := by
    have hnot : d.checks[j.val].truthTable.getD a false ≠ true := hfail
    rw [List.getD_eq_getElem _ false ha_lt] at hnot
    exact Bool.eq_false_iff.mpr hnot
  by_contra! hall
  have hmem_zip : (false, a) ∈ d.checks[j.val].truthTable.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem ha_lt, hout_false]
  have hsplit_all : ∀ chk ∈ splitClauseChecks
      (d.numInputs + d.proofLen + j.val * ((d.arity - 3) * 2 ^ d.arity) +
        a * (d.checks[j.val].queries.length - 3))
      (d.checks[j.val].queries.zipIdx.map fun q => (q.1, !(a.testBit q.2))),
      chk.passesOn (evalPos w pf) := by
    intro chk hchk
    refine hall chk ?_
    unfold expandCheckToThreeOR
    refine List.mem_flatMap.mpr ⟨(false, a), hmem_zip, ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using hchk
  have hlits_pos : 0 < (d.checks[j.val].queries.zipIdx.map
      fun q => (q.1, !(a.testBit q.2))).length := by
    simp only [List.length_map, List.length_zipIdx, hc_wf.1]; omega
  obtain ⟨i, hi_lt, hi_eq⟩ := exists_lit_of_forall_splitClauseChecks hlits_pos hsplit_all
  simp only [List.length_map, List.length_zipIdx] at hi_lt
  have hget_lit : (d.checks[j.val].queries.zipIdx.map
      fun q => (q.1, !(a.testBit q.2))).getD i (0, false) =
      (d.checks[j.val].queries[i], !(a.testBit i)) := by
    rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map, List.getElem_zipIdx]
    simp
  rw [hget_lit] at hi_eq
  have hp_lt : d.checks[j.val].queries[i] < d.numInputs + d.proofLen :=
    hc_wf.2.1 _ (List.getElem_mem hi_lt)
  have hev : evalPos w pf d.checks[j.val].queries[i] = evalPos w pf₁ d.checks[j.val].queries[i] :=
    evalPos_extend_of_lt w pf₁ pf (fun _ => rfl) hp_lt
  have hbit : a.testBit i = evalPos w pf₁ d.checks[j.val].queries[i] := by
    have ht := BitString.testBit_equivFin aVec ⟨i, hi_lt⟩
    simpa only [a, aVec, List.getD_eq_getElem _ 0 hi_lt] using ht
  rw [hev, hbit] at hi_eq
  exact (Bool.eq_not_self _).mp hi_eq

private theorem getD_flatten_of_uniform_length {α : Type*} (x₀ : α) (K : ℕ) :
    ∀ (L : List (List α)), (∀ l ∈ L, l.length = K) →
      ∀ (a b : ℕ), a < L.length → b < K →
        L.flatten.getD (a * K + b) x₀ = (L.getD a []).getD b x₀
  | [], _, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | l :: rest, hlen, 0, b, _, hb => by
    have hl : l.length = K := hlen l List.mem_cons_self
    rw [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : b < l.length), ← List.getD_eq_getElem?_getD]
    rfl
  | l :: rest, hlen, a + 1, b, ha, hb => by
    have hl : l.length = K := hlen l List.mem_cons_self
    have hsub : (a + 1) * K + b = l.length + (a * K + b) := by rw [hl]; ring
    have hlen_r : ∀ l' ∈ rest, l'.length = K := fun l' hl' => hlen l' (List.mem_cons_of_mem l hl')
    have hih := getD_flatten_of_uniform_length x₀ K rest hlen_r a b
      (by simpa using ha) hb
    rw [List.flatten_cons, hsub, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD, hih]
    rfl

private theorem getD_checks_toThreeORPCPP {d : PCPPDesc} (hwf : d.WellFormed)
    (j : Fin d.checks.length) {t : ℕ} (ht : t < 2 ^ d.arity * max 1 (d.arity - 2)) :
    (toThreeORPCPP d).checks.getD (j.val * (2 ^ d.arity * max 1 (d.arity - 2)) + t) ⟨[], []⟩ =
      (expandCheckToThreeOR
        (d.numInputs + d.proofLen + j.val * ((d.arity - 3) * 2 ^ d.arity)) d.checks[j.val]).getD
        t ⟨[], []⟩ := by
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have hchk0 := hwf.2 d.checks[0] (List.getElem_mem h0)
  have hget0 : d.checks.getD 0 ⟨[], []⟩ = d.checks[0] := List.getD_eq_getElem _ _ h0
  let L := d.checks.zipIdx.map fun entry =>
    expandCheckToThreeOR
      (d.numInputs + d.proofLen + entry.2 * ((d.arity - 3) * 2 ^ d.arity)) entry.1
  have hchecks : (toThreeORPCPP d).checks = L.flatten := by
    simp only [toThreeORPCPP, hget0, hchk0.1, hchk0.2.2, List.flatMap_def, L]
  have hblen : ∀ l ∈ L, l.length = 2 ^ d.arity * max 1 (d.arity - 2) := by
    intro l hl
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hl
    have hc := hwf.2 entry.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hentry))
    rw [length_expandCheckToThreeOR, hc.1, hc.2.2]
  have hjL : j.val < L.length := by simp [L]
  rw [hchecks, getD_flatten_of_uniform_length _ _ L hblen j.val t hjL ht,
    List.getD_eq_getElem _ _ hjL]
  simp [L]

open Classical in
private theorem card_failing_le_toThreeORPCPP {d : PCPPDesc} (hwf : d.WellFormed)
    (hr : 1 ≤ d.arity) (w : Fin d.numInputs → Bool) (pf : Fin (toThreeORPCPP d).proofLen → Bool) :
    let hwf₂ := wellFormed_toThreeORPCPP hwf hr
    let pf₁ : Fin d.proofLen → Bool := fun k => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩
    #(univ.filter fun j : Fin d.checks.length =>
      ¬(d.toLocalTest hwf).Passes (Sum.elim w pf₁) j) ≤
      #(univ.filter fun idx : Fin (toThreeORPCPP d).checks.length =>
        ¬((toThreeORPCPP d).toLocalTest hwf₂).Passes (Sum.elim w pf) idx) := by
  dsimp only
  have hwf₂ := wellFormed_toThreeORPCPP hwf hr
  let K : ℕ := 2 ^ d.arity * max 1 (d.arity - 2)
  let pf₁ : Fin d.proofLen → Bool := fun k => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩
  have hK_pos : 0 < K := Nat.mul_pos (Nat.two_pow_pos d.arity) (by omega)
  have hlen₂ : (toThreeORPCPP d).checks.length = d.checks.length * K :=
    length_checks_toThreeORPCPP hwf
  have hbound : ∀ (j : Fin d.checks.length) {t : ℕ}, t < K →
      j.val * K + t < (toThreeORPCPP d).checks.length := fun j t ht => by
    rw [hlen₂]
    have hmul : (j.val + 1) * K ≤ d.checks.length * K := Nat.mul_le_mul_right _ j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hex : ∀ j : Fin d.checks.length, ¬(d.toLocalTest hwf).Passes (Sum.elim w pf₁) j →
      ∃ (t : ℕ) (ht : t < K), ¬((toThreeORPCPP d).toLocalTest hwf₂).Passes (Sum.elim w pf)
        ⟨j.val * K + t, hbound j ht⟩ := by
    intro j hj
    rw [passes_toLocalTest_iff] at hj
    obtain ⟨chk, hmem, hfail⟩ := exists_failing_expanded_of_failing hwf hr w pf j hj
    obtain ⟨t, ht_lt, hget⟩ := List.getElem_of_mem hmem
    have htK : t < K := by
      rwa [length_expandCheckToThreeOR, (hwf.2 _ (List.getElem_mem j.isLt)).1,
        (hwf.2 _ (List.getElem_mem j.isLt)).2.2] at ht_lt
    refine ⟨t, htK, ?_⟩
    rw [passes_toLocalTest_iff (toThreeORPCPP d) hwf₂ w pf ⟨j.val * K + t, hbound j htK⟩]
    have hidx := hbound j htK
    have hchk_eq : (toThreeORPCPP d).checks[j.val * K + t]'hidx = chk := by
      rw [← List.getD_eq_getElem _ ⟨[], []⟩ hidx, getD_checks_toThreeORPCPP hwf j htK,
        List.getD_eq_getElem _ _ ht_lt, hget]
    rwa [hchk_eq]
  choose! t htK htf using hex
  refine Finset.card_le_card_of_injOn
    (fun j => ⟨j.val * K + if (d.toLocalTest hwf).Passes (Sum.elim w pf₁) j then 0 else t j,
      hbound j (by
        split_ifs with h
        · exact hK_pos
        · exact htK j h)⟩)
    (fun j hj => by
      have hnot : ¬(d.toLocalTest hwf).Passes (Sum.elim w pf₁) j := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceIte]
      exact htf j hnot)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 : ¬(d.toLocalTest hwf).Passes (Sum.elim w pf₁) j₁ := (Finset.mem_filter.mp hj₁).2
      have h2 : ¬(d.toLocalTest hwf).Passes (Sum.elim w pf₁) j₂ := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val heq
      simp only [h1, h2, ↓reduceIte] at hval
      have hd1 : (j₁.val * K + t j₁) / K = j₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (htK j₁ h1), Nat.add_zero]
      have hd2 : (j₂.val * K + t j₂) / K = j₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (htK j₂ h2), Nat.add_zero]
      exact Fin.ext (by rw [← hd1, hval, hd2]))

private theorem one_sub_acceptProb_le_of_toThreeORPCPP {d : PCPPDesc} (hwf : d.WellFormed)
    (hr : 1 ≤ d.arity) (w : Fin d.numInputs → Bool) (pf : Fin (toThreeORPCPP d).proofLen → Bool) :
    1 - (d.toLocalTest hwf).acceptProb
        (Sum.elim w fun k : Fin d.proofLen => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩) ≤
      (d.arity * 2 ^ d.arity : ℝ) *
        (1 - ((toThreeORPCPP d).toLocalTest (wellFormed_toThreeORPCPP hwf hr)).acceptProb
          (Sum.elim w pf)) := by
  classical
  have hwf₂ := wellFormed_toThreeORPCPP hwf hr
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have : Nonempty (Fin d.checks.length) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin (toThreeORPCPP d).checks.length) :=
    ⟨⟨0, List.length_pos_of_ne_nil hwf₂.1⟩⟩
  let K : ℕ := 2 ^ d.arity * max 1 (d.arity - 2)
  have hK_pos : 0 < K := Nat.mul_pos (Nat.two_pow_pos d.arity) (by omega)
  have hK_le : K ≤ d.arity * 2 ^ d.arity := by
    calc K = max 1 (d.arity - 2) * 2 ^ d.arity := Nat.mul_comm _ _
      _ ≤ d.arity * 2 ^ d.arity := Nat.mul_le_mul_right _ (by omega)
  have hlen₂ : (Fintype.card (Fin (toThreeORPCPP d).checks.length) : ℝ) = d.checks.length * K := by
    rw [Fintype.card_fin, length_checks_toThreeORPCPP hwf, Nat.cast_mul]
  have hcard_r : (#(univ.filter fun j : Fin d.checks.length =>
      ¬(d.toLocalTest hwf).Passes
        (Sum.elim w fun k : Fin d.proofLen => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩)
        j) : ℝ) ≤
      #(univ.filter fun idx : Fin (toThreeORPCPP d).checks.length =>
        ¬((toThreeORPCPP d).toLocalTest hwf₂).Passes (Sum.elim w pf) idx) :=
    Nat.cast_le.mpr (card_failing_le_toThreeORPCPP hwf hr w pf)
  rw [LocalTest.one_sub_acceptProb, LocalTest.one_sub_acceptProb, Fintype.card_fin, hlen₂]
  have hm_pos : (0 : ℝ) < d.checks.length := Nat.cast_pos.mpr h0
  have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hKr : (K : ℝ) ≤ d.arity * 2 ^ d.arity := by exact_mod_cast hK_le
  have hdiv : (#(univ.filter fun j : Fin d.checks.length =>
      ¬(d.toLocalTest hwf).Passes
        (Sum.elim w fun k : Fin d.proofLen => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩)
        j) : ℝ) / d.checks.length ≤
      (K : ℝ) * ((#(univ.filter fun idx : Fin (toThreeORPCPP d).checks.length =>
        ¬((toThreeORPCPP d).toLocalTest hwf₂).Passes (Sum.elim w pf) idx) : ℝ) /
        (d.checks.length * K)) := by
    rw [mul_div_assoc', mul_comm (d.checks.length : ℝ) (K : ℝ),
      mul_div_mul_left _ _ hK_rpos.ne']
    exact div_le_div_of_nonneg_right hcard_r hm_pos.le
  exact hdiv.trans (mul_le_mul_of_nonneg_right hKr (by positivity))

/-- Closed-form completeness witness proof for `toThreeORPCPP d` extending `pf₁`. -/
private def witnessProofToThreeOR {d : PCPPDesc} (w : Fin d.numInputs → Bool)
    (pf₁ : Fin d.proofLen → Bool) (k : Fin (toThreeORPCPP d).proofLen) : Bool :=
  if hk : k.val < d.proofLen then
    pf₁ ⟨k.val, hk⟩
  else
    let r := d.arity
    let auxPerCheck := (r - 3) * 2 ^ r
    let off := k.val - d.proofLen
    let j := off / auxPerCheck
    let a := (off % auxPerCheck) / (r - 3)
    let t := off % (r - 3)
    let chk := d.checks.getD j ⟨[], []⟩
    !(decide (∃ i ≤ t + 1, i < chk.queries.length ∧
      evalPos w pf₁ (chk.queries.getD i 0) = !(a.testBit i)))

private theorem evalPos_witnessProof_aux {d : PCPPDesc} (hwf : d.WellFormed)
    (w : Fin d.numInputs → Bool) (pf₁ : Fin d.proofLen → Bool)
    {j a t : ℕ} (hj : j < d.checks.length) (ha : a < 2 ^ d.arity) (ht : t < d.arity - 3) :
    evalPos w (witnessProofToThreeOR w pf₁)
        (d.numInputs + d.proofLen + j * ((d.arity - 3) * 2 ^ d.arity) + a * (d.arity - 3) + t) =
      !(decide (∃ i ≤ t + 1, i < d.checks[j].queries.length ∧
        evalPos w pf₁ (d.checks[j].queries.getD i 0) = !(a.testBit i))) := by
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have hchk0 := hwf.2 d.checks[0] (List.getElem_mem h0)
  have hget0 : d.checks.getD 0 ⟨[], []⟩ = d.checks[0] := List.getD_eq_getElem _ _ h0
  have hlen_pf : (toThreeORPCPP d).proofLen =
      d.proofLen + d.checks.length * ((d.arity - 3) * 2 ^ d.arity) := by
    simp only [toThreeORPCPP, hget0, hchk0.1, hchk0.2.2]
  set s := d.arity - 3
  set B := s * 2 ^ d.arity
  have hs_pos : 0 < s := by omega
  have hB_pos : 0 < B := Nat.mul_pos hs_pos (Nat.two_pow_pos d.arity)
  have ha_lt_B : a * s + t < B := by
    have h1 : (a + 1) * s ≤ 2 ^ d.arity * s := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ d.arity) s] at h1; omega
  have hoff_lt : d.proofLen + (j * B + a * s + t) < (toThreeORPCPP d).proofLen := by
    rw [hlen_pf]
    have h2 : (j + 1) * B ≤ d.checks.length * B := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hp_not_lt : ¬(d.numInputs + d.proofLen + j * B + a * s + t < d.numInputs) := by omega
  have hp_sub : d.numInputs + d.proofLen + j * B + a * s + t - d.numInputs =
      d.proofLen + (j * B + a * s + t) := by omega
  have hnot_pf : ¬(d.proofLen + (j * B + a * s + t) < d.proofLen) := by omega
  have hrem_B : (j * B + a * s + t) % B = a * s + t := by
    rw [Nat.add_assoc, Nat.mul_comm j B, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt_B]
  have hdiv_B : (j * B + a * s + t) / B = j := by
    rw [Nat.add_assoc, Nat.mul_comm j B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt ha_lt_B,
      Nat.add_zero]
  have hdiv_s : (a * s + t) / s = a := by
    rw [Nat.mul_comm a s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hrem_s : (j * B + a * s + t) % s = t := by
    have hB_mul : j * B = s * (j * 2 ^ d.arity) := by simp only [B]; ring
    rw [Nat.add_assoc, hB_mul, Nat.mul_add_mod, Nat.mul_comm a s, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  have hstep : evalPos w (witnessProofToThreeOR w pf₁)
      (d.numInputs + d.proofLen + j * B + a * s + t) =
      witnessProofToThreeOR w pf₁ ⟨d.proofLen + (j * B + a * s + t), hoff_lt⟩ := by
    simp only [evalPos, hp_not_lt, ↓reduceDIte, hp_sub, hoff_lt]
  rw [hstep]
  dsimp only [witnessProofToThreeOR]
  simp only [hnot_pf, ↓reduceDIte, Nat.add_sub_cancel_left]
  change (!(decide (∃ i ≤ (j * B + a * s + t) % s + 1,
    i < (d.checks.getD ((j * B + a * s + t) / B) ⟨[], []⟩).queries.length ∧
      evalPos w pf₁ ((d.checks.getD ((j * B + a * s + t) / B) ⟨[], []⟩).queries.getD i 0) =
        !((((j * B + a * s + t) % B) / s).testBit i)))) = _
  rw [hdiv_B, hrem_B, hdiv_s, hrem_s, List.getD_eq_getElem _ _ hj]

private theorem exists_diff_bit_of_passes_false {d : PCPPDesc} (hwf : d.WellFormed)
    {w : Fin d.numInputs → Bool} {pf₁ : Fin d.proofLen → Bool} {j a : ℕ}
    (hj : j < d.checks.length) (ha : a < 2 ^ d.arity)
    (hpass : d.checks[j].passesOn (evalPos w pf₁))
    (hout : d.checks[j].truthTable[a]'(by rw [(hwf.2 _ (List.getElem_mem hj)).2.2]; exact ha) =
      false) :
    ∃ i < d.checks[j].queries.length,
      evalPos w pf₁ (d.checks[j].queries.getD i 0) = !(a.testBit i) := by
  have hc_wf := hwf.2 d.checks[j] (List.getElem_mem hj)
  let aVec : Fin d.checks[j].queries.length → Bool :=
    fun i => evalPos w pf₁ (d.checks[j].queries.getD i.val 0)
  have ha_ne : a ≠ (BitString.equivFin _ aVec).val := by
    intro heq
    rw [PCPPCheck.passesOn] at hpass
    change d.checks[j].truthTable.getD (BitString.equivFin _ aVec).val false = true at hpass
    rw [← heq, List.getD_eq_getElem _ false (by rw [hc_wf.2.2]; exact ha), hout] at hpass
    exact Bool.false_ne_true hpass
  by_contra! hsame
  apply ha_ne
  have ha_q : a < 2 ^ d.checks[j].queries.length := by rw [hc_wf.1]; exact ha
  have hfin : (⟨a, ha_q⟩ : Fin (2 ^ d.checks[j].queries.length)) = BitString.equivFin _ aVec := by
    apply (BitString.equivFin d.checks[j].queries.length).symm.injective
    funext i
    rw [BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
    have h1 := hsame i.val i.isLt
    change aVec i ≠ !(a.testBit i.val) at h1
    cases h2 : a.testBit i.val <;> cases h3 : aVec i <;> simp_all
  exact congrArg Fin.val hfin

private theorem passesOn_mem_expandCheckToThreeOR {d : PCPPDesc} (hwf : d.WellFormed)
    {w : Fin d.numInputs → Bool} {pf₁ : Fin d.proofLen → Bool}
    {j : ℕ} (hj_lt : j < d.checks.length)
    (hpass : d.checks[j].passesOn (evalPos w pf₁))
    {c : PCPPCheck}
    (hmem : c ∈ expandCheckToThreeOR
      (d.numInputs + d.proofLen + j * ((d.arity - 3) * 2 ^ d.arity)) d.checks[j]) :
    c.passesOn (evalPos w (witnessProofToThreeOR w pf₁)) := by
  have hc_wf := hwf.2 d.checks[j] (List.getElem_mem hj_lt)
  unfold expandCheckToThreeOR at hmem
  obtain ⟨⟨out, a⟩, hoa, hmem'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨ha_lt, hout_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hoa)
  have ha_pow : a < 2 ^ d.arity := hc_wf.2.2 ▸ ha_lt
  split_ifs at hmem' with hout
  · rw [(List.mem_replicate.mp hmem').2]
    exact passesOn_tautThreeORCheck _ _
  · have hout_f : d.checks[j].truthTable[a] = false := hout_eq.trans (Bool.eq_false_iff.mpr hout)
    have hdiff := exists_diff_bit_of_passes_false hwf hj_lt ha_pow hpass hout_f
    have hagree : ∀ p < d.numInputs + d.proofLen,
        evalPos w (witnessProofToThreeOR w pf₁) p = evalPos w pf₁ p := fun p hp =>
      evalPos_extend_of_lt w pf₁ (witnessProofToThreeOR w pf₁)
        (fun k => by simp only [witnessProofToThreeOR, k.isLt, ↓reduceDIte]) hp
    have hlit (i : ℕ) (hi : i < d.checks[j].queries.length) :
        evalPos w (witnessProofToThreeOR w pf₁)
          ((d.checks[j].queries.zipIdx.map fun q => (q.1, !(a.testBit q.2))).getD i (0, false)).1 =
          evalPos w pf₁ (d.checks[j].queries.getD i 0) ∧
        ((d.checks[j].queries.zipIdx.map fun q => (q.1, !(a.testBit q.2))).getD i (0, false)).2 =
          !(a.testBit i) := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_zipIdx]
      simp only [Nat.zero_add]
      exact ⟨by rw [hagree _ (hc_wf.2.1 _ (List.getElem_mem hi)), ← List.getD_eq_getElem _ 0 hi],
        trivial⟩
    refine forall_splitClauseChecks_of_witness ?_ ?_ c hmem'
    · obtain ⟨i, hi_lt, hi_eq⟩ := hdiff
      refine ⟨i, by simp [hi_lt], ?_⟩
      rw [(hlit i hi_lt).1, (hlit i hi_lt).2]
      exact hi_eq
    · intro t ht
      simp only [List.length_map, List.length_zipIdx] at ht
      rw [hc_wf.1] at ht ⊢
      rw [evalPos_witnessProof_aux hwf w pf₁ hj_lt ha_pow ht]
      congr 2
      refine propext ⟨fun ⟨i, hi1, hi2, hi3⟩ => ⟨i, hi1, by simp [hi2], ?_⟩,
        fun ⟨i, hi1, hi2, hi3⟩ => ⟨i, hi1, by simpa using hi2, ?_⟩⟩
      · rw [(hlit i hi2).1, (hlit i hi2).2]
        exact hi3
      · simp only [List.length_map, List.length_zipIdx] at hi2
        rw [(hlit i hi2).1, (hlit i hi2).2] at hi3
        exact hi3

private theorem acceptProb_toThreeORPCPP_eq_one {d : PCPPDesc} (hwf : d.WellFormed)
    (hr : 1 ≤ d.arity) {w : Fin d.numInputs → Bool} {pf₁ : Fin d.proofLen → Bool}
    (hacc : (d.toLocalTest hwf).acceptProb (Sum.elim w pf₁) = 1) :
    ((toThreeORPCPP d).toLocalTest (wellFormed_toThreeORPCPP hwf hr)).acceptProb
      (Sum.elim w (witnessProofToThreeOR w pf₁)) = 1 := by
  have hwf₂ := wellFormed_toThreeORPCPP hwf hr
  have h0 : 0 < d.checks.length := List.length_pos_of_ne_nil hwf.1
  have hchk0 := hwf.2 d.checks[0] (List.getElem_mem h0)
  have hget0 : d.checks.getD 0 ⟨[], []⟩ = d.checks[0] := List.getD_eq_getElem _ _ h0
  have : Nonempty (Fin d.checks.length) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin (toThreeORPCPP d).checks.length) :=
    ⟨⟨0, List.length_pos_of_ne_nil hwf₂.1⟩⟩
  have hall₁ : ∀ j : Fin d.checks.length, d.checks[j.val].passesOn (evalPos w pf₁) := fun j =>
    (passes_toLocalTest_iff d hwf w pf₁ j).mp
      (((d.toLocalTest hwf).acceptProb_eq_one_iff.mp hacc) j)
  rw [((toThreeORPCPP d).toLocalTest hwf₂).acceptProb_eq_one_iff]
  intro idx
  rw [passes_toLocalTest_iff (toThreeORPCPP d) hwf₂ w (witnessProofToThreeOR w pf₁) idx]
  suffices ∀ c ∈ (toThreeORPCPP d).checks,
      c.passesOn (evalPos w (witnessProofToThreeOR w pf₁)) from
    this _ (List.getElem_mem idx.isLt)
  intro c hmem
  unfold toThreeORPCPP at hmem
  simp only [hget0, hchk0.1, hchk0.2.2] at hmem
  obtain ⟨⟨chk, j⟩, hcj, hmem'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hj_lt, hchk_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hcj)
  dsimp only at hchk_eq
  rw [← hchk_eq] at hmem'
  exact passesOn_mem_expandCheckToThreeOR hwf hj_lt (hall₁ ⟨j, hj_lt⟩) hmem'

/-- **Exercise 7.12 (PCPP-level correctness)** [O'Donnell, §7.5, p. 197][ODonnell2014]: if `d` is
an `r`-query (`1 ≤ r`) PCPP system for `C` with rejection rate `lam > 0`, then `toThreeORPCPP d` is
a 3-query exact-3-OR PCPP system for `C` with rejection rate `lam / (r * 2 ^ r)`. -/
theorem isPCPPFor_toThreeORPCPP {d : PCPPDesc} {C : Set (Fin d.numInputs → Bool)} {lam : ℝ}
    (hr : 1 ≤ d.arity) (hPCPP : d.IsPCPPFor C lam) :
    (toThreeORPCPP d).IsPCPPFor C (lam / (d.arity * 2 ^ d.arity)) := by
  obtain ⟨hwf, h⟩ := hPCPP
  refine ⟨wellFormed_toThreeORPCPP hwf hr, ?_⟩
  have hden : (0 : ℝ) < d.arity * 2 ^ d.arity := by positivity
  refine ⟨div_pos h.lam_pos hden, fun w hw => ?_, fun w pf ε hε0 hε1 hacc => ?_⟩
  · obtain ⟨pf₁, hacc₁⟩ := h.complete w hw
    exact ⟨witnessProofToThreeOR w pf₁, acceptProb_toThreeORPCPP_eq_one hwf hr hacc₁⟩
  · let pf₁ : Fin d.proofLen → Bool := fun k => pf ⟨k.val, by simp only [toThreeORPCPP]; omega⟩
    have hrej := one_sub_acceptProb_le_of_toThreeORPCPP hwf hr w pf
    have hmul : (d.arity * 2 ^ d.arity : ℝ) * (lam / (d.arity * 2 ^ d.arity) * ε) = lam * ε := by
      field_simp
    have hacc₁ : 1 - lam * ε ≤ (d.toLocalTest hwf).acceptProb (Sum.elim w pf₁) := by
      nlinarith
    exact h.sound w pf₁ ε hε0 hε1 hacc₁

/-! ### Polynomial-time computability of `toThreeORPCPP` and `PCPPReduction.toThreeOR` -/

private theorem computableInPolyTime_threeORTable {α : Type} {encIn : α ↪ List Bool}
    {b₀ b₁ b₂ : α → Bool}
    (h0 : ComputableInPolyTime b₀ encIn encBool)
    (h1 : ComputableInPolyTime b₁ encIn encBool)
    (h2 : ComputableInPolyTime b₂ encIn encBool) :
    ComputableInPolyTime (fun x => threeORTable (b₀ x) (b₁ x) (b₂ x)) encIn encBits := by
  have heq : (fun x => threeORTable (b₀ x) (b₁ x) (b₂ x)) =
      fun x =>
        [(false == b₀ x) || (false == b₁ x) || (false == b₂ x),
         (true == b₀ x) || (false == b₁ x) || (false == b₂ x),
         (false == b₀ x) || (true == b₁ x) || (false == b₂ x),
         (true == b₀ x) || (true == b₁ x) || (false == b₂ x),
         (false == b₀ x) || (false == b₁ x) || (true == b₂ x),
         (true == b₀ x) || (false == b₁ x) || (true == b₂ x),
         (false == b₀ x) || (true == b₁ x) || (true == b₂ x),
         (true == b₀ x) || (true == b₁ x) || (true == b₂ x)] := by
    funext x; rfl
  rw [heq]
  exact listToBits.comp (by polytime)

private theorem computableInPolyTime_threeORCheck {α : Type} {encIn : α ↪ List Bool}
    {p₀ p₁ p₂ : α → ℕ} {b₀ b₁ b₂ : α → Bool}
    (hp0 : ComputableInPolyTime p₀ encIn encNat) (hp1 : ComputableInPolyTime p₁ encIn encNat)
    (hp2 : ComputableInPolyTime p₂ encIn encNat) (hb0 : ComputableInPolyTime b₀ encIn encBool)
    (hb1 : ComputableInPolyTime b₁ encIn encBool) (hb2 : ComputableInPolyTime b₂ encIn encBool) :
    ComputableInPolyTime
      (fun x => threeORCheck (p₀ x) (p₁ x) (p₂ x) (b₀ x) (b₁ x) (b₂ x)) encIn encPCPPCheck := by
  have hqs : ComputableInPolyTime (fun x => [p₀ x, p₁ x, p₂ x]) encIn (encList encNat) := by
    polytime
  have htt := computableInPolyTime_threeORTable hb0 hb1 hb2
  exact (of_eq (f := fun p : List ℕ × List Bool => (⟨p.1, p.2⟩ : PCPPCheck))
    (encIn := encProd (encList encNat) encBits) (encOut := encPCPPCheck) fun _ => rfl).comp
    (hqs.prod htt)

private theorem computableInPolyTime_splitClauseStep {α : Type} {encIn : α ↪ List Bool}
    {auxStart : α → ℕ} {lits : α → List (ℕ × Bool)}
    (haux : ComputableInPolyTime auxStart encIn encNat)
    (hlits : ComputableInPolyTime lits encIn (encList (encProd encNat encBool))) :
    ComputableInPolyTime
      (fun p : α × ℕ =>
        let l := lits p.1
        let k := l.length
        let a := auxStart p.1
        let t := p.2
        if t = 0 then
          threeORCheck (l.getD 0 (0, false)).1 (l.getD 1 (0, false)).1 a
            (l.getD 0 (0, false)).2 (l.getD 1 (0, false)).2 true
        else if t + 1 = k - 2 then
          threeORCheck (a + t - 1) (l.getD (k - 2) (0, false)).1 (l.getD (k - 1) (0, false)).1
            false (l.getD (k - 2) (0, false)).2 (l.getD (k - 1) (0, false)).2
        else
          threeORCheck (a + t - 1) (l.getD (t + 1) (0, false)).1 (a + t)
            false (l.getD (t + 1) (0, false)).2 true)
      (encProd encIn encNat) encPCPPCheck := by
  let E := encProd encIn encNat
  have hL : ComputableInPolyTime (fun p : α × ℕ => lits p.1) E
      (encList (encProd encNat encBool)) := hlits.comp (fst _ _)
  have hK : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).length) E encNat :=
    unary_to_binary.comp (length_list' hL)
  have hA : ComputableInPolyTime (fun p : α × ℕ => auxStart p.1) E encNat := haux.comp (fst _ _)
  have hT : ComputableInPolyTime (fun p : α × ℕ => p.2) E encNat := snd _ _
  have hl0 : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).getD 0 (0, false)) E
      (encProd encNat encBool) := by polytime
  have hl1 : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).getD 1 (0, false)) E
      (encProd encNat encBool) := by polytime
  have hlm2 : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).getD ((lits p.1).length - 2)
      (0, false)) E (encProd encNat encBool) := by polytime
  have hlm1 : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).getD ((lits p.1).length - 1)
      (0, false)) E (encProd encNat encBool) := by polytime
  have hlt1 : ComputableInPolyTime (fun p : α × ℕ => (lits p.1).getD (p.2 + 1) (0, false)) E
      (encProd encNat encBool) := by polytime
  have hb1 := computableInPolyTime_threeORCheck ((fst _ _).comp hl0) ((fst _ _).comp hl1) hA
    ((snd _ _).comp hl0) ((snd _ _).comp hl1) (const true)
  have hb2 := computableInPolyTime_threeORCheck
    (by polytime : ComputableInPolyTime (fun p : α × ℕ => auxStart p.1 + p.2 - 1) E encNat)
    ((fst _ _).comp hlm2) ((fst _ _).comp hlm1) (const false)
    ((snd _ _).comp hlm2) ((snd _ _).comp hlm1)
  have hb3 := computableInPolyTime_threeORCheck
    (by polytime : ComputableInPolyTime (fun p : α × ℕ => auxStart p.1 + p.2 - 1) E encNat)
    ((fst _ _).comp hlt1)
    (by polytime : ComputableInPolyTime (fun p : α × ℕ => auxStart p.1 + p.2) E encNat)
    (const false) ((snd _ _).comp hlt1) (const true)
  have hg1 : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = 0)) E encBool := by polytime
  have hg2 : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 + 1 = (lits p.1).length - 2))
      E encBool := by polytime
  simpa only [Function.comp_def, decide_eq_true_eq] using
    ComputableInPolyTime.ite hg1 hb1 (ComputableInPolyTime.ite hg2 hb2 hb3)

private theorem computableInPolyTime_splitClauseChecks {α : Type} {encIn : α ↪ List Bool}
    {auxStart : α → ℕ} {lits : α → List (ℕ × Bool)}
    (haux : ComputableInPolyTime auxStart encIn encNat)
    (hlits : ComputableInPolyTime lits encIn (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun x => splitClauseChecks (auxStart x) (lits x))
      encIn (encList encPCPPCheck) := by
  have hk_u : ComputableInPolyTime (fun x => (lits x).length) encIn encUnary := length_list' hlits
  have hk_b : ComputableInPolyTime (fun x => (lits x).length) encIn encNat :=
    unary_to_binary.comp hk_u
  have hl0 : ComputableInPolyTime (fun x => (lits x).getD 0 (0, false))
      encIn (encProd encNat encBool) := by polytime
  have hl1 : ComputableInPolyTime (fun x => (lits x).getD 1 (0, false))
      encIn (encProd encNat encBool) := by polytime
  have hl2 : ComputableInPolyTime (fun x => (lits x).getD 2 (0, false))
      encIn (encProd encNat encBool) := by polytime
  have hc1 := computableInPolyTime_threeORCheck ((fst _ _).comp hl0) ((fst _ _).comp hl0)
    ((fst _ _).comp hl0) ((snd _ _).comp hl0) ((snd _ _).comp hl0) ((snd _ _).comp hl0)
  have hc2 := computableInPolyTime_threeORCheck ((fst _ _).comp hl0) ((fst _ _).comp hl1)
    ((fst _ _).comp hl1) ((snd _ _).comp hl0) ((snd _ _).comp hl1) ((snd _ _).comp hl1)
  have hc3 := computableInPolyTime_threeORCheck ((fst _ _).comp hl0) ((fst _ _).comp hl1)
    ((fst _ _).comp hl2) ((snd _ _).comp hl0) ((snd _ _).comp hl1) ((snd _ _).comp hl2)
  have hrange : ComputableInPolyTime (fun x => List.range ((lits x).length - 2))
      encIn (encList encNat) := range_binary' (by polytime)
  let stepFn : α → ℕ → PCPPCheck := fun x t =>
    let l := lits x
    let k := l.length
    let a := auxStart x
    if t = 0 then
      threeORCheck (l.getD 0 (0, false)).1 (l.getD 1 (0, false)).1 a
        (l.getD 0 (0, false)).2 (l.getD 1 (0, false)).2 true
    else if t + 1 = k - 2 then
      threeORCheck (a + t - 1) (l.getD (k - 2) (0, false)).1 (l.getD (k - 1) (0, false)).1
        false (l.getD (k - 2) (0, false)).2 (l.getD (k - 1) (0, false)).2
    else
      threeORCheck (a + t - 1) (l.getD (t + 1) (0, false)).1 (a + t)
        false (l.getD (t + 1) (0, false)).2 true
  have hmap := mapWithInput (f := stepFn) hrange (computableInPolyTime_splitClauseStep haux hlits)
  have h1 : ComputableInPolyTime (fun x => decide ((lits x).length ≤ 1)) encIn encBool := by
    polytime
  have h2 : ComputableInPolyTime (fun x => decide ((lits x).length = 2)) encIn encBool := by
    polytime
  have h3 : ComputableInPolyTime (fun x => decide ((lits x).length = 3)) encIn encBool := by
    polytime
  simpa only [splitClauseChecks, stepFn, decide_eq_true_eq] using
    ComputableInPolyTime.ite h1 (by polytime)
      (ComputableInPolyTime.ite h2 (by polytime)
        (ComputableInPolyTime.ite h3 (by polytime) hmap))

private theorem computableInPolyTime_expandCheckStep {α : Type} {encIn : α ↪ List Bool}
    {auxBase : α → ℕ} {chk : α → PCPPCheck}
    (haux : ComputableInPolyTime auxBase encIn encNat)
    (hqs : ComputableInPolyTime (fun x => (chk x).queries) encIn (encList encNat)) :
    ComputableInPolyTime
      (fun p : α × (Bool × ℕ) =>
        if p.2.1 then
          List.replicate (max 1 ((chk p.1).queries.length - 2))
            (tautThreeORCheck ((chk p.1).queries.getD 0 0))
        else
          splitClauseChecks (auxBase p.1 + p.2.2 * ((chk p.1).queries.length - 3))
            ((chk p.1).queries.zipIdx.map fun q => (q.1, !(p.2.2.testBit q.2))))
      (encProd encIn (encProd encBool encNat)) (encList encPCPPCheck) := by
  let E := encProd encIn (encProd encBool encNat)
  have hqs' : ComputableInPolyTime (fun p : α × (Bool × ℕ) => (chk p.1).queries)
      E (encList encNat) := hqs.comp (fst _ _)
  have hru : ComputableInPolyTime (fun p : α × (Bool × ℕ) => (chk p.1).queries.length)
      E encUnary := length_list' hqs'
  have hrb : ComputableInPolyTime (fun p : α × (Bool × ℕ) => (chk p.1).queries.length)
      E encNat := unary_to_binary.comp hru
  have hk : ComputableInPolyTime (fun p : α × (Bool × ℕ) => max 1 ((chk p.1).queries.length - 2))
      E encUnary := by polytime
  have hp0 : ComputableInPolyTime (fun p : α × (Bool × ℕ) => (chk p.1).queries.getD 0 0)
      E encNat := by polytime
  have htaut : ComputableInPolyTime
      (fun p : α × (Bool × ℕ) => tautThreeORCheck ((chk p.1).queries.getD 0 0)) E encPCPPCheck :=
    computableInPolyTime_threeORCheck hp0 hp0 hp0 (const true) (const false) (const true)
  have hrep := ComputableInPolyTime.replicate hk htaut
  have hqzip : ComputableInPolyTime (fun p : α × (Bool × ℕ) => (chk p.1).queries.zipIdx)
      E (encList (encProd encNat encNat)) := by
    simpa only [Function.comp_def, Prod.mk.eta, List.map_id'] using
      (ComputableInPolyTime.map ((fst encNat encUnary).prod
        (unary_to_binary.comp (snd encNat encUnary)))).comp ((zipIdx encNat).comp hqs')
  have hlits : ComputableInPolyTime
      (fun p : α × (Bool × ℕ) =>
        (chk p.1).queries.zipIdx.map fun q => (q.1, !(p.2.2.testBit q.2)))
      E (encList (encProd encNat encBool)) :=
    mapWithInput (f := fun p q => (q.1, !(p.2.2.testBit q.2))) hqzip
      (by
        simpa only [Function.comp_def] using
          (((fst _ _).comp (snd _ _)).prod
            (bool_not.comp (binary_testBit_binary
              ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp (snd _ _))))))
  have haux' : ComputableInPolyTime
      (fun p : α × (Bool × ℕ) => auxBase p.1 + p.2.2 * ((chk p.1).queries.length - 3))
      E encNat := by
    have hA : ComputableInPolyTime (fun p : α × (Bool × ℕ) => auxBase p.1) E encNat :=
      haux.comp (fst encIn (encProd encBool encNat))
    have hIdx : ComputableInPolyTime (fun p : α × (Bool × ℕ) => p.2.2) E encNat :=
      (snd _ _).comp (snd _ _)
    polytime
  simpa only [Function.comp_def] using
    ComputableInPolyTime.ite ((fst _ _).comp (snd _ _)) hrep
      (computableInPolyTime_splitClauseChecks haux' hlits)

private theorem computableInPolyTime_expandCheckToThreeOR {α : Type} {encIn : α ↪ List Bool}
    {auxBase : α → ℕ} {chk : α → PCPPCheck}
    (haux : ComputableInPolyTime auxBase encIn encNat)
    (hchk : ComputableInPolyTime chk encIn encPCPPCheck) :
    ComputableInPolyTime (fun x => expandCheckToThreeOR (auxBase x) (chk x))
      encIn (encList encPCPPCheck) := by
  have hunpack : ComputableInPolyTime (fun x => ((chk x).queries, (chk x).truthTable))
      encIn (encProd (encList encNat) encBits) :=
    (of_eq (f := fun c : PCPPCheck => (c.queries, c.truthTable))
      (encIn := encPCPPCheck) (encOut := encProd (encList encNat) encBits) fun _ => rfl).comp hchk
  have hqs := (fst (encList encNat) encBits).comp hunpack
  have httList := bitsToList.comp ((snd (encList encNat) encBits).comp hunpack)
  have hzip : ComputableInPolyTime (fun x => (chk x).truthTable.zipIdx)
      encIn (encList (encProd encBool encNat)) := by
    simpa only [Function.comp_def, Prod.mk.eta, List.map_id'] using
      (ComputableInPolyTime.map ((fst encBool encUnary).prod
        (unary_to_binary.comp (snd encBool encUnary)))).comp ((zipIdx encBool).comp httList)
  let stepFn : α → Bool × ℕ → List PCPPCheck := fun x entry =>
    if entry.1 then
      List.replicate (max 1 ((chk x).queries.length - 2))
        (tautThreeORCheck ((chk x).queries.getD 0 0))
    else
      splitClauseChecks (auxBase x + entry.2 * ((chk x).queries.length - 3))
        ((chk x).queries.zipIdx.map fun q => (q.1, !(entry.2.testBit q.2)))
  simpa only [expandCheckToThreeOR, stepFn, List.flatMap_def, Function.comp_def] using
    (ComputableInPolyTime.flatten encPCPPCheck).comp
      (mapWithInput (f := stepFn) hzip (computableInPolyTime_expandCheckStep haux hqs))

private theorem computableInPolyTime_auxPerCheck :
    ComputableInPolyTime
      (fun d : PCPPDesc =>
        ((d.checks.getD 0 ⟨[], []⟩).queries.length - 3) *
          (d.checks.getD 0 ⟨[], []⟩).truthTable.length)
      encPCPPDesc encNat := by
  have hunpack : ComputableInPolyTime
      (fun d : PCPPDesc => ((d.numInputs, d.proofLen), (d.arity, d.checks)))
      encPCPPDesc (encProd (encProd encNat encNat) (encProd encNat (encList encPCPPCheck))) :=
    of_eq fun _ => rfl
  have hchks : ComputableInPolyTime (fun d : PCPPDesc => d.checks)
      encPCPPDesc (encList encPCPPCheck) := (snd _ _).comp ((snd _ _).comp hunpack)
  have hchk0 : ComputableInPolyTime (fun d : PCPPDesc => d.checks.getD 0 ⟨[], []⟩)
      encPCPPDesc encPCPPCheck := by polytime
  have hchk0_u : ComputableInPolyTime
      (fun d : PCPPDesc => ((d.checks.getD 0 ⟨[], []⟩).queries,
        (d.checks.getD 0 ⟨[], []⟩).truthTable))
      encPCPPDesc (encProd (encList encNat) encBits) :=
    (of_eq (f := fun c : PCPPCheck => (c.queries, c.truthTable))
      (encIn := encPCPPCheck) (encOut := encProd (encList encNat) encBits) fun _ => rfl).comp hchk0
  have hrEff : ComputableInPolyTime (fun d : PCPPDesc => (d.checks.getD 0 ⟨[], []⟩).queries.length)
      encPCPPDesc encNat := unary_to_binary.comp (length_list' ((fst _ _).comp hchk0_u))
  have httLen : ComputableInPolyTime
      (fun d : PCPPDesc => (d.checks.getD 0 ⟨[], []⟩).truthTable.length) encPCPPDesc encNat :=
    unary_to_binary.comp (length_bits_comp ((snd _ _).comp hchk0_u))
  polytime

/-- **Polynomial-time computability of Exercise 7.12**: `toThreeORPCPP` is computable in
polynomial time on a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_toThreeORPCPP :
    ComputableInPolyTime toThreeORPCPP encPCPPDesc encPCPPDesc := by
  have hunpack : ComputableInPolyTime
      (fun d : PCPPDesc => ((d.numInputs, d.proofLen), (d.arity, d.checks)))
      encPCPPDesc (encProd (encProd encNat encNat) (encProd encNat (encList encPCPPCheck))) :=
    of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun d : PCPPDesc => d.numInputs) encPCPPDesc encNat :=
    (fst _ _).comp ((fst _ _).comp hunpack)
  have hℓ : ComputableInPolyTime (fun d : PCPPDesc => d.proofLen) encPCPPDesc encNat :=
    (snd _ _).comp ((fst _ _).comp hunpack)
  have hchks : ComputableInPolyTime (fun d : PCPPDesc => d.checks)
      encPCPPDesc (encList encPCPPCheck) := (snd _ _).comp ((snd _ _).comp hunpack)
  have hauxPer := computableInPolyTime_auxPerCheck
  have hm : ComputableInPolyTime (fun d : PCPPDesc => d.checks.length) encPCPPDesc encNat :=
    unary_to_binary.comp (length_list' hchks)
  have hnewℓ : ComputableInPolyTime
      (fun d : PCPPDesc =>
        d.proofLen + d.checks.length *
          (((d.checks.getD 0 ⟨[], []⟩).queries.length - 3) *
            (d.checks.getD 0 ⟨[], []⟩).truthTable.length)) encPCPPDesc encNat := by polytime
  have hzip : ComputableInPolyTime (fun d : PCPPDesc => d.checks.zipIdx)
      encPCPPDesc (encList (encProd encPCPPCheck encNat)) := by
    simpa only [Function.comp_def, Prod.mk.eta, List.map_id'] using
      (ComputableInPolyTime.map ((fst encPCPPCheck encUnary).prod
        (unary_to_binary.comp (snd encPCPPCheck encUnary)))).comp ((zipIdx encPCPPCheck).comp hchks)
  have hbase : ComputableInPolyTime
      (fun p : PCPPDesc × (PCPPCheck × ℕ) =>
        p.1.numInputs + p.1.proofLen + p.2.2 *
          (((p.1.checks.getD 0 ⟨[], []⟩).queries.length - 3) *
            (p.1.checks.getD 0 ⟨[], []⟩).truthTable.length))
      (encProd encPCPPDesc (encProd encPCPPCheck encNat)) encNat := by
    let E := encProd encPCPPDesc (encProd encPCPPCheck encNat)
    have hn' : ComputableInPolyTime (fun p : PCPPDesc × (PCPPCheck × ℕ) => p.1.numInputs) E
        encNat := hn.comp (fst encPCPPDesc (encProd encPCPPCheck encNat))
    have hℓ' : ComputableInPolyTime (fun p : PCPPDesc × (PCPPCheck × ℕ) => p.1.proofLen) E
        encNat := hℓ.comp (fst encPCPPDesc (encProd encPCPPCheck encNat))
    have haux' := hauxPer.comp (fst encPCPPDesc (encProd encPCPPCheck encNat))
    have hj' : ComputableInPolyTime (fun p : PCPPDesc × (PCPPCheck × ℕ) => p.2.2) E encNat :=
      (snd _ _).comp (snd _ _)
    polytime
  let expFn : PCPPDesc → PCPPCheck × ℕ → List PCPPCheck := fun d entry =>
    expandCheckToThreeOR
      (d.numInputs + d.proofLen + entry.2 *
        (((d.checks.getD 0 ⟨[], []⟩).queries.length - 3) *
          (d.checks.getD 0 ⟨[], []⟩).truthTable.length))
      entry.1
  have hnewChecks : ComputableInPolyTime
      (fun d : PCPPDesc => d.checks.zipIdx.flatMap (expFn d))
      encPCPPDesc (encList encPCPPCheck) := by
    simpa only [List.flatMap_def, Function.comp_def] using
      (ComputableInPolyTime.flatten encPCPPCheck).comp
        (mapWithInput (f := expFn) hzip
          (computableInPolyTime_expandCheckToThreeOR hbase ((fst _ _).comp (snd _ _))))
  change ComputableInPolyTime (fun d => toThreeORPCPP d) encPCPPDesc encPCPPDesc
  simpa only [toThreeORPCPP, expFn, Function.comp_def] using
    (of_eq
      (f := fun p : (ℕ × ℕ) × (ℕ × List PCPPCheck) => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : PCPPDesc))
      (encIn := encProd (encProd encNat encNat) (encProd encNat (encList encPCPPCheck)))
      (encOut := encPCPPDesc) fun _ => rfl).comp
      ((hn.prod hnewℓ).prod ((const 3).prod hnewChecks))

private theorem poly_comp_bound {C₁ D₁ cOut c d dMax B B₂ : ℕ}
    (hB : 1 ≤ B) (hBB₂ : B ≤ B₂) (hd : d ≤ dMax) (hD : D₁ ≤ (D₁ + 1) * (dMax + 1)) :
    C₁ * B ^ D₁ + c * (cOut * (C₁ * B ^ D₁ + 1) + 1) ^ d ≤
      (C₁ + c * (cOut * (C₁ + 1) + 1) ^ (dMax + 1)) * B₂ ^ ((D₁ + 1) * (dMax + 1)) := by
  have hBp : 1 ≤ B ^ D₁ := Nat.one_le_pow _ _ hB
  have hBp2 : B ^ D₁ ≤ B ^ (D₁ + 1) := Nat.pow_le_pow_right hB (Nat.le_succ D₁)
  have hlin : cOut * (C₁ * B ^ D₁ + 1) + 1 ≤ (cOut * (C₁ + 1) + 1) * B ^ (D₁ + 1) := by
    have h1 : C₁ * B ^ D₁ + 1 ≤ (C₁ + 1) * B ^ D₁ := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : cOut * (C₁ * B ^ D₁ + 1) ≤ cOut * ((C₁ + 1) * B ^ D₁) := Nat.mul_le_mul_left _ h1
    have h3 : cOut * ((C₁ + 1) * B ^ D₁) + 1 ≤ (cOut * (C₁ + 1) + 1) * B ^ D₁ := by nlinarith
    exact (Nat.add_le_add_right h2 1).trans (h3.trans (Nat.mul_le_mul_left _ hBp2))
  have hpow : (cOut * (C₁ * B ^ D₁ + 1) + 1) ^ d ≤
      (cOut * (C₁ + 1) + 1) ^ (dMax + 1) * B₂ ^ ((D₁ + 1) * (dMax + 1)) := by
    calc (cOut * (C₁ * B ^ D₁ + 1) + 1) ^ d
        ≤ ((cOut * (C₁ + 1) + 1) * B ^ (D₁ + 1)) ^ d := Nat.pow_le_pow_left hlin d
      _ ≤ ((cOut * (C₁ + 1) + 1) * B ^ (D₁ + 1)) ^ (dMax + 1) :=
          Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hB)) (by omega)
      _ = (cOut * (C₁ + 1) + 1) ^ (dMax + 1) * B ^ ((D₁ + 1) * (dMax + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (cOut * (C₁ + 1) + 1) ^ (dMax + 1) * B₂ ^ ((D₁ + 1) * (dMax + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBB₂ _)
  have hterm1 : C₁ * B ^ D₁ ≤ C₁ * B₂ ^ ((D₁ + 1) * (dMax + 1)) :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hBB₂ D₁).trans
      (Nat.pow_le_pow_right (hB.trans hBB₂) hD))
  have hterm2 := Nat.mul_le_mul_left c hpow
  rw [Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add hterm1 hterm2

/-- **Exercise 7.12 (Full PCPP-reduction transformation)** [O'Donnell, §7.5, p. 197][ODonnell2014]:
given any `r`-query (`1 ≤ r`) PCPP reduction `R` with proof length `ℓ` and rejection rate `lam`,
returns a 3-query PCPP reduction with proof length at most
`ℓ c + r * 2 ^ r * (R.reduce c).checks.length` and rejection rate `lam / (r * 2 ^ r)`, whose
output checks are all logical ORs of exactly three literals (`allThreeOR_toThreeORPCPP`). -/
def PCPPReduction.toThreeOR {r : ℕ} {ℓ : (Σ n, Circuit signature n 1) → ℕ} {lam : ℝ}
    (R : PCPPReduction r ℓ lam) (hr : 1 ≤ r) :
    PCPPReduction 3 (fun c => ℓ c + r * 2 ^ r * (R.reduce c).checks.length)
      (lam / (r * 2 ^ r)) where
  reduce c := toThreeORPCPP (R.reduce c)
  numInputs_eq c := R.numInputs_eq c
  arity_eq _ := rfl
  proofLen_le c := by
    obtain ⟨hwf, _⟩ := R.isPCPP c
    have hle := proofLen_toThreeORPCPP_le hwf
    rw [R.arity_eq c] at hle
    have hℓ := R.proofLen_le c
    omega
  isPCPP c := by
    have h := isPCPPFor_toThreeORPCPP (by rw [R.arity_eq c]; exact hr) (R.isPCPP c)
    rw [R.arity_eq c] at h
    exact h
  computable := by
    obtain ⟨C₁, D₁, hR⟩ := R.computable
    obtain ⟨T₂, S₂, hT₂, hS₂, hM₂⟩ := computableInPolyTime_toThreeORPCPP.exists_computableInO
    obtain ⟨c₂, d₂, hc₂⟩ := hT₂.exists_le
    obtain ⟨c₂', d₂', hc₂'⟩ := hS₂.exists_le
    obtain ⟨cOut, hcOut⟩ := hR.length_le
    set dMax := max d₂ d₂'
    set cMax := max c₂ c₂'
    set D := (D₁ + 1) * (dMax + 1)
    set C := C₁ + cMax * (cOut * (C₁ + 1) + 1) ^ (dMax + 1)
    have hD : D₁ ≤ D := by
      have : D₁ + 1 ≤ (D₁ + 1) * (dMax + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos dMax)
      omega
    refine ⟨C, D, (hM₂.comp hR).mono_le (fun c => ?_) (fun c => ?_)⟩
    · have h2 : T₂ (R.reduce c) ≤
          cMax * (cOut * (C₁ * ((encCircuit 1 c).length + ℓ c + 1) ^ D₁ + 1) + 1) ^ d₂ :=
        (hc₂ _).trans (Nat.mul_le_mul (le_max_left c₂ c₂')
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hcOut c) 1) d₂))
      exact (Nat.add_le_add_left h2 _).trans
        (poly_comp_bound (by omega) (by omega) (le_max_left d₂ d₂') hD)
    · have h2 : S₂ (R.reduce c) ≤
          cMax * (cOut * (C₁ * ((encCircuit 1 c).length + ℓ c + 1) ^ D₁ + 1) + 1) ^ d₂' :=
        (hc₂' _).trans (Nat.mul_le_mul (le_max_right c₂ c₂')
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hcOut c) 1) d₂'))
      exact (Nat.add_le_add_left h2 _).trans
        (poly_comp_bound (by omega) (by omega) (le_max_right d₂ d₂') hD)

/-- The underlying reduction of `R.toThreeOR hr` applies `toThreeORPCPP` to `R.reduce c`. -/
@[simp]
theorem PCPPReduction.toThreeOR_reduce {r : ℕ} {ℓ : (Σ n, Circuit signature n 1) → ℕ}
    {lam : ℝ} (R : PCPPReduction r ℓ lam) (hr : 1 ≤ r) (c : Σ n, Circuit signature n 1) :
    (R.toThreeOR hr).reduce c = toThreeORPCPP (R.reduce c) := by
  simp only [PCPPReduction.toThreeOR]

/-- Every check produced by `R.toThreeOR hr` on any circuit `c` is a 3-literal logical OR. -/
theorem PCPPReduction.toThreeOR_allThreeOR {r : ℕ} {ℓ : (Σ n, Circuit signature n 1) → ℕ}
    {lam : ℝ} (R : PCPPReduction r ℓ lam) (hr : 1 ≤ r) (c : Σ n, Circuit signature n 1) :
    ((R.toThreeOR hr).reduce c).AllThreeOR :=
  allThreeOR_toThreeORPCPP (R.reduce c)

end Cslib.PCP
