/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution over Linear Equations (`Res(lin_R)` & `Res(⊕)`), Tseitin Upper Bounds, and
Part–Tzameret Exponential DAG Subset-Sum Lower Bounds (`CP ≰ Res(lin_ℚ)`)

This module formalizes the canonical propositional proof system **Resolution over linear equations**
`Res(lin_R)` over an arbitrary commutative ring `R` (introduced by
[Raz and Tzameret][RazTzameret2008], specialized over `𝔽₂` as `Res(⊕)` by
[Itsykson and Sokolov][ItsyksonSokolov2020]), together with a binary proof-size formalization of
the exponential DAG-like `Res(lin_ℚ)` Subset-Sum lower bound of
[Part and Tzameret][PartTzameret2020]:

1. **Canonical `Res(lin_R)` and `Res(⊕)` (`Cslib.Logic.PL.ResLin`):**
   - `LinEq V R` encodes a linear equation `const + ∑ v, coeff v * x_v = 0` over `[CommRing R]`.
   - `LinClause V R := Finset (LinEq V R)` is a finite disjunction of linear equations with exact
     set contraction (`C ∪ {L} ∪ {L} = C ∪ {L}`) built in.
   - `ResLin.IsProof Γ ls` is the full contraction-enabled DAG-like refutation system with input
     hypotheses (`hyp`), Boolean axioms `x_v = 0 ∨ x_v - 1 = 0` (`boolAx`), trivial equation
     `0 = 0` (`tautZero`), arbitrary `R`-linear combinations (`linComb`), nonzero-constant
     simplification (`simplify`), syntactic weakening (`weaken`, `C ⊆ D`), and non-zero-divisor
     scalar contraction (`scaleContract`).
   - Proves soundness over every `[CommRing R]` (`IsProof.holds`, `RefutableInSize.not_satisfiable`)
     and linear-line simulation of canonical Resolution (`ResLin.toResLin_of_resolution`).
2. **Polynomial-size `Res(⊕)` (`R = ZMod 2`) refutations of Tseitin formulas and separations from
   Resolution and `AC⁰`-Frege:**
   - Every odd-charge multigraph `ends : E → Sym2 V` with max incidence degree `Δ` admits a
     `Res(⊕)` refutation of `CNF.tseitinFormula ends χ` in at most
     `|V| * (7 * 2 ^ Δ + 2) + 2` lines (`ResLin.refutableInSize_resXor_tseitin`). Because
     `ResLin.IsProof` uses syntactic weakening rather than the semantic weakening of
     [ItsyksonSokolov2020], upper bounds hold *a fortiori* in the semantic-weakening system.
   - Instantiating on `grid3TseitinCNF n` (`3-CNF`, max degree `≤ 3`) and constant-degree expanders
     (`RotationMap.expander`) yields unconditional exponential separations of `Res(⊕)` over both
     canonical Resolution (`ResLin.not_exists_polynomiallyBounded_resolution_simulates_resXor`) and
     bounded-depth Hilbert `AC⁰`-Frege
     (`ResLin.not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf`). The `Res(⊕)`
     upper-bound side is charged by line count (`Finset` clauses at unit cost); true-size versions
     follow from the per-line clause-width bounds of the constructed Tseitin refutations.
3. **Part–Tzameret exponential DAG-like `Res(lin_ℚ)` Subset-Sum lower bound on
   `BVP_0(n): 1 + ∑_{i=0}^{n-1} 2^i x_i = 0` ([PartTzameret2020]) and `CP ≰ Res(lin_ℚ)`:**
   - Formalizes the exponential DAG-like `Res(lin_ℚ)` lower bound on `BVP_0(n)` of
     [PartTzameret2020] in standard Cook–Reckhow binary proof size (`proofBitSize ls = Ω(2^(n/2))`)
     via an original mod-`p` / bad-prime-product argument (without consulting theorem-level locators
     in [PartTzameret2020]).
   - Rule mapping: `ResLin.IsProof` has syntactic weakening (`C ⊆ D`) and `Finset` set contraction,
     plus the sound rules `tautZero` (`0 = 0`) and non-zero-divisor `scaleContract`, while
     `proofBitSize` sums `Nat.log 2 |num| + Nat.log 2 den + 2` over every coefficient of every
     equation in every line.
   - For every prime `2 ≤ p ≤ 2^n`, the binary expansion `α_p i := (p - 1).testBit i.val`
     satisfies `1 + ∑ 2^i α_p(i) = p ≡ 0 (mod p)`. Clearing denominators (`clearVec`) and applying
     Cramer `2 × 2` integer minors (`Δ • v = c₁ • u₁ + c₂ • u₂`), every rule of `ResLin.IsProof`
     is sound modulo `p` at `α_p` whenever `p` does not divide the proof's bad-prime product `B`.
   - Hence every prime `p ∈ [2 ^ (n - 1), 2 ^ n)` divides `B`; combining with
     `Nat.two_pow_sub_one_le_three_mul_card_primes`
     (`CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean`) proves
     `2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2` for all `n ≥ 2`
     (`ResLin.two_pow_le_bitSize_sq_bvp`).
   - **Scope note:** This is a standard Cook–Reckhow **bit-size** (`proofBitSize`) exponential
     lower bound for full contraction-enabled DAG-like `Res(lin_ℚ)`; it does not claim a unit-cost
     line-count bound when a single line may carry a `2 ^ n`-bit integer at unit cost `1`.
   - Paired with Cutting Planes' `O(n)`-line, `O(n ^ 3)`-bit refutation of `bvpIneqs n`
     (`ResLin.refutableInBitSize_bvp`), this proves that `Res(lin_ℚ)` does not polynomially
     simulate Cutting Planes in Cook–Reckhow bit-size (`CP ≰ Res(lin_ℚ)`,
     `ResLin.not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp`).

## Main definitions

* `Cslib.Logic.PL.ResLin.LinEq`, `Cslib.Logic.PL.ResLin.LinClause`,
  `Cslib.Logic.PL.ResLin.boolAxiom`: linear equations and `Finset`-contracted linear clauses.
* `Cslib.Logic.PL.ResLin.IsProof`, `Cslib.Logic.PL.ResLin.RefutableInSize`,
  `Cslib.Logic.PL.ResLin.ResXorRefutableInSize`: canonical full contraction-enabled DAG-like
  `Res(lin_R)` and `Res(⊕)` (`R = ZMod 2`).
* `Cslib.Logic.PL.ResLin.bvpEq`, `Cslib.Logic.PL.ResLin.bvpClauses`,
  `Cslib.Logic.PL.ResLin.bvpIneqs`: binary Subset-Sum (`1 + ∑_{i=0}^{n-1} 2^i x_i = 0`).
* `Cslib.Logic.PL.ResLin.ratBitLen`, `Cslib.Logic.PL.ResLin.linEqBitSize`,
  `Cslib.Logic.PL.ResLin.linClauseBitSize`, `Cslib.Logic.PL.ResLin.proofBitSize`: standard
  Cook–Reckhow bit-size measures for `Res(lin_ℚ)` proofs.

## Main results

* `Cslib.Logic.PL.ResLin.IsProof.holds`, `Cslib.Logic.PL.ResLin.RefutableInSize.not_satisfiable`:
  soundness of `Res(lin_R)` over every commutative ring `R`.
* `Cslib.Logic.PL.ResLin.toResLin_of_resolution`: linear-line simulation of Resolution in
  `Res(lin_R)`.
* `Cslib.Logic.PL.ResLin.refutableInSize_resXor_tseitin`,
  `Cslib.Logic.PL.ResLin.refutableInSize_resXor_grid3Tseitin`: polynomial-line `Res(⊕)`
  refutations of odd-charge Tseitin formulas (including 3-CNF `grid3TseitinCNF n`).
* `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_resolution_simulates_resXor`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf`:
  unconditional exponential separations `Resolution ⊊_{exp} Res(⊕)` and `AC⁰-Frege ⊉ Res(⊕)`
  (the latter on 3-CNFs).
* `Cslib.Logic.PL.ResLin.two_pow_le_bitSize_sq_bvp`: binary proof-size formalization of the
  exponential DAG-like `Res(lin_ℚ)` Subset-Sum lower bound on `BVP_0(n)` [PartTzameret2020] for
  all `n ≥ 2`.
* `Cslib.Logic.PL.ResLin.refutableInBitSize_bvp`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp`:
  `O(n ^ 3)`-bit Cutting Planes refutation of `BVP_0(n)` and unconditional non-simulation
  `CP ≰ Res(lin_ℚ)` (`Res(lin_ℚ)` does not polynomially simulate `CuttingPlanes` in bit-size).

## References

* [D. Itsykson, D. Sokolov, *Resolution over linear equations modulo two*][ItsyksonSokolov2020]
* [F. Part, I. Tzameret, *Resolution with counting: Dag-like lower bounds and different
  moduli*][PartTzameret2020]
* [R. Raz, I. Tzameret, *Resolution over linear equations and multilinear
  proofs*][RazTzameret2008]
-/

public section

namespace Cslib.Logic.PL

open Cslib Finset

/-! ### Part 1: Canonical `Res(lin_R)` and `Res(⊕)` -/

namespace ResLin

/-- A linear equation `const + ∑ v, coeff v * x_v = 0` over a ring `R`. -/
@[ext]
structure LinEq (V R : Type*) [Zero R] where
  /-- Finitely supported variable coefficients. -/
  coeff : V →₀ R
  /-- Constant term. -/
  const : R

namespace LinEq

variable {V R : Type*}

instance [Zero R] [DecidableEq V] [DecidableEq R] : DecidableEq (LinEq V R) := fun a b => by
  by_cases h1 : a.coeff = b.coeff
  · by_cases h2 : a.const = b.const
    · exact isTrue (LinEq.ext h1 h2)
    · exact isFalse (fun h => h2 (congrArg LinEq.const h))
  · exact isFalse (fun h => h1 (congrArg LinEq.coeff h))

/-- The zero equation `0 = 0`. -/
@[expose] def zero [Zero R] : LinEq V R := ⟨0, 0⟩

instance [Zero R] : Zero (LinEq V R) := ⟨zero⟩

/-- Addition of two linear equations. -/
@[expose] noncomputable def add [AddZeroClass R] (e₁ e₂ : LinEq V R) : LinEq V R :=
  ⟨e₁.coeff + e₂.coeff, e₁.const + e₂.const⟩

noncomputable instance [AddZeroClass R] : Add (LinEq V R) := ⟨add⟩

/-- Scalar multiplication of a linear equation by `α : R`. -/
@[expose] noncomputable def smul [Semiring R] (α : R) (e : LinEq V R) : LinEq V R :=
  ⟨α • e.coeff, α * e.const⟩

noncomputable instance [Semiring R] : SMul R (LinEq V R) := ⟨smul⟩

@[simp] theorem coeff_zero [Zero R] : (0 : LinEq V R).coeff = 0 := rfl
@[simp] theorem const_zero [Zero R] : (0 : LinEq V R).const = 0 := rfl
@[simp] theorem coeff_add [AddZeroClass R] (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).coeff = e₁.coeff + e₂.coeff := rfl
@[simp] theorem const_add [AddZeroClass R] (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).const = e₁.const + e₂.const := rfl
@[simp] theorem coeff_smul [Semiring R] (α : R) (e : LinEq V R) :
    (α • e).coeff = α • e.coeff := rfl
@[simp] theorem const_smul [Semiring R] (α : R) (e : LinEq V R) :
    (α • e).const = α * e.const := rfl

/-- Evaluation `e.const + ∑ v, e.coeff v * (σ v).toNat` on a Boolean assignment `σ : V → Bool`. -/
@[expose] def eval [Semiring R] (σ : V → Bool) (e : LinEq V R) : R :=
  e.const + e.coeff.sum fun v a => if σ v then a else 0

/-- A linear equation holds under `σ` iff `e.eval σ = 0`. -/
@[expose] def Holds [Semiring R] (σ : V → Bool) (e : LinEq V R) : Prop :=
  e.eval σ = 0

@[simp] theorem eval_zero [Semiring R] (σ : V → Bool) : (0 : LinEq V R).eval σ = 0 := by
  simp [eval]

theorem holds_zero [Semiring R] (σ : V → Bool) : (0 : LinEq V R).Holds σ :=
  eval_zero σ

theorem eval_add [CommRing R] (σ : V → Bool) (e₁ e₂ : LinEq V R) :
    (e₁ + e₂).eval σ = e₁.eval σ + e₂.eval σ := by
  classical
  simp only [eval, coeff_add, const_add]
  have hsum : (e₁.coeff + e₂.coeff).sum (fun v a => if σ v then a else 0) =
      e₁.coeff.sum (fun v a => if σ v then a else 0) +
      e₂.coeff.sum (fun v a => if σ v then a else 0) :=
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)
  rw [hsum]; ring

theorem eval_smul [CommRing R] (σ : V → Bool) (α : R) (e : LinEq V R) :
    (α • e).eval σ = α * e.eval σ := by
  classical
  simp only [eval, coeff_smul, const_smul]
  have hsum : (α • e.coeff).sum (fun v a => if σ v then a else 0) =
      α * e.coeff.sum (fun v a => if σ v then a else 0) := by
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hsum]; ring

/-- Constant equation `c = 0`. -/
@[expose] def ofConst [Zero R] (c : R) : LinEq V R := ⟨0, c⟩

@[simp] theorem eval_ofConst [Semiring R] (σ : V → Bool) (c : R) :
    (ofConst c : LinEq V R).eval σ = c := by
  simp [ofConst, eval]

/-- Propositional literal `(v, pos)` encoded as `x_v - 1 = 0` (`pos = true`) or `x_v = 0`
(`pos = false`). -/
@[expose] noncomputable def lit [Ring R] (v : V) (pos : Bool) : LinEq V R :=
  if pos then ⟨Finsupp.single v 1, -1⟩ else ⟨Finsupp.single v 1, 0⟩

theorem eval_lit [Ring R] (σ : V → Bool) (v : V) (pos : Bool) :
    (lit v pos : LinEq V R).eval σ =
      (if σ v then (1 : R) else 0) - (if pos then 1 else 0) := by
  unfold lit eval
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sub_zero]
    rw [Finsupp.sum_single_index (by simp)]
  · simp only [↓reduceIte]
    rw [Finsupp.sum_single_index (by simp)]
    abel

theorem holds_lit_iff [Ring R] [Nontrivial R] (σ : V → Bool) (v : V) (pos : Bool) :
    (lit v pos : LinEq V R).Holds σ ↔ σ v = pos := by
  unfold Holds
  rw [eval_lit]
  cases hσ : σ v <;> cases pos <;> simp

end LinEq

/-- A `Res(lin_R)` **linear clause**: a finite set (disjunction) of linear equations, with exact
set contraction (`insert e (insert e C) = insert e C`) built in. -/
abbrev LinClause (V R : Type*) [Zero R] := Finset (LinEq V R)

/-- A linear clause holds under `σ : V → Bool` iff at least one of its equations holds. -/
@[expose] def LinClause.Holds {V R : Type*} [Semiring R] (σ : V → Bool) (C : LinClause V R) :
    Prop :=
  ∃ e ∈ C, e.Holds σ

/-- The Boolean axiom clause `{x_v = 0, x_v - 1 = 0}` for variable `v`. -/
@[expose] noncomputable def boolAxiom {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (v : V) : LinClause V R :=
  {LinEq.lit v false, LinEq.lit v true}

theorem holds_boolAxiom {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (σ : V → Bool) (v : V) : (boolAxiom v : LinClause V R).Holds σ := by
  cases hv : σ v
  · exact ⟨LinEq.lit v false, by simp [boolAxiom], by simp [LinEq.Holds, LinEq.eval_lit, hv]⟩
  · exact ⟨LinEq.lit v true, by simp [boolAxiom], by simp [LinEq.Holds, LinEq.eval_lit, hv]⟩

/-- Translate a propositional `Clause V` into a `Res(lin_R)` linear clause. -/
@[expose] noncomputable def clauseToLinClause {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (c : Clause V) : LinClause V R :=
  (c.map fun l => LinEq.lit l.1 l.2).toFinset

theorem holds_clauseToLinClause_iff {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    [Nontrivial R] (σ : V → Bool) (c : Clause V) :
    (clauseToLinClause c : LinClause V R).Holds σ ↔ c.eval σ = true := by
  simp only [LinClause.Holds, clauseToLinClause, List.mem_toFinset, List.mem_map,
    Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨_, ⟨⟨v, b⟩, hl, rfl⟩, he⟩
    exact ⟨(v, b), hl, (LinEq.holds_lit_iff σ v b).mp he⟩
  · rintro ⟨⟨v, b⟩, hl, he⟩
    exact ⟨LinEq.lit v b, ⟨(v, b), hl, rfl⟩, (LinEq.holds_lit_iff σ v b).mpr he⟩

/-- Translate a `CNF V` into its set of `Res(lin_R)` linear clauses. -/
@[expose] def cnfToLinClauses {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    (φ : CNF V) : Set (LinClause V R) :=
  {C | ∃ c ∈ φ, C = clauseToLinClause c}

/-- **Canonical full contraction-enabled DAG-like `Res(lin_R)` proof system**
[RazTzameret2008; ItsyksonSokolov2020; PartTzameret2020]: listed from last line to first.
Exact set contraction is built into `Finset` union, alongside scalar contraction (`scaleContract`),
arbitrary `R`-linear combination (`linComb`), nonzero-constant simplification (`simplify`),
weakening (`weaken`), trivial axiom `0 = 0` (`tautZero`), and Boolean axioms (`boolAx`). -/
inductive IsProof {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    (Γ : Set (LinClause V R)) : List (LinClause V R) → Prop
  /-- Empty derivation. -/
  | nil : IsProof Γ []
  /-- Input clause hypothesis from `Γ`. -/
  | hyp {ls : List (LinClause V R)} {C : LinClause V R} :
      IsProof Γ ls → C ∈ Γ → IsProof Γ (C :: ls)
  /-- Boolean axiom `{x_v = 0, x_v - 1 = 0}`. -/
  | boolAx {ls : List (LinClause V R)} (v : V) :
      IsProof Γ ls → IsProof Γ (boolAxiom v :: ls)
  /-- Trivial tautology `{0 = 0}`. -/
  | tautZero {ls : List (LinClause V R)} :
      IsProof Γ ls → IsProof Γ ({(0 : LinEq V R)} :: ls)
  /-- Linear combination (Resolution): from `C₁ ∪ {e₁}` and `C₂ ∪ {e₂}`, infer
  `C₁ ∪ C₂ ∪ {α • e₁ + β • e₂}`. -/
  | linComb {ls : List (LinClause V R)} (α β : R) {C₁ C₂ : LinClause V R}
      {e₁ e₂ : LinEq V R} :
      IsProof Γ ls → insert e₁ C₁ ∈ ls → insert e₂ C₂ ∈ ls →
      IsProof Γ (insert (α • e₁ + β • e₂) (C₁ ∪ C₂) :: ls)
  /-- Simplification: drop an unsatisfiable nonzero constant equation `c = 0` (`c ≠ 0`). -/
  | simplify {ls : List (LinClause V R)} {C : LinClause V R} {c : R} (hc : c ≠ 0) :
      IsProof Γ ls → insert (LinEq.ofConst c) C ∈ ls → IsProof Γ (C :: ls)
  /-- Weakening: add arbitrary linear equations (`C ⊆ D`). -/
  | weaken {ls : List (LinClause V R)} {C D : LinClause V R} :
      IsProof Γ ls → C ∈ ls → C ⊆ D → IsProof Γ (D :: ls)
  /-- Scalar contraction: from `C ∪ {γ • e}` with `γ` a non-zero-divisor, infer `C ∪ {e}`. -/
  | scaleContract {ls : List (LinClause V R)} {C : LinClause V R} {e : LinEq V R}
      {γ : R} (hγ : ∀ x : R, γ * x = 0 → x = 0) :
      IsProof Γ ls → insert (γ • e) C ∈ ls → IsProof Γ (insert e C :: ls)

/-- `Γ` is refutable in `Res(lin_R)` in at most `s` lines. -/
@[expose] def RefutableInSize {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    (Γ : Set (LinClause V R)) (s : ℕ) : Prop :=
  ∃ ls : List (LinClause V R), IsProof Γ ls ∧ (∅ : LinClause V R) ∈ ls ∧ ls.length ≤ s

/-- `Res(⊕)`: canonical specialization of `Res(lin_R)` to `R = ZMod 2` (after
[ItsyksonSokolov2020], using syntactic weakening `C ⊆ D` rather than semantic weakening, so upper
bounds hold *a fortiori* in the semantic-weakening system). -/
abbrev ResXorRefutableInSize {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  RefutableInSize (R := ZMod 2) (cnfToLinClauses φ) s

/-- **Soundness of `Res(lin_R)`**: over every commutative ring `R`, any Boolean assignment
satisfying all hypotheses in `Γ` satisfies every line of a `Res(lin_R)` derivation. -/
theorem IsProof.holds {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    {Γ : Set (LinClause V R)} {ls : List (LinClause V R)} (h : IsProof Γ ls)
    {σ : V → Bool} (hσ : ∀ C ∈ Γ, C.Holds σ) : ∀ C ∈ ls, C.Holds σ := by
  induction h with
  | nil => intro _ hm; cases hm
  | hyp _ hC ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact hσ _ hC
    · exact ih D hD'
  | boolAx v _ ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact holds_boolAxiom σ v
    · exact ih D hD'
  | tautZero _ ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ⟨0, Finset.mem_singleton_self 0, LinEq.holds_zero σ⟩
    · exact ih D hD'
  | @linComb ls₀ α β C₁ C₂ e₁ e₂ _ h1 h2 ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · obtain ⟨a₁, ha₁, hha₁⟩ := ih _ h1
      obtain ⟨a₂, ha₂, hha₂⟩ := ih _ h2
      rcases Finset.mem_insert.mp ha₁ with rfl | hC₁
      · rcases Finset.mem_insert.mp ha₂ with rfl | hC₂
        · refine ⟨α • a₁ + β • a₂, Finset.mem_insert_self _ _, ?_⟩
          simp only [LinEq.Holds, LinEq.eval_add, LinEq.eval_smul]
          rw [hha₁, hha₂]; ring
        · exact ⟨a₂, Finset.mem_insert_of_mem (Finset.mem_union_right C₁ hC₂), hha₂⟩
      · exact ⟨a₁, Finset.mem_insert_of_mem (Finset.mem_union_left C₂ hC₁), hha₁⟩
    · exact ih D hD'
  | @simplify ls₀ C c hc _ hmem ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · obtain ⟨a, ha, hha⟩ := ih _ hmem
      rcases Finset.mem_insert.mp ha with rfl | hC
      · exact absurd (by simpa [LinEq.Holds] using hha) hc
      · exact ⟨a, hC, hha⟩
    · exact ih D hD'
  | @weaken ls₀ C D' _ hmem hsub ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · obtain ⟨a, ha, hha⟩ := ih _ hmem
      exact ⟨a, hsub ha, hha⟩
    · exact ih D hD'
  | @scaleContract ls₀ C e γ hγ _ hmem ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · obtain ⟨a, ha, hha⟩ := ih _ hmem
      rcases Finset.mem_insert.mp ha with rfl | hC
      · refine ⟨e, Finset.mem_insert_self _ _, ?_⟩
        exact hγ (e.eval σ) (by simpa [LinEq.Holds, LinEq.eval_smul] using hha)
      · exact ⟨a, Finset.mem_insert_of_mem hC, hha⟩
    · exact ih D hD'

theorem RefutableInSize.not_satisfiable {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    [Nontrivial R] {φ : CNF V} {s : ℕ} (h : RefutableInSize (R := R) (cnfToLinClauses φ) s) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hls, hbot, -⟩ := h
  have hΓ : ∀ C ∈ (cnfToLinClauses φ : Set (LinClause V R)), C.Holds σ := by
    rintro _ ⟨c, hc, rfl⟩
    rw [CNF.eval_eq_true_iff] at hσ
    exact (holds_clauseToLinClause_iff σ c).mpr (hσ c hc)
  obtain ⟨e, he, -⟩ := hls.holds hΓ ∅ hbot
  exact absurd he (Finset.notMem_empty e)

private theorem IsProof.append {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    {Γ : Set (LinClause V R)} {ls₁ ls₂ : List (LinClause V R)}
    (h1 : IsProof Γ ls₁) (h2 : IsProof Γ ls₂) : IsProof Γ (ls₁ ++ ls₂) := by
  induction h1 with
  | nil => exact h2
  | hyp _ hC ih => exact ih.hyp hC
  | boolAx v _ ih => exact ih.boolAx v
  | tautZero _ ih => exact ih.tautZero
  | linComb α β _ h1' h2' ih =>
    exact ih.linComb α β (List.mem_append_left _ h1') (List.mem_append_left _ h2')
  | simplify hc _ hmem ih => exact ih.simplify hc (List.mem_append_left _ hmem)
  | weaken _ hmem hsub ih => exact ih.weaken (List.mem_append_left _ hmem) hsub
  | scaleContract hγ _ hmem ih => exact ih.scaleContract hγ (List.mem_append_left _ hmem)

/-- **Resolution simulation in `Res(lin_R)`** [RazTzameret2008]: every `s`-line Resolution
refutation of `φ` compiles into a `2 * s`-line `Res(lin_R)` refutation over any nontrivial
commutative ring `R`. -/
theorem toResLin_of_resolution {V R : Type*} [DecidableEq V] [CommRing R] [DecidableEq R]
    [Nontrivial R] {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    RefutableInSize (R := R) (cnfToLinClauses φ) (2 * s) := by
  obtain ⟨ls, hls, hbot, hlen⟩ := h
  have hsim : ∀ ls : List (Clause V), CNF.IsProof φ ls →
      ∃ ls' : List (LinClause V R),
        IsProof (cnfToLinClauses φ) ls' ∧
        (∀ c ∈ ls, clauseToLinClause (R := R) c ∈ ls') ∧ ls'.length ≤ 2 * ls.length := by
    intro ls hls
    induction hls with
    | nil => exact ⟨[], .nil, fun _ h => by { cases h }, le_rfl⟩
    | mem _ hc ih =>
      obtain ⟨ls', hls', hmem, hlen'⟩ := ih
      refine ⟨clauseToLinClause _ :: ls', hls'.hyp ⟨_, hc, rfl⟩, fun c hc' => ?_, ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem c hm)
      · simp only [List.length_cons]; omega
    | @resolvent ls₀ c₁ c₂ v _ hc₁ hc₂ hv₁ hv₂ ih =>
      obtain ⟨ls', hls', hmem, hlen'⟩ := ih
      let C₁ := (clauseToLinClause (R := R) c₁).erase (LinEq.lit v true)
      let C₂ := (clauseToLinClause (R := R) c₂).erase (LinEq.lit v false)
      have hv1 : LinEq.lit v true ∈ (clauseToLinClause (R := R) c₁) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, true), hv₁, rfl⟩)
      have hv2 : LinEq.lit v false ∈ (clauseToLinClause (R := R) c₂) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, false), hv₂, rfl⟩)
      have h1 : insert (LinEq.lit v true) C₁ ∈ ls' := by
        rw [Finset.insert_erase hv1]; exact hmem c₁ hc₁
      have h2 : insert (LinEq.lit v false) C₂ ∈ ls' := by
        rw [Finset.insert_erase hv2]; exact hmem c₂ hc₂
      have hcomb_eq : (1 : R) • (LinEq.lit v true : LinEq V R) +
          (-1 : R) • (LinEq.lit v false) = LinEq.ofConst (-1) := by
        ext x
        · simp [LinEq.lit, LinEq.ofConst]
        · simp [LinEq.lit, LinEq.ofConst]
      have hStep1 : IsProof (cnfToLinClauses φ)
          (insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') := by
        simpa [hcomb_eq] using hls'.linComb (1 : R) (-1 : R) h1 h2
      have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hStep2 : IsProof (cnfToLinClauses φ)
          ((C₁ ∪ C₂) :: insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') :=
        hStep1.simplify hne List.mem_cons_self
      have hsub : C₁ ∪ C₂ = clauseToLinClause (R := R) (c₁.resolvent c₂ v) := by
        ext e
        simp only [C₁, C₂, Finset.mem_union, Finset.mem_erase, clauseToLinClause,
          List.mem_toFinset, List.mem_map, Clause.mem_resolvent]
        constructor
        · rintro (⟨hne', ⟨⟨w, b⟩, hw, rfl⟩⟩ | ⟨hne', ⟨⟨w, b⟩, hw, rfl⟩⟩)
          · refine ⟨(w, b), Or.inl ⟨hw, ?_⟩, rfl⟩
            intro heq; apply hne'
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
          · refine ⟨(w, b), Or.inr ⟨hw, ?_⟩, rfl⟩
            intro heq; apply hne'
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · rintro ⟨⟨w, b⟩, (⟨hw, hne'⟩ | ⟨hw, hne'⟩), rfl⟩
          · left
            refine ⟨fun heq => hne' ?_, ⟨(w, b), hw, rfl⟩⟩
            have hcoeff : (LinEq.lit w b : LinEq V R).coeff = (LinEq.lit v true).coeff :=
              congrArg LinEq.coeff heq
            have hconst : (LinEq.lit w b : LinEq V R).const = (LinEq.lit v true).const :=
              congrArg LinEq.const heq
            have hvw : w = v := by
              have h1 : (Finsupp.single w (1 : R)) w = (Finsupp.single v (1 : R)) w := by
                have := congrFun (congrArg DFunLike.coe hcoeff) w
                cases b <;> simpa [LinEq.lit] using this
              by_contra hne_wv
              simp [Ne.symm hne_wv] at h1
            have hbt : b = true := by
              cases b
              · simp [LinEq.lit] at hconst
              · rfl
            simp [hvw, hbt]
          · right
            refine ⟨fun heq => hne' ?_, ⟨(w, b), hw, rfl⟩⟩
            have hcoeff : (LinEq.lit w b : LinEq V R).coeff = (LinEq.lit v false).coeff :=
              congrArg LinEq.coeff heq
            have hconst : (LinEq.lit w b : LinEq V R).const = (LinEq.lit v false).const :=
              congrArg LinEq.const heq
            have hvw : w = v := by
              have h1 : (Finsupp.single w (1 : R)) w = (Finsupp.single v (1 : R)) w := by
                have := congrFun (congrArg DFunLike.coe hcoeff) w
                cases b <;> simpa [LinEq.lit] using this
              by_contra hne_wv
              simp [Ne.symm hne_wv] at h1
            have hbf : b = false := by
              cases b
              · rfl
              · simp [LinEq.lit] at hconst
            simp [hvw, hbf]
      rw [hsub] at hStep2
      refine ⟨_, hStep2, fun c hc => ?_, by simp only [List.length_cons]; omega⟩
      rcases List.mem_cons.mp hc with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem c hm))
  obtain ⟨ls', hls', hmem, hlen'⟩ := hsim ls hls
  refine ⟨ls', hls', ?_, hlen'.trans (Nat.mul_le_mul_left 2 hlen)⟩
  simpa [clauseToLinClause] using hmem [] hbot

/-! ### Part 2: Polynomial-size `Res(⊕)` refutations of Tseitin formulas -/

section ResXorTseitin

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Linear equation `∑_{e ∈ S} x_e + (if b then 1 else 0) = 0` over `ZMod 2`. -/
private noncomputable def parityLinEq {E : Type*} (S : Finset E) (b : Bool) :
    LinEq E (ZMod 2) :=
  ⟨∑ e ∈ S, Finsupp.single e 1, if b then 1 else 0⟩

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem parityLinEq_insert {E : Type*} [DecidableEq E] {a : E} {S : Finset E} (ha : a ∉ S)
    (b : Bool) :
    (1 : ZMod 2) • LinEq.lit a false + (1 : ZMod 2) • parityLinEq S b =
      parityLinEq (insert a S) b := by
  ext e
  · simp [parityLinEq, LinEq.lit, Finset.sum_insert ha]
  · simp [parityLinEq, LinEq.lit]

private theorem parityLinEq_insert_true {E : Type*} [DecidableEq E] {a : E} {S : Finset E}
    (ha : a ∉ S) (b : Bool) :
    (1 : ZMod 2) • LinEq.lit a true + (1 : ZMod 2) • parityLinEq S (!b) =
      parityLinEq (insert a S) b := by
  ext e
  · simp [parityLinEq, LinEq.lit, Finset.sum_insert ha]
  · cases b
    · change (1 : ZMod 2) * (-1) + (1 : ZMod 2) * 1 = 0; decide
    · change (1 : ZMod 2) * (-1) + (1 : ZMod 2) * 0 = 1; decide

/-- From any context `K` and a `Res(⊕)` derivation where every wrong assignment `τ` on `S`
yields `K ∪ (Clause.exclude S τ).toLinClause ∈ Γ`, derive `insert (parityLinEq S b) K` in at most
`5 * 2 ^ S.card` lines. -/
private theorem resXor_derive_parityOnEq {E : Type*} [DecidableEq E]
    (Γ : Set (LinClause E (ZMod 2))) (S : Finset E) :
    ∀ (b : Bool) (K : LinClause E (ZMod 2)),
      (∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ b →
        K ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ) →
      ∃ ls : List (LinClause E (ZMod 2)),
        IsProof Γ ls ∧ insert (parityLinEq S b) K ∈ ls ∧ ls.length ≤ 7 * 2 ^ S.card - 5 := by
  induction S using Finset.induction_on with
  | empty =>
    intro b K hK
    cases b
    · have hz : parityLinEq (∅ : Finset E) false = 0 := by ext <;> simp [parityLinEq]
      refine ⟨[insert (0 : LinEq E (ZMod 2)) K, {(0 : LinEq E (ZMod 2))}],
        (IsProof.nil.tautZero).weaken List.mem_cons_self
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)),
        by rw [hz]; exact List.mem_cons_self, by simp⟩
    · have hmem : K ∈ Γ := by
        have h1 := hK ∅ (Finset.empty_subset _) (by simp [parityOn])
        simpa [clauseToLinClause, Clause.exclude] using h1
      refine ⟨[insert (parityLinEq ∅ true) K, K],
        (IsProof.nil.hyp hmem).weaken List.mem_cons_self (Finset.subset_insert _ _),
        List.mem_cons_self, by simp⟩
  | @insert a S ha ih =>
    intro b K hK
    -- Branch 0 (`a = false`, i.e., `LinEq.lit a true` added to `K`)
    let K₀ := insert (LinEq.lit a true) K
    have hK₀ : ∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ b →
        K₀ ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ := by
      intro A hAS hpar
      have haA : a ∉ A := fun h => ha (hAS h)
      have hpar' : parityOn (insert a S) (fun i => decide (i ∈ A)) ≠ b := by
        rw [parityOn_insert ha]
        simp [haA, hpar]
      have hmem := hK A (hAS.trans (Finset.subset_insert a S)) hpar'
      have heq : K₀ ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) =
          K ∪ clauseToLinClause (Clause.exclude (insert a S) fun i => decide (i ∈ A)) := by
        ext e
        simp only [K₀, Finset.mem_union, Finset.mem_insert, clauseToLinClause, List.mem_toFinset,
          List.mem_map, Clause.mem_exclude]
        constructor
        · rintro ((rfl | heK) | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
          · exact Or.inr ⟨(a, true), ⟨Or.inl rfl, by simp [haA]⟩, rfl⟩
          · exact Or.inl heK
          · exact Or.inr ⟨(w, p), ⟨Or.inr hw, hp⟩, rfl⟩
        · rintro (heK | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
          · exact Or.inl (Or.inr heK)
          · rcases hw with hwa | hwS
            · dsimp only at hwa hp; subst hwa; left; left; simp [hp, haA]
            · exact Or.inr ⟨(w, p), ⟨hwS, hp⟩, rfl⟩
      rwa [heq]
    -- Branch 1 (`a = true`, i.e., `LinEq.lit a false` added to `K`)
    let K₁ := insert (LinEq.lit a false) K
    have hK₁ : ∀ A ⊆ S, parityOn S (fun i => decide (i ∈ A)) ≠ !b →
        K₁ ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) ∈ Γ := by
      intro A hAS hpar
      have haA : a ∉ A := fun h => ha (hAS h)
      have hpar' : parityOn (insert a S) (fun i => decide (i ∈ insert a A)) ≠ b := by
        rw [parityOn_insert ha]
        have hcongr : parityOn S (fun i => decide (i ∈ insert a A)) =
            parityOn S (fun i => decide (i ∈ A)) :=
          parityOn_congr fun i hi => by
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            simp [hia]
        rw [hcongr]
        simp only [Finset.mem_insert_self, decide_true, Bool.true_xor]
        cases b <;> cases h : parityOn S (fun i => decide (i ∈ A)) <;> simp_all
      have hmem := hK (insert a A) (Finset.insert_subset_insert a hAS) hpar'
      have heq : K₁ ∪ clauseToLinClause (Clause.exclude S fun i => decide (i ∈ A)) =
          K ∪ clauseToLinClause (Clause.exclude (insert a S) fun i => decide (i ∈ insert a A)) := by
        ext e
        simp only [K₁, Finset.mem_union, Finset.mem_insert, clauseToLinClause, List.mem_toFinset,
          List.mem_map, Clause.mem_exclude]
        constructor
        · rintro ((rfl | heK) | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
          · exact Or.inr ⟨(a, false), ⟨Or.inl rfl, by simp⟩, rfl⟩
          · exact Or.inl heK
          · dsimp only at hw hp
            have hwa : w ≠ a := fun h => ha (h ▸ hw)
            exact Or.inr ⟨(w, p), ⟨Or.inr hw, by simp [hp, hwa]⟩, rfl⟩
        · rintro (heK | ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩)
          · exact Or.inl (Or.inr heK)
          · rcases hw with hwa | hwS
            · dsimp only at hwa hp; subst hwa; left; left; simp [hp]
            · dsimp only at hwS hp
              have hwa : w ≠ a := fun h => ha (h ▸ hwS)
              exact Or.inr ⟨(w, p), ⟨hwS, by simp [hp, hwa]⟩, rfl⟩
      rwa [heq]
    obtain ⟨ls₀, hls₀, hm₀, hlen₀⟩ := ih b K₀ hK₀
    obtain ⟨ls₁, hls₁, hm₁, hlen₁⟩ := ih (!b) K₁ hK₁
    let lsBase := boolAxiom a :: (ls₀ ++ ls₁)
    have hBase : IsProof Γ lsBase := (hls₀.append hls₁).boolAx a
    have hB_mem : insert (LinEq.lit a false) {LinEq.lit a true} ∈ lsBase := List.mem_cons_self
    have h0_mem : insert (parityLinEq S b) K₀ ∈ lsBase :=
      List.mem_cons_of_mem _ (List.mem_append_left _ hm₀)
    have hStep0 : IsProof Γ (insert (parityLinEq (insert a S) b) K₀ :: lsBase) := by
      have h := hBase.linComb (1 : ZMod 2) (1 : ZMod 2) hB_mem h0_mem
      rw [parityLinEq_insert ha b] at h
      have hu : {LinEq.lit a true} ∪ K₀ = K₀ := by
        ext e; simp [K₀]
      rwa [hu] at h
    -- Combine `boolAx a` with `insert (parityLinEq S (!b)) K₁` on `a = 1` and `parityLinEq S (!b)`
    have hB_mem' :
        insert (LinEq.lit a true : LinEq E (ZMod 2)) ({LinEq.lit a false} : LinClause E (ZMod 2)) ∈
        insert (parityLinEq (insert a S) b) K₀ :: lsBase := by
      have hcomm :
          insert (LinEq.lit a true : LinEq E (ZMod 2))
            ({LinEq.lit a false} : LinClause E (ZMod 2)) =
            boolAxiom a := by
        ext e; simp [boolAxiom, or_comm]
      rw [hcomm]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h1_mem : insert (parityLinEq S (!b)) K₁ ∈
        insert (parityLinEq (insert a S) b) K₀ :: lsBase :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm₁))
    have hStep1 : IsProof Γ (insert (parityLinEq (insert a S) b) K₁ ::
        insert (parityLinEq (insert a S) b) K₀ :: lsBase) := by
      have h := hStep0.linComb (1 : ZMod 2) (1 : ZMod 2) hB_mem' h1_mem
      rw [parityLinEq_insert_true ha b] at h
      have hu : {LinEq.lit a false} ∪ K₁ = K₁ := by
        ext e; simp [K₁]
      rwa [hu] at h
    -- Resolve `a = 1` and `a = 0` from the two lines, then simplify `1 = 0`!
    let P := parityLinEq (insert a S) b
    have hP0 : insert (LinEq.lit a true) (insert P K) ∈
        insert P K₁ :: insert P K₀ :: lsBase := by
      have heq : insert (LinEq.lit a true) (insert P K) = insert P K₀ := by
        ext e; simp [K₀, or_left_comm]
      rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hP1 : insert (LinEq.lit a false) (insert P K) ∈
        insert P K₁ :: insert P K₀ :: lsBase := by
      have heq : insert (LinEq.lit a false) (insert P K) = insert P K₁ := by
        ext e; simp [K₁, or_left_comm]
      rw [heq]; exact List.mem_cons_self
    have hSumLit : (1 : ZMod 2) • (LinEq.lit a true : LinEq E (ZMod 2)) +
        (1 : ZMod 2) • (LinEq.lit a false) = LinEq.ofConst 1 := by
      ext e
      · simp [LinEq.lit, LinEq.ofConst, zmod2_add_self]
      · simp [LinEq.lit, LinEq.ofConst]
    have hStep2 : IsProof Γ (insert (LinEq.ofConst (1 : ZMod 2)) (insert P K) ::
        insert P K₁ :: insert P K₀ :: lsBase) := by
      have h := hStep1.linComb (1 : ZMod 2) (1 : ZMod 2) hP0 hP1
      simpa [hSumLit] using h
    have hStep3 := hStep2.simplify zmod2_one_ne_zero List.mem_cons_self
    refine ⟨_, hStep3, List.mem_cons_self, ?_⟩
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    simp only [lsBase, List.length_cons, List.length_append, Finset.card_insert_of_notMem ha,
      pow_succ]
    omega

/-- **Polynomial-size `Res(⊕)` refutation of any odd-charge Tseitin formula**
[RazTzameret2008; ItsyksonSokolov2020]: for any multigraph `ends : E → Sym2 V` with max incidence
degree at most `Δ` and odd total charge `χ`, `Res(⊕)` refutes `CNF.tseitinFormula ends χ` in at
most `Fintype.card V * (7 * 2 ^ Δ + 2) + 2` lines. -/
theorem refutableInSize_resXor_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) {Δ : ℕ}
    (hdeg : ∀ v : V, (Multigraph.incidence ends v).card ≤ Δ)
    (hodd : parityOn (Finset.univ : Finset V) χ = true) :
    ResXorRefutableInSize (CNF.tseitinFormula ends χ) (Fintype.card V * (7 * 2 ^ Δ + 2) + 2) := by
  let Γ : Set (LinClause E (ZMod 2)) := cnfToLinClauses (CNF.tseitinFormula ends χ)
  -- Step 1: derive `{parityLinEq (Multigraph.incidence ends v) (χ v)}` for every vertex `v : V`
  have hVert : ∀ v : V, ∃ ls : List (LinClause E (ZMod 2)),
      IsProof Γ ls ∧ {parityLinEq (Multigraph.incidence ends v) (χ v)} ∈ ls ∧
      ls.length ≤ 7 * 2 ^ Δ := by
    intro v
    obtain ⟨ls, hls, hm, hlen⟩ := resXor_derive_parityOnEq Γ (Multigraph.incidence ends v) (χ v) ∅
      fun A hA hpar => by
        refine ⟨Clause.exclude (Multigraph.incidence ends v) fun i => decide (i ∈ A), ?_, by simp⟩
        rw [CNF.tseitinFormula, List.mem_flatMap]
        refine ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ?_⟩
        rw [CNF.parityOnEq, List.mem_map]
        exact ⟨A, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hpar⟩),
          rfl⟩
    refine ⟨ls, hls, by simpa using hm, (hlen.trans (Nat.sub_le _ _)).trans ?_⟩
    exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (hdeg v))
  -- Step 2: fold over `S ⊆ Finset.univ` summing the vertex parity equations!
  let sumEq (S : Finset V) : LinEq E (ZMod 2) :=
    ⟨∑ v ∈ S, ∑ e ∈ Multigraph.incidence ends v, Finsupp.single e 1,
      ∑ v ∈ S, if χ v then (1 : ZMod 2) else 0⟩
  have hFold : ∀ S : Finset V, ∃ ls : List (LinClause E (ZMod 2)),
      IsProof Γ ls ∧ {sumEq S} ∈ ls ∧ ls.length ≤ S.card * (7 * 2 ^ Δ + 2) + 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨[{(0 : LinEq E (ZMod 2))}], IsProof.nil.tautZero, ?_, by simp⟩
      have : sumEq ∅ = 0 := by ext <;> simp [sumEq]
      rw [this]; exact List.mem_cons_self
    | @insert v S hv ih =>
      obtain ⟨lsS, hlsS, hmS, hlenS⟩ := ih
      obtain ⟨lsV, hlsV, hmV, hlenV⟩ := hVert v
      have hApp := hlsS.append hlsV
      have hSumEq : (1 : ZMod 2) • parityLinEq (Multigraph.incidence ends v) (χ v) +
          (1 : ZMod 2) • sumEq S = sumEq (insert v S) := by
        ext e
        · simp [parityLinEq, sumEq, Finset.sum_insert hv]
        · simp [parityLinEq, sumEq, Finset.sum_insert hv]
      have hComb := hApp.linComb (1 : ZMod 2) (1 : ZMod 2)
        (C₁ := ∅) (C₂ := ∅) (List.mem_append_right _ hmV) (List.mem_append_left _ hmS)
      rw [hSumEq, Finset.union_empty] at hComb
      refine ⟨_, hComb, List.mem_cons_self, ?_⟩
      rw [List.length_cons, List.length_append, Finset.card_insert_of_notMem hv, Nat.succ_mul]
      omega
  obtain ⟨lsAll, hlsAll, hmAll, hlenAll⟩ := hFold Finset.univ
  -- Show `sumEq Finset.univ = LinEq.ofConst 1`: every non-loop edge has 2 incident vertices!
  have hFinalEq : sumEq Finset.univ = LinEq.ofConst (1 : ZMod 2) := by
    ext e
    · simp only [sumEq, LinEq.ofConst, Finsupp.zero_apply]
      rw [Finset.sum_apply']
      have hswap : ∑ v : V, (∑ e' ∈ Multigraph.incidence ends v, Finsupp.single e' (1 : ZMod 2)) e =
          ∑ v ∈ Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v), (1 : ZMod 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_apply']
        by_cases he : e ∈ Multigraph.incidence ends v
        · rw [ite_eq_left he, Finset.sum_eq_single e]
          · simp
          · intro e' _ hne; simp [hne]
          · intro hnot; exact absurd he hnot
        · rw [ite_eq_right he, Finset.sum_eq_zero]
          intro e' he'
          have hne : e' ≠ e := fun h => he (h ▸ he')
          simp [hne]
      rw [hswap, Finset.sum_const, nsmul_eq_mul, mul_one]
      rcases hnd : ends e with ⟨u, w⟩
      by_cases huw : u = w
      · subst huw
        have hemp : Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v) = ∅ := by
          ext v; simp [Multigraph.mem_incidence, hnd]
        rw [hemp]; simp
      · have hpair : Finset.univ.filter (fun v => e ∈ Multigraph.incidence ends v) = {u, w} := by
          ext v; simp [Multigraph.mem_incidence, hnd, Sym2.mem_iff, huw]
        rw [hpair, Finset.card_pair huw]
        decide
    · simp only [sumEq, LinEq.ofConst]
      have hpar_zmod : ∀ T : Finset V,
          (∑ v ∈ T, if χ v then (1 : ZMod 2) else 0) = if parityOn T χ then 1 else 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [parityOn]
        | @insert v T hv ihT =>
          rw [Finset.sum_insert hv, ihT, parityOn_insert hv]
          cases χ v <;> cases parityOn T χ <;> decide
      rw [hpar_zmod, hodd]; rfl
  rw [hFinalEq] at hmAll
  have hRef := hlsAll.simplify zmod2_one_ne_zero (C := ∅) (by simpa using hmAll)
  refine ⟨∅ :: lsAll, hRef, List.mem_cons_self, ?_⟩
  simp only [List.length_cons, Finset.card_univ] at hlenAll ⊢
  omega

/-- **Polynomial-size `Res(⊕)` refutation of the 3-CNF subdivided grid Tseitin family
`grid3TseitinCNF n`** (`≤ 2 * (2 * n + 1) ^ 2 * 58 + 2` lines, vs. stretched-exponential
`AC⁰`-Frege lower bound in `BoundedDepthTseitin.lean`). -/
theorem refutableInSize_resXor_grid3Tseitin (n : ℕ) :
    ResXorRefutableInSize (Tseitin.grid3TseitinCNF n)
      (2 * (2 * n + 1) ^ 2 * 58 + 2) := by
  have h := refutableInSize_resXor_tseitin
    (Tseitin.grid3Ends (2 * n + 1)) (Tseitin.grid3Charge n) (Δ := 3)
    (fun v => Tseitin.card_incidence_grid3Ends_le (2 * n + 1) v)
    (Tseitin.parityOn_grid3Charge n)
  obtain ⟨ls, hls, hbot, hlen⟩ := h
  refine ⟨ls, hls, hbot, hlen.trans ?_⟩
  have hcard : Fintype.card (Fin (2 * n + 1) × Fin (2 * n + 1) × Bool) =
      2 * (2 * n + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [hcard]
  norm_num

/-- **Unconditional exponential separation `AC⁰-Frege ⊉ Res(⊕)` on a 3-CNF Tseitin family**
[RazTzameret2008; ItsyksonSokolov2020]: for every fixed alternation depth `d`, no
`PolynomiallyBounded` function simulates `Res(⊕)` (charged by line count; true-size bounds follow
from the constant-width clauses of `refutableInSize_resXor_grid3Tseitin`) in depth-`d` Hilbert
`Frege` on the 3-CNF family `Tseitin.grid3TseitinCNF n`. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      ResXorRefutableInSize (Tseitin.grid3TseitinCNF n) s →
      ∃ L' : List (Frege.Formula (Tseitin.Grid3Edge (2 * n + 1))),
        Frege.IsProof ((Tseitin.grid3TseitinCNF n).map Clause.toFormula) L' ∧
        (⊥ : Frege.Formula _) ∈ L' ∧ (∀ φ ∈ L', φ.altDepth ≤ d) ∧ Frege.proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨K₀, hK₀⟩ := Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation
  obtain ⟨n_lb, hn_lb⟩ := hK₀ d
  let m : ℕ := 2 * 4 ^ (d + K₀)
  have hm_pos : 0 < m := by positivity
  have hp : PolynomiallyBounded fun s => 2 * (2 * (512 * s) ^ m + 1) ^ 2 * 58 + 2 := by
    have hpow : PolynomiallyBounded fun s => (512 * s) ^ m := by fun_prop
    fun_prop
  obtain ⟨s, hs_lt, hs_ge⟩ :=
    ((hf.comp hp).eventually_lt_two_pow.and (Filter.eventually_ge_atTop (max n_lb 1))).exists
  let N : ℕ := (512 * s) ^ m
  have hN_lb : n_lb ≤ N := by
    have h1 : n_lb ≤ 512 * s := by omega
    calc n_lb ≤ 512 * s := h1
      _ = (512 * s) ^ 1 := (pow_one _).symm
      _ ≤ (512 * s) ^ m := Nat.pow_le_pow_right (by omega) hm_pos
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N _ (refutableInSize_resXor_grid3Tseitin N)
  have h1 := hn_lb N hN_lb L' hL' hbot' hdep'
  have hrpow : (N : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ)) = ((512 * s : ℕ) : ℝ) := by
    have hm_cast : (m : ℝ) = (2 * 4 ^ (d + K₀) : ℝ) := by push_cast [m]; rfl
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [← hm_cast]
    simp only [N, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hm_ne, Real.rpow_one]
  rw [hrpow, Nat.floor_natCast, Nat.mul_div_cancel_left _ (by decide : 0 < 512)] at h1
  exact absurd (h1.trans hsz') (not_le_of_gt hs_lt)

/-- **Strict exponential separation `Resolution ⊊_{exp} Res(⊕)`**
[RazTzameret2008; ItsyksonSokolov2020; Urquhart1987; BenSassonWigderson2001]: `Res(⊕)` linearly
simulates Resolution (`toResLin_of_resolution`) and refutes bounded-degree expander Tseitin
formulas in linear line count (`refutableInSize_resXor_tseitin`; true-size bounds follow from the
constant-degree per-line clause-width bounds), whereas canonical Resolution requires exponential
line count—no `PolynomiallyBounded` function simulates `Res(⊕)` in Resolution. -/
theorem not_exists_polynomiallyBounded_resolution_simulates_resXor :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ (n m : ℕ) (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool) (s : ℕ),
        ResXorRefutableInSize (CNF.tseitinFormula ends χ) s →
        (CNF.tseitinFormula ends χ).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  let C₀ : ℕ := 960 * 36000 ^ 2
  have hg : PolynomiallyBounded fun k =>
      f ((C₀ * (k + 1)) * (7 * 2 ^ 120 + 2) + 2) := by
    have harg : PolynomiallyBounded fun k =>
        (C₀ * (k + 1)) * (7 * 2 ^ 120 + 2) + 2 := by fun_prop
    exact hf.comp harg
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  let n := C₀ * (k + 1)
  have hn : 4392000 ≤ n := by dsimp only [n, C₀]; omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n (by omega)
  let χ : Fin n → Bool := fun v => decide (v = 0)
  have hodd : parityOn (Finset.univ : Finset (Fin n)) χ = true := by
    simp [χ, parityOn, Finset.filter_eq']
  have hrx := refutableInSize_resXor_tseitin ends χ (Δ := 120) hdeg hodd
  rw [Fintype.card_fin] at hrx
  have hres := hsim n m ends χ _ hrx
  have hn' : (4392000 : ℝ) ≤ n := by exact_mod_cast hn
  have hke : 120 + 2 ≤ Multigraph.minBalancedCut ends := by
    exact_mod_cast (by linarith : (122 : ℝ) ≤ Multigraph.minBalancedCut ends)
  have hsize := Tseitin.exp_le_of_refutableInSize hG hdeg (by simpa using hm) hke hres
  have hlb : Real.exp ((n : ℝ) / C₀) ≤ f (n * (7 * 2 ^ 120 + 2) + 2) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hsize
    have hx : (n : ℝ) / 36000 ≤ (Multigraph.minBalancedCut ends : ℝ) - 120 - 2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hx 2
    have hnpos : (0 : ℝ) < n := by linarith
    calc (n : ℝ) / (C₀ : ℝ)
        = ((n : ℝ) / 36000) ^ 2 / (8 * ((120 * n : ℕ) : ℝ)) := by
          dsimp only [C₀]; push_cast; field_simp; ring
      _ ≤ ((Multigraph.minBalancedCut ends : ℝ) - 120 - 2) ^ 2 / (8 * ((120 * n : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
  have h2_le_exp : (2 : ℝ) ^ k ≤ Real.exp ((n : ℝ) / C₀) := by
    have hdiv : (n : ℝ) / C₀ = (k + 1 : ℕ) := by
      dsimp only [n, C₀]; push_cast; ring
    rw [hdiv]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      _ ≤ (Real.exp 1) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h2e (k + 1)
      _ = Real.exp ((k + 1 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hltR : (f (n * (7 * 2 ^ 120 + 2) + 2) : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hk
  exact absurd (hltR.trans_le (h2_le_exp.trans hlb)) (lt_irrefl _)

end ResXorTseitin

/-! ### Part 3: Part–Tzameret Exponential DAG `Res(lin_ℚ)` Lower Bound on Binary Subset-Sum
(`BVP_0(n)`) via a Mod-`p` Bad-Prime-Product Proof -/

section SubsetSumModP

/-- The Binary Subset-Sum (`BVP_0(n)`) linear equation `1 + ∑_{i : Fin n} 2^i x_i = 0` over `ℚ`. -/
@[expose] noncomputable def bvpEq (n : ℕ) : LinEq (Fin n) ℚ :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => (2 : ℚ) ^ i.val, 1⟩

/-- The `Res(lin_ℚ)` input clause set `{{1 + ∑_{i < n} 2^i x_i = 0}}` for `BVP_0(n)`. -/
@[expose] noncomputable def bvpClauses (n : ℕ) : Set (LinClause (Fin n) ℚ) :=
  {{bvpEq n}}

/-- Standard binary bit-length of a rational number `q : ℚ`, satisfying
`q.num.natAbs * q.den < 2 ^ ratBitLen q` and `1 ≤ ratBitLen q`. -/
@[expose] def ratBitLen (q : ℚ) : ℕ :=
  Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2

theorem num_mul_den_lt_two_pow_ratBitLen (q : ℚ) :
    q.num.natAbs * q.den < 2 ^ ratBitLen q := by
  have hden : q.den < 2 ^ (Nat.log 2 q.den + 1) := Nat.lt_pow_succ_log_self (by omega) q.den
  have hnum : q.num.natAbs < 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by omega) q.num.natAbs
  have h1 : q.num.natAbs * q.den < 2 ^ (Nat.log 2 q.num.natAbs + 1) * 2 ^ (Nat.log 2 q.den + 1) :=
    Nat.mul_lt_mul_of_lt_of_le' hnum hden.le (by positivity)
  rw [← pow_add] at h1
  unfold ratBitLen
  have hexp : Nat.log 2 q.num.natAbs + 1 + (Nat.log 2 q.den + 1) =
      Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2 := by omega
  rwa [hexp] at h1

theorem den_lt_two_pow_ratBitLen (q : ℚ) : q.den < 2 ^ ratBitLen q := by
  have h1 : q.den < 2 ^ (Nat.log 2 q.den + 1) := Nat.lt_pow_succ_log_self (by omega) q.den
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) (by unfold ratBitLen; omega))

theorem num_lt_two_pow_ratBitLen (q : ℚ) : q.num.natAbs < 2 ^ ratBitLen q := by
  have h1 : q.num.natAbs < 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by omega) q.num.natAbs
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) (by unfold ratBitLen; omega))

/-- Cook–Reckhow bit-size of a rational linear equation `e : LinEq (Fin n) ℚ`. -/
@[expose] noncomputable def linEqBitSize {n : ℕ} (e : LinEq (Fin n) ℚ) : ℕ :=
  ratBitLen e.const + ∑ i ∈ e.coeff.support, ratBitLen (e.coeff i)

/-- Cook–Reckhow bit-size of a linear clause `C : LinClause (Fin n) ℚ` (charging `1` for the line
delimiters so every line contributes `≥ 1`). -/
@[expose] noncomputable def linClauseBitSize {n : ℕ} (C : LinClause (Fin n) ℚ) : ℕ :=
  1 + ∑ e ∈ C, linEqBitSize e

/-- Total Cook–Reckhow bit-size of an unannotated `Res(lin_ℚ)` proof `ls`. -/
@[expose] noncomputable def proofBitSize {n : ℕ} (ls : List (LinClause (Fin n) ℚ)) : ℕ :=
  (ls.map linClauseBitSize).sum

theorem length_le_proofBitSize {n : ℕ} (ls : List (LinClause (Fin n) ℚ)) :
    ls.length ≤ proofBitSize ls := by
  induction ls with
  | nil => simp [proofBitSize]
  | cons C ls ih =>
    simp only [proofBitSize, List.map_cons, List.sum_cons, List.length_cons, linClauseBitSize] at *
    omega

private theorem proofBitSize_cons {n : ℕ} (C : LinClause (Fin n) ℚ)
    (ls : List (LinClause (Fin n) ℚ)) :
    proofBitSize (C :: ls) = linClauseBitSize C + proofBitSize ls := rfl

/-- Common denominator product `e.const.den * ∏_{i ∈ supp e} (e.coeff i).den ≥ 1`. -/
private noncomputable def eqDenom {n : ℕ} (e : LinEq (Fin n) ℚ) : ℕ :=
  e.const.den * ∏ i ∈ e.coeff.support, (e.coeff i).den

private theorem eqDenom_pos {n : ℕ} (e : LinEq (Fin n) ℚ) : 0 < eqDenom e := by
  unfold eqDenom
  exact Nat.mul_pos e.const.pos (Finset.prod_pos fun i _ => (e.coeff i).pos)

/-- Clear all denominators of `e : LinEq (Fin n) ℚ` to an exact integer vector
`Option (Fin n) → ℤ` (`none` = constant term, `some i` = coefficient of `x_i`). -/
private noncomputable def clearVec {n : ℕ} (e : LinEq (Fin n) ℚ) : Option (Fin n) → ℤ
  | none => e.const.num * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ)
  | some i =>
    if i ∈ e.coeff.support then
      (e.coeff i).num *
        ((e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den : ℕ) : ℤ)
    else 0

/-- Exact rational-to-integer scaling identity: `(clearVec e k : ℚ) = eqDenom e * entry e k`. -/
private noncomputable def ratVec {n : ℕ} (e : LinEq (Fin n) ℚ) : Option (Fin n) → ℚ
  | none => e.const
  | some i => e.coeff i

private theorem clearVec_cast_eq {n : ℕ} (e : LinEq (Fin n) ℚ) (k : Option (Fin n)) :
    (clearVec e k : ℚ) = (eqDenom e : ℚ) * ratVec e k := by
  cases k with
  | none =>
    simp only [clearVec, ratVec, eqDenom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have hd : (e.const.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr e.const.den_nz
    have hq : (e.const.den : ℚ) * e.const = (e.const.num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den e.const]
      exact mul_div_cancel₀ _ hd
    calc (e.const.num : ℚ) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ)
        = ((e.const.den : ℚ) * e.const) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ) := by
          rw [hq]
      _ = (e.const.den : ℚ) * (∏ i ∈ e.coeff.support, (e.coeff i).den : ℕ) * e.const := by ring
  | some i =>
    simp only [clearVec, ratVec, eqDenom]
    by_cases hi : i ∈ e.coeff.support
    · simp only [hi, ↓reduceIte]
      have hprod : ∏ j ∈ e.coeff.support, (e.coeff j).den =
          (e.coeff i).den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den :=
        (Finset.mul_prod_erase e.coeff.support (fun j => (e.coeff j).den) hi).symm
      rw [hprod]
      have hd : ((e.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e.coeff i).den_nz
      have hq : ((e.coeff i).den : ℚ) * e.coeff i = ((e.coeff i).num : ℚ) := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (e.coeff i)]
        exact mul_div_cancel₀ _ hd
      push_cast
      calc ((e.coeff i).num : ℚ) *
            ((e.const.den : ℚ) * ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ))
          = (((e.coeff i).den : ℚ) * e.coeff i) *
              ((e.const.den : ℚ) * ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ)) := by
            rw [hq]
        _ = (e.const.den : ℚ) * (((e.coeff i).den : ℚ) *
              ∏ j ∈ e.coeff.support.erase i, ((e.coeff j).den : ℚ)) * e.coeff i := by ring
    · simp only [hi, ↓reduceIte]
      have h0 : e.coeff i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0]

/-- Every cleared integer entry satisfies `|clearVec e k| < 2 ^ linEqBitSize e`. -/
private theorem clearVec_natAbs_lt {n : ℕ} (e : LinEq (Fin n) ℚ) (k : Option (Fin n)) :
    (clearVec e k).natAbs < 2 ^ linEqBitSize e := by
  cases k with
  | none =>
    simp only [clearVec, Int.natAbs_mul, Int.natAbs_natCast, linEqBitSize]
    rw [pow_add]
    have h1 : e.const.num.natAbs < 2 ^ ratBitLen e.const := num_lt_two_pow_ratBitLen e.const
    have h2 : ∏ i ∈ e.coeff.support, (e.coeff i).den ≤
        2 ^ (∑ i ∈ e.coeff.support, ratBitLen (e.coeff i)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => (den_lt_two_pow_ratBitLen _).le
    exact Nat.mul_lt_mul_of_lt_of_le' h1 h2 (Finset.prod_pos fun i _ => (e.coeff i).pos)
  | some i =>
    simp only [clearVec]
    by_cases hi : i ∈ e.coeff.support
    · simp only [hi, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : (e.coeff i).num.natAbs < 2 ^ ratBitLen (e.coeff i) :=
        num_lt_two_pow_ratBitLen (e.coeff i)
      have h2 : e.const.den ≤ 2 ^ ratBitLen e.const := (den_lt_two_pow_ratBitLen e.const).le
      have h3 : ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den ≤
          2 ^ (∑ j ∈ e.coeff.support.erase i, ratBitLen (e.coeff j)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod fun j _ => (den_lt_two_pow_ratBitLen _).le
      have hsum : ratBitLen (e.coeff i) +
          ∑ j ∈ e.coeff.support.erase i, ratBitLen (e.coeff j) =
          ∑ j ∈ e.coeff.support, ratBitLen (e.coeff j) :=
        Finset.add_sum_erase e.coeff.support (fun j => ratBitLen (e.coeff j)) hi
      have hmul : (e.coeff i).num.natAbs *
            (e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den) <
          2 ^ ratBitLen (e.coeff i) * (2 ^ ratBitLen e.const *
            2 ^ (∑ j ∈ e.coeff.support.erase i, ratBitLen (e.coeff j))) :=
        Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.mul_le_mul h2 h3)
          (Nat.mul_pos e.const.pos (Finset.prod_pos fun j _ => (e.coeff j).pos))
      calc (e.coeff i).num.natAbs *
            (e.const.den * ∏ j ∈ e.coeff.support.erase i, (e.coeff j).den)
          < 2 ^ ratBitLen (e.coeff i) * (2 ^ ratBitLen e.const *
              2 ^ (∑ j ∈ e.coeff.support.erase i, ratBitLen (e.coeff j))) := hmul
        _ = 2 ^ (ratBitLen e.const + (ratBitLen (e.coeff i) +
              ∑ j ∈ e.coeff.support.erase i, ratBitLen (e.coeff j))) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
        _ = 2 ^ linEqBitSize e := by rw [hsum, linEqBitSize]
    · simp only [hi, ↓reduceIte, Int.natAbs_zero]
      exact Nat.pow_pos (by omega)

/-- Evaluate an integer linear vector `u : Option (Fin n) → ℤ` modulo `p` at `α : Fin n → Bool`. -/
private def evalIntModP {n : ℕ} (p : ℕ) (α : Fin n → Bool) (u : Option (Fin n) → ℤ) : ZMod p :=
  (u none : ZMod p) + ∑ i : Fin n, (u (some i) : ZMod p) * (if α i then 1 else 0)

private theorem evalIntModP_add {n : ℕ} (p : ℕ) (α : Fin n → Bool)
    (u v : Option (Fin n) → ℤ) :
    evalIntModP p α (fun k => u k + v k) = evalIntModP p α u + evalIntModP p α v := by
  simp only [evalIntModP, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring

private theorem evalIntModP_smul {n : ℕ} (p : ℕ) (α : Fin n → Bool) (c : ℤ)
    (u : Option (Fin n) → ℤ) :
    evalIntModP p α (fun k => c * u k) = (c : ZMod p) * evalIntModP p α u := by
  simp only [evalIntModP, Int.cast_mul, mul_assoc, ← Finset.mul_sum, mul_add]

/-- Binary assignment `α_p` encoding `p - 1` in binary, so `1 + ∑ 2^i α_p(i) = p ≡ 0 (mod p)`. -/
private def bvpModPAssign (n p : ℕ) : Fin n → Bool :=
  fun i => (p - 1).testBit i.val

private theorem sum_pow_two_mul_testBit (n m : ℕ) (hm : m < 2 ^ n) :
    ∑ i : Fin n, 2 ^ i.val * (if m.testBit i.val then 1 else 0) = m := by
  induction n generalizing m with
  | zero => simp at hm; simp [hm]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hih := ih (m / 2) hdiv
    have hshift : ∀ i : Fin n,
        2 ^ i.succ.val * (if m.testBit i.succ.val then 1 else 0) =
        2 * (2 ^ i.val * (if (m / 2).testBit i.val then 1 else 0)) := fun i => by
      simp only [Fin.val_succ, pow_succ', Nat.testBit_div_two]
      split_ifs <;> ring
    simp only [hshift, ← Finset.mul_sum, hih, Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem bvpEq_evalIntModP_eq_zero {n p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ 2 ^ n) :
    evalIntModP p (bvpModPAssign n p) (clearVec (bvpEq n)) = 0 := by
  have hden1 : eqDenom (bvpEq n) = 1 := by
    unfold eqDenom bvpEq
    simp only [Rat.den_ofNat, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    have h : (Finsupp.equivFunOnFinite.symm fun j : Fin n => (2 : ℚ) ^ j.val) i =
        ((2 ^ i.val : ℕ) : ℚ) := by
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]; norm_cast
    rw [h, Rat.den_natCast]
  have hcv_none : clearVec (bvpEq n) none = 1 := by
    have := clearVec_cast_eq (bvpEq n) none
    rw [hden1] at this
    simpa [ratVec, bvpEq] using this
  have hcv_some : ∀ i : Fin n, clearVec (bvpEq n) (some i) = (2 : ℤ) ^ i.val := fun i => by
    have := clearVec_cast_eq (bvpEq n) (some i)
    rw [hden1] at this
    have hrat : ratVec (bvpEq n) (some i) = (2 : ℚ) ^ i.val :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ i
    rw [hrat] at this
    have h1 : (clearVec (bvpEq n) (some i) : ℚ) = ((2 : ℤ) ^ i.val : ℚ) := by
      simpa using this
    exact_mod_cast h1
  unfold evalIntModP
  rw [hcv_none, Int.cast_one]
  have hsum_cast : (1 : ZMod p) +
      ∑ i : Fin n, ((clearVec (bvpEq n) (some i) : ZMod p) *
        if bvpModPAssign n p i then 1 else 0) =
      ((1 + ∑ i : Fin n, 2 ^ i.val * if (p - 1).testBit i.val then 1 else 0 : ℕ) : ZMod p) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcv_some i]
    unfold bvpModPAssign
    split_ifs <;> simp
  rw [hsum_cast, sum_pow_two_mul_testBit n (p - 1) (by omega), Nat.add_sub_cancel' hp1,
    ZMod.natCast_self]

/-- **Exact Cramer `2 × 2` integer-combination lemma:** if `e = α • e₁ + β • e₂` over `ℚ`, then
there exists a positive integer pivot `d < 2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂)` such that
for every prime `p` with `¬ (p ∣ d)`, if `clearVec e₁` and `clearVec e₂` vanish mod `p` at `α`,
then `clearVec e` vanishes mod `p` at `α`! -/
private theorem exists_cramer_pivot {n : ℕ} {e₁ e₂ : LinEq (Fin n) ℚ} (α β : ℚ) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ d) → ∀ (σ : Fin n → Bool),
        evalIntModP p σ (clearVec e₁) = 0 → evalIntModP p σ (clearVec e₂) = 0 →
        evalIntModP p σ (clearVec (α • e₁ + β • e₂)) = 0 := by
  let u₁ := clearVec e₁
  let u₂ := clearVec e₂
  let v := clearVec (α • e₁ + β • e₂)
  let a : ℚ := (eqDenom (α • e₁ + β • e₂) : ℚ) * α / (eqDenom e₁ : ℚ)
  let b : ℚ := (eqDenom (α • e₁ + β • e₂) : ℚ) * β / (eqDenom e₂ : ℚ)
  have hrel : ∀ k : Option (Fin n), (v k : ℚ) = a * (u₁ k : ℚ) + b * (u₂ k : ℚ) := by
    intro k
    have hv := clearVec_cast_eq (α • e₁ + β • e₂) k
    have h1 := clearVec_cast_eq e₁ k
    have h2 := clearVec_cast_eq e₂ k
    have hd1 : (eqDenom e₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos e₁).ne'
    have hd2 : (eqDenom e₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos e₂).ne'
    have hrat : ratVec (α • e₁ + β • e₂) k = α * ratVec e₁ k + β * ratVec e₂ k := by
      cases k <;> simp [ratVec]
    dsimp only [v, u₁, u₂, a, b]
    rw [hv, h1, h2, hrat]
    field_simp
  by_cases hminor : ∃ i j : Option (Fin n), u₁ i * u₂ j - u₁ j * u₂ i ≠ 0
  · obtain ⟨i, j, hΔ⟩ := hminor
    let Δ : ℤ := u₁ i * u₂ j - u₁ j * u₂ i
    let c₁ : ℤ := v i * u₂ j - v j * u₂ i
    let c₂ : ℤ := u₁ i * v j - u₁ j * v i
    have hint_id : ∀ k : Option (Fin n), Δ * v k = c₁ * u₁ k + c₂ * u₂ k := by
      intro k
      have hQ : ((Δ * v k : ℤ) : ℚ) = ((c₁ * u₁ k + c₂ * u₂ k : ℤ) : ℚ) := by
        push_cast
        dsimp only [Δ, c₁, c₂]
        push_cast
        rw [hrel i, hrel j, hrel k]
        ring
      exact_mod_cast hQ
    refine ⟨Δ.natAbs, Int.natAbs_pos.mpr hΔ, ?_, fun p _ hnd σ h1 h2 => ?_⟩
    · have h1i := clearVec_natAbs_lt e₁ i
      have h1j := clearVec_natAbs_lt e₁ j
      have h2i := clearVec_natAbs_lt e₂ i
      have h2j := clearVec_natAbs_lt e₂ j
      have htri :
          Δ.natAbs ≤ (u₁ i).natAbs * (u₂ j).natAbs + (u₁ j).natAbs * (u₂ i).natAbs := by
        calc Δ.natAbs = (u₁ i * u₂ j + -(u₁ j * u₂ i)).natAbs := by
              dsimp only [Δ]; rw [sub_eq_add_neg]
          _ ≤ (u₁ i * u₂ j).natAbs + (-(u₁ j * u₂ i)).natAbs := Int.natAbs_add_le _ _
          _ = (u₁ i).natAbs * (u₂ j).natAbs + (u₁ j).natAbs * (u₂ i).natAbs := by
              rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
      have ha : (u₁ i).natAbs * (u₂ j).natAbs < 2 ^ linEqBitSize e₁ * 2 ^ linEqBitSize e₂ :=
        (Nat.mul_le_mul_left _ h2j.le).trans_lt
          (Nat.mul_lt_mul_of_pos_right h1i (Nat.two_pow_pos _))
      have hb : (u₁ j).natAbs * (u₂ i).natAbs < 2 ^ linEqBitSize e₁ * 2 ^ linEqBitSize e₂ :=
        (Nat.mul_le_mul_left _ h2i.le).trans_lt
          (Nat.mul_lt_mul_of_pos_right h1j (Nat.two_pow_pos _))
      have hsum : Δ.natAbs < 2 * (2 ^ linEqBitSize e₁ * 2 ^ linEqBitSize e₂) := by omega
      have hpow : 2 * (2 ^ linEqBitSize e₁ * 2 ^ linEqBitSize e₂) =
          2 ^ (1 + linEqBitSize e₁ + linEqBitSize e₂) := by
        rw [pow_add, pow_add, pow_one, mul_assoc]
      omega
    · have hmod : (Δ : ZMod p) * evalIntModP p σ v = 0 := by
        rw [← evalIntModP_smul]
        have hfun : (fun k => Δ * v k) = (fun k => c₁ * u₁ k + c₂ * u₂ k) := funext hint_id
        rw [hfun, evalIntModP_add, evalIntModP_smul, evalIntModP_smul, h1, h2]
        ring
      have hΔne : (Δ : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : (p : ℤ) ∣ Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h0
        exact hnd (Int.ofNat_dvd_left.mp hdvd)
      exact (mul_eq_zero.mp hmod).resolve_left hΔne
  · -- All `2 × 2` minors vanish: `u₁` and `u₂` are linearly dependent!
    push Not at hminor
    by_cases hu1 : ∃ i : Option (Fin n), u₁ i ≠ 0
    · obtain ⟨i, hi⟩ := hu1
      -- For every `k`, `u₁ i * v k = v i * u₁ k`!
      have hint_id : ∀ k : Option (Fin n), u₁ i * v k = v i * u₁ k := by
        intro k
        have hQ : ((u₁ i * v k : ℤ) : ℚ) = ((v i * u₁ k : ℤ) : ℚ) := by
          push_cast
          rw [hrel k, hrel i]
          have hdep : (u₁ i : ℚ) * (u₂ k : ℚ) = (u₁ k : ℚ) * (u₂ i : ℚ) := by
            have := hminor i k
            have h0 : ((u₁ i * u₂ k - u₁ k * u₂ i : ℤ) : ℚ) = 0 := by exact_mod_cast this
            push_cast at h0; linarith
          calc (u₁ i : ℚ) * (a * u₁ k + b * u₂ k)
              = a * (u₁ i : ℚ) * u₁ k + b * ((u₁ i : ℚ) * u₂ k) := by ring
            _ = a * (u₁ i : ℚ) * u₁ k + b * ((u₁ k : ℚ) * u₂ i) := by rw [hdep]
            _ = (a * u₁ i + b * u₂ i) * u₁ k := by ring
        exact_mod_cast hQ
      refine ⟨(u₁ i).natAbs, Int.natAbs_pos.mpr hi, ?_, fun p _ hnd σ h1 _ => ?_⟩
      · exact (clearVec_natAbs_lt e₁ i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      · have hmod : (u₁ i : ZMod p) * evalIntModP p σ v = 0 := by
          rw [← evalIntModP_smul]
          have hfun : (fun k => u₁ i * v k) = (fun k => v i * u₁ k) := funext hint_id
          rw [hfun, evalIntModP_smul, h1, mul_zero]
        have hne : (u₁ i : ZMod p) ≠ 0 := by
          intro h0
          exact hnd (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (u₁ i) p).mp h0))
        exact (mul_eq_zero.mp hmod).resolve_left hne
    · push Not at hu1
      by_cases hu2 : ∃ j : Option (Fin n), u₂ j ≠ 0
      · obtain ⟨j, hj⟩ := hu2
        have hint_id : ∀ k : Option (Fin n), u₂ j * v k = v j * u₂ k := by
          intro k
          have hQ : ((u₂ j * v k : ℤ) : ℚ) = ((v j * u₂ k : ℤ) : ℚ) := by
            push_cast
            rw [hrel k, hrel j, hu1 k, hu1 j]
            simp; ring
          exact_mod_cast hQ
        refine ⟨(u₂ j).natAbs, Int.natAbs_pos.mpr hj, ?_, fun p _ hnd σ _ h2 => ?_⟩
        · exact (clearVec_natAbs_lt e₂ j).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        · have hmod : (u₂ j : ZMod p) * evalIntModP p σ v = 0 := by
            rw [← evalIntModP_smul]
            have hfun : (fun k => u₂ j * v k) = (fun k => v j * u₂ k) := funext hint_id
            rw [hfun, evalIntModP_smul, h2, mul_zero]
          have hne : (u₂ j : ZMod p) ≠ 0 := by
            intro h0
            exact hnd (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (u₂ j) p).mp h0))
          exact (mul_eq_zero.mp hmod).resolve_left hne
      · push Not at hu2
        have hv0 : ∀ k, clearVec (α • e₁ + β • e₂) k = 0 := fun k => by
          have hQ : (v k : ℚ) = 0 := by rw [hrel k, hu1 k, hu2 k]; simp
          exact_mod_cast hQ
        refine ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (by omega) (by omega), fun p _ _ σ _ _ => ?_⟩
        simp [evalIntModP, hv0]

/-- Exact integer-pivot lemma for scalar contraction `γ • e ↦ e` (`γ ≠ 0`). -/
private theorem exists_scale_pivot {n : ℕ} {e : LinEq (Fin n) ℚ} {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ linEqBitSize (γ • e) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ d) → ∀ (σ : Fin n → Bool),
        evalIntModP p σ (clearVec (γ • e)) = 0 → evalIntModP p σ (clearVec e) = 0 := by
  let u := clearVec e
  let w := clearVec (γ • e)
  by_cases hw : ∃ i : Option (Fin n), w i ≠ 0
  · obtain ⟨i, hi⟩ := hw
    have hint_id : ∀ k : Option (Fin n), w i * u k = u i * w k := by
      intro k
      have hQ : ((w i * u k : ℤ) : ℚ) = ((u i * w k : ℤ) : ℚ) := by
        push_cast
        have hwi := clearVec_cast_eq (γ • e) i
        have hwk := clearVec_cast_eq (γ • e) k
        have hui := clearVec_cast_eq e i
        have huk := clearVec_cast_eq e k
        have hri : ratVec (γ • e) i = γ * ratVec e i := by cases i <;> simp [ratVec]
        have hrk : ratVec (γ • e) k = γ * ratVec e k := by cases k <;> simp [ratVec]
        dsimp only [w, u]; rw [hwi, hwk, hui, huk, hri, hrk]; ring
      exact_mod_cast hQ
    refine ⟨(w i).natAbs, Int.natAbs_pos.mpr hi, clearVec_natAbs_lt (γ • e) i,
      fun p _ hnd σ hw0 => ?_⟩
    have hmod : (w i : ZMod p) * evalIntModP p σ u = 0 := by
      rw [← evalIntModP_smul]
      have hfun : (fun k => w i * u k) = (fun k => u i * w k) := funext hint_id
      rw [hfun, evalIntModP_smul, hw0, mul_zero]
    have hne : (w i : ZMod p) ≠ 0 := by
      intro h0
      exact hnd (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (w i) p).mp h0))
    exact (mul_eq_zero.mp hmod).resolve_left hne
  · push Not at hw
    have hu0 : ∀ k, clearVec e k = 0 := fun k => by
      have hwk : (w k : ℚ) = 0 := by exact_mod_cast hw k
      rw [clearVec_cast_eq] at hwk
      have hd : (eqDenom (γ • e) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eqDenom_pos _).ne'
      have hrk : ratVec (γ • e) k = γ * ratVec e k := by cases k <;> simp [ratVec]
      rw [hrk] at hwk
      have hrat0 : ratVec e k = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hwk).resolve_left hd)).resolve_left hγ
      have huk : (clearVec e k : ℚ) = 0 := by rw [clearVec_cast_eq, hrat0, mul_zero]
      exact_mod_cast huk
    refine ⟨1, Nat.zero_lt_one, ?_, fun p _ _ σ _ => by simp [evalIntModP, hu0]⟩
    have hpos : 1 ≤ linEqBitSize (γ • e) := by unfold linEqBitSize ratBitLen; omega
    exact Nat.one_lt_pow (by omega) (by omega)

/-- For any full contraction-enabled `Res(lin_ℚ)` proof `ls` of `bvpClauses n`, there exists a
positive integer `B < 2 ^ (4 * (proofBitSize ls) ^ 2)` such that for every prime `2 ≤ p ≤ 2^n`
not dividing `B`, every clause `C ∈ ls` has an equation whose cleared integer vector vanishes
modulo `p` at `bvpModPAssign n p`! -/
private theorem exists_badProd_unannotated {n : ℕ} {ls : List (LinClause (Fin n) ℚ)}
    (hls : IsProof (bvpClauses n) ls) :
    ∃ B : ℕ, 0 < B ∧ B < 2 ^ (ls.length * (1 + 2 * proofBitSize ls) + 1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
        ∀ C ∈ ls, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 := by
  -- Prove by induction on `hls` carrying the global bound `S := proofBitSize ls`!
  suffices hgen : ∀ (S : ℕ), proofBitSize ls ≤ S →
      ∃ B : ℕ, 0 < B ∧ B < 2 ^ (ls.length * (1 + 2 * S) + 1) ∧
        ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ n → ¬ (p ∣ B) →
          ∀ C ∈ ls, ∃ e ∈ C, evalIntModP p (bvpModPAssign n p) (clearVec e) = 0 from
    hgen (proofBitSize ls) le_rfl
  intro S
  induction hls with
  | nil =>
    intro _
    exact ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (by omega) (by omega),
      fun _ _ _ _ _ hm => by cases hm⟩
  | @hyp ls₀ C hls₀ hC ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    refine ⟨B, hBpos, hBlt.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)),
      fun p _ hple hnd D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · rcases hC with rfl
      exact ⟨bvpEq n, Finset.mem_singleton_self _,
        bvpEq_evalIntModP_eq_zero (Fact.out (p := p.Prime)).one_lt.le hple⟩
    · exact hB p hple hnd D hD'
  | @boolAx ls₀ v hls₀ ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    refine ⟨B, hBpos, hBlt.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)),
      fun p _ hple hnd D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · cases hv : bvpModPAssign n p v
      · refine ⟨LinEq.lit v false, by simp [boolAxiom], ?_⟩
        have hden : eqDenom (LinEq.lit v false : LinEq (Fin n) ℚ) = 1 := by
          unfold eqDenom LinEq.lit; simp
        have h0 : clearVec (LinEq.lit v false : LinEq (Fin n) ℚ) none = 0 := by
          have := clearVec_cast_eq (LinEq.lit v false : LinEq (Fin n) ℚ) none
          rw [hden] at this; simpa [ratVec, LinEq.lit] using this
        have h1 : ∀ i : Fin n, clearVec (LinEq.lit v false : LinEq (Fin n) ℚ) (some i) =
            if i = v then 1 else 0 := fun i => by
          have := clearVec_cast_eq (LinEq.lit v false : LinEq (Fin n) ℚ) (some i)
          rw [hden] at this
          have hq : (clearVec (LinEq.lit v false : LinEq (Fin n) ℚ) (some i) : ℚ) =
              ((if i = v then (1 : ℤ) else 0) : ℚ) := by
            by_cases hiv : i = v
            · subst hiv; simpa [ratVec, LinEq.lit] using this
            · simpa [ratVec, LinEq.lit, Finsupp.single_apply, Ne.symm hiv, hiv] using this
          exact_mod_cast hq
        unfold evalIntModP
        rw [h0, Int.cast_zero, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h1 i]
        by_cases hiv : i = v
        · subst hiv; simp [hv]
        · simp [hiv]
      · refine ⟨LinEq.lit v true, by simp [boolAxiom], ?_⟩
        have hden : eqDenom (LinEq.lit v true : LinEq (Fin n) ℚ) = 1 := by
          unfold eqDenom LinEq.lit; simp
        have h0 : clearVec (LinEq.lit v true : LinEq (Fin n) ℚ) none = -1 := by
          have := clearVec_cast_eq (LinEq.lit v true : LinEq (Fin n) ℚ) none
          rw [hden] at this
          have hq : (clearVec (LinEq.lit v true : LinEq (Fin n) ℚ) none : ℚ) = (-1 : ℤ) := by
            simpa [ratVec, LinEq.lit] using this
          exact_mod_cast hq
        have h1 : ∀ i : Fin n, clearVec (LinEq.lit v true : LinEq (Fin n) ℚ) (some i) =
            if i = v then 1 else 0 := fun i => by
          have := clearVec_cast_eq (LinEq.lit v true : LinEq (Fin n) ℚ) (some i)
          rw [hden] at this
          have hq : (clearVec (LinEq.lit v true : LinEq (Fin n) ℚ) (some i) : ℚ) =
              ((if i = v then (1 : ℤ) else 0) : ℚ) := by
            by_cases hiv : i = v
            · subst hiv; simpa [ratVec, LinEq.lit] using this
            · simpa [ratVec, LinEq.lit, Finsupp.single_apply, Ne.symm hiv, hiv] using this
          exact_mod_cast hq
        unfold evalIntModP
        rw [h0]
        rw [Finset.sum_eq_single v]
        · simp [h1 v, hv]
        · intro i _ hne; simp [h1 i, hne]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
    · exact hB p hple hnd D hD'
  | @tautZero ls₀ hls₀ ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    refine ⟨B, hBpos, hBlt.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)),
      fun p _ hple hnd D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      have h0 : ∀ k, clearVec (0 : LinEq (Fin n) ℚ) k = 0 := fun k => by
        have := clearVec_cast_eq (0 : LinEq (Fin n) ℚ) k
        have hq : (clearVec (0 : LinEq (Fin n) ℚ) k : ℚ) = 0 := by
          cases k <;> simpa [ratVec] using this
        exact_mod_cast hq
      simp [evalIntModP, h0]
    · exact hB p hple hnd D hD'
  | @linComb ls₀ α β C₁ C₂ e₁ e₂ hls₀ h1 h2 ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    obtain ⟨d, hdpos, hdlt, hd⟩ := exists_cramer_pivot (e₁ := e₁) (e₂ := e₂) α β
    have he1_le : linEqBitSize e₁ ≤ S := by
      have hC1 : linClauseBitSize (insert e₁ C₁) ≤ proofBitSize ls₀ :=
        List.le_sum_of_mem (List.mem_map_of_mem h1)
      have he1 : linEqBitSize e₁ ≤ linClauseBitSize (insert e₁ C₁) := by
        unfold linClauseBitSize
        have := Finset.single_le_sum (f := linEqBitSize) (fun _ _ => Nat.zero_le _)
          (Finset.mem_insert_self e₁ C₁)
        omega
      omega
    have he2_le : linEqBitSize e₂ ≤ S := by
      have hC2 : linClauseBitSize (insert e₂ C₂) ≤ proofBitSize ls₀ :=
        List.le_sum_of_mem (List.mem_map_of_mem h2)
      have he2 : linEqBitSize e₂ ≤ linClauseBitSize (insert e₂ C₂) := by
        unfold linClauseBitSize
        have := Finset.single_le_sum (f := linEqBitSize) (fun _ _ => Nat.zero_le _)
          (Finset.mem_insert_self e₂ C₂)
        omega
      omega
    refine ⟨B * d, Nat.mul_pos hBpos hdpos, ?_, fun p _ hple hnd D hD => ?_⟩
    · have hdlt' : d < 2 ^ (1 + 2 * S) :=
        hdlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : B * d < 2 ^ (ls₀.length * (1 + 2 * S) + 1) * 2 ^ (1 + 2 * S) :=
        Nat.mul_lt_mul_of_lt_of_le' hBlt hdlt'.le (by positivity)
      rw [← pow_add] at hmul
      rw [List.length_cons, Nat.succ_mul]
      have hexp : ls₀.length * (1 + 2 * S) + 1 + (1 + 2 * S) =
          ls₀.length * (1 + 2 * S) + (1 + 2 * S) + 1 := by omega
      rwa [hexp] at hmul
    · have hp : p.Prime := Fact.out
      have hndB : ¬ (p ∣ B) := fun h => hnd (dvd_mul_of_dvd_left h d)
      have hndd : ¬ (p ∣ d) := fun h => hnd (dvd_mul_of_dvd_right h B)
      rcases List.mem_cons.mp hD with rfl | hD'
      · obtain ⟨a₁, ha₁, hha₁⟩ := hB p hple hndB _ h1
        obtain ⟨a₂, ha₂, hha₂⟩ := hB p hple hndB _ h2
        rcases Finset.mem_insert.mp ha₁ with rfl | hC₁
        · rcases Finset.mem_insert.mp ha₂ with rfl | hC₂
          · exact ⟨α • a₁ + β • a₂, Finset.mem_insert_self _ _,
              hd p hndd (bvpModPAssign n p) hha₁ hha₂⟩
          · exact ⟨a₂, Finset.mem_insert_of_mem (Finset.mem_union_right C₁ hC₂), hha₂⟩
        · exact ⟨a₁, Finset.mem_insert_of_mem (Finset.mem_union_left C₂ hC₁), hha₁⟩
      · exact hB p hple hndB D hD'
  | @simplify ls₀ C c hc hls₀ hmem ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    have hc_le : ratBitLen c ≤ S := by
      have hC : linClauseBitSize (insert (LinEq.ofConst c) C) ≤ proofBitSize ls₀ :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      have he : linEqBitSize (LinEq.ofConst c : LinEq (Fin n) ℚ) ≤
          linClauseBitSize (insert (LinEq.ofConst c) C) := by
        unfold linClauseBitSize
        have := Finset.single_le_sum (f := linEqBitSize) (fun _ _ => Nat.zero_le _)
          (Finset.mem_insert_self (LinEq.ofConst c) C)
        omega
      have hrc : ratBitLen c ≤ linEqBitSize (LinEq.ofConst c : LinEq (Fin n) ℚ) := by
        simp [linEqBitSize, LinEq.ofConst]
      omega
    have hnum_pos : 0 < c.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)
    refine ⟨B * c.num.natAbs, Nat.mul_pos hBpos hnum_pos, ?_, fun p _ hple hnd D hD => ?_⟩
    · have hclt : c.num.natAbs < 2 ^ (1 + 2 * S) :=
        (num_lt_two_pow_ratBitLen c).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : B * c.num.natAbs < 2 ^ (ls₀.length * (1 + 2 * S) + 1) * 2 ^ (1 + 2 * S) :=
        Nat.mul_lt_mul_of_lt_of_le' hBlt hclt.le (by positivity)
      rw [← pow_add] at hmul
      rw [List.length_cons, Nat.succ_mul]
      have hexp : ls₀.length * (1 + 2 * S) + 1 + (1 + 2 * S) =
          ls₀.length * (1 + 2 * S) + (1 + 2 * S) + 1 := by omega
      rwa [hexp] at hmul
    · have hndB : ¬ (p ∣ B) := fun h => hnd (dvd_mul_of_dvd_left h _)
      have hndc : ¬ (p ∣ c.num.natAbs) := fun h => hnd (dvd_mul_of_dvd_right h B)
      rcases List.mem_cons.mp hD with rfl | hD'
      · obtain ⟨a, ha, hha⟩ := hB p hple hndB _ hmem
        rcases Finset.mem_insert.mp ha with rfl | hC
        · exfalso
          have hev : evalIntModP p (bvpModPAssign n p)
              (clearVec (LinEq.ofConst c : LinEq (Fin n) ℚ)) = (c.num : ZMod p) := by
            simp [evalIntModP, clearVec, LinEq.ofConst]
          rw [hev] at hha
          exact hndc (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd c.num p).mp hha))
        · exact ⟨a, hC, hha⟩
      · exact hB p hple hndB D hD'
  | @weaken ls₀ C D' hls₀ hmem hsub ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    refine ⟨B, hBpos, hBlt.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)),
      fun p _ hple hnd D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · obtain ⟨e, he, hhe⟩ := hB p hple hnd C hmem
      exact ⟨e, hsub he, hhe⟩
    · exact hB p hple hnd D hD'
  | @scaleContract ls₀ C e γ hγ hls₀ hmem ih =>
    intro hS
    have hS₀ : proofBitSize ls₀ ≤ S := by rw [proofBitSize_cons] at hS; omega
    obtain ⟨B, hBpos, hBlt, hB⟩ := ih hS₀
    have hγne : γ ≠ 0 := fun h0 => by
      have := hγ 1 (by simp [h0])
      exact one_ne_zero this
    obtain ⟨d, hdpos, hdlt, hd⟩ := exists_scale_pivot (e := e) hγne
    have hge_le : linEqBitSize (γ • e) ≤ S := by
      have hC : linClauseBitSize (insert (γ • e) C) ≤ proofBitSize ls₀ :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      have he : linEqBitSize (γ • e) ≤ linClauseBitSize (insert (γ • e) C) := by
        unfold linClauseBitSize
        have := Finset.single_le_sum (f := linEqBitSize) (fun _ _ => Nat.zero_le _)
          (Finset.mem_insert_self (γ • e) C)
        omega
      omega
    refine ⟨B * d, Nat.mul_pos hBpos hdpos, ?_, fun p _ hple hnd D hD => ?_⟩
    · have hdlt' : d < 2 ^ (1 + 2 * S) :=
        hdlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : B * d < 2 ^ (ls₀.length * (1 + 2 * S) + 1) * 2 ^ (1 + 2 * S) :=
        Nat.mul_lt_mul_of_lt_of_le' hBlt hdlt'.le (by positivity)
      rw [← pow_add] at hmul
      rw [List.length_cons, Nat.succ_mul]
      have hexp : ls₀.length * (1 + 2 * S) + 1 + (1 + 2 * S) =
          ls₀.length * (1 + 2 * S) + (1 + 2 * S) + 1 := by omega
      rwa [hexp] at hmul
    · have hndB : ¬ (p ∣ B) := fun h => hnd (dvd_mul_of_dvd_left h d)
      have hndd : ¬ (p ∣ d) := fun h => hnd (dvd_mul_of_dvd_right h B)
      rcases List.mem_cons.mp hD with rfl | hD'
      · obtain ⟨a, ha, hha⟩ := hB p hple hndB _ hmem
        rcases Finset.mem_insert.mp ha with rfl | hC
        · exact ⟨e, Finset.mem_insert_self _ _, hd p hndd (bvpModPAssign n p) hha⟩
        · exact ⟨a, Finset.mem_insert_of_mem hC, hha⟩
      · exact hB p hple hndB D hD'

/-- Elementary primorial lower bound via `Nat.two_pow_sub_one_le_three_mul_card_primes`
(`CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean`): if every prime
`p ∈ [2 ^ (n - 1), 2 ^ n)` divides `B` (`0 < B < 2 ^ E`, `2 ≤ n`), then `2 ^ (n - 1) ≤ 6 * E`. -/
private theorem two_pow_sub_one_le_six_mul_of_forall_prime_dvd {n B E : ℕ} (hn : 2 ≤ n)
    (hBpos : 0 < B) (hBlt : B < 2 ^ E)
    (hdvd : ∀ p : ℕ, p.Prime → p ≤ 2 ^ n → p ∣ B) :
    2 ^ (n - 1) ≤ 6 * E := by
  let P : Finset ℕ := (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p) ∣ B := by
    refine Finset.prod_primes_dvd B (fun p hp => (Finset.mem_filter.mp hp).2.prime) fun p hp => ?_
    obtain ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact hdvd p hpr (Finset.mem_Ico.mp hIco).2.le
  have hprod_le : ∏ p ∈ P, p ≤ B := Nat.le_of_dvd hBpos hprod_dvd
  have hpow_le_prod : (2 ^ (n - 1)) ^ P.card ≤ ∏ p ∈ P, p := by
    calc (2 ^ (n - 1)) ^ P.card = ∏ _p ∈ P, 2 ^ (n - 1) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ ((n - 1) * P.card) < 2 ^ E := by
    rw [pow_mul]
    exact hpow_le_prod.trans_lt (hprod_le.trans_lt hBlt)
  have hexp : (n - 1) * P.card < E := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2pow
  have hprime := Nat.two_pow_sub_one_le_three_mul_card_primes (by omega : 1 < n)
  have h1 : (n - 1) * 2 ^ (n - 1) ≤ (n - 1) * (3 * n * P.card) :=
    Nat.mul_le_mul_left (n - 1) hprime
  have h2 : (n - 1) * (3 * n * P.card) = 3 * n * ((n - 1) * P.card) := by ring
  have h3 : 3 * n * ((n - 1) * P.card) ≤ 3 * n * E := Nat.mul_le_mul_left _ hexp.le
  have h4 : n * 2 ^ (n - 1) ≤ 2 * ((n - 1) * 2 ^ (n - 1)) := by
    have : n ≤ 2 * (n - 1) := by omega
    calc n * 2 ^ (n - 1) ≤ (2 * (n - 1)) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ this
      _ = 2 * ((n - 1) * 2 ^ (n - 1)) := by ring
  have h5 : n * 2 ^ (n - 1) ≤ n * (6 * E) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-- **Part–Tzameret Exponential DAG-Like `Res(lin_ℚ)` Subset-Sum Lower Bound**
[PartTzameret2020], formalized in Cook–Reckhow binary proof size via a mod-`p` / bad-prime-product
proof: for **every `n ≥ 2`** and every canonical `Res(lin_ℚ)` refutation `ls` of
`1 + ∑_{i=0}^{n-1} 2^i x_i = 0` (`ResLin.IsProof`, with `Finset` contraction, syntactic weakening,
`tautZero`, `scaleContract`, and `simplify`),
`2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2` (so `proofBitSize ls = Ω(2 ^ (n / 2))`). -/
theorem two_pow_le_bitSize_sq_bvp {n : ℕ} (hn : 2 ≤ n) {ls : List (LinClause (Fin n) ℚ)}
    (hls : IsProof (bvpClauses n) ls) (hbot : (∅ : LinClause (Fin n) ℚ) ∈ ls) :
    2 ^ (n - 1) ≤ 24 * (proofBitSize ls) ^ 2 := by
  obtain ⟨B, hBpos, hBlt, hB⟩ := exists_badProd_unannotated hls
  have hdvd : ∀ p : ℕ, p.Prime → p ≤ 2 ^ n → p ∣ B := by
    intro p hp hple
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnd
    obtain ⟨e, he, -⟩ := hB p hple hnd ∅ hbot
    exact absurd he (Finset.notMem_empty e)
  have h6 := two_pow_sub_one_le_six_mul_of_forall_prime_dvd hn hBpos hBlt hdvd
  have hlen := length_le_proofBitSize ls
  have hS1 : 1 ≤ proofBitSize ls := by
    have : 0 < ls.length := List.length_pos_of_mem hbot
    omega
  have hbound : ls.length * (1 + 2 * proofBitSize ls) + 1 ≤ 4 * (proofBitSize ls) ^ 2 := by
    have h1 : ls.length * (1 + 2 * proofBitSize ls) ≤
        proofBitSize ls * (1 + 2 * proofBitSize ls) := Nat.mul_le_mul_right _ hlen
    nlinarith
  omega

/-- **Explicit `O(n)`-line, `O(n ^ 3)`-bit Cutting Planes refutation of `BVP_0(n)`:**
encoding `1 + ∑_{i < n} 2^i x_i = 0` as the two inequalities `∑ 2^i x_i ≥ -1` and
`-∑ 2^i x_i ≥ 1` (`bvpIneqs n`), adding `2^i * (x_i ≥ 0)` for `i = 0, …, n - 1` cancels every
variable and yields `0 ≥ 1` (`Ineq.contra`) in `3 * n + 1` lines and `O(n ^ 3)` total bit-size. -/
@[expose] noncomputable def bvpNegIneq (n : ℕ) : Ineq (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => -((2 : ℤ) ^ i.val), 1⟩

/-- The positive half `∑_{i < n} 2^i x_i ≥ -1` of the Cutting Planes encoding of `BVP_0(n)`. -/
@[expose] noncomputable def bvpPosIneq (n : ℕ) : Ineq (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => (2 : ℤ) ^ i.val, -1⟩

/-- The pair of Cutting Planes inequalities encoding `1 + ∑_{i < n} 2^i x_i = 0`. -/
@[expose] noncomputable def bvpIneqs (n : ℕ) : Set (Ineq (Fin n)) :=
  {bvpNegIneq n, bvpPosIneq n}

theorem refutableInBitSize_bvp (n : ℕ) :
    CuttingPlanes.RefutableInBitSize (bvpIneqs n) ((3 * n + 1) * ((n + 1) * (n + 2))) := by
  let partIneq (k : ℕ) : Ineq (Fin n) :=
    ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n => if i.val < k then 0 else -((2 : ℤ) ^ i.val), 1⟩
  have hbuild : ∀ (k : ℕ), k ≤ n →
      ∃ ls : List (Ineq (Fin n)),
        CuttingPlanes.IsProof (bvpIneqs n) ls ∧ partIneq k ∈ ls ∧ ls.length ≤ 3 * k + 1 ∧
        CuttingPlanes.maxWeight ls ≤ 2 ^ n := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : partIneq 0 = bvpNegIneq n := by
        ext i <;> simp [partIneq, bvpNegIneq, Finsupp.equivFunOnFinite]
      have hW : (bvpNegIneq n).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simpa [bvpNegIneq] using Nat.one_le_two_pow⟩
        simp only [bvpNegIneq, Finsupp.equivFunOnFinite_symm_apply_apply, Int.natAbs_neg,
          Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
        exact Nat.pow_le_pow_right (by omega) i.isLt.le
      refine ⟨[bvpNegIneq n], CuttingPlanes.IsProof.nil.hyp (by simp [bvpIneqs]),
        by rw [heq]; exact List.mem_cons_self, le_rfl, ?_⟩
      simpa using hW
    | succ k ih =>
      intro hk
      obtain ⟨ls, hls, hm, hlen, hW⟩ := ih (by omega)
      let i₀ : Fin n := ⟨k, by omega⟩
      have h1 := hls.nonneg i₀
      have h2 := h1.smul (2 ^ k) (Nat.pow_pos (by omega)) List.mem_cons_self
      have h3 := h2.add (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) List.mem_cons_self
      have hadd : partIneq k + (2 ^ k) • Ineq.nonneg i₀ = partIneq (k + 1) := by
        ext i
        · simp only [partIneq, Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_nonneg,
            Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
            Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.single_apply]
          by_cases hik : i.val < k
          · have hne : i₀ ≠ i := fun h => by subst h; simp [i₀] at hik
            simp [hik, hne, show i.val < k + 1 by omega]
          · by_cases heq : i = i₀
            · subst heq; simp [i₀]
            · have hne : i₀ ≠ i := fun h => heq h.symm
              have hnot : ¬ i.val < k + 1 := by
                have : i.val ≠ k := fun h => heq (Fin.ext h)
                omega
              simp [hik, hne, hnot]
        · simp [partIneq]
      rw [hadd] at h3
      refine ⟨_, h3, List.mem_cons_self, by simp only [List.length_cons]; omega, ?_⟩
      rw [CuttingPlanes.maxWeight_cons, CuttingPlanes.maxWeight_cons, CuttingPlanes.maxWeight_cons]
      have hW_p : (partIneq (k + 1)).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simpa [partIneq] using Nat.one_le_two_pow⟩
        simp only [partIneq, Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs
        · simp
        · simp only [Int.natAbs_neg, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
          exact Nat.pow_le_pow_right (by omega) i.isLt.le
      have hW_s : ((2 ^ k) • Ineq.nonneg i₀).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_nsmul]
        have : (Ineq.nonneg i₀).maxWeight = 1 := by
          rw [Ineq.maxWeight, Ineq.bound_nonneg]; simp [Ineq.maxCoeff, Ineq.coeff_nonneg]
        rw [this, mul_one]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hW_nn : (Ineq.nonneg i₀).maxWeight ≤ 2 ^ n := by
        rw [Ineq.maxWeight_le_iff]
        refine ⟨fun i => ?_, by simp⟩
        rw [Ineq.coeff_nonneg, Finsupp.single_apply]
        split_ifs
        · simpa using Nat.one_le_two_pow
        · simp
      exact max_le hW_p (max_le hW_s (max_le hW_nn hW))
  obtain ⟨ls, hls, hm, hlen, hW⟩ := hbuild n le_rfl
  have hcontra : partIneq n = Ineq.contra := by
    ext i
    · simp [partIneq]
    · rfl
  rw [hcontra] at hm
  refine ⟨ls, hls, hm, ?_⟩
  have hbs := CuttingPlanes.bitSize_le_of_bounds (CuttingPlanes.maxSupport_le_fintype ls) hW
  rw [Fintype.card_fin, Nat.log_pow (by omega : 1 < 2)] at hbs
  exact hbs.trans (Nat.mul_le_mul_right _ hlen)

/-- **Unconditional Cook–Reckhow Bit-Size Non-Simulation `CP ≰ Res(lin_ℚ)` on `BVP_0(n)`:**
Cutting Planes refutes `BVP_0(n)` in `O(n ^ 3)` bit-size, while every DAG-like `Res(lin_ℚ)`
refutation requires `Ω(2 ^ (n / 2))` Cook–Reckhow bit-size [PartTzameret2020]—no
`PolynomiallyBounded` function simulates Cutting Planes bit-size in `Res(lin_ℚ)` bit-size. -/
theorem not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ n ≥ 2, ∀ B, CuttingPlanes.RefutableInBitSize (bvpIneqs n) B →
        ∃ ls : List (LinClause (Fin n) ℚ),
          IsProof (bvpClauses n) ls ∧ (∅ : LinClause (Fin n) ℚ) ∈ ls ∧ proofBitSize ls ≤ f B := by
  rintro ⟨f, hf, hsim⟩
  have hg : PolynomiallyBounded fun k =>
      24 * (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 := by
    have harg : PolynomiallyBounded fun k =>
        (3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)) := by fun_prop
    have hf' : PolynomiallyBounded fun k =>
        f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2))) := hf.comp harg
    fun_prop
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  let n := k + 2
  obtain ⟨ls, hls, hbot, hsz⟩ := hsim n (by omega) _ (refutableInBitSize_bvp n)
  have hlb := two_pow_le_bitSize_sq_bvp (by omega : 2 ≤ n) hls hbot
  have h1 : 2 ^ (k + 1) ≤
      24 * (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 := by
    have : (proofBitSize ls) ^ 2 ≤
        (f ((3 * (k + 2) + 1) * (((k + 2) + 1) * ((k + 2) + 2)))) ^ 2 :=
      Nat.pow_le_pow_left hsz 2
    have hn1 : n - 1 = k + 1 := by omega
    rw [hn1] at hlb
    omega
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end SubsetSumModP

end ResLin

end Cslib.Logic.PL
