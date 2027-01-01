/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.ProofSystem.Automatability
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Feasible Interpolation, Restriction Closure, and Weak Automatability

A Cook-Reckhow refutation system `S : ProofSystem encCNF UNSAT` has *feasible interpolation*
(`Cslib.Complexity.ProofSystem.HasFeasibleInterpolation`, [Krajíček][Krajicek1997],
[Pudlák][Pudlak1997]) when every `S`-refutation `π` of a clause-partitioned CNF formula
`P : PartitionedCNF` (arbitrary binary `ℕ` variable indices and arbitrary clause interleaving
between `P.left` and `P.right`) yields a De Morgan Boolean circuit over the occurring shared
variables `P.sharedVars` computing a Craig interpolant (`PartitionedCNF.IsInterpolant`) of gate
count polynomial in `|encCNF P.toCNF| + |π|`. It has *polynomial-time interpolation*
(`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation`) when the serialized gate-list code
(`Boolean.encCode`) of such an interpolant circuit is extracted uniformly in polynomial time from
`(P, π)` under `encProd encPartitionedCNF encBits` (where
`|encPartitionedCNF P| ≤ 5 * |encCNF P.toCNF|`, preventing any unary padding leak). Polynomial-time
interpolation implies feasible interpolation
(`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.hasFeasibleInterpolation`); simulation
transfers feasible interpolation downward
(`Cslib.Complexity.ProofSystem.HasFeasibleInterpolation.of_simulates`), and p-simulation transfers
polynomial-time interpolation downward
(`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.of_pSimulates`).

A proof system `S` is *closed under restrictions*
(`Cslib.Complexity.ProofSystem.ClosedUnderRestrictions`) when there is a fixed polynomial `p` such
that for every partial assignment `ρ : ℕ → Option Bool` and every `S`-proof `π`, there exists an
`S`-proof `π'` of `(S π).restrictBy ρ` of length at most `p(|π|)`. **Weak automatability implies
feasible interpolation**
(`Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation`, extending the
automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]): every weakly automatable proof
system closed under restrictions admits polynomial-time (and hence feasible) interpolation. Fixing
all shared and `P.right`-private variables according to a model `σ` of `P.right` eliminates every
clause of `P.right` in place (regardless of clause interleaving) and leaves `P.left` restricted on
`P.sharedVars` with a proof of length at most `p(|π|)`, so the `PromiseP` separator for
`S.canonicalPair` separates `P.left`-satisfiable from `P.right`-satisfiable shared assignments and
compiles into a polynomial-size De Morgan circuit over `Fin P.sharedVars.length` via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.

The module also retains `SplitCNFInstance` (with binary `shared : encNat` exclusive index bound and
the fixed `splitVarToNat` / `left ++ right` layout) for structured split-variable consumers such as
monotone resolution extraction.

## Main definitions

* `Cslib.Complexity.PartitionedCNF`, `Cslib.Complexity.encPartitionedCNF`,
  `Cslib.Complexity.PartitionedCNF.toCNF`, `Cslib.Complexity.PartitionedCNF.left`,
  `Cslib.Complexity.PartitionedCNF.right`, `Cslib.Complexity.PartitionedCNF.sharedVars`,
  `Cslib.Complexity.PartitionedCNF.IsInterpolant`, `Cslib.Complexity.PartitionedCNF.classifyVar`:
  clause-partitioned CNF formulas over `ℕ` with arbitrary variable numbering and clause order,
  encoded in linear bit length `≤ 5 * |encCNF P.toCNF|`.
* `Cslib.Complexity.SplitCNFInstance.splitVarToNat`,
  `Cslib.Complexity.SplitCNFInstance.natToSplitVar`: polynomial-time bijection between split
  variables `ℕ ⊕ (ℕ ⊕ ℕ)` and `ℕ`.
* `Cslib.Complexity.SplitCNFInstance`, `Cslib.Complexity.encSplitHalfCNF`,
  `Cslib.Complexity.encSplitCNF`: structured split CNF pairs `(shared, left, right)` with binary
  exclusive index bound `shared`, `SharedBounded`, and `toCNF`.
* `Cslib.Complexity.ProofSystem.ClosedUnderRestrictions`: polynomial-size closure of a
  Cook-Reckhow refutation system under arbitrary partial assignments `ρ : ℕ → Option Bool`.
* `Cslib.Complexity.ProofSystem.HasFeasibleInterpolation`,
  `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation`: non-uniform and uniform feasible
  interpolation for Cook-Reckhow refutation systems [Krajicek1997], [Pudlak1997],
  [BonetPitassiRaz2000].

## Main results

* `Cslib.Complexity.PartitionedCNF.length_encPartitionedCNF_le`: linear encoding bound
  `(encPartitionedCNF P).length ≤ 5 * (encCNF P.toCNF).length`.
* `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.hasFeasibleInterpolation`,
  `Cslib.Complexity.ProofSystem.HasFeasibleInterpolation.of_simulates`,
  `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.of_pSimulates`: hierarchy and simulation
  transfer of feasible interpolation.
* `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation`,
  `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasFeasibleInterpolation`: reducing
  polynomial-time and feasible interpolation to weak automatability under
  `ClosedUnderRestrictions` (extending the automatizable case
  [BonetPitassiRaz2000, Section 1.1, Theorem 1.1 (p. 1941)] via [Pudlak2003] and
  [AtseriasBonet2004]).

## References

* [A. Atserias, M. L. Bonet, *On the automatizability of resolution and related propositional
  proof systems*][AtseriasBonet2004]
* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege
  systems*, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [P. Pudlák, *On reducibility and symmetry of disjoint NP pairs*][Pudlak2003]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Split CNF instances and polynomial-time variable bijection `ℕ ⊕ (ℕ ⊕ ℕ) ≃ ℕ` -/

/-- Framed list encoding of one side `CNF (ℕ ⊕ ℕ)` of a split CNF instance: clauses are delimited
lists of `(var, polarity)` pairs where both shared (`.inl`) and side-private (`.inr`) variable
indices are encoded in binary via `encNat`. -/
abbrev encSplitHalfCNF : CNF (ℕ ⊕ ℕ) ↪ List Bool :=
  encCNFOver (encSum encNat encNat)

/-- A structured split CNF instance `(shared, left, right)` for propositional interpolation:
`shared` is an exclusive upper bound on shared variable indices (`i < shared`, encoded in binary
via `encNat` in `encSplitCNF`), while `left` (`A(x, y)`) and `right` (`B(x, z)`) are CNF formulas
over shared `ℕ` and side-private `ℕ` variables combined into `CNF ℕ` via the fixed `splitVarToNat`
numbering and `left ++ right` clause order (`SplitCNFInstance.toCNF`). For arbitrary variable
numbering and arbitrary clause interleaving without index bounds, use `PartitionedCNF`. -/
@[ext]
structure SplitCNFInstance where
  /-- Exclusive upper bound on occurring shared variable indices (`i < shared`). -/
  shared : ℕ
  /-- Left CNF formula `A(x, y)` over shared `ℕ` and `A`-private `ℕ`. -/
  left : CNF (ℕ ⊕ ℕ)
  /-- Right CNF formula `B(x, z)` over shared `ℕ` and `B`-private `ℕ`. -/
  right : CNF (ℕ ⊕ ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SplitCNFInstance`, with `shared` in binary (`encNat`) and both
half-formulas under `encSplitHalfCNF`. -/
enc_structure encSplitCNF : SplitCNFInstance where
  shared : encNat,
  left : encSplitHalfCNF,
  right : encSplitHalfCNF

attribute [fun_prop] encSplitCNF_shared_polyTime encSplitCNF_left_polyTime
  encSplitCNF_right_polyTime encSplitCNF_mk_polyTime

namespace SplitCNFInstance

/-- Encodes split variables `ℕ ⊕ (ℕ ⊕ ℕ)` into `ℕ`: shared `.inl i ↦ 2 * i`, left-private
`.inr (.inl j) ↦ 4 * j + 1`, and right-private `.inr (.inr k) ↦ 4 * k + 3`. -/
@[expose] def splitVarToNat : ℕ ⊕ (ℕ ⊕ ℕ) → ℕ
  | .inl i => 2 * i
  | .inr (.inl j) => 4 * j + 1
  | .inr (.inr k) => 4 * k + 3

/-- Inverse of `splitVarToNat`, inspecting the two low-order bits via bitwise AND and right
shifts. -/
@[expose] def natToSplitVar (m : ℕ) : ℕ ⊕ (ℕ ⊕ ℕ) :=
  if decide (m &&& 1 = 0) then .inl (m >>> 1)
  else if decide ((m >>> 1) &&& 1 = 0) then .inr (.inl (m >>> 2))
  else .inr (.inr (m >>> 2))

@[simp]
theorem natToSplitVar_splitVarToNat (v : ℕ ⊕ (ℕ ⊕ ℕ)) :
    natToSplitVar (splitVarToNat v) = v := by
  rcases v with i | (j | k) <;>
    simp only [splitVarToNat, natToSplitVar, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  · have h0 : 2 * i % 2 = 0 := by omega
    have h1 : 2 * i / 2 ^ 1 = i := by omega
    simp only [h0, decide_true, ↓reduceIte, h1]
  · have h0 : (4 * j + 1) % 2 = 1 := by omega
    have h1 : (4 * j + 1) / 2 ^ 1 % 2 = 0 := by omega
    have h2 : (4 * j + 1) / 2 ^ 2 = j := by omega
    simp only [h0, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, h1, decide_true, h2]
  · have h0 : (4 * k + 3) % 2 = 1 := by omega
    have h1 : (4 * k + 3) / 2 ^ 1 % 2 = 1 := by omega
    have h2 : (4 * k + 3) / 2 ^ 2 = k := by omega
    simp only [h0, h1, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, h2]

@[simp]
theorem splitVarToNat_natToSplitVar (m : ℕ) :
    splitVarToNat (natToSplitVar m) = m := by
  simp only [natToSplitVar, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  split_ifs with h0 h1 <;> rw [decide_eq_true_eq] at * <;> simp only [splitVarToNat] <;> omega

theorem splitVarToNat_injective : Function.Injective splitVarToNat :=
  Function.LeftInverse.injective natToSplitVar_splitVarToNat

theorem natToSplitVar_injective : Function.Injective natToSplitVar :=
  Function.LeftInverse.injective splitVarToNat_natToSplitVar

/-- Encoding of a split-variable type `ℕ ⊕ (ℕ ⊕ ℕ)`, with binary `encNat` indices in each tag. -/
abbrev encSplitVar : (ℕ ⊕ (ℕ ⊕ ℕ)) ↪ List Bool :=
  encSum encNat (encSum encNat encNat)

@[fun_prop]
theorem computableInPolyTime_natToSplitVar :
    ComputableInPolyTime natToSplitVar encNat encSplitVar := by
  unfold natToSplitVar
  fun_prop

/-- Every shared variable `.inl i` occurring in `I.left` or `I.right` satisfies `i < I.shared`. -/
@[expose] def SharedBounded (I : SplitCNFInstance) : Prop :=
  (∀ d ∈ I.left, ∀ i b, (.inl i, b) ∈ d → i < I.shared) ∧
    ∀ d ∈ I.right, ∀ i b, (.inl i, b) ∈ d → i < I.shared

/-- The combined CNF formula `(I.left.appendShared I.right)` relabelled into `CNF ℕ` via
`splitVarToNat`. -/
@[expose] def toCNF (I : SplitCNFInstance) : CNF ℕ :=
  (I.left.appendShared I.right).relabel splitVarToNat

/-- `I.toCNF` is satisfiable iff `I.left.appendShared I.right` is satisfiable. -/
theorem toCNF_mem_SAT_iff (I : SplitCNFInstance) :
    I.toCNF ∈ SAT ↔ (I.left.appendShared I.right).Satisfiable :=
  CNF.satisfiable_relabel splitVarToNat_injective _

end SplitCNFInstance

/-! ### Arbitrary clause-partitioned CNF formulas over `ℕ` -/

/-- A CNF formula over `ℕ` whose clauses are partitioned into a left side (`true`) and a right
side (`false`), supporting arbitrary binary variable indices and arbitrary clause interleaving. -/
@[ext]
structure PartitionedCNF where
  /-- Tagged clauses `(c, side)`: `side = true` places `c` in `left`, and `side = false` places
  `c` in `right`. -/
  clauses : List (Clause ℕ × Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `PartitionedCNF`: a framed list of `(clause, side)` pairs with clauses
encoded under `encClause encNat` (binary variable indices) and sides under `encBool`. Its bit
length is bounded linearly by `5 * (encCNF P.toCNF).length`. -/
enc_structure encPartitionedCNF : PartitionedCNF where
  clauses : (encList (encProd (encClause encNat) encBool))

attribute [fun_prop] encPartitionedCNF_clauses_polyTime encPartitionedCNF_mk_polyTime

namespace PartitionedCNF

/-- The underlying combined CNF formula `P.clauses.map Prod.fst`, preserving exact clause order. -/
@[expose] def toCNF (P : PartitionedCNF) : CNF ℕ :=
  P.clauses.map Prod.fst

/-- The left subformula consisting of clauses tagged `true`, in their original relative order. -/
@[expose] def left (P : PartitionedCNF) : CNF ℕ :=
  (P.clauses.filter fun p => p.2).map Prod.fst

/-- The right subformula consisting of clauses tagged `false`, in their original relative order. -/
@[expose] def right (P : PartitionedCNF) : CNF ℕ :=
  (P.clauses.filter fun p => !p.2).map Prod.fst

/-- The deduplicated list of shared variables occurring in both `P.left` and `P.right`, in order of
first occurrence in `P.left`. -/
@[expose] def sharedVars (P : PartitionedCNF) : List ℕ :=
  P.left.distinctVars.filter fun v => decide (v ∈ P.right.vars)

/-- A Boolean function `f : (Fin P.sharedVars.length → Bool) → Bool` of the shared variables
`P.sharedVars` is a Craig interpolant of `P` when it outputs `true` on the shared-variable
restriction `fun i => σ P.sharedVars[i]` of every assignment `σ` satisfying `P.left` and `false`
on that of every assignment `σ` satisfying `P.right`. -/
@[expose] def IsInterpolant (P : PartitionedCNF)
    (f : (Fin P.sharedVars.length → Bool) → Bool) : Prop :=
  (∀ σ : ℕ → Bool, P.left.eval σ = true → f (fun i => σ P.sharedVars[i]) = true) ∧
    ∀ σ : ℕ → Bool, P.right.eval σ = true → f (fun i => σ P.sharedVars[i]) = false

/-- Injective classification of variables `v : ℕ` into shared indices (`< P.sharedVars.length`),
`P.left`-private variables, and `P.right`-private (or unused) variables. -/
@[expose] def classifyVar (P : PartitionedCNF) (v : ℕ) : ℕ ⊕ (ℕ ⊕ ℕ) :=
  if decide (v ∈ P.left.vars) then
    if decide (v ∈ P.right.vars) then .inl (P.sharedVars.idxOf v)
    else .inr (.inl v)
  else .inr (.inr v)

/-- A clause lies in `P.toCNF` iff it lies in `P.left` or `P.right`. -/
@[simp]
theorem mem_toCNF_iff {P : PartitionedCNF} {c : Clause ℕ} :
    c ∈ P.toCNF ↔ c ∈ P.left ∨ c ∈ P.right := by
  simp only [toCNF, left, right, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨d, b⟩, hmem, rfl⟩
    cases b
    · exact Or.inr ⟨⟨d, false⟩, ⟨hmem, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨d, true⟩, ⟨hmem, rfl⟩, rfl⟩
  · rintro (⟨p, ⟨hmem, _⟩, rfl⟩ | ⟨p, ⟨hmem, _⟩, rfl⟩)
    · exact ⟨p, hmem, rfl⟩
    · exact ⟨p, hmem, rfl⟩

/-- A variable lies in `P.sharedVars` iff it occurs in both `P.left` and `P.right`. -/
@[simp]
theorem mem_sharedVars {P : PartitionedCNF} {v : ℕ} :
    v ∈ P.sharedVars ↔ v ∈ P.left.vars ∧ v ∈ P.right.vars := by
  simp only [sharedVars, List.mem_filter, CNF.mem_distinctVars, decide_eq_true_eq]

/-- `P.sharedVars` contains no duplicate variables. -/
theorem nodup_sharedVars (P : PartitionedCNF) : P.sharedVars.Nodup :=
  P.left.nodup_distinctVars.filter _

/-- Every shared output `.inl i` of `P.classifyVar` satisfies `i < P.sharedVars.length`. -/
theorem classifyVar_eq_inl_lt {P : PartitionedCNF} {v i : ℕ} (h : P.classifyVar v = .inl i) :
    i < P.sharedVars.length := by
  unfold classifyVar at h
  split_ifs at h with hL hR
  rw [decide_eq_true_eq] at hL hR
  have hmem : v ∈ P.sharedVars := mem_sharedVars.2 ⟨hL, hR⟩
  cases h
  exact List.idxOf_lt_length_of_mem hmem

/-- `P.classifyVar` is injective on all of `ℕ`. -/
theorem classifyVar_injective (P : PartitionedCNF) : Function.Injective P.classifyVar := by
  intro v₁ v₂ h
  unfold classifyVar at h
  split_ifs at h with hL₁ hR₁ hL₂ hR₂ hL₂' hR₂' <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact (List.idxOf_inj (mem_sharedVars.2
      ⟨of_decide_eq_true hL₁, of_decide_eq_true hR₁⟩)).1 h
  · exact h
  · exact h

/-- `P.toCNF` is satisfiable iff `P.left` and `P.right` share a common satisfying assignment. -/
theorem toCNF_mem_SAT_iff (P : PartitionedCNF) :
    P.toCNF ∈ SAT ↔ ∃ σ : ℕ → Bool, P.left.eval σ = true ∧ P.right.eval σ = true := by
  change P.toCNF.Satisfiable ↔ _
  refine ⟨fun ⟨σ, hσ⟩ => ⟨σ, ?_, ?_⟩, fun ⟨σ, hL, hR⟩ => ⟨σ, ?_⟩⟩
  · exact (CNF.eval_eq_true_iff _ _).2 fun c hc =>
      (CNF.eval_eq_true_iff _ _).1 hσ c (mem_toCNF_iff.2 (Or.inl hc))
  · exact (CNF.eval_eq_true_iff _ _).2 fun c hc =>
      (CNF.eval_eq_true_iff _ _).1 hσ c (mem_toCNF_iff.2 (Or.inr hc))
  · exact (CNF.eval_eq_true_iff _ _).2 fun c hc =>
      (mem_toCNF_iff.1 hc).elim ((CNF.eval_eq_true_iff _ _).1 hL c)
        ((CNF.eval_eq_true_iff _ _).1 hR c)

/-- The encoded bit length of `P : PartitionedCNF` is at most `5 * (encCNF P.toCNF).length`,
guaranteeing zero padding overhead relative to `encCNF P.toCNF`. -/
theorem length_encPartitionedCNF_le (P : PartitionedCNF) :
    (encPartitionedCNF P).length ≤ 5 * (encCNF P.toCNF).length := by
  rw [encPartitionedCNF_apply]
  dsimp only [encPartitionedCNFFields, toCNF, encCNF, encClause]
  induction P.clauses with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit,
      encProd_apply, encBool_apply, List.length_singleton] at ih ⊢
    omega

/-- Extracting `P.left` from `P : PartitionedCNF` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_left :
    ComputableInPolyTime PartitionedCNF.left encPartitionedCNF encCNF := by
  unfold PartitionedCNF.left
  realize_ppt

/-- Extracting `P.right` from `P : PartitionedCNF` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_right :
    ComputableInPolyTime PartitionedCNF.right encPartitionedCNF encCNF := by
  unfold PartitionedCNF.right
  realize_ppt

/-- Extracting the deduplicated shared variable list `P.sharedVars` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sharedVars :
    ComputableInPolyTime PartitionedCNF.sharedVars encPartitionedCNF (encList encNat) := by
  unfold PartitionedCNF.sharedVars
  realize_ppt

/-- Classifying any variable `v : ℕ` under `P.classifyVar` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_classifyVar :
    ComputableInPolyTime (fun p : PartitionedCNF × ℕ => p.1.classifyVar p.2)
      (encProd encPartitionedCNF encNat) SplitCNFInstance.encSplitVar := by
  unfold PartitionedCNF.classifyVar
  have hidx : ComputableInPolyTime (fun p : PartitionedCNF × ℕ => p.1.sharedVars.idxOf p.2)
      (encProd encPartitionedCNF encNat) encNat :=
    unary_to_binary.comp (idxOfWithInput (computableInPolyTime_sharedVars.comp (fst _ _))
      (snd _ _))
  realize_ppt

/-- Applying `CNF.restrictBy` under a polynomial-time partial-assignment oracle runs in polynomial
time. -/
private theorem computableInPolyTime_restrictBy {α V : Type} {encA : α ↪ List Bool}
    {encV : V ↪ List Bool} {φ : α → CNF V} {ρ : α → V → Option Bool}
    (hφ : ComputableInPolyTime φ encA (encCNFOver encV))
    (hρ : ComputableInPolyTime (fun p : α × V => ρ p.1 p.2)
      (encProd encA encV) (encOption encBool)) :
    ComputableInPolyTime (fun a => (φ a).restrictBy (ρ a)) encA (encCNFOver encV) := by
  have heq : (fun a => (φ a).restrictBy (ρ a)) = fun a =>
      ((φ a).filter fun c => c.all fun l => decide (ρ a l.1 ≠ some l.2)).map
        (List.filter fun l => decide (ρ a l.1 = none)) := by
    funext a
    unfold CNF.restrictBy
    congr 1
    refine List.filter_congr fun c _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
    simp only [decide_eq_true_eq]
  rw [heq]
  realize_ppt

/-- Partial assignment setting each shared variable `v ∈ P.sharedVars` to bit
`w.getD (P.sharedVars.idxOf v) false` and leaving all other variables unassigned. -/
private def sharedRestrict (P : PartitionedCNF) (w : List Bool) (v : ℕ) : Option Bool :=
  if decide (v ∈ P.sharedVars) then some (w.getD (P.sharedVars.idxOf v) false) else none

/-- Restricting `P.left` on `P.sharedVars` according to the bit vector `w`. -/
private def restrictLeftBits (P : PartitionedCNF) (w : List Bool) : CNF ℕ :=
  P.left.restrictBy (sharedRestrict P w)

private theorem computableInPolyTime_restrictLeftBits :
    ComputableInPolyTime (fun p : PartitionedCNF × List Bool => restrictLeftBits p.1 p.2)
      (encProd encPartitionedCNF encBits) encCNF := by
  have hρ : ComputableInPolyTime
      (fun q : (PartitionedCNF × List Bool) × ℕ => sharedRestrict q.1.1 q.1.2 q.2)
      (encProd (encProd encPartitionedCNF encBits) encNat) (encOption encBool) := by
    unfold sharedRestrict
    realize_ppt
  exact computableInPolyTime_restrictBy (by realize_ppt) hρ

private theorem sharedRestrict_ofFn_eq {P : PartitionedCNF} {σ : ℕ → Bool} {v : ℕ}
    (hv : v ∈ P.sharedVars) :
    sharedRestrict P (List.ofFn fun i : Fin P.sharedVars.length => σ P.sharedVars[i]) v =
      some (σ v) := by
  have hlt : P.sharedVars.idxOf v < P.sharedVars.length := List.idxOf_lt_length_of_mem hv
  simp only [sharedRestrict, hv, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hlt : P.sharedVars.idxOf v < (List.ofFn _).length),
    Option.getD_some, List.getElem_ofFn, Fin.getElem_fin, List.getElem_idxOf hlt]

private theorem restrictBy_clauses_eq_left {P : PartitionedCNF} {σ : ℕ → Bool}
    (hB : P.right.eval σ = true) :
    let w := List.ofFn fun i : Fin P.sharedVars.length => σ P.sharedVars[i]
    let ρ : ℕ → Option Bool := fun v =>
      if v ∈ P.left.vars ∧ v ∉ P.right.vars then none else some (σ v)
    P.toCNF.restrictBy ρ = restrictLeftBits P w := by
  intro w ρ
  have hagree {c : Clause ℕ} (hcL : c ∈ P.left) {l : Literal ℕ} (hl : l ∈ c) :
      ρ l.1 = sharedRestrict P w l.1 := by
    have hvL : l.1 ∈ P.left.vars := CNF.mem_vars.2 ⟨c, hcL, l.2, hl⟩
    by_cases hvR : l.1 ∈ P.right.vars
    · rw [sharedRestrict_ofFn_eq (mem_sharedVars.2 ⟨hvL, hvR⟩)]
      simp [ρ, hvR]
    · simp [ρ, sharedRestrict, hvL, hvR]
  have hflt : P.clauses.filter (fun p => decide (∀ l ∈ p.1, ρ l.1 ≠ some l.2)) =
      P.clauses.filter (fun p =>
        decide (∀ l ∈ p.1, sharedRestrict P w l.1 ≠ some l.2) && p.2) := by
    refine List.filter_congr fun ⟨c, b⟩ hmem => ?_
    cases b
    · have hcR : c ∈ P.right := List.mem_map.2 ⟨(c, false), List.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩
      obtain ⟨⟨v, pol⟩, hl, hev⟩ :=
        (Clause.eval_eq_true_iff σ c).1 ((CNF.eval_eq_true_iff σ P.right).1 hB c hcR)
      simp only [Bool.and_false, decide_eq_false_iff_not, not_forall, not_not]
      exact ⟨(v, pol), hl, by simp [ρ, CNF.mem_vars.2 ⟨c, hcR, pol, hl⟩, hev]⟩
    · have hcL : c ∈ P.left := List.mem_map.2 ⟨(c, true), List.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩
      simp only [Bool.and_true, decide_eq_decide]
      exact ⟨fun h l hl => hagree hcL hl ▸ h l hl, fun h l hl => (hagree hcL hl).symm ▸ h l hl⟩
  simp only [toCNF, left, restrictLeftBits, CNF.restrictBy, List.filter_map, List.filter_filter,
    Function.comp_def, hflt, List.map_map]
  refine List.map_congr_left fun ⟨c, b⟩ hmem => List.filter_congr fun l hl => ?_
  rcases List.mem_filter.1 hmem with ⟨hP, hcond⟩
  obtain ⟨-, rfl⟩ := Bool.and_eq_true_iff.1 hcond
  rw [hagree (List.mem_map.2 ⟨(c, true), List.mem_filter.2 ⟨hP, rfl⟩, rfl⟩) hl]

end PartitionedCNF

/-! ### Feasible interpolation, restriction closure, and split-CNF decision reduction -/

namespace ProofSystem

/-- A Cook-Reckhow refutation system `S` for `UNSAT` has **feasible interpolation**
[Krajicek1997], [Pudlak1997], [BonetPitassiRaz2000] if there is a polynomial `p` such that for
every clause-partitioned CNF formula `P : PartitionedCNF` (arbitrary binary `ℕ` variable indices
and arbitrary clause ordering) and every `S`-refutation `π` of `P.toCNF`, there is a De Morgan
circuit over the occurring shared variables `P.sharedVars` of gate count at most
`p(|encCNF P.toCNF| + |π|)` computing a Craig interpolant of `P.left` and `P.right`. -/
@[expose] def HasFeasibleInterpolation (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (P : PartitionedCNF) (π : List Bool),
    S π = P.toCNF →
      ∃ C : Circuit Boolean.signature P.sharedVars.length 1,
        C.size ≤ p.eval ((encCNF P.toCNF).length + π.length) ∧
          P.IsInterpolant fun a => C.eval Boolean.interpretation a 0

/-- A Cook-Reckhow refutation system `S` for `UNSAT` has **polynomial-time interpolation**
[Krajicek1997], [BonetPitassiRaz2000] if a polynomial-time procedure extracts from `(P, π)` (under
`encProd encPartitionedCNF encBits`, where `|encPartitionedCNF P| ≤ 5 * |encCNF P.toCNF|`) the
serialized gate-list code (`Boolean.encCode`) of a De Morgan circuit over `P.sharedVars` computing
a Craig interpolant of `P.left` and `P.right` whenever `S π = P.toCNF`. -/
@[expose] def HasPolyTimeInterpolation (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ extract : PartitionedCNF × List Bool → List (Boolean.Op × List ℕ) × List ℕ,
    ComputableInPolyTime extract (encProd encPartitionedCNF encBits) Boolean.encCode ∧
      ∀ (P : PartitionedCNF) (π : List Bool),
        S π = P.toCNF →
          ∃ C : Circuit Boolean.signature P.sharedVars.length 1,
            Circuit.ofCode P.sharedVars.length 1 (extract (P, π)) = some C ∧
              P.IsInterpolant fun a => C.eval Boolean.interpretation a 0

/-- Polynomial-time interpolation implies non-uniform feasible interpolation: a polynomial-time
extractor emits circuit codes of polynomial bit-length, bounding gate count `C.size` in
`|encCNF P.toCNF| + |π|`. -/
theorem HasPolyTimeInterpolation.hasFeasibleInterpolation {S : ProofSystem encCNF UNSAT}
    (hS : S.HasPolyTimeInterpolation) : S.HasFeasibleInterpolation := by
  obtain ⟨extract, hextract, hcorr⟩ := hS
  obtain ⟨c, d, hlen⟩ := hextract.polyBounded_length.exists_le
  let p : Polynomial ℕ := .C c * (10 * .X + 2) ^ d
  refine ⟨p, fun P π hSπ => ?_⟩
  obtain ⟨C, hof, hint⟩ := hcorr P π hSπ
  refine ⟨C, ?_, hint⟩
  have hcode : C.code = extract (P, π) := Circuit.code_of_ofCode_eq_some hof
  have hsize_le : C.size ≤ (Boolean.encCode (extract (P, π))).length := by
    have h1 : C.code.1.length ≤ (encList Boolean.encGate C.code.1).length :=
      SizedListEncoding.length_le (encA := Boolean.encGate) (encL := encList Boolean.encGate) _
    rw [Circuit.length_code_fst] at h1
    dsimp only [Boolean.encCode, Boolean.encGate, Circuit.encCode] at h1 ⊢
    rw [← hcode]
    enc_len
  have hpart := P.length_encPartitionedCNF_le
  have henc_in : (encProd encPartitionedCNF encBits (P, π)).length + 1 ≤
      10 * ((encCNF P.toCNF).length + π.length) + 2 := by enc_len
  refine hsize_le.trans ((hlen (P, π)).trans ?_)
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left henc_in d)

/-- Simulation transfers feasible interpolation downward: if `T` has feasible interpolation and
simulates `S`, then `S` has feasible interpolation. -/
theorem HasFeasibleInterpolation.of_simulates {S T : ProofSystem encCNF UNSAT}
    (hT : T.HasFeasibleInterpolation) (hTS : T.Simulates S) : S.HasFeasibleInterpolation := by
  obtain ⟨p, hp⟩ := hT
  obtain ⟨q, hq⟩ := hTS
  refine ⟨p.comp (.X + q), fun P π hSπ => ?_⟩
  obtain ⟨π', hTπ', hlen'⟩ := hq π
  obtain ⟨C, hsize, hint⟩ := hp P π' (hTπ'.trans hSπ)
  refine ⟨C, hsize.trans ?_, hint⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  have hq_le : q.eval π.length ≤ q.eval ((encCNF P.toCNF).length + π.length) :=
    q.eval_mono (Nat.le_add_left _ _)
  exact p.eval_mono (by omega)

/-- p-simulation transfers polynomial-time interpolation downward: if `T` has polynomial-time
interpolation and p-simulates `S`, then `S` has polynomial-time interpolation. -/
theorem HasPolyTimeInterpolation.of_pSimulates {S T : ProofSystem encCNF UNSAT}
    (hT : T.HasPolyTimeInterpolation) (hTS : T.PSimulates S) : S.HasPolyTimeInterpolation := by
  obtain ⟨extract, hextract, hcorr⟩ := hT
  obtain ⟨t, ht, htEq⟩ := hTS
  refine ⟨fun p => extract (p.1, t p.2), by realize_ppt,
    fun P π hSπ => hcorr P (t π) ((htEq π).trans hSπ)⟩

/-- A Cook-Reckhow refutation system `S` for `UNSAT` is **closed under restrictions**
[BonetPitassiRaz2000], [Pudlak2003], [AtseriasBonet2004] if there is a polynomial `p` such that
every `S`-proof `π` under any partial assignment `ρ : ℕ → Option Bool` admits an `S`-proof `π'` of
`(S π).restrictBy ρ` of length at most `p(|π|)`. -/
@[expose] def ClosedUnderRestrictions (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (ρ : ℕ → Option Bool) (π : List Bool),
    ∃ π' : List Bool, S π' = (S π).restrictBy ρ ∧ π'.length ≤ p.eval π.length

/-- **Weak automatability plus closure under restrictions implies polynomial-time interpolation**
(extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]): any weakly automatable
Cook-Reckhow refutation system `S` closed under restrictions admits polynomial-time
interpolation on arbitrary clause-partitioned CNF formulas. -/
theorem IsWeaklyAutomatable.hasPolyTimeInterpolation {S : ProofSystem encCNF UNSAT}
    (hrest : S.ClosedUnderRestrictions) (hwa : S.IsWeaklyAutomatable) :
    S.HasPolyTimeInterpolation := by
  obtain ⟨sep, hsepPoly, hyes, hno⟩ :=
    mem_PromiseP_iff.1 (isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.1 hwa)
  obtain ⟨pr, hpr⟩ := hrest
  obtain ⟨circuits, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encProd encPartitionedCNF encBits) (n := fun p => p.1.sharedVars.length)
    (m := fun _ => 1) (by realize_ppt) (const 1)
    (F := fun p => [!sep ⟨PartitionedCNF.restrictLeftBits p.1.1 p.2, pr.eval p.1.2.length⟩])
    (by
      have := PartitionedCNF.computableInPolyTime_restrictLeftBits
      have := (unary_eval pr).comp (length_bits.comp (snd encPartitionedCNF encBits))
      realize_ppt)
  refine ⟨fun p => (circuits p).code, hcode, fun P π hSπ =>
    ⟨circuits (P, π), Circuit.ofCode_code _, ?_⟩⟩
  let inst (σ : ℕ → Bool) : CanonicalPairInstance :=
    ⟨PartitionedCNF.restrictLeftBits P
      (List.ofFn fun i : Fin P.sharedVars.length => σ P.sharedVars[i]), pr.eval π.length⟩
  have hC (σ : ℕ → Bool) :
      (circuits (P, π)).eval Boolean.interpretation (fun i => σ P.sharedVars[i]) 0 =
        !sep (inst σ) := by
    simpa only [inst, Fin.val_zero, List.getD_cons_zero] using
      hsem (P, π) (fun i => σ P.sharedVars[i]) 0
  refine ⟨fun σ hA => ?_, fun σ hB => ?_⟩
  · have hsat : (inst σ).formula ∈ SAT :=
      (CNF.satisfiable_restrictBy_iff ..).2 ⟨σ, fun v b hvb => by
        by_cases hv : v ∈ P.sharedVars
        · exact Option.some.inj (PartitionedCNF.sharedRestrict_ofFn_eq hv ▸ hvb)
        · simp [PartitionedCNF.sharedRestrict, hv] at hvb, hA⟩
    simp only [hC σ, hno (inst σ) ((no_canonicalPair S).symm ▸ hsat), Bool.not_false]
  · obtain ⟨π', hSπ', hlen'⟩ :=
      hpr (fun v => if v ∈ P.left.vars ∧ v ∉ P.right.vars then none else some (σ v)) π
    simp only [hC σ, hyes (inst σ) ((yes_canonicalPair S).symm ▸
      ⟨π', hSπ'.trans (hSπ ▸ PartitionedCNF.restrictBy_clauses_eq_left hB), hlen'⟩), Bool.not_true]

/-- **Weak automatability plus closure under restrictions implies feasible interpolation**
(extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]). -/
theorem IsWeaklyAutomatable.hasFeasibleInterpolation {S : ProofSystem encCNF UNSAT}
    (hrest : S.ClosedUnderRestrictions) (hwa : S.IsWeaklyAutomatable) :
    S.HasFeasibleInterpolation :=
  (hwa.hasPolyTimeInterpolation hrest).hasFeasibleInterpolation

end ProofSystem

end Cslib.Complexity
