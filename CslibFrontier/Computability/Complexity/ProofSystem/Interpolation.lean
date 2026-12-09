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
import CslibFrontier.Computability.Circuit.Boolean.Tableau.UniformMultiOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Restrict

/-!
# Feasible Interpolation, Restriction Closure, and Weak Automatability

A Cook–Reckhow refutation system `S : ProofSystem encCNF UNSAT` has *feasible interpolation*
(`Cslib.Complexity.ProofSystem.HasFeasibleInterpolation`, [Krajíček][Krajicek1997],
[Pudlák][Pudlak1997]) when every `S`-refutation `π` of a split formula `A(x, y) ∧ B(x, z)`
(`Cslib.Complexity.SplitCNFInstance.toCNF`) yields a De Morgan Boolean circuit computing a Craig
interpolant `CNF.IsInterpolant A B` of size polynomial in `|encSplitCNF I| + |π|`. It has
*polynomial-time interpolation* (`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation`) when the
code of such an interpolant circuit is extracted uniformly in polynomial time. Polynomial-time
interpolation implies feasible interpolation
(`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.hasFeasibleInterpolation`); simulation
transfers feasible interpolation downward
(`Cslib.Complexity.ProofSystem.HasFeasibleInterpolation.of_simulates`), and p-simulation transfers
polynomial-time interpolation downward
(`Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.of_pSimulates`).

A proof system `S` has *polynomial-time restriction*
(`Cslib.Complexity.ProofSystem.HasPolyTimeRestriction`) when any `S`-proof `π` can be restricted in
polynomial time under any partial literal assignment `assign : Clause ℕ` to an `S`-proof of
`(S π).restrictBy (partialAssignOf assign)`. **Weak automatability implies feasible interpolation**
(`Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation`,
extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]):
every weakly automatable proof system closed under polynomial-time restriction admits
polynomial-time (and hence feasible) interpolation. Fixing `x := a` and `z := z₀` in
`A(x, y) ∧ B(x, z)` when `B(a, z₀) = true` eliminates all clauses of `B` and leaves `A(a, y)`
within a proof-length bound `b` depending only on `I` and `|π|`, so the `PromiseP` separator for
`S.canonicalPair` separates `A`-extendible from `B`-extendible shared assignments and compiles
into a polynomial-size De Morgan circuit via
`Cslib.Circuits.Boolean.Tableau.exists_uniformMultiOutputCircuit`.

## Main definitions

* `Cslib.Complexity.SplitCNFInstance.splitVarToNat`,
  `Cslib.Complexity.SplitCNFInstance.natToSplitVar`: polynomial-time bijection between split
  variables `ℕ ⊕ (ℕ ⊕ ℕ)` and `ℕ`.
* `Cslib.Complexity.SplitCNFInstance`, `Cslib.Complexity.encSplitCNF`,
  `Cslib.Complexity.splitCNFDecoder`: encoded split CNF pairs `(shared, left, right)` with
  `SharedBounded`, `toCNF`, and `restrictLeft`.
* `Cslib.Complexity.partialAssignOf`, `Cslib.Complexity.ProofSystem.HasPolyTimeRestriction`:
  partial assignment lookup and polynomial-time proof restriction.
* `Cslib.Complexity.ProofSystem.HasFeasibleInterpolation`,
  `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation`: non-uniform and uniform feasible
  interpolation for Cook–Reckhow refutation systems [Krajicek1997], [Pudlak1997],
  [BonetPitassiRaz2000].

## Main results

* `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.hasFeasibleInterpolation`,
  `Cslib.Complexity.ProofSystem.HasFeasibleInterpolation.of_simulates`,
  `Cslib.Complexity.ProofSystem.HasPolyTimeInterpolation.of_pSimulates`: hierarchy and simulation
  transfer of feasible interpolation.
* `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation`,
  `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasFeasibleInterpolation`: reducing
  polynomial-time and feasible interpolation to weak automatability under `HasPolyTimeRestriction`
  (extending the automatizable case [BonetPitassiRaz2000, Section 1.1, Theorem 1.1 (p. 1941)] via
  [Pudlak2003] and [AtseriasBonet2004]).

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

/-- Encoding of one side `CNF (ℕ ⊕ ℕ)` of a split CNF instance. -/
abbrev encSplitHalfCNF : CNF (ℕ ⊕ ℕ) ↪ List Bool :=
  encCNFOver (encSum encNat encNat)

/-- An instance `(shared, left, right)` of propositional interpolation: `shared` declares the
number of shared variables (encoded in unary), while `left` (`A(x, y)`) and `right` (`B(x, z)`)
are CNF formulas over shared `ℕ` and side-private `ℕ` variables. -/
@[ext]
structure SplitCNFInstance where
  /-- Number of shared variables `0, …, shared - 1`. -/
  shared : ℕ
  /-- Left CNF formula `A(x, y)` over shared `ℕ` and `A`-private `ℕ`. -/
  left : CNF (ℕ ⊕ ℕ)
  /-- Right CNF formula `B(x, z)` over shared `ℕ` and `B`-private `ℕ`. -/
  right : CNF (ℕ ⊕ ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SplitCNFInstance`, with `shared` in unary. -/
enc_structure encSplitCNF : SplitCNFInstance where
  shared : encUnary,
  left : encSplitHalfCNF,
  right : encSplitHalfCNF

attribute [fun_prop] encSplitCNF_shared_polyTime encSplitCNF_left_polyTime
  encSplitCNF_right_polyTime encSplitCNF_mk_polyTime

/-- Total polynomial-time decoder for `encSplitCNF`. -/
def splitCNFDecoder : Decoder encSplitCNF :=
  let halfD : Decoder encSplitHalfCNF := .list (.list (.pair (.sum .nat .nat) .bool))
  (Decoder.pair .unary (Decoder.pair halfD halfD)).map
    (fun ⟨s, l, r⟩ => ⟨s, l, r⟩) (fun I => (I.shared, I.left, I.right))
    (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)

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

/-- Encoding of a split-variable type `ℕ ⊕ (ℕ ⊕ ℕ)`. -/
abbrev encSplitVar : (ℕ ⊕ (ℕ ⊕ ℕ)) ↪ List Bool :=
  encSum encNat (encSum encNat encNat)

private theorem computableInPolyTime_splitVarToNat :
    ComputableInPolyTime splitVarToNat encSplitVar encNat := by
  have heq : splitVarToNat = fun v : ℕ ⊕ (ℕ ⊕ ℕ) =>
      v.elim (fun i => 2 * i) (fun yz => yz.elim (fun j => 4 * j + 1) (fun k => 4 * k + 3)) := by
    funext v
    rcases v with _ | (_ | _) <;> rfl
  rw [heq]
  fun_prop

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

/-- Embedding of left-formula variables `ℕ ⊕ ℕ` into `ℕ`. -/
private abbrev leftVarToNat : ℕ ⊕ ℕ → ℕ :=
  splitVarToNat ∘ Sum.map id Sum.inl

/-- The left formula `I.left` restricted on its shared variables by `a : ℕ → Bool` and relabelled
into `CNF ℕ` via `splitVarToNat ∘ Sum.map id Sum.inl`. -/
@[expose] def restrictLeft (I : SplitCNFInstance) (a : ℕ → Bool) : CNF ℕ :=
  (I.left.restrictBy (Sum.elim (some ∘ a) fun _ => none)).relabel
    (splitVarToNat ∘ Sum.map id Sum.inl)

private theorem computableInPolyTime_toCNF :
    ComputableInPolyTime toCNF encSplitCNF encCNF := by
  have hmap (g : ℕ → ℕ ⊕ ℕ) (hg : ComputableInPolyTime g encNat (encSum encNat encNat)) :
      ComputableInPolyTime (Sum.map id g : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
        (encSum encNat encNat) encSplitVar := by
    have heq : (Sum.map id g : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ)) = Sum.elim Sum.inl (Sum.inr ∘ g) := by
      funext v; cases v <;> rfl
    rw [heq]; fun_prop
  have happ : ComputableInPolyTime
      (fun I : SplitCNFInstance => I.left.appendShared I.right)
      encSplitCNF (encCNFOver encSplitVar) :=
    listAppend'
      ((CNF.computableInPolyTime_relabel (hmap Sum.inl (by fun_prop))).comp
        (encSplitCNF_left_polyTime id'))
      ((CNF.computableInPolyTime_relabel (hmap Sum.inr (by fun_prop))).comp
        (encSplitCNF_right_polyTime id'))
  exact (CNF.computableInPolyTime_relabel computableInPolyTime_splitVarToNat).comp happ

/-- `I.toCNF` is satisfiable iff `I.left.appendShared I.right` is satisfiable. -/
theorem toCNF_mem_SAT_iff (I : SplitCNFInstance) :
    I.toCNF ∈ SAT ↔ (I.left.appendShared I.right).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ∘ splitVarToNat, by simpa only [toCNF, CNF.eval_relabel] using hσ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨τ ∘ natToSplitVar, ?_⟩
    have hcomp : (τ ∘ natToSplitVar) ∘ splitVarToNat = τ :=
      funext fun v => congrArg τ (natToSplitVar_splitVarToNat v)
    simpa only [toCNF, CNF.eval_relabel, hcomp] using hτ

/-- `I.restrictLeft a` is satisfiable iff `a` extends to a satisfying assignment `Sum.elim a y` of
`I.left`. -/
theorem restrictLeft_mem_SAT_iff (I : SplitCNFInstance) (a : ℕ → Bool) :
    I.restrictLeft a ∈ SAT ↔ ∃ y : ℕ → Bool, I.left.eval (Sum.elim a y) = true := by
  let invLeft : ℕ → ℕ ⊕ ℕ := fun m =>
    match natToSplitVar m with
    | .inl i => .inl i
    | .inr (.inl j) => .inr j
    | .inr (.inr k) => .inr k
  have hleft_inv : ∀ v : ℕ ⊕ ℕ, invLeft (leftVarToNat v) = v := by
    rintro (i | j) <;> simp only [invLeft, leftVarToNat, Function.comp_apply, Sum.map_inl,
      Sum.map_inr, id_eq, natToSplitVar_splitVarToNat]
  have hrel : I.restrictLeft a ∈ SAT ↔
      (I.left.restrictBy (Sum.elim (some ∘ a) fun _ => none)).Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ ∘ leftVarToNat, by simpa only [restrictLeft, CNF.eval_relabel] using hσ⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨τ ∘ invLeft, ?_⟩
      have hcomp : (τ ∘ invLeft) ∘ leftVarToNat = τ :=
        funext fun v => congrArg τ (hleft_inv v)
      simpa only [restrictLeft, CNF.eval_relabel, hcomp] using hτ
  rw [hrel, CNF.satisfiable_restrictBy_iff]
  constructor
  · rintro ⟨σ, hσ_ext, hσ_eval⟩
    refine ⟨σ ∘ Sum.inr, ?_⟩
    have heq : Sum.elim a (σ ∘ Sum.inr) = σ := by
      funext v
      rcases v with i | j
      · exact (hσ_ext (.inl i) (a i) rfl).symm
      · rfl
    rwa [heq]
  · rintro ⟨y, hy⟩
    refine ⟨Sum.elim a y, ?_, hy⟩
    rintro (i | j) b hb
    · simp only [Sum.elim_inl, Function.comp_apply, Option.some.injEq] at hb
      exact hb
    · cases hb

/-- Computing `I.restrictLeft (fun i => w.getD i false)` from `(I, w)` runs in polynomial time,
capping binary shared-variable indices `i` by `w.length` in unary. -/
private theorem computableInPolyTime_restrictLeft_bits :
    ComputableInPolyTime
      (fun p : SplitCNFInstance × List Bool => p.1.restrictLeft fun i => p.2.getD i false)
      (encProd encSplitCNF encBits) encCNF := by
  have hget_eq : ∀ (w : List Bool) (i : ℕ), w.getD i false = w.getD (min w.length i) false := by
    intro w i
    by_cases hi : i < w.length
    · rw [Nat.min_eq_right (Nat.le_of_lt hi)]
    · have hge : w.length ≤ i := Nat.le_of_not_lt hi
      rw [Nat.min_eq_left hge, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge, List.getElem?_eq_none le_rfl]
  have hrestrict_eq : ∀ p : SplitCNFInstance × List Bool,
      p.1.restrictLeft (fun i => p.2.getD i false) =
        CNF.relabel (fun v => v.elim (fun i => 2 * i) (fun j => 4 * j + 1))
          ((p.1.left.filter fun c =>
              c.all fun l =>
                l.1.elim (fun i => decide (p.2.getD (min p.2.length i) false ≠ l.2))
                  (fun _ => true)).map
            (List.filter fun l => l.1.elim (fun _ => false) (fun _ => true))) := by
    intro p
    have hf_eq : (splitVarToNat ∘ Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ) =
        fun v : ℕ ⊕ ℕ => v.elim (fun i => 2 * i) (fun j => 4 * j + 1) := by
      funext v
      rcases v with i | j <;> rfl
    have hinner : p.1.left.restrictBy
        (Sum.elim (some ∘ fun i => p.2.getD i false) fun _ => none) =
        (p.1.left.filter fun c =>
          c.all fun l =>
            l.1.elim (fun i => decide (p.2.getD (min p.2.length i) false ≠ l.2))
              (fun _ => true)).map
        (List.filter fun l => l.1.elim (fun _ => false) (fun _ => true)) := by
      unfold CNF.restrictBy
      congr 1
      · funext c
        refine List.filter_congr fun l _ => ?_
        rcases l with ⟨i | j, pol⟩ <;> rfl
      · refine List.filter_congr fun c _ => ?_
        rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
        refine forall₂_congr fun l _ => ?_
        rcases l with ⟨i | j, pol⟩
        · simp only [Sum.elim_inl, Function.comp_apply, ne_eq, Option.some.injEq, decide_eq_true_eq]
          rw [← hget_eq p.2 i]
        · simp only [Sum.elim_inr]
          exact iff_true_intro (by simp)
    rw [restrictLeft, hinner, hf_eq]
  rw [funext hrestrict_eq]
  have hleft : ComputableInPolyTime (fun p : SplitCNFInstance × List Bool => p.1.left)
      (encProd encSplitCNF encBits) encSplitHalfCNF :=
    encSplitCNF_left_polyTime (fst encSplitCNF encBits)
  have hlit_sat : ComputableInPolyTime
      (fun q : ((SplitCNFInstance × List Bool) × Clause (ℕ ⊕ ℕ)) × Literal (ℕ ⊕ ℕ) =>
        q.2.1.elim (fun i => decide (q.1.1.2.getD (min q.1.1.2.length i) false ≠ q.2.2))
          (fun _ => true))
      (encProd (encProd (encProd encSplitCNF encBits) (encClause (encSum encNat encNat)))
        (encProd (encSum encNat encNat) encBool))
      encBool := by
    apply sumElimWithInput (snd _ _).fst'
    · apply ComputableInPolyTime.decide_not
      apply decide_eq'
      · exact bitsGetDWithInput (fst _ _).fst'.fst'.snd'
          (binary_min_unary' (length_bits.comp (fst _ _).fst'.fst'.snd') (snd _ _)) false
      · exact (fst _ _).snd'.snd'
    · exact const true
  have hc_sat : ComputableInPolyTime
      (fun r : (SplitCNFInstance × List Bool) × Clause (ℕ ⊕ ℕ) =>
        r.2.all fun l =>
          l.1.elim (fun i => decide (r.1.2.getD (min r.1.2.length i) false ≠ l.2))
            (fun _ => true))
      (encProd (encProd encSplitCNF encBits) (encClause (encSum encNat encNat))) encBool :=
    allWithEncoding hlit_sat id' (snd _ _)
  have hfilt := filterWithInput
    (test := fun (x : SplitCNFInstance × List Bool) (c : Clause (ℕ ⊕ ℕ)) =>
      c.all fun l =>
        l.1.elim (fun i => decide (x.2.getD (min x.2.length i) false ≠ l.2)) (fun _ => true))
    hleft hc_sat
  have hkeep : ComputableInPolyTime
      (fun c : Clause (ℕ ⊕ ℕ) => c.filter fun l => l.1.elim (fun _ => false) (fun _ => true))
      (encClause (encSum encNat encNat)) (encClause (encSum encNat encNat)) := by
    apply filterWithInput id'
    exact sumElimWithInput (snd _ _).fst' (const false) (const true)
  have hrel : ComputableInPolyTime (fun v : ℕ ⊕ ℕ => v.elim (fun i => 2 * i) (fun j => 4 * j + 1))
      (encSum encNat encNat) encNat := by fun_prop
  exact (CNF.computableInPolyTime_relabel hrel).comp ((map hkeep).comp hfilt)

end SplitCNFInstance

open SplitCNFInstance

/-! ### Partial assignment lists and encoded-length bounds -/

/-- Looks up the first literal matching `v` in `assign : Clause ℕ`, returning its Boolean
polarity if present. -/
@[expose] def partialAssignOf (assign : Clause ℕ) (v : ℕ) : Option Bool :=
  (assign.find? fun l => decide (l.1 = v)).map Prod.snd

@[fun_prop]
theorem computableInPolyTime_partialAssignOf :
    ComputableInPolyTime (fun p : Clause ℕ × ℕ => partialAssignOf p.1 p.2)
      (encProd (encClause encNat) encNat) (encOption encBool) := by
  unfold partialAssignOf
  exact optionMapWithInput
    (findWithInput (fst _ _) (decide_eq' (snd _ _).fst' (fst _ _).snd'))
    (snd _ _).snd'

private theorem length_encClause_map_polarity (c : Clause ℕ) (g : ℕ → Bool) :
    (encClause encNat (c.map fun l => (l.1, g l.1))).length = (encClause encNat c).length := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp only [List.map_cons, encClause, encList_cons, List.length_append, length_delimit,
      length_encProd, encBool_apply, List.length_singleton, ih]

private def splitAssignMap (a z : ℕ → Bool) (m : ℕ) : Option Bool :=
  match natToSplitVar m with
  | .inl i => some (a i)
  | .inr (.inl _) => none
  | .inr (.inr k) => some (z k)

private def buildSplitAssign (I : SplitCNFInstance) (a z : ℕ → Bool) : Clause ℕ :=
  (I.toCNF.flatten.filter fun l => (splitAssignMap a z l.1).isSome).map fun l =>
    (l.1, (splitAssignMap a z l.1).getD false)

private theorem length_encClause_buildSplitAssign_le (I : SplitCNFInstance) (a z : ℕ → Bool) :
    (encClause encNat (buildSplitAssign I a z)).length ≤ (encCNF I.toCNF).length := by
  have hpol := length_encClause_map_polarity
    (I.toCNF.flatten.filter fun l => (splitAssignMap a z l.1).isSome)
    (fun m => (splitAssignMap a z m).getD false)
  have hflat (φ : CNF ℕ) : (encClause encNat φ.flatten).length ≤ (encCNF φ).length := by
    induction φ with
    | nil => simp [encClause, encCNF]
    | cons c cs ih =>
      simp only [List.flatten_cons, encClause, encCNF, encList_append, List.length_append,
        encList_cons, length_delimit] at ih ⊢
      omega
  rw [buildSplitAssign, hpol]
  exact (length_encList_sublist (encProd encNat encBool) List.filter_sublist).trans
    (hflat I.toCNF)

private theorem partialAssignOf_buildSplitAssign_eq {I : SplitCNFInstance} {a z : ℕ → Bool}
    {m : ℕ} (hm : m ∈ I.toCNF.vars) :
    partialAssignOf (buildSplitAssign I a z) m = splitAssignMap a z m := by
  rw [CNF.mem_vars] at hm
  obtain ⟨c, hc, pol, hpol⟩ := hm
  have hflat : (m, pol) ∈ I.toCNF.flatten := List.mem_flatten.2 ⟨c, hc, hpol⟩
  cases hval : splitAssignMap a z m with
  | none =>
    rw [partialAssignOf]
    have hnone : (buildSplitAssign I a z).find? (fun l => decide (l.1 = m)) = none := by
      rw [List.find?_eq_none]
      intro l hl
      simp only [buildSplitAssign, List.mem_map, List.mem_filter] at hl
      obtain ⟨l₀, ⟨_, hsome⟩, rfl⟩ := hl
      rw [decide_eq_true_eq]
      intro heq
      rw [heq, hval] at hsome
      cases hsome
    simp only [hnone, Option.map_none]
  | some b =>
    rw [partialAssignOf]
    have hmem : (m, b) ∈ buildSplitAssign I a z := by
      simp only [buildSplitAssign, List.mem_map, List.mem_filter]
      exact ⟨(m, pol), ⟨hflat, by simp only [hval, Option.isSome_some]⟩, by simp only [hval]; rfl⟩
    let pred : ℕ × Bool → Bool := fun l => decide (l.1 = m)
    change ((buildSplitAssign I a z).find? pred).map Prod.snd = some b
    rcases hp : (buildSplitAssign I a z).find? pred with _ | p
    · exfalso
      exact List.find?_eq_none.1 hp (m, b) hmem (decide_eq_true rfl)
    · have hp_mem := List.mem_of_find?_eq_some hp
      have hp_b : pred p = true := List.find?_some hp
      have hp_eq : p.1 = m := of_decide_eq_true hp_b
      simp only [buildSplitAssign, List.mem_map, List.mem_filter] at hp_mem
      obtain ⟨l₀, -, rfl⟩ := hp_mem
      dsimp only at hp_eq
      simp only [Option.map_some, hp_eq, hval, Option.getD_some]

private theorem restrictBy_congr_vars {V : Type*} {φ : CNF V} {ρ₁ ρ₂ : V → Option Bool}
    (h : ∀ v ∈ φ.vars, ρ₁ v = ρ₂ v) : φ.restrictBy ρ₁ = φ.restrictBy ρ₂ := by
  have hmem : ∀ c ∈ φ, ∀ l ∈ c, ρ₁ l.1 = ρ₂ l.1 := fun c hc l hl =>
    h l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
  unfold CNF.restrictBy
  have hfilt : (φ.filter fun c => decide (∀ l ∈ c, ρ₁ l.1 ≠ some l.2)) =
      φ.filter fun c => decide (∀ l ∈ c, ρ₂ l.1 ≠ some l.2) :=
    List.filter_congr fun c hc => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact forall₂_congr fun l hl => by rw [hmem c hc l hl]
  rw [hfilt]
  refine List.map_congr_left fun c hc => List.filter_congr fun l hl => ?_
  rw [hmem c (List.mem_filter.1 hc).1 l hl]

private theorem restrictBy_append {V : Type*} (φ₁ φ₂ : CNF V) (ρ : V → Option Bool) :
    (φ₁ ++ φ₂).restrictBy ρ = φ₁.restrictBy ρ ++ φ₂.restrictBy ρ := by
  simp only [CNF.restrictBy, List.filter_append, List.map_append]

private theorem filter_relabel_eq {V W : Type*} (c : Clause V) (f : V → W) (ρ : W → Option Bool) :
    (c.relabel f).filter (fun l => decide (ρ l.1 = none)) =
      Clause.relabel f (c.filter fun l => decide ((ρ ∘ f) l.1 = none)) := by
  induction c with
  | nil => rfl
  | cons l c ihc =>
    unfold Clause.relabel at ihc ⊢
    simp only [List.map_cons, List.filter_cons]
    change (if decide (ρ (f l.1) = none) = true then (f l.1, l.2) :: _ else _) =
      List.map (Prod.map f id) (if decide (ρ (f l.1) = none) = true then l :: _ else _)
    split_ifs
    · simp only [List.map_cons]
      exact congrArg _ ihc
    · exact ihc

private theorem restrictBy_relabel {V W : Type*} (φ : CNF V) (f : V → W) (ρ : W → Option Bool) :
    (φ.relabel f).restrictBy ρ = (φ.restrictBy (ρ ∘ f)).relabel f := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc : decide (∀ l ∈ c.relabel f, ρ l.1 ≠ some l.2) =
        decide (∀ l ∈ c, (ρ ∘ f) l.1 ≠ some l.2) := by
      rw [Clause.relabel, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        List.forall_mem_map]
      rfl
    simp only [CNF.relabel, CNF.restrictBy, List.map_cons, List.filter_cons, hc]
    split_ifs
    · simp only [List.map_cons, filter_relabel_eq]
      exact congrArg _ ih
    · exact ih

private theorem toCNF_restrictBy_buildSplitAssign {I : SplitCNFInstance} {a z : ℕ → Bool}
    (hz : I.right.eval (Sum.elim a z) = true) :
    I.toCNF.restrictBy (partialAssignOf (buildSplitAssign I a z)) = I.restrictLeft a := by
  rw [restrictBy_congr_vars fun m hm => partialAssignOf_buildSplitAssign_eq hm]
  have hto : I.toCNF =
      I.left.relabel SplitCNFInstance.leftVarToNat ++
        I.right.relabel (splitVarToNat ∘ Sum.map id Sum.inr) := by
    unfold SplitCNFInstance.toCNF CNF.appendShared CNF.relabel Clause.relabel
      SplitCNFInstance.leftVarToNat
    rw [List.map_append, List.map_map, List.map_map]
    congr 1 <;>
      refine List.map_congr_left fun c _ => ?_ <;>
      (dsimp only [Function.comp_apply]; rw [List.map_map];
        refine List.map_congr_left fun l _ => ?_; rcases l with ⟨_ | _, _⟩ <;> rfl)
  rw [hto, restrictBy_append, restrictBy_relabel, restrictBy_relabel]
  have hleft_map : splitAssignMap a z ∘ SplitCNFInstance.leftVarToNat =
      Sum.elim (some ∘ a) (fun _ => none) := by
    funext v
    rcases v with i | j <;>
      simp only [Function.comp_apply, SplitCNFInstance.leftVarToNat, Sum.map_inl, Sum.map_inr,
        id_eq, splitAssignMap, natToSplitVar_splitVarToNat, Sum.elim_inl, Sum.elim_inr]
  have hright_nil : (I.right.restrictBy
      (splitAssignMap a z ∘ (splitVarToNat ∘ Sum.map id Sum.inr))).relabel
      (splitVarToNat ∘ Sum.map id Sum.inr) = [] := by
    rw [CNF.eval_eq_true_iff] at hz
    suffices h : I.right.restrictBy
        (splitAssignMap a z ∘ (splitVarToNat ∘ Sum.map id Sum.inr)) = [] by
      simp only [h, CNF.relabel, List.map_nil]
    rw [CNF.restrictBy, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro d hd
    rw [decide_eq_true_eq]
    intro hall
    obtain ⟨l, hl, heval⟩ := (Clause.eval_eq_true_iff _ d).1 (hz d hd)
    refine hall l hl ?_
    rcases l with ⟨i | k, pol⟩
    · simp only [Sum.elim_inl] at heval
      simp only [Function.comp_apply, Sum.map_inl, id_eq, splitAssignMap,
        natToSplitVar_splitVarToNat, heval]
    · simp only [Sum.elim_inr] at heval
      simp only [Function.comp_apply, Sum.map_inr, splitAssignMap,
        natToSplitVar_splitVarToNat, heval]
  rw [hleft_map, hright_nil, List.append_nil]
  rfl

/-! ### Feasible interpolation, restriction closure, and split-CNF decision reduction -/

namespace ProofSystem

/-- A Cook–Reckhow refutation system `S` for `UNSAT` has **feasible interpolation**
[Krajicek1997], [Pudlak1997], [BonetPitassiRaz2000] if there is a polynomial `p` such that every
`S`-refutation `π` of `I.toCNF` (for `I.SharedBounded`) admits a De Morgan circuit on `I.shared`
inputs of size at most `p(|encSplitCNF I| + |π|)` computing a Craig interpolant of `I.left` and
`I.right`. -/
@[expose] def HasFeasibleInterpolation (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (I : SplitCNFInstance) (π : List Bool),
    I.SharedBounded → S π = I.toCNF →
      ∃ C : Circuit Boolean.signature I.shared 1,
        C.size ≤ p.eval ((encSplitCNF I).length + π.length) ∧
          I.left.IsInterpolant I.right fun a =>
            C.eval Boolean.interpretation (fun i => a i) 0

/-- A Cook–Reckhow refutation system `S` for `UNSAT` has **polynomial-time interpolation**
[Krajicek1997], [BonetPitassiRaz2000] if a polynomial-time procedure extracts from `(I, π)` the
serialized gate-list code (`Boolean.encCode`) of a De Morgan circuit computing a Craig interpolant
of `I.left` and `I.right` whenever `I.SharedBounded` and `S π = I.toCNF`. -/
@[expose] def HasPolyTimeInterpolation (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ extract : SplitCNFInstance × List Bool → List (Boolean.Op × List ℕ) × List ℕ,
    ComputableInPolyTime extract (encProd encSplitCNF encBits) Boolean.encCode ∧
      ∀ (I : SplitCNFInstance) (π : List Bool),
        I.SharedBounded → S π = I.toCNF →
          ∃ C : Circuit Boolean.signature I.shared 1,
            Circuit.ofCode I.shared 1 (extract (I, π)) = some C ∧
              I.left.IsInterpolant I.right fun a =>
                C.eval Boolean.interpretation (fun i => a i) 0

/-- Polynomial-time interpolation implies non-uniform feasible interpolation: a polynomial-time
extractor emits circuit codes of polynomial bit-length, bounding gate count `C.size`. -/
theorem HasPolyTimeInterpolation.hasFeasibleInterpolation {S : ProofSystem encCNF UNSAT}
    (hS : S.HasPolyTimeInterpolation) : S.HasFeasibleInterpolation := by
  obtain ⟨extract, hextract, hcorr⟩ := hS
  obtain ⟨c, d, hlen⟩ := hextract.polyBounded_length.exists_le
  let p : Polynomial ℕ := .C c * (2 * .X + 2) ^ d
  refine ⟨p, fun I π hsb hSπ => ?_⟩
  obtain ⟨C, hof, hint⟩ := hcorr I π hsb hSπ
  refine ⟨C, ?_, hint⟩
  have hcode : C.code = extract (I, π) := Circuit.code_of_ofCode_eq_some hof
  have hsize_le : C.size ≤ (Boolean.encCode (extract (I, π))).length := by
    have h1 : C.code.1.length ≤ (encList Boolean.encGate C.code.1).length :=
      SizedListEncoding.length_le (encA := Boolean.encGate) (encL := encList Boolean.encGate) _
    rw [Circuit.length_code_fst] at h1
    dsimp only [Boolean.encCode, Boolean.encGate, Circuit.encCode] at h1 ⊢
    rw [← hcode, length_encProd]
    omega
  have henc_in : (encProd encSplitCNF encBits (I, π)).length + 1 ≤
      2 * ((encSplitCNF I).length + π.length) + 2 := by
    simp only [length_encProd, encBits_apply]
    omega
  refine hsize_le.trans ((hlen (I, π)).trans ?_)
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left henc_in d)

/-- Simulation transfers feasible interpolation downward: if `T` has feasible interpolation and
simulates `S`, then `S` has feasible interpolation. -/
theorem HasFeasibleInterpolation.of_simulates {S T : ProofSystem encCNF UNSAT}
    (hT : T.HasFeasibleInterpolation) (hTS : T.Simulates S) : S.HasFeasibleInterpolation := by
  obtain ⟨p, hp⟩ := hT
  obtain ⟨q, hq⟩ := hTS
  refine ⟨p.comp (.X + q), fun I π hsb hSπ => ?_⟩
  obtain ⟨π', hTπ', hlen'⟩ := hq π
  obtain ⟨C, hsize, hint⟩ := hp I π' hsb (hTπ'.trans hSπ)
  refine ⟨C, hsize.trans ?_, hint⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  have hq_le : q.eval π.length ≤ q.eval ((encSplitCNF I).length + π.length) :=
    q.eval_mono (Nat.le_add_left _ _)
  exact p.eval_mono (by omega)

/-- p-simulation transfers polynomial-time interpolation downward: if `T` has polynomial-time
interpolation and p-simulates `S`, then `S` has polynomial-time interpolation. -/
theorem HasPolyTimeInterpolation.of_pSimulates {S T : ProofSystem encCNF UNSAT}
    (hT : T.HasPolyTimeInterpolation) (hTS : T.PSimulates S) : S.HasPolyTimeInterpolation := by
  obtain ⟨extract, hextract, hcorr⟩ := hT
  obtain ⟨t, ht, htEq⟩ := hTS
  refine ⟨fun p => extract (p.1, t p.2),
    hextract.comp ((fst encSplitCNF encBits).prod (ht.comp (snd encSplitCNF encBits))),
    fun I π hsb hSπ => hcorr I (t π) hsb ((htEq π).trans hSπ)⟩

/-- A Cook–Reckhow refutation system `S` for `UNSAT` has **polynomial-time restriction**
[BonetPitassiRaz2000] if a polynomial-time procedure maps any literal assignment list
`assign : Clause ℕ` and `S`-proof `π` to an `S`-proof of
`(S π).restrictBy (partialAssignOf assign)`. -/
@[expose] def HasPolyTimeRestriction (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ restrictProof : Clause ℕ × List Bool → List Bool,
    ComputableInPolyTime restrictProof (encProd (encClause encNat) encBits) encBits ∧
      ∀ (assign : Clause ℕ) (π : List Bool),
        S (restrictProof (assign, π)) = (S π).restrictBy (partialAssignOf assign)

private theorem unary_pow_const {α : Type} {encIn : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableInPolyTime g encIn encUnary) :
    ∀ d : ℕ, ComputableInPolyTime (fun x => (g x) ^ d) encIn encUnary
  | 0 => const 1
  | d + 1 => by
    simpa only [pow_succ] using unary_mul' (unary_pow_const hg d) hg

private theorem exists_circuit_of_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (D₀ : Circuit Boolean.signature n₁ 1) :
    ∃ C : Circuit Boolean.signature n₂ 1,
      Circuit.ofCode n₂ 1 D₀.code = some C ∧
        ∀ a : ℕ → Bool,
          C.eval Boolean.interpretation (fun i => a i) 0 =
            D₀.eval Boolean.interpretation (fun i => a i) 0 := by
  subst hn
  exact ⟨D₀, Circuit.ofCode_code D₀, fun _ => rfl⟩

private theorem eval_truncShared_eq_true {n : ℕ} {φ : CNF (ℕ ⊕ ℕ)} {a y : ℕ → Bool}
    (hbd : ∀ d ∈ φ, ∀ i b, (Sum.inl i, b) ∈ d → i < n)
    (hφ : φ.eval (Sum.elim a y) = true) :
    φ.eval (Sum.elim (fun i => (List.ofFn (fun k : Fin n => a k)).getD i false) y) = true := by
  rw [CNF.eval_eq_true_iff] at hφ ⊢
  intro d hd
  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ d).1 (hφ d hd)
  refine (Clause.eval_eq_true_iff _ d).2 ⟨l, hl, ?_⟩
  rcases l with ⟨i | j, pol⟩
  · have hi : i < n := hbd d hd i pol hl
    simpa only [Literal.eval, Sum.elim_inl, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
      ↓reduceDIte, Option.getD_some] using hev
  · exact hev

/-- **Weak automatability plus polynomial-time restriction implies polynomial-time interpolation**
(extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]): any weakly automatable
Cook–Reckhow refutation system `S` closed under polynomial-time restriction admits polynomial-time
interpolation. -/
theorem IsWeaklyAutomatable.hasPolyTimeInterpolation {S : ProofSystem encCNF UNSAT}
    (hrest : S.HasPolyTimeRestriction) (hwa : S.IsWeaklyAutomatable) :
    S.HasPolyTimeInterpolation := by
  obtain ⟨sep, hsepPoly, hyes, hno⟩ :=
    mem_PromiseP_iff.1 (isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.1 hwa)
  obtain ⟨restrictProof, hrestPoly, hrestEq⟩ := hrest
  obtain ⟨cr, dr, hrestLen⟩ := hrestPoly.polyBounded_length.exists_le
  let inD : Decoder (encProd encSplitCNF encBits) := Decoder.pair splitCNFDecoder Decoder.bits
  let boundOf : SplitCNFInstance × List Bool → ℕ := fun p =>
    cr * (2 * (encCNF p.1.toCNF).length + p.2.length + 2) ^ dr
  have hboundOf : ComputableInPolyTime boundOf (encProd encSplitCNF encBits) encUnary :=
    unary_mul' (const cr) (unary_pow_const (unary_add' (unary_add'
      (unary_mul' (const 2) ((encoding_length encCNF).comp
        (SplitCNFInstance.computableInPolyTime_toCNF.comp (fst encSplitCNF encBits))))
      (length_bits.comp (snd encSplitCNF encBits))) (const 2)) dr)
  let q : List Bool → ℕ := fun x => (inD.decode x).1.shared
  have hq : ComputableInPolyTime q encBits encUnary :=
    encSplitCNF_shared_polyTime ((fst encSplitCNF encBits).comp inD.computableInPolyTime)
  let f : (List Bool × ℕ) × List Bool → Bool := fun p =>
    let decoded := inD.decode p.1.1
    !sep ⟨decoded.1.restrictLeft (fun i => p.2.getD i false), boundOf decoded⟩
  have hf : ComputableInPolyTime f (encProd (encProd encBits encUnary) encBits) encBool := by
    have hdec := inD.computableInPolyTime.comp ((fst (encProd encBits encUnary) encBits).fst')
    have hphi := SplitCNFInstance.computableInPolyTime_restrictLeft_bits.comp
      ((hdec.fst').prod (snd (encProd encBits encUnary) encBits))
    exact bool_not.comp
      (hsepPoly.comp (encCanonicalPairUnary_mk_polyTime hphi (hboundOf.comp hdec)))
  obtain ⟨D, _, hD_code, _, hD_eval⟩ :=
    Tableau.exists_uniformMultiOutputCircuit q (fun _ => 1) hq (const 1) f hf
  refine ⟨fun p => (D (encProd encSplitCNF encBits p)).code,
    hD_code.comp (id'.of_enc_eq fun _ => rfl), fun I π hsb hSπ => ?_⟩
  let x : List Bool := encProd encSplitCNF encBits (I, π)
  have hdec_x : inD.decode x = (I, π) := inD.decode_enc (I, π)
  have hq_eq : q x = I.shared := by simp only [q, hdec_x]
  obtain ⟨C, hofCode, hevalC⟩ := exists_circuit_of_eq hq_eq (D x)
  refine ⟨C, hofCode, ?_⟩
  let trunc (a : ℕ → Bool) : ℕ → Bool :=
    fun i => (List.ofFn (fun k : Fin I.shared => a k)).getD i false
  have hC_formula (a : ℕ → Bool) :
      C.eval Boolean.interpretation (fun i => a i) 0 =
        !sep ⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ := by
    rw [hevalC a, hD_eval x (fun i => a i) 0]
    have hlist : List.ofFn (fun i : Fin (q x) => a i) =
        List.ofFn (fun k : Fin I.shared => a k) :=
      List.ext_getElem (by simp only [List.length_ofFn, hq_eq]) fun _ _ _ => by
        simp only [List.getElem_ofFn]
    simp only [f, hdec_x, hlist, trunc]
  refine ⟨fun a y hA => ?_, fun a z hB => ?_⟩
  · have hmem_no : (⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ : CanonicalPairInstance) ∈
        S.canonicalPair.no := by
      rw [no_canonicalPair]
      exact (I.restrictLeft_mem_SAT_iff (trunc a)).2 ⟨y, eval_truncShared_eq_true hsb.1 hA⟩
    dsimp only; rw [hC_formula a, hno _ hmem_no, Bool.not_false]
  · let assign := buildSplitAssign I (trunc a) z
    let π' := restrictProof (assign, π)
    have hπ'_proves : S π' = I.restrictLeft (trunc a) := by
      rw [hrestEq assign π, hSπ]
      exact toCNF_restrictBy_buildSplitAssign (eval_truncShared_eq_true hsb.2 hB)
    have hπ'_len : π'.length ≤ boundOf (I, π) := by
      refine (hrestLen (assign, π)).trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left ?_ dr))
      have hass := length_encClause_buildSplitAssign_le I (trunc a) z
      simp only [length_encProd, encBits_apply, assign]; omega
    have hmem_yes : (⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ : CanonicalPairInstance) ∈
        S.canonicalPair.yes := by
      rw [yes_canonicalPair]; exact ⟨π', hπ'_proves, hπ'_len⟩
    dsimp only; rw [hC_formula a, hyes _ hmem_yes, Bool.not_true]

/-- **Weak automatability plus polynomial-time restriction implies feasible interpolation**
(extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]). -/
theorem IsWeaklyAutomatable.hasFeasibleInterpolation {S : ProofSystem encCNF UNSAT}
    (hrest : S.HasPolyTimeRestriction) (hwa : S.IsWeaklyAutomatable) :
    S.HasFeasibleInterpolation :=
  (hwa.hasPolyTimeInterpolation hrest).hasFeasibleInterpolation

end ProofSystem

end Cslib.Complexity
