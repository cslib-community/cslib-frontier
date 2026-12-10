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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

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

A proof system `S` is *closed under restrictions*
(`Cslib.Complexity.ProofSystem.ClosedUnderRestrictions`) when there is a fixed polynomial `p` such
that for every partial assignment `ρ : ℕ → Option Bool` and every `S`-proof `π`, there exists an
`S`-proof `π'` of `(S π).restrictBy ρ` of length at most `p(|π|)`. **Weak automatability implies
feasible interpolation**
(`Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.hasPolyTimeInterpolation`,
extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]):
every weakly automatable proof system closed under restrictions admits polynomial-time (and hence
feasible) interpolation. Fixing `x := a` and `z := z₀` in `A(x, y) ∧ B(x, z)` when
`B(a, z₀) = true` eliminates all clauses of `B` and leaves `A(a, y)` with a proof of length at most
`p(|π|)`, so the `PromiseP` separator for `S.canonicalPair` separates `A`-extendible from
`B`-extendible shared assignments and compiles into a polynomial-size De Morgan circuit via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.

## Main definitions

* `Cslib.Complexity.SplitCNFInstance.splitVarToNat`,
  `Cslib.Complexity.SplitCNFInstance.natToSplitVar`: polynomial-time bijection between split
  variables `ℕ ⊕ (ℕ ⊕ ℕ)` and `ℕ`.
* `Cslib.Complexity.SplitCNFInstance`, `Cslib.Complexity.encSplitHalfCNF`,
  `Cslib.Complexity.encSplitCNF`: encoded split CNF pairs `(shared, left, right)` with
  `SharedBounded` and `toCNF`.
* `Cslib.Complexity.ProofSystem.ClosedUnderRestrictions`: polynomial-size closure of a
  Cook–Reckhow refutation system under arbitrary partial assignments `ρ : ℕ → Option Bool`.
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

/-- Framed encoding of `SplitCNFInstance`, with `shared` in unary and both half-formulas under
`encSplitHalfCNF`. -/
enc_structure encSplitCNF : SplitCNFInstance where
  shared : encUnary,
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

/-- Embedding of left-formula variables `ℕ ⊕ ℕ` into `ℕ`. -/
private abbrev leftVarToNat : ℕ ⊕ ℕ → ℕ :=
  splitVarToNat ∘ Sum.map id Sum.inl

/-- The left formula `I.left` restricted on its shared variables by `a : ℕ → Bool` and relabelled
into `CNF ℕ` via `splitVarToNat ∘ Sum.map id Sum.inl`. -/
private def restrictLeft (I : SplitCNFInstance) (a : ℕ → Bool) : CNF ℕ :=
  (I.left.restrictBy (Sum.elim (some ∘ a) fun _ => none)).relabel leftVarToNat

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
private theorem restrictLeft_mem_SAT_iff (I : SplitCNFInstance) (a : ℕ → Bool) :
    I.restrictLeft a ∈ SAT ↔ ∃ y : ℕ → Bool, I.left.eval (Sum.elim a y) = true := by
  let invLeft : ℕ → ℕ ⊕ ℕ := fun m => (natToSplitVar m).elim Sum.inl (Sum.elim Sum.inr Sum.inr)
  have hrel : I.restrictLeft a ∈ SAT ↔
      (I.left.restrictBy (Sum.elim (some ∘ a) fun _ => none)).Satisfiable :=
    ⟨fun ⟨σ, hσ⟩ => ⟨σ ∘ leftVarToNat, by simpa only [restrictLeft, CNF.eval_relabel] using hσ⟩,
     fun ⟨τ, hτ⟩ => ⟨τ ∘ invLeft, by
       have hcomp : (τ ∘ invLeft) ∘ leftVarToNat = τ :=
         funext fun v => by rcases v with i | j <;> simp [invLeft, leftVarToNat]
       simpa only [restrictLeft, CNF.eval_relabel, hcomp] using hτ⟩⟩
  rw [hrel, CNF.satisfiable_restrictBy_iff]
  refine ⟨fun ⟨σ, hσ_ext, hσ_eval⟩ => ⟨σ ∘ Sum.inr, ?_⟩, fun ⟨y, hy⟩ => ⟨Sum.elim a y, ?_, hy⟩⟩
  · have heq : Sum.elim a (σ ∘ Sum.inr) = σ :=
      funext fun
        | .inl i => (hσ_ext (.inl i) (a i) rfl).symm
        | .inr _ => rfl
    rwa [heq]
  · rintro (i | j) b hb
    · exact Option.some.inj hb
    · cases hb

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

/-- Computing `I.restrictLeft (fun i => w.getD i false)` from `(I, w)` runs in polynomial time,
capping binary shared-variable indices `i` by `w.length` in unary. -/
private theorem computableInPolyTime_restrictLeft_bits :
    ComputableInPolyTime
      (fun p : SplitCNFInstance × List Bool => p.1.restrictLeft fun i => p.2.getD i false)
      (encProd encSplitCNF encBits) encCNF := by
  have hρ : ComputableInPolyTime
      (fun q : (SplitCNFInstance × List Bool) × (ℕ ⊕ ℕ) =>
        Sum.elim (some ∘ fun i => q.1.2.getD i false) (fun _ => none) q.2)
      (encProd (encProd encSplitCNF encBits) (encSum encNat encNat)) (encOption encBool) := by
    have heq : (fun q : (SplitCNFInstance × List Bool) × (ℕ ⊕ ℕ) =>
        Sum.elim (some ∘ fun i => q.1.2.getD i false) (fun _ => none) q.2) =
        fun q => q.2.elim (fun i => some (q.1.2.getD (min q.1.2.length i) false))
          (fun _ => none) := by
      funext ⟨⟨_, w⟩, v⟩
      rcases v with i | j
      · simp only [Sum.elim_inl, Function.comp_apply, Option.some.injEq, List.getD_eq_getElem?_getD]
        by_cases hi : i < w.length
        · rw [Nat.min_eq_right (Nat.le_of_lt hi)]
        · have hge : w.length ≤ i := Nat.le_of_not_lt hi
          rw [Nat.min_eq_left hge, List.getElem?_eq_none hge, List.getElem?_eq_none le_rfl]
      · rfl
    rw [heq]
    realize_ppt
  have hrel : ComputableInPolyTime leftVarToNat (encSum encNat encNat) encNat := by
    have heq : leftVarToNat = fun v : ℕ ⊕ ℕ => v.elim (fun i => 2 * i) (fun j => 4 * j + 1) :=
      funext fun v => by rcases v with i | j <;> rfl
    rw [heq]
    realize_ppt
  exact (CNF.computableInPolyTime_relabel hrel).comp
    (computableInPolyTime_restrictBy (by realize_ppt) hρ)

private def splitAssignMap (a z : ℕ → Bool) (m : ℕ) : Option Bool :=
  match natToSplitVar m with
  | .inl i => some (a i)
  | .inr (.inl _) => none
  | .inr (.inr k) => some (z k)

private theorem toCNF_restrictBy_splitAssignMap {I : SplitCNFInstance} {a z : ℕ → Bool}
    (hz : I.right.eval (Sum.elim a z) = true) :
    I.toCNF.restrictBy (splitAssignMap a z) = I.restrictLeft a := by
  have hto : I.toCNF =
      I.left.relabel leftVarToNat ++ I.right.relabel (splitVarToNat ∘ Sum.map id Sum.inr) := by
    unfold toCNF CNF.appendShared CNF.relabel Clause.relabel leftVarToNat
    rw [List.map_append, List.map_map, List.map_map]
    congr 1 <;> refine List.map_congr_left fun c _ => ?_ <;>
      · dsimp only [Function.comp_apply]
        rw [List.map_map]
        exact List.map_congr_left fun ⟨v, _⟩ _ => by rcases v with _ | _ <;> rfl
  have hleft_map : splitAssignMap a z ∘ leftVarToNat = Sum.elim (some ∘ a) (fun _ => none) :=
    funext fun v => by rcases v with i | j <;> simp [leftVarToNat, splitAssignMap]
  have hright_nil : I.right.restrictBy
      (splitAssignMap a z ∘ (splitVarToNat ∘ Sum.map id Sum.inr)) = [] := by
    rw [CNF.restrictBy, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro d hd
    rw [decide_eq_true_eq]
    intro hall
    obtain ⟨⟨v, pol⟩, hl, heval⟩ :=
      (Clause.eval_eq_true_iff _ d).1 ((CNF.eval_eq_true_iff _ _).1 hz d hd)
    rcases v with i | k <;> exact hall _ hl (by simpa [splitAssignMap] using heval)
  rw [hto, CNF.restrictBy_append, CNF.restrictBy_relabel, CNF.restrictBy_relabel,
    hleft_map, hright_nil]
  simp only [CNF.relabel, List.map_nil, List.append_nil]
  rfl

end SplitCNFInstance

open SplitCNFInstance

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
    rw [← hcode]
    enc_len
  have henc_in : (encProd encSplitCNF encBits (I, π)).length + 1 ≤
      2 * ((encSplitCNF I).length + π.length) + 2 := by enc_len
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
  refine ⟨fun p => extract (p.1, t p.2), by realize_ppt,
    fun I π hsb hSπ => hcorr I (t π) hsb ((htEq π).trans hSπ)⟩

/-- A Cook–Reckhow refutation system `S` for `UNSAT` is **closed under restrictions**
[BonetPitassiRaz2000], [Pudlak2003], [AtseriasBonet2004] if there is a polynomial `p` such that
every `S`-proof `π` under any partial assignment `ρ : ℕ → Option Bool` admits an `S`-proof `π'` of
`(S π).restrictBy ρ` of length at most `p(|π|)`. -/
@[expose] def ClosedUnderRestrictions (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ p : Polynomial ℕ, ∀ (ρ : ℕ → Option Bool) (π : List Bool),
    ∃ π' : List Bool, S π' = (S π).restrictBy ρ ∧ π'.length ≤ p.eval π.length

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

/-- **Weak automatability plus closure under restrictions implies polynomial-time interpolation**
(extending the automatizable case of
[Bonet, Pitassi and Raz, Section 1.1, Theorem 1.1 (p. 1941)][BonetPitassiRaz2000] via
[Pudlák][Pudlak2003] and [Atserias and Bonet][AtseriasBonet2004]): any weakly automatable
Cook–Reckhow refutation system `S` closed under restrictions admits polynomial-time
interpolation. -/
theorem IsWeaklyAutomatable.hasPolyTimeInterpolation {S : ProofSystem encCNF UNSAT}
    (hrest : S.ClosedUnderRestrictions) (hwa : S.IsWeaklyAutomatable) :
    S.HasPolyTimeInterpolation := by
  obtain ⟨sep, hsepPoly, hyes, hno⟩ :=
    mem_PromiseP_iff.1 (isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.1 hwa)
  obtain ⟨pr, hpr⟩ := hrest
  let boundOf : SplitCNFInstance × List Bool → ℕ := fun p => pr.eval p.2.length
  have hboundOf : ComputableInPolyTime boundOf (encProd encSplitCNF encBits) encUnary :=
    (unary_eval pr).comp (length_bits.comp (snd' id'))
  let F : (SplitCNFInstance × List Bool) × List Bool → List Bool := fun p =>
    [!sep ⟨p.1.1.restrictLeft fun i => p.2.getD i false, boundOf p.1⟩]
  have hF : ComputableInPolyTime F
      (encProd (encProd encSplitCNF encBits) encBits) encBits := by
    have hrl := SplitCNFInstance.computableInPolyTime_restrictLeft_bits
    dsimp only [F]
    realize_ppt
  obtain ⟨circuits, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encProd encSplitCNF encBits) (n := fun p => p.1.shared) (m := fun _ => 1)
    (by realize_ppt) (const 1) hF
  refine ⟨fun p => (circuits p).code, hcode, fun I π hsb hSπ =>
    ⟨circuits (I, π), Circuit.ofCode_code _, ?_⟩⟩
  let trunc (a : ℕ → Bool) : ℕ → Bool :=
    fun i => (List.ofFn (fun k : Fin I.shared => a k)).getD i false
  have hC_formula (a : ℕ → Bool) :
      (circuits (I, π)).eval Boolean.interpretation (fun i => a i) 0 =
        !sep ⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ := by
    simpa only [F, trunc, Fin.val_zero, List.getD_cons_zero] using hsem (I, π) (fun i => a i) 0
  refine ⟨fun a y hA => ?_, fun a z hB => ?_⟩
  · have hmem_no : (⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ : CanonicalPairInstance) ∈
        S.canonicalPair.no := by
      rw [no_canonicalPair]
      exact (I.restrictLeft_mem_SAT_iff (trunc a)).2 ⟨y, eval_truncShared_eq_true hsb.1 hA⟩
    dsimp only
    rw [hC_formula a, hno _ hmem_no, Bool.not_false]
  · obtain ⟨π', hSπ', hlen'⟩ := hpr (splitAssignMap (trunc a) z) π
    have hπ'_proves : S π' = I.restrictLeft (trunc a) := by
      rw [hSπ', hSπ]
      exact toCNF_restrictBy_splitAssignMap (eval_truncShared_eq_true hsb.2 hB)
    have hmem_yes : (⟨I.restrictLeft (trunc a), boundOf (I, π)⟩ : CanonicalPairInstance) ∈
        S.canonicalPair.yes := by
      rw [yes_canonicalPair]
      exact ⟨π', hπ'_proves, hlen'⟩
    dsimp only
    rw [hC_formula a, hyes _ hmem_yes, Bool.not_true]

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
