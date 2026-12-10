/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelHybrids
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficiency of Figure 7 and of the reductions of Theorem 5.3

The construction of Figure 7 ([GhoshalZhouShiPeng2025], Appendix B;
`Cslib.Crypto.ProgrammablePRF.parallel`) runs in uniform polynomial time when the one-bit scheme
does and the number of output bits is computable in polynomial time from the unary parameter, and
so do the two reductions of the privacy proof (`…ParallelHybrids`).

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_isPPT`: `parallel P outLen` satisfies
  `ProgrammablePRF.IsPPT`. Key generation repeats `P.gen` (`IsPPTOn.replicate`) and samples the
  pad. Evaluation and programmed evaluation map over the keys and XOR with the pad. Programming
  traverses the pairs of keys and target bits with `P.prog` (`IsPPTOn.mapMWith`) and collects the
  copies' keys.
* `Cslib.Crypto.ProgrammablePRF.isPPTOn_parallelHopIndex`: the hop index of the reductions of the
  privacy and pseudorandomness proofs is drawn in strict polynomial time.
* `Cslib.Crypto.ProgrammablePRF.isPPT_parallelHopReduction`,
  `Cslib.Crypto.ProgrammablePRF.isPPT_parallelRtrReduction`: the reductions of the proof of
  Theorem 5.3 are uniform strict PPT when the scheme, its simulator, the family and the privacy
  adversary are.
* `Cslib.Crypto.ProgrammablePRF.computableInPolyTime_evalBits`: the copies' first bits at a
  point, which the pseudorandomness reduction of `…ParallelPseudorandom` computes.

Running times are not formalized beyond strict PPT: Theorem 5.3's bound
`O(ℓout · n · log n / δ²) · T_PRG(λ)` is about Figure 2 and is not stated, and it stays open in
#12289 with the rest of the theorem. The key-size transfer toward Theorem 5.3 is
`Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type}

/-- The one-bit word `[b]`, named so that automation sees it as one routine. -/
private def bitWord (b : Bool) : List Bool := [b]

private theorem computableInPolyTime_bitWord : ComputableInPolyTime bitWord encBool encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `List.allSome` tests that every entry is present and then concatenates the entries. -/
private theorem allSome_eq_ite {α : Type} (l : List (Option α)) :
    l.allSome = if l.all Option.isSome then some (l.flatMap fun o => o.elim [] fun a => [a])
      else none := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simp
    | some a =>
      have hcons : (some a :: l).allSome = l.allSome.map (a :: ·) := by
        simp only [List.allSome, List.mapM_cons, id_eq]
        cases List.mapM id l <;> rfl
      rw [hcons, ih]
      by_cases h : l.all Option.isSome = true <;> simp [h]

/-- Collecting the entries of a computed list of options (`List.allSome`, `none` when an entry is
missing) is deterministic polynomial time. -/
private theorem computableInPolyTime_allSome {α γ : Type} {encIn : γ ↪ List Bool}
    {enc : α ↪ List Bool} {l : γ → List (Option α)}
    (hl : ComputableInPolyTime l encIn (encList (encOption enc))) :
    ComputableInPolyTime (fun c => (l c).allSome) encIn (encOption (encList enc)) := by
  have h : ComputableInPolyTime (fun l : List (Option α) => l.allSome) (encList (encOption enc))
      (encOption (encList enc)) := by
    simp only [allSome_eq_ite]
    fun_prop
  exact h.comp hl

attribute [local fun_prop] computableInPolyTime_allSome

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
  {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}

private theorem isPPTOn_parallelProg (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encOption (encParallelProgKey encProgKey))
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        (P.parallel outLen).prog p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hprog : IsPPTOn (encProd encUnary (encProd encMasterKey (encProd encBits encBits)))
      (encOption encProgKey) (fun p => P.prog p.1 p.2.1 p.2.2.1 p.2.2.2) := hP.prog
  have hbitWord := computableInPolyTime_bitWord
  have hcopy : IsPPTOn
      (encProd (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
        (encProd encMasterKey encBool)) (encOption encProgKey)
      (fun q : (ℕ × ParallelKey MasterKey × List Bool × List Bool) × (MasterKey × Bool) =>
        P.prog q.1.1 q.2.1 q.1.2.2.1 (bitWord q.2.2)) :=
    hprog.preprocess
      (prepare := fun q : (ℕ × ParallelKey MasterKey × List Bool × List Bool) ×
        (MasterKey × Bool) => (q.1.1, q.2.1, q.1.2.2.1, bitWord q.2.2)) (by fun_prop)
  have htargets : ComputableInPolyTime
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        BitString.listXor (outLen p.1) [p.2.2.2, p.2.1.pad])
      (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (by fun_prop)
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        p.2.1.keys.zip (BitString.listXor (outLen p.1) [p.2.2.2, p.2.1.pad]))
      (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encList (encProd encMasterKey encBool)) := by
    fun_prop
  have hkeys := IsPPTOn.mapMWith
    (program := fun p kb => P.prog p.1 kb.1 p.2.2.1 (bitWord kb.2)) hcopy hlist
  have h := hkeys.map_with
    (f := fun p keys => keys.allSome.map fun keys => ParallelProgKey.mk keys p.2.1.pad)
    (by fun_prop)
  refine h.congr fun p => ?_
  simp only [parallel, bitWord, bind_pure_comp]

/-- **Efficiency of Figure 7** ([GhoshalZhouShiPeng2025], Appendix B): if the one-bit scheme `P`
runs in uniform polynomial time and the number of output bits `outLen` is computable in polynomial
time from the unary parameter, then the domain test and the four algorithms of `parallel P outLen`
run in uniform polynomial time, with master keys encoded by `encParallelKey` and programmed keys by
`encParallelProgKey`. This is strict PPT only, one component toward Theorem 5.3, whose running-time
bound is not formalized and stays open in #12289. -/
theorem parallel_isPPT (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (P.parallel outLen).IsPPT (encParallelKey encMasterKey) (encParallelProgKey encProgKey) :=
  ⟨hP.valid, by realize_ppt [parallel], by realize_ppt [parallel],
    isPPTOn_parallelProg P outLen hP houtLen, by realize_ppt [parallel]⟩

/-! ### The reductions of the proof of Theorem 5.3 -/

variable {σ Index : Type}

/-- The first bits of programmed keys at a point are deterministic polynomial time. -/
private theorem computableInPolyTime_pevalBits (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List ProgKey => P.pevalBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encProgKey))) encBits := by
  realize_ppt [pevalBits]

/-- The first bits of the copies with master keys `keys` at a point (`evalBits`) are
deterministic polynomial time. -/
theorem computableInPolyTime_evalBits (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List MasterKey => P.evalBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encMasterKey))) encBits := by
  realize_ppt [evalBits]

/-- **The random-to-random reduction is efficient**: `parallelRtrReduction P outLen sim adversary`
is uniform strict PPT when `P`, `sim` and the privacy adversary are and `outLen` is computable in
polynomial time from the unary parameter. -/
theorem isPPT_parallelRtrReduction {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (parallelRtrReduction P outLen sim adversary) := by
  have hpevalBits := computableInPolyTime_pevalBits P hP
  exact ⟨by realize_ppt [parallelRtrReduction], by realize_ppt [parallelRtrReduction]⟩

/-- A copy programmed at `x` to its own bit shifted by `dₖ` is strict PPT. -/
private theorem isPPTOn_shiftCopy (hP : P.IsPPT encMasterKey encProgKey) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encUnary))) (encOption encProgKey)
      (fun p => Prod.snd <$> P.shiftCopy p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  realize_ppt [shiftCopy, progCopy]

/-- **The hop index is drawn efficiently**: `parallelHopIndex outLen` at a security parameter
computable in polynomial time from the input is uniform strict PPT when `outLen` is computable in
polynomial time from the unary parameter. -/
theorem isPPTOn_parallelHopIndex {α : Type} {input : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param input encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn input encUnary fun a => parallelHopIndex outLen (param a) := by
  realize_ppt [parallelHopIndex]

/-- **The hop reduction is efficient**: `parallelHopReduction P outLen sim F adversary` is
uniform strict PPT when `P`, `sim`, `F` and the privacy adversary are and `outLen` is computable in
polynomial time from the unary parameter. Its hop index is drawn by
`ProbComp.sampleUniformInterval` with `n` attempts (`parallelHopIndex`). -/
theorem isPPT_parallelHopReduction {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim) {F : FunctionFamily Index} (hF : F.IsPPT encIndex)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool
      (encParallelHopState encσ encProgKey) (parallelHopReduction P outLen sim F adversary) := by
  have hidx := isPPTOn_parallelHopIndex outLen (input := encProd encUnary encUnit)
    (param := fun a : ℕ × Unit => a.1) (by fun_prop) houtLen
  have hF' : IsPPTOn (encProd encUnary (encProd encIndex encBits)) encBits
      (fun p => F.apply p.1 p.2.1 p.2.2) := hF
  have hpevalBits := computableInPolyTime_pevalBits P hP
  have hshift := isPPTOn_shiftCopy P hP
  refine ⟨by realize_ppt [parallelHopReduction], ?_⟩
  simp only [parallelHopReduction, List.range'_eq_map_range, List.mapM_map, Function.comp_def]
  ppt

end ProgrammablePRF

end Cslib.Crypto
