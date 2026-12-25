/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Certificates and refuters for circuits of weft two

The claims of `WeftOne.claimsGive` certify the value of a wire whose checks hold. When the wire has
weft at most two, the checks can be chosen of weft at most one, so a check is in turn refuted by
claims for the opposite value whose own checks have weft zero. This file lists both for a gate
list:

* `outerCerts`: the claims that make the output true and all of whose checks are *light*, of weft at
  most one and depth at most `d`;
* `refuters`: the claims that are valid (`WeftOne.claimsValidFor`) for the opposite of a check of
  given claims.

A satisfying input of a circuit of weft at most two and depth at most `d` has an outer certificate
all of whose refuters have a check that fails on the input (`exists_outerCert`), and any such pair
of an input and an outer certificate shows that the output is true
(`eval_of_forall_refuter`). The weft and the depth of the wires are computed with a cap
(`cappedDepths`), which keeps the test polynomial-time.

## Main definitions

* `Cslib.Complexity.WCS.ToDominatingSet.cappedDepths`: the depths of the wires for a gate cost,
  capped.
* `Cslib.Complexity.WCS.ToDominatingSet.lightWire`: whether a wire has weft at most one and depth
  at most `d`.
* `Cslib.Complexity.WCS.ToDominatingSet.outerCerts`,
  `Cslib.Complexity.WCS.ToDominatingSet.refuters`: the certificates of the two levels.

## Main results

* `Cslib.Complexity.WCS.ToDominatingSet.exists_outerCert`,
  `Cslib.Complexity.WCS.ToDominatingSet.eval_of_forall_refuter`: completeness and soundness.
* `Cslib.Complexity.WCS.ToDominatingSet.computableInPolyTime_outerCerts`,
  `Cslib.Complexity.WCS.ToDominatingSet.computableInPolyTime_refuters`: both lists are
  polynomial-time for a fixed depth.
-/

public section

namespace Cslib.Complexity.WCS.ToDominatingSet

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM ToClique
open WeftOne (encClaimList)

/-! ### Capped depths -/

/-- The depth of a gate from those of its arguments, for the cost `cost` of its number of arguments,
capped at `cap`. -/
@[expose]
def cappedDepthOp (cost : ℕ → ℕ) (cap : ℕ) (_op : Unbounded.Op) (l : List ℕ) : ℕ :=
  min cap (l.foldl max 0 + cost l.length)

/-- The depths of the wires of a gate list from `n` inputs, for the cost `cost` of a gate of a given
number of arguments, capped at `cap`. -/
@[expose]
def cappedDepths (cost : ℕ → ℕ) (cap n : ℕ) (gates : List (Unbounded.Op × List ℕ)) : List ℕ :=
  gates.foldl (fun l g => l ++ [cappedDepthOp cost cap g.1 (g.2.map (l.getD · 0))])
    (List.replicate n 0)

private theorem min_foldl_max (cap : ℕ) (l : List ℕ) (a : ℕ) :
    (l.map (min cap)).foldl max (min cap a) = min cap (l.foldl max a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← min_max_distrib_left, ih]

/-- The capped depths are the depths of the code, capped. -/
theorem getD_cappedDepths {cost : ℕ → ℕ} {cap n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) (w : ℕ) :
    (cappedDepths cost cap n gates).getD w 0 =
      min cap ((evalCode (depthInterpretation (σ := Unbounded.signature) fun op => cost op.arity) 0
        (List.replicate n 0) gates).getD w 0) := by
  have heq : cappedDepths cost cap n gates = _ := foldl_eq_evalCode (σ := Unbounded.signature)
    (cappedDepthOp cost cap) 0 _ (length_eq_arity_of_isCodeFrom h)
  rw [heq]
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hw | hw
    · rw [getD_evalCode_of_lt _ _ _ _ (by simpa using hw),
        getD_evalCode_of_lt _ _ _ _ (by simpa using hw)]
      simp [hw]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
    rcases hg : gates[j]? with _ | g
    · have := List.getElem?_eq_none_iff.1 hg
      rw [List.getD_eq_default _ _ (by simpa using this),
        List.getD_eq_default _ _ (by simpa using this), Nat.min_zero]
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨hlen, hlt⟩ := h.getElem j hj
    rw [getD_evalCode_eq_map (σ := Unbounded.signature) (cappedDepthOp cost cap) (fun _ _ => rfl) 0
        List.length_replicate h hg,
      getD_evalCode_eq_map (σ := Unbounded.signature)
        (fun op l => l.foldl max 0 + cost op.arity) (fun op a => by
          simp [depthInterpretation, Fin.foldl_eq_finRange_foldl, List.ofFn_eq_map,
            List.foldl_map]) 0 List.length_replicate h hg,
      cappedDepthOp, List.map_congr_left fun c hc => ih c (by simpa using hlt c hc)]
    have := min_foldl_max cap (gates[j].2.map ((evalCode (depthInterpretation
      (σ := Unbounded.signature) fun op => cost op.arity) 0 (List.replicate n 0) gates).getD · 0)) 0
    rw [List.map_map, Nat.min_zero] at this
    rw [show (fun c => min cap _) = min cap ∘ _ from rfl, this, List.length_map, hlen]
    simp only [Unbounded.signature]
    omega

/-- Whether wire `w` has weft at most one and depth at most `d`. -/
@[expose]
def lightWire (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ) : Bool :=
  decide (w < n + gates.length) &&
    decide ((cappedDepths (fun m => if 2 < m then 1 else 0) 2 n gates).getD w 0 ≤ 1) &&
    decide ((cappedDepths (fun _ => 1) (d + 1) n gates).getD w 0 ≤ d)

/-- A wire is light exactly when it is a wire of weft at most one and depth at most `d`. -/
theorem lightWire_iff {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {w : ℕ} :
    lightWire d n gates w = true ↔ w < n + gates.length ∧
      (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD w 0 ≤ 1 ∧
      (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0 ≤ d := by
  rw [lightWire, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, getD_cappedDepths h, getD_cappedDepths h, and_assoc]
  refine and_congr_right' (and_congr ?_ ?_)
  · change min 2 ((evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0 _ _).getD
      w 0) ≤ 1 ↔ _
    omega
  · change min (d + 1) ((evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 _ _).getD
      w 0) ≤ d ↔ _
    omega

/-! ### Certificates of the two levels -/

/-- The outer certificates for output `o`: at most `2 ^ d` claims that make it true and whose checks
are light. -/
@[expose]
def outerCerts (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) :
    List (List (ℕ × Bool)) :=
  (ForMathlib.List.listsUpTo (claimUniverse n gates.length) (2 ^ d)).filter fun cl =>
    WeftOne.claimsGive n gates (o, true) cl &&
      (cl.flatMap (WeftOne.claimChecks n gates)).all fun e => lightWire d n gates e.1

/-- The refuters of claims: at most `2 ^ d` claims that are valid for the opposite of one of their
checks. -/
@[expose]
def refuters (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (cl : List (ℕ × Bool)) :
    List (List (ℕ × Bool)) :=
  (ForMathlib.List.listsUpTo (claimUniverse n gates.length) (2 ^ d)).filter fun cl' =>
    (cl.flatMap (WeftOne.claimChecks n gates)).any fun e =>
      WeftOne.claimsValidFor d n gates (e.1, !e.2) cl'

/-- Membership in `refuters`. -/
theorem mem_refuters {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    {cl cl' : List (ℕ × Bool)} :
    cl' ∈ refuters d n gates cl ↔ (cl'.length ≤ 2 ^ d ∧ ∀ c ∈ cl', c.1 < n + gates.length) ∧
      ∃ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        WeftOne.claimsValidFor d n gates (e.1, !e.2) cl' = true := by
  simp only [refuters, List.mem_filter, ForMathlib.List.mem_listsUpTo, mem_claimUniverse,
    List.any_eq_true]

/-- The checks of a refuter are at small depth at most `d`. -/
theorem smallDepths_le_of_mem_refuters {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    {cl cl' : List (ℕ × Bool)} (h : cl' ∈ refuters d n gates cl) :
    ∀ e ∈ cl'.flatMap (WeftOne.claimChecks n gates),
      (WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d :=
  let ⟨_, _, hvalid⟩ := (mem_refuters.1 h).2
  WeftOne.smallDepths_le_of_claimsValidFor hvalid

/-- **Completeness.** An input accepted by a circuit of weft at most two and depth at most `d` has
an outer certificate such that every refuter has a check that fails on the input. -/
theorem exists_outerCert {d n : ℕ} (c : Circuit Unbounded.signature n 1) (hw : c.weft ≤ 2)
    (hd : c.depth ≤ d) (x : BitString n) (hx : c.eval Unbounded.interpretation x 0 = true) :
    ∃ cl ∈ outerCerts d n c.code.1 (c.outputs 0).toNat, ∀ cl' ∈ refuters d n c.code.1 cl,
      ¬∀ e ∈ cl'.flatMap (WeftOne.claimChecks n c.code.1),
        (evalCode Unbounded.interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2 := by
  have h := c.isCodeFrom_code
  rw [c.eval_eq_getD Unbounded.interpretation false] at hx
  obtain ⟨cl, hlen, hcorr, hgive, hchk⟩ := WeftOne.exists_claimsGive (t := 1) (d := d) h
    (List.length_ofFn (f := x)) (c.toNat_outputs_lt 0)
    (by simpa only [Circuit.getD_evalCode_depthInterpretation] using c.weft_le_iff.1 hw 0)
    (by simpa only [Circuit.getD_evalCode_depthInterpretation] using
      (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hd))
  rw [hx] at hgive
  refine ⟨cl, List.mem_filter.2 ⟨ForMathlib.List.mem_listsUpTo.2
    ⟨hlen, fun e he => mem_claimUniverse.2 (hcorr e he).1⟩, Bool.and_eq_true_iff.2
      ⟨hgive, List.all_eq_true.2 fun e he => (lightWire_iff h).2 (hchk e he)⟩⟩,
    fun cl' hcl' hall => ?_⟩
  obtain ⟨-, e, he, hvalid⟩ := mem_refuters.1 hcl'
  have h₁ := WeftOne.eval_of_claimsGive h (Bool.and_eq_true_iff.1 hvalid).1 List.length_ofFn hall
  have h₂ := WeftOne.checks_correct h List.length_ofFn (fun c hc => (hcorr c hc).2) e he
  exact Bool.not_ne_self e.2 (h₁.symm.trans h₂)

/-- **Soundness.** If every refuter of an outer certificate has a check that fails on an input, the
circuit accepts the input. -/
theorem eval_of_forall_refuter {d n : ℕ} (c : Circuit Unbounded.signature n 1)
    {cl : List (ℕ × Bool)} (hcl : cl ∈ outerCerts d n c.code.1 (c.outputs 0).toNat)
    (x : BitString n) (hx : ∀ cl' ∈ refuters d n c.code.1 cl,
      ¬∀ e ∈ cl'.flatMap (WeftOne.claimChecks n c.code.1),
        (evalCode Unbounded.interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2) :
    c.eval Unbounded.interpretation x 0 = true := by
  have h := c.isCodeFrom_code
  obtain ⟨hgive, hlight⟩ := Bool.and_eq_true_iff.1 (List.mem_filter.1 hcl).2
  rw [c.eval_eq_getD Unbounded.interpretation false]
  refine WeftOne.eval_of_claimsGive h hgive List.length_ofFn fun e he => ?_
  by_contra hne
  obtain ⟨hlt, hw, hd⟩ := (lightWire_iff h).1 (List.all_eq_true.1 hlight e he)
  obtain ⟨cl', hlen, hcorr, hvalid⟩ :=
    WeftOne.exists_claimsValidFor h (List.length_ofFn (f := x)) hlt hw hd
  rw [Bool.eq_not_iff.2 hne] at hvalid
  exact hx cl' (mem_refuters.2 ⟨⟨hlen, fun c hc => (hcorr c hc).1⟩, e, he, hvalid⟩)
    (WeftOne.checks_correct h List.length_ofFn fun c hc => (hcorr c hc).2)

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {nf : γ → ℕ}
  {gf : γ → List (Unbounded.Op × List ℕ)}

private theorem computableInPolyTime_cappedDepths {cost : ℕ → ℕ} (cap : ℕ)
    (hcost : ComputableInPolyTime cost encUnary encUnary)
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a => cappedDepths cost cap (nf a) (gf a)) encIn
      (encList encUnary) := by
  have hop : ComputableInPolyTime (fun l : List ℕ => cappedDepthOp cost cap .not l)
      (encList encUnary) encUnary := by
    have hlen := hcost.comp (g := fun l : List ℕ => l.length) (encIn := encList encUnary)
      (by fun_prop)
    have hmax : ComputableInPolyTime (fun l : List ℕ => l.foldl (fun a b => max a (min cap b)) 0)
        (encList encUnary) encUnary :=
      .foldl_of_bounded_growth (encA := encUnary) (growth := cap) .id' (.const 0) (by fun_prop)
        fun a b => by simp only [encUnary_apply, List.length_replicate]; omega
    refine (by fun_prop : ComputableInPolyTime (fun l : List ℕ =>
      min cap (l.foldl (fun a b => max a (min cap b)) 0 + cost l.length)) (encList encUnary)
      encUnary).of_enc_eq fun l => congrArg encUnary ?_
    have := min_foldl_max cap l 0
    rw [Nat.min_zero, List.foldl_map] at this
    rw [this, cappedDepthOp]
    omega
  refine ComputableInPolyTime.foldl_of_bounded_growth (encA := Circuit.encGate Unbounded.encOp) hg
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)) ?_
    (growth := 2 * cap + 5) fun l g => ?_
  · exact ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' (hop.comp
        (ComputableInPolyTime.mapWithInput (by fun_prop)
          (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
            0 (by fun_prop) (by fun_prop)))) (by fun_prop))
  · have : cappedDepthOp cost cap g.1 (g.2.map (l.getD · 0)) ≤ cap := min_le_left _ _
    enc_len [encList_append, List.append_nil]

@[local fun_prop]
private theorem computableInPolyTime_lightWire (d : ℕ) {wf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hw : ComputableInPolyTime wf encIn encNat) :
    ComputableInPolyTime (fun a => lightWire d (nf a) (gf a) (wf a)) encIn encBool := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    (computableInPolyTime_cappedDepths (cost := fun m => if 2 < m then 1 else 0) 2 (by polytime)
      hn hg) hw
  have _ := ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    (computableInPolyTime_cappedDepths (cost := fun _ => 1) (d + 1) (.const 1) hn hg) hw
  polytime [lightWire]

private theorem computableInPolyTime_claimLists (d : ℕ)
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a =>
      ForMathlib.List.listsUpTo (claimUniverse (nf a) (gf a).length) (2 ^ d)) encIn
      (encList encClaimList) :=
  ComputableInPolyTime.listsUpTo (encA := encProd encUnary encBool) (by fun_prop [claimUniverse]) _

/-- **Listing the outer certificates is polynomial-time**, for a fixed depth. -/
theorem computableInPolyTime_outerCerts (d : ℕ) {of : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime of encIn encNat) :
    ComputableInPolyTime (fun a => outerCerts d (nf a) (gf a) (of a)) encIn
      (encList encClaimList) := by
  have _ := computableInPolyTime_claimLists d hn hg
  polytime [outerCerts]

/-- **Listing the refuters of claims is polynomial-time**, for a fixed depth. -/
theorem computableInPolyTime_refuters (d : ℕ) {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => refuters d (nf a) (gf a) (cf a)) encIn
      (encList encClaimList) := by
  have _ := computableInPolyTime_claimLists d hn hg
  polytime [refuters]

end PolyTime

end Cslib.Complexity.WCS.ToDominatingSet
