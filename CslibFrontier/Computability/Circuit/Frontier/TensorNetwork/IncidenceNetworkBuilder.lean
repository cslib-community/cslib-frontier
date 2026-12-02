/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedPolyTime
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntryPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Computing the incidence network of one degree array

The input to a contraction in Lemma D.2 of [OpenAI2026ETH] (pp. 55–56) consists of the
precision, truncation order, number of rows and a described network. Building it requires
enumerating the incidences of each group pair, calculating the widths and offsets of wire
blocks, and writing the tests, variables, ports and padding into the row and column descriptors.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

private theorem residueClass_pt {J m g : α → ℕ}
    (hJ : ComputableInPolyTime J input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => List.residueClass (J x) (m x) (g x)) input
      (encList encUnary) := by
  let hp := fst input encUnary
  exact filterWithInput (test := fun (x : α) i => decide (i % J x = g x)) (range.comp hm)
    (decide_eq' (unary_mod' (snd input encUnary) (hJ.comp hp)) (hg.comp hp))

private theorem pairInc_pt {J g h : α → ℕ} {sys : α → List (List (List ℕ))}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun x => pairInc (J x) (sys x) (g x) (h x)) input encIncidences := by
  let ei := encProd encUnary encUnary
  let ep := encProd input ei
  have hx := fst input ei
  have hip := snd input ei
  have htest := listGetDWithInput (hsys.comp hx) ((fst encUnary encUnary).comp hip) []
  have hvars := computableInPolyTime_equationVars.comp htest
  have hctx := fst ep encNat
  have hfilter := filterWithInput (test := fun (p : α × ℕ × ℕ) v => decide (v % J p.1 = h p.1))
    hvars (decide_eq' (binary_mod.comp ((snd ep encNat).prod
      (unary_to_binary.comp ((hJ.comp hx).comp hctx))))
      (unary_to_binary.comp ((hh.comp hx).comp hctx)))
  have hpair := mapWithInput (f := fun (p : α × ℕ × ℕ) v => (p.2.2, v))
    hfilter ((unary_to_binary.comp (((snd encUnary encUnary).comp hip).comp hctx)).prod
      (snd ep encNat))
  exact flatMapWithInput
    (f := fun (x : α) (p : ℕ × ℕ) =>
      ((equationVars ((sys x).getD p.1 [])).filter (· % J x = h x)).map fun v => (p.2, v))
    ((zipIdx encUnary).comp (residueClass_pt hJ ((length_list encSparseEquation).comp hsys) hg))
    hpair

private theorem block_pt {J g h : α → ℕ} {sys : α → List (List (List ℕ))} {d : α → List ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hd : ComputableInPolyTime d input (encList encUnary))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun x => (pairInc (J x) (sys x) (g x) (h x),
      (d x).getD (g x * J x + h x) 0)) input encBlock :=
  (pairInc_pt hJ hsys hg hh).prod (listGetDWithInput hd (unary_add' (unary_mul' hg hJ) hh) 0)

private theorem blockWidth_pt {J b : α → ℕ} {sys : α → List (List (List ℕ))} {d : α → List ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hd : ComputableInPolyTime d input (encList encUnary))
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => blockWidth (J x) (sys x) (d x) (b x)) input encUnary :=
  blockWires_polyTime.comp (block_pt hJ hsys hd (unary_div' hb hJ) (unary_mod' hb hJ))

private theorem blockStart_pt {b : α → ℕ} {w : α → ℕ → ℕ}
    (hb : ComputableInPolyTime b input encUnary)
    (hw : ComputableInPolyTime (fun p : α × ℕ => w p.1 p.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime (fun x => List.blockStart (w x) (b x)) input encUnary :=
  unary_sum.comp (mapWithInput (f := w) (range.comp hb) hw)

private theorem blockRange_pt {b : α → ℕ} {w : α → ℕ → ℕ}
    (hb : ComputableInPolyTime b input encUnary)
    (hw : ComputableInPolyTime (fun p : α × ℕ => w p.1 p.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime (fun x => List.blockRange (w x) (b x)) input (encList encNat) := by
  simp only [List.blockRange, List.range'_eq_map_range]
  apply mapWithInput (f := fun (x : α) i => List.blockStart (w x) (b x) + i)
    (range.comp (hw.comp (id'.prod hb)))
  exact unary_to_binary.comp (unary_add' ((blockStart_pt hb hw).comp (fst input encUnary))
    (snd input encUnary))

private theorem groupPorts_pt {J : α → ℕ} {b w : α → ℕ → ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hb : ComputableInPolyTime (fun p : α × ℕ => b p.1 p.2) (encProd input encUnary) encUnary)
    (hw : ComputableInPolyTime (fun p : α × ℕ => w p.1 p.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime
      (fun x => (List.range (J x)).flatMap fun j => List.blockRange (w x) (b x j))
      input (encList encNat) := by
  apply flatMapWithInput (f := fun (x : α) j => List.blockRange (w x) (b x j)) (range.comp hJ)
  have hctx := fst (encProd input encUnary) encUnary
  exact blockRange_pt (w := fun (p : α × ℕ) => w p.1) hb
    (hw.comp (((fst input encUnary).comp hctx).prod (snd (encProd input encUnary) encUnary)))

/-- Construct the entire input to one truncated contraction in polynomial time, including
the wire lists, grouped equations, variable descriptors, and any required padding. The index
is binary and the degree cap and number of variables are unary. -/
theorem indexedNetwork_polyTime {K n i : α → ℕ} {sys : α → List (List (List ℕ))}
    (hK : ComputableInPolyTime K input encUnary) (hn : ComputableInPolyTime n input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun x => indexedNetwork (K x) (n x) (sys x) (i x))
      input (encTrunc encDesc) := by
  let J (x : α) := Nat.ceilQuarter (n x)
  let d (x : α) := arrayOfIndex (J x) (K x) (i x)
  let w (x : α) := blockWidth (J x) (sys x) (d x)
  let eg := encProd input encUnary
  let egh := encProd eg encUnary
  have hJ : ComputableInPolyTime J input encUnary := unary_ceilQuarter.comp hn
  have hd : ComputableInPolyTime d input (encList encUnary) :=
    arrayOfIndex_polyTime.comp ((hJ.prod hK).prod hi)
  have hx := fst input encUnary
  have hg := snd input encUnary
  have hxg := fst eg encUnary
  have hh := snd eg encUnary
  have hxx := hx.comp hxg
  have hJ₂ := hJ.comp hxx
  have hg₂ := hg.comp hxg
  have hgh := unary_add' (unary_mul' hg₂ hJ₂) hh
  have hhg := unary_add' (unary_mul' hh hJ₂) hg₂
  have hw : ComputableInPolyTime (fun p : α × ℕ => w p.1 p.2) eg encUnary :=
    blockWidth_pt (hJ.comp hx) (hsys.comp hx) (hd.comp hx) hg
  have hw₂ : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => w p.1.1 p.2) egh encUnary :=
    hw.comp (hxx.prod hh)
  -- Each row and column sees the same pair blocks in its own port order.
  have hrows := groupPorts_pt (w := fun (p : α × ℕ) => w p.1)
    (b := fun (p : α × ℕ) k => p.2 * J p.1 + k) (hJ.comp hx) hgh hw₂
  have hcols := groupPorts_pt (w := fun (p : α × ℕ) => w p.1)
    (b := fun (p : α × ℕ) k => k * J p.1 + p.2) (hJ.comp hx) hhg hw₂
  have hblockR := mapWithInput (f := fun (p : α × ℕ) k =>
    (pairInc (J p.1) (sys p.1) p.2 k, (d p.1).getD (p.2 * J p.1 + k) 0))
    (range.comp (hJ.comp hx)) (block_pt hJ₂ (hsys.comp hxx) (hd.comp hxx) hg₂ hh)
  have hblockC := mapWithInput (f := fun (p : α × ℕ) k =>
    (pairInc (J p.1) (sys p.1) k p.2, (d p.1).getD (k * J p.1 + p.2) 0))
    (range.comp (hJ.comp hx)) (block_pt hJ₂ (hsys.comp hxx) (hd.comp hxx) hh hg₂)
  have hgroup := residueClass_pt (hJ.comp hx)
    (((length_list encSparseEquation).comp hsys).comp hx) hg
  have htests := mapWithInput (f := fun (p : α × ℕ) j => (sys p.1).getD j [])
    hgroup (listGetDWithInput (hsys.comp hxx) hh [])
  have hvars : ComputableInPolyTime
      (fun p : α × ℕ => List.residueClass (J p.1) (n p.1) p.2) eg (encList encNat) := by
    simpa only [Function.comp_def, List.map_id_fun', id_eq] using
      (map unary_to_binary).comp (residueClass_pt (hJ.comp hx) (hn.comp hx) hg)
  have hP := unary_add' hn (const 1)
  let ec := encSum encColDesc (encList encNat)
  let ev := DescribedNetwork.encVertex encDesc
  have hr := hrows.prod ((sumInl encRowDesc ec).comp
    ((hP.comp hx).prod ((hP.comp hx).prod (htests.prod hblockR))))
  have hc := hcols.prod ((sumInr encRowDesc ec).comp ((sumInl encColDesc (encList encNat)).comp
    ((hP.comp hx).prod (hvars.prod hblockC))))
  have hrange := range.comp hJ
  have hrlist := mapWithInput (f := fun (x : α) g =>
    rowVertex (n x + 1) (n x + 1) (J x) (sys x) (d x) g) hrange hr
  have hclist := mapWithInput (f := fun (x : α) g =>
    colVertex (n x + 1) (J x) (n x) (sys x) (d x) g) hrange hc
  -- A dead array has its isolated zero row and padding, and no group columns.
  have hJJ := unary_mul' hJ hJ
  have hsel := mapWithInput (f := fun (x : α) j => (d x).getD j 0) (range.comp hJJ)
    (listGetDWithInput (hd.comp hx) hg 0)
  have hlive : ComputableInPolyTime (fun x => live (J x) (K x) (d x)) input encBool :=
    unary_le' (unary_sum.comp hsel) hK
  have hM : ComputableInPolyTime (fun x => mainWires (J x) (K x) (sys x) (d x))
      input encUnary := ComputableInPolyTime.ite hlive (blockStart_pt (w := w) hJJ hw) (const 0)
  have hs := unary_mul' hn ((unary_clog_const 2).comp ((unary_clog_const 2).comp hn))
  have hq := unary_sub' hs hM
  have he := unary_to_binary.comp (unary_add' (hM.comp hx) hg)
  have hpads (f : ℕ → List ℕ × Desc)
      (hf : ComputableInPolyTime f encNat ev) :=
    mapWithInput (f := fun (x : α) j => f (mainWires (J x) (K x) (sys x) (d x) + j))
      (range.comp hq) (hf.comp he)
  have hpadR := hpads padRow ((cons' id' (const [])).prod (const _))
  have hpadC := hpads padCol ((cons' id' (const [])).prod (const _))
  have hrout := listAppend' (ComputableInPolyTime.ite hlive hrlist (const [deadRow])) hpadR
  have hcout := listAppend' (ComputableInPolyTime.ite hlive hclist (const [])) hpadC
  -- The contraction input stores the number of rows in binary and the edge count in unary.
  have hnet := (unary_add' hM hq).prod (listAppend' hrout hcout)
  have hmk := of_eq (encIn := encProd encUnary (encList ev))
    (encOut := DescribedNetwork.encDescribed encDesc)
    (f := fun p : ℕ × List (List ℕ × Desc) => (⟨p.1, p.2⟩ : DescribedNetwork Desc))
    fun _ => rfl
  exact hP.prod (hP.prod ((unary_to_binary.comp ((length_list ev).comp hrout)).prod
    (hmk.comp hnet)))

end Cslib.Circuits.Frontier.IncidenceNetwork
