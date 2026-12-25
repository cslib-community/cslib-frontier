/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactLocalDecode
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerVerdict
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketHeadExpr
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipeCount
public import CslibFrontier.Computability.WordRAM.Trace.ProgramTapeWords
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeVerdictPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# The owner plan of a local job, and the compact local verdict

The owner verdict of a local job (`Recipe.ownerVerdict`) runs one request per owner: an
`Recipe.OwnerTemplate` whose word is a literal lead followed by the owner's old output. This file
computes the leads from public data of polynomial size:

* a record `Recipe.BucketConsts` of public constants: the dimensions `h, low, k, w`, the clock
  length `t`, the advice length and the bits of the fixed initial row;
* one seed `(cursor, laneBase)` per owner, in owner order, with the lane base as raw bits;
* the shift bits, and the literal bits of the advice slice of each owner.

The lane of an owner is `laneBase ⊕ shift`, the bitwise exclusive or `List.zipWith xor`. A
cursor-zero owner sends the bucket lead `Recipe.bucketLeadC` at this lane: the framed unary width
`2 * w + 16`, the framed binary clock `Recipe.bucketTicksExpr`, and the serialized bucket frame,
whose head is `Recipe.bucketHeadList`. Any other owner sends the relay lead `Recipe.relayLeadC`,
which depends only on its cursor. That these leads are the leads of the butterfly owners of #8623
is part of the local proof of #8623.

The compact local verdict decodes a recipe from a compact head
(`Recipe.decodeCompactRecipe`), builds the owner plan of its old outputs, checks it with the
root-clock owner verdict (`Recipe.ownerVerdictRoot`) and verifies the claims with
`Recipe.recipeVerdict`. Each step is polynomial-time, so the verdict is.

## Main definitions

* `Recipe.BucketConsts`, `Recipe.eBucketConsts`: the public constants and their encoding.
* `Recipe.bucketLeadC`, `Recipe.relayLeadC`: the lead of a cursor-zero bucket at a lane, and the
  relay lead of a cursor.
* `Recipe.ownerLeads`: the tagged lead of each owner.
* `Recipe.portPlan`, `Recipe.ownerPlan`: the templates of tagged leads on the old outputs of a
  recipe, and those of the owner leads.

## Main results

* `Recipe.ownerPlan_polyTime`: the owner plan is polynomial-time.
* `Recipe.computableInPolyTime_compactLocalVerdict`: the compact local verdict is
  polynomial-time.
-/

@[expose] public section

open Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)
open BucketHead

/-! ### The bucket lead -/

/-- The public constants of the cursor-zero bucket leads. -/
structure BucketConsts where
  /-- The butterfly height. -/
  h : ℕ
  /-- The bucket exponent: each bucket has `2 ^ low` rows. -/
  low : ℕ
  /-- The register count of a row. -/
  k : ℕ
  /-- The word width. -/
  w : ℕ
  /-- The clock length. -/
  t : ℕ
  /-- The length of the public advice. -/
  adviceLength : ℕ
  /-- The bits of the fixed initial row. -/
  fixedRow : List Bool
  deriving DecidableEq, Repr

/-- Encoding of the bucket constants: `h, low, k, w` in unary, the clock and advice lengths in
binary, then the fixed row as raw bits. The dimensions are unary because the head uses the powers
`2 ^ (h + low)`, `2 ^ w` and `2 ^ k`. -/
enc_structure eBucketConsts : BucketConsts where
  h : encUnary, low : encUnary, k : encUnary, w : encUnary, t : encNat,
  adviceLength : encNat, fixedRow : encBits

/-- The thirteen scalars of the bucket at lane `ℓ`. -/
def BucketConsts.base (c : BucketConsts) (ℓ : ℕ) : Fin 13 → ℕ :=
  bucketBase c.h c.low c.k c.w c.t c.adviceLength ℓ

/-- The nine cuts of a bucket frame with ports of `D` bits, a fixed row of `F` bits and `L`
literal bits: the four ports at `0, D, 2D, 3D` of the hidden tape, the fixed row and the
literal bits on the exterior tape, then three empty cuts. -/
def bucketLeadCuts (D F L : ℕ) (i : Fin 9) : RawCut :=
  if i.val < 4 then ⟨true, i.val * D, D, 0⟩
  else if i.val = 4 then ⟨false, 0, F, 0⟩
  else if i.val = 5 then ⟨false, F, L, 0⟩
  else ⟨false, 0, 0, 0⟩

/-- The serialized frame of the bucket at lane `ℓ` with literal bits `lits`: the gathered head,
the nine cuts, no scratch, the program words, and the fixed row followed by `lits`. -/
def bucketFrameC (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : RawFrame :=
  ⟨bucketHeadList (c.base ℓ), bucketLeadCuts (portE.eval (c.base ℓ)) (rowE.eval (c.base ℓ))
    lits.length, 0, ProgramTape.words (program.map Jobs.Instruction.native), c.fixedRow ++ lits⟩

/-- **The lead of the cursor-zero bucket at lane `ℓ`** with literal bits `lits`: the framed unary
width `2 * w + 16`, the framed binary clock, and the framed serialized frame. -/
noncomputable def bucketLeadC (c : BucketConsts) (ℓ : ℕ) (lits : List Bool) : List Bool :=
  delimit (encUnary (2 * c.w + 16)) ++ delimit (encNat (bucketTicksExpr.eval (c.base ℓ))) ++
    delimit (RawFrame.encoding (bucketFrameC c ℓ lits))

/-! ### The relay lead -/

/-- The 25 initial registers of the relay at a cursor, over the bank `bucketBase` with the cursor
in the lane slot: the physical relay layout at base `26`. -/
def relayHeadE : Fin 25 → BucketExpr 13 :=
  ![0, strideE, vRows, vH + vLow, cellsE, vLane, vLow, 0, 0, 0, 0, 0,
    .ifZero vLane (vH - 1) (vLane - 1), 0, portE, 26 + 0 * portE, 26 + 1 * portE,
    26 + (2 + 0) * portE, 26 + (2 + 1) * portE, 1, 1, 0, 0, 0, 0]

/-- The relay clock `55 * inputPortSize + 58`. -/
def relayTicksE : BucketExpr 13 := 55 * portE + 58

private example (h low k w t A ℓ : ℕ) :
    relayTicksE.eval (bucketBase h low k w t A ℓ) =
      55 * Butterfly.PhysicalBucket.inputPortSize h low 115 k w + 58 := rfl

/-- **The relay lead at a cursor**: the framed unary width `2 * w + 16`, the framed binary clock
and the listed initial registers. -/
noncomputable def relayLeadC (c : BucketConsts) (cursor : ℕ) : List Bool :=
  delimit (encUnary (2 * c.w + 16)) ++ delimit (encNat (relayTicksE.eval (c.base cursor))) ++
    encList encNat (List.ofFn fun j => (relayHeadE j).eval (c.base cursor))

/-! ### The owner plan -/

/-- **The lead of an owner** with seed `(cursor, laneBase)` and literal bits `lits`, at the shift
`shift`: at cursor zero the bucket lead at the lane `laneBase ⊕ shift` (bitwise, up to the shorter
length), read as a binary number least significant bit first; elsewhere the relay lead of the
cursor. -/
noncomputable def ownerLead (c : BucketConsts) (shift : List Bool) (seed : ℕ × List Bool)
    (lits : List Bool) : Bool × List Bool :=
  if seed.1 = 0 then
    (false, bucketLeadC c (BitString.lsbValue (List.zipWith xor seed.2 shift)) lits)
  else (true, relayLeadC c seed.1)

/-- **The leads of the owners**, in owner order: owner `i` has seed `seeds[i]` and literal bits
`lits[i]` (empty when missing). -/
noncomputable def ownerLeads (c : BucketConsts) (seeds : List (ℕ × List Bool)) (shift : List Bool)
    (lits : List (List Bool)) : List (Bool × List Bool) :=
  seeds.zipIdx.map fun p => ownerLead c shift p.1 (lits.getD p.2 [])

/-- The bucket template of an owner: the literal lead, then its old output bit by bit. -/
def portBucketTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨false, lead, reads, [false], [true]⟩

/-- The relay template of an owner: the literal lead, then its old output, each bit expanded to
the framed binary word of `0` or `1`. -/
def portRelayTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨true, lead, reads, delimit (encNat 0), delimit (encNat 1)⟩

/-- The template of a tagged lead on an old output: the relay template for a true tag and the
bucket template for a false tag. -/
def portTemplate (lead : Bool × List Bool) (reads : List Src) : OwnerTemplate :=
  if lead.1 then portRelayTemplate lead.2 reads else portBucketTemplate lead.2 reads

/-- The plan of a recipe for a list of tagged leads: owner `i` reads its old output
`R.oldOut[i]` after lead `i`. Missing leads are empty bucket leads. -/
def portPlan (leads : List (Bool × List Bool)) (R : LocalRecipe) : List OwnerTemplate :=
  List.ofFn fun i : Fin R.oldOut.length => portTemplate (leads.getD i (false, [])) R.oldOut[i]

/-- **The owner plan** of a recipe: the port plan of the owner leads. -/
noncomputable def ownerPlan (c : BucketConsts) (R : LocalRecipe) (seeds : List (ℕ × List Bool))
    (shift : List Bool) (lits : List (List Bool)) : List OwnerTemplate :=
  portPlan (ownerLeads c seeds shift lits) R

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The nine cuts are polynomial-time in their binary sizes. -/
private theorem bucketLeadCuts_polyTime {D F L : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encNat) (hF : ComputableInPolyTime F encIn encNat)
    (hL : ComputableInPolyTime L encIn encNat) :
    ComputableInPolyTime (fun a => bucketLeadCuts (D a) (F a) (L a)) encIn
      (encPi RawCut.encoding) :=
  pi fun i => by fin_cases i <;> polytime [bucketLeadCuts]

/-- The thirteen scalars of computed constants and a computed binary lane are polynomial-time
in binary. The dimensions `h, low, k, w` are unary in `eBucketConsts`, as the powers of two need. -/
private theorem BucketConsts.base_polyTime {c : γ → BucketConsts} {ℓ : γ → ℕ}
    (hc : ComputableInPolyTime c encIn eBucketConsts) (hℓ : ComputableInPolyTime ℓ encIn encNat)
    (i : Fin 13) :
    ComputableInPolyTime (fun a => (c a).base (ℓ a) i) encIn encNat := by
  have := laneCarry_polyTime (eBucketConsts_h_polyTime hc) hℓ
  fin_cases i <;> polytime [BucketConsts.base, bucketBase]

/-- The bucket lead is polynomial-time on computed constants, lane and literal bits. -/
private theorem bucketLeadC_polyTime {c : γ → BucketConsts} {ℓ : γ → ℕ} {lits : γ → List Bool}
    (hc : ComputableInPolyTime c encIn eBucketConsts) (hℓ : ComputableInPolyTime ℓ encIn encNat)
    (hlits : ComputableInPolyTime lits encIn encBits) :
    ComputableInPolyTime (fun a => bucketLeadC (c a) (ℓ a) (lits a)) encIn encBits := by
  have hb := BucketConsts.base_polyTime hc hℓ
  have hcuts := bucketLeadCuts_polyTime (BucketExpr.eval_polyTime hb portE)
    (BucketExpr.eval_polyTime hb rowE) (unary_to_binary.comp (length_bits_comp hlits))
  have : ComputableInPolyTime (fun a => bucketHeadList ((c a).base (ℓ a))) encIn
      (encList encNat) :=
    ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (bucketHeadExpr j)
  have := BucketExpr.eval_polyTime hb bucketTicksExpr
  polytime [bucketLeadC, bucketFrameC]

/-- The relay lead is polynomial-time on computed constants and a computed binary cursor. -/
private theorem relayLeadC_polyTime {c : γ → BucketConsts} {cursor : γ → ℕ}
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hcursor : ComputableInPolyTime cursor encIn encNat) :
    ComputableInPolyTime (fun a => relayLeadC (c a) (cursor a)) encIn encBits := by
  have hb := BucketConsts.base_polyTime hc hcursor
  have hhead : ComputableInPolyTime
      (fun a => List.ofFn fun j => (relayHeadE j).eval ((c a).base (cursor a))) encIn
      (encList encNat) :=
    ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (relayHeadE j)
  have := BucketExpr.eval_polyTime hb relayTicksE
  polytime [relayLeadC]

/-- The lead of an owner is polynomial-time on computed constants, shift, seed and literal
bits. -/
private theorem ownerLead_polyTime {c : γ → BucketConsts} {shift : γ → List Bool}
    {seed : γ → ℕ × List Bool} {lits : γ → List Bool}
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hseed : ComputableInPolyTime seed encIn (encProd encNat encBits))
    (hlits : ComputableInPolyTime lits encIn encBits) :
    ComputableInPolyTime (fun a => ownerLead (c a) (shift a) (seed a) (lits a)) encIn
      (encProd encBool encBits) := by
  have h0 := bucketLeadC_polyTime hc (bitsLsbValue (bitsZipWithInput xor hseed.snd' hshift)) hlits
  have h1 := relayLeadC_polyTime hc hseed.fst'
  polytime [ownerLead]

attribute [local fun_prop] ownerLead_polyTime

/-- The template of a computed tagged lead on computed reads is polynomial-time. -/
private theorem portTemplate_polyTime {lead : γ → Bool × List Bool} {reads : γ → List Src}
    (hlead : ComputableInPolyTime lead encIn (encProd encBool encBits))
    (hreads : ComputableInPolyTime reads encIn (encList eSrc)) :
    ComputableInPolyTime (fun a => portTemplate (lead a) (reads a)) encIn eOwnerTemplate := by
  polytime [portTemplate, portRelayTemplate, portBucketTemplate]

attribute [local fun_prop] portTemplate_polyTime

/-- The port plan of computed leads on computed old outputs is polynomial-time. -/
private theorem portPlan_polyTime {leads : γ → List (Bool × List Bool)} {R : γ → LocalRecipe}
    (hleads : ComputableInPolyTime leads encIn (encList (encProd encBool encBits)))
    (hout : ComputableInPolyTime (fun a => (R a).oldOut) encIn eSrcLists) :
    ComputableInPolyTime (fun a => portPlan (leads a) (R a)) encIn (encList eOwnerTemplate) := by
  have hmap : ∀ a, portPlan (leads a) (R a) =
      (R a).oldOut.zipIdx.map fun p => portTemplate ((leads a).getD p.2 (false, [])) p.1 :=
    fun a => List.ext_getElem (by simp [portPlan]) fun i hi hi' => by simp [portPlan]
  simp only [hmap]
  polytime

/-- **The owner plan is polynomial-time** on computed constants, old outputs of the recipe,
seeds, shift and literal bits. The recipe enters only through its old outputs `R.oldOut`. -/
theorem ownerPlan_polyTime {c : γ → BucketConsts} {R : γ → LocalRecipe}
    {seeds : γ → List (ℕ × List Bool)} {shift : γ → List Bool} {lits : γ → List (List Bool)}
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hout : ComputableInPolyTime (fun a => (R a).oldOut) encIn eSrcLists)
    (hseeds : ComputableInPolyTime seeds encIn (encList (encProd encNat encBits)))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits)) :
    ComputableInPolyTime (fun a => ownerPlan (c a) (R a) (seeds a) (shift a) (lits a)) encIn
      (encList eOwnerTemplate) :=
  portPlan_polyTime (by polytime [ownerLeads]) hout

/-! ### The compact local verdict -/

/-- **The compact local verdict is polynomial-time.** Let the unary fuel `root`, the binary
clock `clockBin` and witness cap `capBin`, the compact head and its halo bits, the binary claims,
the received bits, the bucket constants, the seeds, the shift, the literal bits and the guess be
computed in polynomial time. The verdict decodes the recipe `R` of the compact head and its halo
bits, builds the owner plan of `R` from the constants, seeds, shift and literal bits, and accepts
when `Recipe.recipeVerdict` accepts with the root-clock owner verdict of that plan and the cap
`min (root ^ 10) capBin`. It is polynomial-time. -/
theorem computableInPolyTime_compactLocalVerdict (cat : CompactCatalog) (bucket relay : Desc)
    {root clockBin capBin : γ → ℕ} {head : γ → CompactHead}
    {halo recv shift word : γ → List Bool} {claims : γ → List ℕ} {c : γ → BucketConsts}
    {seeds : γ → List (ℕ × List Bool)} {lits : γ → List (List Bool)}
    (hroot : ComputableInPolyTime root encIn encUnary)
    (hclock : ComputableInPolyTime clockBin encIn encNat)
    (hcap : ComputableInPolyTime capBin encIn encNat)
    (hhead : ComputableInPolyTime head encIn eCompactHead)
    (hhalo : ComputableInPolyTime halo encIn encBits)
    (hclaims : ComputableInPolyTime claims encIn (encList encNat))
    (hrecv : ComputableInPolyTime recv encIn encBits)
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hseeds : ComputableInPolyTime seeds encIn (encList (encProd encNat encBits)))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits))
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime
      (fun x =>
        let R := decodeCompactRecipe cat (root x) (head x) (halo x)
        recipeVerdict R
          (ownerVerdictRoot bucket relay (clockBin x) (root x)
            (ownerPlan (c x) R (seeds x) (shift x) (lits x)))
          (min (root x ^ 10) (capBin x)) (claims x) (recv x) (word x))
      encIn encBool := by
  have hR := (computableInPolyTime_decodeCompactRecipe cat).comp (hroot.prod (hhead.prod hhalo))
  have := LocalRecipe.hidden_polyTime hR
  exact recipeVerdict_polyTime hR (by polytime) hclaims hrecv hword
    (ownerVerdictRoot_polyTime bucket relay hclock hroot
      (ownerPlan_polyTime hc (LocalRecipe.oldOut_polyTime hR) hseeds hshift hlits) (by polytime))

end PolyTime

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
