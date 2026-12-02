/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Tactic.PolyTime

/-!
# Clocks for the original modular choice

Each key callback receives the seed selected by the modular index. Selection and serialization
run on the primitive prefix, and the external adversary payload is accessed by linear cuts.
-/

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

namespace ModLeveledChoiceJob

/-- Original capped modular index for one selector block. -/
@[expose] public def index (bound width : ℕ) (seed : List Bool) :=
  min bound (BitString.binaryValue (seed.take width) % bound)

private theorem index_poly {α : Type} {input : α ↪ List Bool} {bound width : α → ℕ}
    {seed : α → List Bool} (hb : ComputableInPolyTime bound input encUnary)
    (hw : ComputableInPolyTime width input encUnary)
    (hs : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun x => index (bound x) (width x) (seed x)) input encUnary :=
  ComputableInPolyTime.binary_min_unary' hb (ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.bitsBinaryValue.comp (hs.bitsTakeWithInput hw)).prod
      (ComputableInPolyTime.unary_to_binary.comp hb)))

/-- All key seeds presented to the original link choice, in their actual order. -/
@[expose] public def linkSeeds (j : ModLeveledChoiceJob) : List (List Bool) :=
  let m := j.primitive
  let i := index m.depth m.indexCoins j.seed
  linkKeySeeds (m.depth - i - 1) i m.keyCoins ((j.seed.drop m.indexCoins).drop m.indexCoins)

/-- The saved link choice runs its key callbacks on the actual seed rows. The fixed polynomial
covers selector arithmetic, materializing the saved context and the encoded key lengths.
The clock of a key generation occurs linearly per row and peak workspace occurs once. -/
public theorem exists_link_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
      ∀ (evalK : ℕ → List Bool → List Bool × List Bool) (T S : ℕ × List Bool → ℕ),
      ComputableInO (fun p => evalK p.1 p.2) (encProd encUnary encBits)
        (encProd encBits encBits) T S →
      let K := fun j : ModLeveledChoiceJob => listMax
        (fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) j.linkSeeds
      ComputableInO (fun j : ModLeveledChoiceJob => Scheme.chooseModLinkCoins evalK j.primitive.n
        j.primitive.indexCoins j.primitive.keyCoins j.primitive.depth j.primitive.capacity j.pk
        j.seed) encModLeveledChoiceJob (Encryption.encChoiceOut encBool)
        (fun j => P ((encModLeveledChoiceJob j).length + K j) + (j.linkSeeds.length + 1) *
          listMax (fun w => T (j.primitive.n, w)) j.linkSeeds)
        (fun j => P ((encModLeveledChoiceJob j).length + K j) +
          listMax (fun w => S (j.primitive.n, w)) j.linkSeeds) := by
  let r := fun j : ModLeveledChoiceJob => index j.primitive.depth j.primitive.indexCoins j.seed
  let k := fun j : ModLeveledChoiceJob =>
    index j.primitive.capacity j.primitive.indexCoins (j.seed.drop j.primitive.indexCoins)
  let before := fun j : ModLeveledChoiceJob => j.primitive.depth - r j - 1
  let tape := fun j : ModLeveledChoiceJob => (j.seed.drop j.primitive.indexCoins).drop
    j.primitive.indexCoins
  have hr : ComputableInPolyTime r encModLeveledChoiceJob encUnary :=
    index_poly (by fun_prop) (by fun_prop) (by fun_prop)
  have hk : ComputableInPolyTime k encModLeveledChoiceJob encUnary :=
    index_poly (by fun_prop) (by fun_prop) (by fun_prop)
  have hbefore : ComputableInPolyTime before encModLeveledChoiceJob encUnary := by
    dsimp only [before]; fun_prop
  have ht : ComputableInPolyTime tape encModLeveledChoiceJob encBits := by
    dsimp only [tape]; fun_prop
  let valid := fun j : ModLeveledChoiceJob =>
    decide (r j < j.primitive.depth ∧ k j < j.primitive.capacity)
  have htest : ComputableInPolyTime valid encModLeveledChoiceJob encBool := by
    dsimp only [valid]; polytime
  obtain ⟨g, _, htdeg⟩ := htest.exists_degree
  obtain ⟨P, hP, d, hlink⟩ := linkChoice_time_bound
    (n := fun j : ModLeveledChoiceJob => j.primitive.n)
    (width := fun j => j.primitive.keyCoins) (pk := ModLeveledChoiceJob.pk)
    (by fun_prop) hbefore hr (by fun_prop) hk (by fun_prop) ht
  obtain ⟨c, e, hbase⟩ := polynomiallyBounded_iff_le.mp hP
  let post := fun s : ℕ => 2*s + 1 + (s+1)*(2*s+1) + 1
  let F := fun s : ℕ => (s+1)^g + s + c*(s+1)^e + (s+2)*((s+1)*(s+1)) + (post s)^d
  have hF : PolynomiallyBounded F := by dsimp only [F, post]; fun_prop
  have hmono : Monotone F := by intro x y h; dsimp only [F, post]; gcongr
  refine ⟨F, hF, hmono, ?_⟩
  intro evalK T S heval
  have hchoice := hlink evalK T S heval
  have hreject := ComputableInO.const (encIn := encModLeveledChoiceJob)
    (encMid := Encryption.encChoiceOut encBool) Scheme.rejectLinkChoice
  have hresult := ComputableInO.ite htdeg.inO hchoice hreject
  let K := fun j : ModLeveledChoiceJob => listMax
    (fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) j.linkSeeds
  have bounds (j : ModLeveledChoiceJob) :
      let s := (encModLeveledChoiceJob j).length + K j
      let keys := j.linkSeeds.map (evalK j.primitive.n)
      j.linkSeeds.length ≤ s+1 ∧
        (encProd encModLeveledChoiceJob (encList (encProd encBits encBits)) (j, keys)).length + 1 ≤
          post s := by
    dsimp only
    have hn := encModLeveledPrimitiveParameters_depth_length_le j.primitive
    have hp := encModLeveledChoiceJob_primitive_length_le j
    simp only [encUnary_apply, List.length_replicate] at hn
    have hrle : r j ≤ j.primitive.depth := Nat.min_le_left _ _
    have hN : j.linkSeeds.length ≤ (encModLeveledChoiceJob j).length + K j + 1 := by
      simp only [linkSeeds, linkKeySeeds, List.length_append, BitString.length_listRows,
        List.length_cons]
      dsimp only [r] at hrle
      omega
    refine ⟨hN, ?_⟩
    have hlength := length_encList_le (encProd encBits encBits)
      (j.linkSeeds.map (evalK j.primitive.n))
      (b := K j) (by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact le_listMax
          (f := fun w => (encProd encBits encBits (evalK j.primitive.n w)).length) hw)
    rw [List.length_map] at hlength
    have hmult := Nat.mul_le_mul hN
      (show 2*K j+1 ≤ 2*((encModLeveledChoiceJob j).length + K j)+1 by omega)
    simpa only [length_encProd, post] using (show 2*(encModLeveledChoiceJob j).length+1+
      (encList (encProd encBits encBits) (j.linkSeeds.map (evalK j.primitive.n))).length+1 ≤
      post ((encModLeveledChoiceJob j).length + K j) by dsimp only [post]; omega)
  have reduceTime (j : ModLeveledChoiceJob) :
      let size := (encModLeveledChoiceJob j).length
      let s := size + K j
      let jobs := j.linkSeeds.length
      let result := (encProd encModLeveledChoiceJob (encList (encProd encBits encBits))
        (j, j.linkSeeds.map (evalK j.primitive.n))).length
      (size+1)^g + size + P size + (jobs+1)*(jobs*(K j+1)) + (result+1)^d ≤ F s := by
    dsimp only
    let size := (encModLeveledChoiceJob j).length
    let s := size + K j
    have hs : size ≤ s := Nat.le_add_right _ _
    obtain ⟨hN, hresult⟩ := bounds j
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hN 1)
      (Nat.mul_le_mul hN (show K j+1 ≤ s+1 by dsimp only [s]; omega))
    have hpow := Nat.pow_le_pow_left hresult d
    have hg := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) g
    have he := (hbase size).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) e))
    dsimp only [F, s, size] at *
    rw [show (encModLeveledChoiceJob j).length + K j + 1 + 1 =
      (encModLeveledChoiceJob j).length + K j + 2 by omega] at hm
    omega
  refine (hresult.mono 2 (fun j => ?_) (fun j => ?_)).of_enc_eq fun j => ?_
  · change _ ≤ 2 * (F ((encModLeveledChoiceJob j).length + K j) +
      (j.linkSeeds.length + 1) * listMax (fun w => T (j.primitive.n, w)) j.linkSeeds + 1)
    by_cases h : valid j
    · rw [ite_eq_left h, Nat.mul_add]
      have := reduceTime j
      simp only [linkSeeds, before, r, tape, K, encGeneratedKeyRows] at *
      omega
    · rw [ite_eq_right h]
      have := reduceTime j
      dsimp only [K] at *
      omega
  · by_cases h : valid j
    · rw [ite_eq_left h]
      have := reduceTime j
      have hmul := Nat.le_mul_of_pos_left
        (j.linkSeeds.length*(K j+1)) (Nat.succ_pos j.linkSeeds.length)
      simp only [linkSeeds, before, r, tape, K, Nat.succ_eq_add_one, encGeneratedKeyRows] at *
      omega
    · rw [ite_eq_right h]
      have := reduceTime j
      dsimp only [K] at *
      omega
  · dsimp only [Function.comp_apply, valid, r, k, before, tape, index,
      Scheme.chooseModLinkCoins, decide_eq_true_eq]
    split_ifs <;> simp_all

/-- Positive depth gives exactly one seed for each generated key, including the predecessor. -/
public theorem length_linkSeeds (j : ModLeveledChoiceJob) (hD : 0 < j.primitive.depth) :
    j.linkSeeds.length = j.primitive.depth := by
  have hr := Nat.mod_lt (BitString.binaryValue (j.seed.take j.primitive.indexCoins)) hD
  simp only [linkSeeds, linkKeySeeds, index, Nat.min_eq_right (Nat.le_of_lt hr),
    List.length_append, BitString.length_listRows, List.length_cons]
  omega

/-- On the allocated primitive prefix even the unpadded predecessor gets a complete seed. -/
public theorem length_of_mem_linkSeeds {j : ModLeveledChoiceJob} (hD : 0 < j.primitive.depth)
    (hseed : 2 * j.primitive.indexCoins + j.primitive.depth * j.primitive.keyCoins ≤ j.seed.length)
    {seed : List Bool} (hm : seed ∈ j.linkSeeds) : seed.length = j.primitive.keyCoins := by
  let r := index j.primitive.depth j.primitive.indexCoins j.seed
  have hr : r < j.primitive.depth := lt_of_le_of_lt (Nat.min_le_right _ _)
    (Nat.mod_lt _ hD)
  have hc : (j.primitive.depth - r - 1 + 1) * j.primitive.keyCoins ≤
      j.primitive.depth * j.primitive.keyCoins := Nat.mul_le_mul_right _ (by omega)
  simp only [linkSeeds, linkKeySeeds, List.mem_append, List.mem_cons] at hm
  rcases hm with h | h | h
  · exact BitString.length_of_mem_listRows h
  · subst seed
    simp only [List.length_take, List.length_drop]
    apply Nat.min_eq_left
    rw [Nat.add_mul, Nat.one_mul] at hc
    dsimp only [r] at hc
    omega
  · exact BitString.length_of_mem_listRows h

end ModLeveledChoiceJob

public section

/-- The three actual selector blocks and the compact primitive runtime metadata. -/
abbrev ModLeveledSelectorInput := ModLeveledPrimitiveParameters × List Bool × List Bool × List Bool

/-- Native framing for the compact selector input. -/
abbrev encModLeveledSelectorInput :=
  encProd encModLeveledPrimitiveParameters (encProd encBits (encProd encBits encBits))

namespace ModLeveledGameParameters

/-- External choice arguments, including the raw common payload. -/
abbrev ChoiceInput := ModLeveledGameParameters × List Bool × List Bool

/-- Public key of the target from the outer base game. -/
abbrev ChoiceInput.targetKey : ChoiceInput → List Bool := Prod.fst ∘ Prod.snd

/-- Raw choice tape selected from the complete game input. -/
abbrev ChoiceInput.tape : ChoiceInput → List Bool := Prod.snd ∘ Prod.snd

/-- Read three contiguous width-sized blocks. On short tapes the cuts retain their raw length. -/
@[expose] def selectorInput (x : ChoiceInput) : ModLeveledSelectorInput :=
  let i := x.1.primitive.indexCoins
  let t := ChoiceInput.tape x
  (x.1.primitive, t.take i, (t.drop i).take i, ((t.drop i).drop i).take i)

/-- Original modular selector, including the two zero-range fallback cases and rejection. -/
@[expose] def selectorTag (x : ModLeveledSelectorInput) : Bool × Bool :=
  let (m, hopBits, reverseBits, bitBits) := x
  let D := m.depth
  let C := m.capacity
  if 0 < D ∧ 0 < C then
    let hop := min 3 (BitString.binaryValue hopBits % 3)
    if hop = 0 then (false, false) else if hop = 1 then (false, true)
    else if min D (BitString.binaryValue reverseBits % D) = 0 then
      if min C (BitString.binaryValue bitBits % C) = 0 then (true, false) else (true, true)
    else (true, true)
  else (true, false)

/-- The link receives two selector blocks and the allocated primitive key-generation prefix. -/
@[expose] def linkJob (x : ChoiceInput) : ModLeveledChoiceJob :=
  let m := x.1.primitive
  ⟨m, ChoiceInput.targetKey x, ((ChoiceInput.tape x).drop m.indexCoins).take
    (2 * m.indexCoins + m.depth * m.keyCoins)⟩

/-- The zero-link branch uses the common payload following all three selector blocks. -/
@[expose] def zeroInput (x : ChoiceInput) : ChoiceInput :=
  let i := x.1.primitive.indexCoins
  (x.1, ChoiceInput.targetKey x, (((ChoiceInput.tape x).drop i).drop i).drop i)

private theorem selectorTag_poly : ComputableInPolyTime selectorTag encModLeveledSelectorInput
    (encProd encBool encBool) := by
  let idx {α : Type} (b : α → ℕ) (bits : α → List Bool) := fun x =>
    min (b x) (BitString.binaryValue (bits x) % b x)
  have hidx {α : Type} {input : α ↪ List Bool} {b : α → ℕ} {bits : α → List Bool}
      (hb : ComputableInPolyTime b input encUnary)
      (hbits : ComputableInPolyTime bits input encBits) :
      ComputableInPolyTime (idx b bits) input encUnary :=
    ComputableInPolyTime.binary_min_unary' hb (ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.bitsBinaryValue.comp hbits).prod
        (ComputableInPolyTime.unary_to_binary.comp hb)))
  have hh := hidx (input := encModLeveledSelectorInput) (b := fun _ => 3)
    (bits := fun x => x.2.1) (.const _) (by fun_prop)
  have hr := hidx (input := encModLeveledSelectorInput) (b := fun x => x.1.depth)
    (bits := fun x => x.2.2.1) (by fun_prop) (by fun_prop)
  have hk := hidx (input := encModLeveledSelectorInput) (b := fun x => x.1.capacity)
    (bits := fun x => x.2.2.2) (by fun_prop) (by fun_prop)
  dsimp only [idx] at hh hr hk
  unfold selectorTag
  refine .ite_decide (by polytime) ?_ (.const _)
  refine .ite_decide (ComputableInPolyTime.unary_decide_eq hh (.const 0)) (.const _) ?_
  refine .ite_decide (ComputableInPolyTime.unary_decide_eq hh (.const 1)) (.const _) ?_
  refine .ite_decide (ComputableInPolyTime.unary_decide_eq hr (.const 0)) ?_ (.const _)
  exact .ite_decide (ComputableInPolyTime.unary_decide_eq hk (.const 0)) (.const _) (.const _)

private theorem tag_linear (a b : Bool) : ComputableInO (tagLeveledChoice a b)
    (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool)
    (fun x => (Encryption.encChoiceOut encBool x).length)
    (fun x => (Encryption.encChoiceOut encBool x).length) := by
  have hid := ComputableInO.of_eq (encIn := Encryption.encChoiceOut encBool)
    (f := id) (fun _ => rfl)
  have htag := (ComputableInO.const (encIn := Encryption.encChoiceOut encBool)
    (encMid := encBits) [a, b]).append (g := fun x => a :: b :: x.2)
    (encOut := encBits) hid.snd' (fun _ => rfl)
  exact (hid.fst'.prod htag).mono 3 (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

private theorem swap_linear : ComputableInO swapLeveledChoice
    (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool)
    (fun x => (Encryption.encChoiceOut encBool x).length)
    (fun x => (Encryption.encChoiceOut encBool x).length) := by
  have hid := ComputableInO.of_eq (encIn := Encryption.encChoiceOut encBool)
    (f := id) (fun _ => rfl)
  exact ((hid.fst'.snd'.prod hid.fst'.fst').prod hid.snd').mono 3
    (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

/-- The exact lazy clock of the selected branch of the original choice. -/
@[expose] def choiceBranchCost (link : ModLeveledChoiceJob → ℕ) (zero : ChoiceInput → ℕ)
    (x : ChoiceInput) : ℕ :=
  let tag := selectorTag (selectorInput x)
  if tag.1 then (if tag.2 then 0 else zero (zeroInput x)) else link (linkJob x)

private theorem choose_eq_dispatch
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool) (x : ChoiceInput) :
    let z := zeroInput x
    let j := linkJob x
    let m := j.primitive
    let link := Scheme.chooseModLinkCoins evalK m.n m.indexCoins m.keyCoins m.depth m.capacity
      j.pk j.seed
    let zero := zeroLinkChooseCoins evalK evalE evalCh m.n m.depth m.capacity m.keyCoins m.encCoins
      z.2.1 z.2.2
    let tag := selectorTag (selectorInput x)
    x.1.choose evalK evalE evalCh x.2.1 x.2.2 =
      if tag.1 then (if tag.2 then rejectLeveledChoice else tagLeveledChoice true false zero)
      else (if tag.2 then tagLeveledChoice false true (swapLeveledChoice link)
        else tagLeveledChoice false false link) := by
  dsimp only [choose, modLeveledChooseCoins, selectorInput, selectorTag, zeroInput, linkJob,
    ChoiceInput.targetKey, ChoiceInput.tape, Function.comp_apply]
  have hf : 3 * x.1.primitive.indexCoins =
      x.1.primitive.indexCoins + (x.1.primitive.indexCoins + x.1.primitive.indexCoins) := by omega
  rw [hf]
  simp only [List.drop_drop, Nat.add_assoc]
  split_ifs <;> simp_all

/-- Two native branch certificates compose with the original selector, swap and tags. Only
the compact selector and primitive metadata are passed to polynomial preprocessing. -/
theorem exists_choose_dispatch_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (TL SL : ModLeveledChoiceJob → ℕ) (TZ SZ : ChoiceInput → ℕ),
    ComputableInO (fun j : ModLeveledChoiceJob => Scheme.chooseModLinkCoins evalK j.primitive.n
      j.primitive.indexCoins j.primitive.keyCoins j.primitive.depth j.primitive.capacity
      j.pk j.seed)
      encModLeveledChoiceJob (Encryption.encChoiceOut encBool) TL SL →
    ComputableInO (fun x : ChoiceInput => zeroLinkChooseCoins evalK evalE evalCh x.1.primitive.n
      x.1.primitive.depth x.1.primitive.capacity x.1.primitive.keyCoins x.1.primitive.encCoins
      x.2.1 x.2.2) encModLeveledChoiceReplay (Encryption.encChoiceOut encBool) TZ SZ →
    ComputableInO (fun x : ChoiceInput => x.1.choose evalK evalE evalCh x.2.1 x.2.2)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
      (fun x => (encModLeveledChoiceReplay x).length +
        P (encModLeveledSelectorInput (selectorInput x)).length + choiceBranchCost TL TZ x)
      (fun x => (encModLeveledChoiceReplay x).length +
        P (encModLeveledSelectorInput (selectorInput x)).length + choiceBranchCost SL SZ x) := by
  have hw : ComputableInPolyTime (fun p : ModLeveledPrimitiveParameters =>
      2 * p.indexCoins + p.depth * p.keyCoins) encModLeveledPrimitiveParameters encUnary := by
    fun_prop
  obtain ⟨d, _, hwd⟩ := hw.exists_degree
  obtain ⟨e, _, hsd⟩ := selectorTag_poly.exists_degree
  let P := fun n : ℕ => (n+1)^d + (n+1)^e
  refine ⟨P, by dsimp only [P]; fun_prop, by intro x y h; dsimp only [P]; gcongr, ?_⟩
  intro evalK evalE evalCh TL SL TZ SZ hl hz
  have hm := ComputableInO.fst encModLeveledGameParameters (encProd encBits encBits)
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hi := encModLeveledPrimitiveParameters_indexCoins_inO.comp_linear hp
  have htail := ComputableInO.snd encModLeveledGameParameters (encProd encBits encBits)
  have ht := htail.snd'
  have htake := ComputableInO.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInO.of_linear ComputableInDegree.bitsDrop
  have hrem := hdrop.comp_linear (ht.prod hi)
  have hrest := hdrop.comp_linear (hrem.prod hi)
  have hselector := hp.prod ((htake.comp_linear (ht.prod hi)).prod
    ((htake.comp_linear (hrem.prod hi)).prod (htake.comp_linear (hrest.prod hi))))
  have htag := hsd.inO.comp hselector
  have hlink := hl.comp (encModLeveledChoiceJob_mk_inO hp htail.fst'
    (htake.comp_linear (hrem.prod (hwd.inO.comp hp))))
  have hzero := hz.comp (hm.prod (htail.fst'.prod (hdrop.comp_linear (hrest.prod hi))))
  have hreject := ComputableInO.const (encIn := encModLeveledChoiceReplay)
    (encMid := Encryption.encChoiceOut encBool) rejectLeveledChoice
  have hzeroSide := ComputableInO.ite htag.snd' hreject ((tag_linear true false).comp_linear hzero)
  have hlinkSide := ComputableInO.ite htag.snd'
    ((tag_linear false true).comp_linear (swap_linear.comp_linear hlink))
    ((tag_linear false false).comp_linear hlink)
  have hraw := ComputableInO.ite htag.fst' hzeroSide hlinkSide
  have hwle (x : ChoiceInput) :
      ((encModLeveledPrimitiveParameters x.1.primitive).length + 1)^d ≤
        ((encModLeveledSelectorInput (selectorInput x)).length + 1)^d := by
    apply Nat.pow_le_pow_left
    simp only [encModLeveledSelectorInput, selectorInput, length_encProd]
    omega
  refine (hraw.mono 64 (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => ?_
  · have h := hwle x
    by_cases h₁ : (selectorTag (selectorInput x)).1 = true <;>
      by_cases h₂ : (selectorTag (selectorInput x)).2 = true <;>
      dsimp only [Function.comp_apply, ChoiceInput.targetKey, ChoiceInput.tape, choiceBranchCost,
        P, selectorInput, linkJob, zeroInput,
        encModLeveledChoiceReplay] at h h₁ h₂ ⊢ <;>
      simp (config := { failIfUnchanged := false }) only [Bool.not_eq_true] at h₁ h₂ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ite_true, ite_false] <;> omega
  · have h := hwle x
    by_cases h₁ : (selectorTag (selectorInput x)).1 = true <;>
      by_cases h₂ : (selectorTag (selectorInput x)).2 = true <;>
      dsimp only [Function.comp_apply, ChoiceInput.targetKey, ChoiceInput.tape, choiceBranchCost,
        P, selectorInput, linkJob, zeroInput,
        encModLeveledChoiceReplay] at h h₁ h₂ ⊢ <;>
      simp (config := { failIfUnchanged := false }) only [Bool.not_eq_true] at h₁ h₂ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ite_true, ite_false] <;> omega
  · exact congrArg (Encryption.encChoiceOut encBool) (choose_eq_dispatch evalK evalE evalCh x)

end ModLeveledGameParameters

end

end Cslib.Crypto.Homomorphic.Leveled
