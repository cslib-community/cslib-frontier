/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Echelon
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Tactic.PolyTime

/-!
# Internal polynomial-time Turing lowering machinery for `SparseRatROABPPIT ∈ P`

Certifies polynomial-time computability of `ModSparseROABP.boolReduce`, `encodeModSparseROABP`,
`decideIntWellFormed`, `safeReduceMod`, `safeModWidth`, `safeModDecideNat` (via Cook–Reckhow
simulation of `sparseRazShpilkaCode`), `crtPrimeBound`, and `decideSparseRatROABPPIT`.

Imported privately by `SparseRazShpilka` so internal Turing-machine helpers stay out of the
public API while `sparseRatROABPPIT_mem_P`, `ModSparseROABP.boolReduce_polyTime`, and
`encodeModSparseROABP_polyTime` are exported from the top-level module.

## Implementation notes

* Every preprocessing step — well-formedness checking (`decideIntWellFormed`), modular reduction
  (`safeReduceMod`), active-state compression, and arbitrary-exponent grouping — is certified on
  the multi-tape Turing machine.
* Cook–Reckhow lowering connects `exec_sparseRazShpilkaCode` directly to `echelonDecide` at the
  polynomial-size word width `safeModWidth`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP Cslib.WordRAM Cslib.Complexity
open Cslib.Algorithms.WordRAM.ROABP.Internal.Reg
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

section PolyTimeLowering

attribute [local fun_prop] binary_mod' decide_nodup

@[local fun_prop]
private theorem idxOf_bin {α β : Type} [DecidableEq β] {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β} {a : α → β}
    (hl : ComputableInPolyTime l encIn (encList encB)) (ha : ComputableInPolyTime a encIn encB) :
    ComputableInPolyTime (fun x => (l x).idxOf (a x)) encIn encNat :=
  unary_to_binary.comp (idxOfWithInput hl ha)

theorem boolReduceNatTerm_polyTime :
    ComputableInPolyTime boolReduceNatTerm encSparseNatCellTerm encSparseNatCellTerm := by
  polytime [boolReduceNatTerm]

@[local fun_prop]
theorem activeStates_polyTime :
    ComputableInPolyTime ModSparseROABP.activeStates encModSparseROABP (encList encNat) := by
  unfold ModSparseROABP.activeStates
  exact eraseDupsByWithInput (by polytime) (by polytime)

@[local fun_prop]
private theorem layerActiveExps_polyTime :
    ComputableInPolyTime layerActiveExps encSparseNatLayer (encList encNat) := by
  unfold layerActiveExps
  exact eraseDupsByWithInput (by polytime) (by polytime)

theorem encodeGroupedLayer_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List SparseNatCellTerm =>
        encodeGroupedLayer q.fst.fst q.fst.snd q.snd)
      (encProd (encProd encNat (encList encNat)) encSparseNatLayer) (encList encNat) := by
  polytime [encodeGroupedLayer]

/-! ## Safe modular reduction and Cook–Reckhow Word-RAM lowering -/

/-- Boolean decision procedure checking structural well-formedness of an `IntSparseROABP`. -/
@[expose] def decideIntWellFormed (inst : IntSparseROABP) : Bool :=
  decide (inst.src < inst.width) &&
  decide (inst.snk < inst.width) &&
  decide (inst.order.length = inst.layers.length) &&
  decide inst.order.Nodup &&
  inst.order.all (fun v => decide (v < inst.numVars)) &&
  inst.layers.all (fun L => L.all fun t =>
    decide (t.row < inst.width) && decide (t.col < inst.width))

theorem decideIntWellFormed_eq_true_iff (inst : IntSparseROABP) :
    decideIntWellFormed inst = true ↔ inst.WellFormed := by
  unfold decideIntWellFormed
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hsrc, hsnk⟩, hlen⟩, hnd⟩, hvars⟩, hterms⟩ := h
    exact ⟨hsrc, hsnk, hlen, hnd, hvars, hterms⟩
  · intro hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨hwf.src_lt, hwf.snk_lt⟩, hwf.order_length_eq⟩, hwf.order_nodup⟩,
      hwf.order_lt⟩, hwf.terms_lt⟩

@[local fun_prop]
private theorem decideIntWellFormed_polyTime :
    ComputableInPolyTime decideIntWellFormed encIntSparseROABP encBool := by
  polytime [decideIntWellFormed]

private theorem reduceMod_unary_polyTime :
    ComputableInPolyTime (fun q : IntSparseROABP × ℕ => q.fst.reduceMod q.snd)
      (encProd encIntSparseROABP encUnary) encModSparseROABP := by
  polytime [IntSparseROABP.reduceMod]

/-- Trivial well-formed prime-modulus ROABP fallback used when input validation fails. -/
@[expose] def trivialZeroModROABP : ModSparseROABP where
  modulus := 2
  numVars := 1
  width := 2
  src := 0
  snk := 1
  order := []
  layers := []

/-- Total modular reduction returning `q.1.reduceMod q.2` on valid prime inputs and
`trivialZeroModROABP` otherwise. -/
@[expose] def safeReduceMod (q : IntSparseROABP × ℕ) : ModSparseROABP :=
  if decideIntWellFormed q.fst && decide q.snd.Prime then
    q.fst.reduceMod q.snd
  else trivialZeroModROABP

private theorem safeReduceMod_prime (q : IntSparseROABP × ℕ) :
    (safeReduceMod q).modulus.Prime := by
  unfold safeReduceMod
  split_ifs with h
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).right
  · exact Nat.prime_two

private theorem safeReduceMod_modulus_le (q : IntSparseROABP × ℕ) :
    (safeReduceMod q).modulus ≤ q.snd + 2 := by
  unfold safeReduceMod
  split_ifs <;> simp [IntSparseROABP.reduceMod, trivialZeroModROABP]

@[local fun_prop]
private theorem safeReduceMod_polyTime :
    ComputableInPolyTime safeReduceMod
      (encProd encIntSparseROABP encUnary) encModSparseROABP := by
  unfold safeReduceMod
  exact ite' (bool_and' (by polytime) (unary_decide_prime.comp (snd _ _)))
    reduceMod_unary_polyTime (const trivialZeroModROABP)

private def safeModWidth (q : IntSparseROABP × ℕ) : ℕ :=
  let m := safeReduceMod q
  let s := (q.snd + 2) + m.effWidth + (encList encNat (encodeModSparseROABP m)).length + 32
  2 * s + 4

private theorem safeModWidth_polyTime
    (henc : ComputableInPolyTime encodeModSparseROABP encModSparseROABP (encList encNat)) :
    ComputableInPolyTime safeModWidth (encProd encIntSparseROABP encUnary) encUnary := by
  have _ := henc
  polytime [safeModWidth, ModSparseROABP.effWidth]

private theorem safeModWidth_inputFits (q : IntSparseROABP × ℕ) :
    InputFits (safeModWidth q) (encodeModSparseROABP (safeReduceMod q)) := by
  refine inputFits_of_length_encList_le ?_
  unfold safeModWidth
  dsimp only
  omega

private theorem safeModWidth_fitsModROABP (q : IntSparseROABP × ℕ) :
    FitsModROABPWidth (safeReduceMod q) (safeModWidth q) := by
  unfold FitsModROABPWidth safeModWidth
  rw [fits_iff]
  dsimp only
  set m := safeReduceMod q
  set encLen := (encList encNat (encodeModSparseROABP m)).length
  set s := (q.snd + 2) + m.effWidth + encLen + 32
  have hp_le : m.modulus ≤ s := (safeReduceMod_modulus_le q).trans (by omega)
  have hw_le : m.effWidth ≤ s := by omega
  have hL_le : (encodeModSparseROABP m).length ≤ s :=
    (length_le_length_encList encNat (encodeModSparseROABP m)).trans (by omega)
  have hs32 : 32 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hpow : s < 2 ^ s := Nat.lt_two_pow_self
  have hpp : m.modulus * m.modulus ≤ s * s := Nat.mul_le_mul hp_le hp_le
  have hww : m.effWidth * m.effWidth ≤ s * s := Nat.mul_le_mul hw_le hw_le
  have h4p : 4 * m.modulus ≤ 4 * (s * s) := by nlinarith
  have h2w : 2 * m.effWidth ≤ 2 * (s * s) := by nlinarith
  have hL : (encodeModSparseROABP m).length ≤ s * s := by nlinarith
  have h32 : 32 ≤ s * s := by nlinarith
  have hsum : m.modulus * m.modulus + 4 * m.modulus +
      3 * m.effWidth * m.effWidth + 2 * m.effWidth +
      (encodeModSparseROABP m).length + 32 ≤ 12 * (s * s) := by
    nlinarith
  have hpow_eq : 2 ^ (2 * s + 4) = 16 * (2 ^ s * 2 ^ s) := by
    rw [pow_add, two_mul, pow_add]
    ring
  rw [hpow_eq]
  have hsq : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' hpow hpow
  nlinarith

private theorem foldl_max_le_max_sum : ∀ (xs : List ℕ) (acc : ℕ),
    xs.foldl max acc ≤ max acc xs.sum
  | [], _ => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.sum_cons]
    exact (foldl_max_le_max_sum xs (max acc x)).trans (by omega)

private theorem maxActiveExps_le_totalTerms (m : ModSparseROABP) :
    m.maxActiveExps ≤ m.totalTerms := by
  unfold ModSparseROABP.maxActiveExps ModSparseROABP.totalTerms
  have h1 := foldl_max_le_max_sum (m.layers.map fun L => (layerActiveExps L).length) 0
  rw [Nat.zero_max] at h1
  refine h1.trans ?_
  have hsum_le : ∀ (ls : List (List SparseNatCellTerm)),
      (ls.map fun L => (layerActiveExps L).length).sum ≤ (ls.map List.length).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons]
      have hL : (layerActiveExps L).length ≤ L.length := by
        unfold layerActiveExps
        exact List.eraseDupsBy_sublist.length_le.trans (by simp)
      omega
  exact hsum_le m.layers

private theorem safeModTime_polyBounded :
    PolyBounded (fun q : IntSparseROABP × ℕ => (encProd encIntSparseROABP encUnary q).length)
      (fun q => modSparseROABPTime (safeReduceMod q)) := by
  let encQ := encProd encIntSparseROABP encUnary
  let ub (q : IntSparseROABP × ℕ) : ℕ :=
    let m := safeReduceMod q
    let L := m.layers.length
    let w := m.effWidth
    let t := m.layers.flatten.length
    let lp := q.snd + 3
    L * (64 * w * w * w * t + 32 * w * w * t + 64 * w * w + 32 * w * lp + 64 * w + 64) +
      32 * t * w + 64 * w * w + 64 * w + 128
  have hub_poly : ComputableInPolyTime ub encQ encUnary := by
    polytime [ub, ModSparseROABP.effWidth]
  obtain ⟨c, d, hub⟩ := hub_poly.polyBounded.exists_le
  refine PolyBounded.of_forall_le c d fun q => ?_
  refine le_trans ?_ (hub q)
  unfold modSparseROABPTime ub
  dsimp only
  set m := safeReduceMod q
  have ht_eq : m.totalTerms = m.layers.flatten.length := by
    simp [ModSparseROABP.totalTerms, List.length_flatten]
  have hs_le : m.maxActiveExps ≤ m.layers.flatten.length :=
    ht_eq ▸ maxActiveExps_le_totalTerms m
  have hlp_le : Nat.log 2 m.modulus + 1 ≤ q.snd + 3 := by
    have hlog := Nat.log_le_self 2 m.modulus
    have hm : m.modulus ≤ q.snd + 2 := safeReduceMod_modulus_le q
    omega
  rw [ht_eq]
  have ha : 64 * m.effWidth * m.effWidth * m.effWidth * m.maxActiveExps ≤
      64 * m.effWidth * m.effWidth * m.effWidth * m.layers.flatten.length :=
    Nat.mul_le_mul_left _ hs_le
  have hb : 32 * m.effWidth * m.effWidth * m.maxActiveExps ≤
      32 * m.effWidth * m.effWidth * m.layers.flatten.length :=
    Nat.mul_le_mul_left _ hs_le
  have hc : 32 * m.effWidth * (Nat.log 2 m.modulus + 1) ≤
      32 * m.effWidth * (q.snd + 3) :=
    Nat.mul_le_mul_left _ hlp_le
  have hd : m.layers.length *
      (64 * m.effWidth * m.effWidth * m.effWidth * m.maxActiveExps +
        32 * m.effWidth * m.effWidth * m.maxActiveExps +
        64 * m.effWidth * m.effWidth +
        32 * m.effWidth * (Nat.log 2 m.modulus + 1) +
        64 * m.effWidth + 64) ≤
      m.layers.length *
      (64 * m.effWidth * m.effWidth * m.effWidth * m.layers.flatten.length +
        32 * m.effWidth * m.effWidth * m.layers.flatten.length +
        64 * m.effWidth * m.effWidth +
        32 * m.effWidth * (q.snd + 3) +
        64 * m.effWidth + 64) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- `0`/`1`-valued modular PIT outcome on `safeReduceMod q`. -/
@[expose] def safeModDecideNat (q : IntSparseROABP × ℕ) : ℕ :=
  if echelonDecide (safeReduceMod q) then 1 else 0

private theorem safeModDecideNat_polyTime
    (henc : ComputableInPolyTime encodeModSparseROABP encModSparseROABP (encList encNat)) :
    ComputableInPolyTime safeModDecideNat (encProd encIntSparseROABP encUnary) encNat := by
  have hcomp : (sparseRazShpilkaCode.program outReg).ComputesInTime
      (fun _ q => encodeModSparseROABP (safeReduceMod q))
      (fun q _ => modSparseROABPTime (safeReduceMod q))
      (fun q ω => FitsModROABPWidth (safeReduceMod q) ω)
      safeModDecideNat := by
    intro q ω hfit _
    obtain ⟨y, ⟨n, hn, hexec⟩, hout⟩ := exec_sparseRazShpilkaCode (safeReduceMod q) ω
      (safeReduceMod_prime q) hfit
    have hpos : 1 ≤ modSparseROABPTime (safeReduceMod q) := by
      unfold modSparseROABPTime
      dsimp only
      omega
    refine ⟨n + 1, ?_, ?_⟩
    · rw [safeModDecideNat, ← hout]
      exact hexec.executes outReg
    · dsimp only
      omega
  exact hcomp.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime
    (safeModWidth_polyTime henc)
    safeModWidth_fitsModROABP
    safeModWidth_inputFits
    (henc.comp safeReduceMod_polyTime)
    safeModTime_polyBounded

/-! ## Multi-prime CRT decision procedure -/

@[local fun_prop]
private theorem intCoeffBitBudget_polyTime :
    ComputableInPolyTime intCoeffBitBudget encIntSparseROABP encUnary := by
  have heq (inst : IntSparseROABP) :
      intCoeffBitBudget inst =
        (inst.layers.flatten.map fun t => t.coeff.natAbs.size + 1).sum := by
    unfold intCoeffBitBudget
    induction inst.layers with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih]
  exact (by polytime : ComputableInPolyTime
      (fun inst : IntSparseROABP =>
        (inst.layers.flatten.map fun t => t.coeff.natAbs.size + 1).sum)
      encIntSparseROABP encUnary).of_enc_eq fun inst => congrArg encUnary (heq inst)

@[local fun_prop]
private theorem crtPrimeBound_polyTime :
    ComputableInPolyTime crtPrimeBound encIntSparseROABP encUnary := by
  polytime [crtPrimeBound, crtNumPrimes]

/-- Multi-prime CRT decision procedure for `SparseRatROABPPIT`. -/
@[expose] def decideSparseRatROABPPIT (inst : IntSparseROABP) : Bool :=
  decideIntWellFormed inst &&
  (List.range (crtPrimeBound inst + 1)).all fun p =>
    !decide p.Prime || decide (safeModDecideNat (inst, p) = 1)

theorem decideSparseRatROABPPIT_polyTime
    (henc : ComputableInPolyTime encodeModSparseROABP encModSparseROABP (encList encNat)) :
    ComputableInPolyTime decideSparseRatROABPPIT encIntSparseROABP encBool := by
  have _ : ComputableInPolyTime
      (fun q : IntSparseROABP × ℕ => !decide q.2.Prime || decide (safeModDecideNat q = 1))
      (encProd encIntSparseROABP encUnary) encBool :=
    bool_or' (bool_not.comp (unary_decide_prime.comp (snd encIntSparseROABP encUnary)))
      ((safeModDecideNat_polyTime henc).decide_eq' (const 1))
  polytime [decideSparseRatROABPPIT]

end PolyTimeLowering

end Cslib.Algorithms.WordRAM.ROABP.Internal
