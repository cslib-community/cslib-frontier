/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis
import CslibFrontier.Computability.Circuit.Boolean.Word.Rewire
import CslibFrontier.Foundations.Algebra.DFT
import CslibFrontier.Foundations.Algebra.Negacyclic
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Data.BitVec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `B₂` Fermat-Ring Negacyclic FFT and `O(w log w log log w)` Integer Multiplication

This module constructs clean-room, explicit fan-in-2 Boolean circuits over the canonical full binary
basis `B₂ = Cslib.Circuits.fullSignature 2 Bool` (`Cslib.Circuits.fullInterpretation (k := 2)`) for
arithmetic in Fermat quotient rings `ℤ / (2 ^ m + 1) ℤ` (`m = 2 ^ μ`), zero-multiplier power-of-2
twiddle shifts, radix-2 negacyclic Cooley–Tukey transforms, multiplier-free Garner CRT
reconstruction, and recursive Schönhage–Strassen unsigned `2w`-bit integer multiplication
(`Cslib.Circuits.Boolean.mulBits w`), strictly improving
`CslibFrontier.Computability.Circuit.Boolean.Karatsuba`'s `O(w ^ (log₂ 3))` bound to
`O(w log₂ w log₂ log₂ w)` unconditionally [SchonhageStrassen1971], [vonZurGathenGerhard2013],
[CooleyTukey1965], [CLRS2009], [KaratsubaOfman1962].

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.B2Interp`: canonical full binary basis interpretation.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.ofExp`: dyadic stage parameters.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatWord`: canonical `(m + 1)`-bit Fermat
  residue encoding.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatAddBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatSubBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatMulPow2Bits`: canonical Fermat-ring operations.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatButterflyGateBudget`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates`: explicit Schönhage–Strassen `B₂`
  gate recurrence.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.garner_fermat_mod_pow_two_eq_one`:
  `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.not_injective_mBitFermat`: `m`-bit pigeonhole
  obstruction for `ZMod (2 ^ m + 1)`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatAdd_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatSub_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMulPow2_on_canonical`:
  explicit linear-size `B₂` circuits for Fermat addition, subtraction, and power-of-2 twiddles.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMul`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates_le_mul_log`: explicit recursive `B₂`
  Fermat multiplier and `O(2 ^ N * N * log₂ N)` gate bound.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_mulBits_nlogn_loglogn`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.complexity_mulBits_b2_le_nlogn_loglogn`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.b2_mulBits_strictly_beats_karatsuba_asymptotically`:
  explicit `O(w log₂ w log₂ log₂ w)` `B₂` circuits for `mulBits w` strictly beating Karatsuba.

## References

* [A. Schönhage and V. Strassen, *Schnelle Multiplikation großer Zahlen*][SchonhageStrassen1971]
* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013]
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
* [A. A. Karatsuba and Y. Ofman, *Multiplication of Many-Digital Numbers by Automatic
  Computers*][KaratsubaOfman1962]
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.BitListSynthesis
open Finset

/-- Canonical full binary basis interpretation `fullInterpretation (k := 2)`. -/
abbrev B2Interp : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

/-- Structured parameters for one Schönhage–Strassen dyadic Fermat-negacyclic stage at
`W = 2 ^ expN`. -/
structure FermatStageParams where
  /-- Dyadic exponent `N` with `W = 2 ^ N`. -/
  expN : ℕ
  /-- Transform log-length `k = (expN + 1) / 2` (`R = 2 ^ k`). -/
  fftLogLen : ℕ := (expN + 1) / 2
  /-- Limb log-width `β = expN / 2` (`b = 2 ^ β`, `R * b = 2 ^ expN`). -/
  limbLogWidth : ℕ := expN / 2
  /-- Recursive Fermat log-width `μ = β + 1` (`m = 2 ^ μ = 2 * b`). -/
  subFermatExp : ℕ := expN / 2 + 1

namespace FermatStageParams

/-- Canonical stage parameters at dyadic exponent `N`. -/
@[expose] def ofExp (N : ℕ) : FermatStageParams :=
  { expN := N }

/-- Product of transform length `2 ^ k` and limb width `2 ^ β` equals `2 ^ N`. -/
theorem transformLen_mul_limbWidth (N : ℕ) :
    2 ^ (ofExp N).fftLogLen * 2 ^ (ofExp N).limbLogWidth = 2 ^ N := by
  dsimp only [ofExp]
  rw [← pow_add]
  congr 1
  omega

/-- Exact shifted-halving identity `subFermatExp - 2 = (N - 2) / 2` for all `N ≥ 2`. -/
theorem subFermatExp_sub_two (N : ℕ) (hN : 2 ≤ N) :
    (ofExp N).subFermatExp - 2 = (N - 2) / 2 := by
  dsimp only [ofExp]
  omega

/-- Sharp Garner exponent inequality `k + 2 ≤ 2 ^ (β + 1)` for all `N ≥ 2` (failing at `N = 1`). -/
theorem modPowBits_le_subFermatWidth {N : ℕ} (hN : 2 ≤ N) :
    (ofExp N).fftLogLen + 2 ≤ 2 ^ (ofExp N).subFermatExp := by
  dsimp only [ofExp]
  rcases (by omega : N = 2 ∨ N = 3 ∨ 4 ≤ N) with rfl | rfl | hN4
  · decide
  · decide
  · have hpow : ∀ d, 2 ≤ d → d + 3 ≤ 2 ^ (d + 1) := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd2
        · omega
        · decide
        · have ih' := ih hd2
          rw [pow_succ 2 (d + 1)]
          omega
    have := hpow (N / 2) (by omega)
    omega

/-- **Multiplier-free Garner CRT inverse identity:** `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all
`N ≥ 2`. -/
theorem garner_fermat_mod_pow_two_eq_one {N : ℕ} (hN : 2 ≤ N) :
    (2 ^ (2 ^ (ofExp N).subFermatExp) + 1) % 2 ^ ((ofExp N).fftLogLen + 2) = 1 := by
  have hle := modPowBits_le_subFermatWidth hN
  have hdvd : 2 ^ ((ofExp N).fftLogLen + 2) ∣ 2 ^ (2 ^ (ofExp N).subFermatExp) :=
    Nat.pow_dvd_pow 2 hle
  have hgt : 1 < 2 ^ ((ofExp N).fftLogLen + 2) :=
    Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_eq_of_lt hgt,
    Nat.mod_eq_of_lt hgt]

end FermatStageParams

/-! ### 1. Pigeonhole obstruction and canonical `(m + 1)`-bit Fermat residues -/

/-- No `m`-bit encoding can injectively represent `ZMod (2 ^ m + 1)` (`2 ^ m < 2 ^ m + 1`). -/
theorem not_injective_mBitFermat (m : ℕ) (enc : ZMod (2 ^ m + 1) → BitString m) :
    ¬ Function.Injective enc := by
  intro hinj
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [ZMod.card, BitString.card] at hcard
  omega

/-- Unsigned integer value of an `(m + 1)`-bit wire vector reduced modulo `2 ^ m + 1`. -/
@[expose] def fermatWordMod (m : ℕ) (u : BitString (m + 1)) : ZMod (2 ^ m + 1) :=
  ((BitString.equivFin (m + 1) u).val : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit representative in `[0, 2 ^ m]` of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitString (m + 1) :=
  fun i => z.val.testBit i.val

/-- Canonical `(m + 1)`-bit `BitVec` representative of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitVec (m + 1) :=
  BitVec.ofNat (m + 1) z.val

/-- Canonical `(m + 1)`-bit addition on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatAddBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m (((u + v) % (2 ^ m + 1) : ℕ) : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit subtraction on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatSubBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m ((u : ZMod (2 ^ m + 1)) - (v : ZMod (2 ^ m + 1)))

/-- Canonical `(m + 1)`-bit power-of-2 twiddle scaling `(u * 2 ^ s) mod (2 ^ m + 1)`. -/
@[expose] def fermatMulPow2Bits (m s : ℕ) (u : BitString (m + 1)) : BitString (m + 1) :=
  let uVal := (BitString.equivFin (m + 1) u).val
  canonicalFermatBits m ((uVal : ZMod (2 ^ m + 1)) * (2 : ZMod (2 ^ m + 1)) ^ s)

/-- The canonical `(m + 1)`-bit word has unsigned value `z.val ≤ 2 ^ m`. -/
theorem toNat_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    (canonicalFermatWord m z).toNat = z.val := by
  have hz : z.val < 2 ^ m + 1 := z.val_lt
  have hpow : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := m)
    omega
  simp only [canonicalFermatWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hz hpow)

/-- Bit `i` of `canonicalFermatWord m z` agrees with `canonicalFermatBits m z i`. -/
theorem getLsbD_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) (i : Fin (m + 1)) :
    (canonicalFermatWord m z).getLsbD i.val = canonicalFermatBits m z i := by
  simp only [canonicalFermatWord, canonicalFermatBits, BitVec.getLsbD_ofNat, i.isLt,
    decide_true, Bool.true_and]

/-- `fermatWordMod m` is a left inverse to `canonicalFermatBits m`, witnessing injectivity of
`(m + 1)`-bit Fermat encodings. -/
theorem fermatWordMod_canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    fermatWordMod m (canonicalFermatBits m z) = z := by
  unfold fermatWordMod
  have hbits : canonicalFermatBits m z =
      fun i : Fin (m + 1) => (canonicalFermatWord m z).getLsbD i.val :=
    funext fun i => (getLsbD_canonicalFermatWord m z i).symm
  rw [hbits, ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    toNat_canonicalFermatWord, ZMod.natCast_zmod_val]

/-- Every `u : BitString (m + 1)` whose unsigned value is at most `2 ^ m` is already
`canonicalFermatWord m (fermatWordMod m u)`. -/
private theorem canonicalFermatWord_fermatWordMod {m : ℕ} {u : BitString (m + 1)}
    (hu : (BitString.equivFin (m + 1) u).val ≤ 2 ^ m) :
    canonicalFermatWord m (fermatWordMod m u) = BitString.equivBitVec u := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, BitString.toNat_equivBitVec_eq_equivFin]
  unfold fermatWordMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-! ### 2. Core `B₂` word-synthesis primitives -/

/-- `B2Interp` simulates the De Morgan basis `Boolean.interpretation` with `1` gate per gate. -/
private theorem b2_simulates_deMorgan :
    B2Interp.SimulatesWithCost Boolean.interpretation (fun _ => 1) := by
  refine fullInterpretation_simulatesWithCost Boolean.interpretation fun op => ?_
  cases op <;> simp

/-- Any `B₂` circuit computing `f` can be plugged into a `Synthesis` context whose wires supply
its inputs, paying `c.size` gates. -/
private theorem synthesis_of_b2_circuit {n m r : ℕ} {s : Set (BooleanFunction n)}
    {c : Circuit (fullSignature 2 Bool) m r} {f : BitString m → BitString r}
    (hc : c.Computes B2Interp f) {args : Fin m → BooleanFunction n} (hargs : ∀ i, args i ∈ s) :
    Synthesis B2Interp s (Set.range fun j : Fin r => fun x => f (fun i => args i x) j) c.size := by
  intro g₁ p₁ hp₁
  choose feed hfeed using fun i => mem_available.mp (hp₁ (hargs i))
  refine ⟨g₁ + c.size, p₁.append feed c.program, le_rfl, ?_, ?_⟩
  · intro h hh
    obtain ⟨w, hw⟩ := mem_available.mp hh
    exact mem_available.mpr
      ⟨w.castAdd c.size, fun x => (Program.trace_append_castAdd p₁ feed B2Interp x _ w).trans
        (hw x)⟩
  · rintro _ ⟨j, rfl⟩
    refine mem_available.mpr ⟨Program.appendedWire feed (c.outputs j), fun x => ?_⟩
    rw [Program.trace_append_appendedWire]
    have hev := congrFun (hc (fun i => args i x)) j
    have hin : (fun i => p₁.trace B2Interp x (feed i)) = fun i => args i x :=
      funext fun i => hfeed i x
    rw [hin]
    exact hev

/-- Reusing `Karatsuba.complexity_mulBits_le` inside `B₂` via 1-for-1 De Morgan simulation:
multiplying two available `w`-bit words into `2w` bits costs at most `Karatsuba.gates w + 1`
`B₂` gates. -/
private theorem synthesis_b2_word_mul_karatsuba {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + w) * (b x).setWidth (w + w))
      (Karatsuba.gates w + 1) := by
  obtain ⟨cDM, hcDM, hszDM⟩ := complexity_le_iff.mp (complexity_mulBits_le w)
  obtain ⟨cB2, hcB2, hszB2⟩ := cDM.exists_simulation_le b2_simulates_deMorgan
  have hcomp : cB2.Computes B2Interp (mulBits w) := fun x =>
    (congrFun hcB2 x).trans (hcDM x)
  let args : Fin (w + w) → BooleanFunction n :=
    Fin.append (fun i x => (a x).getLsbD i.val) (fun i x => (b x).getLsbD i.val)
  have hargs : ∀ i, args i ∈ s := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simpa only [args, Fin.append_left] using ha ⟨i, rfl⟩
    | right i =>
      simpa only [args, Fin.append_right] using hb ⟨i, rfl⟩
  have hsyn := synthesis_of_b2_circuit hcomp hargs
  refine hsyn.mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨j, rfl⟩
  refine ⟨j, funext fun x => ?_⟩
  have hfst : BitString.fstBits (fun i => args i x) = fun i => (a x).getLsbD i.val := by
    funext i; simp only [BitString.fstBits_apply, args, Fin.append_left]
  have hsnd : BitString.sndBits (fun i => args i x) = fun i => (b x).getLsbD i.val := by
    funext i; simp only [BitString.sndBits_apply, args, Fin.append_right]
  have hmul : ((a x).setWidth (w + w) * (b x).setWidth (w + w)).toNat =
      (a x).toNat * (b x).toNat := by
    have haLt := (a x).isLt
    have hbLt := (b x).isLt
    have hab : (a x).toNat * (b x).toNat < 2 ^ (w + w) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' haLt hbLt
    have hw : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : (a x).toNat < 2 ^ (w + w)),
      Nat.mod_eq_of_lt (by omega : (b x).toNat < 2 ^ (w + w)), Nat.mod_eq_of_lt hab]
  simp only [mulBits, hfst, hsnd]
  rw [← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    ← hmul, BitVec.testBit_toNat]

/-- Bitwise complement of an available `w`-bit word uses `w` `B₂` gates. -/
private theorem synthesis_b2_word_not {n w : ℕ} {s : Set (BooleanFunction n)}
    (a : BitString n → BitVec w) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => ~~~a x) w := by
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => !(a x).getLsbD i.val) (fun _ => 1) fun i =>
      full_bin_mem (ha ⟨i, rfl⟩) (ha ⟨i, rfl⟩) (fun u _ => !u)
  refine h.mono Set.Subset.rfl ?_ (by simp)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  simp only [BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]

/-- Masking an available `w`-bit word by a flag bit uses `w` `B₂` gates. -/
private theorem synthesis_b2_word_mask {n w : ℕ} {s : Set (BooleanFunction n)}
    (flag : BooleanFunction n) (negateFlag : Bool) (a : BitString n → BitVec w)
    (hf : flag ∈ s) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => if (if negateFlag then !flag x else flag x) then a x else 0) w := by
  let op : Bool → Bool → Bool := fun fl bit => (if negateFlag then !fl else fl) && bit
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => op (flag x) ((a x).getLsbD i.val)) (fun _ => 1) fun i =>
      full_bin_mem hf (ha ⟨i, rfl⟩) op
  refine h.mono Set.Subset.rfl ?_ (by simp)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  simp only [op]
  cases negateFlag <;> cases flag x <;> simp

/-- Multiplexing two available `w`-bit words by an available flag uses `3 * w` `B₂` gates. -/
private theorem synthesis_b2_word_mux {n w : ℕ} {s : Set (BooleanFunction n)}
    (flag : BooleanFunction n) (a b : BitString n → BitVec w)
    (hf : flag ∈ s) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => if flag x then a x else b x) (3 * w) := by
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => if flag x then (a x).getLsbD i.val else (b x).getLsbD i.val)
    (fun _ => 3) fun i => synthesis_mux hf (hb ⟨i, rfl⟩) (ha ⟨i, rfl⟩)
  refine h.mono Set.Subset.rfl ?_ (by simp [Nat.mul_comm])
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  dsimp only
  cases flag x <;> rfl

/-- Constant word wires are already available whenever `false` and `true` are in `s`. -/
private theorem wordWires_const_subset {n w : ℕ} {s : Set (BooleanFunction n)}
    (v : BitVec w) (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    wordWires (fun _ : BitString n => v) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  cases h : v.getLsbD i.val
  · simpa only [h] using hF
  · simpa only [h] using hT

/-- `faCarry` agrees with the disjunction form of `BitVec.carry_succ`. -/
private theorem faCarry_eq_or (a b c : Bool) :
    faCarry a b c = ((a && b) || ((a ^^ b) && c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- `faSum` agrees with `BitVec.getLsbD_add_add_bool`. -/
private theorem carry_succ_eq_faCarry {w : ℕ} (a b : BitVec w) (c : Bool) (t : ℕ) :
    BitVec.carry (t + 1) a b c = faCarry (a.getLsbD t) (b.getLsbD t) (BitVec.carry t a b c) := by
  rw [BitVec.carry_succ, faCarry_eq_or]
  cases a.getLsbD t <;> cases b.getLsbD t <;> cases BitVec.carry t a b c <;> decide

/-- Prefix ripple-carry adder in `B₂`: computes the low `k` sum bits and carry bit `k` in `5 * k`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry_prefix {n w : ℕ} (a b : BitString n → BitVec w)
    (c : Bool) :
    ∀ (k : ℕ), k ≤ w → ∀ {s : Set (BooleanFunction n)},
      wordWires a ⊆ s → wordWires b ⊆ s → (fun _ => c) ∈ s →
      Synthesis B2Interp s
        ((Set.range fun i : Fin k =>
            fun x => (a x + b x + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i.val) ∪
          {fun x => BitVec.carry k (a x) (b x) c})
        (5 * k)
  | 0, _, _, _, _, hc => by
    refine Synthesis.of_subset ?_
    rintro _ (⟨i, _⟩ | rfl)
    · exact i.elim0
    · simpa only [BitVec.carry_zero] using hc
  | k + 1, hk, s, ha, hb, hc => by
    have hprev := synthesis_b2_word_addCarry_prefix a b c k (by omega) ha hb hc
    have hfa := synthesis_fullAdder
      (s := s ∪ ((Set.range fun i : Fin k =>
          fun x => (a x + b x + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i.val) ∪
        {fun x => BitVec.carry k (a x) (b x) c}))
      (a := fun x => (a x).getLsbD k) (b := fun x => (b x).getLsbD k)
      (c := fun x => BitVec.carry k (a x) (b x) c)
      (Set.mem_union_left _ (ha ⟨⟨k, by omega⟩, rfl⟩))
      (Set.mem_union_left _ (hb ⟨⟨k, by omega⟩, rfl⟩))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    refine (hprev.comp hfa).mono Set.Subset.rfl ?_ (by omega)
    rintro f (⟨i, rfl⟩ | rfl)
    · by_cases hi : i.val < k
      · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨i.val, hi⟩, rfl⟩)
      · have hik : i.val = k := by omega
        refine Set.mem_union_right _ (Set.mem_union_left _ ?_)
        rw [Set.mem_singleton_iff]
        funext x
        dsimp only
        rw [hik, BitVec.getLsbD_add_add_bool (by omega : k < w)]
        exact (Bool.xor_assoc ..).symm
    · refine Set.mem_union_right _ (Set.mem_union_right _ ?_)
      rw [Set.mem_singleton_iff]
      funext x
      exact carry_succ_eq_faCarry (a x) (b x) c k

/-- Full `w`-bit ripple-carry addition with initial carry `c` AND carry-out bit in `5 * w`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w) (c : Bool)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hc : (fun _ => c) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x + b x + BitVec.setWidth w (BitVec.ofBool c)) ∪
        {fun x => BitVec.carry w (a x) (b x) c})
      (5 * w) :=
  synthesis_b2_word_addCarry_prefix a b c w le_rfl ha hb hc

/-- `a + b` modulo `2 ^ w` in `5 * w` `B₂` gates. -/
private theorem synthesis_b2_word_add {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x + b x) (5 * w) := by
  have h := synthesis_b2_word_addCarry a b false ha hb hF
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  refine Set.mem_union_left _ ⟨i, funext fun x => ?_⟩
  dsimp only
  have hzero : BitVec.setWidth w (BitVec.ofBool false) = 0#w := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hzero, BitVec.add_zero]

/-- Zero-extending `a, b : BitVec w` to `w + 1` bits preserves `BitVec.carry t` for `t ≤ w`. -/
private theorem bitvec_carry_setWidth {w : ℕ} (a b : BitVec w) (c : Bool) :
    ∀ t ≤ w, BitVec.carry t (a.setWidth (w + 1)) (b.setWidth (w + 1)) c = BitVec.carry t a b c
  | 0, _ => by simp only [BitVec.carry_zero]
  | t + 1, ht => by
    rw [BitVec.carry_succ, BitVec.carry_succ, bitvec_carry_setWidth a b c t (by omega)]
    simp only [BitVec.getLsbD_setWidth, show t < w + 1 by omega, decide_true, Bool.true_and]

/-- Full `w`-bit ripple-carry addition without overflow: computes `(a.setWidth (w + 1) +
b.setWidth (w + 1))` in `5 * w` `B₂` gates. -/
private theorem synthesis_b2_word_add_ext {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + 1) + (b x).setWidth (w + 1))
      (5 * w) := by
  have h := synthesis_b2_word_addCarry a b false ha hb hF
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < w
  · refine Set.mem_union_left _ ⟨⟨i.val, hi⟩, funext fun x => ?_⟩
    dsimp only
    have hzero : BitVec.setWidth w (BitVec.ofBool false) = 0#w := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hzero, BitVec.add_zero]
    rw [BitVec.getLsbD_add (by omega : i.val < w),
      BitVec.getLsbD_add (by omega : i.val < w + 1),
      bitvec_carry_setWidth (a x) (b x) false i.val (by omega)]
    simp only [BitVec.getLsbD_setWidth, show i.val < w + 1 by omega, decide_true, Bool.true_and]
  · have hiw : i.val = w := by omega
    refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    dsimp only
    rw [hiw, BitVec.getLsbD_add (by omega : w < w + 1),
      bitvec_carry_setWidth (a x) (b x) false w le_rfl]
    simp only [BitVec.getLsbD_setWidth, show w < w + 1 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_of_ge _ _ le_rfl, Bool.false_xor]

/-- Two's complement identity `a - b = a + ~~~b + 1` in `BitVec w`. -/
private theorem bitvec_sub_eq_add_not_add_one {w : ℕ} (a b : BitVec w) :
    a - b = a + ~~~b + BitVec.setWidth w (BitVec.ofBool true) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  exact congrArg _ (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth]))

/-- Subtraction `a - b` modulo `2 ^ w` in `6 * w` `B₂` gates. -/
private theorem synthesis_b2_word_sub {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x - b x) (6 * w) := by
  have h1 := synthesis_b2_word_not b hb
  have h2 := synthesis_b2_word_addCarry (s := s ∪ wordWires fun x => ~~~b x)
    a (fun x => ~~~b x) true (ha.trans Set.subset_union_left) Set.subset_union_right
    (Set.mem_union_left _ hT)
  refine (h1.trans h2).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine Set.mem_union_left _ ⟨i, funext fun x => ?_⟩
  dsimp only
  rw [bitvec_sub_eq_add_not_add_one]

/-- Subtraction `a - b` together with unsigned comparison `a.ult b` in `6 * w + 1` `B₂` gates. -/
private theorem synthesis_b2_word_sub_ult {n w : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - b x) ∪ {fun x => (a x).ult (b x)})
      (6 * w + 1) := by
  have h1 := synthesis_b2_word_not b hb
  have h2 := synthesis_b2_word_addCarry (s := s ∪ wordWires fun x => ~~~b x)
    a (fun x => ~~~b x) true (ha.trans Set.subset_union_left) Set.subset_union_right
    (Set.mem_union_left _ hT)
  have h12 := h1.trans h2
  have h3 := full_bin_mem (s := s ∪ (wordWires (fun x =>
      a x + ~~~b x + BitVec.setWidth w (BitVec.ofBool true)) ∪
      {fun x => BitVec.carry w (a x) (~~~b x) true}))
    (f := fun x => BitVec.carry w (a x) (~~~b x) true)
    (g := fun x => BitVec.carry w (a x) (~~~b x) true)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (fun u _ => !u)
  refine (h12.comp h3).mono Set.Subset.rfl ?_ (by omega)
  rintro _ (⟨i, rfl⟩ | rfl)
  · refine Set.mem_union_left _ (Set.mem_union_left _ ⟨i, funext fun x => ?_⟩)
    dsimp only
    rw [bitvec_sub_eq_add_not_add_one]
  · refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    exact BitVec.ult_eq_not_carry (x := a x) (y := b x)

/-- Subtraction by a compile-time constant `v` together with `a.ult v` in `5 * w + 1` `B₂` gates
(since `~~~v` is a constant). -/
private theorem synthesis_b2_word_sub_const_ult {n w : ℕ} {s : Set (BooleanFunction n)}
    (a : BitString n → BitVec w) (v : BitVec w)
    (ha : wordWires a ⊆ s) (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - v) ∪ {fun x => (a x).ult v})
      (5 * w + 1) := by
  have h1 := synthesis_b2_word_addCarry a (fun _ => ~~~v) true ha
    (wordWires_const_subset (~~~v) hF hT) hT
  have h2 := full_bin_mem (s := s ∪ (wordWires (fun x =>
      a x + ~~~v + BitVec.setWidth w (BitVec.ofBool true)) ∪
      {fun x => BitVec.carry w (a x) (~~~v) true}))
    (f := fun x => BitVec.carry w (a x) (~~~v) true)
    (g := fun x => BitVec.carry w (a x) (~~~v) true)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (fun u _ => !u)
  refine (h1.comp h2).mono Set.Subset.rfl ?_ (by omega)
  rintro _ (⟨i, rfl⟩ | rfl)
  · refine Set.mem_union_left _ (Set.mem_union_left _ ⟨i, funext fun x => ?_⟩)
    dsimp only
    rw [bitvec_sub_eq_add_not_add_one]
  · refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    exact BitVec.ult_eq_not_carry (x := a x) (y := v)

/-- `w`-bit equality-to-zero test `decide (a x = 0)` in `w` `B₂` gates via `synthesis_cmpEq`. -/
private theorem synthesis_b2_word_isZero {n w : ℕ} {s : Set (BooleanFunction n)}
    (a : BitString n → BitVec w) (ha : wordWires a ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s {fun x => decide (a x = 0)} w := by
  let bits : List (BooleanFunction n) := List.ofFn fun i : Fin w => fun x => (a x).getLsbD i.val
  have hbits : listSet bits ⊆ s := by
    intro f hf
    rw [listSet, Set.mem_ofPred_eq, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact ha ⟨i, rfl⟩
  have hlen : bits.length = w := List.length_ofFn
  have hval : ∀ x, bitsListVal bits x = (a x).toNat := by
    intro x
    have hgen : ∀ (k : ℕ) (f : BitString n → BitVec k),
        bitsListVal (List.ofFn fun i : Fin k => fun y => (f y).getLsbD i.val) x =
          (f x).toNat := by
      intro k f
      induction k with
      | zero =>
        simp only [List.ofFn_zero, bitsListVal]
        have := (f x).isLt; omega
      | succ k ih =>
        rw [List.ofFn_succ, bitsListVal]
        have htail : (fun i : Fin k => fun y => (f y).getLsbD i.succ.val) =
            (fun i : Fin k => fun y => ((f y >>> 1).setWidth k).getLsbD i.val) := by
          funext i y
          simp only [BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
            BitVec.getLsbD_ushiftRight, Fin.val_succ, Nat.add_comm 1 i.val]
        rw [htail, ih (fun y => (f y >>> 1).setWidth k)]
        have hdiv : ((f x >>> 1).setWidth k).toNat = (f x).toNat / 2 := by
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            pow_one]
          have hv := (f x).isLt
          rw [pow_succ'] at hv
          exact Nat.mod_eq_of_lt (by omega)
        rw [hdiv]
        have hbit : (f x).getLsbD 0 = decide ((f x).toNat % 2 = 1) := by
          rcases Nat.mod_two_eq_zero_or_one (f x).toNat with h | h <;>
            simp [BitVec.getLsbD, Nat.testBit_zero, h]
        rw [Fin.val_zero, hbit]
        rcases Nat.mod_two_eq_zero_or_one (f x).toNat with h0 | h1
        · simp only [h0, zero_ne_one, decide_false, b2n, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, decide_true, b2n, ↓reduceIte]; omega
    exact hgen w a
  have hcmp := synthesis_cmpEq bits 0 hT hbits (by rw [hlen]; exact Nat.two_pow_pos w)
  refine hcmp.mono Set.Subset.rfl ?_ (by omega)
  rintro _ rfl
  rw [Set.mem_singleton_iff]
  funext x
  rw [hval x, decide_eq_decide]
  exact ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩


/-! ### 3. Explicit `B₂` Fermat quotient ring `ZMod (2 ^ m + 1)` arithmetic gadgets -/

/-- Exact arithmetic formula for canonical Fermat addition on `[0, 2 ^ m]`. -/
private theorem canonicalFermatWord_add_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    let S : BitVec (m + 2) :=
      (canonicalFermatWord m u).setWidth (m + 2) + (canonicalFermatWord m v).setWidth (m + 2)
    let M : BitVec (m + 2) := BitVec.ofNat (m + 2) (2 ^ m + 1)
    canonicalFermatWord m (u + v) =
      if S.ult M then S.setWidth (m + 1) else (S - M).setWidth (m + 1) := by
  intro S M
  have hu : u.val ≤ 2 ^ m := Nat.lt_succ_iff.mp u.val_lt
  have hv : v.val ≤ 2 ^ m := Nat.lt_succ_iff.mp v.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hpow2 : 2 ^ (m + 1) < 2 ^ (m + 2) := by
    rw [pow_succ (2 : ℕ) (m + 1)]; have := Nat.two_pow_pos (m + 1); omega
  have hS : S.toNat = u.val + v.val := by
    simp only [S, BitVec.toNat_add, BitVec.toNat_setWidth, toNat_canonicalFermatWord]
    have h1 : u.val < 2 ^ (m + 2) := by omega
    have h2 : v.val < 2 ^ (m + 2) := by omega
    have h3 : u.val + v.val < 2 ^ (m + 2) := by
      have : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have hM : M.toNat = 2 ^ m + 1 := by
    simp only [M, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (u + v).val = (u.val + v.val) % (2 ^ m + 1) := ZMod.val_add u v
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, hval]
  by_cases hlt : u.val + v.val < 2 ^ m + 1
  · have hult : S.ult M = true := by
      rw [BitVec.ult, hS, hM]; exact decide_eq_true hlt
    simp only [hult, ↓reduceIte, BitVec.toNat_setWidth, hS, Nat.mod_eq_of_lt hlt]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hult : S.ult M = false := by
      rw [BitVec.ult, hS, hM]; exact decide_eq_false hlt
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_sub, hS,
      hM]
    have hsub_lt : u.val + v.val - (2 ^ m + 1) < 2 ^ m + 1 := by omega
    have hmod : (u.val + v.val) % (2 ^ m + 1) = u.val + v.val - (2 ^ m + 1) := by
      conv_lhs => rw [show u.val + v.val = (u.val + v.val - (2 ^ m + 1)) + (2 ^ m + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod]
    have hwrap : (2 ^ (m + 2) - (2 ^ m + 1) + (u.val + v.val)) % 2 ^ (m + 2) =
        u.val + v.val - (2 ^ m + 1) := by
      rw [show 2 ^ (m + 2) - (2 ^ m + 1) + (u.val + v.val) =
          (u.val + v.val - (2 ^ m + 1)) + 2 ^ (m + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hwrap, Nat.mod_eq_of_lt (by omega)]

/-- Canonical `(m + 1)`-bit Fermat addition in `13 * m + 19` `B₂` gates. -/
private theorem synthesis_b2_fermatAdd {n m : ℕ} {s : Set (BooleanFunction n)}
    (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x + v x)) (13 * m + 19) := by
  let S : BitString n → BitVec (m + 2) := fun x =>
    (canonicalFermatWord m (u x)).setWidth (m + 2) +
      (canonicalFermatWord m (v x)).setWidth (m + 2)
  let M : BitVec (m + 2) := BitVec.ofNat (m + 2) (2 ^ m + 1)
  have h1 : Synthesis B2Interp s (wordWires S) (5 * (m + 1)) :=
    synthesis_b2_word_add_ext _ _ hu hv hF
  have h2 : Synthesis B2Interp (s ∪ wordWires S)
      (wordWires (fun x => S x - M) ∪ {fun x => (S x).ult M}) (5 * (m + 2) + 1) :=
    synthesis_b2_word_sub_const_ult S M Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  have h12 := h1.comp h2
  let s₂ := s ∪ (wordWires S ∪ (wordWires (fun x => S x - M) ∪ {fun x => (S x).ult M}))
  have hF₂ : (fun _ => false) ∈ s₂ := Set.mem_union_left _ hF
  have hS₂ : wordWires S ⊆ s₂ :=
    Set.subset_union_left.trans Set.subset_union_right
  have hD₂ : wordWires (fun x => S x - M) ⊆ s₂ :=
    (Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right
  have hult₂ : (fun x => (S x).ult M) ∈ s₂ :=
    Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _ rfl))
  have h3 : Synthesis B2Interp s₂
      (wordWires fun x => if (S x).ult M then (S x).setWidth (m + 1)
        else (S x - M).setWidth (m + 1)) (3 * (m + 1)) :=
    synthesis_b2_word_mux _ _ _ hult₂
      (wordWires_setWidth_subset hS₂ hF₂) (wordWires_setWidth_subset hD₂ hF₂)
  refine (h12.trans h3).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  exact congrArg (fun w => w.getLsbD i.val) (canonicalFermatWord_add_eq m (u x) (v x)).symm

/-- Exact arithmetic formula for canonical Fermat negation on `[0, 2 ^ m]`. -/
private theorem canonicalFermatWord_neg_eq (m : ℕ) (u : ZMod (2 ^ m + 1)) :
    let U := canonicalFermatWord m u
    let M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
    canonicalFermatWord m (-u) = if !decide (U = 0) then M - U else 0 := by
  intro U M
  have hu : u.val < 2 ^ m + 1 := u.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hU : U.toNat = u.val := toNat_canonicalFermatWord m u
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  by_cases h0 : u = 0
  · subst h0
    have hU0 : U = 0 := BitVec.eq_of_toNat_eq (by simp [hU])
    simp [hU0]
  · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun hz => h0 ((ZMod.val_eq_zero u).mp hz)
    have hUne : U ≠ 0 := fun h => by
      have : U.toNat = 0 := by simp [h]
      omega
    simp only [hUne, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_sub, hU]
    have hneg : (-u).val = 2 ^ m + 1 - u.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h h0)]
    rw [hneg]
    by_cases hm : m = 0
    · subst hm
      have : u.val = 1 := by omega
      simp [M, this]
    · have hMlt : 2 ^ m + 1 < 2 ^ (m + 1) := by
        rw [pow_succ]
        have : 2 ≤ 2 ^ m := Nat.le_self_pow hm 2
        omega
      have hM : M.toNat = 2 ^ m + 1 := by
        simp only [M, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMlt]
      rw [hM]
      rw [show 2 ^ (m + 1) - u.val + (2 ^ m + 1) = (2 ^ m + 1 - u.val) + 2 ^ (m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Canonical `(m + 1)`-bit Fermat negation in `8 * m + 8` `B₂` gates. -/
private theorem synthesis_b2_fermatNeg {n m : ℕ} {s : Set (BooleanFunction n)}
    (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (-u x)) (8 * m + 8) := by
  let U : BitString n → BitVec (m + 1) := fun x => canonicalFermatWord m (u x)
  let M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
  have hsub : Synthesis B2Interp s (wordWires fun x => M - U x) (6 * (m + 1)) :=
    synthesis_b2_word_sub (fun _ => M) U (wordWires_const_subset M hF hT) hu hT
  have hzero : Synthesis B2Interp (s ∪ wordWires fun x => M - U x)
      {fun x => decide (U x = 0)} (m + 1) :=
    synthesis_b2_word_isZero U (hu.trans Set.subset_union_left) (Set.mem_union_left _ hT)
  have h12 := hsub.comp hzero
  have hmask : Synthesis B2Interp
      (s ∪ (wordWires (fun x => M - U x) ∪ {fun x => decide (U x = 0)}))
      (wordWires fun x => if !decide (U x = 0) then M - U x else 0) (m + 1) :=
    synthesis_b2_word_mask (fun x => decide (U x = 0)) true (fun x => M - U x)
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      (Set.subset_union_left.trans Set.subset_union_right)
  refine (h12.trans hmask).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  exact congrArg (fun w => w.getLsbD i.val) (canonicalFermatWord_neg_eq m (u x)).symm

/-- Exact arithmetic formula for canonical Fermat subtraction on `[0, 2 ^ m]`. -/
private theorem canonicalFermatWord_sub_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    let U := canonicalFermatWord m u
    let V := canonicalFermatWord m v
    let M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
    let D := U - V
    canonicalFermatWord m (u - v) = if U.ult V then D + M else D := by
  intro U V M D
  have hu : u.val < 2 ^ m + 1 := u.val_lt
  have hv : v.val < 2 ^ m + 1 := v.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hU : U.toNat = u.val := toNat_canonicalFermatWord m u
  have hV : V.toNat = v.val := toNat_canonicalFermatWord m v
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  by_cases hlt : u.val < v.val
  · have hult : U.ult V = true := by rw [BitVec.ult, hU, hV]; exact decide_eq_true hlt
    simp only [hult, ↓reduceIte]
    have hsub_val : (u - v).val = 2 ^ m + 1 + u.val - v.val := by
      have hsub_eq : u - v = ((2 ^ m + 1 + u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_val]
    have hDM : (D + M).toNat = (2 ^ (m + 1) - v.val + u.val + (2 ^ m + 1)) % 2 ^ (m + 1) := by
      simp only [D, M, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hU, hV,
        Nat.add_mod_mod, Nat.mod_add_mod]
    rw [hDM]
    rw [show 2 ^ (m + 1) - v.val + u.val + (2 ^ m + 1) =
        (2 ^ m + 1 + u.val - v.val) + 2 ^ (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hult : U.ult V = false := by rw [BitVec.ult, hU, hV]; exact decide_eq_false hlt
    simp only [hult, Bool.false_eq_true, ↓reduceIte]
    have hsub_val : (u - v).val = u.val - v.val := by
      have hsub_eq : u - v = ((u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_val]
    simp only [D, BitVec.toNat_sub, hU, hV]
    rw [show 2 ^ (m + 1) - v.val + u.val = (u.val - v.val) + 2 ^ (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Synthesize conditional Fermat subtraction `if A.ult B then (A - B) + (2 ^ m + 1) else A - B`
on two `(m + 1)`-bit words in `14 * m + 15` `B₂` gates. -/
private theorem synthesis_b2_fermatSub_words {n m : ℕ} {s : Set (BooleanFunction n)}
    (A B : BitString n → BitVec (m + 1)) (hA : wordWires A ⊆ s) (hB : wordWires B ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    let M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
    Synthesis B2Interp s
      (wordWires fun x => if (A x).ult (B x) then (A x - B x) + M else A x - B x)
      (14 * m + 15) := by
  intro M
  have h1 := synthesis_b2_word_sub_ult A B hA hB hT
  have h2 := synthesis_b2_word_add
    (s := s ∪ (wordWires (fun x => A x - B x) ∪ {fun x => (A x).ult (B x)}))
    (fun x => A x - B x) (fun _ => M)
    (Set.subset_union_left.trans Set.subset_union_right)
    ((wordWires_const_subset M hF hT).trans Set.subset_union_left)
    (Set.mem_union_left _ hF)
  have h12 := h1.comp h2
  let s₂ := s ∪ ((wordWires (fun x => A x - B x) ∪ {fun x => (A x).ult (B x)}) ∪
    wordWires (fun x => (A x - B x) + M))
  have h3 := synthesis_b2_word_mux (s := s₂) (fun x => (A x).ult (B x))
    (fun x => (A x - B x) + M) (fun x => A x - B x)
    (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    (Set.subset_union_right.trans Set.subset_union_right)
    ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right)
  exact (h12.trans h3).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Wires of the first half `BitString.fstBits` are available in `inputs (w + w)`. -/
private theorem wordWires_fstBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.fstBits uv)) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  refine hin ⟨Fin.castAdd w i, funext fun uv => ?_⟩
  simp only [BitString.getLsbD_equivBitVec, BitString.fstBits_apply]

/-- Wires of the second half `BitString.sndBits` are available in `inputs (w + w)`. -/
private theorem wordWires_sndBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.sndBits uv)) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  refine hin ⟨Fin.natAdd w i, funext fun uv => ?_⟩
  simp only [BitString.getLsbD_equivBitVec, BitString.sndBits_apply]

/-- Zero-extending a word with `w.toNat < 2 ^ m` gives `canonicalFermatWord m (w.toNat)`. -/
private theorem canonicalFermatWord_of_lt {k m : ℕ} (w : BitVec k) (hlt : w.toNat < 2 ^ m) :
    canonicalFermatWord m (w.toNat : ZMod (2 ^ m + 1)) = w.setWidth (m + 1) := by
  have hpow1 : 2 ^ m < 2 ^ (m + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, BitVec.toNat_setWidth, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ m + 1),
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ (m + 1))]

/-- Canonical `(m + 1)`-bit Fermat subtraction in `14 * m + 15` `B₂` gates. -/
private theorem synthesis_b2_fermatSub {n m : ℕ} {s : Set (BooleanFunction n)}
    (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x - v x)) (14 * m + 15) := by
  refine (synthesis_b2_fermatSub_words (fun x => canonicalFermatWord m (u x))
    (fun x => canonicalFermatWord m (v x)) hu hv hF hT).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  exact congrArg (fun w => w.getLsbD i.val) (canonicalFermatWord_sub_eq m (u x) (v x)).symm

/-- `2 ^ m = -1` in `ZMod (2 ^ m + 1)`. -/
private theorem two_pow_eq_neg_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ m) = -1 := by
  have h : ((2 ^ m + 1 : ℕ) : ZMod (2 ^ m + 1)) = 0 := ZMod.natCast_self (2 ^ m + 1)
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

/-- `2 ^ (2 * m) = 1` in `ZMod (2 ^ m + 1)`. -/
private theorem two_pow_two_mul_eq_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ (2 * m)) = 1 := by
  rw [mul_comm, pow_mul, two_pow_eq_neg_one_zmod, neg_one_sq]

/-- Zero-multiplier power-of-2 twiddle identity in `ZMod (2 ^ m + 1)` (`m ≥ 1`, `0 < r < m`):
splitting `u = L + 2 ^ (m - r) * H'` gives `u * 2 ^ r = (L * 2 ^ r) - H'` with both terms
pure wire shifts of `canonicalFermatWord m u` strictly below `2 ^ m`. -/
private theorem fermat_mul_two_pow_eq_sub {m r : ℕ} (hr : 0 < r) (hrm : r < m)
    (u : ZMod (2 ^ m + 1)) :
    let U := canonicalFermatWord m u
    let Lshift : BitVec (m + 1) := ((U.setWidth (m - r)).setWidth (m + 1)) <<< r
    let Hpart : BitVec (m + 1) := U >>> (m - r)
    u * (2 : ZMod (2 ^ m + 1)) ^ r =
      (Lshift.toNat : ZMod (2 ^ m + 1)) - (Hpart.toNat : ZMod (2 ^ m + 1)) ∧
    Lshift.toNat ≤ 2 ^ m ∧ Hpart.toNat ≤ 2 ^ m := by
  intro U Lshift Hpart
  have hU : U.toNat = u.val := toNat_canonicalFermatWord m u
  have hu : u.val ≤ 2 ^ m := Nat.lt_succ_iff.mp u.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hpow_mr : 2 ^ (m - r) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLval : Lshift.toNat = (u.val % 2 ^ (m - r)) * 2 ^ r := by
    have hlt1 : u.val % 2 ^ (m - r) < 2 ^ (m - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmul_lt : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ m := by
      have h1 : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ (m - r) * 2 ^ r :=
        Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos r)
      rwa [← pow_add, Nat.sub_add_cancel hrm.le] at h1
    simp only [Lshift, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hU, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : u.val % 2 ^ (m - r) < 2 ^ (m + 1)),
      Nat.mod_eq_of_lt (by omega : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ (m + 1))]
  have hHval : Hpart.toNat = u.val / 2 ^ (m - r) := by
    simp only [Hpart, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hU]
  have hHle : u.val / 2 ^ (m - r) ≤ 2 ^ r := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
    have hmul : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hrm.le]
    rw [hmul]
    omega
  have hLle : Lshift.toNat ≤ 2 ^ m := by
    rw [hLval]
    have hlt1 : u.val % 2 ^ (m - r) < 2 ^ (m - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h1 : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ (m - r) * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos r)
    rw [← pow_add, Nat.sub_add_cancel hrm.le] at h1
    omega
  have hHle2 : Hpart.toNat ≤ 2 ^ m := by
    rw [hHval]
    exact hHle.trans (Nat.pow_le_pow_right (by norm_num) hrm.le)
  refine ⟨?_, hLle, hHle2⟩
  rw [hLval, hHval]
  have hsplit : u.val = u.val % 2 ^ (m - r) + 2 ^ (m - r) * (u.val / 2 ^ (m - r)) :=
    (Nat.mod_add_div u.val (2 ^ (m - r))).symm
  have hcast : u = ((u.val % 2 ^ (m - r) : ℕ) : ZMod (2 ^ m + 1)) +
      (2 : ZMod (2 ^ m + 1)) ^ (m - r) * ((u.val / 2 ^ (m - r) : ℕ) : ZMod (2 ^ m + 1)) := by
    have := congrArg (Nat.cast (R := ZMod (2 ^ m + 1))) hsplit
    simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] using this
  conv_lhs => rw [hcast]
  rw [add_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hrm.le,
    two_pow_eq_neg_one_zmod]
  push_cast
  ring

/-- Zero-multiplier power-of-2 twiddle scaling `(u * 2 ^ t) mod (2 ^ m + 1)` for `m ≥ 1` in at most
`14 * m + 15` `B₂` gates (pure wire shifts + at most one Fermat subtraction or negation). -/
private theorem synthesis_b2_fermatMulPow2 {n m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    {s : Set (BooleanFunction n)} (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x * (2 : ZMod (2 ^ m + 1)) ^ t))
      (14 * m + 15) := by
  let t' := t % (2 * m)
  have hper : (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ t' := by
    rw [← Nat.mod_add_div t (2 * m), pow_add, pow_mul, two_pow_two_mul_eq_one_zmod, one_pow,
      mul_one]
  simp_rw [hper]
  have ht' : t' < 2 * m := Nat.mod_lt t (by omega)
  let q := t' / m
  let r := t' % m
  have hqr : t' = q * m + r := by
    rw [mul_comm]; exact (Nat.div_add_mod t' m).symm
  have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht'
  have hq : q = 0 ∨ q = 1 := match q, hq_lt with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr rfl
  have hrm : r < m := Nat.mod_lt t' (by omega)
  by_cases hr0 : r = 0
  · rcases hq with hq0 | hq1
    · have ht0 : t' = 0 := by rw [hq0, zero_mul, hr0] at hqr; exact hqr
      simp only [ht0, pow_zero, mul_one]
      exact (Synthesis.of_subset hu).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    · have htm : t' = m := by rw [hq1, one_mul, hr0, add_zero] at hqr; exact hqr
      simp only [htm, two_pow_eq_neg_one_zmod, mul_neg_one]
      exact (synthesis_b2_fermatNeg u hu hF hT).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    let Lshift : BitString n → BitVec (m + 1) := fun x =>
      ((canonicalFermatWord m (u x)).setWidth (m - r)).setWidth (m + 1) <<< r
    let Hpart : BitString n → BitVec (m + 1) := fun x =>
      canonicalFermatWord m (u x) >>> (m - r)
    let Lz : BitString n → ZMod (2 ^ m + 1) := fun x => ((Lshift x).toNat : ZMod (2 ^ m + 1))
    let Hz : BitString n → ZMod (2 ^ m + 1) := fun x => ((Hpart x).toNat : ZMod (2 ^ m + 1))
    have hLcanon : ∀ x, canonicalFermatWord m (Lz x) = Lshift x := fun x => by
      have hle := (fermat_mul_two_pow_eq_sub hrpos hrm (u x)).2.1
      apply BitVec.eq_of_toNat_eq
      rw [toNat_canonicalFermatWord]
      simp only [Lz, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
    have hHcanon : ∀ x, canonicalFermatWord m (Hz x) = Hpart x := fun x => by
      have hle := (fermat_mul_two_pow_eq_sub hrpos hrm (u x)).2.2
      apply BitVec.eq_of_toNat_eq
      rw [toNat_canonicalFermatWord]
      simp only [Hz, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
    have hLw : wordWires (fun x => canonicalFermatWord m (Lz x)) ⊆ s := by
      simp_rw [hLcanon]
      exact wordWires_shiftLeft_subset
        (wordWires_setWidth_subset (wordWires_setWidth_subset hu hF) hF) hF
    have hHw : wordWires (fun x => canonicalFermatWord m (Hz x)) ⊆ s := by
      simp_rw [hHcanon]
      exact wordWires_ushiftRight_subset hu hF
    rcases hq with hq0 | hq1
    · have htr : t' = r := by rw [hq0, zero_mul, zero_add] at hqr; exact hqr
      have heq : (fun x => canonicalFermatWord m (u x * (2 : ZMod (2 ^ m + 1)) ^ t')) =
          fun x => canonicalFermatWord m (Lz x - Hz x) := by
        funext x; rw [htr, (fermat_mul_two_pow_eq_sub hrpos hrm (u x)).1]
      rw [heq]
      exact synthesis_b2_fermatSub Lz Hz hLw hHw hF hT
    · have htr : t' = m + r := by rw [hq1, one_mul] at hqr; exact hqr
      have heq : (fun x => canonicalFermatWord m (u x * (2 : ZMod (2 ^ m + 1)) ^ t')) =
          fun x => canonicalFermatWord m (Hz x - Lz x) := by
        funext x
        congr 1
        rw [htr, pow_add, two_pow_eq_neg_one_zmod, mul_comm (-1), ← mul_assoc, mul_neg_one,
          (fermat_mul_two_pow_eq_sub hrpos hrm (u x)).1, neg_sub]
      rw [heq]
      exact synthesis_b2_fermatSub Hz Lz hHw hLw hF hT

/-- Explicit `B₂` circuit computing `fermatAddBits m` on canonical `[0, 2 ^ m]` inputs in at most
`13 * m + 21` gates. -/
theorem exists_b2Circuit_fermatAdd_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatAddBits m) ∧
      c.size ≤ 13 * m + 21 := by
  let U : BitString ((m + 1) + (m + 1)) → BitVec (m + 1) :=
    fun uv => BitString.equivBitVec (BitString.fstBits uv)
  let V : BitString ((m + 1) + (m + 1)) → BitVec (m + 1) :=
    fun uv => BitString.equivBitVec (BitString.sndBits uv)
  let S : BitString ((m + 1) + (m + 1)) → BitVec (m + 2) :=
    fun uv => (U uv).setWidth (m + 2) + (V uv).setWidth (m + 2)
  let M : BitVec (m + 2) := BitVec.ofNat (m + 2) (2 ^ m + 1)
  have hFT : Synthesis B2Interp (inputs ((m + 1) + (m + 1)))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let s0 := inputs ((m + 1) + (m + 1)) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have h1 := synthesis_b2_word_add_ext U V
    (wordWires_fstBits_subset (m + 1) Set.subset_union_left)
    (wordWires_sndBits_subset (m + 1) Set.subset_union_left) hF0
  have h2 := synthesis_b2_word_sub_const_ult (s := s0 ∪ wordWires S) S M
    Set.subset_union_right (Set.mem_union_left _ hF0) (Set.mem_union_left _ hT0)
  have h12 := h1.comp h2
  let s2 := s0 ∪ (wordWires S ∪ (wordWires (fun uv => S uv - M) ∪ {fun uv => (S uv).ult M}))
  have h3 := synthesis_b2_word_mux (s := s2) (fun uv => (S uv).ult M)
    (fun uv => (S uv).setWidth (m + 1)) (fun uv => (S uv - M).setWidth (m + 1))
    (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
    (wordWires_setWidth_subset (Set.subset_union_left.trans Set.subset_union_right)
      (Set.mem_union_left _ hF0))
    (wordWires_setWidth_subset
      ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
      (Set.mem_union_left _ hF0))
  obtain ⟨c, hc, hsz⟩ := ((hFT.trans (h12.trans h3)).mono Set.Subset.rfl Set.Subset.rfl
    (by omega : 2 + (5 * (m + 1) + (5 * (m + 2) + 1) + 3 * (m + 1)) ≤ 13 * m + 21))
    |>.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro uv huv
  rw [hc uv]
  have hUc := (canonicalFermatWord_fermatWordMod huv.1).symm
  have hVc := (canonicalFermatWord_fermatWordMod huv.2).symm
  funext i
  change (if (S uv).ult M then (S uv).setWidth (m + 1) else (S uv - M).setWidth (m + 1)).getLsbD
    i.val = fermatAddBits m uv i
  have hS_eq : S uv =
      (canonicalFermatWord m (fermatWordMod m (BitString.fstBits uv))).setWidth (m + 2) +
      (canonicalFermatWord m (fermatWordMod m (BitString.sndBits uv))).setWidth (m + 2) := by
    simp only [S, U, V, hUc, hVc]
  rw [hS_eq, ← canonicalFermatWord_add_eq m, getLsbD_canonicalFermatWord]
  unfold fermatAddBits fermatWordMod
  congr 1
  rw [ZMod.natCast_mod, Nat.cast_add]

/-- Explicit `B₂` circuit computing `fermatSubBits m` on canonical `[0, 2 ^ m]` inputs in at most
`14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatSub_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatSubBits m) ∧
      c.size ≤ 14 * m + 17 := by
  let U : BitString ((m + 1) + (m + 1)) → BitVec (m + 1) :=
    fun uv => BitString.equivBitVec (BitString.fstBits uv)
  let V : BitString ((m + 1) + (m + 1)) → BitVec (m + 1) :=
    fun uv => BitString.equivBitVec (BitString.sndBits uv)
  have hFT : Synthesis B2Interp (inputs ((m + 1) + (m + 1)))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let s0 := inputs ((m + 1) + (m + 1)) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hsub := synthesis_b2_fermatSub_words U V
    (wordWires_fstBits_subset (m + 1) Set.subset_union_left)
    (wordWires_sndBits_subset (m + 1) Set.subset_union_left) hF0 hT0
  obtain ⟨c, hc, hsz⟩ := ((hFT.trans hsub).mono Set.Subset.rfl Set.Subset.rfl
    (by omega : 2 + (14 * m + 15) ≤ 14 * m + 17)) |>.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro uv huv
  rw [hc uv]
  have hUc := (canonicalFermatWord_fermatWordMod huv.1).symm
  have hVc := (canonicalFermatWord_fermatWordMod huv.2).symm
  funext i
  change (if (U uv).ult (V uv) then (U uv - V uv) + BitVec.ofNat (m + 1) (2 ^ m + 1)
    else U uv - V uv).getLsbD i.val = fermatSubBits m uv i
  rw [show U uv = canonicalFermatWord m (fermatWordMod m (BitString.fstBits uv)) from hUc,
    show V uv = canonicalFermatWord m (fermatWordMod m (BitString.sndBits uv)) from hVc,
    ← canonicalFermatWord_sub_eq, getLsbD_canonicalFermatWord]
  rfl

/-- Helper for `exists_b2Circuit_fermatMulPow2_on_canonical` when `t % (2 * m)` has nonzero
remainder `r = (t % (2 * m)) % m` (`0 < r < m`). -/
private theorem exists_b2Circuit_fermatMulPow2_nonzero_rem {m t : ℕ} (hm : 1 ≤ m)
    (hr0 : (t % (2 * m)) % m ≠ 0) :
    ∃ c : Circuit (fullSignature 2 Bool) (m + 1) (m + 1),
      c.ComputesOn B2Interp
        {u | (BitString.equivFin (m + 1) u).val ≤ 2 ^ m}
        (fermatMulPow2Bits m t) ∧
      c.size ≤ 14 * m + 17 := by
  let U : BitString (m + 1) → BitVec (m + 1) := fun u => BitString.equivBitVec u
  have hFT : Synthesis B2Interp (inputs (m + 1)) ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let s0 := inputs (m + 1) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hU0 : wordWires U ⊆ s0 := by
    rintro _ ⟨i, rfl⟩
    refine Set.mem_union_left _ ⟨i, funext fun u => ?_⟩
    simp only [U, BitString.getLsbD_equivBitVec]
  let t' := t % (2 * m)
  have hper : (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ t' := by
    rw [← Nat.mod_add_div t (2 * m), pow_add, pow_mul, two_pow_two_mul_eq_one_zmod, one_pow,
      mul_one]
  let q := t' / m
  let r := t' % m
  have hqr : t' = q * m + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod t' m).symm
  have hq : q = 0 ∨ q = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul
      (by have := Nat.mod_lt t (by omega : 0 < 2 * m); omega : t' < m * 2)))
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hrm : r < m := Nat.mod_lt t' (by omega)
  let Lshift : BitString (m + 1) → BitVec (m + 1) :=
    fun u => ((U u).setWidth (m - r)).setWidth (m + 1) <<< r
  let Hpart : BitString (m + 1) → BitVec (m + 1) := fun u => U u >>> (m - r)
  let A : BitString (m + 1) → BitVec (m + 1) := if q = 0 then Lshift else Hpart
  let B : BitString (m + 1) → BitVec (m + 1) := if q = 0 then Hpart else Lshift
  have hL0 : wordWires Lshift ⊆ s0 :=
    wordWires_shiftLeft_subset (wordWires_setWidth_subset (wordWires_setWidth_subset hU0 hF0) hF0)
      hF0
  have hH0 : wordWires Hpart ⊆ s0 := wordWires_ushiftRight_subset hU0 hF0
  have hA0 : wordWires A ⊆ s0 := by
    dsimp only [A]
    split_ifs <;> assumption
  have hB0 : wordWires B ⊆ s0 := by
    dsimp only [B]
    split_ifs <;> assumption
  obtain ⟨c, hc, hsz⟩ := ((hFT.trans (synthesis_b2_fermatSub_words A B hA0 hB0 hF0 hT0)).mono
    Set.Subset.rfl Set.Subset.rfl (by omega : 2 + (14 * m + 15) ≤ 14 * m + 17))
    |>.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro u hu
  rw [hc u]
  have hUc : U u = canonicalFermatWord m (fermatWordMod m u) :=
    (canonicalFermatWord_fermatWordMod hu).symm
  have hspec := fermat_mul_two_pow_eq_sub hrpos hrm (fermatWordMod m u)
  have hLcanon : Lshift u = canonicalFermatWord m (((Lshift u).toNat : ZMod (2 ^ m + 1))) := by
    have hle : (Lshift u).toNat ≤ 2 ^ m := by simpa only [Lshift, hUc] using hspec.2.1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_canonicalFermatWord, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hHcanon : Hpart u = canonicalFermatWord m (((Hpart u).toNat : ZMod (2 ^ m + 1))) := by
    have hle : (Hpart u).toNat ≤ 2 ^ m := by simpa only [Hpart, hUc] using hspec.2.2
    apply BitVec.eq_of_toNat_eq
    rw [toNat_canonicalFermatWord, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  funext i
  change (if (A u).ult (B u) then (A u - B u) + BitVec.ofNat (m + 1) (2 ^ m + 1)
    else A u - B u).getLsbD i.val = fermatMulPow2Bits m t u i
  have h1' := hspec.1
  simp only [← hUc] at h1'
  rcases hq with hq0 | hq1
  · have htr : t' = r := by
      rw [hq0, zero_mul, zero_add] at hqr
      exact hqr
    simp only [A, B, hq0, ↓reduceIte]
    rw [hLcanon, hHcanon, ← canonicalFermatWord_sub_eq, getLsbD_canonicalFermatWord]
    unfold fermatMulPow2Bits
    rw [hper, htr]
    exact congrArg (fun z => canonicalFermatBits m z i) h1'.symm
  · have htr : t' = m + r := by
      rw [hq1, one_mul] at hqr
      exact hqr
    have hqne : q ≠ 0 := by omega
    simp only [A, B, hqne, ↓reduceIte]
    rw [hLcanon, hHcanon, ← canonicalFermatWord_sub_eq, getLsbD_canonicalFermatWord]
    unfold fermatMulPow2Bits
    refine congrArg (fun z => canonicalFermatBits m z i) ?_
    rw [hper, htr,
      show (2 : ZMod (2 ^ m + 1)) ^ (m + r) =
        (2 : ZMod (2 ^ m + 1)) ^ m * (2 : ZMod (2 ^ m + 1)) ^ r from pow_add _ m r,
      two_pow_eq_neg_one_zmod]
    calc ((Hpart u).toNat : ZMod (2 ^ m + 1)) - ((Lshift u).toNat : ZMod (2 ^ m + 1))
        = -(((Lshift u).toNat : ZMod (2 ^ m + 1)) - ((Hpart u).toNat : ZMod (2 ^ m + 1))) := by
          ring
      _ = -(fermatWordMod m u * (2 : ZMod (2 ^ m + 1)) ^ r) := by rw [← h1']
      _ = fermatWordMod m u * (-1 * (2 : ZMod (2 ^ m + 1)) ^ r) := by ring

/-- Explicit `B₂` circuit computing `fermatMulPow2Bits m s` on canonical `[0, 2 ^ m]` inputs
(`m ≥ 1`) in at most `14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatMulPow2_on_canonical {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (m + 1) (m + 1),
      c.ComputesOn B2Interp
        {u | (BitString.equivFin (m + 1) u).val ≤ 2 ^ m}
        (fermatMulPow2Bits m t) ∧
      c.size ≤ 14 * m + 17 := by
  by_cases hr0 : (t % (2 * m)) % m = 0
  · let U : BitString (m + 1) → BitVec (m + 1) := fun u => BitString.equivBitVec u
    have hFT : Synthesis B2Interp (inputs (m + 1)) ({fun _ => false} ∪ {fun _ => true}) 2 :=
      (Synthesis.full_const false).union (Synthesis.full_const true)
    let s0 := inputs (m + 1) ∪ ({fun _ => false} ∪ {fun _ => true})
    have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
    have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
    have hU0 : wordWires U ⊆ s0 := by
      rintro _ ⟨i, rfl⟩
      refine Set.mem_union_left _ ⟨i, funext fun u => ?_⟩
      simp only [U, BitString.getLsbD_equivBitVec]
    let t' := t % (2 * m)
    have hper : (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ t' := by
      rw [← Nat.mod_add_div t (2 * m), pow_add, pow_mul, two_pow_two_mul_eq_one_zmod, one_pow,
        mul_one]
    have hqr : t' = (t' / m) * m + t' % m := by
      rw [mul_comm]
      exact (Nat.div_add_mod t' m).symm
    have hq : t' / m = 0 ∨ t' / m = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul
        (by have := Nat.mod_lt t (by omega : 0 < 2 * m); omega : t' < m * 2)))
    rcases hq with hq0 | hq1
    · have ht0 : t' = 0 := by
        rw [hq0, zero_mul, hr0] at hqr
        exact hqr
      obtain ⟨c, hc, hsz⟩ :=
        (Synthesis.of_subset (I := B2Interp) (s := inputs (m + 1)) (t := wordWires U)
          (fun _ ⟨i, hi⟩ => by
            subst hi
            exact ⟨i, funext fun u => by simp [U, BitString.getLsbD_equivBitVec]⟩))
          |>.exists_circuit_outputs (m := m + 1)
      refine ⟨c, ?_, by omega⟩
      intro u hu
      rw [hc u]
      funext i
      change (U u).getLsbD i.val = fermatMulPow2Bits m t u i
      dsimp only [U]
      rw [(canonicalFermatWord_fermatWordMod hu).symm, getLsbD_canonicalFermatWord]
      unfold fermatMulPow2Bits fermatWordMod
      rw [hper, ht0, pow_zero, mul_one]
    · have htm : t' = m := by
        rw [hq1, one_mul, hr0, add_zero] at hqr
        exact hqr
      let M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
      have hsub := synthesis_b2_word_sub (fun _ => M) U (wordWires_const_subset M hF0 hT0) hU0 hT0
      have hzero := synthesis_b2_word_isZero (s := s0 ∪ wordWires fun u => M - U u) U
        (hU0.trans Set.subset_union_left) (Set.mem_union_left _ hT0)
      have hmask := synthesis_b2_word_mask
        (s := s0 ∪ (wordWires (fun u => M - U u) ∪ {fun u => decide (U u = 0)}))
        (fun u => decide (U u = 0)) true (fun u => M - U u)
        (Set.mem_union_right _ (Set.mem_union_right _ rfl))
        (Set.subset_union_left.trans Set.subset_union_right)
      obtain ⟨c, hc, hsz⟩ := ((hFT.trans ((hsub.comp hzero).trans hmask)).mono
        Set.Subset.rfl Set.Subset.rfl (by omega : 2 + (6 * (m + 1) + (m + 1) + (m + 1)) ≤
          14 * m + 17)) |>.exists_circuit_outputs (m := m + 1)
      refine ⟨c, ?_, hsz⟩
      intro u hu
      rw [hc u]
      funext i
      change (if !decide (U u = 0) then M - U u else 0).getLsbD i.val = fermatMulPow2Bits m t u i
      have hUc : U u = canonicalFermatWord m (fermatWordMod m u) :=
        (canonicalFermatWord_fermatWordMod hu).symm
      simp only [hUc]
      rw [← canonicalFermatWord_neg_eq, getLsbD_canonicalFermatWord]
      unfold fermatMulPow2Bits fermatWordMod
      rw [hper, htm, two_pow_eq_neg_one_zmod, mul_neg_one]
  · exact exists_b2Circuit_fermatMulPow2_nonzero_rem hm hr0

/-! ### 4. Radix-2 Cooley–Tukey DFT and negacyclic convolution in `ZMod (2 ^ m + 1)` -/

/-- The union of `wordWires` over a `Fin R`-indexed vector of canonical Fermat words. -/
private abbrev vecFermatWires {n m R : ℕ} (a : Fin R → BitString n → ZMod (2 ^ m + 1)) :
    Set (BooleanFunction n) :=
  ⋃ j : Fin R, wordWires fun x => canonicalFermatWord m (a j x)

/-- Single radix-2 Cooley–Tukey butterfly stage over `ZMod (2 ^ m + 1)` (`m ≥ 1`): given even and
odd half-DFT wire vectors `E, O`, synthesizes all `2 ^ k` butterfly pairs
`(E j + O j * 2 ^ (e * j), E j - O j * 2 ^ (e * j))` in `2 ^ k * (50 * (m + 1))` `B₂` gates. -/
private theorem synthesis_b2_fermatButterfly {n m k e : ℕ} (hm : 1 ≤ m)
    {s : Set (BooleanFunction n)}
    (E O : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (hE : vecFermatWires E ⊆ s) (hO : vecFermatWires O ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ j : Fin (2 ^ k),
        wordWires (fun x =>
          canonicalFermatWord m (E j x + O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))) ∪
        wordWires (fun x =>
          canonicalFermatWord m (E j x - O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))))
      (2 ^ k * (50 * (m + 1))) := by
  have hfam := Synthesis.iUnion (I := B2Interp) (s := s)
    (fun j : Fin (2 ^ k) =>
      wordWires (fun x =>
        canonicalFermatWord m (E j x + O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))) ∪
      wordWires (fun x =>
        canonicalFermatWord m (E j x - O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))))
    (fun _ => 50 * (m + 1)) fun j => by
      let Tw : BitString n → ZMod (2 ^ m + 1) :=
        fun x => O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val)
      have hEj : wordWires (fun x => canonicalFermatWord m (E j x)) ⊆ s :=
        (Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (E i x)) j).trans hE
      have hOj : wordWires (fun x => canonicalFermatWord m (O j x)) ⊆ s :=
        (Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (O i x)) j).trans hO
      have hTw := synthesis_b2_fermatMulPow2 hm (e * j.val) (O j) hOj hF hT
      have hAdd := synthesis_b2_fermatAdd
        (s := s ∪ wordWires fun x => canonicalFermatWord m (Tw x))
        (E j) Tw (hEj.trans Set.subset_union_left) Set.subset_union_right
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
      have hSub := synthesis_b2_fermatSub
        (s := s ∪ wordWires fun x => canonicalFermatWord m (Tw x))
        (E j) Tw (hEj.trans Set.subset_union_left) Set.subset_union_right
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
      exact (hTw.trans (hAdd.union hSub)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hfam

/-- Radix-2 Cooley–Tukey DFT synthesis over `ZMod (2 ^ m + 1)` (`m ≥ 1`) for length `2 ^ k`
with power-of-2 root `ω = 2 ^ e` satisfying `ω ^ (2 ^ (k - 1)) = -1` (when `k ≥ 1`).
Uses `≤ 25 * k * 2 ^ k * (m + 1)` `B₂` gates and zero integer multiplications. -/
private theorem synthesis_b2_fermatDFT {n m : ℕ} (hm : 1 ≤ m) :
    ∀ (k e : ℕ), (1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ (k - 1)) = -1) →
      ∀ {s : Set (BooleanFunction n)} (a : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1)),
      vecFermatWires a ⊆ s → (fun _ => false) ∈ s → (fun _ => true) ∈ s →
      Synthesis B2Interp s
        (vecFermatWires fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j)
        (25 * k * 2 ^ k * (m + 1))
  | 0, e, _, s, a, ha, _, _ => by
    refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    refine Set.Subset.trans ?_ ha
    intro f hf
    obtain ⟨j, ⟨i, rfl⟩⟩ := Set.mem_iUnion.mp hf
    refine Set.mem_iUnion.mpr ⟨j, ⟨i, funext fun x => ?_⟩⟩
    dsimp only
    exact congrArg (fun z => (canonicalFermatWord m z).getLsbD i.val)
      (congrFun (Cslib.dft_fin_one _ (fun l => a l x)) j).symm
  | k + 1, e, hω, s, a, ha, hF, hT => by
    have hω_half : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ k) = -1 := by
      simpa only [Nat.add_sub_cancel] using hω (Nat.succ_le_succ (Nat.zero_le k))
    have hω2 : 1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) ^ (2 ^ (k - 1)) = -1 := by
      intro hk
      rw [mul_comm 2 e, pow_mul, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
      exact hω_half
    let aEven : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun i x => a ⟨2 * i.val, by rw [pow_succ']; omega⟩ x
    let aOdd : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun i x => a ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ x
    have haEven : vecFermatWires aEven ⊆ s := Set.iUnion_subset fun i =>
      (Set.subset_iUnion (fun l => wordWires fun x => canonicalFermatWord m (a l x))
        ⟨2 * i.val, by rw [pow_succ']; omega⟩).trans ha
    have haOdd : vecFermatWires aOdd ⊆ s := Set.iUnion_subset fun i =>
      (Set.subset_iUnion (fun l => wordWires fun x => canonicalFermatWord m (a l x))
        ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩).trans ha
    let E : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) (fun i => aEven i x) j
    let O : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) (fun i => aOdd i x) j
    have hEO := (synthesis_b2_fermatDFT hm k (2 * e) hω2 aEven haEven hF hT).union
      (synthesis_b2_fermatDFT hm k (2 * e) hω2 aOdd haOdd hF hT)
    have hB := synthesis_b2_fermatButterfly (e := e) hm E O
      (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    refine (hEO.trans hB).mono Set.Subset.rfl ?_ ?_
    · intro f hf
      obtain ⟨j, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
      have hsq : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ 2 = (2 : ZMod (2 ^ m + 1)) ^ (2 * e) := by
        rw [← pow_mul, mul_comm]
      by_cases hj : j.val < 2 ^ k
      · refine Set.mem_iUnion.mpr ⟨⟨j.val, hj⟩, Set.mem_union_left _ ⟨bit, funext fun x => ?_⟩⟩
        dsimp only
        congr 1
        have hct := Cslib.dft_eq_add_of_lt (n := 2 ^ (k + 1)) (m := 2 ^ k) (by rw [pow_succ'])
          ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j hj
        rw [hsq] at hct
        rw [hct, ← pow_mul, mul_comm (O ⟨j.val, hj⟩ x)]
      · refine Set.mem_iUnion.mpr
          ⟨⟨j.val - 2 ^ k, by rw [pow_succ'] at j; omega⟩,
            Set.mem_union_right _ ⟨bit, funext fun x => ?_⟩⟩
        dsimp only
        congr 1
        have hct := Cslib.dft_eq_sub_of_le (n := 2 ^ (k + 1)) (m := 2 ^ k) (by rw [pow_succ'])
          hω_half (fun i => a i x) j (by omega)
        rw [hsq] at hct
        rw [hct, ← pow_mul, mul_comm (O ⟨j.val - 2 ^ k, by rw [pow_succ'] at j; omega⟩ x)]
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow]
      ring_nf
      omega

/-- Negacyclic convolution equals twisted cyclic convolution when `ψ ^ R = -1`. -/
private theorem negacyclicMul_eq_inv_twist_cyclicConv {R : ℕ} {A : Type*} [CommRing A]
    {ψ : A} (hψ : ψ ^ R = -1) (a b : Fin R → A) (r : Fin R) :
    ψ ^ r.val * Cslib.negacyclicMul a b r =
      Cslib.cyclicConv (fun i => a i * ψ ^ i.val) (fun j => b j * ψ ^ j.val) r := by
  rw [Cslib.negacyclicMul_comm, Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct,
    Cslib.cyclicConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply]
  split_ifs with hle
  · have hsub : (r - i : Fin R).val = r.val - i.val := by
      rw [Fin.val_sub]
      rw [show R - i.val + r.val = (r.val - i.val) + R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hfin : r - i = ⟨r.val - i.val, by omega⟩ := Fin.ext hsub
    rw [hfin]
    have hexp : ψ ^ i.val * ψ ^ (r.val - i.val) = ψ ^ r.val := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    calc ψ ^ r.val * (b ⟨r.val - i.val, by omega⟩ * a i)
        = (ψ ^ i.val * ψ ^ (r.val - i.val)) * (b ⟨r.val - i.val, by omega⟩ * a i) := by rw [hexp]
      _ = a i * ψ ^ i.val * (b ⟨r.val - i.val, by omega⟩ * ψ ^ (r.val - i.val)) := by ring
  · have hsub : (r - i : Fin R).val = R + r.val - i.val := by
      rw [Fin.val_sub]
      rw [show R - i.val + r.val = R + r.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
    have hfin : r - i = ⟨R + r.val - i.val, by omega⟩ := Fin.ext hsub
    rw [hfin]
    have hexp : ψ ^ i.val * ψ ^ (R + r.val - i.val) = -ψ ^ r.val := by
      rw [← pow_add, show i.val + (R + r.val - i.val) = R + r.val by omega, pow_add, hψ,
        neg_one_mul]
    calc ψ ^ r.val * (-b ⟨R + r.val - i.val, by omega⟩ * a i)
        = (-ψ ^ r.val) * (b ⟨R + r.val - i.val, by omega⟩ * a i) := by ring
      _ = (ψ ^ i.val * ψ ^ (R + r.val - i.val)) * (b ⟨R + r.val - i.val, by omega⟩ * a i) := by
          rw [hexp]
      _ = a i * ψ ^ i.val * (b ⟨R + r.val - i.val, by omega⟩ * ψ ^ (R + r.val - i.val)) := by ring

/-- Algebraic inversion identity for twisted length-`2 ^ k` negacyclic DFT over
`ZMod (2 ^ m + 1)` with `e * 2 ^ k = m`. -/
private theorem fermat_negacyclic_dft_inversion {m k e : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (a b : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (r : Fin (2 ^ k)) :
    let R := 2 ^ k
    haveI : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
    let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
    let a' : Fin R → ZMod (2 ^ m + 1) := fun i => a i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
    let b' : Fin R → ZMod (2 ^ m + 1) := fun i => b i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
    Cslib.dft ω (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) (-r) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) =
      Cslib.negacyclicMul a b r := by
  let R := 2 ^ k
  have : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
  let ψ : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ e
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  let a' : Fin R → ZMod (2 ^ m + 1) := fun i => a i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let b' : Fin R → ZMod (2 ^ m + 1) := fun i => b i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  have hψ : ψ ^ R = -1 := by
    simp only [ψ, R, ← pow_mul, he, two_pow_eq_neg_one_zmod]
  have hω_half : ω ^ (2 ^ (k - 1)) = -1 := by
    simp only [ω, ← pow_mul]
    rw [show 2 * e * 2 ^ (k - 1) = e * (2 * 2 ^ (k - 1)) by ring, ← pow_succ',
      Nat.sub_add_cancel hk, he, two_pow_eq_neg_one_zmod]
  have hω_princ : IsPrincipalRoot ω R := by
    have hR : R = 2 ^ ((k - 1) + 1) := by simp only [R, Nat.sub_add_cancel hk]
    rw [hR]
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hω_half
  have hC_eq : (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) =
      Cslib.dft ω (Cslib.cyclicConv a' b') := funext fun l =>
    (Cslib.dft_cyclicConv hω_princ.pow_eq_one a' b' l).symm
  have hD_neg : Cslib.dft ω (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) (-r) =
      (R : ZMod (2 ^ m + 1)) * Cslib.cyclicConv a' b' r := by
    rw [hC_eq]
    exact Cslib.dft_dft_neg hω_princ _ r
  have hconv : Cslib.cyclicConv a' b' r = ψ ^ r.val * Cslib.negacyclicMul a b r := by
    simpa only [a', b', ψ, ← pow_mul] using (negacyclicMul_eq_inv_twist_cyclicConv hψ a b r).symm
  have her : e * r.val < m := by
    have hepos : 0 < e := by
      by_contra h0
      have : e = 0 := by omega
      rw [this, zero_mul] at he
      omega
    calc e * r.val < e * R := Nat.mul_lt_mul_of_pos_left r.isLt hepos
      _ = m := he
  have hcancel : ((R : ZMod (2 ^ m + 1)) * ψ ^ r.val) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) = 1 := by
    have hRcast : (R : ZMod (2 ^ m + 1)) = (2 : ZMod (2 ^ m + 1)) ^ k := by
      simp only [R, Nat.cast_pow, Nat.cast_ofNat]
    rw [hRcast, show ψ ^ r.val = (2 : ZMod (2 ^ m + 1)) ^ (e * r.val) by
      simp only [ψ, ← pow_mul], ← pow_add, ← pow_add,
      show k + e * r.val + (4 * m - k - e * r.val) = 2 * (2 * m) by omega,
      pow_mul', two_pow_two_mul_eq_one_zmod, one_pow]
  dsimp only
  rw [hD_neg, hconv]
  calc (R : ZMod (2 ^ m + 1)) * (ψ ^ r.val * Cslib.negacyclicMul a b r) *
          (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)
      = ((R : ZMod (2 ^ m + 1)) * ψ ^ r.val *
          (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)) * Cslib.negacyclicMul a b r := by ring
    _ = Cslib.negacyclicMul a b r := by rw [hcancel, one_mul]

/-- Length-`2 ^ k` negacyclic convolution in `ZMod (2 ^ m + 1)` via radix-2 Cooley–Tukey DFT
with `e * 2 ^ k = m` (`k ≥ 1`, `m ≥ 1`), given a pointwise `ZMod (2 ^ m + 1)` multiplier of cost
`mulCost`. Costs at most `2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)` `B₂` gates. -/
private theorem synthesis_b2_fermatNegacyclicMul {n m k e mulCost : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (hMul : ∀ {s' : Set (BooleanFunction n)} (u v : BitString n → ZMod (2 ^ m + 1)),
      wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s' →
      wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s' →
      (fun _ => false) ∈ s' → (fun _ => true) ∈ s' →
      Synthesis B2Interp s' (wordWires fun x => canonicalFermatWord m (u x * v x)) mulCost)
    {s : Set (BooleanFunction n)}
    (a b : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (ha : vecFermatWires a ⊆ s) (hb : vecFermatWires b ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (vecFermatWires fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r)
      (2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)) := by
  let R := 2 ^ k
  have : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  have hω_half : ω ^ (2 ^ (k - 1)) = -1 := by
    simp only [ω, ← pow_mul]
    rw [show 2 * e * 2 ^ (k - 1) = e * (2 * 2 ^ (k - 1)) by ring, ← pow_succ',
      Nat.sub_add_cancel hk, he, two_pow_eq_neg_one_zmod]
  let a' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => a i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let b' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => b i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  have hTwistA : Synthesis B2Interp s (vecFermatWires a') (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s)
      (fun i : Fin R => wordWires fun x => canonicalFermatWord m (a' i x))
      (fun _ => 14 * m + 15) fun i =>
        synthesis_b2_fermatMulPow2 hm (e * i.val) (a i) ((Set.subset_iUnion _ i).trans ha) hF hT
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hTwistB : Synthesis B2Interp s (vecFermatWires b') (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s)
      (fun i : Fin R => wordWires fun x => canonicalFermatWord m (b' i x))
      (fun _ => 14 * m + 15) fun i =>
        synthesis_b2_fermatMulPow2 hm (e * i.val) (b i) ((Set.subset_iUnion _ i).trans hb) hF hT
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  let s1 := s ∪ (vecFermatWires a' ∪ vecFermatWires b')
  let A : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => a' i x) j
  let B : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => b' i x) j
  have hFwd := (hTwistA.union hTwistB).trans
    ((synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) a'
        (Set.subset_union_left.trans Set.subset_union_right)
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)).union
      (synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) b'
        (Set.subset_union_right.trans Set.subset_union_right)
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)))
  let s2 := s ∪ (vecFermatWires A ∪ vecFermatWires B)
  let C : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => A j x * B j x
  have hPt : Synthesis B2Interp s2 (vecFermatWires C) (R * mulCost) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s2)
      (fun j : Fin R => wordWires fun x => canonicalFermatWord m (C j x))
      (fun _ => mulCost) fun j =>
        hMul (A j) (B j)
          ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (A i x)) j).trans
            (Set.subset_union_left.trans Set.subset_union_right))
          ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (B i x)) j).trans
            (Set.subset_union_right.trans Set.subset_union_right))
          (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  let D : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun l => C l x) j
  have hInv : Synthesis B2Interp (s ∪ vecFermatWires C) (vecFermatWires D) (25 * k * R * (m + 1)) :=
    synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) C Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  let out : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun r x => D (-r) x * (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)
  have hUntw : Synthesis B2Interp (s ∪ vecFermatWires D) (vecFermatWires out)
      (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s ∪ vecFermatWires D)
      (fun r : Fin R => wordWires fun x => canonicalFermatWord m (out r x))
      (fun _ => 14 * m + 15) fun r =>
        synthesis_b2_fermatMulPow2 hm (4 * m - k - e * r.val) (D (-r))
          ((Set.subset_iUnion
              (fun i => wordWires fun x => canonicalFermatWord m (D i x)) (-r)).trans
            Set.subset_union_right)
          (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hout_eq : out = fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r :=
    funext fun r => funext fun x =>
      fermat_negacyclic_dft_inversion hm hk hkm he (fun i => a i x) (fun j => b j x) r
  rw [← hout_eq]
  refine (((hFwd.trans hPt).trans hInv).trans hUntw).mono Set.Subset.rfl Set.Subset.rfl ?_
  have h45 : 3 * (14 * m + 15) ≤ 45 * k * (m + 1) := by
    calc 3 * (14 * m + 15) ≤ 45 * (m + 1) := by omega
      _ = 45 * 1 * (m + 1) := by ring
      _ ≤ 45 * k * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 45 hk)
  have hmul_le : R * (3 * (14 * m + 15)) ≤ 45 * k * R * (m + 1) := by
    calc R * (3 * (14 * m + 15)) ≤ R * (45 * k * (m + 1)) := Nat.mul_le_mul_left R h45
      _ = 45 * k * R * (m + 1) := by ring
  have hsum_eq : R * (14 * m + 15) + R * (14 * m + 15) +
      (25 * k * R * (m + 1) + 25 * k * R * (m + 1)) + R * mulCost +
      25 * k * R * (m + 1) + R * (14 * m + 15) =
      R * mulCost + 75 * k * R * (m + 1) + R * (3 * (14 * m + 15)) := by ring
  dsimp only [R] at hmul_le hsum_eq ⊢
  linarith [hmul_le, hsum_eq]


/-! ### 5. Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution via Karatsuba -/

/-- Pack `R` words of width `w` at stride `s` (`w ≤ s`) into an `(R * s)`-bit word with zero
padding in bits `[w, s)` of each slot. -/
private def packWords {R w s : ℕ} (a : Fin R → BitVec w) : BitVec (R * s) :=
  BitString.equivBitVec fun i : Fin (R * s) =>
    if hs : s = 0 then false
    else if i.val % s < w then
      (a ⟨i.val / s, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hs)).mpr i.isLt⟩).getLsbD
        (i.val % s)
    else false

/-- `packWords` only rewires bits of `a` and the `false` constant (zero gates). -/
private theorem wordWires_packWords_subset {n R w s : ℕ} {avail : Set (BooleanFunction n)}
    (a : Fin R → BitString n → BitVec w)
    (ha : ∀ i : Fin R, wordWires (a i) ⊆ avail) (hF : (fun _ => false) ∈ avail) :
    wordWires (fun x => packWords (s := s) (fun i => a i x)) ⊆ avail := by
  rintro _ ⟨idx, rfl⟩
  dsimp only
  by_cases hs : s = 0
  · have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
        fun _ => false := by
      funext x
      simp only [packWords, BitString.getLsbD_equivBitVec, hs, ↓reduceDIte]
    rw [hfn]; exact hF
  · by_cases hrem : idx.val % s < w
    · let slot : Fin R :=
        ⟨idx.val / s, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hs)).mpr idx.isLt⟩
      let bit : Fin w := ⟨idx.val % s, hrem⟩
      have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
          fun x => (a slot x).getLsbD bit.val := by
        funext x
        simp only [packWords, BitString.getLsbD_equivBitVec, hs, hrem, ↓reduceDIte, ↓reduceIte,
          slot, bit]
      rw [hfn]
      exact ha slot ⟨bit, rfl⟩
    · have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
          fun _ => false := by
        funext x
        simp only [packWords, BitString.getLsbD_equivBitVec, hs, hrem, ↓reduceDIte, ↓reduceIte]
      rw [hfn]; exact hF

/-- Bit `j` of `a + 2 ^ k * b` when `a < 2 ^ k` splits cleanly at bit position `k`. -/
private theorem testBit_add_two_pow_mul {a b k : ℕ} (ha : a < 2 ^ k) (j : ℕ) :
    (a + 2 ^ k * b).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk.le]
    have hdiv : (a + 2 ^ k * b) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) * b :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
    rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, add_zero, Nat.mod_mod]
  · simp only [hjk, ↓reduceIte]
    have hkj : k ≤ j := by omega
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hkj]
    have hdiv : (a + 2 ^ k * b) / 2 ^ j = b / 2 ^ (j - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

/-- Natural-number value of `packWords`: `∑ i : Fin R, (a i).toNat * 2 ^ (i * s)` when `w ≤ s`. -/
private theorem toNat_packWords {R w s : ℕ} (hws : w ≤ s) (hs : 0 < s)
    (a : Fin R → BitVec w) :
    (packWords (s := s) a).toNat = ∑ i : Fin R, (a i).toNat * 2 ^ (i.val * s) := by
  have hsum_lt : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) →
      ∑ i : Fin m, f i * 2 ^ (i.val * s) < 2 ^ (m * s) := by
    intro m f hf
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s) < 2 ^ (m * s) :=
        ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : f (Fin.last m) ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (hf (Fin.last m))
      have h3 : (2 ^ s - 1) * 2 ^ (m * s) + 2 ^ (m * s) = 2 ^ ((m + 1) * s) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)),
          ← pow_add, show s + m * s = (m + 1) * s by ring]
      have h4 : f (Fin.last m) * 2 ^ (m * s) ≤ (2 ^ s - 1) * 2 ^ (m * s) :=
        Nat.mul_le_mul_right _ h2
      simp only [Fin.val_last]
      omega
  have htest : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) → ∀ j (hj : j < m * s),
      (∑ i : Fin m, f i * 2 ^ (i.val * s)).testBit j =
        (f ⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩).testBit (j % s) := by
    intro m f hf j hj
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hlow_lt : ∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s) < 2 ^ (m * s) :=
        hsum_lt m (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have hdiv_eq : (∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s) +
          f (Fin.last m) * 2 ^ (m * s)) =
          (∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s)) +
            2 ^ (m * s) * f (Fin.last m) := by ring
      simp only [Fin.val_last]
      rw [hdiv_eq, testBit_add_two_pow_mul hlow_lt]
      by_cases hjm : j < m * s
      · simp only [hjm, ↓reduceIte]
        have hfin : (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩ : Fin (m + 1)) =
            (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hjm⟩ : Fin m).castSucc := rfl
        rw [hfin]
        exact ih (fun i => f i.castSucc) (fun i => hf i.castSucc) hjm
      · simp only [hjm, ↓reduceIte]
        have hdiv : j / s = m := by
          have h1 : m ≤ j / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
          have h2 : j / s < m + 1 := (Nat.div_lt_iff_lt_mul hs).mpr hj
          omega
        have hrem : j - m * s = j % s := by
          have := (Nat.div_add_mod j s).symm
          rw [hdiv, mul_comm] at this
          omega
        have hfin : (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext hdiv
        rw [hrem, hfin]
  have hf_lt : ∀ i : Fin R, (a i).toNat < 2 ^ s := fun i =>
    lt_of_lt_of_le (a i).isLt (Nat.pow_le_pow_right (by norm_num) hws)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < R * s
  · rw [BitVec.testBit_toNat, packWords, BitString.getLsbD_equivBitVec _ ⟨j, hj⟩]
    have hsne : s ≠ 0 := hs.ne'
    simp only [hsne, ↓reduceDIte, htest R (fun i => (a i).toNat) hf_lt j hj]
    by_cases hrem : j % s < w
    · simp only [hrem, ↓reduceIte, BitVec.testBit_toNat]
    · simp only [hrem, ↓reduceIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (a _).isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (packWords (s := s) a).isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hsum_lt R (fun i => (a i).toNat) hf_lt)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Extracting slot `t` from a base-`2 ^ s` radix sum recovers coefficient `c t` when every
coefficient is strictly less than `2 ^ s`. -/
private theorem radix_extract_slot {M s : ℕ} (c : Fin M → ℕ) (hc : ∀ i, c i < 2 ^ s) (t : Fin M) :
    ((∑ i : Fin M, c i * 2 ^ (i.val * s)) / 2 ^ (t.val * s)) % 2 ^ s = c t := by
  have hsum_lt : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) →
      ∑ i : Fin m, f i * 2 ^ (i.val * s) < 2 ^ (m * s) := by
    intro m f hf
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : f (Fin.last m) ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (hf (Fin.last m))
      have h3 : (2 ^ s - 1) * 2 ^ (m * s) + 2 ^ (m * s) = 2 ^ ((m + 1) * s) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)),
          ← pow_add, show s + m * s = (m + 1) * s by ring]
      have h4 : f (Fin.last m) * 2 ^ (m * s) ≤ (2 ^ s - 1) * 2 ^ (m * s) :=
        Nat.mul_le_mul_right _ h2
      simp only [Fin.val_last]
      calc ∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s) + f (Fin.last m) * 2 ^ (m * s)
          < 2 ^ (m * s) + (2 ^ s - 1) * 2 ^ (m * s) := Nat.add_lt_add_of_lt_of_le h1 h4
        _ = (2 ^ s - 1) * 2 ^ (m * s) + 2 ^ (m * s) := Nat.add_comm _ _
        _ = 2 ^ ((m + 1) * s) := h3
  have hlow_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val),
      c i * 2 ^ (i.val * s) < 2 ^ (t.val * s) := by
    let g : Fin t.val → ℕ := fun i => c ⟨i.val, lt_trans i.isLt t.isLt⟩
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s) =
        ∑ i : Fin t.val, g i * 2 ^ (i.val * s) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ =>
          ⟨⟨j.val, lt_trans j.isLt t.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact hsum_lt t.val g (fun i => hc _)
  have hhi_dvd : 2 ^ ((t.val + 1) * s) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => t.val < i.val), c i * 2 ^ (i.val * s) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hti : t.val < i.val := (Finset.mem_filter.mp hi).2
    have hle : (t.val + 1) * s ≤ i.val * s := Nat.mul_le_mul_right s hti
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle) _
  obtain ⟨Q, hQ⟩ := hhi_dvd
  have hpart : ∑ i : Fin M, c i * 2 ^ (i.val * s) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s)) +
      c t * 2 ^ (t.val * s) + 2 ^ ((t.val + 1) * s) * Q := by
    rw [← hQ]
    have h1 : (Finset.univ : Finset (Fin M)) =
        Finset.univ.filter (fun i : Fin M => i.val < t.val) ∪
        ({t} ∪ Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy i.val t.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin M => i.val < t.val))
        ({t} ∪ Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have := (Finset.mem_filter.mp hi1).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hi2
      rcases hi2 with rfl | ⟨_, h⟩ <;> omega
    have hd2 : Disjoint ({t} : Finset (Fin M))
        (Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
  rw [hpart]
  have hpow_split : 2 ^ ((t.val + 1) * s) = 2 ^ (t.val * s) * 2 ^ s := by
    rw [← pow_add, show t.val * s + s = (t.val + 1) * s by ring]
  rw [hpow_split, show (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val),
      c i * 2 ^ (i.val * s)) + c t * 2 ^ (t.val * s) + 2 ^ (t.val * s) * 2 ^ s * Q =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s)) +
      2 ^ (t.val * s) * (c t + 2 ^ s * Q) by ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc t)]

/-- Slot extraction from the Kronecker-packed product of two `R = 2 ^ k`-vectors of
`(k + 2)`-bit words at stride `3 * k + 4`: slot `t` holds the linear convolution coefficient
modulo `2 ^ (k + 2)`. -/
private theorem kronecker_linear_conv_slot {k : ℕ}
    (aLow bLow : Fin (2 ^ k) → BitVec (k + 2)) (t : Fin (2 * 2 ^ k)) :
    let R := 2 ^ k
    let d := k + 2
    let stride := 3 * k + 4
    let packWidth := R * stride
    let A : BitVec packWidth := packWords (s := stride) aLow
    let B : BitVec packWidth := packWords (s := stride) bLow
    let P : BitVec (packWidth + packWidth) :=
      A.setWidth (packWidth + packWidth) * B.setWidth (packWidth + packWidth)
    ((P >>> (t.val * stride)).setWidth d).toNat =
      (∑ i : Fin R, ∑ j : Fin R,
        if i.val + j.val = t.val then (aLow i).toNat * (bLow j).toNat else 0) % 2 ^ d := by
  intro R d stride packWidth A B P
  have hds : d ≤ stride := by omega
  have hsp : 0 < stride := by omega
  let coeff : Fin (2 * R) → ℕ := fun t' =>
    ∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = t'.val then (aLow i).toNat * (bLow j).toNat else 0
  have hcoeff_lt : ∀ t' : Fin (2 * R), coeff t' < 2 ^ stride := fun t' => by
    have hterm : ∀ i : Fin R, (∑ j : Fin R, if i.val + j.val = t'.val then
        (aLow i).toNat * (bLow j).toNat else 0) < 2 ^ (2 * d) := fun i => by
      by_cases hj : i.val ≤ t'.val ∧ t'.val - i.val < R
      · let j0 : Fin R := ⟨t'.val - i.val, hj.2⟩
        have hsingle : (∑ j : Fin R, if i.val + j.val = t'.val then
            (aLow i).toNat * (bLow j).toNat else 0) = (aLow i).toNat * (bLow j0).toNat := by
          rw [Finset.sum_eq_single j0]
          · simp only [j0, show i.val + (t'.val - i.val) = t'.val by omega, ↓reduceIte]
          · intro j _ hne
            have : i.val + j.val ≠ t'.val := fun heq => hne (Fin.ext (by dsimp only [j0]; omega))
            simp only [this, ↓reduceIte]
          · intro h
            exact absurd (Finset.mem_univ j0) h
        rw [hsingle, show 2 * d = d + d by omega, pow_add]
        exact Nat.mul_lt_mul'' (aLow i).isLt (bLow j0).isLt
      · have hzero : (∑ j : Fin R, if i.val + j.val = t'.val then
            (aLow i).toNat * (bLow j).toNat else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have : i.val + j.val ≠ t'.val := fun heq => hj ⟨by omega, by omega⟩
            simp only [this, ↓reduceIte]
        rw [hzero]
        exact Nat.two_pow_pos _
    have hsum : coeff t' < R * 2 ^ (2 * d) := by
      calc coeff t' < ∑ _i : Fin R, 2 ^ (2 * d) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.two_pow_pos k⟩⟩)
              (fun i _ => hterm i)
        _ = R * 2 ^ (2 * d) := by simp
    have hpow : R * 2 ^ (2 * d) = 2 ^ stride := by
      simp only [R, d, stride, ← pow_add]
      congr 1
      omega
    omega
  have hP_val : P.toNat = ∑ t' : Fin (2 * R), coeff t' * 2 ^ (t'.val * stride) := by
    have hAB_lt : A.toNat * B.toNat < 2 ^ (packWidth + packWidth) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' A.isLt B.isLt
    have hpw_le : 2 ^ packWidth ≤ 2 ^ (packWidth + packWidth) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul_nat : P.toNat = A.toNat * B.toNat := by
      simp only [P, BitVec.toNat_mul, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le A.isLt hpw_le),
        Nat.mod_eq_of_lt (lt_of_lt_of_le B.isLt hpw_le), Nat.mod_eq_of_lt hAB_lt]
    rw [hmul_nat, toNat_packWords hds hsp, toNat_packWords hds hsp, Finset.sum_mul_sum]
    simp_rw [coeff, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
    · simp only [↓reduceIte, mul_assoc, mul_left_comm (2 ^ (i.val * stride)), ← pow_add, ← add_mul]
    · intro t' _ hne
      have : i.val + j.val ≠ t'.val := fun heq => hne (Fin.ext heq.symm)
      simp only [this, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hP_val]
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hds), radix_extract_slot coeff hcoeff_lt t]

/-- Subtracting the wraparound slot `r + R` from slot `r` in the Kronecker-packed product computes
`Cslib.negacyclicMul` modulo `2 ^ (k + 2)`. -/
private theorem kronecker_negacyclic_mod_pow_two {k b : ℕ}
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    let R := 2 ^ k
    let d := k + 2
    let stride := 3 * k + 4
    let packWidth := R * stride
    let A : BitVec packWidth := packWords (s := stride) fun i => (a i).setWidth d
    let B : BitVec packWidth := packWords (s := stride) fun j => (bvec j).setWidth d
    let P : BitVec (packWidth + packWidth) :=
      A.setWidth (packWidth + packWidth) * B.setWidth (packWidth + packWidth)
    let posChunk : BitVec d := (P >>> (r.val * stride)).setWidth d
    let negChunk : BitVec d :=
      if r.val + 1 < R then (P >>> ((r.val + R) * stride)).setWidth d else 0
    posChunk - negChunk =
      BitVec.ofNat d (((Cslib.negacyclicMul (R := ℤ)
        (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r : ℤ) :
          ZMod (2 ^ d))).val := by
  intro R d stride packWidth A B P posChunk negChunk
  let aLow : Fin R → BitVec d := fun i => (a i).setWidth d
  let bLow : Fin R → BitVec d := fun j => (bvec j).setWidth d
  have hpos_val : posChunk.toNat = (∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = r.val then (aLow i).toNat * (bLow j).toNat else 0) % 2 ^ d :=
    kronecker_linear_conv_slot aLow bLow ⟨r.val, by omega⟩
  have hneg_val : negChunk.toNat = (if r.val + 1 < R then ∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = r.val + R then (aLow i).toNat * (bLow j).toNat else 0 else 0) % 2 ^ d := by
    dsimp only [negChunk]
    split_ifs with hlt
    · exact kronecker_linear_conv_slot aLow bLow ⟨r.val + R, by omega⟩
    · simp
  apply BitVec.eq_of_toNat_eq
  have hcast_eq : (((posChunk - negChunk).toNat : ℕ) : ZMod (2 ^ d)) =
      ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ d)) := by
    have hsub_cast : (((posChunk - negChunk).toNat : ℕ) : ZMod (2 ^ d)) =
        (posChunk.toNat : ZMod (2 ^ d)) - (negChunk.toNat : ZMod (2 ^ d)) := by
      rw [BitVec.toNat_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub negChunk.isLt.le,
        ZMod.natCast_self, zero_sub]
      ring
    rw [hsub_cast, hpos_val, hneg_val, ZMod.natCast_mod, ZMod.natCast_mod]
    have hneg_sum : ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ d)) =
        (∑ i : Fin R, ∑ j : Fin R,
          if i.val + j.val = r.val then
            ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0) -
        (∑ i : Fin R, ∑ j : Fin R,
          if i.val + j.val = r.val + R then
            ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0) := by
      rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
      push_cast
      have hcast_a : ∀ i : Fin R, ((a i).toNat : ZMod (2 ^ d)) = ((aLow i).toNat : ZMod (2 ^ d)) :=
        fun i => by simp only [aLow, BitVec.toNat_setWidth, ZMod.natCast_mod]
      have hcast_b : ∀ j : Fin R,
          ((bvec j).toNat : ZMod (2 ^ d)) = ((bLow j).toNat : ZMod (2 ^ d)) :=
        fun j => by simp only [bLow, BitVec.toNat_setWidth, ZMod.natCast_mod]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j => if i.val + j.val = r.val then
            ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j => if i.val + j.val = r.val + R then
            ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr : r.val < R := r.isLt
      have hj : j.val < R := j.isLt
      simp only [Matrix.of_apply]
      split_ifs with hle
      · rw [Finset.sum_eq_single ⟨r.val - j.val, by omega⟩,
          Finset.sum_eq_zero fun i _ => by
            have := i.isLt
            simp only [show i.val + j.val ≠ r.val + R by omega, ↓reduceIte], sub_zero]
        · simp only [Nat.sub_add_cancel hle, ↓reduceIte, Int.cast_natCast, hcast_a, hcast_b]
        · intro i _ hne
          have hne' : i.val + j.val ≠ r.val := fun h =>
            hne (Fin.ext (show i.val = r.val - j.val by omega))
          simp only [hne', ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun i _ => by
            simp only [show i.val + j.val ≠ r.val by omega, ↓reduceIte],
          Finset.sum_eq_single ⟨R + r.val - j.val, by omega⟩, zero_sub]
        · simp only [show R + r.val - j.val + j.val = r.val + R by omega, ↓reduceIte,
            Int.cast_neg, Int.cast_natCast, neg_mul, hcast_a, hcast_b]
          rfl
        · intro i _ hne
          have hne' : i.val + j.val ≠ r.val + R := fun h =>
            hne (Fin.ext (show i.val = R + r.val - j.val by omega))
          simp only [hne', ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h
    rw [hneg_sum]
    congr 1
    · simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]
    · split_ifs with hlt
      · simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]
      · simp only [Nat.cast_zero]
        symm
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have := i.isLt
          have := j.isLt
          simp only [show i.val + j.val ≠ r.val + R by omega, ↓reduceIte]
  have h1 := congrArg ZMod.val hcast_eq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (posChunk - negChunk).isLt] at h1
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution of two `R = 2 ^ k` vectors of
`b`-bit words using one Karatsuba multiplication of width `R * (3 * k + 4)` plus `6 * R * (k + 2)`
gates for the wraparound subtractions. -/
private theorem synthesis_b2_modPow2NegacyclicMul {n k b : ℕ}
    {s : Set (BooleanFunction n)}
    (a bvec : Fin (2 ^ k) → BitString n → BitVec b)
    (ha : ∀ i, wordWires (a i) ⊆ s) (hb : ∀ i, wordWires (bvec i) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k), wordWires fun x =>
        BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
              (fun i => ((a i x).toNat : ℤ))
              (fun j => ((bvec j x).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2)))).val)
      (Karatsuba.gates (2 ^ k * (3 * k + 4)) + 1 + 6 * 2 ^ k * (k + 2)) := by
  let R := 2 ^ k
  let d := k + 2
  let stride := 3 * k + 4
  let packWidth := R * stride
  let aLow : Fin R → BitString n → BitVec d := fun i x => (a i x).setWidth d
  let bLow : Fin R → BitString n → BitVec d := fun i x => (bvec i x).setWidth d
  let A : BitString n → BitVec packWidth := fun x => packWords (s := stride) (fun i => aLow i x)
  let B : BitString n → BitVec packWidth := fun x => packWords (s := stride) (fun i => bLow i x)
  have hA : wordWires A ⊆ s :=
    wordWires_packWords_subset aLow (fun i => wordWires_setWidth_subset (ha i) hF) hF
  have hB : wordWires B ⊆ s :=
    wordWires_packWords_subset bLow (fun i => wordWires_setWidth_subset (hb i) hF) hF
  let P : BitString n → BitVec (packWidth + packWidth) :=
    fun x => (A x).setWidth (packWidth + packWidth) * (B x).setWidth (packWidth + packWidth)
  have hMul : Synthesis B2Interp s (wordWires P) (Karatsuba.gates packWidth + 1) :=
    synthesis_b2_word_mul_karatsuba A B hA hB
  let posChunk : Fin R → BitString n → BitVec d :=
    fun r x => (P x >>> (r.val * stride)).setWidth d
  let negChunk : Fin R → BitString n → BitVec d :=
    fun r x => if r.val + 1 < R then (P x >>> ((r.val + R) * stride)).setWidth d else 0
  let s1 := s ∪ wordWires P
  have hF1 : (fun _ => false) ∈ s1 := Set.mem_union_left _ hF
  have hT1 : (fun _ => true) ∈ s1 := Set.mem_union_left _ hT
  have hP1 : wordWires P ⊆ s1 := Set.subset_union_right
  have hSubAll : Synthesis B2Interp s1
      (⋃ r : Fin R, wordWires fun x => posChunk r x - negChunk r x) (6 * R * d) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s1)
      (fun r : Fin R => wordWires fun x => posChunk r x - negChunk r x)
      (fun _ => 6 * d) fun r => by
        have hpos : wordWires (posChunk r) ⊆ s1 :=
          wordWires_setWidth_subset (wordWires_ushiftRight_subset hP1 hF1) hF1
        have hneg : wordWires (negChunk r) ⊆ s1 := by
          dsimp only [negChunk]
          split_ifs
          · exact wordWires_setWidth_subset (wordWires_ushiftRight_subset hP1 hF1) hF1
          · exact wordWires_const_subset 0 hF1 hT1
        exact synthesis_b2_word_sub (posChunk r) (negChunk r) hpos hneg hT1
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring_nf
    omega
  refine (hMul.trans hSubAll).mono Set.Subset.rfl ?_ le_rfl
  intro f hf
  obtain ⟨r, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
  refine Set.mem_iUnion.mpr ⟨r, ⟨bit, funext fun x => ?_⟩⟩
  exact congrArg (fun w => w.getLsbD bit.val)
    (kronecker_negacyclic_mod_pow_two (fun i => a i x) (fun j => bvec j x) r)


/-! ### 6. Multiplier-free Garner CRT, recursive `fermatMulSSB2`, and `O(w log w log log w)` -/

/-- Divisibility and sign-bit characterization for multiplier-free Garner CRT with
`(2 ^ m + 1) % 2 ^ (k + 2) = 1`: `w = y + δ.toNat * (2 ^ m + 1)` satisfies
`4 * 2 ^ k * (2 ^ m + 1) ∣ (w - c)`, `w < 4 * 2 ^ k * (2 ^ m + 1)`, and
`δ.getLsbD (k + 1) = true ↔ 2 * 2 ^ k ≤ δ.toNat`. -/
private theorem garner_crt_dvd_prod {k m : ℕ} {c : ℤ}
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1) :
    let R := 2 ^ k
    let d := k + 2
    let M₁ := 2 ^ m + 1
    let y : ℕ := (c : ZMod M₁).val
    let z : ℕ := (c : ZMod (2 ^ d)).val
    let δ : BitVec d := BitVec.ofNat d z - BitVec.ofNat d y
    let w : ℕ := y + δ.toNat * M₁
    ((4 * R * M₁ : ℕ) : ℤ) ∣ ((w : ℤ) - c) ∧
    w < 4 * R * M₁ ∧
    (δ.getLsbD (k + 1) = true ↔ 2 * R ≤ δ.toNat) := by
  intro R d M₁ y z δ w
  have h2d : 2 ^ d = 4 * R := by
    simp only [d, R, pow_succ]
    ring
  have h2k1 : 2 ^ (k + 1) = 2 * R := by
    simp only [R, pow_succ]
    ring
  have hR_pos : 0 < R := Nat.two_pow_pos k
  have hδ_lt : δ.toNat < 4 * R := by
    rw [← h2d]
    exact δ.isLt
  have hcop : Nat.Coprime M₁ (2 ^ d) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hgarner, Nat.gcd_one_left]
  have hw_lt : w < 4 * R * M₁ := by
    have hy : y < M₁ := ZMod.val_lt _
    have h1 : δ.toNat * M₁ ≤ (4 * R - 1) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
    have h2 : (4 * R - 1) * M₁ + M₁ = 4 * R * M₁ := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left M₁ (by omega))]
    omega
  have hδ_mod : ((δ.toNat : ℕ) : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) - (y : ZMod (2 ^ d)) := by
    have h1 : δ.toNat = (2 ^ d - y % 2 ^ d + z % 2 ^ d) % 2 ^ d := by
      simp only [δ, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [h1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt y (Nat.two_pow_pos d)).le,
      ZMod.natCast_self, zero_sub, ZMod.natCast_mod, ZMod.natCast_mod]
    have hz : (z : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) := by simp only [z, ZMod.natCast_zmod_val]
    rw [hz]
    ring
  have hw_mod_M₁ : (w : ZMod M₁) = (c : ZMod M₁) := by
    simp only [w, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, y,
      ZMod.natCast_zmod_val]
  have hw_mod_M₂ : (w : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) := by
    have hM₁_one : (M₁ : ZMod (2 ^ d)) = 1 := by
      rw [← ZMod.natCast_mod, hgarner, Nat.cast_one]
    simp only [w, Nat.cast_add, Nat.cast_mul, hM₁_one, mul_one, hδ_mod]
    ring
  have hdvd₁ : (M₁ : ℤ) ∣ ((w : ℤ) - c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw_mod_M₁, sub_self]
  have hdvd₂ : ((2 ^ d : ℕ) : ℤ) ∣ ((w : ℤ) - c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw_mod_M₂, sub_self]
  have hdvd_prod : ((4 * R * M₁ : ℕ) : ℤ) ∣ ((w : ℤ) - c) := by
    have hmul := (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdvd₁ hdvd₂
    have heq : (M₁ : ℤ) * ((2 ^ d : ℕ) : ℤ) = ((4 * R * M₁ : ℕ) : ℤ) := by
      rw [h2d]
      push_cast
      ring
    rwa [heq] at hmul
  refine ⟨hdvd_prod, hw_lt, ?_⟩
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, h2k1]
  set q2 := δ.toNat / (2 * R)
  have hdiv_lt : q2 < 2 := Nat.div_lt_of_lt_mul (by omega : δ.toNat < (2 * R) * 2)
  have hq2_cases : q2 = 0 ∨ q2 = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt)
  constructor
  · intro h
    have h1 : q2 = 1 := by rcases hq2_cases with h0 | h1 <;> [simp [h0] at h; exact h1]
    have h2 := Nat.div_add_mod δ.toNat (2 * R)
    change 2 * R * q2 + δ.toNat % (2 * R) = δ.toNat at h2
    rw [h1, mul_one] at h2
    omega
  · intro h
    have h1 : 1 ≤ q2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rcases hq2_cases with h0 | h1'
    · omega
    · simp [h1']

/-- Multiplier-free Garner CRT signed reconstruction for an integer `c` with
`-(R - 1) * M₁ < c < R * M₁`, where `M₁ = 2 ^ m + 1` and `M₂ = 2 ^ (k + 2) = 4 * R` satisfy
`M₁ % M₂ = 1`: from `y = (c : ZMod M₁).val` and `z = (c : ZMod M₂).val`, letting
`δ = BitVec.ofNat (k + 2) z - BitVec.ofNat (k + 2) y`, bit `k + 1` of `δ` is `true` iff `c < 0`,
and `c = y + pos * M₁ - neg * M₁` with `pos, neg < R`. -/
private theorem garner_crt_signed_reconstruct {k m : ℕ} {c : ℤ}
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (hlo : -((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) < c)
    (hhi : c < (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) :
    let R := 2 ^ k
    let d := k + 2
    let M₁ := 2 ^ m + 1
    let y : ℕ := (c : ZMod M₁).val
    let z : ℕ := (c : ZMod (2 ^ d)).val
    let δ : BitVec d := BitVec.ofNat d z - BitVec.ofNat d y
    let negFlag : Bool := δ.getLsbD (k + 1)
    let pos : ℕ := (if !negFlag then δ else 0).toNat
    let neg : ℕ := (if negFlag then (0 : BitVec d) - δ else 0).toNat
    c = (y : ℤ) + (pos : ℤ) * (M₁ : ℤ) - (neg : ℤ) * (M₁ : ℤ) ∧
    pos < R ∧ neg < R := by
  intro R d M₁ y z δ negFlag pos neg
  obtain ⟨⟨q, hq⟩, hw_lt, hflag_iff⟩ := garner_crt_dvd_prod (c := c) hgarner
  change negFlag = true ↔ 2 * R ≤ δ.toNat at hflag_iff
  have h2d : 2 ^ d = 4 * R := by
    simp only [d, R, pow_succ]
    ring
  have hR_pos : 0 < R := Nat.two_pow_pos k
  have hM₁_pos : 0 < M₁ := Nat.succ_pos _
  have hδ_lt : δ.toNat < 4 * R := by
    rw [← h2d]
    exact δ.isLt
  let w : ℕ := y + δ.toNat * M₁
  have hwz : (w : ℤ) = (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) := by
    simp only [w]
    push_cast
    rfl
  have hw_ltZ : (w : ℤ) < ((4 * R * M₁ : ℕ) : ℤ) := by exact_mod_cast hw_lt
  have hw_nnZ : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have hM₁Z : (0 : ℤ) < M₁ := by exact_mod_cast hM₁_pos
  have hRM₁_posZ : (0 : ℤ) < (R : ℤ) * (M₁ : ℤ) := by positivity
  have h4RM₁_eq : ((4 * R * M₁ : ℕ) : ℤ) = 4 * ((R : ℤ) * (M₁ : ℤ)) := by
    push_cast
    ring
  have hhiZ : c < (R : ℤ) * (M₁ : ℤ) := by simpa only [R, M₁] using hhi
  have hloZ : -((R : ℤ) - 1) * (M₁ : ℤ) < c := by
    have hRsub : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
    simpa only [R, M₁, hRsub] using hlo
  have h4RM₁_nn : (0 : ℤ) ≤ ((4 * R * M₁ : ℕ) : ℤ) := Nat.cast_nonneg _
  by_cases hc : 0 ≤ c
  · have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul := mul_le_mul_of_nonneg_right (by omega : q ≤ -1) h4RM₁_nn
        linarith only [hq, h4RM₁_eq, hw_nnZ, hhiZ, hmul]
      · have hmul := mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) h4RM₁_nn
        linarith only [hq, h4RM₁_eq, hw_ltZ, hc, hmul]
    have hwc : (w : ℤ) = c := by
      rw [hq0, mul_zero] at hq
      linarith only [hq]
    have hδ_lt_R : δ.toNat < R := by
      have hy : (0 : ℤ) ≤ y := Nat.cast_nonneg y
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith only [hwz, hwc, hhiZ, hy] :
          (δ.toNat : ℤ) * (M₁ : ℤ) < (R : ℤ) * (M₁ : ℤ)) hM₁Z.le
    have hnf : negFlag = false := by
      cases h : negFlag
      · rfl
      · have := hflag_iff.mp h
        omega
    have hpos_eq : pos = δ.toNat := by simp only [pos, hnf, Bool.not_false, ↓reduceIte]
    have hneg_eq : neg = 0 := by
      simp only [neg, hnf, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨?_, by omega, by omega⟩
    rw [hpos_eq, hneg_eq, ← hwc, hwz]
    push_cast
    ring
  · have hq1 : q = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul := mul_le_mul_of_nonneg_right (by omega : q ≤ 0) h4RM₁_nn
        linarith only [hq, h4RM₁_eq, hw_nnZ, hc, hmul]
      · have hmul := mul_le_mul_of_nonneg_right (by omega : 2 ≤ q) h4RM₁_nn
        have hloZ' : -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) < c := by
          linarith only [show -((R : ℤ) - 1) * (M₁ : ℤ) =
            -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) by ring, hloZ]
        linarith only [hq, h4RM₁_eq, hw_ltZ, hloZ', hM₁Z, hmul]
    have hwc : (w : ℤ) = ((4 * R * M₁ : ℕ) : ℤ) + c := by
      rw [hq1, mul_one] at hq
      linarith only [hq]
    have hδ_gt : 3 * R < δ.toNat := by
      have hyZ : (y : ℤ) < (M₁ : ℤ) := by exact_mod_cast ZMod.val_lt (c : ZMod M₁)
      have h3 : ((3 * R : ℕ) : ℤ) * (M₁ : ℤ) = 3 * ((R : ℤ) * (M₁ : ℤ)) := by
        push_cast
        ring
      have hloZ' : -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) < c := by
        linarith only [show -((R : ℤ) - 1) * (M₁ : ℤ) =
          -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) by ring, hloZ]
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith only [h4RM₁_eq, h3, hyZ, hloZ', hwc, hwz] :
          ((3 * R : ℕ) : ℤ) * (M₁ : ℤ) < (δ.toNat : ℤ) * (M₁ : ℤ)) hM₁Z.le
    have hnf : negFlag = true := hflag_iff.mpr (by omega)
    have hpos_eq : pos = 0 := by
      simp only [pos, hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hneg_eq : neg = 4 * R - δ.toNat := by
      simp only [neg, hnf, ↓reduceIte, BitVec.toNat_sub, h2d]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (by omega) (by omega))
    refine ⟨?_, by omega, by omega⟩
    rw [hpos_eq, hneg_eq]
    have hsub : ((4 * R - δ.toNat : ℕ) : ℤ) = 4 * (R : ℤ) - (δ.toNat : ℤ) := by
      rw [Nat.cast_sub hδ_lt.le]
      push_cast
      ring
    rw [hsub]
    have hlin : (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) = 4 * ((R : ℤ) * (M₁ : ℤ)) + c := by
      rw [← hwz, hwc, h4RM₁_eq]
    linarith [show (y : ℤ) + (0 : ℕ) * (M₁ : ℤ) - (4 * (R : ℤ) - (δ.toNat : ℤ)) * (M₁ : ℤ) =
        (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) - 4 * ((R : ℤ) * (M₁ : ℤ)) by
      push_cast
      ring]

/-- Evaluating integer negacyclic convolution at `2 ^ b` in `ZMod (2 ^ (R * b) + 1)` equals the
product of the two radix-`2 ^ b` evaluations (since `(2 ^ b) ^ R = 2 ^ (R * b) = -1`). -/
private theorem eval_negacyclicMul_mod_fermat {R b : ℕ} (a bv : Fin R → ℕ) :
    ((∑ r : Fin R, (Cslib.negacyclicMul (fun i => (a i : ℤ)) (fun j => (bv j : ℤ)) r) *
        ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ (R * b) + 1)) =
      (((∑ i : Fin R, a i * 2 ^ (i.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1)) *
       ((∑ j : Fin R, bv j * 2 ^ (j.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1))) := by
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  have : NeZero R := ⟨hRpos.ne'⟩
  let t : ZMod (2 ^ (R * b) + 1) := (2 : ZMod (2 ^ (R * b) + 1)) ^ b
  have htR : t ^ R = -1 := by
    simp only [t, ← pow_mul, mul_comm b R, two_pow_eq_neg_one_zmod]
  have hcast_rhs : ∀ i : Fin R,
      ((2 : ZMod (2 ^ (R * b) + 1)) ^ (i.val * b)) = t ^ i.val :=
    fun i => by simp only [t, ← pow_mul, mul_comm b i.val]
  push_cast
  simp_rw [hcast_rhs]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e : Fin R ≃ Fin R := Equiv.addRight j
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, Equiv.coe_addRight, Matrix.of_apply]
  have hpow_lhs : ((2 : ZMod (2 ^ (R * b) + 1)) ^ b) ^ (i + j : Fin R).val =
      t ^ (i + j : Fin R).val := rfl
  rw [hpow_lhs]
  by_cases hij : i.val + j.val < R
  · have hval : (i + j : Fin R).val = i.val + j.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hij]
    have hle : j.val ≤ (i + j : Fin R).val := by omega
    simp only [hle, ↓reduceDIte]
    have hsub : (⟨(i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i := by
      apply Fin.ext
      dsimp only
      rw [hval]
      omega
    rw [hsub, hval, pow_add]
    simp only [Int.cast_natCast]
    ring
  · have hval : (i + j : Fin R).val = i.val + j.val - R := by
      rw [Fin.val_add]
      conv_lhs => rw [show i.val + j.val = (i.val + j.val - R) + R by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : ¬ j.val ≤ (i + j : Fin R).val := by omega
    simp only [hlt, ↓reduceDIte]
    have hsub : (⟨R + (i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i := by
      apply Fin.ext
      dsimp only
      rw [hval]
      omega
    rw [hsub, hval]
    have hpow : t ^ i.val * t ^ j.val = -t ^ (i.val + j.val - R) := by
      rw [← pow_add]
      conv_lhs => rw [show i.val + j.val = R + (i.val + j.val - R) by omega]
      rw [pow_add, htR, neg_one_mul]
    simp only [Int.cast_neg, Int.cast_natCast]
    calc (-(a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1))) *
            t ^ (i.val + j.val - R)
        = (a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1)) *
            (-t ^ (i.val + j.val - R)) := by ring
      _ = (a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1)) *
            (t ^ i.val * t ^ j.val) := by rw [← hpow]
      _ = (a i : ZMod (2 ^ (R * b) + 1)) * t ^ i.val *
            ((bv j : ZMod (2 ^ (R * b) + 1)) * t ^ j.val) := by ring

/-- Explicit `B₂` butterfly gate budget per FFT coordinate (`40 * (m + 1)`). -/
@[expose] def fermatButterflyGateBudget (m : ℕ) : ℕ :=
  40 * (m + 1)

/-- Explicit `B₂` gate recurrence `ssFermatGates N` for self-similar recursive Schönhage–Strassen
multiplication in `ZMod (2 ^ (2 ^ N) + 1)`. Base cases `N < 4` use `Karatsuba.gates (2 ^ N + 1)`
plus linear Fermat folding; recursive stages `N ≥ 4` combine length-`2 ^ ((N + 1) / 2)` negacyclic
Fermat FFTs, Kronecker-packed `mod 2 ^ (k + 2)` Karatsuba convolution, and multiplier-free Garner
CRT reconstruction. -/
@[expose] def ssFermatGates : ℕ → ℕ
  | 0 => Karatsuba.gates 2 + 62
  | 1 => Karatsuba.gates 3 + 89
  | 2 => Karatsuba.gates 5 + 143
  | 3 => Karatsuba.gates 9 + 251
  | N + 4 =>
    let p := FermatStageParams.ofExp (N + 4)
    let R := 2 ^ p.fftLogLen
    let m := 2 ^ p.subFermatExp
    let packWidth := R * (3 * p.fftLogLen + 4)
    R * ssFermatGates p.subFermatExp +
      3 * p.fftLogLen * R * fermatButterflyGateBudget m +
      Karatsuba.gates packWidth +
      170 * (2 ^ (N + 4) + 1)
termination_by n => n
decreasing_by
  simp only [FermatStageParams.ofExp]
  omega

/-- Folding a `(2 * (W + 1))`-bit product `P = u.val * v.val` (`u, v : ZMod (2 ^ W + 1)`) modulo
`2 ^ W + 1` via `P₀ - P₁ + P₂`. -/
private theorem fermat_fold_wideMul (W : ℕ) (u v : ZMod (2 ^ W + 1)) :
    let P : BitVec ((W + 1) + (W + 1)) :=
      (canonicalFermatWord W u).setWidth ((W + 1) + (W + 1)) *
      (canonicalFermatWord W v).setWidth ((W + 1) + (W + 1))
    let P0 : BitVec (W + 1) := (P.setWidth W).setWidth (W + 1)
    let P1 : BitVec (W + 1) := ((P >>> W).setWidth W).setWidth (W + 1)
    let P2 : BitVec (W + 1) := (P >>> (W + W)).setWidth (W + 1)
    u * v = (P0.toNat : ZMod (2 ^ W + 1)) - (P1.toNat : ZMod (2 ^ W + 1)) +
        (P2.toNat : ZMod (2 ^ W + 1)) ∧
    P0.toNat ≤ 2 ^ W ∧ P1.toNat ≤ 2 ^ W ∧ P2.toNat ≤ 2 ^ W := by
  intro P P0 P1 P2
  have hu : u.val ≤ 2 ^ W := Nat.lt_succ_iff.mp u.val_lt
  have hv : v.val ≤ 2 ^ W := Nat.lt_succ_iff.mp v.val_lt
  have hpow1 : 2 ^ W + 1 ≤ 2 ^ (W + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := W)
    omega
  have hP_val : P.toNat = u.val * v.val := by
    have huv : u.val * v.val < 2 ^ ((W + 1) + (W + 1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (by omega) (by omega)
    have hw : 2 ^ (W + 1) ≤ 2 ^ ((W + 1) + (W + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [P, BitVec.toNat_mul, BitVec.toNat_setWidth, toNat_canonicalFermatWord]
    rw [Nat.mod_eq_of_lt (by omega : u.val < 2 ^ ((W + 1) + (W + 1))),
      Nat.mod_eq_of_lt (by omega : v.val < 2 ^ ((W + 1) + (W + 1))),
      Nat.mod_eq_of_lt huv]
  have hP_le : P.toNat ≤ 2 ^ (W + W) := by
    rw [hP_val, pow_add]
    exact Nat.mul_le_mul hu hv
  have hP0_val : P0.toNat = P.toNat % 2 ^ W := by
    have hlt := Nat.mod_lt P.toNat (Nat.two_pow_pos W)
    simp only [P0, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : P.toNat % 2 ^ W < 2 ^ (W + 1))]
  have hP1_val : P1.toNat = (P.toNat / 2 ^ W) % 2 ^ W := by
    have hlt := Nat.mod_lt (P.toNat / 2 ^ W) (Nat.two_pow_pos W)
    simp only [P1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : (P.toNat / 2 ^ W) % 2 ^ W < 2 ^ (W + 1))]
  have hP2_le : P.toNat / 2 ^ (W + W) ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
    have := Nat.two_pow_pos (W + W)
    omega
  have hP2_val : P2.toNat = P.toNat / 2 ^ (W + W) := by
    simp only [P2, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by
      have := Nat.one_le_two_pow (n := W)
      omega)
  have hP0_le : P0.toNat ≤ 2 ^ W := by
    rw [hP0_val]
    exact (Nat.mod_lt _ (Nat.two_pow_pos W)).le
  have hP1_le : P1.toNat ≤ 2 ^ W := by
    rw [hP1_val]
    exact (Nat.mod_lt _ (Nat.two_pow_pos W)).le
  have hP2_le' : P2.toNat ≤ 2 ^ W := by
    rw [hP2_val]
    exact hP2_le.trans (Nat.one_le_two_pow (n := W))
  refine ⟨?_, hP0_le, hP1_le, hP2_le'⟩
  have hsplit : P.toNat = P0.toNat + 2 ^ W * P1.toNat + 2 ^ (W + W) * P2.toNat := by
    rw [hP0_val, hP1_val, hP2_val]
    have h1 := (Nat.mod_add_div P.toNat (2 ^ W)).symm
    have h2 := (Nat.mod_add_div (P.toNat / 2 ^ W) (2 ^ W)).symm
    rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
    calc P.toNat = P.toNat % 2 ^ W + 2 ^ W * (P.toNat / 2 ^ W) := h1
      _ = P.toNat % 2 ^ W + 2 ^ W * ((P.toNat / 2 ^ W) % 2 ^ W +
            2 ^ W * (P.toNat / 2 ^ (W + W))) := by rw [← h2]
      _ = P.toNat % 2 ^ W + 2 ^ W * ((P.toNat / 2 ^ W) % 2 ^ W) +
            2 ^ (W + W) * (P.toNat / 2 ^ (W + W)) := by
          rw [pow_add]
          ring
  have hcast : (P.toNat : ZMod (2 ^ W + 1)) = u * v := by
    rw [hP_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, hsplit]
  push_cast
  rw [pow_add, two_pow_eq_neg_one_zmod]
  ring

/-- Base cases `N < 4` of recursive Fermat multiplication via Karatsuba wide product and 3-limb
Fermat folding. -/
private theorem synthesis_b2_fermatMul_base {N n : ℕ} (hN4 : N < 4)
    {s : Set (BooleanFunction n)} (u v : BitString n → ZMod (2 ^ (2 ^ N) + 1))
    (hu : wordWires (fun x => canonicalFermatWord (2 ^ N) (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord (2 ^ N) (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord (2 ^ N) (u x * v x)) (ssFermatGates N) := by
  let W := 2 ^ N
  let P : BitString n → BitVec ((W + 1) + (W + 1)) := fun x =>
    (canonicalFermatWord W (u x)).setWidth ((W + 1) + (W + 1)) *
    (canonicalFermatWord W (v x)).setWidth ((W + 1) + (W + 1))
  have hMul := synthesis_b2_word_mul_karatsuba
    (fun x => canonicalFermatWord W (u x)) (fun x => canonicalFermatWord W (v x)) hu hv
  let s1 := s ∪ wordWires P
  have hF1 : (fun _ => false) ∈ s1 := Set.mem_union_left _ hF
  have hT1 : (fun _ => true) ∈ s1 := Set.mem_union_left _ hT
  have hP1 : wordWires P ⊆ s1 := Set.subset_union_right
  let P0 : BitString n → BitVec (W + 1) := fun x => ((P x).setWidth W).setWidth (W + 1)
  let P1 : BitString n → BitVec (W + 1) := fun x => (((P x) >>> W).setWidth W).setWidth (W + 1)
  let P2 : BitString n → BitVec (W + 1) := fun x => ((P x) >>> (W + W)).setWidth (W + 1)
  let z0 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P0 x).toNat : ZMod (2 ^ W + 1))
  let z1 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P1 x).toNat : ZMod (2 ^ W + 1))
  let z2 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P2 x).toNat : ZMod (2 ^ W + 1))
  have hcanon : ∀ (q : BitVec (W + 1)), q.toNat ≤ 2 ^ W →
      canonicalFermatWord W (q.toNat : ZMod (2 ^ W + 1)) = q := fun q hle => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_canonicalFermatWord, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)]
  have hw0 : wordWires (fun x => canonicalFermatWord W (z0 x)) ⊆ s1 := by
    simp_rw [show ∀ x, canonicalFermatWord W (z0 x) = P0 x from
      fun x => hcanon _ (fermat_fold_wideMul W (u x) (v x)).2.1]
    exact wordWires_setWidth_subset (wordWires_setWidth_subset hP1 hF1) hF1
  have hw1 : wordWires (fun x => canonicalFermatWord W (z1 x)) ⊆ s1 := by
    simp_rw [show ∀ x, canonicalFermatWord W (z1 x) = P1 x from
      fun x => hcanon _ (fermat_fold_wideMul W (u x) (v x)).2.2.1]
    exact wordWires_setWidth_subset
      (wordWires_setWidth_subset (wordWires_ushiftRight_subset hP1 hF1) hF1) hF1
  have hw2 : wordWires (fun x => canonicalFermatWord W (z2 x)) ⊆ s1 := by
    simp_rw [show ∀ x, canonicalFermatWord W (z2 x) = P2 x from
      fun x => hcanon _ (fermat_fold_wideMul W (u x) (v x)).2.2.2]
    exact wordWires_setWidth_subset (wordWires_ushiftRight_subset hP1 hF1) hF1
  have hSub := synthesis_b2_fermatSub z0 z1 hw0 hw1 hF1 hT1
  have hAdd := synthesis_b2_fermatAdd
    (s := s1 ∪ wordWires fun x => canonicalFermatWord W (z0 x - z1 x))
    (fun x => z0 x - z1 x) z2 Set.subset_union_right (hw2.trans Set.subset_union_left)
    (Set.mem_union_left _ hF1) (Set.mem_union_left _ hT1)
  have heq : (fun x => canonicalFermatWord W (z0 x - z1 x + z2 x)) =
      fun x => canonicalFermatWord W (u x * v x) :=
    funext fun x => congrArg (canonicalFermatWord W) (fermat_fold_wideMul W (u x) (v x)).1.symm
  rw [heq] at hAdd
  refine (hMul.trans (hSub.trans hAdd)).mono Set.Subset.rfl Set.Subset.rfl ?_
  have hN_cases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
  rcases hN_cases with rfl | rfl | rfl | rfl <;>
    · rw [ssFermatGates]
      dsimp only [W]
      norm_num

/-- Radix-`2 ^ b` limb decomposition of a canonical Fermat word `u` with `u.val < 2 ^ W`
(`R * b = W`, `0 < b`). -/
private theorem sum_limbs_eq_val {R b W : ℕ} (hRb : R * b = W) (hb_pos : 0 < b)
    (u : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) :
    ∑ i : Fin R, (((canonicalFermatWord W u >>> (i.val * b)).setWidth b).toNat *
      2 ^ (i.val * b)) = u.val := by
  let limb : Fin R → BitVec b := fun i => (canonicalFermatWord W u >>> (i.val * b)).setWidth b
  have hpack : packWords (s := b) limb = ((canonicalFermatWord W u).setWidth W).cast hRb.symm := by
    apply BitVec.eq_of_getLsbD_eq
    intro idx hidx
    have hbne : b ≠ 0 := hb_pos.ne'
    have hrem : idx % b < b := Nat.mod_lt idx hb_pos
    rw [packWords, BitString.getLsbD_equivBitVec _ ⟨idx, hidx⟩]
    simp only [limb, hbne, hrem, ↓reduceDIte, ↓reduceIte, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_cast, show idx < W by omega,
      decide_true, Bool.true_and]
    congr 1
    have hdm := Nat.div_add_mod idx b
    rw [mul_comm] at hdm
    exact hdm
  have h1 := toNat_packWords (w := b) (s := b) le_rfl hb_pos limb
  rw [← h1, hpack, BitVec.toNat_cast, BitVec.toNat_setWidth, toNat_canonicalFermatWord,
    Nat.mod_eq_of_lt hu_strict]

/-- Signed integer range bound for the negacyclic convolution of two `R = 2 ^ k`-vectors (`k ≥ 2`)
of `b`-bit limbs when `m = 2 * b`: `-(R - 1) * (2 ^ m + 1) < c r < R * (2 ^ m + 1)`. -/
private theorem negacyclicMul_int_bounds {k b m : ℕ} (hk : 2 ≤ k) (hm_eq : m = 2 * b)
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    let R := 2 ^ k
    let c := Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r
    (-((R - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) < c) ∧
    (c < (R : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) := by
  intro R c
  have hr_lt : r.val < R := r.isLt
  have hterm_lt : ∀ i j : Fin R, ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) <
      ((2 ^ m + 1 : ℕ) : ℤ) := fun i j => by
    have hprod : (a i).toNat * (bvec j).toNat < 2 ^ m := by
      rw [hm_eq, show 2 * b = b + b by omega, pow_add]
      exact Nat.mul_lt_mul'' (a i).isLt (bvec j).isLt
    exact_mod_cast (by omega : (a i).toNat * (bvec j).toNat < 2 ^ m + 1)
  have hterm_nn : ∀ i j : Fin R, (0 : ℤ) ≤ ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) :=
    fun _ _ => by positivity
  have hc_eq : c = ∑ j : Fin R,
      (if h : j.val ≤ r.val then ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
       else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) := by
    simp only [c, Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hc_eq]
  constructor
  · by_cases hr_last : r.val + 1 < R
    · have hstrict : ∑ j : Fin R, (if j.val ≤ r.val then (0 : ℤ) else -((2 ^ m + 1 : ℕ) : ℤ)) <
          ∑ j : Fin R, (if h : j.val ≤ r.val then
              ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
            else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) :=
        Finset.sum_lt_sum (fun j _ => by
          split_ifs
          · exact hterm_nn _ _
          · linarith [hterm_lt ⟨R + r.val - j.val, by omega⟩ j])
          ⟨⟨r.val + 1, hr_last⟩, Finset.mem_univ _, by
            have hnot : ¬ (r.val + 1 ≤ r.val) := by omega
            simp only [hnot, ↓reduceIte, ↓reduceDIte]
            linarith [hterm_lt ⟨R + r.val - (r.val + 1), by omega⟩ ⟨r.val + 1, hr_last⟩]⟩
      have hcard : (Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card ≤ R - 1 := by
        have hsub : Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val) ⊆
            Finset.univ.erase ⟨0, Nat.two_pow_pos k⟩ := by
          intro j hj
          rw [Finset.mem_erase]
          refine ⟨fun h0' => by simp [h0'] at hj, Finset.mem_univ j⟩
        simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] using Finset.card_le_card hsub
      have hsum_eq : ∑ j : Fin R, (if j.val ≤ r.val then (0 : ℤ) else -((2 ^ m + 1 : ℕ) : ℤ)) =
          -((Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card : ℤ) *
            ((2 ^ m + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_neg,
          neg_mul]
      have hcardZ : ((Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card : ℤ) ≤
          ((R - 1 : ℕ) : ℤ) := by exact_mod_cast hcard
      have hmul := mul_le_mul_of_nonneg_right hcardZ (Nat.cast_nonneg (2 ^ m + 1))
      linarith only [hstrict, hsum_eq, hmul]
    · have hnonneg : (0 : ℤ) ≤ ∑ j : Fin R, (if h : j.val ≤ r.val then
          ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
        else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) :=
        Finset.sum_nonneg fun j _ => by
          have hj : j.val ≤ r.val := by
            have := j.isLt
            omega
          simp only [hj, ↓reduceDIte]
          exact hterm_nn _ _
      have h4R : 4 ≤ R := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by norm_num) hk
      have hR1Z : (0 : ℤ) < ((R - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < R - 1)
      have hM1Z : (0 : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by positivity
      linarith only [hnonneg, mul_pos hR1Z hM1Z]
  · have hlt_sum := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.two_pow_pos k⟩⟩)
      (f := fun j : Fin R => if h : j.val ≤ r.val then
          ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
        else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)))
      (g := fun _ : Fin R => ((2 ^ m + 1 : ℕ) : ℤ))
      fun j _ => by
        split_ifs
        · exact hterm_lt _ _
        · have := hterm_nn ⟨R + r.val - j.val, by omega⟩ j
          have : (0 : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by positivity
          linarith
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt_sum

/-- Per-coordinate multiplier-free Garner CRT signed-magnitude wire synthesis
(`14 * 2 ^ k * (k + 2)` gates). -/
private theorem synthesis_b2_garnerStage {n k m : ℕ} {s : Set (BooleanFunction n)}
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (zWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hz : ∀ r, wordWires (zWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    let δWord : Fin (2 ^ k) → BitString n → BitVec (k + 2) :=
      fun r x => zWord r x - (canonicalFermatWord m (yVec r x)).setWidth (k + 2)
    let posWord : Fin (2 ^ k) → BitString n → BitVec (k + 2) :=
      fun r x => if !(δWord r x).getLsbD (k + 1) then δWord r x else 0
    let negWord : Fin (2 ^ k) → BitString n → BitVec (k + 2) :=
      fun r x => if (δWord r x).getLsbD (k + 1) then (0 : BitVec (k + 2)) - δWord r x else 0
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k), wordWires (posWord r) ∪ wordWires (negWord r))
      (14 * 2 ^ k * (k + 2)) := by
  intro δWord posWord negWord
  have h := Synthesis.iUnion (I := B2Interp) (s := s)
    (fun r : Fin (2 ^ k) => wordWires (posWord r) ∪ wordWires (negWord r))
    (fun _ => 14 * (k + 2)) fun r => by
      have hδ := synthesis_b2_word_sub (zWord r) _ (hz r) (wordWires_setWidth_subset (hy r) hF) hT
      let sr := s ∪ wordWires (δWord r)
      have hδr : wordWires (δWord r) ⊆ sr := Set.subset_union_right
      have hflag : (fun x => (δWord r x).getLsbD (k + 1)) ∈ sr := hδr ⟨⟨k + 1, by omega⟩, rfl⟩
      have hnegδ := synthesis_b2_word_sub (s := sr) (fun _ => (0 : BitVec (k + 2))) (δWord r)
        (wordWires_const_subset 0 (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)) hδr
        (Set.mem_union_left _ hT)
      let sr2 := sr ∪ wordWires fun x => (0 : BitVec (k + 2)) - δWord r x
      have hPos := synthesis_b2_word_mask (s := sr2) (fun x => (δWord r x).getLsbD (k + 1))
        true (δWord r) (Set.mem_union_left _ hflag) (hδr.trans Set.subset_union_left)
      have hNeg := synthesis_b2_word_mask (s := sr2) (fun x => (δWord r x).getLsbD (k + 1))
        false (fun x => (0 : BitVec (k + 2)) - δWord r x) (Set.mem_union_left _ hflag)
        Set.subset_union_right
      exact (hδ.trans (hnegδ.trans (hPos.union hNeg))).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf
  omega

/-- Radix-`2 ^ b` Fermat recombination of Garner CRT outputs into `ZMod (2 ^ W + 1)`. -/
private def fermatRecombineVal {k b m W : ℕ} (hRb : 2 ^ k * b = W)
    (y : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (pos neg : Fin (2 ^ k) → BitVec (k + 2)) :
    ZMod (2 ^ W + 1) :=
  let toZ (w : BitVec (2 ^ k * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ (packWords (s := b) fun r => (canonicalFermatWord m (y r)).setWidth b)
  let Y1z := toZ (packWords (s := b) fun r => ((canonicalFermatWord m (y r)) >>> b).setWidth b)
  let Y2z := toZ (packWords (s := b) fun r =>
    ((canonicalFermatWord m (y r)) >>> (2 * b)).setWidth b)
  let Pz := toZ (packWords (s := b) fun r => (pos r).setWidth b)
  let Qz := toZ (packWords (s := b) fun r => (neg r).setWidth b)
  Y0z + Pz - Qz + Y1z * (2 : ZMod (2 ^ W + 1)) ^ b +
    (Y2z + Pz - Qz) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)

/-- Zero-gate radix-`2 ^ b` packing and Fermat recombination of Garner CRT outputs
`yVec, posWord, negWord` into `ZMod (2 ^ W + 1)` (`108 * W + 136` gates). -/
private theorem synthesis_b2_fermatRecombine {n k b m W : ℕ} (hRb : 2 ^ k * b = W) (hW : 1 ≤ W)
    {s : Set (BooleanFunction n)}
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (posWord negWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hpos : ∀ r, wordWires (posWord r) ⊆ s) (hneg : ∀ r, wordWires (negWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x =>
        canonicalFermatWord W (fermatRecombineVal hRb (fun r => yVec r x) (fun r => posWord r x)
          (fun r => negWord r x)))
      (108 * W + 136) := by
  let toZ (f : BitString n → BitVec (2 ^ k * b)) (x : BitString n) : ZMod (2 ^ W + 1) :=
    (((f x).cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ fun x => packWords (s := b) fun r =>
    (canonicalFermatWord m (yVec r x)).setWidth b
  let Y1z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> b).setWidth b
  let Y2z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> (2 * b)).setWidth b
  let Pz := toZ fun x => packWords (s := b) fun r => (posWord r x).setWidth b
  let Qz := toZ fun x => packWords (s := b) fun r => (negWord r x).setWidth b
  have hcastW : ∀ (f : BitString n → BitVec (2 ^ k * b)), wordWires f ⊆ s →
      wordWires (fun x => canonicalFermatWord W (toZ f x)) ⊆ s := fun f hf => by
    simp_rw [show ∀ x, canonicalFermatWord W (toZ f x) = ((f x).cast hRb).setWidth (W + 1) from
      fun x => canonicalFermatWord_of_lt _ ((f x).cast hRb).isLt]
    refine wordWires_setWidth_subset ?_ hF
    rintro _ ⟨i, rfl⟩
    exact hf ⟨i.cast hRb.symm, funext fun x => (BitVec.getLsbD_cast hRb (f x)).symm⟩
  have hY0z : wordWires (fun x => canonicalFermatWord W (Y0z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hy r) hF) hF)
  have hY1z : wordWires (fun x => canonicalFermatWord W (Y1z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _
      (fun r => wordWires_setWidth_subset (wordWires_ushiftRight_subset (hy r) hF) hF) hF)
  have hY2z : wordWires (fun x => canonicalFermatWord W (Y2z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _
      (fun r => wordWires_setWidth_subset (wordWires_ushiftRight_subset (hy r) hF) hF) hF)
  have hPz : wordWires (fun x => canonicalFermatWord W (Pz x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hpos r) hF) hF)
  have hQz : wordWires (fun x => canonicalFermatWord W (Qz x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hneg r) hF) hF)
  let T1 : BitString n → ZMod (2 ^ W + 1) := fun x => Y2z x + Pz x
  let T2 : BitString n → ZMod (2 ^ W + 1) := fun x => T1 x - Qz x
  let T3 : BitString n → ZMod (2 ^ W + 1) := fun x => T2 x * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)
  let S1 : BitString n → ZMod (2 ^ W + 1) := fun x => Y1z x * (2 : ZMod (2 ^ W + 1)) ^ b
  let S2 : BitString n → ZMod (2 ^ W + 1) := fun x => Y0z x + Pz x
  let S3 : BitString n → ZMod (2 ^ W + 1) := fun x => S2 x - Qz x
  let S4 : BitString n → ZMod (2 ^ W + 1) := fun x => S3 x + S1 x
  have hC3 := ((synthesis_b2_fermatAdd Y2z Pz hY2z hPz hF hT).trans
    (synthesis_b2_fermatSub T1 Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))).trans
    (synthesis_b2_fermatMulPow2 hW (2 * b) T2 Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  have hD1 := synthesis_b2_fermatMulPow2 hW b Y1z hY1z hF hT
  have hD3 := (synthesis_b2_fermatAdd Y0z Pz hY0z hPz hF hT).trans
    (synthesis_b2_fermatSub S2 Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  have hCD := (hC3.union hD1).union hD3
  let s3 := s ∪ ((wordWires (fun x => canonicalFermatWord W (T3 x)) ∪
      wordWires (fun x => canonicalFermatWord W (S1 x))) ∪
    wordWires (fun x => canonicalFermatWord W (S3 x)))
  have hC4 := synthesis_b2_fermatAdd (s := s3) S3 S1
    (Set.subset_union_right.trans Set.subset_union_right)
    ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
    (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  have hC5 := (hCD.comp hC4).trans (synthesis_b2_fermatAdd S4 T3
    (Set.subset_union_right.trans Set.subset_union_right)
    (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left).trans
      Set.subset_union_right)
    (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  exact hC5.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Correctness of Garner CRT radix-`2 ^ b` recombination in `ZMod (2 ^ W + 1)` on inputs
`u, v` with `u.val, v.val < 2 ^ W`. -/
private theorem fermatRecombine_eq_mul {k b m W : ℕ} (hk : 2 ≤ k) (hb2 : 2 ≤ b)
    (hRb : 2 ^ k * b = W) (hm_eq : m = 2 * b) (hR_lt_2b : 2 ^ k < 2 ^ b)
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (u v : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) (hv_strict : v.val < 2 ^ W) :
    let R := 2 ^ k
    let d := k + 2
    let aLimb : Fin R → BitVec b := fun i => (canonicalFermatWord W u >>> (i.val * b)).setWidth b
    let bLimb : Fin R → BitVec b := fun j => (canonicalFermatWord W v >>> (j.val * b)).setWidth b
    let yVec : Fin R → ZMod (2 ^ m + 1) := Cslib.negacyclicMul
      (fun i => ((aLimb i).toNat : ZMod (2 ^ m + 1)))
      (fun j => ((bLimb j).toNat : ZMod (2 ^ m + 1)))
    let cInt : Fin R → ℤ := Cslib.negacyclicMul (fun i => ((aLimb i).toNat : ℤ))
      (fun j => ((bLimb j).toNat : ℤ))
    let δWord : Fin R → BitVec d := fun r =>
      BitVec.ofNat d ((cInt r : ZMod (2 ^ d))).val - (canonicalFermatWord m (yVec r)).setWidth d
    let posWord : Fin R → BitVec d := fun r => if !(δWord r).getLsbD (k + 1) then δWord r else 0
    let negWord : Fin R → BitVec d := fun r =>
      if (δWord r).getLsbD (k + 1) then (0 : BitVec d) - δWord r else 0
    let toZ (w : BitVec (R * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
    let Y0z := toZ (packWords (s := b) fun r => (canonicalFermatWord m (yVec r)).setWidth b)
    let Y1z := toZ (packWords (s := b) fun r => ((canonicalFermatWord m (yVec r)) >>> b).setWidth b)
    let Y2z := toZ (packWords (s := b) fun r =>
      ((canonicalFermatWord m (yVec r)) >>> (2 * b)).setWidth b)
    let Pz := toZ (packWords (s := b) fun r => (posWord r).setWidth b)
    let Qz := toZ (packWords (s := b) fun r => (negWord r).setWidth b)
    Y0z + Pz - Qz + Y1z * (2 : ZMod (2 ^ W + 1)) ^ b +
      (Y2z + Pz - Qz) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b) = u * v := by
  intro R d aLimb bLimb yVec cInt δWord posWord negWord toZ Y0z Y1z Y2z Pz Qz
  have hb_pos : 0 < b := by omega
  have hy_eq_c : ∀ r : Fin R, yVec r = (cInt r : ZMod (2 ^ m + 1)) := fun r => by
    have h1 := congrFun (Cslib.map_negacyclicMul (Int.castRingHom (ZMod (2 ^ m + 1)))
      (fun i => ((aLimb i).toNat : ℤ)) (fun j => ((bLimb j).toNat : ℤ))) r
    simpa only [Function.comp_def, Int.coe_castRingHom, Int.cast_natCast, yVec, cInt] using h1.symm
  have hgarner_r : ∀ r : Fin R,
      cInt r = ((yVec r).val : ℤ) + ((posWord r).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) -
        ((negWord r).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) ∧
      (posWord r).toNat < R ∧ (negWord r).toNat < R := fun r => by
    have hbnd := negacyclicMul_int_bounds hk hm_eq aLimb bLimb r
    have hg := garner_crt_signed_reconstruct hgarner hbnd.1 hbnd.2
    have hδ_eq : BitVec.ofNat (k + 2) ((cInt r : ZMod (2 ^ (k + 2)))).val -
        BitVec.ofNat (k + 2) ((cInt r : ZMod (2 ^ m + 1))).val = δWord r := by
      simp only [δWord, d, ← hy_eq_c r]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, toNat_canonicalFermatWord, BitVec.toNat_ofNat]
    dsimp only at hg
    rw [hδ_eq] at hg
    dsimp only [posWord, negWord, cInt, R, d]
    rw [hy_eq_c r]
    exact hg
  have hpackZ : ∀ (w : Fin R → BitVec b),
      toZ (packWords (s := b) w) =
        ∑ r : Fin R, ((w r).toNat : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ (r.val * b) := by
    intro w
    simp only [toZ, BitVec.toNat_cast, toNat_packWords le_rfl hb_pos]
    push_cast
    rfl
  have hconv_sum : Y0z + Pz - Qz + Y1z * (2 : ZMod (2 ^ W + 1)) ^ b +
      (Y2z + Pz - Qz) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b) =
      ((∑ r : Fin R, cInt r * ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ W + 1)) := by
    simp only [Y0z, Y1z, Y2z, Pz, Qz, hpackZ]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiv_lt : (yVec r).val / 2 ^ (2 * b) < 2 ^ b := by
      have hdiv_le : (yVec r).val / 2 ^ (2 * b) ≤ 1 := by
        have hy : (yVec r).val < 2 ^ (2 * b) + 1 := hm_eq ▸ (yVec r).val_lt
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
        have := Nat.two_pow_pos (2 * b)
        omega
      have h2b : 1 < 2 ^ b := lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) hb2)
      omega
    have hy_split : ((yVec r).val : ZMod (2 ^ W + 1)) =
        (((yVec r).val % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) +
        ((((yVec r).val / 2 ^ b) % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ b +
        (((yVec r).val / 2 ^ (2 * b) : ℕ) : ZMod (2 ^ W + 1)) *
          (2 : ZMod (2 ^ W + 1)) ^ (2 * b) := by
      have h1 := (Nat.mod_add_div (yVec r).val (2 ^ b)).symm
      have h2 := (Nat.mod_add_div ((yVec r).val / 2 ^ b) (2 ^ b)).symm
      rw [Nat.div_div_eq_div_mul, ← pow_add, show b + b = 2 * b by omega] at h2
      have hnat : (yVec r).val = (yVec r).val % 2 ^ b + ((yVec r).val / 2 ^ b) % 2 ^ b * 2 ^ b +
          ((yVec r).val / 2 ^ (2 * b)) * 2 ^ (2 * b) := by
        calc (yVec r).val = (yVec r).val % 2 ^ b + 2 ^ b * ((yVec r).val / 2 ^ b) := h1
          _ = (yVec r).val % 2 ^ b + 2 ^ b * (((yVec r).val / 2 ^ b) % 2 ^ b +
                2 ^ b * ((yVec r).val / 2 ^ (2 * b))) := by rw [← h2]
          _ = _ := by
              rw [show 2 * b = b + b by omega, pow_add]
              ring
      have := congrArg (Nat.cast (R := ZMod (2 ^ W + 1))) hnat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    have hcr := congrArg (Int.cast (R := ZMod (2 ^ W + 1))) (hgarner_r r).1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, hm_eq] at hcr
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_canonicalFermatWord, Nat.mod_eq_of_lt hdiv_lt,
      Nat.mod_eq_of_lt ((hgarner_r r).2.1.trans hR_lt_2b),
      Nat.mod_eq_of_lt ((hgarner_r r).2.2.trans hR_lt_2b)]
    rw [hcr, hy_split, show ((2 : ZMod (2 ^ W + 1)) ^ b) ^ r.val =
        (2 : ZMod (2 ^ W + 1)) ^ (r.val * b) by rw [← pow_mul, mul_comm]]
    push_cast
    ring
  rw [hconv_sum]
  have heval := eval_negacyclicMul_mod_fermat (b := b) (fun i => (aLimb i).toNat)
    (fun j => (bLimb j).toNat)
  rw [hRb] at heval
  rw [heval, sum_limbs_eq_val hRb hb_pos u hu_strict, sum_limbs_eq_val hRb hb_pos v hv_strict,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Top-bit test `getLsbD W = true ↔ z.val = 2 ^ W` on canonical Fermat residues in
`ZMod (2 ^ W + 1)`. -/
private theorem getLsbD_top_canonicalFermatWord_iff (W : ℕ) (z : ZMod (2 ^ W + 1)) :
    (canonicalFermatWord W z).getLsbD W = true ↔ z.val = 2 ^ W := by
  have hz : z.val ≤ 2 ^ W := Nat.lt_succ_iff.mp z.val_lt
  rw [← BitVec.testBit_toNat, toNat_canonicalFermatWord,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hge : 1 ≤ z.val / 2 ^ W := by
      by_contra h0
      have hz0 : z.val / 2 ^ W = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
      simp [hz0] at h
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos W)).mp hge
    omega
  · intro h
    rw [h, Nat.div_self (Nat.two_pow_pos W)]

/-- Top-bit case mux for Fermat-ring multiplication: if `u = -1` (top bit `W` set), returns
`canonicalFermatWord W (-v)`; else if `v = -1`, returns `canonicalFermatWord W (-u)`; otherwise
both residues lie strictly below `2 ^ W` and agree with `w`. -/
private theorem fermatMul_topMux_eq {W : ℕ} (u v : ZMod (2 ^ W + 1)) (w : BitVec (W + 1))
    (hw : u.val < 2 ^ W → v.val < 2 ^ W → w = canonicalFermatWord W (u * v)) :
    (if (canonicalFermatWord W u).getLsbD W = true then canonicalFermatWord W (-v)
     else if (canonicalFermatWord W v).getLsbD W = true then canonicalFermatWord W (-u)
     else w) = canonicalFermatWord W (u * v) := by
  by_cases huW : (canonicalFermatWord W u).getLsbD W = true
  · have huv := (getLsbD_top_canonicalFermatWord_iff W u).mp huW
    have hu1 : u = -1 := by
      rw [← ZMod.natCast_zmod_val u, huv, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_neg_one_zmod]
    rw [ite_eq_left huW, hu1, neg_one_mul]
  · have hu_strict : u.val < 2 ^ W := by
      have := u.val_lt
      have hne : u.val ≠ 2 ^ W := fun h => huW ((getLsbD_top_canonicalFermatWord_iff W u).mpr h)
      omega
    by_cases hvW : (canonicalFermatWord W v).getLsbD W = true
    · have hvv := (getLsbD_top_canonicalFermatWord_iff W v).mp hvW
      have hv1 : v = -1 := by
        rw [← ZMod.natCast_zmod_val v, hvv, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_neg_one_zmod]
      rw [ite_eq_right huW, ite_eq_left hvW, hv1, mul_neg_one]
    · have hv_strict : v.val < 2 ^ W := by
        have := v.val_lt
        have hne : v.val ≠ 2 ^ W := fun h => hvW ((getLsbD_top_canonicalFermatWord_iff W v).mpr h)
        omega
      rw [ite_eq_right huW, ite_eq_right hvW]
      exact hw hu_strict hv_strict

/-- Transform length `R = 2 ^ k` is strictly smaller than `2 ^ b` for `N ≥ 4`. -/
private theorem fermatStage_R_lt_two_pow_limbWidth {N : ℕ} (hN : 4 ≤ N) :
    let p := FermatStageParams.ofExp N
    2 ^ p.fftLogLen < 2 ^ (2 ^ p.limbLogWidth) := by
  have hpow : ∀ t, 2 ≤ t → t + 2 ≤ 2 ^ t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ iht => rw [pow_succ]; omega
  have hβ : 2 ≤ (FermatStageParams.ofExp N).limbLogWidth := by
    dsimp only [FermatStageParams.ofExp]; omega
  have := hpow _ hβ
  exact Nat.pow_lt_pow_right (by norm_num)
    (by dsimp only [FermatStageParams.ofExp] at this ⊢; omega)

/-- Combine a strict-input Fermat product wire vector `recomb` with top-bit negation multiplexers to
obtain `canonicalFermatWord W (u x * v x)` on all inputs in `22 * W + 22` `B₂` gates. -/
private theorem synthesis_b2_fermatTopMux {n W : ℕ} {s : Set (BooleanFunction n)}
    (u v : BitString n → ZMod (2 ^ W + 1)) (recomb : BitString n → BitVec (W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord W (v x)) ⊆ s)
    (hrec : wordWires recomb ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s)
    (hstrict : ∀ x, (u x).val < 2 ^ W → (v x).val < 2 ^ W →
      recomb x = canonicalFermatWord W (u x * v x)) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (u x * v x)) (22 * W + 22) := by
  have hNegs := (synthesis_b2_fermatNeg u hu hF hT).union (synthesis_b2_fermatNeg v hv hF hT)
  let s1 := s ∪ (wordWires (fun x => canonicalFermatWord W (-u x)) ∪
    wordWires (fun x => canonicalFermatWord W (-v x)))
  let uTop : BooleanFunction n := fun x => (canonicalFermatWord W (u x)).getLsbD W
  let vTop : BooleanFunction n := fun x => (canonicalFermatWord W (v x)).getLsbD W
  have hMux1 := synthesis_b2_word_mux (s := s1) vTop
    (fun x => canonicalFermatWord W (-u x)) recomb
    (Set.mem_union_left _ (hv ⟨⟨W, by omega⟩, rfl⟩))
    (Set.subset_union_left.trans Set.subset_union_right)
    (hrec.trans Set.subset_union_left)
  have hMux2 := synthesis_b2_word_mux
    (s := s1 ∪ wordWires fun x => if vTop x then canonicalFermatWord W (-u x) else recomb x)
    uTop (fun x => canonicalFermatWord W (-v x))
    (fun x => if vTop x then canonicalFermatWord W (-u x) else recomb x)
    (Set.mem_union_left _ (Set.mem_union_left _ (hu ⟨⟨W, by omega⟩, rfl⟩)))
    ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_left)
    Set.subset_union_right
  refine (hNegs.trans (hMux1.trans hMux2)).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w : BitVec (W + 1) => w.getLsbD i.val)
    (fermatMul_topMux_eq (u x) (v x) (recomb x) (hstrict x))⟩

/-- Zero-gate limb extraction: `b`-bit slices of a `W`-bit canonical Fermat word, lifted into
`ZMod (2 ^ m + 1)` when `b ≤ m`, already live in `s ∪ {false}`. -/
private theorem vecFermatWires_limbs_subset {n R b m W : ℕ} (hbm : b ≤ m)
    {s : Set (BooleanFunction n)} (u : BitString n → ZMod (2 ^ W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) :
    let uLimb : Fin R → BitString n → BitVec b :=
      fun i x => ((canonicalFermatWord W (u x)) >>> (i.val * b)).setWidth b
    (∀ i, wordWires (uLimb i) ⊆ s) ∧
      vecFermatWires (fun i x => ((uLimb i x).toNat : ZMod (2 ^ m + 1))) ⊆ s := by
  intro uLimb
  have huLimb : ∀ i, wordWires (uLimb i) ⊆ s := fun i =>
    wordWires_setWidth_subset (wordWires_ushiftRight_subset hu hF) hF
  refine ⟨huLimb, Set.iUnion_subset fun i => ?_⟩
  simp_rw [show ∀ x, canonicalFermatWord m ((uLimb i x).toNat : ZMod (2 ^ m + 1)) =
      (uLimb i x).setWidth (m + 1) from fun x => canonicalFermatWord_of_lt _
        (lt_of_lt_of_le (uLimb i x).isLt (Nat.pow_le_pow_right (by norm_num) hbm))]
  exact wordWires_setWidth_subset (huLimb i) hF

/-- Self-similar recursive Schönhage–Strassen `B₂` synthesis in `ZMod (2 ^ (2 ^ N) + 1)` using at
most `ssFermatGates N` `B₂` gates (assuming `false, true ∈ s`). -/
private theorem synthesis_b2_fermatMul (N : ℕ) :
    ∀ {n : ℕ} {s : Set (BooleanFunction n)}
      (u v : BitString n → ZMod (2 ^ (2 ^ N) + 1)),
      wordWires (fun x => canonicalFermatWord (2 ^ N) (u x)) ⊆ s →
      wordWires (fun x => canonicalFermatWord (2 ^ N) (v x)) ⊆ s →
      (fun _ => false) ∈ s → (fun _ => true) ∈ s →
      Synthesis B2Interp s
        (wordWires fun x => canonicalFermatWord (2 ^ N) (u x * v x))
        (ssFermatGates N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n s u v hu hv hF hT
  rcases Nat.lt_or_ge N 4 with hN4 | hN4
  · exact synthesis_b2_fermatMul_base hN4 u v hu hv hF hT
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 4 := ⟨N - 4, by omega⟩
    let p := FermatStageParams.ofExp (N' + 4)
    let k := p.fftLogLen
    let β := p.limbLogWidth
    let μ := p.subFermatExp
    let R := 2 ^ k
    let b := 2 ^ β
    let m := 2 ^ μ
    let W := 2 ^ (N' + 4)
    let d := k + 2
    have hμ_lt : μ < N' + 4 := by dsimp only [μ, p, FermatStageParams.ofExp]; omega
    have hk_ge2 : 2 ≤ k := by dsimp only [k, p, FermatStageParams.ofExp]; omega
    have hβ_ge2 : 2 ≤ β := by dsimp only [β, p, FermatStageParams.ofExp]; omega
    have hk_le_μ : k ≤ μ := by dsimp only [k, μ, p, FermatStageParams.ofExp]; omega
    have hRb : R * b = W := FermatStageParams.transformLen_mul_limbWidth (N' + 4)
    have hm_eq : m = 2 * b := by simp only [m, b, μ, β, p, FermatStageParams.ofExp, pow_succ']
    have he_eq : 2 ^ (μ - k) * R = m := by simp only [R, m, ← pow_add, Nat.sub_add_cancel hk_le_μ]
    have hd_le_m : d ≤ m := by
      simpa only [d, k, m, μ, p] using
        FermatStageParams.modPowBits_le_subFermatWidth (N := N' + 4) (by omega)
    let aLimb : Fin R → BitString n → BitVec b :=
      fun i x => ((canonicalFermatWord W (u x)) >>> (i.val * b)).setWidth b
    let bLimb : Fin R → BitString n → BitVec b :=
      fun j x => ((canonicalFermatWord W (v x)) >>> (j.val * b)).setWidth b
    obtain ⟨haLimb, haZ_w⟩ := vecFermatWires_limbs_subset (R := R) (b := b) (m := m) (by omega)
      u hu hF
    obtain ⟨hbLimb, hbZ_w⟩ := vecFermatWires_limbs_subset (R := R) (b := b) (m := m) (by omega)
      v hv hF
    let aZ : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun i x => ((aLimb i x).toNat : ZMod (2 ^ m + 1))
    let bZ : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => ((bLimb j x).toNat : ZMod (2 ^ m + 1))
    let yVec : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun r x => Cslib.negacyclicMul (fun i => aZ i x) (fun j => bZ j x) r
    let cInt : Fin R → BitString n → ℤ := fun r x =>
      Cslib.negacyclicMul (fun i => ((aLimb i x).toNat : ℤ)) (fun j => ((bLimb j x).toNat : ℤ)) r
    let zWord : Fin R → BitString n → BitVec d :=
      fun r x => BitVec.ofNat d ((cInt r x : ZMod (2 ^ d))).val
    have hFermatConv := synthesis_b2_fermatNegacyclicMul Nat.one_le_two_pow (by omega) (by omega)
      he_eq (fun u' v' hu' hv' hF' hT' => ih μ hμ_lt u' v' hu' hv' hF' hT') aZ bZ haZ_w hbZ_w hF hT
    have hMod2Conv := synthesis_b2_modPow2NegacyclicMul aLimb bLimb haLimb hbLimb hF hT
    have hGarner := synthesis_b2_garnerStage
      (s := s ∪ (vecFermatWires yVec ∪ ⋃ r : Fin R, wordWires (zWord r))) yVec zWord
      (fun r => (Set.subset_iUnion (fun j => wordWires fun x => canonicalFermatWord m (yVec j x)) r)
        |>.trans (Set.subset_union_left.trans Set.subset_union_right))
      (fun r => (Set.subset_iUnion (fun j => wordWires (zWord j)) r)
        |>.trans (Set.subset_union_right.trans Set.subset_union_right))
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    let δWord : Fin R → BitString n → BitVec d :=
      fun r x => zWord r x - (canonicalFermatWord m (yVec r x)).setWidth d
    let posWord : Fin R → BitString n → BitVec d :=
      fun r x => if !(δWord r x).getLsbD (k + 1) then δWord r x else 0
    let negWord : Fin R → BitString n → BitVec d :=
      fun r x => if (δWord r x).getLsbD (k + 1) then (0 : BitVec d) - δWord r x else 0
    let s2 := s ∪ ((vecFermatWires yVec ∪ ⋃ r : Fin R, wordWires (zWord r)) ∪
      ⋃ r : Fin R, wordWires (posWord r) ∪ wordWires (negWord r))
    have hC5 := synthesis_b2_fermatRecombine (s := s2) hRb Nat.one_le_two_pow yVec posWord negWord
      (fun r => ((Set.subset_iUnion
          (fun j => wordWires fun x => canonicalFermatWord m (yVec j x)) r).trans
        Set.subset_union_left).trans (Set.subset_union_left.trans Set.subset_union_right))
      (fun r => (Set.subset_union_left.trans
        (Set.subset_iUnion (fun j => wordWires (posWord j) ∪ wordWires (negWord j)) r)).trans
        (Set.subset_union_right.trans Set.subset_union_right))
      (fun r => (Set.subset_union_right.trans
        (Set.subset_iUnion (fun j => wordWires (posWord j) ∪ wordWires (negWord j)) r)).trans
        (Set.subset_union_right.trans Set.subset_union_right))
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    let recomb : BitString n → BitVec (W + 1) := fun x => canonicalFermatWord W
      (fermatRecombineVal hRb (fun r => yVec r x) (fun r => posWord r x) (fun r => negWord r x))
    have hTopMux := synthesis_b2_fermatTopMux (s := s2 ∪ wordWires recomb) u v recomb
      ((hu.trans Set.subset_union_left).trans Set.subset_union_left)
      ((hv.trans Set.subset_union_left).trans Set.subset_union_left)
      Set.subset_union_right (Set.mem_union_left _ (Set.mem_union_left _ hF))
      (Set.mem_union_left _ (Set.mem_union_left _ hT))
      fun x hu_s hv_s => congrArg (canonicalFermatWord W) <|
        fermatRecombine_eq_mul hk_ge2
          (le_trans (by decide) (Nat.pow_le_pow_right (by norm_num) hβ_ge2)) hRb hm_eq
          (fermatStage_R_lt_two_pow_limbWidth (by omega))
          (FermatStageParams.garner_fermat_mod_pow_two_eq_one (N := N' + 4) (by omega))
          (u x) (v x) hu_s hv_s
    refine (((hFermatConv.union hMod2Conv).comp hGarner).trans (hC5.trans hTopMux)).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    rw [ssFermatGates]
    simp only [fermatButterflyGateBudget]
    have hRd_le : 20 * R * d ≤ 40 * W :=
      (Nat.mul_le_mul_left _ (hm_eq ▸ hd_le_m)).trans (by rw [← hRb]; linarith)
    have h120 : 120 * k * R * (m + 1) = 3 * k * R * (40 * (m + 1)) := by ring
    dsimp only [k, β, μ, R, b, m, W, d, p] at hRd_le h120 ⊢
    linarith [hRd_le, h120]

/-- Canonicalize an arbitrary `(W + 1)`-bit wire vector (`1 ≤ W`) into `canonicalFermatWord W`
modulo `2 ^ W + 1` in `8 * W + 9` `B₂` gates. -/
private theorem synthesis_b2_fermatCanonRed {n W : ℕ} (hW : 1 ≤ W) {s : Set (BooleanFunction n)}
    (z : BitString n → BitString (W + 1))
    (hz : wordWires (fun x => BitString.equivBitVec (z x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (fermatWordMod W (z x))) (8 * W + 9) := by
  let U : BitString n → BitVec (W + 1) := fun x => BitString.equivBitVec (z x)
  let M : BitVec (W + 1) := BitVec.ofNat (W + 1) (2 ^ W + 1)
  have hsub := synthesis_b2_word_sub_const_ult U M hz hF hT
  have hmux := synthesis_b2_word_mux
    (s := s ∪ (wordWires (fun x => U x - M) ∪ {fun x => (U x).ult M}))
    (fun x => (U x).ult M) U (fun x => U x - M)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (hz.trans Set.subset_union_left) (Set.subset_union_left.trans Set.subset_union_right)
  refine (hsub.trans hmux).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => congrArg (fun w : BitVec (W + 1) => w.getLsbD i.val) ?_⟩
  have hMlt : 2 ^ W + 1 < 2 ^ (W + 1) := by
    rw [pow_succ]
    have : 2 ≤ 2 ^ W := (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by norm_num) hW
    omega
  have hM : M.toNat = 2 ^ W + 1 := by simp only [M, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMlt]
  have hz_lt : (U x).toNat < 2 ^ (W + 1) := (U x).isLt
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  unfold fermatWordMod
  rw [ZMod.val_natCast, ← BitString.toNat_equivBitVec_eq_equivFin (z x)]
  by_cases hlt : (U x).toNat < 2 ^ W + 1
  · have hult : (U x).ult M = true := by
      rw [BitVec.ult, hM]
      exact decide_eq_true hlt
    simp only [hult, ↓reduceIte]
    exact (Nat.mod_eq_of_lt hlt).symm
  · have hult : (U x).ult M = false := by
      rw [BitVec.ult, hM]
      exact decide_eq_false hlt
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, hM]
    have hpow : 2 ^ (W + 1) = 2 ^ W + 2 ^ W := by
      rw [pow_succ]
      omega
    have hsub_lt : (U x).toNat - (2 ^ W + 1) < 2 ^ W + 1 := by omega
    rw [show 2 ^ (W + 1) - (2 ^ W + 1) + (U x).toNat =
        ((U x).toNat - (2 ^ W + 1)) + 2 ^ (W + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    conv_rhs => rw [show (U x).toNat = ((U x).toNat - (2 ^ W + 1)) + (2 ^ W + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]

/-- Explicit `B₂` self-similar recursive Schönhage–Strassen circuit multiplying arbitrary
`(2 ^ N + 1)`-bit inputs in `ZMod (2 ^ (2 ^ N) + 1)` in at most `ssFermatGates N + 16 * 2 ^ N + 20`
gates (canonicalizing both inputs in `≤ 16 * 2 ^ N + 18` gates before running `fermatMulSSB2`). -/
theorem exists_b2Circuit_fermatMul (N : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((2 ^ N + 1) + (2 ^ N + 1)) (2 ^ N + 1),
      c.Computes B2Interp
        (fun uv => canonicalFermatBits (2 ^ N)
          (fermatWordMod (2 ^ N) (BitString.fstBits uv) *
           fermatWordMod (2 ^ N) (BitString.sndBits uv))) ∧
      c.size ≤ ssFermatGates N + 16 * 2 ^ N + 20 := by
  let W := 2 ^ N
  let u : BitString ((W + 1) + (W + 1)) → ZMod (2 ^ W + 1) :=
    fun uv => fermatWordMod W (BitString.fstBits uv)
  let v : BitString ((W + 1) + (W + 1)) → ZMod (2 ^ W + 1) :=
    fun uv => fermatWordMod W (BitString.sndBits uv)
  have hFT : Synthesis B2Interp (inputs ((W + 1) + (W + 1)))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let s0 := inputs ((W + 1) + (W + 1)) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hRedU := synthesis_b2_fermatCanonRed (W := W) Nat.one_le_two_pow BitString.fstBits
    (wordWires_fstBits_subset (W + 1) Set.subset_union_left) hF0 hT0
  have hRedV := synthesis_b2_fermatCanonRed (W := W) Nat.one_le_two_pow BitString.sndBits
    (wordWires_sndBits_subset (W + 1) Set.subset_union_left) hF0 hT0
  have hMul := hFT.trans ((hRedU.union hRedV).trans (synthesis_b2_fermatMul N u v
    (Set.subset_union_left.trans Set.subset_union_right)
    (Set.subset_union_right.trans Set.subset_union_right)
    (Set.mem_union_left _ hF0) (Set.mem_union_left _ hT0)))
  have hOut : Synthesis B2Interp (inputs ((W + 1) + (W + 1)))
      (Set.range fun j : Fin (W + 1) => fun uv => canonicalFermatBits W (u uv * v uv) j)
      (ssFermatGates N + 16 * W + 20) := by
    refine hMul.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun uv => getLsbD_canonicalFermatWord W (u uv * v uv) j⟩
  exact hOut.exists_circuit_outputs (m := W + 1)

/-! ### 7. Closed-form `O(w log₂ w log₂ log₂ w)` gate bounds and Karatsuba separation -/

/-- Pure-`ℕ` exponential domination `8 * (3 * k + 4) ^ 2 * 3 ^ k ≤ 690 * 4 ^ k` for all `k : ℕ`. -/
private theorem kronecker_karatsuba_ratio (k : ℕ) :
    8 * (3 * k + 4) ^ 2 * 3 ^ k ≤ 690 * 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 6 with hk6 | hk6
    · interval_cases k <;> decide
    · have hstep : 3 * (3 * (k + 1) + 4) ^ 2 ≤ 4 * (3 * k + 4) ^ 2 := by nlinarith
      calc 8 * (3 * (k + 1) + 4) ^ 2 * 3 ^ (k + 1)
          = 8 * (3 * (3 * (k + 1) + 4) ^ 2) * 3 ^ k := by rw [pow_succ]; ring
        _ ≤ 8 * (4 * (3 * k + 4) ^ 2) * 3 ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hstep)
        _ = 4 * (8 * (3 * k + 4) ^ 2 * 3 ^ k) := by ring
        _ ≤ 4 * (690 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
        _ = 690 * 4 ^ (k + 1) := by rw [pow_succ]; ring

/-- Bound on `Karatsuba.gates (2 ^ k * (3 * k + 4))` at stage `N`:
`Karatsuba.gates (2 ^ ((N + 1) / 2) * (3 * ((N + 1) / 2) + 4)) ≤ 289110 * 2 ^ N`. -/
private theorem karatsuba_packWidth_le (N : ℕ) :
    Karatsuba.gates (2 ^ ((N + 1) / 2) * (3 * ((N + 1) / 2) + 4)) ≤ 289110 * 2 ^ N := by
  set k := (N + 1) / 2
  set y := 3 * k + 4
  have hy_pos : 0 < y := by omega
  have hclog_mul : Nat.clog 2 (2 ^ k * y) ≤ k + Nat.clog 2 y := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
    exact Nat.mul_le_mul_left (2 ^ k) (Nat.le_pow_clog (by decide) y)
  have h3_clog_y : 3 ^ Nat.clog 2 y ≤ 4 * y ^ 2 := by
    have h1 : 3 ^ Nat.clog 2 y ≤ 4 ^ Nat.clog 2 y := Nat.pow_le_pow_left (by decide) _
    have h2 : 4 ^ Nat.clog 2 y = (2 ^ Nat.clog 2 y) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
    have h3 : 2 ^ Nat.clog 2 y ≤ 2 * y := by
      rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · omega
      · have hlt := Nat.pow_pred_clog_lt_self 2 hy2
        rw [Nat.pred_eq_sub_one] at hlt
        have hpos : 0 < Nat.clog 2 y := Nat.clog_pos (by decide) hy2
        have : 2 ^ Nat.clog 2 y = 2 * 2 ^ (Nat.clog 2 y - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        omega
    have h4 : (2 ^ Nat.clog 2 y) ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith
  have h4k_le : 4 ^ k ≤ 2 * 2 ^ N := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkar := Karatsuba.gates_le_pow_clog (2 ^ k * y)
  have h3pow : 3 ^ Nat.clog 2 (2 ^ k * y) ≤ 3 ^ k * (4 * y ^ 2) :=
    (Nat.pow_le_pow_right (by norm_num) hclog_mul).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_left (3 ^ k) h3_clog_y)
  have hratio := kronecker_karatsuba_ratio k
  have h8 : 2 * (3 ^ k * (4 * y ^ 2)) ≤ 690 * (2 * 2 ^ N) := by
    calc 2 * (3 ^ k * (4 * y ^ 2)) = 8 * (3 * k + 4) ^ 2 * 3 ^ k := by ring
      _ ≤ 690 * 4 ^ k := hratio
      _ ≤ 690 * (2 * 2 ^ N) := Nat.mul_le_mul_left 690 h4k_le
  have h690 : 3 ^ Nat.clog 2 (2 ^ k * y) ≤ 690 * 2 ^ N := by omega
  calc Karatsuba.gates (2 ^ k * y) ≤ 419 * 3 ^ Nat.clog 2 (2 ^ k * y) := hkar
    _ ≤ 419 * (690 * 2 ^ N) := Nat.mul_le_mul_left 419 h690
    _ = 289110 * 2 ^ N := by ring

/-- Exact shifted-halving inductive invariant for `N ≥ 3`:
`ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1)`. -/
private theorem ssFermatGates_le_shifted {N : ℕ} (hN : 3 ≤ N) :
    ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_or_lt_of_le hN with rfl | hN4
  · -- Base case `N = 3`: `ssFermatGates 3 = Karatsuba.gates 9 + 251 = 21286 ≤ 150000 * 8 * 1 * 1`.
    have hkar : Karatsuba.gates 9 ≤ 419 * 3 ^ Nat.clog 2 9 := Karatsuba.gates_le_pow_clog 9
    have hclog : Nat.clog 2 9 = 4 := by decide
    have h81 : 419 * 3 ^ 4 = 33939 := by decide
    rw [hclog, h81] at hkar
    rw [ssFermatGates]
    have hlog1 : Nat.log 2 1 = 0 := by decide
    rw [show 3 - 2 = 1 by decide, hlog1]
    have hpow8 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [hpow8]
    linarith
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 4 := ⟨N - 4, by omega⟩
    let p := FermatStageParams.ofExp (N' + 4)
    let k := p.fftLogLen
    let μ := p.subFermatExp
    let R := 2 ^ k
    let m := 2 ^ μ
    have hμ_ge3 : 3 ≤ μ := by dsimp only [μ, p, FermatStageParams.ofExp]; omega
    have hμ_lt : μ < N' + 4 := by dsimp only [μ, p, FermatStageParams.ofExp]; omega
    have hih := ih μ hμ_lt hμ_ge3
    have hμ_sub : μ - 2 = (N' + 4 - 2) / 2 :=
      FermatStageParams.subFermatExp_sub_two (N' + 4) (by omega)
    have hRm : R * m = 2 * 2 ^ (N' + 4) := by
      dsimp only [R, m, k, μ, p, FermatStageParams.ofExp]
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    have hlog_step : Nat.log 2 ((N' + 4 - 2) / 2) + 1 = Nat.log 2 (N' + 4 - 2) := by
      have hge2 : 2 ≤ N' + 4 - 2 := by omega
      rw [Nat.log_div_base]
      have hpos : 1 ≤ Nat.log 2 (N' + 4 - 2) := by
        rw [Nat.le_log_iff_pow_le (by decide) (by omega), pow_one]; exact hge2
      omega
    have hrec : R * ssFermatGates μ ≤
        150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) := by
      have h1 : R * ssFermatGates μ ≤
          R * (150000 * m * (μ - 2) * (Nat.log 2 (μ - 2) + 1)) :=
        Nat.mul_le_mul_left R hih
      rw [hμ_sub, hlog_step] at h1
      have h2 : 2 * ((N' + 4 - 2) / 2) ≤ N' + 4 - 2 := by omega
      calc R * ssFermatGates μ
          ≤ 150000 * (R * m) * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2) := by
            linarith only [h1, show R * (150000 * m * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2)) =
              150000 * (R * m) * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2) by ring]
        _ = 150000 * 2 ^ (N' + 4) * (2 * ((N' + 4 - 2) / 2)) * Nat.log 2 (N' + 4 - 2) := by
            rw [hRm]; ring
        _ ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    have hbutt : 3 * k * R * fermatButterflyGateBudget m ≤
        960 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
      have hm1 : m + 1 ≤ 2 * m := by
        have : 1 ≤ m := Nat.one_le_two_pow; omega
      have hk_le : k ≤ 2 * (N' + 4 - 2) := by
        dsimp only [k, p, FermatStageParams.ofExp]; omega
      calc 3 * k * R * fermatButterflyGateBudget m
          = 120 * k * (R * (m + 1)) := by simp only [fermatButterflyGateBudget]; ring
        _ ≤ 120 * k * (R * (2 * m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R hm1)
        _ = 240 * (R * m) * k := by ring
        _ = 480 * 2 ^ (N' + 4) * k := by rw [hRm]; ring
        _ ≤ 480 * 2 ^ (N' + 4) * (2 * (N' + 4 - 2)) := Nat.mul_le_mul_left _ hk_le
        _ = 960 * 2 ^ (N' + 4) * (N' + 4 - 2) := by ring
    have hkar : Karatsuba.gates (R * (3 * k + 4)) ≤ 144555 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
      have h1 := karatsuba_packWidth_le (N' + 4)
      have h2 : 2 ≤ N' + 4 - 2 := by omega
      calc Karatsuba.gates (R * (3 * k + 4)) ≤ 289110 * 2 ^ (N' + 4) := h1
        _ = 144555 * 2 ^ (N' + 4) * 2 := by ring
        _ ≤ 144555 * 2 ^ (N' + 4) * (N' + 4 - 2) := Nat.mul_le_mul_left _ h2
    have hlin : 170 * (2 ^ (N' + 4) + 1) ≤ 170 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
      have hpow : 1 ≤ 2 ^ (N' + 4) := Nat.one_le_two_pow
      have h2 : 2 ≤ N' + 4 - 2 := by omega
      calc 170 * (2 ^ (N' + 4) + 1) ≤ 170 * (2 ^ (N' + 4) * 2) := by omega
        _ = 170 * 2 ^ (N' + 4) * 2 := by ring
        _ ≤ 170 * 2 ^ (N' + 4) * (N' + 4 - 2) := Nat.mul_le_mul_left _ h2
    rw [ssFermatGates]
    calc R * ssFermatGates μ + 3 * k * R * fermatButterflyGateBudget m +
            Karatsuba.gates (R * (3 * k + 4)) + 170 * (2 ^ (N' + 4) + 1)
        ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) +
            (960 + 144555 + 170) * 2 ^ (N' + 4) * (N' + 4 - 2) := by
          linarith only [hrec, hbutt, hkar, hlin]
      _ ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) +
            150000 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
          gcongr; norm_num
      _ = 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * (Nat.log 2 (N' + 4 - 2) + 1) := by ring

/-- Closed-form `O(2 ^ N * N * log₂ N)` bound on `ssFermatGates N` for all `N : ℕ`. -/
theorem ssFermatGates_le_mul_log (N : ℕ) :
    ssFermatGates N ≤ 150000 * 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) := by
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2) with rfl | rfl | rfl
    · have h := Karatsuba.gates_le_pow_clog 2
      have hc : Nat.clog 2 2 = 1 := by decide
      rw [hc] at h
      rw [ssFermatGates]
      have h1 : Nat.clog 2 1 = 0 := by decide
      rw [h1]; omega
    · have h := Karatsuba.gates_le_pow_clog 3
      have hc : Nat.clog 2 3 = 2 := by decide
      rw [hc] at h
      rw [ssFermatGates]
      have h1 : Nat.clog 2 2 = 1 := by decide
      rw [h1]; omega
    · have h := Karatsuba.gates_le_pow_clog 5
      have hc : Nat.clog 2 5 = 3 := by decide
      rw [hc] at h
      rw [ssFermatGates]
      have h1 : Nat.clog 2 3 = 2 := by decide
      rw [h1]; omega
  · have hsh := ssFermatGates_le_shifted hN3
    have hlog_le : Nat.log 2 (N - 2) ≤ Nat.clog 2 (N + 1) :=
      (Nat.log_le_clog 2 (N - 2)).trans (Nat.clog_mono_right 2 (by omega))
    calc ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1) := hsh
      _ ≤ 150000 * 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) := by gcongr; omega

/-- Pure-`ℕ` gate bound converting `2 + ssFermatGates (Nat.clog 2 (2 * max w 1))` to
`600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) * (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)`. -/
private theorem ssFermatGates_mulBits_bound (w : ℕ) :
    2 + ssFermatGates (Nat.clog 2 (2 * max w 1)) ≤
      600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  let N := Nat.clog 2 (2 * max w 1)
  let W := 2 ^ N
  have hW_lt : W < 4 * (w + 1) := by
    have hgt1 : 1 < 2 * max w 1 := by omega
    have hpos : 0 < N := Nat.clog_pos (by decide) hgt1
    have hprev : 2 ^ (N - 1) < 2 * max w 1 := by
      have := Nat.pow_pred_clog_lt_self 2 hgt1
      rwa [Nat.pred_eq_sub_one] at this
    have hW_eq : W = 2 * 2 ^ (N - 1) := by
      simp only [W]
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  have hN_le : N ≤ Nat.clog 2 (w + 2) + 1 := by
    calc N ≤ Nat.clog 2 (2 * (w + 2)) := Nat.clog_mono_right 2 (by omega)
      _ ≤ Nat.clog 2 (w + 2) + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · have hlog1 : 1 ≤ Nat.clog 2 (w + 2) := Nat.clog_pos (by decide) (by omega)
    have hlog2 : 2 ≤ Nat.clog 2 (Nat.clog 2 (w + 2) + 2) :=
      le_trans (by decide : 2 ≤ Nat.clog 2 3) (Nat.clog_mono_right 2 (by omega))
    have hss_small : ssFermatGates N ≤ 11460 := by
      interval_cases hN : N
      · rw [ssFermatGates]
        have := Karatsuba.gates_le_pow_clog 2
        have hc : Nat.clog 2 2 = 1 := by decide
        rw [hc] at this
        omega
      · rw [ssFermatGates]
        have := Karatsuba.gates_le_pow_clog 3
        have hc : Nat.clog 2 3 = 2 := by decide
        rw [hc] at this
        omega
      · rw [ssFermatGates]
        have := Karatsuba.gates_le_pow_clog 5
        have hc : Nat.clog 2 5 = 3 := by decide
        rw [hc] at this
        omega
    calc 2 + ssFermatGates N ≤ 11462 := by omega
      _ ≤ 600002 * 1 * (1 + 1) * (2 + 1) := by decide
      _ ≤ 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
          gcongr
          omega
  · have hsh := ssFermatGates_le_shifted hN3
    have hN2 : N - 2 ≤ Nat.clog 2 (w + 2) + 1 := by omega
    have hlog2 : Nat.log 2 (N - 2) ≤ Nat.clog 2 (Nat.clog 2 (w + 2) + 2) :=
      (Nat.log_le_clog 2 (N - 2)).trans (Nat.clog_mono_right 2 (by omega))
    have h1 : 1 ≤ (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos w) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hW_le : W ≤ 4 * (w + 1) := hW_lt.le
    calc 2 + ssFermatGates N
        ≤ 2 + 150000 * W * (N - 2) * (Nat.log 2 (N - 2) + 1) := Nat.add_le_add_left hsh 2
      _ ≤ 2 + 150000 * (4 * (w + 1)) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by gcongr
      _ = 2 + 600000 * ((w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)) := by ring
      _ ≤ 600002 * ((w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)) := by omega
      _ = 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by ring

/-- **Unconditional explicit `B₂` Schönhage–Strassen upper bound for `mulBits w`**
[SchonhageStrassen1971], [vonZurGathenGerhard2013]:
for every operand bit-width `w : ℕ`, there exists an explicit fan-in-2 circuit
`c : Circuit (fullSignature 2 Bool) (w + w) (w + w)` computing `Cslib.Circuits.Boolean.mulBits w`
in at most `600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) * (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)`
`B₂` gates, strictly improving `Karatsuba.complexity_mulBits_le_rpow` (`O(w ^ log₂ 3)`)
asymptotically. -/
theorem exists_b2Circuit_mulBits_nlogn_loglogn (w : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (w + w) (w + w),
      c.Computes B2Interp (Cslib.Circuits.Boolean.mulBits w) ∧
      c.size ≤ 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  let N := Nat.clog 2 (2 * max w 1)
  let W := 2 ^ N
  have h2w_le_W : 2 * w ≤ W :=
    (Nat.mul_le_mul_left 2 (le_max_left w 1)).trans (Nat.le_pow_clog (by decide) _)
  let A : BitString (w + w) → BitVec w := fun x => BitString.equivBitVec (BitString.fstBits x)
  let B : BitString (w + w) → BitVec w := fun x => BitString.equivBitVec (BitString.sndBits x)
  let uZ : BitString (w + w) → ZMod (2 ^ W + 1) := fun x => ((A x).toNat : ZMod (2 ^ W + 1))
  let vZ : BitString (w + w) → ZMod (2 ^ W + 1) := fun x => ((B x).toNat : ZMod (2 ^ W + 1))
  have hFT : Synthesis B2Interp (inputs (w + w)) ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let s0 := inputs (w + w) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hF0 : (fun _ => false) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hT0 : (fun _ => true) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hu0 : wordWires (fun x => canonicalFermatWord W (uZ x)) ⊆ s0 := by
    simp_rw [show ∀ x, canonicalFermatWord W (uZ x) = (A x).setWidth (W + 1) from fun x =>
      canonicalFermatWord_of_lt _
        (lt_of_lt_of_le (A x).isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact wordWires_setWidth_subset (wordWires_fstBits_subset w Set.subset_union_left) hF0
  have hv0 : wordWires (fun x => canonicalFermatWord W (vZ x)) ⊆ s0 := by
    simp_rw [show ∀ x, canonicalFermatWord W (vZ x) = (B x).setWidth (W + 1) from fun x =>
      canonicalFermatWord_of_lt _
        (lt_of_lt_of_le (B x).isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact wordWires_setWidth_subset (wordWires_sndBits_subset w Set.subset_union_left) hF0
  have hMul := hFT.trans (synthesis_b2_fermatMul N uZ vZ hu0 hv0 hF0 hT0)
  have hProj : Synthesis B2Interp (inputs (w + w))
      (Set.range fun j : Fin (w + w) => fun x => mulBits w x j) (2 + ssFermatGates N) := by
    refine hMul.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.val, by omega⟩, funext fun x => ?_⟩
    have hprod_lt : (A x).toNat * (B x).toNat < 2 ^ W := by
      have h1 : (A x).toNat * (B x).toNat < 2 ^ (w + w) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' (A x).isLt (B x).isLt
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hz_val : (uZ x * vZ x).val = (A x).toNat * (B x).toNat := by
      simp only [uZ, vZ, ← Nat.cast_mul, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hprod_lt)
    dsimp only
    rw [← BitVec.testBit_toNat, toNat_canonicalFermatWord, hz_val]
    simp only [mulBits, A, B, BitString.toNat_equivBitVec_eq_equivFin]
  obtain ⟨c, hc, hsz⟩ := hProj.exists_circuit_outputs (m := w + w)
  exact ⟨c, hc, hsz.trans (ssFermatGates_mulBits_bound w)⟩

/-- Circuit complexity corollary over the canonical binary full basis `B₂`:
`complexity B2Interp (mulBits w) = O(w log₂ w log₂ log₂ w)`. -/
theorem complexity_mulBits_b2_le_nlogn_loglogn (w : ℕ) :
    complexity B2Interp (Cslib.Circuits.Boolean.mulBits w) ≤
      600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  obtain ⟨c, hc, hsz⟩ := exists_b2Circuit_mulBits_nlogn_loglogn w
  exact (complexity_le_of_computes c hc).trans hsz

/-- Eventual square-root domination: for any `M : ℕ`, `(M * (clog₂ (w + 2) + 2)^2)^2 < w`
for all sufficiently large `w`. -/
private theorem exists_mul_clog_sq_lt_sqrt (M : ℕ) :
    ∃ w₀ : ℕ, 0 < w₀ ∧ ∀ w ≥ w₀, (M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 < w := by
  obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 2 3 4 (K := (M : ℝ) ^ 2 + 1)
      (by positivity) one_pos
  refine ⟨max w₀ 1, by omega, fun w hw => ?_⟩
  have hdom := hw₀ w (le_of_max_le_left hw)
  rw [Real.rpow_one, Nat.cast_ofNat] at hdom
  have hclog : Nat.clog 2 (w + 2) ≤ Nat.log 2 (w + 2) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_pow_succ_log_self one_lt_two _).le
  have hbase : ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ≤ (Nat.log 2 (w + 2) : ℝ) + 3 := by
    exact_mod_cast (by omega : Nat.clog 2 (w + 2) + 2 ≤ Nat.log 2 (w + 2) + 3)
  have hpow : ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ^ 4 ≤ ((Nat.log 2 (w + 2) : ℝ) + 3) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbase 4
  have hpos : (0 : ℝ) < ((Nat.log 2 (w + 2) : ℝ) + 3) ^ 4 := by positivity
  have hreal : (((M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 : ℕ) : ℝ) < (w : ℝ) := by
    have hcast : (((M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 : ℕ) : ℝ) =
        (M : ℝ) ^ 2 * ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ^ 4 := by
      push_cast
      ring
    rw [hcast]
    linarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg (M : ℝ)), hdom, hpos]
  exact_mod_cast hreal

/-- **Unconditional asymptotic separation over Karatsuba (`O(w ^ log₂ 3)`):**
for every positive constant `ε > 0`, for all sufficiently large bit-widths `w`, the `B₂` circuit
complexity of `Cslib.Circuits.Boolean.mulBits w` is strictly less than `ε * w ^ (log₂ 3)`. -/
theorem b2_mulBits_strictly_beats_karatsuba_asymptotically {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀,
      (complexity B2Interp (Cslib.Circuits.Boolean.mulBits w) : ℝ) <
        ε * (w : ℝ) ^ Real.logb 2 3 := by
  have hlog3_gt : (3 / 2 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  obtain ⟨M, hM⟩ := exists_nat_gt (1200004 / ε)
  obtain ⟨w₀, hw₀_pos, hdom⟩ := exists_mul_clog_sq_lt_sqrt M
  refine ⟨w₀, fun w hw => ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le hw₀_pos hw
  have hw_real_pos : (0 : ℝ) < w := by exact_mod_cast hw_pos
  have hrpow : (w : ℝ) ^ (3 / 2 : ℝ) ≤ (w : ℝ) ^ Real.logb 2 3 :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw_pos) hlog3_gt.le
  set L := Nat.clog 2 (w + 2)
  have hcomp_nat : complexity B2Interp (mulBits w) ≤ 1200004 * w * (L + 2) ^ 2 := by
    have hclog2 : Nat.clog 2 (L + 2) + 1 ≤ L + 2 := by
      have hle : Nat.clog 2 (L + 2) ≤ L + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
        have := Nat.lt_two_pow_self (n := L + 1)
        omega
      omega
    calc complexity B2Interp (mulBits w)
        ≤ 600002 * (w + 1) * (L + 1) * (Nat.clog 2 (L + 2) + 1) :=
          complexity_mulBits_b2_le_nlogn_loglogn w
      _ ≤ 600002 * (2 * w) * (L + 2) * (L + 2) := by
          gcongr <;> omega
      _ = 1200004 * w * (L + 2) ^ 2 := by ring
  have hsqrt : ((M * (L + 2) ^ 2 : ℕ) : ℝ) < (w : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_r : (((M * (L + 2) ^ 2 : ℕ) : ℝ)) ^ (2 : ℕ) < (w : ℝ) := by
      exact_mod_cast hdom w hw
    have hw_half_sq : ((w : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (w : ℝ) := by
      rw [← Real.rpow_natCast ((w : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hw_real_pos.le]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [hw_half_sq]
      exact hsq_r)
  have hM_mul : (1200004 : ℝ) < ε * (M : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hM
  have hcomp_real : (complexity B2Interp (mulBits w) : ℝ) ≤
      1200004 * (w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcomp_nat
  have h32 : (w : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ) = (w : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (w : ℝ)]
    rw [← Real.rpow_add hw_real_pos]
    norm_num
  have hstep1 : (complexity B2Interp (mulBits w) : ℝ) < ε * (w : ℝ) ^ (3 / 2 : ℝ) := by
    have hL2_pos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc (complexity B2Interp (mulBits w) : ℝ)
        ≤ 1200004 * ((w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2) := by linarith
      _ < (ε * (M : ℝ)) * ((w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right hM_mul (mul_pos hw_real_pos hL2_pos)
      _ = (ε * (w : ℝ)) * ((M * (L + 2) ^ 2 : ℕ) : ℝ) := by
          push_cast
          ring
      _ < (ε * (w : ℝ)) * (w : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hsqrt (mul_pos hε hw_real_pos)
      _ = ε * (w : ℝ) ^ (3 / 2 : ℝ) := by rw [mul_assoc, h32]
  exact lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_left hrpow hε.le)

end Cslib.Circuits.Boolean.FermatNegacyclicB2
