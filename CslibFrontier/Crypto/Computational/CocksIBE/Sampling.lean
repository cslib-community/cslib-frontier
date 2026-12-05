/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.CocksIBE
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.DDGTree.Rejection
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Sampling and Jacobi-Mask Hiding for Cocks Quadratic-Residuosity IBE

Probabilistic mask sampling, unit-squaring laws, and exact branch-hiding lemmas supporting the
IND-CPA security proof of Clifford Cocks' quadratic-residuosity identity-based encryption scheme
(*An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA International Conference
on Cryptography and Coding, 2001):

* **Target Jacobi-sign unit sets (`expectedSign`, `jacobiSignSet`)**: maps `m : Bool` to `+1`
  (`false`) or `-1` (`true`) and partitions `(ZMod (d.p * d.q))ˣ` into equal halves
  `jacobiPosSet d.p d.q` and `jacobiNegSet d.p d.q` of size `(d.p - 1) * (d.q - 1) / 2`
  (`two_mul_card_jacobiSignSet`).
* **Capped strict-PPT Jacobi-sign sampler (`isJacobiSign`, `jacobiRejectionSpec`,
  `sampleJacobiSign`)**: draws `6 * (n + 1)` independent `(encNat N).length`-bit fair-coin blocks
  accepting residues `t < N` with `jacobiSym (t : ℤ) N = expectedSign m`, returning `1` on
  exhaustion. Each trial accepts with probability at least `1 / 8`, so `sampleJacobiSign` is
  uniform strict PPT (`isPPTOn_sampleJacobiSign`) and within `1 / 2 ^ (n + 1)` statistical distance
  (`CloseTo`) of the exact uniform law on `jacobiSignSet d.p d.q m` (`closeTo_sampleJacobiSign`).
* **Blum signed-squaring key law (`map_sq_uniform_units_eq`,
  `uniform_bool_signedSq_eq_jacobiPosSet`)**: on any Blum modulus `d`, squaring is 4-to-1 from
  `(ZMod (d.p * d.q))ˣ` onto `quadResidueSet d.p d.q`, and drawing a fair sign flip `usePos` with
  a uniform unit `r` makes `(if usePos then r ^ 2 else -(r ^ 2))` exactly uniform on
  `jacobiPosSet d.p d.q`.
* **Exact QNR-branch hiding (`idealEncryptBit`, `idealEncryptBit_eq_of_mem_positiveNonresidues`)**:
  when `a ∈ positiveNonresidues d.p d.q` (`QNR_N^{+1}`), `a` is nonsquare modulo both `d.p` and
  `d.q`. The CRT involution `t ↦ (a_p * t_p⁻¹, t_q)` maps `jacobiPosSet` bijectively onto
  `jacobiNegSet` while preserving `encryptBit a.val t = t + a * t⁻¹` identically, so
  `idealEncryptBit d a.val true = idealEncryptBit d a.val false` with zero statistical distance.
-/

public section

namespace Cslib.Crypto.CocksIBE

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private instance (d : ModulusDesc) : NeZero (d.p * d.q) :=
  ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩

/-! ### Target Jacobi-sign unit sets and cardinality -/

/-- Target Jacobi symbol for a plaintext bit `m`: `+1` for `false` and `-1` for `true`. -/
@[expose] def expectedSign (m : Bool) : ℤ :=
  if m then -1 else 1

/-- Units modulo `p * q` matching `expectedSign m`: `jacobiPosSet p q` for `false` and
`jacobiNegSet p q` for `true`. -/
@[expose] def jacobiSignSet (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (m : Bool) :
    Finset (ZMod (p * q))ˣ :=
  if m then jacobiNegSet p q else jacobiPosSet p q

/-- A unit `u : (ZMod (p * q))ˣ` belongs to `jacobiSignSet p q m` iff its Jacobi symbol equals
`expectedSign m`. -/
theorem mem_jacobiSignSet_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (m : Bool)
    (u : (ZMod (p * q))ˣ) :
    u ∈ jacobiSignSet p q m ↔ jacobiSym (u.val.val : ℤ) (p * q) = expectedSign m := by
  cases m <;>
    simp [jacobiSignSet, expectedSign, jacobiPosSet, jacobiNegSet, jacobiSymbol_eq_jacobiSym]

private theorem legendreSym_val_map {m p : ℕ} [NeZero m] [Fact p.Prime] (f : ZMod m →+* ZMod p)
    (x : ZMod m) : legendreSym p (x.val : ℤ) = legendreSym p ((f x).val : ℤ) := by
  have hmod : (x.val : ℤ) ≡ ((f x).val : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val (f x), ← map_natCast f, ZMod.natCast_zmod_val]
  rw [legendreSym.mod p _, hmod, ← legendreSym.mod]

private theorem legendreSym_crt_fst (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : Nat.Coprime p q) (x : (ZMod (p * q))ˣ) :
    legendreSym p (x.val.val : ℤ) =
      legendreSym p (((ZMod.unitsChineseRemainder hpq x).1 : ZMod p).val : ℤ) :=
  legendreSym_val_map (p := p) ((RingHom.fst (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder hpq : ZMod (p * q) →+* ZMod p × ZMod q)) x

private theorem legendreSym_crt_snd (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : Nat.Coprime p q) (x : (ZMod (p * q))ˣ) :
    legendreSym q (x.val.val : ℤ) =
      legendreSym q (((ZMod.unitsChineseRemainder hpq x).2 : ZMod q).val : ℤ) :=
  legendreSym_val_map (p := q) ((RingHom.snd (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder hpq : ZMod (p * q) →+* ZMod p × ZMod q)) x

private theorem isSquare_unit_iff_legendreSym (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2)
    (u : (ZMod p)ˣ) :
    IsSquare u ↔ legendreSym p ((u : ZMod p).val : ℤ) = 1 := by
  rw [legendreSym.eq_one_iff p (by simp [u.ne_zero])]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by simp [hr]⟩,
    fun ⟨r, hr⟩ => ⟨Units.mk0 r fun h0 => by simp [h0] at hr, Units.ext hr⟩⟩

private theorem not_isSquare_mul_of_isSquare {G : Type*} [CommGroup G] {a b : G}
    (ha : ¬ IsSquare a) (hb : IsSquare b) : ¬ IsSquare (a * b) :=
  fun h => ha (by simpa only [mul_div_cancel_right] using h.div hb)

/-- Multiplicativity of `jacobiSymbol p q` on `(ZMod (p * q))ˣ`. -/
theorem jacobiSymbol_mul (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (u v : (ZMod (p * q))ˣ) :
    jacobiSymbol p q (u * v) = jacobiSymbol p q u * jacobiSymbol p q v := by
  rw [jacobiSymbol_eq_jacobiSym, jacobiSymbol_eq_jacobiSym, jacobiSymbol_eq_jacobiSym,
    Units.val_mul, ZMod.val_mul]
  push_cast
  rw [← Nat.cast_mul p q, ← jacobiSym.mod_left, jacobiSym.mul_left]

/-- Inversion preserves `jacobiSymbol p q`. -/
theorem jacobiSymbol_inv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (u : (ZMod (p * q))ˣ) :
    jacobiSymbol p q u⁻¹ = jacobiSymbol p q u := by
  have h1 : jacobiSymbol p q (u * u⁻¹) = 1 := by
    simpa only [mul_inv_cancel] using jacobiSymbol_eq_one_of_isSquare p q IsSquare.one
  rw [jacobiSymbol_mul] at h1
  rcases jacobiSymbol_cases p q u with h | h <;>
    rcases jacobiSymbol_cases p q u⁻¹ with h' | h' <;>
    simp [h, h'] at h1 ⊢

/-- For any Blum modulus, negating a quadratic residue produces an element of
`positiveNonresidues`. -/
theorem neg_mem_positiveNonresidues_of_mem_quadResidueSet (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) {y : (ZMod (d.p * d.q))ˣ}
    (hy : y ∈ quadResidueSet d.p d.q) :
    -y ∈ positiveNonresidues d.p d.q := by
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hneg := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
    d.two_lt_p d.two_lt_q (-1)).mp (neg_one_mem_positiveNonresidues d.p d.q hblum)
  have hysq : IsSquare y := (Finset.mem_filter.mp hy).2
  have hycrt := (ZMod.isSquare_iff_unitsChineseRemainder hcop y).mp hysq
  rw [mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop d.two_lt_p d.two_lt_q (-y),
    neg_eq_neg_one_mul y, map_mul]
  exact ⟨not_isSquare_mul_of_isSquare hneg.1 hycrt.1, not_isSquare_mul_of_isSquare hneg.2 hycrt.2⟩

/-- For any Blum modulus, negating an element of `positiveNonresidues` produces an element of
`quadResidueSet`. -/
theorem neg_mem_quadResidueSet_of_mem_positiveNonresidues (d : ModulusDesc)
    (hblum : IsBlumModulus d.p d.q) {y : (ZMod (d.p * d.q))ˣ}
    (hy : y ∈ positiveNonresidues d.p d.q) :
    -y ∈ quadResidueSet d.p d.q := by
  rw [quadResidueSet, Finset.mem_filter, neg_eq_neg_one_mul y]
  exact ⟨Finset.mem_univ _, isSquare_mul_of_mem_positiveNonresidues d.p d.q d.ne_pq d.two_lt_p
    d.two_lt_q (neg_one_mem_positiveNonresidues d.p d.q hblum) hy⟩

private theorem exists_jacobiSymbol_neg_one (d : ModulusDesc) :
    ∃ η : (ZMod (d.p * d.q))ˣ, jacobiSymbol d.p d.q η = -1 := by
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hcard : 0 < (Finset.univ.filter fun u : (ZMod d.p)ˣ => ¬ IsSquare u).card := by
    rw [ZMod.card_nonsquares_units d.p d.two_lt_p]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, IsSquare.one⟩⟩
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hcard
  have hng : ¬ IsSquare g := (Finset.mem_filter.mp hg).2
  let η : (ZMod (d.p * d.q))ˣ := (ZMod.unitsChineseRemainder hcop).symm (g, 1)
  have hcrt : ZMod.unitsChineseRemainder hcop η = (g, 1) :=
    (ZMod.unitsChineseRemainder hcop).apply_symm_apply (g, 1)
  have hp_neg : legendreSym d.p (η.val.val : ℤ) = -1 := by
    rw [legendreSym_crt_fst d.p d.q hcop η, hcrt]
    have hnot1 : legendreSym d.p ((g : ZMod d.p).val : ℤ) ≠ 1 :=
      mt (isSquare_unit_iff_legendreSym d.p (by have := d.two_lt_p; omega) g).mpr hng
    rcases legendreSym.eq_one_or_neg_one d.p (a := ((g : ZMod d.p).val : ℤ))
      (by simp [g.ne_zero]) with h1 | hm1
    · exact absurd h1 hnot1
    · exact hm1
  have hq_pos : legendreSym d.q (η.val.val : ℤ) = 1 := by
    rw [legendreSym_crt_snd d.p d.q hcop η, hcrt]
    exact (isSquare_unit_iff_legendreSym d.q (by have := d.two_lt_q; omega) 1).mp IsSquare.one
  exact ⟨η, by rw [jacobiSymbol, hp_neg, hq_pos]; norm_num⟩

/-- `jacobiPosSet d.p d.q` is nonempty for any `d : ModulusDesc`. -/
noncomputable instance (d : ModulusDesc) : Nonempty (jacobiPosSet d.p d.q) :=
  ⟨⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, jacobiSymbol_eq_one_of_isSquare d.p d.q IsSquare.one⟩⟩⟩

/-- `jacobiNegSet d.p d.q` is nonempty for any `d : ModulusDesc`. -/
theorem jacobiNegSet_nonempty (d : ModulusDesc) : (jacobiNegSet d.p d.q).Nonempty := by
  obtain ⟨η, hη⟩ := exists_jacobiSymbol_neg_one d
  exact ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη⟩⟩

/-- Every `jacobiSignSet d.p d.q m` is nonempty for `d : ModulusDesc`. -/
noncomputable instance (d : ModulusDesc) (m : Bool) : Nonempty (jacobiSignSet d.p d.q m) := by
  cases m
  · exact ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, jacobiSymbol_eq_one_of_isSquare d.p d.q IsSquare.one⟩⟩⟩
  · obtain ⟨η, hη⟩ := jacobiNegSet_nonempty d
    exact ⟨⟨η, hη⟩⟩

/-- Exactly half of the units modulo `d.p * d.q` lie in `jacobiSignSet d.p d.q m`. -/
theorem two_mul_card_jacobiSignSet (d : ModulusDesc) (m : Bool) :
    2 * (jacobiSignSet d.p d.q m).card = (d.p - 1) * (d.q - 1) := by
  obtain ⟨η, hη⟩ := exists_jacobiSymbol_neg_one d
  have hcard_eq : (jacobiPosSet d.p d.q).card = (jacobiNegSet d.p d.q).card :=
    Finset.card_bijective (fun u => η * u) (Equiv.mulLeft η).bijective fun u => by
      simp only [jacobiPosSet, jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and,
        jacobiSymbol_mul, hη]
      constructor <;> intro h <;> linarith
  have hsum : (jacobiPosSet d.p d.q).card + (jacobiNegSet d.p d.q).card =
      Fintype.card (ZMod (d.p * d.q))ˣ := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : (ZMod (d.p * d.q))ˣ => jacobiSymbol d.p d.q u = 1)
    have hneg_eq : Finset.univ.filter
        (fun u : (ZMod (d.p * d.q))ˣ => ¬ jacobiSymbol d.p d.q u = 1) =
        jacobiNegSet d.p d.q := by
      ext u
      simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases jacobiSymbol_cases d.p d.q u with h | h <;> simp [h]
    rw [Finset.card_univ, hneg_eq] at hsplit
    exact hsplit
  have htot : Fintype.card (ZMod (d.p * d.q))ˣ = (d.p - 1) * (d.q - 1) := by
    have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    rw [ZMod.card_units_eq_totient, Nat.totient_mul hcop, Nat.totient_prime d.prime_p,
      Nat.totient_prime d.prime_q]
  cases m <;> simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### Strict-PPT block-rejection sampler for target Jacobi-sign units -/

/-- Acceptance test modulo `N` for target Jacobi symbol `expectedSign m` on residue `t < N`. -/
@[expose] def isJacobiSign (N : ℕ) (m : Bool) (t : ℕ) : Bool :=
  decide (t < N) && decide (jacobiSym (t : ℤ) N = expectedSign m)

/-- Single-block rejection specification drawing `(encNat N).length` fair bits and accepting when
their binary value satisfies `isJacobiSign N m`. -/
@[expose] noncomputable def jacobiRejectionSpec (N : ℕ) (m : Bool) : BlockRejectionSpec ℕ where
  width := (encNat N).length
  attempt w :=
    let t := BitString.binaryValue w
    if isJacobiSign N m t then some t else none

/-- Capped strict-PPT sampler for a unit modulo `N` with Jacobi symbol `expectedSign m`: run
`6 * (n + 1)` fair-coin blocks of `jacobiRejectionSpec N m`, falling back to `1` if all trials
reject. -/
@[expose] noncomputable def sampleJacobiSign (m : Bool) (n N : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped (jacobiRejectionSpec N m) 1 (6 * (n + 1))

/-- `isJacobiSign` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_isJacobiSign {α : Type} {input : α ↪ List Bool}
    {N t : α → ℕ} {m : α → Bool}
    (hN : ComputableInPolyTime N input encNat)
    (hm : ComputableInPolyTime m input encBool)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => isJacobiSign (N x) (m x) (t x)) input encBool := by
  have hexp : ComputableInPolyTime (fun x => expectedSign (m x)) input encIntBin :=
    hm.ite (.const (-1 : ℤ)) (.const 1)
  have hlt := ComputableInPolyTime.binary_lt' ht hN
  have hjac := (ComputableInPolyTime.binary_jacobiSym' ht hN).decide_eq' hexp
  unfold isJacobiSign
  exact ComputableInPolyTime.bool_and.comp (hlt.prod hjac)

/-- `sampleJacobiSign` is uniformly strict PPT for a Boolean sign bit, unary security parameter,
and binary modulus. -/
@[program_certificate]
theorem isPPTOn_sampleJacobiSign {α : Type} {input : α ↪ List Bool}
    {m : α → Bool} {n N : α → ℕ}
    (hm : ComputableInPolyTime m input encBool)
    (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input encNat (fun x => sampleJacobiSign (m x) (n x) (N x)) := by
  have htrials : ComputableInPolyTime (fun x => 6 * (n x + 1)) input encUnary := by fun_prop
  have hwidth : ComputableInPolyTime (fun x => (jacobiRejectionSpec (N x) (m x)).width)
      input encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hN
  have hp1 := ComputableInPolyTime.fst input encBits
  have ht : ComputableInPolyTime (fun pair : α × List Bool => BitString.binaryValue pair.2)
      (encProd input encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd input encBits)
  have hcond := computableInPolyTime_isJacobiSign (hN.comp hp1) (hm.comp hp1) ht
  have hyes : ComputableInPolyTime
      (fun pair : α × List Bool => (some (BitString.binaryValue pair.2) : Option ℕ))
      (encProd input encBits) (encSilentOption encNat) :=
    (ComputableInPolyTime.optionSome encNat).comp ht
  have hattempt : ComputableInPolyTime
      (fun pair : α × List Bool => (jacobiRejectionSpec (N pair.1) (m pair.1)).attempt pair.2)
      (encProd input encBits) (encSilentOption encNat) :=
    ComputableInPolyTime.ite hcond hyes (.const none)
  exact isPPTOn_sampleBlockCapped htrials hwidth hattempt (.const 1)

/-- Any residue passing `isJacobiSign (d.p * d.q) m` is coprime to `d.p * d.q` and below it. -/
theorem coprime_of_isJacobiSign (d : ModulusDesc) {m : Bool} {t : ℕ}
    (ht : isJacobiSign (d.p * d.q) m t = true) :
    t.Coprime (d.p * d.q) ∧ t < d.p * d.q := by
  simp only [isJacobiSign, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hne0 : jacobiSym (t : ℤ) (d.p * d.q) ≠ 0 := by
    rw [ht.2]; cases m <;> decide
  rw [jacobiSym.mul_right' _ d.prime_p.ne_zero d.prime_q.ne_zero,
    ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym] at hne0
  have hnotp : ¬ d.p ∣ t := by
    intro hdvd
    apply hne0
    rw [(legendreSym.eq_zero_iff d.p _).mpr
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff t d.p).mpr hdvd), zero_mul]
  have hnotq : ¬ d.q ∣ t := by
    intro hdvd
    apply hne0
    rw [(legendreSym.eq_zero_iff d.q _).mpr
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff t d.q).mpr hdvd), mul_zero]
  exact ⟨Nat.Coprime.mul_right (d.prime_p.coprime_iff_not_dvd.mpr hnotp).symm
    (d.prime_q.coprime_iff_not_dvd.mpr hnotq).symm, ht.1⟩

/-- For `d : ModulusDesc`, `isJacobiSign (d.p * d.q) m t` holds iff `t` is the canonical
representative of an element of `jacobiSignSet d.p d.q m`. -/
theorem isJacobiSign_eq_true_iff (d : ModulusDesc) (m : Bool) (t : ℕ) :
    isJacobiSign (d.p * d.q) m t = true ↔ ∃ u ∈ jacobiSignSet d.p d.q m, u.val.val = t := by
  constructor
  · intro ht
    obtain ⟨hcop, hlt⟩ := coprime_of_isJacobiSign d ht
    let u : (ZMod (d.p * d.q))ˣ := ZMod.unitOfCoprime t hcop
    have hu_val : u.val.val = t := by
      have hcoe : (u : ZMod (d.p * d.q)) = t := ZMod.coe_unitOfCoprime t hcop
      rw [hcoe, ZMod.val_natCast_of_lt hlt]
    refine ⟨u, (mem_jacobiSignSet_iff d.p d.q m u).mpr ?_, hu_val⟩
    rw [hu_val]
    exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp ht).2
  · rintro ⟨u, hu, rfl⟩
    simp only [isJacobiSign, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨u.val.val_lt, (mem_jacobiSignSet_iff d.p d.q m u).mp hu⟩

private noncomputable def jacobiSignNatLaw (d : ModulusDesc) (m : Bool) : PMF ℕ :=
  (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun u => u.val.val.val

private theorem singleLaw_jacobiRejectionSpec_some_raw (N : ℕ) (m : Bool) (t : ℕ) :
    (jacobiRejectionSpec N m).singleLaw (some t) =
      if isJacobiSign N m t then ((2 ^ N.size : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  let g : ℕ → Option ℕ := fun v => if isJacobiSign N m v then some v else none
  have hmap : (jacobiRejectionSpec N m).singleLaw =
      ((PMF.uniformOfFintype (Fin (2 ^ N.size))).map Fin.val).map g := by
    calc
      (jacobiRejectionSpec N m).singleLaw =
          (BitString.uniformList N.size).map (g ∘ BitString.binaryValue) := by
        simp only [BlockRejectionSpec.singleLaw, jacobiRejectionSpec, encNat_apply,
          ← Nat.size_eq_bits_len, g, Function.comp_def]
      _ = ((BitString.uniformList N.size).map BitString.binaryValue).map g :=
        (PMF.map_comp _ _ _).symm
      _ = ((PMF.uniformOfFintype (Fin (2 ^ N.size))).map Fin.val).map g := by
        rw [BitString.uniformList_binaryValue]
  rw [hmap, PMF.map_comp, PMF.map_apply, tsum_fintype]
  split_ifs with ht
  · have ht_lt : t < N := by
      simp only [isJacobiSign, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
    have ht_pow : t < 2 ^ N.size := lt_trans ht_lt (Nat.lt_size_self N)
    rw [Finset.sum_eq_single ⟨t, ht_pow⟩]
    · simp [g, ht, PMF.uniformOfFintype_apply]
    · intro j _ hj
      simp only [Function.comp_apply, g]
      split_ifs <;> simp_all [Fin.ext_iff]
    · exact fun hnot => (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Function.comp_apply, g]
    split_ifs <;> simp_all

private theorem jacobiSignNatLaw_apply (d : ModulusDesc) (m : Bool) (t : ℕ) :
    jacobiSignNatLaw d m t =
      if isJacobiSign (d.p * d.q) m t then
        ((jacobiSignSet d.p d.q m).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [jacobiSignNatLaw, PMF.map_apply, tsum_fintype]
  split_ifs with ht
  · obtain ⟨u, hu, rfl⟩ := (isJacobiSign_eq_true_iff d m t).mp ht
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_coe]
    · intro v _ hv
      simp only [PMF.uniformOfFintype_apply, Fintype.card_coe]
      split_ifs with heq
      · exfalso; apply hv; ext
        rw [← ZMod.natCast_zmod_val u.val, ← ZMod.natCast_zmod_val v.val.val, heq]
      · rfl
    · exact fun hnot => (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with heq
    · exfalso; subst heq
      exact ht ((isJacobiSign_eq_true_iff d m _).mpr ⟨v.val, v.property, rfl⟩)
    · rfl

private theorem acceptProb_jacobiRejectionSpec (d : ModulusDesc) (m : Bool) :
    (jacobiRejectionSpec (d.p * d.q) m).acceptProb =
      ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) / ((2 ^ (d.p * d.q).size : ℕ) : ℝ≥0∞) := by
  classical
  have hsum : ∑' t, (jacobiRejectionSpec (d.p * d.q) m).singleLaw (some t) =
      ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) / ((2 ^ (d.p * d.q).size : ℕ) : ℝ≥0∞) := by
    let img := (jacobiSignSet d.p d.q m).image (fun u : (ZMod (d.p * d.q))ˣ => u.val.val)
    have hinj : Set.InjOn (fun u : (ZMod (d.p * d.q))ˣ => u.val.val)
        (jacobiSignSet d.p d.q m) := by
      intro u _ v _ huv; dsimp only at huv; ext
      rw [← ZMod.natCast_zmod_val u.val, ← ZMod.natCast_zmod_val v.val, huv]
    rw [tsum_eq_sum (s := img)]
    · trans (∑ _t ∈ img, ((2 ^ (d.p * d.q).size : ℕ) : ℝ≥0∞)⁻¹)
      · refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        have hjs := (isJacobiSign_eq_true_iff d m _).mpr ⟨u, hu, rfl⟩
        rw [singleLaw_jacobiRejectionSpec_some_raw, ite_eq_left hjs]
      · rw [Finset.sum_const, Finset.card_image_of_injOn hinj, nsmul_eq_mul, div_eq_mul_inv]
    · intro t ht
      rw [singleLaw_jacobiRejectionSpec_some_raw]
      split_ifs with hjs
      · exfalso
        obtain ⟨u, hu, rfl⟩ := (isJacobiSign_eq_true_iff d m t).mp hjs
        exact ht (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      · rfl
  exact (jacobiRejectionSpec (d.p * d.q) m).acceptProb_eq_tsum_some.trans hsum

private theorem singleLaw_jacobiRejectionSpec_some (d : ModulusDesc) (m : Bool) (t : ℕ) :
    (jacobiRejectionSpec (d.p * d.q) m).singleLaw (some t) =
      (jacobiRejectionSpec (d.p * d.q) m).acceptProb * jacobiSignNatLaw d m t := by
  rw [singleLaw_jacobiRejectionSpec_some_raw, acceptProb_jacobiRejectionSpec d m,
    jacobiSignNatLaw_apply d m]
  split_ifs with ht
  · have hne : ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) ≠ 0 := by
      obtain ⟨u⟩ := (inferInstance : Nonempty (jacobiSignSet d.p d.q m))
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u.val, u.property⟩).ne'
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _),
      one_mul]
  · rw [mul_zero]

private theorem rejectProb_jacobiRejectionSpec_le (d : ModulusDesc) (m : Bool) :
    (jacobiRejectionSpec (d.p * d.q) m).rejectProb ≤ ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by
  have hp2 := d.two_lt_p; have hq2 := d.two_lt_q; have hne := d.ne_pq
  have hp_odd := Nat.odd_iff.mp (d.prime_p.odd_of_ne_two (by omega))
  have hq_odd := Nat.odd_iff.mp (d.prime_q.odd_of_ne_two (by omega))
  have h15 : 2 * ((d.p - 1) * (d.q - 1)) ≥ d.p * d.q := by
    have hp1 : 1 ≤ d.p := by omega
    have hq1 : 1 ≤ d.q := by omega
    have hcase : 5 ≤ d.p ∨ 5 ≤ d.q := by omega
    zify [hp1, hq1]
    rcases hcase with hp5 | hq5 <;> nlinarith
  have hfourN : d.p * d.q ≤ 4 * (jacobiSignSet d.p d.q m).card := by
    have := two_mul_card_jacobiSignSet d m; omega
  have hsize : 1 ≤ (d.p * d.q).size := Nat.lt_size.mpr (by have := d.one_lt_mul; omega)
  have hpow_le : 2 ^ ((d.p * d.q).size - 1) ≤ d.p * d.q :=
    Nat.lt_size.mp (by omega : (d.p * d.q).size - 1 < (d.p * d.q).size)
  have height : 2 ^ (d.p * d.q).size ≤ 8 * (jacobiSignSet d.p d.q m).card := by
    have hsplit : 2 ^ (d.p * d.q).size = 2 * 2 ^ ((d.p * d.q).size - 1) := by
      conv_lhs => rw [show (d.p * d.q).size = ((d.p * d.q).size - 1) + 1 by omega, pow_succ']
    omega
  have h18_coe : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = 1 / 8 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have hacc : ((1 / 8 : ℝ≥0) : ℝ≥0∞) ≤ (jacobiRejectionSpec (d.p * d.q) m).acceptProb := by
    rw [h18_coe, acceptProb_jacobiRejectionSpec,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    calc
      (1 / 8 : ℝ≥0∞) * ((2 ^ (d.p * d.q).size : ℕ) : ℝ≥0∞)
        ≤ (1 / 8 : ℝ≥0∞) * ((8 * (jacobiSignSet d.p d.q m).card : ℕ) : ℝ≥0∞) := by gcongr
      _ = ((jacobiSignSet d.p d.q m).card : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hsub : ((1 : ℝ≥0) - (1 / 8 : ℝ≥0)) = (7 / 8 : ℝ≥0) :=
    NNReal.eq (by
      have hle : (1 / 8 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
      rw [NNReal.coe_sub hle]; push_cast; norm_num)
  calc
    (jacobiRejectionSpec (d.p * d.q) m).rejectProb
      = 1 - (jacobiRejectionSpec (d.p * d.q) m).acceptProb :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (jacobiRejectionSpec (d.p * d.q) m).rejectProb_le_one).symm
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) - ((1 / 8 : ℝ≥0) : ℝ≥0∞) := tsub_le_tsub_left hacc 1
    _ = ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_sub, hsub]

/-- `sampleJacobiSign m n (d.p * d.q)` lies within `1 / 2 ^ (n + 1)` statistical distance
(`CloseTo`) of the exact uniform distribution on `jacobiSignSet d.p d.q m`. -/
theorem closeTo_sampleJacobiSign (d : ModulusDesc) (m : Bool) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleJacobiSign m n (d.p * d.q)))
      ((PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun u => u.val.val.val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hsix : ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  have hpow : (jacobiRejectionSpec (d.p * d.q) m).rejectProb ^ (6 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    calc
      (jacobiRejectionSpec (d.p * d.q) m).rejectProb ^ (6 * (n + 1))
        ≤ ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ (6 * (n + 1)) :=
          pow_le_pow_left' (rejectProb_jacobiRejectionSpec_le d m) _
      _ = (((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6) ^ (n + 1) := pow_mul _ 6 (n + 1)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left' hsix (n + 1)
      _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]
  rw [sampleJacobiSign, ProbComp.eval_sampleBlockCapped]
  exact ((jacobiRejectionSpec (d.p * d.q) m).closeTo_runCapped
    (singleLaw_jacobiRejectionSpec_some d m) 1 (6 * (n + 1))).mono hpow

/-! ### Unit-sampling closeness and Blum signed-squaring key law -/

open Classical in
/-- Replacing `unitOrOne (d.p * d.q) <$> ProbComp.sampleModNat (n + |N|) N` by a uniform unit
in `(ZMod (d.p * d.q))ˣ` changes distributions by at most `5 / 2 ^ n` in `CloseTo` when
`n ≤ d.p.size ∧ n ≤ d.q.size`. -/
theorem closeTo_sampleModNat_unitOrOne (d : ModulusDesc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
        (d.p * d.q))).map (unitOrOne (d.p * d.q)))
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  have h := Game.advantage_sampleModNat_units_le d.prime_p d.prime_q d.ne_pq hsize.1 hsize.2
    fun r => PMF.pure (decide (unitOrOne (d.p * d.q) r ∈ E))
  simp only [unitOrOne_val_coe_unit] at h
  have hleft :
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
          (d.p * d.q))).map (unitOrOne (d.p * d.q))).map (fun a => decide (a ∈ E)) =
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length)
          (d.p * d.q))).bind fun r => PMF.pure (decide (unitOrOne (d.p * d.q) r ∈ E)) := by
    rw [PMF.map_comp, PMF.map]; rfl
  have hright :
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val).map
          (fun a => decide (a ∈ E)) =
        (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).bind fun u =>
          PMF.pure (decide (u.val.val ∈ E)) := by
    rw [PMF.map_comp, PMF.map]; rfl
  simpa only [hleft, hright] using h

private theorem one_ne_neg_one_zmod_units {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (1 : (ZMod p)ˣ) ≠ -1 := by
  intro h
  have h0 : (2 : ZMod p) = 0 := by
    have hv := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at hv
    calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by conv_rhs => rw [← hv]
      _ = 0 := add_neg_cancel 1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_cast at h0)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

private theorem sq_unit_eq_sq_iff {p : ℕ} [Fact p.Prime] {u v : (ZMod p)ˣ} :
    u ^ 2 = v ^ 2 ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hv := sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Units.val h)
    rcases hv with h1 | h2
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by simpa only [Units.val_neg] using h2))
  · rintro (rfl | rfl)
    · rfl
    · exact Units.ext (by simp only [Units.val_pow_eq_pow_val, neg_sq])

private theorem card_sq_fiber_eq_four (d : ModulusDesc) (y : quadResidueSet d.p d.q) :
    (Finset.univ.filter fun r : (ZMod (d.p * d.q))ˣ => r ^ 2 = y.val).card = 4 := by
  classical
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let e := ZMod.unitsChineseRemainder hcop
  obtain ⟨r₀, hr₀⟩ := (Finset.mem_filter.mp y.property).2
  have hy_eq : r₀ ^ 2 = y.val := by rw [pow_two, hr₀]
  let witness : Bool × Bool → (ZMod (d.p * d.q))ˣ := fun b =>
    e.symm ((if b.1 then -1 else 1) * (e r₀).1, (if b.2 then -1 else 1) * (e r₀).2)
  have hinj : Function.Injective witness := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    have he := Prod.ext_iff.mp (by simpa only [witness, e.apply_symm_apply] using congrArg e h)
    have h1 := mul_right_cancel he.1
    have h2 := mul_right_cancel he.2
    have hb₁ : a₁ = b₁ := by
      cases a₁ <;> cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · exact absurd h1 (one_ne_neg_one_zmod_units d.two_lt_p)
      · exact absurd h1.symm (one_ne_neg_one_zmod_units d.two_lt_p)
    have hb₂ : a₂ = b₂ := by
      cases a₂ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      · exact absurd h2 (one_ne_neg_one_zmod_units d.two_lt_q)
      · exact absurd h2.symm (one_ne_neg_one_zmod_units d.two_lt_q)
    simp [hb₁, hb₂]
  have himg : (Finset.univ.filter fun r : (ZMod (d.p * d.q))ˣ => r ^ 2 = y.val) =
      Finset.image witness Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      have hcrt : (e r).1 ^ 2 = (e r₀).1 ^ 2 ∧ (e r).2 ^ 2 = (e r₀).2 ^ 2 :=
        Prod.ext_iff.mp (by simpa only [map_pow] using congrArg e (hr.trans hy_eq.symm))
      rcases sq_unit_eq_sq_iff.mp hcrt.1 with h1 | h1 <;>
        rcases sq_unit_eq_sq_iff.mp hcrt.2 with h2 | h2
      · refine ⟨(false, false), e.injective ?_⟩
        simp only [witness, e.apply_symm_apply, Bool.false_eq_true, ↓reduceIte, one_mul]
        exact Prod.ext h1.symm h2.symm
      · refine ⟨(false, true), e.injective ?_⟩
        simp only [witness, e.apply_symm_apply, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_one_mul]
        exact Prod.ext h1.symm h2.symm
      · refine ⟨(true, false), e.injective ?_⟩
        simp only [witness, e.apply_symm_apply, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_one_mul]
        exact Prod.ext h1.symm h2.symm
      · refine ⟨(true, true), e.injective ?_⟩
        simp only [witness, e.apply_symm_apply, ↓reduceIte, neg_one_mul]
        exact Prod.ext h1.symm h2.symm
    · rintro ⟨⟨b₁, b₂⟩, _, rfl⟩
      rw [← hy_eq]
      apply e.injective
      simp only [map_pow, witness, e.apply_symm_apply]
      ext <;> cases b₁ <;> cases b₂ <;> simp [pow_two]
  rw [himg, Finset.card_image_of_injective _ hinj]
  decide

private theorem pmf_eq_uniformOfFintype_of_const {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF α) (c : ℝ≥0∞) (hc : ∀ x, μ x = c) :
    μ = PMF.uniformOfFintype α := by
  have h1 : (Fintype.card α : ℝ≥0∞) * c = 1 := by
    calc (Fintype.card α : ℝ≥0∞) * c = ∑ _ : α, c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ x : α, μ x := Finset.sum_congr rfl fun x _ => (hc x).symm
      _ = ∑' x : α, μ x := (tsum_fintype _).symm
      _ = 1 := μ.tsum_coe
  have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hinv : c = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← one_mul c, ← ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _), mul_assoc, h1,
      mul_one]
  ext x
  rw [hc x, hinv, PMF.uniformOfFintype_apply]

/-- Over any `d : ModulusDesc`, squaring maps a uniform unit in `(ZMod (d.p * d.q))ˣ` to a
uniform quadratic residue in `quadResidueSet d.p d.q`. -/
theorem map_sq_uniform_units_eq (d : ModulusDesc) :
    (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map
        (fun r => (⟨r ^ 2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨r, pow_two r⟩⟩⟩ : quadResidueSet d.p d.q)) =
      PMF.uniformOfFintype (quadResidueSet d.p d.q) := by
  classical
  refine pmf_eq_uniformOfFintype_of_const _
    ((4 : ℝ≥0∞) * (Fintype.card (ZMod (d.p * d.q))ˣ : ℝ≥0∞)⁻¹) fun y => ?_
  rw [PMF.map_apply, tsum_fintype]
  trans ∑ _r ∈ Finset.univ.filter (fun r : (ZMod (d.p * d.q))ˣ => r ^ 2 = y.val),
      (Fintype.card (ZMod (d.p * d.q))ˣ : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : (y = ⟨r ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, pow_two r⟩⟩⟩) ↔
        r ^ 2 = y.val := by
      rw [Subtype.ext_iff, eq_comm]
    by_cases hr : r ^ 2 = y.val
    · simp [hr, PMF.uniformOfFintype_apply]
    · simp [hr, heq]
  · rw [Finset.sum_const, card_sq_fiber_eq_four d y, nsmul_eq_mul]
    norm_num

/-- Over any Blum modulus `d`, sampling a fair sign bit `usePos` and a uniform unit `r` makes
`(if usePos then r ^ 2 else -(r ^ 2))` exactly uniform on `jacobiPosSet d.p d.q`. -/
theorem uniform_bool_signedSq_eq_jacobiPosSet (d : ModulusDesc) (hblum : IsBlumModulus d.p d.q) :
    ((PMF.uniformOfFintype Bool).bind fun usePos =>
      (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun r =>
        (⟨if usePos then r ^ 2 else -(r ^ 2), by
          by_cases hs : usePos
          · simpa only [hs, ↓reduceIte] using quadResidueSet_subset_jacobiPosSet d.p d.q
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, pow_two r⟩⟩)
          · have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d hblum
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (r ^ 2), ⟨r, pow_two r⟩⟩)
            have hsub := (Finset.mem_filter.mp hnr).2.2
            simpa only [hs, Bool.false_eq_true, ↓reduceIte, jacobiPosSet, Finset.mem_filter,
              Finset.mem_univ, true_and] using hsub⟩ : jacobiPosSet d.p d.q)) =
      PMF.uniformOfFintype (jacobiPosSet d.p d.q) := by
  classical
  let f : Bool × quadResidueSet d.p d.q → jacobiPosSet d.p d.q := fun p =>
    ⟨if p.1 then p.2.val else -p.2.val, by
      by_cases hb : p.1
      · simpa only [hb, ↓reduceIte] using quadResidueSet_subset_jacobiPosSet d.p d.q p.2.property
      · have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d hblum p.2.property
        have hsub := (Finset.mem_filter.mp hnr).2.2
        simpa only [hb, Bool.false_eq_true, ↓reduceIte, jacobiPosSet, Finset.mem_filter,
          Finset.mem_univ, true_and] using hsub⟩
  let g : Bool × quadResidueSet d.p d.q ≃ jacobiPosSet d.p d.q :=
    { toFun := f
      invFun := fun a =>
        if ha : a.val ∈ quadResidueSet d.p d.q then (true, ⟨a.val, ha⟩)
        else
          have hnr : a.val ∈ positiveNonresidues d.p d.q := by
            have hu := (jacobiPosSet_eq_disjoint_union d.p d.q).1
            have ha' : a.val ∈ quadResidueSet d.p d.q ∪ positiveNonresidues d.p d.q :=
              hu ▸ a.property
            exact (Finset.mem_union.mp ha').resolve_left ha
          (false, ⟨-a.val, neg_mem_quadResidueSet_of_mem_positiveNonresidues d hblum hnr⟩)
      left_inv := fun ⟨b, ⟨y, hy⟩⟩ => by
        cases b
        · have hnr : -y ∈ positiveNonresidues d.p d.q :=
            neg_mem_positiveNonresidues_of_mem_quadResidueSet d hblum hy
          have hnot : -y ∉ quadResidueSet d.p d.q :=
            Finset.disjoint_right.mp (jacobiPosSet_eq_disjoint_union d.p d.q).2 hnr
          simp only [f, Bool.false_eq_true, ↓reduceIte, dite_false, hnot, neg_neg]
        · simp only [f, ↓reduceIte, hy, dite_true]
      right_inv := fun ⟨a, ha⟩ => by
        by_cases hqr : a ∈ quadResidueSet d.p d.q
        · simp only [hqr, ↓reduceDIte, f, ↓reduceIte]
        · simp only [hqr, ↓reduceDIte, f, Bool.false_eq_true, ↓reduceIte, neg_neg] }
  have hrew :
      ((PMF.uniformOfFintype Bool).bind fun usePos =>
        (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun r =>
          (⟨if usePos then r ^ 2 else -(r ^ 2), by
            by_cases hs : usePos
            · simpa only [hs, ↓reduceIte] using quadResidueSet_subset_jacobiPosSet d.p d.q
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, pow_two r⟩⟩)
            · have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d hblum
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (r ^ 2), ⟨r, pow_two r⟩⟩)
              have hsub := (Finset.mem_filter.mp hnr).2.2
              simpa only [hs, Bool.false_eq_true, ↓reduceIte, jacobiPosSet, Finset.mem_filter,
                Finset.mem_univ, true_and] using hsub⟩ : jacobiPosSet d.p d.q)) =
      ((PMF.uniformOfFintype Bool).bind fun usePos =>
        (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map fun y => g (usePos, y)) := by
    congr 1; funext usePos
    rw [← map_sq_uniform_units_eq d, PMF.map_comp]
    rfl
  rw [hrew, Probability.PMF.uniformOfFintype_bind_map (fun usePos y => g (usePos, y))]
  exact Probability.PMF.uniformOfFintype_map_equiv g

/-! ### Ideal encryption and exact QNR-branch hiding -/

/-- Idealized single-branch Cocks ciphertext law modulo `d.p * d.q`: sample `t` uniformly from
`jacobiSignSet d.p d.q m` and return `encryptBit a t.val`. -/
@[expose] noncomputable def idealEncryptBit (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (m : Bool) : PMF (ZMod (d.p * d.q)) :=
  (PMF.uniformOfFintype (jacobiSignSet d.p d.q m)).map fun t => encryptBit a t.val

/-- Idealized dual-branch Cocks ciphertext law modulo `d.p * d.q`: independent draws of
`idealEncryptBit d a m` and `idealEncryptBit d (-a) m`. -/
@[expose] noncomputable def idealEncryptPair (d : ModulusDesc) (a : ZMod (d.p * d.q))
    (m : Bool) : PMF (ZMod (d.p * d.q) × ZMod (d.p * d.q)) := do
  let c₁ ← idealEncryptBit d a m
  let c₂ ← idealEncryptBit d (-a) m
  pure (c₁, c₂)

private theorem legendreSym_unit_inv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    legendreSym p ((↑(u⁻¹) : ZMod p).val : ℤ) = legendreSym p ((u : ZMod p).val : ℤ) := by
  have h1 : legendreSym p ((↑(u⁻¹) : ZMod p).val : ℤ) = 1 ↔
      legendreSym p ((u : ZMod p).val : ℤ) = 1 := by
    rw [← isSquare_unit_iff_legendreSym p hp u⁻¹, ← isSquare_unit_iff_legendreSym p hp u,
      isSquare_inv]
  rcases legendreSym.eq_one_or_neg_one p (a := ((↑(u⁻¹) : ZMod p).val : ℤ))
    (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using u⁻¹.ne_zero) with h | h <;>
    rcases legendreSym.eq_one_or_neg_one p (a := ((u : ZMod p).val : ℤ))
      (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using u.ne_zero) with h' | h'
  · rw [h, h']
  · exact absurd (h1.mp h) (by omega)
  · exact absurd (h1.mpr h') (by omega)
  · rw [h, h']

private theorem legendreSym_unit_mul_of_not_isSquare (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a u : (ZMod p)ˣ} (ha : ¬ IsSquare a) :
    legendreSym p (((a * u : (ZMod p)ˣ) : ZMod p).val : ℤ) =
      -legendreSym p ((u : ZMod p).val : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have h1 : IsSquare (a * u) ↔ ¬ IsSquare u := by
    constructor
    · intro hsq hu
      exact ha (by simpa only [mul_div_cancel_right] using hsq.div hu)
    · intro hnu
      exact ZMod.isSquare_mul_of_not_isSquare_units ha hnu
  rcases legendreSym.eq_one_or_neg_one p (a := (((a * u : (ZMod p)ˣ) : ZMod p).val : ℤ))
    (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using (a * u).ne_zero)
    with h | h <;>
    rcases legendreSym.eq_one_or_neg_one p (a := ((u : ZMod p).val : ℤ))
      (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using u.ne_zero) with h' | h'
  · have hsq : IsSquare (a * u) := (isSquare_unit_iff_legendreSym p hp2 (a * u)).mpr h
    have husq : IsSquare u := (isSquare_unit_iff_legendreSym p hp2 u).mpr h'
    exact absurd husq (h1.mp hsq)
  · rw [h, h']; norm_num
  · rw [h, h']
  · have hnsq : ¬ IsSquare (a * u) := by
      rw [isSquare_unit_iff_legendreSym p hp2 (a * u)]; omega
    have hun : ¬ IsSquare u := by
      rw [isSquare_unit_iff_legendreSym p hp2 u]; omega
    exact absurd (h1.mpr hun) hnsq

private theorem jacobiSymbol_qnr_crt_swap (d : ModulusDesc) {a : (ZMod (d.p * d.q))ˣ}
    (ha : a ∈ positiveNonresidues d.p d.q) (t : (ZMod (d.p * d.q))ˣ) :
    let hcop := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e := ZMod.unitsChineseRemainder hcop
    jacobiSymbol d.p d.q (e.symm ((e a).1 * (e t).1⁻¹, (e t).2)) =
      -jacobiSymbol d.p d.q t := by
  intro hcop e
  have hacrt := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
    d.two_lt_p d.two_lt_q a).mp ha
  let t' : (ZMod (d.p * d.q))ˣ := e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
  have ht'_crt : e t' = ((e a).1 * (e t).1⁻¹, (e t).2) := e.apply_symm_apply _
  have hp : legendreSym d.p (t'.val.val : ℤ) = -legendreSym d.p (t.val.val : ℤ) := by
    rw [legendreSym_crt_fst d.p d.q hcop t', ht'_crt,
      legendreSym_unit_mul_of_not_isSquare d.p d.two_lt_p hacrt.1,
      legendreSym_unit_inv d.p (by have := d.two_lt_p; omega) (e t).1,
      legendreSym_crt_fst d.p d.q hcop t]
  have hq : legendreSym d.q (t'.val.val : ℤ) = legendreSym d.q (t.val.val : ℤ) := by
    rw [legendreSym_crt_snd d.p d.q hcop t', ht'_crt, legendreSym_crt_snd d.p d.q hcop t]
  rw [jacobiSymbol, jacobiSymbol, hp, hq]
  ring

private theorem encryptBit_qnr_crt_swap (d : ModulusDesc) (a t : (ZMod (d.p * d.q))ˣ) :
    let hcop := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e := ZMod.unitsChineseRemainder hcop
    encryptBit (a : ZMod (d.p * d.q)) (e.symm ((e a).1 * (e t).1⁻¹, (e t).2)) =
      encryptBit (a : ZMod (d.p * d.q)) t := by
  intro hcop e
  let t' : (ZMod (d.p * d.q))ˣ := e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
  have ht'_crt : e t' = ((e a).1 * (e t).1⁻¹, (e t).2) := e.apply_symm_apply _
  apply (ZMod.chineseRemainder hcop).injective
  simp only [encryptBit, map_add, map_mul]
  have hfst (u : (ZMod (d.p * d.q))ˣ) :
      ((ZMod.chineseRemainder hcop) (u : ZMod (d.p * d.q))).1 = ((e u).1 : ZMod d.p) :=
    (ZMod.coe_unitsChineseRemainder_fst hcop u).symm
  have hsnd (u : (ZMod (d.p * d.q))ˣ) :
      ((ZMod.chineseRemainder hcop) (u : ZMod (d.p * d.q))).2 = ((e u).2 : ZMod d.q) :=
    (ZMod.coe_unitsChineseRemainder_snd hcop u).symm
  have hcancel : ((e a).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext
  · simp only [Prod.fst_add, Prod.fst_mul, hfst]
    rw [ht'_crt, show ((e t'⁻¹).1 : (ZMod d.p)ˣ) = (e t').1⁻¹ from congrArg Prod.fst (map_inv e t'),
      ht'_crt, show ((e t⁻¹).1 : (ZMod d.p)ˣ) = (e t).1⁻¹ from congrArg Prod.fst (map_inv e t)]
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    calc
      ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) +
          ((e a).1 : ZMod d.p) * (((e t).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ))
        = ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) +
            (((e a).1 : ZMod d.p) * ((e a).1⁻¹ : (ZMod d.p)ˣ)) * ((e t).1 : ZMod d.p) := by ring
      _ = ((e t).1 : ZMod d.p) + ((e a).1 : ZMod d.p) * ((e t).1⁻¹ : (ZMod d.p)ˣ) := by
          rw [hcancel, one_mul, add_comm]
  · simp only [Prod.snd_add, Prod.snd_mul, hsnd]
    rw [ht'_crt, show ((e t'⁻¹).2 : (ZMod d.q)ˣ) = (e t').2⁻¹ from congrArg Prod.snd (map_inv e t'),
      ht'_crt, show ((e t⁻¹).2 : (ZMod d.q)ˣ) = (e t).2⁻¹ from congrArg Prod.snd (map_inv e t)]

/-- **Exact QNR-branch hiding**: for any `a ∈ positiveNonresidues d.p d.q`, the ideal Cocks
single-branch ciphertext distribution `idealEncryptBit d a.val m` is identically independent of
the plaintext bit `m`. -/
theorem idealEncryptBit_eq_of_mem_positiveNonresidues (d : ModulusDesc)
    {a : (ZMod (d.p * d.q))ˣ} (ha : a ∈ positiveNonresidues d.p d.q) :
    idealEncryptBit d (a : ZMod (d.p * d.q)) true =
      idealEncryptBit d (a : ZMod (d.p * d.q)) false := by
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let e := ZMod.unitsChineseRemainder hcop
  let swap : (ZMod (d.p * d.q))ˣ → (ZMod (d.p * d.q))ˣ :=
    fun t => e.symm ((e a).1 * (e t).1⁻¹, (e t).2)
  have hswap_inv (t : (ZMod (d.p * d.q))ˣ) : swap (swap t) = t := by
    apply e.injective
    simp only [swap, e.apply_symm_apply, mul_inv_rev, inv_inv]
    exact Prod.ext (by dsimp only; rw [mul_left_comm, mul_inv_cancel, mul_one]) rfl
  let eqv : jacobiSignSet d.p d.q true ≃ jacobiSignSet d.p d.q false :=
    { toFun := fun t => ⟨swap t.val, by
        have h := t.property
        simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte, jacobiNegSet, jacobiPosSet,
          Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        rw [jacobiSymbol_qnr_crt_swap d ha t.val, h]; norm_num⟩
      invFun := fun t => ⟨swap t.val, by
        have h := t.property
        simp only [jacobiSignSet, Bool.false_eq_true, ↓reduceIte, jacobiNegSet, jacobiPosSet,
          Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        rw [jacobiSymbol_qnr_crt_swap d ha t.val, h]⟩
      left_inv := fun t => Subtype.ext (hswap_inv t.val)
      right_inv := fun t => Subtype.ext (hswap_inv t.val) }
  unfold idealEncryptBit
  rw [← Probability.PMF.uniformOfFintype_map_equiv eqv, PMF.map_comp]
  congr 1; funext t
  exact (encryptBit_qnr_crt_swap d a t.val).symm

end Cslib.Crypto.CocksIBE
