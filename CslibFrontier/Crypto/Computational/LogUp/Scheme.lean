/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Plain
public import CslibFrontier.Computability.Interactive.ToIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Protocols.LogUp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Word-level algorithms and interactive reductions for Bayer–Groth grand products and LogUp

This module defines binary-encoded word instances, deterministic polynomial-time field arithmetic
(`ComputableInPolyTime`), public-coin interactive reductions (`Cslib.Interactive.Reduction`),
and compiled word-oracle verifiers (`Cslib.Complexity.WordOracleComp`) building directly on
`Cslib.Crypto.Protocols.LogUp`:

1. **Bayer–Groth grand-product multiset check (`GrandProdInstance`, `grandProdEvalWord`,
   `grandProdCheckWord`, `grandProdReduction`, `grandProdWordVerifier`):** tests multiset equality
   of two binary residue lists `left, right` modulo a binary modulus `modulus` by drawing a scalar
   challenge `γ` and comparing `∏ (γ + x) mod q`.
2. **Haböck's LogUp lookup argument (`LogUpInstance`, `logUpMultsWord`, `logUpWitnessEvalWord`,
   `logUpTableEvalWord`, `logUpReduction`, `logUpWordVerifier`, `logUpHonestWordProver`):** the
   prover sends binary multiplicities `m` for a deduplicated table `table` (`table.Nodup` mod `q`,
   `witness.length < q`, `∀ j, m[j] < q`), and the verifier draws a challenge `β`, rejects poles
   `(β + x) % q = 0`, and compares the logarithmic-derivative sums
   `∑ (β + f_i)⁻¹ = ∑ m_j (β + t_j)⁻¹ (mod q)` via `BinaryGcd.modInv`.

Soundness and completeness theorems, Fiat–Shamir random-oracle reductions, `IP` membership on
prime-modulus promise domains, and boundary refutations live in
`CslibFrontier.Crypto.Computational.LogUp.Security`.
-/

public section

open Cslib.BitString Cslib.Complexity Cslib.Interactive Cslib.ProbComp Cslib.Probability
  Cslib.Crypto.Protocols.LogUp Turing.MultiTapeTM
open Cslib.Interactive.Spec
open scoped BigOperators ENNReal

namespace Cslib.Crypto.LogUp

/-! ### Instances and binary encodings -/

/-- Binary-encoded instance for a Bayer–Groth grand-product multiset equality check over
`ZMod modulus`. -/
structure GrandProdInstance where
  /-- Binary field modulus `q`. -/
  modulus : ℕ
  /-- Left multiset column represented as natural-number residues modulo `q`. -/
  left : List ℕ
  /-- Right multiset column represented as natural-number residues modulo `q`. -/
  right : List ℕ
  deriving DecidableEq, Repr

/-- Framing binary residue lists for `enc_structure`. -/
@[expose] def encNatList : List ℕ ↪ List Bool :=
  encList encNat

/-- Binary tuple encoding for `GrandProdInstance`. -/
enc_structure encGrandProdInstance : GrandProdInstance where
  modulus : encNat,
  left : encNatList,
  right : encNatList

/-- Promise domain of prime-modulus `GrandProdInstance` inputs. -/
@[expose] def PrimeGrandProdInstance : Type :=
  {inst : GrandProdInstance // Nat.Prime inst.modulus}

/-- Injective bit-word encoding of `PrimeGrandProdInstance`. -/
@[expose] def encPrimeGrandProdInstance : PrimeGrandProdInstance ↪ List Bool :=
  ⟨fun a => encGrandProdInstance a.val,
    fun _ _ h => Subtype.ext (encGrandProdInstance.injective h)⟩

/-- Validity predicate for `GrandProdInstance`: `1 < modulus` and the two columns represent
equal multisets over `ZMod modulus`. -/
@[expose] def GrandProdInstance.Valid (inst : GrandProdInstance) : Prop :=
  1 < inst.modulus ∧
    Multiset.ofList (inst.left.map (Nat.cast : ℕ → ZMod inst.modulus)) =
      Multiset.ofList (inst.right.map (Nat.cast : ℕ → ZMod inst.modulus))

/-- Binary-encoded instance for a LogUp lookup argument (`witness ⊆ table` in `ZMod modulus`). -/
structure LogUpInstance where
  /-- Binary field modulus `q`. -/
  modulus : ℕ
  /-- Witness column elements as natural-number residues modulo `q`. -/
  witness : List ℕ
  /-- Lookup table entries as natural-number residues modulo `q`. -/
  table : List ℕ
  deriving DecidableEq, Repr

/-- Binary tuple encoding for `LogUpInstance`. -/
enc_structure encLogUpInstance : LogUpInstance where
  modulus : encNat,
  witness : encNatList,
  table : encNatList

/-- Promise domain of prime-modulus `LogUpInstance` inputs. -/
@[expose] def PrimeLogUpInstance : Type :=
  {inst : LogUpInstance // Nat.Prime inst.modulus}

/-- Injective bit-word encoding of `PrimeLogUpInstance`. -/
@[expose] def encPrimeLogUpInstance : PrimeLogUpInstance ↪ List Bool :=
  ⟨fun a => encLogUpInstance a.val,
    fun _ _ h => Subtype.ext (encLogUpInstance.injective h)⟩

/-- Decidable structural pre-conditions checked directly by the LogUp verifier: `1 < modulus`,
deduplicated table modulo `modulus`, and `witness.length < modulus`. -/
@[expose] def LogUpInstance.WellFormed (inst : LogUpInstance) : Prop :=
  1 < inst.modulus ∧
    (inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).Nodup ∧
    inst.witness.length < inst.modulus

/-- Full validity predicate for `LogUpInstance`: well-formedness plus lookup containment of every
witness residue modulo `modulus` inside the table residues. -/
@[expose] def LogUpInstance.Valid (inst : LogUpInstance) : Prop :=
  inst.WellFormed ∧
    ∀ x ∈ inst.witness, (x : ZMod inst.modulus) ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)

/-! ### Word-level modular evaluators -/

/-- Default fair-coin bit width `2 * q.size + 64` for sampling a scalar modulo `q`, giving
approximation error at most `1 / (q * 2 ^ 64)` whenever `0 < q`. -/
@[expose] def defaultCoinWidth (q : ℕ) : ℕ :=
  2 * q.size + 64

/-- Fold step for modular grand-product evaluation, keeping accumulator bounded by `p.1`. -/
@[expose] def grandProdStep (p : ℕ × ℕ) (acc x : ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc * (p.2 + x)) % p.1

/-- Modular grand-product evaluator `∏_{x ∈ xs} (γ + x) mod q` (`0` when `q = 0`). -/
@[expose] def grandProdEvalWord (q γ : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (grandProdStep (q, γ)) (if q = 0 then 0 else 1 % q)

/-- Verifier equality test for two modular grand products with `1 < q`. -/
@[expose] def grandProdCheckWord (q γ : ℕ) (left right : List ℕ) : Bool :=
  decide (1 < q) && decide (grandProdEvalWord q γ left = grandProdEvalWord q γ right)

/-- Check pairwise distinctness of table residues modulo `q`. -/
@[expose] def logUpNodupCheckWord (q : ℕ) (t : List ℕ) : Bool :=
  if q = 0 then false
  else
    let mods := t.map (· % q)
    mods.all fun x => decide (mods.count x = 1)

/-- Executable structural pre-condition check for `LogUpInstance`. -/
@[expose] def logUpWellFormedWord (inst : LogUpInstance) : Bool :=
  decide (1 < inst.modulus) &&
    logUpNodupCheckWord inst.modulus inst.table &&
    decide (inst.witness.length < inst.modulus)

/-- Honest multiplicity vector computing, for each `y ∈ t`, the number of occurrences of `y % q`
in `f.map (· % q)`. -/
@[expose] def logUpMultsWord (q : ℕ) (f t : List ℕ) : List ℕ :=
  if q = 0 then []
  else
    let fm := f.map (· % q)
    t.map fun y => fm.count (y % q)

/-- Tight bit-length budget `t.length * (2 * q.size + 1)` for a framed multiplicity list
`encList encNat m` whose `t.length` entries are `< q`. -/
@[expose] def multListLimit (q : ℕ) (t : List ℕ) : ℕ :=
  t.length * (2 * q.size + 1)

/-- Total polynomial-time decoder for a prover's framed binary multiplicity list. -/
@[expose] def decodeMultsWord (raw : List Bool) : List ℕ :=
  (Decoder.list Decoder.nat).decode raw

/-- Admissibility check on decoded prover multiplicities: matching length and entries `< q`. -/
@[expose] def logUpMultsAdmissibleWord (q : ℕ) (t m : List ℕ) : Bool :=
  decide (m.length = t.length) && m.all fun c => decide (c < q)

/-- Check that `β + x ≢ 0 [MOD q]` for every `x ∈ xs` (pole avoidance). -/
@[expose] def logUpPoleFreeWord (q β : ℕ) (xs : List ℕ) : Bool :=
  if q = 0 then false else xs.all fun x => decide ((β + x) % q ≠ 0)

/-- Fold step for `logUpWitnessEvalWord`. -/
@[expose] def logUpWitnessStep (p : ℕ × ℕ) (acc x : ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc + BinaryGcd.modInv ((p.2 + x) % p.1) p.1) % p.1

/-- Word-level LogUp witness rational sum `∑_{x ∈ f} ((β + x) % q)⁻¹ mod q` computed using
extended-Euclidean modular inversion `BinaryGcd.modInv`. -/
@[expose] def logUpWitnessEvalWord (q β : ℕ) (f : List ℕ) : ℕ :=
  f.foldl (logUpWitnessStep (q, β)) 0

/-- Fold step for `logUpTableEvalWord`. -/
@[expose] def logUpTableStep (p : ℕ × ℕ) (acc : ℕ) (ym : ℕ × ℕ) : ℕ :=
  if p.1 = 0 then 0 else (acc + ym.2 * BinaryGcd.modInv ((p.2 + ym.1) % p.1) p.1) % p.1

/-- Word-level LogUp table rational sum `∑_j m_j * ((β + t_j) % q)⁻¹ mod q` computed using
extended-Euclidean modular inversion `BinaryGcd.modInv`. -/
@[expose] def logUpTableEvalWord (q β : ℕ) (t m : List ℕ) : ℕ :=
  (t.zip m).foldl (logUpTableStep (q, β)) 0

/-- Full pole-free fractional-equality check on decoded multiplicities `m`. -/
@[expose] def logUpFracCheckWord (q β : ℕ) (f t m : List ℕ) : Bool :=
  logUpPoleFreeWord q β f && logUpPoleFreeWord q β t &&
    decide (logUpWitnessEvalWord q β f = logUpTableEvalWord q β t m)

/-! ### Exact modular algebra and `ZMod` bridges -/

private theorem grandProdEvalWord_foldl_eq {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) (acc : ℕ) :
    ((xs.foldl (grandProdStep (q, γ)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) * (xs.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ih (grandProdStep (q, γ) acc x)]
    simp only [grandProdStep, hq.ne', ↓reduceIte]
    push_cast [ZMod.natCast_mod]
    ring

private theorem grandProdEvalWord_foldl_lt {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) (acc : ℕ)
    (hacc : acc < q) :
    xs.foldl (grandProdStep (q, γ)) acc < q := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [grandProdStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem grandProdEvalWord_lt {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) :
    grandProdEvalWord q γ xs < q :=
  grandProdEvalWord_foldl_lt hq xs (if q = 0 then 0 else 1 % q)
    (by simp only [hq.ne', ↓reduceIte]; exact Nat.mod_lt 1 hq)

private theorem natCast_grandProdEvalWord {q γ : ℕ} (hq : 0 < q) (xs : List ℕ) :
    (grandProdEvalWord q γ xs : ZMod q) = (xs.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  rw [grandProdEvalWord, grandProdEvalWord_foldl_eq hq]
  simp [hq.ne', ZMod.natCast_mod]

theorem grandProdCheckWord_iff {q γ : ℕ} (hq : 1 < q) (left right : List ℕ) :
    grandProdCheckWord q γ left right = true ↔
      (left.map fun x : ℕ => (γ : ZMod q) + x).prod =
        (right.map fun x : ℕ => (γ : ZMod q) + x).prod := by
  have hpos : 0 < q := by omega
  have hl : (grandProdEvalWord q γ left : ZMod q).val = grandProdEvalWord q γ left :=
    ZMod.val_natCast_of_lt (grandProdEvalWord_lt hpos left)
  have hr : (grandProdEvalWord q γ right : ZMod q).val = grandProdEvalWord q γ right :=
    ZMod.val_natCast_of_lt (grandProdEvalWord_lt hpos right)
  simp only [grandProdCheckWord, decide_eq_true hq, Bool.true_and, decide_eq_true_eq]
  constructor
  · intro h
    rw [← natCast_grandProdEvalWord hpos, ← natCast_grandProdEvalWord hpos, h]
  · intro h
    rw [← hl, ← hr, natCast_grandProdEvalWord hpos, natCast_grandProdEvalWord hpos, h]

private theorem mod_eq_mod_iff_zmod {q a b : ℕ} (hq : 0 < q) :
    a % q = b % q ↔ (a : ZMod q) = (b : ZMod q) := by
  have ha := ZMod.val_natCast_of_lt (Nat.mod_lt a hq)
  have hb := ZMod.val_natCast_of_lt (Nat.mod_lt b hq)
  constructor
  · intro h
    rw [← ZMod.natCast_mod a q, ← ZMod.natCast_mod b q, h]
  · intro h
    rw [← ha, ← hb, ZMod.natCast_mod, ZMod.natCast_mod, h]

theorem logUpNodupCheckWord_iff {q : ℕ} (hq : 0 < q) (t : List ℕ) :
    logUpNodupCheckWord q t = true ↔ (t.map (Nat.cast : ℕ → ZMod q)).Nodup := by
  simp only [logUpNodupCheckWord, hq.ne', ↓reduceIte, List.all_eq_true, decide_eq_true_eq,
    List.mem_map]
  have hcnt (y : ℕ) : (t.map (· % q)).count (y % q) =
      (t.map (Nat.cast : ℕ → ZMod q)).count (y : ZMod q) := by
    simp only [List.count_eq_countP, List.countP_map]
    refine congrArg (List.countP · t) (funext fun x => ?_)
    exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using mod_eq_mod_iff_zmod hq)
  constructor
  · intro h
    rw [List.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ t.map (Nat.cast : ℕ → ZMod q)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have hcount := h (y % q) ⟨y, hy, rfl⟩
      rw [← hcnt y]
      omega
    · simp [List.count_eq_zero_of_not_mem hz]
  · intro hnodup z ⟨y, hy, hz⟩
    subst hz
    have hle : (t.map (· % q)).count (y % q) ≤ 1 := by
      rw [hcnt y]
      exact List.nodup_iff_count_le_one.mp hnodup _
    have hpos : 0 < (t.map (· % q)).count (y % q) :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    omega

theorem logUpWellFormedWord_iff (inst : LogUpInstance) :
    logUpWellFormedWord inst = true ↔ inst.WellFormed := by
  unfold logUpWellFormedWord LogUpInstance.WellFormed
  by_cases hq : 1 < inst.modulus
  · simp [hq, logUpNodupCheckWord_iff (by omega : 0 < inst.modulus)]
  · simp [hq]

theorem logUpMultsWord_length {q : ℕ} (hq : 0 < q) (f t : List ℕ) :
    (logUpMultsWord q f t).length = t.length := by
  simp [logUpMultsWord, hq.ne']

theorem logUpMultsWord_mem_lt {q : ℕ} {f : List ℕ} (hf : f.length < q) (t : List ℕ) :
    ∀ c ∈ logUpMultsWord q f t, c < q := by
  intro c hc
  by_cases hq : q = 0
  · subst hq; simp [logUpMultsWord] at hc
  · simp only [logUpMultsWord, hq, ↓reduceIte, List.mem_map] at hc
    obtain ⟨y, _, rfl⟩ := hc
    exact (List.count_le_length.trans (by simp)).trans_lt hf

theorem length_encList_logUpMultsWord_le {q : ℕ} {f : List ℕ} (hf : f.length < q) (t : List ℕ) :
    (encList encNat (logUpMultsWord q f t)).length ≤ multListLimit q t := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · omega
  · have hlen := (logUpMultsWord_length hq f t).le
    refine length_encList_le_mul encNat hlen fun c hc => ?_
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      Nat.size_le_size (logUpMultsWord_mem_lt hf t c hc).le

@[simp] theorem decodeMultsWord_encList (m : List ℕ) :
    decodeMultsWord (encList encNat m) = m :=
  (Decoder.list Decoder.nat).decode_enc m

theorem logUpPoleFreeWord_iff {q β : ℕ} (hq : 0 < q) (xs : List ℕ) :
    logUpPoleFreeWord q β xs = true ↔ ∀ x ∈ xs, (β : ZMod q) + x ≠ 0 := by
  simp only [logUpPoleFreeWord, hq.ne', ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
  constructor <;> intro h x hx
  · exact fun h0 => h x hx (by
      have hmod := ZMod.val_natCast_of_lt (Nat.mod_lt (β + x) hq)
      have hcast : (((β + x) % q : ℕ) : ZMod q) = 0 := by
        simpa [ZMod.natCast_mod, Nat.cast_add] using h0
      rw [hcast, ZMod.val_zero] at hmod
      exact hmod.symm)
  · intro hmod
    apply h x hx
    have hdvd : q ∣ β + x := Nat.dvd_of_mod_eq_zero hmod
    simpa [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (β + x) q).mpr hdvd

private theorem modInv_mod_eq_zmod_inv_val {q a : ℕ} (hp : Nat.Prime q)
    (ha : (a : ZMod q) ≠ 0) :
    BinaryGcd.modInv (a % q) q = ((a : ZMod q)⁻¹).val := by
  have hndvd : ¬ q ∣ a := fun hdvd => ha ((ZMod.natCast_eq_zero_iff a q).mpr hdvd)
  have hmod_ne : a % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hcop : Nat.Coprime (a % q) q :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd =>
      hmod_ne (Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt a hp.pos))).symm
  rw [BinaryGcd.modInv_eq_zmod_inv_val hp.pos hcop]
  simp [ZMod.natCast_mod]

private theorem logUpWitnessEvalWord_foldl_eq {q β : ℕ} (hp : Nat.Prime q) (f : List ℕ)
    (hpole : ∀ x ∈ f, (β : ZMod q) + x ≠ 0) (acc : ℕ) :
    letI : Fact q.Prime := ⟨hp⟩
    ((f.foldl (logUpWitnessStep (q, β)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) + logUpWitnessEval (f.map Nat.cast) (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  induction f generalizing acc with
  | nil => simp [logUpWitnessEval]
  | cons x xs ih =>
    have hx : (β : ZMod q) + x ≠ 0 := hpole x List.mem_cons_self
    have hxs : ∀ y ∈ xs, (β : ZMod q) + y ≠ 0 := fun y hy => hpole y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, List.map_cons, logUpWitnessEval, List.map_cons, List.sum_cons]
    rw [ih hxs (logUpWitnessStep (q, β) acc x)]
    simp only [logUpWitnessStep, hp.ne_zero, ↓reduceIte]
    have hcast : ((β + x : ℕ) : ZMod q) ≠ 0 := by simpa [Nat.cast_add] using hx
    have hinv : (BinaryGcd.modInv ((β + x) % q) q : ZMod q) = ((β : ZMod q) + x)⁻¹ := by
      rw [modInv_mod_eq_zmod_inv_val hp hcast]
      simp [Nat.cast_add]
    push_cast [ZMod.natCast_mod, hinv]
    rw [logUpWitnessEval]
    ring

private theorem logUpWitnessEvalWord_foldl_lt {q : ℕ} (hq : 0 < q) (β : ℕ) (f : List ℕ) (acc : ℕ)
    (hacc : acc < q) :
    f.foldl (logUpWitnessStep (q, β)) acc < q := by
  induction f generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [logUpWitnessStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem logUpWitnessEvalWord_lt {q β : ℕ} (hq : 0 < q) (f : List ℕ) :
    logUpWitnessEvalWord q β f < q :=
  logUpWitnessEvalWord_foldl_lt hq β f 0 hq

private theorem natCast_logUpWitnessEvalWord {q β : ℕ} (hp : Nat.Prime q) {f : List ℕ}
    (hpole : ∀ x ∈ f, (β : ZMod q) + x ≠ 0) :
    letI : Fact q.Prime := ⟨hp⟩
    (logUpWitnessEvalWord q β f : ZMod q) = logUpWitnessEval (f.map Nat.cast) (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  rw [logUpWitnessEvalWord, logUpWitnessEvalWord_foldl_eq hp f hpole 0]
  simp

private lemma logUpTableEval_cons {F : Type*} [Field F] (a : F) (ts : List F)
    (m : Fin (a :: ts).length → ℕ) (β : F) :
    logUpTableEval (a :: ts) m β =
      (m ⟨0, Nat.succ_pos _⟩ : F) * (β + a)⁻¹ +
        logUpTableEval ts (fun j => m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) β := by
  unfold logUpTableEval
  have h := Fin.sum_univ_succ (fun j : Fin (ts.length + 1) =>
    (m ⟨j.val, j.isLt⟩ : F) * (β + (a :: ts)[j.val]'(j.isLt))⁻¹)
  simpa using h

private theorem logUpTableEvalWord_foldl_eq {q β : ℕ} (hp : Nat.Prime q)
    (t m : List ℕ) (hlen : m.length = t.length)
    (hpole : ∀ y ∈ t, (β : ZMod q) + y ≠ 0) (acc : ℕ) :
    letI : Fact q.Prime := ⟨hp⟩
    (((t.zip m).foldl (logUpTableStep (q, β)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) +
        logUpTableEval (t.map Nat.cast)
          (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
          (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  induction t generalizing m acc with
  | nil => simp [logUpTableEval]
  | cons y ys ih =>
    cases m with
    | nil => simp at hlen
    | cons c ms =>
      have hlen' : ms.length = ys.length := by simpa using hlen
      have hy : (β : ZMod q) + y ≠ 0 := hpole y List.mem_cons_self
      have hys : ∀ z ∈ ys, (β : ZMod q) + z ≠ 0 := fun z hz => hpole z (List.mem_cons_of_mem _ hz)
      rw [List.zip_cons_cons, List.foldl_cons, ih ms hlen' hys]
      simp only [logUpTableStep, hp.ne_zero, ↓reduceIte]
      have hcast : ((β + y : ℕ) : ZMod q) ≠ 0 := by simpa [Nat.cast_add] using hy
      have hinv : (BinaryGcd.modInv ((β + y) % q) q : ZMod q) = ((β : ZMod q) + y)⁻¹ := by
        rw [modInv_mod_eq_zmod_inv_val hp hcast]
        simp [Nat.cast_add]
      have hsum : logUpTableEval ((y :: ys).map Nat.cast)
          (fun j : Fin ((y :: ys).map (Nat.cast : ℕ → ZMod q)).length => (c :: ms).getD j.val 0)
          (β : ZMod q) =
          (c : ZMod q) * ((β : ZMod q) + y)⁻¹ +
            logUpTableEval (ys.map Nat.cast)
              (fun j : Fin (ys.map (Nat.cast : ℕ → ZMod q)).length => ms.getD j.val 0)
              (β : ZMod q) := by
        rw [List.map_cons, logUpTableEval_cons]
        simp
      rw [hsum]
      push_cast [ZMod.natCast_mod, hinv]
      ring

private theorem logUpTableEvalWord_foldl_lt {q : ℕ} (hq : 0 < q) (β : ℕ) (tm : List (ℕ × ℕ))
    (acc : ℕ) (hacc : acc < q) :
    tm.foldl (logUpTableStep (q, β)) acc < q := by
  induction tm generalizing acc with
  | nil => exact hacc
  | cons p ps ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    simp only [logUpTableStep, hq.ne', ↓reduceIte]
    exact Nat.mod_lt _ hq

private theorem logUpTableEvalWord_lt {q β : ℕ} (hq : 0 < q) (t m : List ℕ) :
    logUpTableEvalWord q β t m < q :=
  logUpTableEvalWord_foldl_lt hq β (t.zip m) 0 hq

private theorem natCast_logUpTableEvalWord {q β : ℕ} (hp : Nat.Prime q) {t m : List ℕ}
    (hlen : m.length = t.length) (hpole : ∀ y ∈ t, (β : ZMod q) + y ≠ 0) :
    letI : Fact q.Prime := ⟨hp⟩
    (logUpTableEvalWord q β t m : ZMod q) =
      logUpTableEval (t.map Nat.cast)
        (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
        (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  rw [logUpTableEvalWord, logUpTableEvalWord_foldl_eq hp t m hlen hpole 0]
  simp

theorem logUpFracCheckWord_iff {q β : ℕ} (hp : Nat.Prime q) {f t m : List ℕ}
    (hlen : m.length = t.length) :
    letI : Fact q.Prime := ⟨hp⟩
    logUpFracCheckWord q β f t m = true ↔
      (∀ x ∈ f, (β : ZMod q) + x ≠ 0) ∧
      (∀ y ∈ t, (β : ZMod q) + y ≠ 0) ∧
      logUpWitnessEval (f.map Nat.cast) (β : ZMod q) =
        logUpTableEval (t.map Nat.cast)
          (fun j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length => m.getD j.val 0)
          (β : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hwf : (logUpWitnessEvalWord q β f : ZMod q).val = logUpWitnessEvalWord q β f :=
    ZMod.val_natCast_of_lt (logUpWitnessEvalWord_lt hp.pos f)
  have htf : (logUpTableEvalWord q β t m : ZMod q).val = logUpTableEvalWord q β t m :=
    ZMod.val_natCast_of_lt (logUpTableEvalWord_lt hp.pos t m)
  simp only [logUpFracCheckWord, Bool.and_eq_true, decide_eq_true_eq,
    logUpPoleFreeWord_iff hp.pos, and_assoc]
  constructor
  · rintro ⟨hf, ht, heq⟩
    refine ⟨hf, ht, ?_⟩
    rw [← natCast_logUpWitnessEvalWord hp hf, ← natCast_logUpTableEvalWord hp hlen ht, heq]
  · rintro ⟨hf, ht, heq⟩
    refine ⟨hf, ht, ?_⟩
    rw [← hwf, ← htf, natCast_logUpWitnessEvalWord hp hf, natCast_logUpTableEvalWord hp hlen ht,
      heq]

/-! ### Polynomial-time certificates for word algorithms -/

private theorem computableInPolyTime_grandProdStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => grandProdStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  unfold grandProdStep
  let encU := encProd (encProd (encProd encNat encNat) encNat) encNat
  have hq : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.1) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).fst'.fst'
  have hγ : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).fst'.snd'
  have hacc : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).snd'
  have hx : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.2) encU encNat :=
    ComputableInPolyTime.snd _ encNat
  have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  have hval := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hacc (ComputableInPolyTime.binary_add' hγ hx)) hq
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const 0) hval

/-- Binary encoding for `(modulus, challenge, scalars) : (ℕ × ℕ) × List ℕ`. -/
abbrev encScalarListInput : ((ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encProd (encProd encNat encNat) encNatList

/-- The modular grand-product fold is computable in binary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_grandProdEvalWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => grandProdEvalWord p.1.1 p.1.2 p.2)
      encScalarListInput encNat := by
  unfold grandProdEvalWord
  let encP := encProd (encProd encNat encNat) encNatList
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst (encProd encNat encNat) encNatList).fst'
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1)
      encP (encProd encNat encNat) :=
    ComputableInPolyTime.fst (encProd encNat encNat) encNatList
  have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd (encProd encNat encNat) encNatList
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => if p.1.1 = 0 then 0 else 1 % p.1.1) encP encNat := by
    have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
    simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hq)
  refine ComputableInPolyTime.foldlWith_nat_le hpar hlist hinit hq
    computableInPolyTime_grandProdStep
    (fun p => by
      split_ifs with h
      · simp
      · exact (Nat.mod_lt 1 (Nat.pos_of_ne_zero h)).le)
    fun p _ _ _ _ => by
      simp only [grandProdStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

/-- `grandProdCheckWord` is computable in binary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_grandProdCheckWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => grandProdCheckWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encBool := by
  unfold grandProdCheckWord
  let encP := encProd (encProd encNat encNat) (encProd encNatList encNatList)
  have hqγ : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1)
      encP (encProd encNat encNat) :=
    ComputableInPolyTime.fst (encProd encNat encNat) (encProd encNatList encNatList)
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) encP encNat :=
    hqγ.fst'
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.2.1)
      encP encNatList :=
    (ComputableInPolyTime.snd (encProd encNat encNat) (encProd encNatList encNatList)).fst'
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.2.2)
      encP encNatList :=
    (ComputableInPolyTime.snd (encProd encNat encNat) (encProd encNatList encNatList)).snd'
  have hgt := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hq
  have hevl := computableInPolyTime_grandProdEvalWord.comp (hqγ.prod hl)
  have hevr := computableInPolyTime_grandProdEvalWord.comp (hqγ.prod hr)
  exact ComputableInPolyTime.bool_and.comp (hgt.prod (ComputableInPolyTime.decide_eq' hevl hevr))

/-- Checking pairwise distinctness modulo `q` (`logUpNodupCheckWord`) is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_logUpNodupCheckWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ => logUpNodupCheckWord p.1 p.2)
      (encProd encNat encNatList) encBool := by
  unfold logUpNodupCheckWord
  have htest : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.1 = 0))
      (encProd encNat encNatList) encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat encNatList)
      (ComputableInPolyTime.const 0)
  have hmods : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.map (· % p.1))
      (encProd encNat encNatList) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encNat encNatList) ?_
    have hp := (ComputableInPolyTime.fst (encProd encNat encNatList) encNat).fst'
    have hx := ComputableInPolyTime.snd (encProd encNat encNatList) encNat
    exact ComputableInPolyTime.binary_mod' hx hp
  have hall : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (p.2.map (· % p.1)).all fun x => decide ((p.2.map (· % p.1)).count x = 1))
      (encProd encNat encNatList) encBool := by
    refine ComputableInPolyTime.allWith
      (test := fun p : List ℕ × ℕ => decide (p.1.count p.2 = 1)) ?_ hmods hmods
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      (ComputableInPolyTime.const 1)
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const false) hall

/-- `logUpWellFormedWord` is computable in polynomial time on `LogUpInstance`. -/
@[fun_prop] theorem computableInPolyTime_logUpWellFormedWord :
    ComputableInPolyTime logUpWellFormedWord encLogUpInstance encBool := by
  unfold logUpWellFormedWord
  have hq : ComputableInPolyTime LogUpInstance.modulus encLogUpInstance encNat :=
    encLogUpInstance_modulus_polyTime ComputableInPolyTime.id'
  have hf : ComputableInPolyTime LogUpInstance.witness encLogUpInstance encNatList :=
    encLogUpInstance_witness_polyTime ComputableInPolyTime.id'
  have ht : ComputableInPolyTime LogUpInstance.table encLogUpInstance encNatList :=
    encLogUpInstance_table_polyTime ComputableInPolyTime.id'
  have h1 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hq
  have h2 := computableInPolyTime_logUpNodupCheckWord.comp (hq.prod ht)
  have h3 := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list' hf)) hq
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

/-- Computing honest multiplicities `logUpMultsWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_logUpMultsWord :
    ComputableInPolyTime
      (fun inst : LogUpInstance => logUpMultsWord inst.modulus inst.witness inst.table)
      encLogUpInstance encNatList := by
  unfold logUpMultsWord
  have hq : ComputableInPolyTime LogUpInstance.modulus encLogUpInstance encNat :=
    encLogUpInstance_modulus_polyTime ComputableInPolyTime.id'
  have hf : ComputableInPolyTime LogUpInstance.witness encLogUpInstance (encList encNat) :=
    encLogUpInstance_witness_polyTime ComputableInPolyTime.id'
  have ht : ComputableInPolyTime LogUpInstance.table encLogUpInstance (encList encNat) :=
    encLogUpInstance_table_polyTime ComputableInPolyTime.id'
  have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  have hfm : ComputableInPolyTime (fun inst : LogUpInstance => inst.witness.map (· % inst.modulus))
      encLogUpInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hf ?_
    exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encLogUpInstance encNat)
      (hq.comp (ComputableInPolyTime.fst encLogUpInstance encNat))
  have hmap : ComputableInPolyTime
      (fun inst : LogUpInstance =>
        inst.table.map fun y => (inst.witness.map (· % inst.modulus)).count (y % inst.modulus))
      encLogUpInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWith
      (f := fun p : (ℕ × List ℕ) × ℕ => p.1.2.count (p.2 % p.1.1))
      ?_ (hq.prod hfm) ht
    refine ComputableInPolyTime.unary_to_binary.comp ?_
    refine ComputableInPolyTime.countWithInput
      (ComputableInPolyTime.fst (encProd encNat (encList encNat)) encNat).snd' ?_
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.snd (encProd encNat (encList encNat)) encNat)
      (ComputableInPolyTime.fst (encProd encNat (encList encNat)) encNat).fst'
  simpa only [encNatList, apply_ite] using htest.ite_decide (ComputableInPolyTime.const []) hmap

/-- `multListLimit` in unary is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_multListLimit :
    ComputableInPolyTime (fun p : ℕ × List ℕ => multListLimit p.1 p.2)
      (encProd encNat encNatList) encUnary := by
  unfold multListLimit
  have hl : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length)
      (encProd encNat encNatList) encUnary :=
    ComputableInPolyTime.length_list' (ComputableInPolyTime.snd encNat encNatList)
  have hs : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1.size)
      (encProd encNat encNatList) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNatList)
  have h2s := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hs)
  have hr := ComputableInPolyTime.unary_add.comp (h2s.prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_mul.comp (hl.prod hr)

/-- Total multiplicity decoder `decodeMultsWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeMultsWord :
    ComputableInPolyTime decodeMultsWord encBits encNatList := by
  obtain ⟨_, _, h⟩ := (Decoder.list Decoder.nat).computable
  exact h.computableInPolyTime

/-- Admissibility check `logUpMultsAdmissibleWord` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_logUpMultsAdmissibleWord :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => logUpMultsAdmissibleWord p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNatList encNatList)) encBool := by
  unfold logUpMultsAdmissibleWord
  let encP := encProd encNat (encProd encNatList encNatList)
  have hm : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => p.2.2) encP encNatList :=
    (ComputableInPolyTime.snd encNat (encProd encNatList encNatList)).snd'
  have ht : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => p.2.1) encP encNatList :=
    (ComputableInPolyTime.snd encNat (encProd encNatList encNatList)).fst'
  have hlen := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list' hm)
    (ComputableInPolyTime.length_list' ht)
  have hall : ComputableInPolyTime
      (fun p : ℕ × (List ℕ × List ℕ) => p.2.2.all fun c => decide (c < p.1)) encP encBool := by
    refine ComputableInPolyTime.allWithInput hm ?_
    exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encP encNat)
      (ComputableInPolyTime.fst encP encNat).fst'
  exact ComputableInPolyTime.bool_and.comp (hlen.prod hall)

/-- Pole-avoidance check `logUpPoleFreeWord` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_logUpPoleFreeWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => logUpPoleFreeWord p.1.1 p.1.2 p.2)
      encScalarListInput encBool := by
  unfold logUpPoleFreeWord
  let encP := encProd (encProd encNat encNat) encNatList
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst (encProd encNat encNat) encNatList).fst'
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2) encP (encList encNat) :=
    ComputableInPolyTime.snd (encProd encNat encNat) encNatList
  have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  have hall : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => p.2.all fun x => decide ((p.1.2 + x) % p.1.1 ≠ 0))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput hl ?_
    let encQ := encProd encP encNat
    have hq' := hq.comp (ComputableInPolyTime.fst encP encNat)
    have hβ := (ComputableInPolyTime.fst (encProd encNat encNat) encNatList).snd'.comp
      (ComputableInPolyTime.fst encP encNat)
    have hx := ComputableInPolyTime.snd encP encNat
    have hmod := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hβ hx) hq'
    exact ComputableInPolyTime.decide_not
      (ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 0))
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const false) hall

private theorem computableInPolyTime_logUpWitnessStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => logUpWitnessStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
  unfold logUpWitnessStep
  let encU := encProd (encProd (encProd encNat encNat) encNat) encNat
  have hq : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.1) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).fst'.fst'
  have hβ : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).fst'.snd'
  have hacc : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ encNat).snd'
  have hx : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.2) encU encNat :=
    ComputableInPolyTime.snd _ encNat
  have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  have harg := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hβ hx) hq
  have hinv := ComputableInPolyTime.binary_modInv' harg hq
  have hval := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hacc hinv) hq
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const 0) hval

/-- Word-level LogUp witness rational sum `logUpWitnessEvalWord` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_logUpWitnessEvalWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => logUpWitnessEvalWord p.1.1 p.1.2 p.2)
      encScalarListInput encNat := by
  unfold logUpWitnessEvalWord
  let encP := encProd (encProd encNat encNat) encNatList
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst (encProd encNat encNat) encNatList).fst'
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1)
      encP (encProd encNat encNat) :=
    ComputableInPolyTime.fst (encProd encNat encNat) encNatList
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2) encP (encList encNat) :=
    ComputableInPolyTime.snd (encProd encNat encNat) encNatList
  exact ComputableInPolyTime.foldlWith_nat_le hpar hl (ComputableInPolyTime.const 0) hq
    computableInPolyTime_logUpWitnessStep (fun _ => Nat.zero_le _) fun p _ _ _ _ => by
      simp only [logUpWitnessStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

private theorem computableInPolyTime_logUpTableStep :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => logUpTableStep u.1.1 u.1.2 u.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)) encNat := by
  unfold logUpTableStep
  let encU := encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)
  have hq : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => u.1.1.1) encU encNat :=
    (ComputableInPolyTime.fst _ (encProd encNat encNat)).fst'.fst'
  have hβ : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => u.1.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ (encProd encNat encNat)).fst'.snd'
  have hacc : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => u.1.2) encU encNat :=
    (ComputableInPolyTime.fst _ (encProd encNat encNat)).snd'
  have hy : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => u.2.1) encU encNat :=
    (ComputableInPolyTime.snd _ (encProd encNat encNat)).fst'
  have hc : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => u.2.2) encU encNat :=
    (ComputableInPolyTime.snd _ (encProd encNat encNat)).snd'
  have htest := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  have harg := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hβ hy) hq
  have hinv := ComputableInPolyTime.binary_modInv' harg hq
  have hval := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hacc (ComputableInPolyTime.binary_mul' hc hinv)) hq
  simpa only [apply_ite] using htest.ite_decide (ComputableInPolyTime.const 0) hval

/-- Word-level LogUp table rational sum `logUpTableEvalWord` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_logUpTableEvalWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => logUpTableEvalWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList encNatList)) encNat := by
  unfold logUpTableEvalWord
  let encP := encProd (encProd encNat encNat) (encProd encNatList encNatList)
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst (encProd encNat encNat) (encProd encNatList encNatList)).fst'
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1)
      encP (encProd encNat encNat) :=
    ComputableInPolyTime.fst (encProd encNat encNat) (encProd encNatList encNatList)
  have hzip : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.2.1.zip p.2.2)
      encP (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp
      (ComputableInPolyTime.snd (encProd encNat encNat) (encProd encNatList encNatList))
  exact ComputableInPolyTime.foldlWith_nat_le hpar hzip (ComputableInPolyTime.const 0) hq
    computableInPolyTime_logUpTableStep (fun _ => Nat.zero_le _) fun p _ _ _ _ => by
      simp only [logUpTableStep]
      split_ifs with h
      · simp
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

/-- `logUpFracCheckWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_logUpFracCheckWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        logUpFracCheckWord p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNatList (encProd encNatList encNatList)))
      encBool := by
  unfold logUpFracCheckWord
  let encP := encProd (encProd encNat encNat) (encProd encNatList (encProd encNatList encNatList))
  have hqβ := ComputableInPolyTime.fst (encProd encNat encNat)
    (encProd encNatList (encProd encNatList encNatList))
  have hrest := ComputableInPolyTime.snd (encProd encNat encNat)
    (encProd encNatList (encProd encNatList encNatList))
  have hf := hrest.fst'
  have htm := hrest.snd'
  have ht := htm.fst'
  have hpf := computableInPolyTime_logUpPoleFreeWord.comp (hqβ.prod hf)
  have hpt := computableInPolyTime_logUpPoleFreeWord.comp (hqβ.prod ht)
  have hwe := computableInPolyTime_logUpWitnessEvalWord.comp (hqβ.prod hf)
  have hte := computableInPolyTime_logUpTableEvalWord.comp (hqβ.prod htm)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hpf.prod hpt)).prod
      (ComputableInPolyTime.decide_eq' hwe hte))

/-- `defaultCoinWidth` in unary is polynomial-time computable from binary `q`. -/
@[fun_prop] theorem computableInPolyTime_defaultCoinWidth :
    ComputableInPolyTime defaultCoinWidth encNat encUnary := by
  unfold defaultCoinWidth
  have hs := ComputableInPolyTime.binary_size
  have h2s := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hs)
  exact ComputableInPolyTime.unary_add.comp (h2s.prod (ComputableInPolyTime.const 64))

/-! ### Abstract interactive reductions and compiled word-level verifiers -/

/-- Single verifier-challenge round specification for the Bayer–Groth grand-product check. -/
abbrev grandProdSpec (F : Type) : Spec :=
  [.verifier F]

/-- Plain-model interactive reduction for Bayer–Groth grand-product multiset equality over a finite
commutative ring `F`: verifier draws a uniform challenge `γ : F` and compares `∏ (γ + x)`. -/
@[expose] noncomputable def grandProdReduction (F : Type) [CommRing F] [Fintype F]
    [DecidableEq F] :
    Reduction OracleSpec.empty OracleSpec.empty (grandProdSpec F) (List F × List F) Unit Unit
      Unit where
  prover _ _ := pure (fun _ => pure ((), ()))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun ab r =>
        let γ : F := r.1
        pure (if (ab.1.map (fun x : F => γ + x)).prod =
            (ab.2.map (fun x : F => γ + x)).prod then some () else none) }

/-- Interactive protocol specification for LogUp: prover sends multiplicities `m : List ℕ`, then
verifier samples a scalar challenge `β : ZMod q`. -/
abbrev logUpSpec (q : ℕ) : Spec :=
  [.prover (List ℕ) (OracleInterface.full _), .verifier (ZMod q)]

/-- Plain-model interactive reduction for Haböck's LogUp lookup argument in prime field `ZMod q`:
honest prover computes multiplicities `t.map (fun y => f.count y)`, verifier validates `t.Nodup`,
`f.length < q`, `m.length = t.length`, `∀ j, m[j] < q`, samples `β : ZMod q`, avoids poles, and
checks equality of the logarithmic-derivative sums. -/
@[expose] noncomputable def logUpReduction (q : ℕ) [Fact (Nat.Prime q)] :
    Reduction OracleSpec.empty OracleSpec.empty (logUpSpec q) (List (ZMod q) × List (ZMod q))
      Unit Unit Unit where
  prover ft _ :=
    pure (show ProbOracleComp OracleSpec.empty
        (List ℕ × (ZMod q → ProbOracleComp OracleSpec.empty _)) from
      pure (ft.2.map (fun y => ft.1.count y), fun _ => pure ((), ())))
  verifier :=
    { samplers := (ProbComp.uniform (ZMod q), ())
      decide := fun ft r => do
        let m : List ℕ ← OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (logUpSpec q)) (.inr (.inl ()))
        let f := ft.1
        let t := ft.2
        let β : ZMod q := r.1
        let ok : Prop :=
          t.Nodup ∧ f.length < q ∧ m.length = t.length ∧
            (∀ j : Fin t.length, m.getD j.val 0 < q) ∧
            (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
            logUpWitnessEval f β = logUpTableEval t (fun j => m.getD j.val 0) β
        return open Classical in if decide ok then some () else none }

/-- Word-level Bayer–Groth grand-product verifier sampling `γ ← sampleModNat coinWidth q` and
forwarding `encNat γ` to the untyped prover oracle. -/
@[expose] noncomputable def grandProdWordVerifier (coinWidth : ℕ) (inst : GrandProdInstance) :
    WordOracleComp Unit Bool := do
  if decide (1 < inst.modulus) then
    let γ ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
    let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
    return grandProdCheckWord inst.modulus γ inst.left inst.right
  else
    return false

/-- Word-level LogUp verifier receiving binary-framed multiplicities from the prover, sampling
`β ← sampleModNat coinWidth q` if admissible, and checking the logarithmic-derivative sums via
`BinaryGcd.modInv`. -/
@[expose] noncomputable def logUpWordVerifier (coinWidth : ℕ) (inst : LogUpInstance) :
    WordOracleComp Unit Bool :=
  if logUpWellFormedWord inst then do
    let rawM ← List.take (multListLimit inst.modulus inst.table) <$> ProbOracleComp.query ((), [])
    let m := decodeMultsWord rawM
    if logUpMultsAdmissibleWord inst.modulus inst.table m then do
      let β ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat β)
      return logUpFracCheckWord inst.modulus β inst.witness inst.table m
    else
      return false
  else
    return false

/-- Compiled polynomial-time honest word prover for `logUpWordVerifier`, outputting
`encList encNat (logUpMultsWord inst.modulus inst.witness inst.table)`. -/
@[expose] noncomputable def logUpHonestWordProver (inst : LogUpInstance) :
    Complexity.Prover Unit where
  State := Unit
  init := ()
  respond _ _ := PMF.pure (encNatList (logUpMultsWord inst.modulus inst.witness inst.table), ())

/-! ### Oracle-PPT verifier certificates -/

/-- `grandProdWordVerifier` runs in strict oracle polynomial time in `(coinWidth, inst)` with
`coinWidth` encoded in unary and `inst` in binary (`encGrandProdInstance`). -/
theorem isOraclePPTOn_grandProdWordVerifier :
    IsOraclePPTOn (encProd encUnary encGrandProdInstance) encBool
      (fun p => grandProdWordVerifier p.1 p.2) := by
  let encIn := encProd encUnary encGrandProdInstance
  have hcw : ComputableInPolyTime (fun p : ℕ × GrandProdInstance => p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encGrandProdInstance
  have hq : ComputableInPolyTime (fun p : ℕ × GrandProdInstance => p.2.modulus) encIn encNat :=
    encGrandProdInstance_modulus_polyTime (ComputableInPolyTime.snd encUnary encGrandProdInstance)
  have htest : ComputableInPolyTime (fun p : ℕ × GrandProdInstance => decide (1 < p.2.modulus))
      encIn encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hq
  have hSample : IsOraclePPTOn encIn encNat
      (fun p => ProbOracleComp.sample (sampleModNat p.1 p.2.modulus)) :=
    (isPPTOn_sampleModNat hcw hq).isOraclePPTOn (Operation := Unit)
  have hSend : IsOraclePPTOn (encProd encIn encNat) encBits
      (fun u => List.take 0 <$> ProbOracleComp.query ((), encNat u.2)) :=
    IsOraclePPTOn.query_take ()
      ((ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
        fun _ => rfl).comp (ComputableInPolyTime.snd encIn encNat))
      (ComputableInPolyTime.const 0)
  have hPost : ComputableInPolyTime
      (fun u : ((ℕ × GrandProdInstance) × ℕ) × List Bool =>
        grandProdCheckWord u.1.1.2.modulus u.1.2 u.1.1.2.left u.1.1.2.right)
      (encProd (encProd encIn encNat) encBits) encBool := by
    let encAll := encProd (encProd encIn encNat) encBits
    have hinst := (ComputableInPolyTime.fst encIn encNat).comp
      (ComputableInPolyTime.fst (encProd encIn encNat) encBits) |>.snd'
    have hγ := (ComputableInPolyTime.snd encIn encNat).comp
      (ComputableInPolyTime.fst (encProd encIn encNat) encBits)
    have hq' := encGrandProdInstance_modulus_polyTime hinst
    have hl' := encGrandProdInstance_left_polyTime hinst
    have hr' := encGrandProdInstance_right_polyTime hinst
    exact computableInPolyTime_grandProdCheckWord.comp ((hq'.prod hγ).prod (hl'.prod hr'))
  have hBody : IsOraclePPTOn encIn encBool (fun p => do
      let γ ← ProbOracleComp.sample (sampleModNat p.1 p.2.modulus)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
      return grandProdCheckWord p.2.modulus γ p.2.left p.2.right) :=
    hSample.bind_with (hSend.bind_with (hPost.isOraclePPTOn (Operation := Unit)))
  simpa only [grandProdWordVerifier] using
    IsOraclePPTOn.cond htest hBody ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Fixed-margin `grandProdWordVerifier (defaultCoinWidth inst.modulus) inst` is strict oracle
polynomial time in `encGrandProdInstance` alone. -/
theorem isOraclePPTOn_grandProdWordVerifier_default :
    IsOraclePPTOn encGrandProdInstance encBool
      (fun inst => grandProdWordVerifier (defaultCoinWidth inst.modulus) inst) := by
  refine isOraclePPTOn_grandProdWordVerifier.preprocess
    (prepare := fun inst : GrandProdInstance => (defaultCoinWidth inst.modulus, inst)) ?_
  have hq := encGrandProdInstance_modulus_polyTime ComputableInPolyTime.id'
  exact (computableInPolyTime_defaultCoinWidth.comp hq).prod ComputableInPolyTime.id'

private theorem isOraclePPTOn_logUpWordStep :
    IsOraclePPTOn (encProd (encProd encUnary encLogUpInstance) encBits) encBool
      (fun u : (ℕ × LogUpInstance) × List Bool =>
        let m := decodeMultsWord u.2
        if logUpMultsAdmissibleWord u.1.2.modulus u.1.2.table m then do
          let β ← ProbOracleComp.sample (sampleModNat u.1.1 u.1.2.modulus)
          let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat β)
          return logUpFracCheckWord u.1.2.modulus β u.1.2.witness u.1.2.table m
        else
          return false) := by
  let encIn := encProd encUnary encLogUpInstance
  have hinst : ComputableInPolyTime (fun p : ℕ × LogUpInstance => p.2) encIn encLogUpInstance :=
    ComputableInPolyTime.snd encUnary encLogUpInstance
  have hAdm : ComputableInPolyTime
      (fun u : (ℕ × LogUpInstance) × List Bool =>
        logUpMultsAdmissibleWord u.1.2.modulus u.1.2.table (decodeMultsWord u.2))
      (encProd encIn encBits) encBool := by
    have hu := hinst.comp (ComputableInPolyTime.fst encIn encBits)
    have hm := computableInPolyTime_decodeMultsWord.comp (ComputableInPolyTime.snd encIn encBits)
    exact computableInPolyTime_logUpMultsAdmissibleWord.comp
      ((encLogUpInstance_modulus_polyTime hu).prod ((encLogUpInstance_table_polyTime hu).prod hm))
  have hSample : IsOraclePPTOn (encProd encIn encBits) encNat
      (fun u => ProbOracleComp.sample (sampleModNat u.1.1 u.1.2.modulus)) :=
    (isPPTOn_sampleModNat
      ((ComputableInPolyTime.fst encUnary encLogUpInstance).comp
        (ComputableInPolyTime.fst encIn encBits))
      (encLogUpInstance_modulus_polyTime
        (hinst.comp (ComputableInPolyTime.fst encIn encBits)))).isOraclePPTOn (Operation := Unit)
  have hSend : IsOraclePPTOn (encProd (encProd encIn encBits) encNat) encBits
      (fun u => List.take 0 <$> ProbOracleComp.query ((), encNat u.2)) :=
    IsOraclePPTOn.query_take ()
      ((ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
        fun _ => rfl).comp (ComputableInPolyTime.snd (encProd encIn encBits) encNat))
      (ComputableInPolyTime.const 0)
  have hPost : ComputableInPolyTime
      (fun u : (((ℕ × LogUpInstance) × List Bool) × ℕ) × List Bool =>
        logUpFracCheckWord u.1.1.1.2.modulus u.1.2 u.1.1.1.2.witness u.1.1.1.2.table
          (decodeMultsWord u.1.1.2))
      (encProd (encProd (encProd encIn encBits) encNat) encBits) encBool := by
    have hub := ComputableInPolyTime.fst (encProd encIn encBits) encNat |>.comp
      (ComputableInPolyTime.fst (encProd (encProd encIn encBits) encNat) encBits)
    have hinst' := hinst.comp (hub.fst')
    have hβ := (ComputableInPolyTime.snd (encProd encIn encBits) encNat).comp
      (ComputableInPolyTime.fst (encProd (encProd encIn encBits) encNat) encBits)
    have hm := computableInPolyTime_decodeMultsWord.comp hub.snd'
    exact computableInPolyTime_logUpFracCheckWord.comp
      (((encLogUpInstance_modulus_polyTime hinst').prod hβ).prod
        ((encLogUpInstance_witness_polyTime hinst').prod
          ((encLogUpInstance_table_polyTime hinst').prod hm)))
  have hThen : IsOraclePPTOn (encProd encIn encBits) encBool (fun u => do
      let β ← ProbOracleComp.sample (sampleModNat u.1.1 u.1.2.modulus)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat β)
      return logUpFracCheckWord u.1.2.modulus β u.1.2.witness u.1.2.table
        (decodeMultsWord u.2)) :=
    hSample.bind_with (hSend.bind_with (hPost.isOraclePPTOn (Operation := Unit)))
  exact IsOraclePPTOn.cond hAdm hThen ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- `logUpWordVerifier` runs in strict oracle polynomial time in `(coinWidth, inst)` with
`coinWidth` encoded in unary and `inst` in binary (`encLogUpInstance`). -/
theorem isOraclePPTOn_logUpWordVerifier :
    IsOraclePPTOn (encProd encUnary encLogUpInstance) encBool
      (fun p => logUpWordVerifier p.1 p.2) := by
  let encIn := encProd encUnary encLogUpInstance
  have hinst : ComputableInPolyTime (fun p : ℕ × LogUpInstance => p.2) encIn encLogUpInstance :=
    ComputableInPolyTime.snd encUnary encLogUpInstance
  have hwf : ComputableInPolyTime (fun p : ℕ × LogUpInstance => logUpWellFormedWord p.2)
      encIn encBool :=
    computableInPolyTime_logUpWellFormedWord.comp hinst
  have hAsk : IsOraclePPTOn encIn encBits
      (fun p => List.take (multListLimit p.2.modulus p.2.table) <$>
        ProbOracleComp.query ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
      (computableInPolyTime_multListLimit.comp
        ((encLogUpInstance_modulus_polyTime hinst).prod
          (encLogUpInstance_table_polyTime hinst)))
  simpa only [logUpWordVerifier] using
    IsOraclePPTOn.cond hwf (hAsk.bind_with isOraclePPTOn_logUpWordStep)
      ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Fixed-margin `logUpWordVerifier (defaultCoinWidth inst.modulus) inst` is strict oracle
polynomial time in `encLogUpInstance` alone. -/
theorem isOraclePPTOn_logUpWordVerifier_default :
    IsOraclePPTOn encLogUpInstance encBool
      (fun inst => logUpWordVerifier (defaultCoinWidth inst.modulus) inst) := by
  refine isOraclePPTOn_logUpWordVerifier.preprocess
    (prepare := fun inst : LogUpInstance => (defaultCoinWidth inst.modulus, inst)) ?_
  have hq := encLogUpInstance_modulus_polyTime ComputableInPolyTime.id'
  exact (computableInPolyTime_defaultCoinWidth.comp hq).prod ComputableInPolyTime.id'

end Cslib.Crypto.LogUp
