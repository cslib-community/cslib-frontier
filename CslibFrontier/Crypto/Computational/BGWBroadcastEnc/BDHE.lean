/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Word-level Decision `ℓ`-BDHE assumption and Boneh–Gentry–Waters word primitives

Modular exponentiation tables (`expPowMod`, `bgwPowerTable`), bounded-size group-mask sums
(`bgwMaskSum`), and the word-level Decision `ℓ`-Bilinear Diffie–Hellman Exponent
(`DecisionBDHEHard`) assumption over a `PairingGroupFamily`.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.expPowMod`, `bgwPowerTable`: word-level group power tables
  `[g, α • g, …, α ^ m • g]`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwMaskSum`: bounded-length group addition fold over a Boolean
  recipient mask.
* `Cslib.Crypto.BGWBroadcastEnc.BDHEInput`, `encBDHEInput`, `BDHEAdversary`: word-level
  Decision `ℓ`-BDHE challenge tuple and strict-PPT adversary interface.
* `Cslib.Crypto.BGWBroadcastEnc.bdheRealExperiment`, `bdheRandomExperiment`,
  `DecisionBDHEHard`: real and random Decision `ℓ`-BDHE games and hardness assumption.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Uniform element-length bounds and modular power tables -/

/-- Uniform polynomial bit-length bound on `F.encode d x` from `F.exists_length_encode_le`. -/
@[expose] noncomputable def gEncodeBound (F : PrimeOrderGroupFamily) (d : F.Desc) : ℕ :=
  F.exists_length_encode_le.choose *
    ((F.encDesc d).length + 1) ^ F.exists_length_encode_le.choose_spec.choose

theorem length_encode_le_gEncodeBound (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) :
    (F.encode d x).length ≤ gEncodeBound F d :=
  F.exists_length_encode_le.choose_spec.choose_spec d x

@[fun_prop]
theorem computableInPolyTime_gEncodeBound (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (gEncodeBound F) F.encDesc encUnary := by
  let c := F.exists_length_encode_le.choose
  let k := F.exists_length_encode_le.choose_spec.choose
  have h : ComputableInPolyTime (fun d => c * ((F.encDesc d).length + 1) ^ k) F.encDesc encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
      ((ComputableInPolyTime.unary_pow k).comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length F.encDesc)
          (ComputableInPolyTime.const 1)))
  exact h.of_enc_eq fun _ => rfl

/-- Modular exponentiation `(a ^ k) % q` computed by `k` modular multiplications starting from
`1 % q` (returning `0` when `q = 0`). -/
@[expose] def expPowMod (q a k : ℕ) : ℕ :=
  (fun acc => if q = 0 then 0 else (acc * a) % q)^[k] (if q = 0 then 0 else 1 % q)

theorem expPowMod_le (q a k : ℕ) : expPowMod q a k ≤ q := by
  unfold expPowMod
  by_cases hq : q = 0
  · subst hq
    cases k with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply']; simp
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    cases k with
    | zero => simpa [hq] using (Nat.mod_lt 1 hpos).le
    | succ k =>
      rw [Function.iterate_succ_apply']
      simpa [hq] using (Nat.mod_lt _ hpos).le

theorem expPowMod_zmod {q : ℕ} (hq : 0 < q) (a k : ℕ) :
    (expPowMod q a k : ZMod q) = (a : ZMod q) ^ k := by
  have hne : q ≠ 0 := Nat.ne_of_gt hq
  have hstep : (fun acc => if q = 0 then 0 else (acc * a) % q) = fun acc => (acc * a) % q :=
    funext fun _ => ite_eq_right_iff.mpr fun h => absurd h hne
  unfold expPowMod
  rw [hstep, ite_eq_right_iff.mpr fun h => absurd h hne]
  induction k with
  | zero => simp [ZMod.natCast_mod]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

/-- Encoding of modular-exponentiation inputs `((q, a), k)` with binary modulus/base and unary
exponent. -/
abbrev encExpPowModArg : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encProd (encProd encNat encNat) encUnary

@[fun_prop]
theorem computableInPolyTime_expPowMod :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => expPowMod p.1.1 p.1.2 p.2)
      encExpPowModArg encNat := by
  have hid := ComputableInPolyTime.id' (encIn := encExpPowModArg)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.1.1 = 0 then 0 else 1 % p.1.1) encExpPowModArg encNat :=
    (ComputableInPolyTime.decide_eq' hid.fst'.fst' (ComputableInPolyTime.const 0)).ite_decide
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hid.fst'.fst')
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.1.1 = 0 then 0 else (q.2 * q.1.2) % q.1.1)
      (encProd (encProd encNat encNat) encNat) encNat := by
    have hq := ComputableInPolyTime.id' (encIn := encProd (encProd encNat encNat) encNat)
    exact (ComputableInPolyTime.decide_eq' hq.fst'.fst' (ComputableInPolyTime.const 0)).ite_decide
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul' hq.snd' hq.fst'.snd') hq.fst'.fst')
  refine ComputableInPolyTime.iterateWith
    (step := fun p acc => if p.1 = 0 then 0 else (acc * p.2) % p.1)
    hid.fst' hid.snd' hinit hstep hid.fst'.fst'.polyBounded_length ?_
  intro p i _
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (expPowMod_le p.1.1 p.1.2 i)

/-- Word-level power table `[g, α • g, …, α ^ m • g]` of length `m + 1` in `F`. -/
@[expose] def bgwPowerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (α m : ℕ) :
    List (List Bool) :=
  (List.range (m + 1)).map fun k =>
    F.smul (d, expPowMod (F.order d) α k, F.encode d (F.generator d))

@[simp] theorem length_bgwPowerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (α m : ℕ) :
    (bgwPowerTable F d α m).length = m + 1 := by
  simp [bgwPowerTable]

theorem getD_bgwPowerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (α m : ℕ) {k : ℕ}
    (hk : k ≤ m) :
    (bgwPowerTable F d α m).getD k [] =
      F.encode d ((α : ZMod (F.order d)) ^ k • F.generator d) := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  have hlt : k < (List.range (m + 1)).length := by simp; omega
  simp only [bgwPowerTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hk), Option.map_some, Option.getD_some,
    F.smul_encode, expPowMod_zmod hpos]

@[fun_prop]
theorem computableInPolyTime_bgwPowerTable (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : (F.Desc × ℕ) × ℕ => bgwPowerTable F p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encNat) encUnary) (encList encBits) := by
  let encIn := encProd (encProd F.encDesc encNat) encUnary
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hr : ComputableInPolyTime (fun p : (F.Desc × ℕ) × ℕ => List.range (p.2 + 1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hid.snd'
      (ComputableInPolyTime.const 1))
  have hf : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × ℕ) × ℕ =>
        F.smul (q.1.1.1, expPowMod (F.order q.1.1.1) q.1.1.2 q.2,
          F.encode q.1.1.1 (F.generator q.1.1.1)))
      (encProd encIn encUnary) encBits := by
    have hq := ComputableInPolyTime.id' (encIn := encProd encIn encUnary)
    have hd := hq.fst'.fst'.fst'
    have hord := F.computableInPolyTime_order_comp hd
    have hα := hq.fst'.fst'.snd'
    have hk := hq.snd'
    have hexp := computableInPolyTime_expPowMod.comp ((hord.prod hα).prod hk)
    exact F.computableInPolyTime_smul_comp hd hexp (F.computableInPolyTime_encode_generator hd)
  exact ComputableInPolyTime.mapWithInput hr hf

/-! ### Bounded group-mask fold -/

/-- Step function for `bgwMaskSum`: if `S.getD j false && decide (j ≠ skip)`, add
`table.getD (ℓ + offset - j) []` into `acc` and cap length at `cap`. -/
@[expose] def bgwMaskSumStep (F : PrimeOrderGroupFamily) (par : F.Desc × ℕ × List (List Bool) ×
    List Bool × ℕ × ℕ × ℕ) (acc : List Bool) (j : ℕ) : List Bool :=
  let (d, cap, table, S, ℓ, offset, skip) := par
  if S.getD j false && decide (j ≠ skip) then
    let next := F.add (d, acc, table.getD (ℓ + offset - j) [])
    if next.length ≤ cap then next else []
  else acc

/-- Word-level sum over `j ∈ List.range ℓ` for which `S.getD j false = true` and `j ≠ skip`,
adding `table.getD (ℓ + offset - j) []` onto `initWord` with element-length cap `cap`. -/
@[expose] def bgwMaskSum (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ) (initWord : List Bool) :
    List Bool :=
  (List.range ℓ).foldl (bgwMaskSumStep F (d, cap, table, S, ℓ, offset, skip)) initWord

private theorem bgwMaskSum_range_aux (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (init : F.Carrier d) (elem : ℕ → F.Carrier d)
    (htab : ∀ j < ℓ, S.getD j false = true → j ≠ skip →
      table.getD (ℓ + offset - j) [] = F.encode d (elem j))
    (k : ℕ) (hk : k ≤ ℓ) :
    (List.range k).foldl (bgwMaskSumStep F (d, cap, table, S, ℓ, offset, skip))
        (F.encode d init) =
      F.encode d (init + ∑ j ∈ (Finset.range k).filter (fun j => S.getD j false = true ∧ j ≠ skip),
        elem j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < ℓ := Nat.lt_of_succ_le hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hk'.le]
    dsimp only [bgwMaskSumStep]
    by_cases hcond : S.getD k false = true ∧ k ≠ skip
    · have hbool : (S.getD k false && decide (k ≠ skip)) = true := by
        rw [hcond.1, decide_eq_true hcond.2, Bool.and_self]
      have hfil : (Finset.range (k + 1)).filter (fun j => S.getD j false = true ∧ j ≠ skip) =
          insert k ((Finset.range k).filter fun j => S.getD j false = true ∧ j ≠ skip) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        exact ite_eq_left_iff.mpr fun hn => absurd hcond hn
      rw [hbool]
      simp only [↓reduceIte, htab k hk' hcond.1 hcond.2, F.add_encode]
      have hlen : (F.encode d ((init + ∑ j ∈ (Finset.range k).filter
          (fun j => S.getD j false = true ∧ j ≠ skip), elem j) + elem k)).length ≤ cap := hcap _
      rw [ite_eq_left_iff.mpr (fun hn => absurd hlen hn), hfil, Finset.sum_insert (by simp),
        add_comm (elem k), add_assoc]
    · have hS_false : (S.getD k false && decide (k ≠ skip)) = false := by
        by_cases hs : S.getD k false = true
        · have hkn : k = skip := by_contra fun h => hcond ⟨hs, h⟩
          rw [hs, decide_eq_false (not_not.mpr hkn), Bool.and_false]
        · rw [Bool.eq_false_iff.mpr hs, Bool.false_and]
      have hfil : (Finset.range (k + 1)).filter (fun j => S.getD j false = true ∧ j ≠ skip) =
          (Finset.range k).filter fun j => S.getD j false = true ∧ j ≠ skip := by
        rw [Finset.range_add_one, Finset.filter_insert]
        exact ite_eq_right_iff.mpr fun h => absurd h hcond
      rw [hS_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfil]

theorem bgwMaskSum_eq (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (init : F.Carrier d) (elem : ℕ → F.Carrier d)
    (htab : ∀ j < ℓ, S.getD j false = true → j ≠ skip →
      table.getD (ℓ + offset - j) [] = F.encode d (elem j)) :
    bgwMaskSum F cap d table S ℓ offset skip (F.encode d init) =
      F.encode d (init + ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ =>
          S.getD j.val false = true ∧ j.val ≠ skip), elem j.val) := by
  unfold bgwMaskSum
  rw [bgwMaskSum_range_aux F cap d hcap table S ℓ offset skip init elem htab ℓ le_rfl]
  congr 2
  refine (Finset.sum_bij (fun (j : Fin ℓ) _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    exact ⟨j.isLt, hj⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb.2, rfl⟩

/-- Encoded tuple of parameters and initial accumulator passed to `bgwMaskSum`. -/
abbrev encMaskSumArg (F : PrimeOrderGroupFamily) :
    (F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd (encList encBits) (encProd encBits
    (encProd encUnary (encProd encUnary (encProd encUnary encBits))))))

private theorem computableInPolyTime_bgwMaskSumStep (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun q : ((F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ) × List Bool) × ℕ =>
        bgwMaskSumStep F q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd F.encDesc (encProd encUnary (encProd (encList encBits)
        (encProd encBits (encProd encUnary (encProd encUnary encUnary)))))) encBits) encUnary)
      encBits := by
  dsimp only [bgwMaskSumStep]
  let encQ := encProd (encProd (encProd F.encDesc (encProd encUnary (encProd (encList encBits)
    (encProd encBits (encProd encUnary (encProd encUnary encUnary)))))) encBits) encUnary
  have hq := ComputableInPolyTime.id' (encIn := encQ)
  have hd := hq.fst'.fst'.fst'
  have hcap := hq.fst'.fst'.snd'.fst'
  have htab := hq.fst'.fst'.snd'.snd'.fst'
  have hS := hq.fst'.fst'.snd'.snd'.snd'.fst'
  have hℓ := hq.fst'.fst'.snd'.snd'.snd'.snd'.fst'
  have hoff := hq.fst'.fst'.snd'.snd'.snd'.snd'.snd'.fst'
  have hskip := hq.fst'.fst'.snd'.snd'.snd'.snd'.snd'.snd'
  have hacc := hq.fst'.snd'
  have hj := hq.snd'
  have hidx := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_add' hℓ hoff).prod hj)
  have hentry := ComputableInPolyTime.listGetDWithInput htab hidx ([] : List Bool)
  have hnext := F.computableInPolyTime_add_comp hd hacc hentry
  have hlen := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length encBool (encL := encBits)).comp hnext).prod hcap)
  have hbranch := hlen.ite' hnext (ComputableInPolyTime.const ([] : List Bool))
  have hbit := ComputableInPolyTime.bitsGetDWithInput hS hj false
  have hne : ComputableInPolyTime (fun q : ((F.Desc × ℕ × List (List Bool) × List Bool ×
        ℕ × ℕ × ℕ) × List Bool) × ℕ => decide (q.2 ≠ q.1.1.2.2.2.2.2.2)) encQ encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' hj hskip)).of_enc_eq fun q => by
        by_cases h : q.2 = q.1.1.2.2.2.2.2.2 <;> simp [h]
  have hcond : ComputableInPolyTime (fun q : ((F.Desc × ℕ × List (List Bool) × List Bool ×
        ℕ × ℕ × ℕ) × List Bool) × ℕ =>
      q.1.1.2.2.2.1.getD q.2 false && decide (q.2 ≠ q.1.1.2.2.2.2.2.2)) encQ encBool :=
    hbit.bool_and' hne
  exact (ComputableInPolyTime.ite' hcond hbranch hacc).of_enc_eq fun q => by
    simp only [Function.comp_def, decide_eq_true_eq]

private theorem bgwMaskSum_foldl_length_le (F : PrimeOrderGroupFamily)
    (par : F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ) (initWord : List Bool)
    (l : List ℕ) :
    (l.foldl (bgwMaskSumStep F par) initWord).length ≤ max initWord.length par.2.1 := by
  induction l generalizing initWord with
  | nil => exact le_max_left _ _
  | cons a as ih =>
    rw [List.foldl_cons]
    refine (ih _).trans (max_le ?_ (le_max_right _ _))
    dsimp only [bgwMaskSumStep]
    split_ifs with h1 h2
    · exact h2.trans (le_max_right _ _)
    · simp
    · exact le_max_left _ _

@[fun_prop]
theorem computableInPolyTime_bgwMaskSum (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ × List Bool =>
        bgwMaskSum F p.2.1 p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2)
      (encMaskSumArg F) encBits := by
  let encIn := encMaskSumArg F
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hpar : ComputableInPolyTime
      (fun p : F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ × List Bool =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1))
      encIn
      (encProd F.encDesc (encProd encUnary (encProd (encList encBits) (encProd encBits
        (encProd encUnary (encProd encUnary encUnary)))))) :=
    hid.fst'.prod (hid.snd'.fst'.prod (hid.snd'.snd'.fst'.prod (hid.snd'.snd'.snd'.fst'.prod
      (hid.snd'.snd'.snd'.snd'.fst'.prod (hid.snd'.snd'.snd'.snd'.snd'.fst'.prod
        hid.snd'.snd'.snd'.snd'.snd'.snd'.fst')))))
  have hlist := ComputableInPolyTime.range.comp hid.snd'.snd'.snd'.snd'.fst'
  have hinit := hid.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hB : PolyBounded (fun p : F.Desc × ℕ × List (List Bool) × List Bool × ℕ × ℕ × ℕ ×
        List Bool => (encIn p).length)
      (fun p => max p.2.2.2.2.2.2.2.length p.2.1) := by
    have h0 := hinit.polyBounded_length.mono fun p =>
      by simp only [encBits_apply]; exact le_rfl
    have hc := hid.snd'.fst'.polyBounded_length.mono fun p =>
      by simp only [encUnary_apply, List.length_replicate]; exact le_rfl
    exact (h0.add hc).mono fun p => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  exact ComputableInPolyTime.foldlWith (encIn := encIn)
    hpar hlist hinit (computableInPolyTime_bgwMaskSumStep F) hB fun p i _ =>
      bgwMaskSum_foldl_length_le F _ p.2.2.2.2.2.2.2 ((List.range p.2.2.2.2.1).take i)

/-! ### Decision `ℓ`-BDHE experiment and assumption -/

/-- A word-level Decision `ℓ`-BDHE challenge tuple `(d, pk₁*, pk₂*, h, Z)` where `pk₁*` omits
exponent `ℓ + 1`, `pk₂*` holds `[g₁, α•g₁, …, α^ℓ•g₁]`, `h = t•g₁`, and `Z` is either
`(t * α^(ℓ+1)) • e(g₀, g₁)` or a uniform element of `GT`. -/
structure BDHEInput (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Base-group power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
  g₁Powers : List (List Bool)
  /-- Companion-group power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
  g₂Powers : List (List Bool)
  /-- Challenge companion element `t • g₁`. -/
  hWord : List Bool
  /-- Target pairing element word (real session key or uniform `GT` element). -/
  candWord : List Bool

/-- Bit-string encoding of a word-level Decision `ℓ`-BDHE challenge tuple. -/
@[expose] def encBDHEInput (P : PairingGroupFamily) : BDHEInput P ↪ List Bool where
  toFun x := encProd P.G₀.encDesc (encProd (encList encBits) (encProd (encList encBits)
    (encProd encBits encBits))) (x.desc, (x.g₁Powers, (x.g₂Powers, (x.hWord, x.candWord))))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd (encList encBits) (encProd (encList encBits)
      (encProd encBits encBits)))).injective h
    rcases a with ⟨d₁, p1₁, p2₁, h₁, c₁⟩
    rcases b with ⟨d₂, p1₂, p2₂, h₂, c₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Word-level Decision `ℓ`-BDHE distinguisher taking `(n, inp)` and returning `Bool`. -/
abbrev BDHEAdversary (P : PairingGroupFamily) := ℕ → BDHEInput P → ProbComp Bool

/-- Uniform strict-PPT predicate on Decision `ℓ`-BDHE distinguishers. -/
@[expose] def BDHEAdversary.IsPPT {P : PairingGroupFamily} (A : BDHEAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encBDHEInput P)) encBool (fun input => A input.1 input.2)

/-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
@[expose] noncomputable def bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.range (2 * ℓ + 1)).map fun k =>
    if k = ℓ + 1 then [] else P.G₀.encode d (pkPow (P.G₀.generator d) α k)

/-- Companion `G₁` power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
@[expose] noncomputable def bdheG₂Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.range (ℓ + 1)).map fun k => P.G₁.encode d (pkPow (P.G₁.generator d) α k)

@[simp] theorem length_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : (bdheG₁Powers P d ℓ α).length = 2 * ℓ + 1 := by
  simp [bdheG₁Powers]

@[simp] theorem length_bdheG₂Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : (bdheG₂Powers P d ℓ α).length = ℓ + 1 := by
  simp [bdheG₂Powers]

theorem getD_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) {k : ℕ} (hk : k ≤ 2 * ℓ) (hne : k ≠ ℓ + 1) :
    (bdheG₁Powers P d ℓ α).getD k [] = P.G₀.encode d (pkPow (P.G₀.generator d) α k) := by
  simp only [bdheG₁Powers, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hk), Option.map_some, Option.getD_some, hne,
    ↓reduceIte]

theorem getD_bdheG₂Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) {k : ℕ} (hk : k ≤ ℓ) :
    (bdheG₂Powers P d ℓ α).getD k [] = P.G₁.encode d (pkPow (P.G₁.generator d) α k) := by
  simp only [bdheG₂Powers, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hk), Option.map_some, Option.getD_some]

/-- Real-key world of the Decision `ℓ`-BDHE experiment: `candWord` is the encoded session key
`((t * α ^ (ℓ n + 1)) • P.pair d (P.G₀.generator d) (P.G₁.generator d))`. -/
@[expose] noncomputable def bdheRealExperiment (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let key := sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t
  let inp : BDHEInput P := ⟨d, bdheG₁Powers P d (ℓ n) α, bdheG₂Powers P d (ℓ n) α,
    P.G₁.encode d (t • P.G₁.generator d), P.GT.encode d key⟩
  ProbComp.eval (A n inp)

/-- Random-key world of the Decision `ℓ`-BDHE experiment: `candWord` is `z • P.GT.generator d`
for an independently drawn uniform `z : ZMod (P.G₀.order d)` (uniform over `P.GT.Carrier d`). -/
@[expose] noncomputable def bdheRandomExperiment (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : BDHEInput P := ⟨d, bdheG₁Powers P d (ℓ n) α, bdheG₂Powers P d (ℓ n) α,
    P.G₁.encode d (t • P.G₁.generator d), P.GT.encode d (z • P.GT.generator d)⟩
  ProbComp.eval (A n inp)

/-- Alias for `bdheRealExperiment`. -/
noncomputable abbrev bdheRealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game :=
  bdheRealExperiment P ℓ setup A n

/-- Alias for `bdheRandomExperiment`. -/
noncomputable abbrev bdheRandomGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game :=
  bdheRandomExperiment P ℓ setup A n

/-- The word-level Decision `ℓ`-Bilinear Diffie–Hellman Exponent assumption for a pairing family
`P` and setup law `setup`: for every polynomially bounded user-count schedule `ℓ` with `1 ≤ ℓ n`,
every uniform strict-PPT distinguisher has negligible advantage between `bdheRealGame` and
`bdheRandomGame`. This is novel to this library and is a hypothesis, not a theorem.

Compared to textbook symmetric-group Decision `ℓ`-BDHE, this formulation uses asymmetric pairing
groups `(P.G₀, P.G₁, P.GT)` with explicit word-level power tables (`g₁Powers` in `G₀` punctured at
`ℓ + 1`, `g₂Powers` in `G₁` up to `ℓ`), an arbitrary setup law `setup : ℕ → PMF P.G₀.Desc`, and a
uniform strict-PPT Turing-machine distinguisher clocked in `encBDHEInput`. -/
@[expose] def DecisionBDHEHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
    ∀ A : BDHEAdversary P, A.IsPPT →
      Negligible fun n => Game.advantage (bdheRealGame P ℓ setup A n)
        (bdheRandomGame P ℓ setup A n)

end Cslib.Crypto.BGWBroadcastEnc
