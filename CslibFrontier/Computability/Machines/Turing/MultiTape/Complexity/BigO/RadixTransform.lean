/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composable `linearPolyBox` combinators and streaming cyclic-radix transforms

Provides reusable `Turing.MultiTapeTM.ComputableInO` building blocks parameterized by the
`linearPolyBox` time/space envelope from `BigO.RadixSort`:
* Composable wrappers for `List.range`, `streamMapWith`, `listMap_getD`, `listZipWith`, and
  `streamFold` (`computableInO_streamFold_box`).
* Streaming `L`-pass cyclic-radix transform (`computableInO_radixTransform_box`) realizing
  `Schonhage.DenseRect.radixTransform` in `O((bOut ^ L * T + 1) * poly(W))` native multi-tape TM
  time and space.
* Streaming fixed-chunk integer summation (`chunkSumLoop`, `chunkSumLoop_spec`,
  `computableInO_chunkSum_box`) summing consecutive `D`-element blocks in a single linear pass.

## Main definitions

* `Turing.MultiTapeTM.chunkSumLoop`: single-pass streaming sum of consecutive `D`-element chunks.

## Main results

* `Turing.MultiTapeTM.computableInO_radixTransform_box`: `linearPolyBox` native `MultiTapeTM`
  realization of `DenseRect.radixTransform`.
* `Turing.MultiTapeTM.computableInO_chunkSum_box`, `.chunkSumLoop_spec`: specification and
  `linearPolyBox` native `MultiTapeTM` realization of `chunkSumLoop`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
open ComputableInPolyTime

/-! ### 1. Bit-size, list, and finite-table helpers -/

/-- Quotient and remainder of a row-major index `i * n + j` when `j < n`. -/
theorem div_mod_rowMajor {n i j : ℕ} (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hj
  exact ⟨by rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, add_zero],
    by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

/-- Coarse additive upper bound on `(a + c).size`. -/
theorem nat_size_add_const_le (a c : ℕ) : (a + c).size ≤ a.size + c.size + 1 :=
  (Nat.size_add_le_max a c).trans (by omega)

/-- Bit-size bound for one Horner / radix accumulation step `d + b * acc`. -/
theorem size_add_mul_le (b c acc d : ℕ) (hb : b.size ≤ c) (hd : d.size ≤ c) :
    (d + b * acc).size ≤ acc.size + 2 * c + 1 := by
  have hm := Nat.size_mul_le b acc
  have ha := nat_size_add_const_le (b * acc) d
  rw [add_comm]
  omega

/-- Bit-size bound `(b ^ k).size ≤ c * k + 1` whenever `b ≤ 2 ^ c`. -/
theorem pow_size_le_mul {b k : ℕ} (c : ℕ) (hb : b ≤ 2 ^ c) : (b ^ k).size ≤ c * k + 1 := by
  refine Nat.size_le.mpr ?_
  calc b ^ k ≤ (2 ^ c) ^ k := Nat.pow_le_pow_left hb k
    _ = 2 ^ (c * k) := (pow_mul 2 c k).symm
    _ < 2 ^ (c * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

private theorem int_abs_le_two_pow_size (z : ℤ) : |z| ≤ (2 : ℤ) ^ z.natAbs.size := by
  have h : (z.natAbs : ℤ) < (2 : ℤ) ^ z.natAbs.size := by exact_mod_cast Nat.lt_size_self z.natAbs
  exact (Int.natCast_natAbs z).symm ▸ h.le

private theorem abs_le_two_pow_listMax_encIntBin {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) :
    |x| ≤ (2 : ℤ) ^ listMax (fun z => (encIntBin z).length) xs :=
  (int_abs_le_two_pow_size x).trans (pow_le_pow_right₀ (by decide)
    ((Nat.le_succ _).trans ((length_encIntBin x).symm.le.trans
      (le_listMax (f := fun z => (encIntBin z).length) hx))))

private theorem int_size_of_abs_le_mul_two_pow {z : ℤ} {c b : ℕ} (h : |z| ≤ (c : ℤ) * 2 ^ b) :
    z.natAbs.size ≤ c.size + b := by
  have hnat : z.natAbs ≤ c * 2 ^ b := by
    have h' : (z.natAbs : ℤ) ≤ ((c * 2 ^ b : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    exact_mod_cast h'
  refine Nat.size_le.mpr (lt_of_le_of_lt hnat ?_)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self c) (Nat.two_pow_pos b)

/-- Every `List.getD` result is either the default value or a member of the list. -/
theorem getD_mem_or_eq {β : Type} (l : List β) (i : ℕ) (dflt : β) :
    l.getD i dflt = dflt ∨ l.getD i dflt ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < l.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact Or.inr (List.getElem_mem hlt)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    exact Or.inl rfl

/-- Membership witness for `List.zipWith`. -/
theorem mem_zipWith_exists {α β γ : Type} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {c : γ},
      c ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = c
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | a :: t₁, b :: t₂, c, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_self .., rfl⟩
    · obtain ⟨a', ha', b', hb', heq⟩ := mem_zipWith_exists h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', heq⟩

/-- Uniform encoded-element length bound for a batch `List.getD` gather. -/
theorem mem_map_getD_len_le {ι β : Type} (encB : β ↪ List Bool) (dflt : β)
    {tabFn : ι → List β} {qFn : ι → List ℕ} {W : ι → ℕ}
    (htab : ∃ c, ∀ x, ∀ y ∈ tabFn x, (encB y).length ≤ c * (W x + 1)) :
    ∃ c, ∀ x, ∀ y ∈ (qFn x).map (fun i => (tabFn x).getD i dflt),
      (encB y).length ≤ c * (W x + 1) := by
  obtain ⟨cT, hcT⟩ := htab
  refine ⟨max cT (encB dflt).length, fun x y hy => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  rcases getD_mem_or_eq (tabFn x) i dflt with hdef | hmem
  · rw [hdef]
    exact (le_max_right cT _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact (hcT x _ hmem).trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- Uniform encoded-pair length bound for `List.zipWith Prod.mk`. -/
theorem mem_zipWith_mk_len_le {ι α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {L1 : ι → List α} {L2 : ι → List β} {W : ι → ℕ}
    (h1 : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2 : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ c, ∀ x, ∀ p ∈ List.zipWith Prod.mk (L1 x) (L2 x),
      (encProd encA encB p).length ≤ c * (W x + 1) := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨2 * c1 + c2 + 1, fun x ⟨a, b⟩ hmem => ?_⟩
  obtain ⟨a', ha, b', hb, heq⟩ := mem_zipWith_exists hmem
  cases heq
  have ha' := hc1 x a ha
  have hb' := hc2 x b hb
  rw [length_encProd]
  nlinarith

private theorem polyTime_bounded_table (f : ℕ → ℤ) :
    ∀ k : ℕ, ComputableInPolyTime (fun n => if n < k then f n else 0) encNat encIntBin
  | 0 => (const (encIn := encNat) (encOut := encIntBin) (0 : ℤ)).of_enc_eq fun _ => by simp
  | k + 1 =>
    (((id' (encIn := encNat)).beq (const k)).ite' (const (f k))
      (polyTime_bounded_table f k)).of_enc_eq fun n => by
        congr 1
        by_cases h : n = k
        · subst h
          simp
        · simp only [beq_iff_eq, h, ↓reduceIte, Nat.lt_succ_iff]
          by_cases hlt : n < k <;> simp [hlt, show (n ≤ k) ↔ n < k by omega]

/-- Any periodic integer table `f s = f (s % b)` with `0 < b` is polynomial-time computable. -/
theorem polyTime_mod_table {b : ℕ} (hb : 0 < b) (f : ℕ → ℤ)
    (hmod : ∀ s, f s = f (s % b)) : ComputableInPolyTime f encNat encIntBin :=
  ((polyTime_bounded_table f b).comp (binary_mod' (id' (encIn := encNat)) (const b))).of_enc_eq
    fun s => by simp [Nat.mod_lt s hb, hmod s]

/-! ### 2. Composable `linearPolyBox` combinators -/

private theorem log2_le_size (n : ℕ) : Nat.log2 n ≤ n.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · exact ((Nat.log2_lt hpos.ne').mpr (Nat.lt_size_self n)).le

private theorem BigOLe.log2_linear_of_size {ι : Type*} {N W M : ι → ℕ}
    (hM : M ≼ N) (hNsz : (fun x => (N x).size) ≼ W) :
    (fun x => Nat.log2 (M x + 1)) ≼ W := by
  obtain ⟨c1, hc1⟩ := hM
  obtain ⟨c2, hc2⟩ := hNsz
  refine ⟨c1.size + c2 + 5, fun x => ?_⟩
  have h1 : Nat.log2 (M x + 1) ≤ (c1 * (N x + 1) + 1).size :=
    (log2_mono (Nat.add_le_add_right (hc1 x) 1)).trans (log2_le_size _)
  have h2 : (c1 * (N x + 1) + 1).size ≤ c1.size + (N x).size + 4 := by
    have ha := nat_size_add_const_le (c1 * (N x + 1)) 1
    have hm := Nat.size_mul_le c1 (N x + 1)
    have hn := nat_size_add_const_le (N x) 1
    have h1s : (1 : ℕ).size = 1 := by decide
    omega
  have h3 := hc2 x
  nlinarith

/-- A uniform linear bound on list entries yields `listMax f (L x) ≼ W`. -/
theorem BigOLe.listMax_of_mem_le {ι α : Type*} {L : ι → List α} {f : α → ℕ} {W : ι → ℕ}
    {c : ℕ} (h : ∀ x, ∀ a ∈ L x, f a ≤ c * (W x + 1)) :
    (fun x => listMax f (L x)) ≼ W :=
  ⟨c, fun x => listMax_le (h x)⟩

/-- If `M ≼ N` and `N.size ≼ W`, then `M.size ≼ W`. -/
theorem BigOLe.size_of_le_bound {ι : Type*} {M N W : ι → ℕ}
    (hM : M ≼ N) (hNsz : (fun x => (N x).size) ≼ W) :
    (fun x => (M x).size) ≼ W := by
  obtain ⟨c1, hc1⟩ := hM
  obtain ⟨c2, hc2⟩ := hNsz
  refine ⟨c1.size + c2 + 3, fun x => ?_⟩
  have h1s : (1 : ℕ).size = 1 := by decide
  have h1 : (M x).size ≤ c1.size + (N x).size + 2 :=
    (Nat.size_le_size (hc1 x)).trans ((Nat.size_mul_le _ _).trans
      (by have := nat_size_add_const_le (N x) 1; omega))
  have := hc2 x
  nlinarith

/-- Any constant function fits in any `linearPolyBox` envelope. -/
theorem computableInO_const_box {ι α : Type} {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} (d : ℕ) (a : α) :
    ComputableInO (fun _ : ι => a) encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) :=
  (ComputableInO.constZero a).weaken BigOLe.linearPolyBox_base
    (BigOLe.of_le fun _ => Nat.zero_le _)

/-- Lift `List.range` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listRange_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dN : ℕ} {nFn : ι → ℕ}
    (hn : ComputableInO nFn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dN)
      (fun x => linearPolyBox (E x) (N x) (W x) dN))
    (hn_len : nFn ≼ N) (hn_sz : (fun x => (encNat (nFn x)).length) ≼ W) :
    ∃ d, ComputableInO (fun x => List.range (nFn x)) encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dr, hr⟩ := computableInO_listRange
  let D := max dN dr
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) dN +
      (nFn x + 1) * ((encNat (nFn x)).length + 1) ^ dr) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)).add
      (BigOLe.mul_pow_linearPolyBox (hn_len.add (BigOLe.const 1 N))
        (hn_sz.add (BigOLe.const 1 W)) (le_max_right _ _))
  exact ⟨D, (hr.comp hn).weaken hstep hstep⟩

/-- Lift `computableInO_streamMapWith` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_streamMapWith_box {ι σ α β : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {dP dL : ℕ} {pFn : ι → σ} {LFn : ι → List α} {f : σ × α → β}
    (hP : ComputableInO pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hL : ComputableInO LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hf : ComputableInPolyTime f (encProd encS encA) encB)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInO (fun x => (LFn x).map fun a => f (pFn x, a)) encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith f hf
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max (max dP dL) dm) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun x => (encProd encS (encList encA) (pFn x, LFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.width_linearPolyBox hP_sz hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ hD1).add (BigOLe.const 1 _)))
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) (max dP dL) +
      ((encProd encS (encList encA) (pFn x, LFn x)).length +
        ((LFn x).length + 1) *
          ((encS (pFn x)).length + listMax (fun a => (encA a).length) (LFn x) + 1) ^ dm)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N))
        ((hP_sz.add (BigOLe.listMax_of_mem_le hc)).add (BigOLe.const 1 W)) (by omega)))
  exact ⟨D, (hm.comp (computableInO_prod_box hP hL)).weaken hstep hstep⟩

/-- Lift batch `List.getD` table lookup into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listMap_getD_box {ι β : Type}
    {encIn : ι ↪ List Bool} {encB : β ↪ List Bool}
    {N W : ι → ℕ} {dT dQ : ℕ} (dflt : β) {tabFn : ι → List β} {qFn : ι → List ℕ}
    (hT : ComputableInO tabFn encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dT))
    (hQ : ComputableInO qFn encIn (encList encNat)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dQ))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hT_len : (fun x => (tabFn x).length) ≼ N)
    (hT_mem : ∃ c, ∀ x, ∀ b ∈ tabFn x, (encB b).length ≤ c * (W x + 1))
    (hQ_len : (fun x => (qFn x).length) ≼ N)
    (hQ_mem : ∃ c, ∀ x, ∀ i ∈ qFn x, (encNat i).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInO (fun x => (qFn x).map fun idx => (tabFn x).getD idx dflt)
      encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨dg, hg⟩ := computableInO_listMap_getD encB
  obtain ⟨cT, hcT⟩ := hT_mem
  obtain ⟨cQ, hcQ⟩ := hQ_mem
  have hd0 := computableInO_const_box (encIn := encIn) (encA := encB) (N := N) (W := W) 0 dflt
  let D := max (max (max (max 0 dT) dQ) dg) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlen : (fun x => (tabFn x).length + (qFn x).length) ≼ N := hT_len.add hQ_len
  have hpair : (fun x => (encProd (encProd encB (encList encB)) (encList encNat)
      ((dflt, tabFn x), qFn x)).length) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.const (4 * (encB dflt).length + 3) _).add
        ((BigOLe.encList_linearPolyBox encB hT_len ⟨cT, hcT⟩ hD1).const_mul 2)).add
        (BigOLe.encList_linearPolyBox encNat hQ_len ⟨cQ, hcQ⟩ hD1))
  have hW : (fun x => Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
      listMax (fun b => (encB b).length) (tabFn x) +
      listMax (fun i => (encNat i).length) (qFn x) + 1) ≼ W :=
    ((((BigOLe.log2_linear_of_size hlen hNsz).add (BigOLe.const (encB dflt).length W)).add
      (BigOLe.listMax_of_mem_le hcT)).add (BigOLe.listMax_of_mem_le hcQ)).add (BigOLe.const 1 W)
  have hstep : (fun x => linearPolyBox (encIn x).length (N x) (W x) (max (max 0 dT) dQ) +
      ((encProd (encProd encB (encList encB)) (encList encNat) ((dflt, tabFn x), qFn x)).length +
        ((tabFn x).length + (qFn x).length + 1) *
          (Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
            listMax (fun b => (encB b).length) (tabFn x) +
            listMax (fun i => (encNat i).length) (qFn x) + 1) ^ dg)) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 N)) hW (by omega)))
  exact ⟨D, (hg.comp (computableInO_prod_box (computableInO_prod_box hd0 hT) hQ)).weaken
    hstep hstep⟩

/-- Lift pointwise `List.zipWith` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listZipWith_box {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {E N W : ι → ℕ} {d1 d2 : ℕ} {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInO L1 encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) d1)
      (fun x => linearPolyBox (E x) (N x) (W x) d1))
    (h2 : ComputableInO L2 encIn (encList encB)
      (fun x => linearPolyBox (E x) (N x) (W x) d2)
      (fun x => linearPolyBox (E x) (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ N)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInO (fun x => List.zipWith (Function.curry f) (L1 x) (L2 x))
      encIn (encList encC)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dz, hz⟩ := computableInO_listZipWith f hf
  obtain ⟨c1, hc1⟩ := h1_mem
  obtain ⟨c2, hc2⟩ := h2_mem
  let D := max (max (max d1 d2) dz) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlen : (fun x => (L1 x).length + (L2 x).length) ≼ N := h1_len.add h2_len
  have hpair : (fun x => (encProd (encList encA) (encList encB) (L1 x, L2 x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.encList_linearPolyBox encA h1_len ⟨c1, hc1⟩ hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encB h2_len ⟨c2, hc2⟩ hD1).add (BigOLe.const 1 _)))
  have hW : (fun x => Nat.log2 ((L1 x).length + (L2 x).length + 1) +
      listMax (fun a => (encA a).length) (L1 x) +
      listMax (fun b => (encB b).length) (L2 x) + 1) ≼ W :=
    (((BigOLe.log2_linear_of_size hlen hNsz).add (BigOLe.listMax_of_mem_le hc1)).add
      (BigOLe.listMax_of_mem_le hc2)).add (BigOLe.const 1 W)
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) (max d1 d2) +
      ((encProd (encList encA) (encList encB) (L1 x, L2 x)).length +
        ((L1 x).length + (L2 x).length + 1) *
          (Nat.log2 ((L1 x).length + (L2 x).length + 1) +
            listMax (fun a => (encA a).length) (L1 x) +
            listMax (fun b => (encB b).length) (L2 x) + 1) ^ dz)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 N)) hW (by omega)))
  exact ⟨D, (hz.comp (computableInO_prod_box h1 h2)).weaken hstep hstep⟩

/-- Lift a `ComputableInO.streamFold` certificate into a `linearPolyBox` certificate. -/
theorem computableInO_streamFold_box {ι σ α γ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {E N W : ι → ℕ} {dI dX dsf : ℕ} {initFn : ι → σ} {xsFn : ι → List α}
    {f : σ × List α → γ} {Wst : σ × List α → ℕ}
    (hf : ComputableInO f (encStreamInput encS encA) encOut
      (fun q => (encStreamInput encS encA q).length + (q.2.length + 1) * (Wst q + 1) ^ dsf)
      (fun q => (Wst q + 1) ^ dsf + (q.2.length + 1) * (Wst q + 1)))
    (hinit : ComputableInO initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hxs : ComputableInO xsFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dX)
      (fun x => linearPolyBox (E x) (N x) (W x) dX))
    (hinit_len : (fun x => (encS (initFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ a ∈ xsFn x, (encA a).length ≤ c * (W x + 1))
    (hWst : (fun x => Wst (initFn x, xsFn x)) ≼ W) :
    ∃ d, ComputableInO (fun x => f (initFn x, xsFn x)) encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨cX, hcX⟩ := hxs_mem
  let D := max (max dI dX) (max dsf 1)
  have hD1 : 1 ≤ D := (le_max_right dsf 1).trans (le_max_right _ _)
  have hstream_len : (fun x => (encStreamInput encS encA (initFn x, xsFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by dsimp only [encStreamInput]; enc_len).trans
      (((BigOLe.width_linearPolyBox hinit_len hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hxs_len ⟨cX, hcX⟩ hD1).add (BigOLe.const 1 _)))
  exact ⟨D, (hf.comp (computableInO_prod_box hinit hxs)).weaken
    ((BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hstream_len.add (BigOLe.mul_pow_linearPolyBox (hxs_len.add (BigOLe.const 1 N))
        (hWst.add (BigOLe.const 1 W)) (by omega))))
    ((BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      ((BigOLe.pow_linearPolyBox (hWst.add (BigOLe.const 1 W)) (by omega)).add
        (BigOLe.mul_linearPolyBox (hxs_len.add (BigOLe.const 1 N))
          (hWst.add (BigOLe.const 1 W)) hD1)))⟩

/-! ### 3. Streaming cyclic-radix transform (`DenseRect.radixTransform`) -/

private structure RadixPassState where
  rem : ℕ
  acc : ℤ

private enc_structure encRadixPassState : RadixPassState where
  rem : encNat, acc : encIntBin

private def radixPassNext (bIn : ℕ) (w : ℕ → ℤ) (q : RadixPassState × ℤ) : RadixPassState :=
  let (st, x) := q
  if st.rem + 1 = bIn then ⟨0, 0⟩ else ⟨st.rem + 1, st.acc + w st.rem * x⟩

private def radixPassEmit (bIn : ℕ) (w : ℕ → ℤ) (q : RadixPassState × ℤ) : List ℤ :=
  let (st, x) := q
  if st.rem + 1 = bIn then [st.acc + w st.rem * x] else []

private theorem radixPassLoop_eq_streamEmit (bIn : ℕ) (w : ℕ → ℤ)
    (r : ℕ) (acc : ℤ) (xs : List ℤ) :
    encList encIntBin (radixPassLoop bIn w r acc xs) =
      streamEmit (radixPassNext bIn w) (fun q => encList encIntBin (radixPassEmit bIn w q))
        ⟨r, acc⟩ xs := by
  induction xs generalizing r acc with
  | nil => rfl
  | cons x t ih =>
    rw [radixPassLoop, streamEmit]
    by_cases h : r + 1 = bIn
    · rw [ite_eq_left h, show radixPassNext bIn w _ = ⟨0, 0⟩ by simp [radixPassNext, h],
        show radixPassEmit bIn w _ = [acc + w r * x] by simp [radixPassEmit, h], ← ih,
        ← encList_append]
      rfl
    · rw [ite_eq_right h,
        show radixPassNext bIn w _ = ⟨r + 1, acc + w r * x⟩ by simp [radixPassNext, h],
        show radixPassEmit bIn w _ = [] by simp [radixPassEmit, h], ← ih, ← encList_append]
      rfl

private theorem radixPass_streamState_inv {bIn : ℕ} (hb : 0 < bIn) (w : ℕ → ℤ)
    (hw_abs : ∀ s < bIn, |w s| ≤ 1) (xs : List ℤ) :
    ∀ j ≤ xs.length,
      let st := streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j
      st.rem < bIn ∧ |st.acc| ≤ (st.rem : ℤ) * 2 ^ listMax (fun z => (encIntBin z).length) xs := by
  intro j hj
  induction j with
  | zero => simp [hb]
  | succ j ih =>
    obtain ⟨hr, hacc_le⟩ := ih (by omega)
    rw [streamState_succ (hj := hj)]
    set st := streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j
    have hmul : |w st.rem * xs[j]| ≤ (2 : ℤ) ^ listMax (fun z => (encIntBin z).length) xs :=
      (abs_mul _ _).le.trans ((mul_le_mul (hw_abs st.rem hr)
        (abs_le_two_pow_listMax_encIntBin (List.getElem_mem hj)) (abs_nonneg _)
        zero_le_one).trans (by simp))
    dsimp only [radixPassNext]
    split_ifs
    · simp [hb]
    · exact ⟨by dsimp only; omega, (abs_add_le _ _).trans ((add_le_add hacc_le hmul).trans_eq
        (by push_cast; ring))⟩

private theorem computableInO_radixLinearPass {bIn : ℕ} (hb : 0 < bIn) (w : ℕ → ℤ)
    (hw_poly : ComputableInPolyTime w encNat encIntBin) (hw_abs : ∀ s < bIn, |w s| ≤ 1) :
    ∃ d, ComputableInO (radixLinearPass bIn w) (encList encIntBin) (encList encIntBin)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) := by
  have hst := fst encRadixPassState encIntBin
  have hr_p := encRadixPassState_rem_polyTime hst
  have hacc := intBin_add' (encRadixPassState_acc_polyTime hst)
    (intBin_mul' (hw_poly.comp hr_p) (snd encRadixPassState encIntBin))
  have hcond := (binary_add' hr_p (const 1)).beq (const bIn)
  have hnext : ComputableInPolyTime (radixPassNext bIn w) (encProd encRadixPassState encIntBin)
      encRadixPassState :=
    (hcond.ite' (const ⟨0, 0⟩) (encRadixPassState_mk_polyTime (binary_add' hr_p (const 1)) hacc)
      ).of_enc_eq fun ⟨st, x⟩ =>
      congrArg encRadixPassState (by by_cases h : st.rem + 1 = bIn <;> simp [radixPassNext, h])
  have hemit : ComputableInPolyTime (radixPassEmit bIn w)
      (encProd encRadixPassState encIntBin) (encList encIntBin) :=
    (hcond.ite' ((cons encIntBin).comp (hacc.prod (const []))) (const [])).of_enc_eq fun ⟨st, x⟩ =>
      congrArg (encList encIntBin) (by by_cases h : st.rem + 1 = bIn <;> simp [radixPassEmit, h])
  let W (xs : List ℤ) := listMax (fun z => (encIntBin z).length) xs
  obtain ⟨d, hsf⟩ := ComputableInO.streamFold_const (encA := encIntBin) (encS := encRadixPassState)
    (encB := encIntBin) ⟨0, 0⟩ hnext hemit (g := radixLinearPass bIn w)
    (radixPassLoop_eq_streamEmit bIn w 0 0) (lMax := W)
    (B := fun xs => (xs.length + 1) * (W xs + 1)) (3 * bIn.size + 4)
    (fun xs j hj => by
      obtain ⟨hr, ha⟩ := radixPass_streamState_inv hb w hw_abs xs j hj
      have hr' : (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j).rem.size ≤ bIn.size :=
        Nat.size_le_size hr.le
      have ha' : (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j).acc.natAbs.size ≤
          bIn.size + W xs :=
        int_size_of_abs_le_mul_two_pow
          (ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)))
      have hlen_st : (encRadixPassState (streamState ⟨0, 0⟩ (radixPassNext bIn w) xs j)).length ≤
          3 * bIn.size + W xs + 2 := by
        enc_len [encRadixPassState_apply, encRadixPassStateFields, length_encNat_eq_size,
          length_encIntBin]
      nlinarith)
    (fun xs j hj => by
      have := le_listMax (f := fun z => (encIntBin z).length) (List.getElem_mem hj)
      dsimp only [W]; nlinarith)
    ⟨2 * bIn.size + 5, fun xs => by
      have hmem : ∀ z ∈ radixLinearPass bIn w xs, (encIntBin z).length ≤ bIn.size + W xs + 1 :=
        fun z hz => by
          have ha := abs_mem_radixLinearPass_le hw_abs (A := (2 : ℤ) ^ W xs)
            (fun _ hx => abs_le_two_pow_listMax_encIntBin hx) hz
          exact (length_encIntBin z).le.trans
            (Nat.add_le_add_right (int_size_of_abs_le_mul_two_pow ha) 1)
      have hl := length_encList_le_mul encIntBin (length_radixLinearPass_le bIn w xs) hmem
      have hw : 2 * (bIn.size + W xs + 1) + 1 ≤ (2 * bIn.size + 5) * (W xs + 1) := by nlinarith
      exact hl.trans ((Nat.mul_le_mul_left _ hw).trans (by
        rw [← mul_assoc, mul_comm xs.length, mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)))⟩
  refine ⟨max d 1, hsf.weaken
    (BigOLe.of_le fun xs => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1))) _)
    (((BigOLe.linearPolyBox_base (N := List.length) (W := W) (d := max d 1)).add
      (BigOLe.pow_linearPolyBox ⟨1, fun _ => by omega⟩ (le_max_left d 1))).add
      (BigOLe.mul_linearPolyBox ⟨1, fun _ => by dsimp only; omega⟩
        ⟨1, fun _ => by dsimp only; omega⟩ (le_max_right d 1)))⟩

private theorem computableInO_radixStep {bIn bOut : ℕ} (hb : 0 < bIn) (c : ℕ → ℕ → ℤ)
    (hc_poly : ∀ t < bOut, ComputableInPolyTime (c t) encNat encIntBin)
    (hc_abs : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1) :
    ∃ d, ComputableInO (DenseRect.radixStep bIn bOut c) (encList encIntBin) (encList encIntBin)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
      (fun xs => (encList encIntBin xs).length +
        (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) := by
  suffices ∀ k ≤ bOut, ∃ d,
      ComputableInO (fun xs => (List.range k).flatMap fun t => radixLinearPass bIn (c t) xs)
        (encList encIntBin) (encList encIntBin)
        (fun xs => (encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d)
        (fun xs => (encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d) from
    this bOut le_rfl
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨0, (ComputableInO.constZero ([] : List ℤ)).weaken
      BigOLe.linearPolyBox_base (BigOLe.of_le fun _ => Nat.zero_le _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨d1, h1⟩ := ih (by omega)
    obtain ⟨d2, h2⟩ := computableInO_radixLinearPass hb (c k) (hc_poly k hk) (hc_abs k hk)
    have hle : (fun xs : List ℤ =>
        ((encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d1) +
        ((encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ d2)) ≼
        fun xs => (encList encIntBin xs).length +
          (xs.length + 1) * (listMax (fun z => (encIntBin z).length) xs + 1) ^ max d1 d2 :=
      ⟨2, fun xs => by
        dsimp only
        set w := listMax (fun z => (encIntBin z).length) xs
        have p1 := Nat.mul_le_mul_left (xs.length + 1)
          (Nat.pow_le_pow_right (by omega : 0 < w + 1) (le_max_left d1 d2))
        have p2 := Nat.mul_le_mul_left (xs.length + 1)
          (Nat.pow_le_pow_right (by omega : 0 < w + 1) (le_max_right d1 d2))
        omega⟩
    exact ⟨max d1 d2, ((h1.append h2 fun _ => by rw [encList_append]).of_enc_eq fun xs =>
      congrArg (encList encIntBin)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton])).weaken hle hle⟩

/-- Encoded integer bit-width bound after `k ≤ L` iterates of `DenseRect.radixStep`. -/
theorem radixStep_iter_mem_len_le {bIn bOut L k M : ℕ}
    {c : ℕ → ℕ → ℤ} (hc : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1)
    {xs : List ℤ} (hxs : ∀ y ∈ xs, y.natAbs.size ≤ M) (hk : k ≤ L) :
    ∀ z ∈ (DenseRect.radixStep bIn bOut c)^[k] xs,
      (encIntBin z).length ≤ bIn.size * L + M + 2 := fun z hz => by
  have habs := abs_mem_iterate_radixStep_le (bIn := bIn) (bOut := bOut) hc (A := (2 : ℤ) ^ M)
    (fun y hy => (int_abs_le_two_pow_size y).trans (pow_le_pow_right₀ (by decide) (hxs y hy)))
    k z hz
  have hpow : (bIn : ℤ) ^ k ≤ (2 : ℤ) ^ (bIn.size * L) := by
    have h1 : (bIn : ℤ) ≤ (2 : ℤ) ^ bIn.size := by exact_mod_cast (Nat.lt_size_self bIn).le
    calc (bIn : ℤ) ^ k ≤ ((2 : ℤ) ^ bIn.size) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (2 : ℤ) ^ (bIn.size * k) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℤ) ^ (bIn.size * L) := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hk)
  have h2 : |z| ≤ (1 : ℤ) * 2 ^ (bIn.size * L + M) := by
    rw [one_mul, pow_add]
    exact habs.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  rw [length_encIntBin]
  have hsz := int_size_of_abs_le_mul_two_pow h2
  have h1s : (1 : ℕ).size = 1 := by decide
  rw [h1s] at hsz
  omega

private theorem radixTransform_iter_time_le {ι : Type*} {E N W Lfn Lmax Bmax : ι → ℕ}
    {ds D : ℕ} (hN_le : Lmax ≼ N) (hL_W : Lfn ≼ W) (hB_W : Bmax ≼ W)
    (hLenc_W : (fun x => (encNat (Lfn x)).length) ≼ W) (hD : max (ds + 1) 3 ≤ D) :
    (fun x => (Lfn x + 1) * (Lmax x * (2 * Bmax x + 1) + (Lmax x + 1) * (Bmax x + 1) ^ ds +
      Lmax x * (2 * Bmax x + 1) + ((encNat (Lfn x)).length + 1) ^ 2)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D := by
  have hBmul := (BigOLe.of_le (u := fun x => (Lfn x + 1) * (Lmax x * (2 * Bmax x + 1)))
      (v := fun x => Lmax x * (Lfn x + 2 * Bmax x + 2) ^ 2) fun x => by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by nlinarith)).trans
    (BigOLe.mul_pow_linearPolyBox (e := E) hN_le
      ((hL_W.add (hB_W.const_mul 2)).add (BigOLe.const 2 W)) (by omega : 2 ≤ D))
  have hRmul := (BigOLe.of_le (u := fun x => (Lfn x + 1) * ((Lmax x + 1) * (Bmax x + 1) ^ ds))
      (v := fun x => (Lmax x + 1) * (Lfn x + Bmax x + 1) ^ (ds + 1)) fun x => by
      rw [pow_succ', mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (by omega) ds))).trans
    (BigOLe.mul_pow_linearPolyBox (e := E) (hN_le.add (BigOLe.const 1 N))
      ((hL_W.add hB_W).add (BigOLe.const 1 W)) (by omega : ds + 1 ≤ D))
  have hCmul := (BigOLe.of_le (u := fun x => (Lfn x + 1) * ((encNat (Lfn x)).length + 1) ^ 2)
      (v := fun x => (Lfn x + (encNat (Lfn x)).length + 1) ^ 3) fun x => by
      rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans
    (BigOLe.pow_linearPolyBox (e := E) (N := N) ((hL_W.add hLenc_W).add (BigOLe.const 1 W))
      (by omega : 3 ≤ D))
  exact (BigOLe.of_le fun x => by ring_nf; omega).trans ((hBmul.const_mul 2).add (hRmul.add hCmul))

/-- Realizes `L` passes of `DenseRect.radixTransform` in `linearPolyBox` native `MultiTapeTM`
time and space. -/
theorem computableInO_radixTransform_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W Lfn Tfn : ι → ℕ} {dL dX bIn bOut : ℕ} {c : ℕ → ℕ → ℤ} {xsFn : ι → List ℤ}
    (hb : 0 < bIn) (hble : bIn ≤ bOut)
    (hc_poly : ∀ t < bOut, ComputableInPolyTime (c t) encNat encIntBin)
    (hc_abs : ∀ t < bOut, ∀ s < bIn, |c t s| ≤ 1)
    (hL : ComputableInO Lfn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hX : ComputableInO xsFn encIn (encList encIntBin)
      (fun x => linearPolyBox (E x) (N x) (W x) dX)
      (fun x => linearPolyBox (E x) (N x) (W x) dX))
    (hxlen : ∀ x, (xsFn x).length = bIn ^ Lfn x * Tfn x)
    (hN_le : (fun x => bOut ^ Lfn x * Tfn x) ≼ N)
    (hL_W : Lfn ≼ W)
    (hX_mem : ∃ cM, ∀ x, ∀ z ∈ xsFn x, z.natAbs.size ≤ cM * (W x + 1)) :
    ∃ d, ComputableInO (fun x => radixTransform bIn bOut c (Lfn x) (xsFn x))
      encIn (encList encIntBin)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨ds, hs⟩ := computableInO_radixStep hb c hc_poly hc_abs
  obtain ⟨cL, hcL⟩ := hL_W
  obtain ⟨cM, hcM⟩ := hX_mem
  let Bmax (x : ι) := bIn.size * Lfn x + cM * (W x + 1) + 2
  let Lmax (x : ι) := bOut ^ Lfn x * Tfn x
  have hlen_k (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :
      ((DenseRect.radixStep bIn bOut c)^[k] (xsFn x)).length ≤ Lmax x := by
    rw [length_iterate_radixStep (bIn := bIn) (bOut := bOut) hb c (xsFn x) (hxlen x) hk]
    calc bIn ^ (Lfn x - k) * (Tfn x * bOut ^ k)
        ≤ bOut ^ (Lfn x - k) * (Tfn x * bOut ^ k) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hble _)
      _ = bOut ^ (Lfn x - k + k) * Tfn x := by rw [pow_add]; ring
      _ = bOut ^ Lfn x * Tfn x := by rw [Nat.sub_add_cancel hk]
  have hmem_k (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :=
    radixStep_iter_mem_len_le (bIn := bIn) (bOut := bOut) hc_abs (hcM x) hk
  let Bnd (x : ι) := Lmax x * (2 * Bmax x + 1)
  let Rnd (x : ι) := Bnd x + (Lmax x + 1) * (Bmax x + 1) ^ ds
  have hstep_le (x : ι) (k : ℕ) (hk : k ≤ Lfn x) :=
    Nat.add_le_add (length_encList_le_mul encIntBin (hlen_k x k hk) (hmem_k x k hk))
      (Nat.mul_le_mul (Nat.add_le_add_right (hlen_k x k hk) 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le (hmem_k x k hk)) 1) ds))
  have hit := ComputableInO.iterate hL hX hs (R := Rnd) (Q := Rnd) (B := Bnd)
    hstep_le hstep_le fun x k hk => length_encList_le_mul encIntBin (hlen_k x k hk) (hmem_k x k hk)
  have hBmax_W : Bmax ≼ W := ⟨bIn.size * cL + cM + 2, fun x => by
    have := hcL x; dsimp only [Bmax]; nlinarith⟩
  have hLenc_W : (fun x => (encNat (Lfn x)).length) ≼ W :=
    ⟨cL, fun x => (length_encNat_eq_size (Lfn x) ▸ Nat.size_le_self (Lfn x)).trans (hcL x)⟩
  let D := max (max dL dX) (max (ds + 1) 3)
  have hbox_d (d0 : ℕ) (hd0 : d0 ≤ D) : (fun x => linearPolyBox (E x) (N x) (W x) d0) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd0
  have hBnd_box := BigOLe.mul_linearPolyBox (e := E) hN_le
    ((hBmax_W.const_mul 2).add (BigOLe.const 1 W)) (by omega : 1 ≤ D)
  have hRnd_box := hBnd_box.add (BigOLe.mul_pow_linearPolyBox (e := E)
    (hN_le.add (BigOLe.const 1 N)) (hBmax_W.add (BigOLe.const 1 W)) (by omega : ds ≤ D))
  exact ⟨D, hit.weaken
    (((hbox_d dL (by omega)).add (hbox_d dX (by omega))).add
      (radixTransform_iter_time_le hN_le ⟨cL, hcL⟩ hBmax_W hLenc_W (le_max_right _ _)))
    ((((hbox_d dL (by omega)).add (hbox_d dX (by omega))).add hRnd_box).add
      hBnd_box |>.add (BigOLe.width_linearPolyBox hLenc_W (by omega)))⟩

/-! ### 4. Streaming fixed-chunk integer summation (`chunkSumLoop`) -/

/-- Sum consecutive `D`-element blocks of an integer list in one left-to-right pass. -/
@[expose] def chunkSumLoop (D : ℕ) : ℕ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | r, acc, x :: xs =>
    let acc' := acc + x
    if r + 1 = D then acc' :: chunkSumLoop D 0 0 xs
    else chunkSumLoop D (r + 1) acc' xs

private theorem chunkSumLoop_chunk {D : ℕ} :
    ∀ {k r : ℕ}, 1 ≤ k → r + k = D → ∀ (acc : ℤ) (ys rest : List ℤ), ys.length = k →
      chunkSumLoop D r acc (ys ++ rest) = (acc + ys.sum) :: chunkSumLoop D 0 0 rest
  | 0, _, hk, _, _, _, _, _ => by omega
  | 1, r, _, hkr, acc, ys, rest, hys => by
    rcases ys with _ | ⟨y, _ | ⟨_, _⟩⟩
    · simp at hys
    · simp [chunkSumLoop, hkr]
    · simp at hys
  | k + 2, r, _, hkr, acc, ys, rest, hys => by
    rcases ys with _ | ⟨y, ys'⟩
    · simp at hys
    · rw [List.cons_append, chunkSumLoop, ite_eq_right (by omega : r + 1 ≠ D),
        chunkSumLoop_chunk (k := k + 1) (r := r + 1) (by omega) (by omega)
          (acc + y) ys' rest (by simpa using hys), List.sum_cons, add_assoc]

/-- Exact block-sum specification of `chunkSumLoop D 0 0` on a list of length `Q * D`. -/
theorem chunkSumLoop_spec {D Q : ℕ} (hD : 0 < D) (xs : List ℤ) (hxs : xs.length = Q * D) :
    (chunkSumLoop D 0 0 xs).length = Q ∧
      ∀ q < Q, (chunkSumLoop D 0 0 xs)[q]? = some ((xs.drop (q * D)).take D).sum := by
  induction Q generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
    subst hnil
    exact ⟨rfl, fun q hq => by omega⟩
  | succ Q ih =>
    have htake : (xs.take D).length = D := by
      rw [List.length_take, hxs]
      exact Nat.min_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
    have hdrop : (xs.drop D).length = Q * D := by
      rw [List.length_drop, hxs, Nat.succ_mul, Nat.add_sub_cancel]
    have hstep : chunkSumLoop D 0 0 xs = (xs.take D).sum :: chunkSumLoop D 0 0 (xs.drop D) := by
      conv_lhs => rw [← List.take_append_drop D xs]
      rw [chunkSumLoop_chunk hD (Nat.zero_add D) 0 (xs.take D) (xs.drop D) htake, zero_add]
    obtain ⟨hlen, hget⟩ := ih (xs.drop D) hdrop
    rw [hstep]
    refine ⟨by simp [hlen], fun q hq => ?_⟩
    cases q with
    | zero => simp
    | succ q =>
      simp only [List.getElem?_cons_succ, hget q (by omega), List.drop_drop,
        show D + q * D = (q + 1) * D by ring]

private theorem chunkSumLoop_length_le (D r : ℕ) (acc : ℤ) (xs : List ℤ) :
    (chunkSumLoop D r acc xs).length ≤ xs.length := by
  induction xs generalizing r acc with
  | nil => simp [chunkSumLoop]
  | cons x t ih =>
    rw [chunkSumLoop]
    split_ifs <;> simp only [List.length_cons]
    · exact Nat.succ_le_succ (ih 0 0)
    · exact (ih _ _).trans (Nat.le_succ _)

private theorem chunkSumLoop_abs_le (D r : ℕ) (acc : ℤ) (xs : List ℤ) {A : ℤ}
    (hA : 0 ≤ A) (hxs : ∀ x ∈ xs, |x| ≤ A) :
    ∀ y ∈ chunkSumLoop D r acc xs, |y| ≤ |acc| + (xs.length : ℤ) * A := by
  induction xs generalizing r acc with
  | nil =>
    intro _ hy
    simp [chunkSumLoop] at hy
  | cons x t ih =>
    intro y hy
    have hx := hxs x (List.mem_cons_self ..)
    have ht : ∀ a ∈ t, |a| ≤ A := fun a ha => hxs a (List.mem_cons_of_mem _ ha)
    have hadd := abs_add_le acc x
    rw [chunkSumLoop] at hy
    split_ifs at hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith
      · have hrec := ih 0 0 ht y hy'
        have := abs_nonneg acc
        simp only [abs_zero, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one] at hrec ⊢
        nlinarith
    · have hrec := ih (r + 1) (acc + x) ht y hy
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private structure ChunkSumState where
  chunkLen : ℕ
  rem : ℕ
  acc : ℤ

private enc_structure encChunkSumState : ChunkSumState where
  chunkLen : encNat, rem : encNat, acc : encIntBin

private def chunkSumNext (q : ChunkSumState × ℤ) : ChunkSumState :=
  let (st, x) := q
  if st.rem + 1 = st.chunkLen then ⟨st.chunkLen, 0, 0⟩
  else ⟨st.chunkLen, st.rem + 1, st.acc + x⟩

private def chunkSumEmit (q : ChunkSumState × ℤ) : List ℤ :=
  let (st, x) := q
  if st.rem + 1 = st.chunkLen then [st.acc + x] else []

private theorem chunkSum_streamState_inv (s : ChunkSumState) (xs : List ℤ) (j : ℕ)
    (hj : j ≤ xs.length) :
    let st := streamState s chunkSumNext xs j
    st.chunkLen = s.chunkLen ∧ st.rem ≤ s.rem + j ∧
      |st.acc| ≤ |s.acc| + (j : ℤ) * 2 ^ listMax (fun z => (encIntBin z).length) xs := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hD, hr, ha⟩ := ih (by omega)
    rw [streamState_succ (hj := hj)]
    revert hD hr ha
    generalize streamState s chunkSumNext xs j = st
    intro hD hr ha
    have hx := abs_le_two_pow_listMax_encIntBin (List.getElem_mem hj)
    dsimp only [chunkSumNext]
    split_ifs
    · exact ⟨hD, Nat.zero_le _, by have := abs_nonneg s.acc; positivity⟩
    · exact ⟨hD, Nat.succ_le_succ hr, (abs_add_le _ _).trans ((add_le_add ha hx).trans_eq
        (by push_cast; ring))⟩

private theorem chunkSum_int_len_le (q : ChunkSumState × List ℤ) (z : ℤ)
    (hz : |z| ≤ |q.1.acc| + (q.2.length : ℤ) * 2 ^ listMax (fun x => (encIntBin x).length) q.2) :
    (encIntBin z).length ≤
      ((encNat q.1.chunkLen).length + (encNat q.1.rem).length + (encIntBin q.1.acc).length +
        q.2.length.size + listMax (fun x => (encIntBin x).length) q.2) + 3 := by
  set W := (encNat q.1.chunkLen).length + (encNat q.1.rem).length + (encIntBin q.1.acc).length +
    q.2.length.size + listMax (fun x => (encIntBin x).length) q.2
  have h1 : |q.1.acc| ≤ (2 : ℤ) ^ W :=
    (int_abs_le_two_pow_size q.1.acc).trans (pow_le_pow_right₀ (by decide)
      (by have := length_encIntBin q.1.acc; dsimp only [W]; omega))
  have h2 : (q.2.length : ℤ) * 2 ^ listMax (fun x => (encIntBin x).length) q.2 ≤ (2 : ℤ) ^ W :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_size_self q.2.length).le)
      (by positivity)).trans ((pow_add ..).symm.le.trans
        (pow_le_pow_right₀ (by decide) (by dsimp only [W]; omega)))
  have h3 : |z| ≤ ((2 : ℕ) : ℤ) * 2 ^ W := by push_cast; linarith
  have hsz := int_size_of_abs_le_mul_two_pow h3
  have h2s : (2 : ℕ).size = 2 := by decide
  rw [length_encIntBin]
  omega

private theorem chunkSumLoop_eq_streamEmit (D r : ℕ) (acc : ℤ) (xs : List ℤ) :
    encList encIntBin (chunkSumLoop D r acc xs) =
      streamEmit chunkSumNext (fun q => encList encIntBin (chunkSumEmit q)) ⟨D, r, acc⟩ xs := by
  induction xs generalizing r acc with
  | nil => rfl
  | cons x t ih =>
    rw [chunkSumLoop, streamEmit]
    by_cases h : r + 1 = D
    · rw [ite_eq_left h, show chunkSumNext _ = ⟨D, 0, 0⟩ by simp [chunkSumNext, h],
        show chunkSumEmit _ = [acc + x] by simp [chunkSumEmit, h], ← ih, ← encList_append]
      rfl
    · rw [ite_eq_right h, show chunkSumNext _ = ⟨D, r + 1, acc + x⟩ by simp [chunkSumNext, h],
        show chunkSumEmit _ = [] by simp [chunkSumEmit, h], ← ih, ← encList_append]
      rfl

private theorem computableInO_chunkSum_raw :
    let Wst (q : ChunkSumState × List ℤ) :=
      (encNat q.1.chunkLen).length + (encNat q.1.rem).length + (encIntBin q.1.acc).length +
        q.2.length.size + listMax (fun z => (encIntBin z).length) q.2
    ∃ d, ComputableInO (fun q : ChunkSumState × List ℤ =>
        chunkSumLoop q.1.chunkLen q.1.rem q.1.acc q.2)
      (encStreamInput encChunkSumState encIntBin) (encList encIntBin)
      (fun q => (encStreamInput encChunkSumState encIntBin q).length +
        (q.2.length + 1) * (Wst q + 1) ^ d)
      (fun q => (Wst q + 1) ^ d + (q.2.length + 1) * (Wst q + 1)) := by
  have hst := fst encChunkSumState encIntBin
  have hD_p := encChunkSumState_chunkLen_polyTime hst
  have hr_p := encChunkSumState_rem_polyTime hst
  have hsum := intBin_add' (encChunkSumState_acc_polyTime hst) (snd encChunkSumState encIntBin)
  have hcond := (binary_add' hr_p (const 1)).beq hD_p
  have hnext : ComputableInPolyTime chunkSumNext (encProd encChunkSumState encIntBin)
      encChunkSumState :=
    (hcond.ite' (encChunkSumState_mk_polyTime hD_p (const 0) (const 0))
      (encChunkSumState_mk_polyTime hD_p (binary_add' hr_p (const 1)) hsum)).of_enc_eq
      fun ⟨st, x⟩ => by by_cases h : st.rem + 1 = st.chunkLen <;> simp [chunkSumNext, h]
  have hemit : ComputableInPolyTime chunkSumEmit (encProd encChunkSumState encIntBin)
      (encList encIntBin) :=
    (hcond.ite' ((cons encIntBin).comp (hsum.prod (const []))) (const [])).of_enc_eq
      fun ⟨st, x⟩ => by by_cases h : st.rem + 1 = st.chunkLen <;> simp [chunkSumEmit, h]
  let Wst (q : ChunkSumState × List ℤ) :=
    (encNat q.1.chunkLen).length + (encNat q.1.rem).length + (encIntBin q.1.acc).length +
      q.2.length.size + listMax (fun z => (encIntBin z).length) q.2
  exact ComputableInO.streamFold (encIn := encStreamInput encChunkSumState encIntBin)
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (fun ⟨⟨D, r, acc⟩, xs⟩ => chunkSumLoop_eq_streamEmit D r acc xs) (lMax := Wst)
    (B := fun q => (q.2.length + 1) * (Wst q + 1)) 12
    (fun q j hj => by
      obtain ⟨hD, hr, ha⟩ := chunkSum_streamState_inv q.1 q.2 j hj
      have hr' :
          (streamState q.1 chunkSumNext q.2 j).rem.size ≤ q.1.rem.size + q.2.length.size + 1 :=
        (Nat.size_le_size (hr.trans (Nat.add_le_add_left hj _))).trans
          (by have := Nat.size_add_le_max q.1.rem q.2.length; omega)
      have ha' := chunkSum_int_len_le q (streamState q.1 chunkSumNext q.2 j).acc (by
        have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℤ) ≤ q.2.length)
          (by positivity : (0 : ℤ) ≤ 2 ^ listMax (fun z => (encIntBin z).length) q.2)
        linarith)
      rw [length_encNat_eq_size, length_encNat_eq_size] at ha'
      have hst_len : (encChunkSumState (streamState q.1 chunkSumNext q.2 j)).length ≤
          4 * (encNat q.1.chunkLen).length + 4 * (streamState q.1 chunkSumNext q.2 j).rem.size +
            (encIntBin (streamState q.1 chunkSumNext q.2 j).acc).length + 3 := by
        enc_len [encChunkSumState_apply, encChunkSumStateFields, hD, length_encNat_eq_size]
      dsimp only [Wst] at ha' ⊢
      simp only [length_encNat_eq_size] at hst_len ⊢
      omega)
    (fun q j hj => by
      have := le_listMax (f := fun z => (encIntBin z).length) (List.getElem_mem hj)
      dsimp only [Wst]; omega)
    ⟨10, fun q => by
      have hmem : ∀ y ∈ chunkSumLoop q.1.chunkLen q.1.rem q.1.acc q.2,
          (encIntBin y).length ≤ Wst q + 3 :=
        fun y hy => chunkSum_int_len_le q y (chunkSumLoop_abs_le _ _ _ _ (by positivity)
          (fun _ hx => abs_le_two_pow_listMax_encIntBin hx) y hy)
      have hl := length_encList_le_mul encIntBin (chunkSumLoop_length_le ..) hmem
      nlinarith⟩

/-- Realizes `chunkSumLoop (DFn x) 0 0 (xsFn x)` in `linearPolyBox` native `MultiTapeTM` time and
space. -/
theorem computableInO_chunkSum_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W DFn : ι → ℕ} {dD dX : ℕ} {xsFn : ι → List ℤ}
    (hD : ComputableInO DFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD))
    (hxs : ComputableInO xsFn encIn (encList encIntBin)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dX)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dX))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hD_sz : (fun x => (encNat (DFn x)).length) ≼ W)
    (hxs_len : (fun x => (xsFn x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ z ∈ xsFn x, (encIntBin z).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInO (fun x => chunkSumLoop (DFn x) 0 0 (xsFn x)) encIn (encList encIntBin)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨dcs, hcs⟩ := computableInO_chunkSum_raw
  obtain ⟨cX, hcX⟩ := hxs_mem
  have hzeroN := computableInO_const_box (encIn := encIn) (encA := encNat) (N := N) (W := W) dD 0
  have hzeroZ := computableInO_const_box (encIn := encIn) (encA := encIntBin) (N := N) (W := W) dD
    (0 : ℤ)
  have hlen_sz := BigOLe.size_of_le_bound hxs_len hNsz
  have hinit_len : (fun x => (encChunkSumState ⟨DFn x, 0, 0⟩).length) ≼ W :=
    (BigOLe.of_le fun x => by
      enc_len [encChunkSumState_apply, encChunkSumStateFields, length_encNat_eq_size,
        length_encIntBin, Nat.size_zero, Int.natAbs_zero]).trans
      ((hD_sz.const_mul 4).add (BigOLe.const 10 W))
  have hWst : (fun x => (encNat (DFn x)).length + (encNat 0).length + (encIntBin 0).length +
      (xsFn x).length.size + listMax (fun z => (encIntBin z).length) (xsFn x)) ≼ W :=
    (((hD_sz.add (BigOLe.const ((encNat 0).length + (encIntBin 0).length) W)).add hlen_sz).add
      (BigOLe.listMax_of_mem_le hcX))
  have hinit_box : ComputableInO (fun x => (⟨DFn x, 0, 0⟩ : ChunkSumState)) encIn encChunkSumState
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dD) := by
    have hmk := encChunkSumState_mk_inO hD hzeroN hzeroZ
    exact hmk.weaken ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩
  exact computableInO_streamFold_box hcs hinit_box hxs hinit_len hxs_len ⟨cX, hcX⟩ hWst

end Turing.MultiTapeTM
