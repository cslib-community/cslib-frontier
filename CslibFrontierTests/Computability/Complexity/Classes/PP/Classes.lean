/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CeqP.QuantumCollapse
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.PP.KannanCore
import CslibFrontier.Computability.Complexity.Classes.PP.Preimage
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# PP and C=P Concrete Witnesses and Axiom Guards

Consolidated concrete TC0 DCL, Kannan first-hard-language, PPTIME preimage (+ axiom guards), and
malformed-word image witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.AllenderTC0

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

/-! ### Non-vacuous `DLOGTIMEUniformTC0` and `directConnectionLanguage` witnesses -/

/-- `Language.ofSlices majority` lies in `DLOGTIMEUniformTC0` and escapes `AC0`. -/
example : Language.ofSlices majority ∈ DLOGTIMEUniformTC0 ∧
    Language.ofSlices majority ∉ AC0 :=
  ⟨majority_mem_DLOGTIMEUniformTC0, majority_notMem_AC0⟩

/-- Inclusions `DLOGTIMEUniformTC0 ⊆ TC0`, `⊆ NC 1`, and `⊆ PPoly` on `majority`. -/
example : Language.ofSlices majority ∈ TC0 ∧
    Language.ofSlices majority ∈ NC 1 ∧
    Language.ofSlices majority ∈ PPoly :=
  ⟨DLOGTIMEUniformTC0_subset_TC0 majority_mem_DLOGTIMEUniformTC0,
   DLOGTIMEUniformTC0_subset_NC_one majority_mem_DLOGTIMEUniformTC0,
   DLOGTIMEUniformTC0_subset_PPoly majority_mem_DLOGTIMEUniformTC0⟩

/-- Single-gate majority circuit family for concrete `directConnectionLanguage` boundary tests. -/
private def majFamily (n : ℕ) : Circuit Unbounded.extSignature n 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id

/-- Positive output-wire query (`tag = 0`): gate `0` has wire number `n`. -/
example : TC0DCLQuery.mk 0 5 5 0 0 ∈ directConnectionLanguage majFamily :=
  ⟨rfl, rfl, rfl⟩

/-- Negative output-wire query (`tag = 0`): wire `4` is an input wire, not the output. -/
example : TC0DCLQuery.mk 0 5 4 0 0 ∉ directConnectionLanguage majFamily := by
  rintro ⟨h, -, -⟩
  change (4 : ℕ) = 5 + 0 at h
  omega

/-- Positive gate-kind query (`tag = 1`): gate `0` has code `3` (`TC0GateKind.maj`). -/
example : TC0DCLQuery.mk 1 5 0 3 0 ∈ directConnectionLanguage majFamily :=
  ⟨Nat.zero_lt_one, rfl, rfl⟩

/-- Negative gate-kind query (`tag = 1`): out-of-range gate `g = 1` is rejected. -/
example : TC0DCLQuery.mk 1 5 1 3 0 ∉ directConnectionLanguage majFamily := by
  rintro ⟨hg, -, -⟩
  exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hg)

/-- Positive edge query (`tag = 2`): slot `2` of gate `0` reads input wire `2`. -/
example : TC0DCLQuery.mk 2 5 0 2 2 ∈ directConnectionLanguage majFamily :=
  ⟨Nat.zero_lt_one, by decide, rfl⟩

/-- Negative edge query (`tag = 2`): out-of-range slot `j = 5` (equal to fan-in `5`) is rejected. -/
example : TC0DCLQuery.mk 2 5 0 5 5 ∉ directConnectionLanguage majFamily := by
  rintro ⟨_, hj, _⟩
  exact lt_irrefl 5 hj

/-- Negative tag query (`tag = 3`): unknown tags are rejected. -/
example : TC0DCLQuery.mk 3 5 0 0 0 ∉ directConnectionLanguage majFamily :=
  fun h => h

/-- Binary encoding check: `inputLen = 1024` has logarithmic encoding length
(not unary `≥ 1024`). -/
example : (encTC0DCLQuery ⟨0, 1024, 1024, 0, 0⟩).length < 64 := by
  decide

/-! ### `PEXP` and `CountingLevel` witnesses -/

/-- Non-vacuous `PEXP` witnesses via `MAEXP_subset_PEXP`. -/
example : (∅ : Set (List Bool)) ∈ PEXP encBits ∧ (Set.univ : Set (List Bool)) ∈ PEXP encBits :=
  ⟨MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP empty_mem_P)),
   MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP univ_mem_P))⟩

/-- `CountingLevel` unpacking and collapse implication. -/
example (hPP : PP encBits ⊆ PPolyOn encBits) :
    (∅ : Set (List Bool)) ∈ CountingLevel 3 encBits ∧
    CountingLevel 3 encBits ⊆ PPolyOn encBits :=
  ⟨P_subset_CountingLevel 3 empty_mem_P,
   CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn hPP 3⟩

/-- Conditional simulation check (`PEXP` into `CountingLevel`). -/
example (h : PP encBits ⊆ DLOGTIMEUniformTC0) :
    ∃ d, (∅ : Set (List Bool)) ∈ CountingLevel d encBits :=
  exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0 h
    (MAEXP_subset_PEXP (EXP_subset_MAEXP (P_subset_EXP empty_mem_P)))

end CslibFrontierTests.AllenderTC0

namespace CslibFrontierTests.KannanCore

open Cslib.Complexity Cslib.Complexity.KannanCore Turing.MultiTapeTM

/-- Concrete counting instance at `m = 1` with `Code = Bool` (`2 < 2 ^ 2`): some 2-bit table
disagrees with both constant 2-bit tables. -/
example : ∃ T : List Bool, T.length = 2 ∧ ∀ b : Bool, T ≠ [b, b] :=
  exists_hardTable_of_card_lt (m := 1) (Code := Bool) (Decides := fun b T => T = [b, b])
    (fun _ _ _ h₁ h₂ => List.ofFn_injective (h₁.trans h₂.symm)) (by decide)

/-- Concrete `firstHardLanguage` instance: between `[false, true]` and `[true, false]`,
`[false, true]` is lexicographically first, so `[true]` is accepted and `[false]` is rejected. -/
example :
    let Hard : ℕ → List Bool → Prop := fun _ T => T = [false, true] ∨ T = [true, false]
    [true] ∈ firstHardLanguage (fun _ => 1) Hard ∧
      [false] ∉ firstHardLanguage (fun _ => 1) Hard := by
  intro Hard
  have hfirst : IsFirstHardTable (Hard 1) [false, true] :=
    ⟨Or.inl rfl, fun _ hT' => by rcases hT' with rfl | rfl <;> decide⟩
  have hlen : ∀ T', Hard 1 T' → T'.length = 2 := by rintro T' (rfl | rfl) <;> rfl
  refine ⟨⟨[false, true], hfirst, by decide⟩, fun ⟨T, hT, hv⟩ => ?_⟩
  rw [hT.unique hlen hfirst] at hv
  exact absurd hv (by decide)

/-- Concrete quasipolynomial growth bound at `c = 1, r = 1, slack = 0, n = 2 ^ 7`. -/
example : 1 * (2 ^ 7 + 1) ^ 1 + 0 ≤ 2 ^ ((Nat.log 2 (2 ^ 7 + 2)) ^ 2) :=
  poly_add_le_two_pow_log_sq (by decide)

/-- Concrete dichotomy wrappers on a non-trivial class separation (`Set.univ ∈ PP encBits`). -/
example :
    let S : (ℕ → ℕ) → Set (Language Bool) := fun _ => {0}
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c : ℕ, L ∉ S fun n => c * (n + 1) ^ 2) ∧
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ (Set.univ : Set (Set (List Bool))) ∧
      ∀ c k : ℕ, L ∉ S fun n => c * (n + 1) ^ k) := by
  intro S
  have huniv : (Set.univ : Set (List Bool)) ∈ PP encBits := by
    simpa only [Set.compl_empty] using compl_mem_PP (P_subset_PP (empty_mem_P (enc := encBits)))
  have hne : (Set.univ : Set (List Bool)) ≠ (0 : Language Bool) := fun h =>
    absurd (h ▸ Set.mem_univ ([] : List Bool)) (Set.notMem_empty _)
  refine ⟨exists_mem_PP_notMem_of_collapse (𝒞_on := {∅}) (SizeClass := S) (k := 2)
      (fun _ _ hL => hL) (fun hPP => absurd (hPP huniv) hne),
    exists_mem_notMem_poly_of_not_subset (𝒞_big := Set.univ) (𝒞_on := {∅})
      (SizeClass := S) (fun h => absurd (h (Set.mem_univ _)) hne) (fun _ _ _ hL => hL)⟩

/-- Concrete unary computability of `2 ^ Kannan.arity 0 x.length` and non-vacuous
`firstHardLanguage_mem_PP_of_easy_mem_PP` instance (hard tables have leading bit `true`). -/
example
    (hexists : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ A} ∈ PP enc)
    (hforall : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∀ w : List Bool, w.length = p.eval (enc a).length → (a, w) ∈ A} ∈ PP enc) :
    ComputableInPolyTime (fun x : List Bool => 2 ^ Kannan.arity 0 x.length) encBits encUnary ∧
    (firstHardLanguage (Kannan.arity 0)
      (fun n T => T.length = 2 ^ Kannan.arity 0 n ∧ T.headD false = true) : Set (List Bool)) ∈
        PP encBits := by
  let Hard : ℕ → List Bool → Prop :=
    fun n T => T.length = 2 ^ Kannan.arity 0 n ∧ T.headD false = true
  let Easy : Set (List Bool × List Bool) := {p | p.2.headD false = false}
  have hEasy_P : Easy ∈ P (encProd encBits encBits) :=
    ⟨fun p => !p.2.headD false,
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (.snd _ _)),
      fun p => by simp [Easy]⟩
  refine ⟨computableInPolyTime_two_pow_arity 0 ComputableInPolyTime.id',
    firstHardLanguage_mem_PP_of_easy_mem_PP 0 (Hard := Hard) (Easy := Easy)
      (fun _ _ h => h.1) (P_subset_PP hEasy_P) (fun x T hlen => ?_) hexists hforall⟩
  have hhead : (T.take (2 ^ Kannan.arity 0 x.length)).headD false = T.headD false := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos (Kannan.arity 0 x.length)).ne'
    cases T with
    | nil => simp [hm] at hlen
    | cons b bs => simp [hm]
  simp only [Easy, Hard, Set.mem_ofPred_eq, hlen, true_and, hhead, Bool.not_eq_true]

end CslibFrontierTests.KannanCore

namespace CslibFrontierTests.Preimage

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete non-trivial `PPTIME` clock-absorption witness: `B = {w | w.headD false = true}` is
input-dependent (`[true] ∈ B`, `[false] ∉ B`) and `PPTIME_mono_of_le_mul_add` absorbs affine
clock overhead `3 * n ^ k + 2 → n ^ k`. -/
example :
    let B : Set (List Bool) := {w | w.headD false = true}
    [true] ∈ B ∧ [false] ∉ B ∧
    ∃ k, B ∈ PPTIME encBits fun n => n ^ k := by
  intro B
  have hBP : B ∈ P encBits :=
    ⟨fun w => w.headD false,
      ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false, fun _ => Iff.rfl⟩
  obtain ⟨k, hk⟩ := mem_PP_iff_exists_mem_PPTIME.mp (P_subset_PP hBP)
  have hscaled : B ∈ PPTIME encBits fun n => 3 * n ^ k + 2 :=
    PPTIME_mono (fun n => by omega) hk
  refine ⟨rfl, by decide, k, PPTIME_mono_of_le_mul_add (C := 3) (fun n => by omega) hscaled⟩

/-- Concrete non-trivial `preimage_mem_PPTIME` witness: pulling back
`B = {w | w.headD false = true}` along `g x = x ++ [true]` gives an input-dependent language
(`[] ∈ g ⁻¹' B`, `[true] ∈ g ⁻¹' B`, `[false] ∉ g ⁻¹' B`) in polynomial `PPTIME`. -/
example :
    let B : Set (List Bool) := {w | w.headD false = true}
    let g : List Bool → List Bool := fun x => x ++ [true]
    [] ∈ g ⁻¹' B ∧ [true] ∈ g ⁻¹' B ∧ [false] ∉ g ⁻¹' B ∧
    ∃ e, g ⁻¹' B ∈ PPTIME encBits fun n => (n + 1) ^ e := by
  intro B g
  have hBP : B ∈ P encBits :=
    ⟨fun w => w.headD false,
      ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false, fun _ => Iff.rfl⟩
  obtain ⟨r, hr⟩ := mem_PP_iff_exists_mem_PPTIME.mp (P_subset_PP hBP)
  have hgPT : ComputableInPolyTime g encBits encBits :=
    ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true])
  obtain ⟨T, S, hT, -, hgO⟩ := hgPT.exists_computableInO
  obtain ⟨c, d, hTd⟩ := hT.exists_le
  refine ⟨rfl, rfl, by simp [B, g], max d r,
    preimage_mem_PPTIME (C := c + 1) hr hgO fun x => ?_⟩
  have h1 : T x ≤ c * (x.length + 1) ^ max d r :=
    (hTd x).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d r)))
  have h2 : (g x).length ^ r ≤ (x.length + 1) ^ max d r := by
    have hlen : (g x).length = x.length + 1 := by simp [g]
    rw [hlen]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d r)
  simp only [encBits_apply]
  have hsum : c * (x.length + 1) ^ max d r + (x.length + 1) ^ max d r =
      (c + 1) * (x.length + 1) ^ max d r := by
    rw [Nat.add_mul, one_mul]
  omega

/-! ### Standard-axiom verification -/

/--
info: 'Cslib.Complexity.PPTIME_mono_of_le_mul_add' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.PPTIME_mono_of_le_mul_add

/--
info: 'Cslib.Complexity.preimage_mem_PPTIME' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.preimage_mem_PPTIME

end CslibFrontierTests.Preimage

namespace CslibFrontierTests.Computability.Complexity.Classes.CeqP.QuantumCollapse

open Cslib.Complexity Turing.MultiTapeTM

/-- `mem_CeqP_image` lifts odd binary naturals to `C=P encBits` while rejecting both valid
non-members (`encNat 4`) and malformed words (`[false]`). -/
example :
    let oddNats : Set ℕ := {n | n.testBit 0 = true}
    encNat '' oddNats ∈ CeqP encBits ∧
      encNat 3 ∈ encNat '' oddNats ∧
      encNat 4 ∉ encNat '' oddNats ∧
      [false] ∉ encNat '' oddNats := by
  intro oddNats
  have hodd : oddNats ∈ P encNat :=
    ⟨fun n => n.testBit 0,
      ComputableInPolyTime.binary_testBit ComputableInPolyTime.id' (.const 0),
      fun _ => Iff.rfl⟩
  refine ⟨mem_CeqP_image Decoder.nat (coNP_subset_CeqP (P_subset_coNP hodd)),
    ⟨3, by decide, rfl⟩, ?_, ?_⟩
  · rintro ⟨n, hn, h4⟩
    have := encNat.injective h4
    subst this
    exact absurd hn (by decide)
  · rintro ⟨n, -, hfalse⟩
    have hn0 : n = 0 := by
      have := congrArg Decoder.nat.decode hfalse
      rw [Decoder.nat.decode_enc] at this
      exact this.trans (by decide)
    subst hn0
    exact absurd hfalse (by decide)

end CslibFrontierTests.Computability.Complexity.Classes.CeqP.QuantumCollapse

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.Vinodchandran

open Cslib.Complexity Turing.MultiTapeTM

/-- `mem_PP_image` lifts odd binary naturals to `PP encBits`, accepting `encNat 3` while rejecting
both even `encNat 4` and the malformed word `[false]`. -/
example :
    let oddNats : Set ℕ := {n | n.testBit 0 = true}
    encNat '' oddNats ∈ PP encBits ∧
      encNat 3 ∈ encNat '' oddNats ∧
      encNat 4 ∉ encNat '' oddNats ∧
      [false] ∉ encNat '' oddNats := by
  intro oddNats
  have hoddP : oddNats ∈ P encNat :=
    ⟨fun n => n.testBit 0,
      ComputableInPolyTime.binary_testBit ComputableInPolyTime.id' (.const 0),
      fun _ => Iff.rfl⟩
  refine ⟨mem_PP_image Decoder.nat (BPP_subset_PP (P_subset_BPP hoddP)),
    ⟨3, by decide, rfl⟩, ?_, ?_⟩
  · rintro ⟨n, hn, h4⟩
    have := encNat.injective h4
    subst this
    exact absurd hn (by decide)
  · rintro ⟨n, -, hfalse⟩
    have hn0 : n = 0 := by
      have := congrArg Decoder.nat.decode hfalse
      rw [Decoder.nat.decode_enc] at this
      exact this.trans (by decide)
    subst hn0
    exact absurd hfalse (by decide)

end CslibFrontierTests.Computability.Complexity.Classes.PP.Vinodchandran
