/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.ModP.GapP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.ParityP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.WeightedReplay
import CslibFrontier.Computability.Complexity.Classes.WPP.Lowness
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.Ring.Parity

/-!
# Oracle self-lowness of `⊕P` (`⊕P^{⊕P} = ⊕P` and `P^{⊕P} = ⊕P`)

This module formalizes the self-lowness of parity polynomial time (`⊕P^{⊕P} = ⊕P` and
`P^{⊕P} = ⊕P`), proved by Papadimitriou and Zachos [PapadimitriouZachos1983] (see also
[BeigelGillHertrampf1990], [AroraBarak09]).

Given an oracle `A ∈ ParityP encBits` witnessed by `fYes ∈ SharpP encBits` with
`w ∈ A ↔ Odd (fYes w)`, the signed branch-weight replay
`Cslib.Complexity.weightedReplay machine input T (fun _ => 1) (fun x => (fYes x.2 : ℤ))` lies in
`GapP` (`Cslib.Complexity.GapP.weightedReplay_mem`). Because `acceptWeight` is preserved modulo `2`
under pointwise congruent branch weights (`acceptWeight_congr_emod`), it agrees modulo `2` with the
exact `0`/`1`-weighted replay of `Cslib.Complexity.weightedReplay_eq_exact`, giving

`weightedReplay machine input T (fun _ => 1) H a % 2 = if output_A(a).headD false then 1 else 0`.

Summing over certificates of length `p (enc a).length` via `GapP.sum_bits_mem` yields a `GapP`
function congruent modulo `2` to the `SharpPWithOracle A` acceptance count, placing
`ParityPWithOracle A enc ⊆ ParityP enc` via `mem_ModP_iff_exists_GapP` and `ModP_two`.

## Main results

* `Cslib.Complexity.ParityPWithOracle_eq_ParityP_of_mem_ParityP`: **Papadimitriou–Zachos
  self-lowness (`⊕P^{⊕P} = ⊕P`)** for every encoding `enc`.
* `Cslib.Complexity.PWithOracle_subset_ParityPWithOracle`,
  `Cslib.Complexity.mem_ParityPWithOracle_self`: relativized inclusion `P^A ⊆ ⊕P^A` and
  self-membership `A ∈ ⊕P^A`.
* `Cslib.Complexity.ParityPWithOracle_eq_ParityP_iff`: exact lowness characterization
  `Low(⊕P) = ⊕P`.
* `Cslib.Complexity.PWithOracle_subset_ParityP_of_mem_ParityP`: **`P^{⊕P} ⊆ ⊕P`**.
* `Cslib.Complexity.iUnion_ParityPWithOracle_ParityP`,
  `Cslib.Complexity.iUnion_PWithOracle_ParityP`: union collapses `⋃ A ∈ ⊕P, ⊕P^A = ⊕P` and
  `⋃ A ∈ ⊕P, P^A = ⊕P`.
* `Cslib.Complexity.mem_ParityP_image`: encoded images of `ParityP` problems lie in
  `ParityP encBits` whenever the encoding admits a polynomial-time decoder.
* `Cslib.Complexity.ParityP_subset_PPolyOn_of_encBits`: `ParityP encBits ⊆ PPolyOn encBits`
  transfers to every instance encoding `enc`.

## References

* [C. H. Papadimitriou, S. Zachos, *Two remarks on the power of counting*][PapadimitriouZachos1983]
* [R. Beigel, J. Gill, U. Hertrampf, *Counting classes: thresholds, parity, mods, and
  fewness*][BeigelGillHertrampf1990]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing (MultiTapePTM)
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime Decoder encBits encBits_apply encBool encBool_apply encProd encUnary
    length_encProd)
open _root_.Turing.MultiTapeMachine (FiniteConfig)
open Circuits.Boolean Probability.AdaptiveWeights Finset

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### Modulo-2 adaptive replay collapse -/

/-- Replacing branch weights by pointwise modulo-`2` congruent weights preserves `acceptWeight`
modulo `2`. -/
private theorem acceptWeight_congr_emod {σ : Type*} (D : ℤ) {p q : σ → ℤ}
    (step : σ → Bool → σ) (accept : σ → Bool) (hpq : ∀ s, p s % 2 = q s % 2) :
    ∀ n s, acceptWeight D p step accept n s % 2 = acceptWeight D q step accept n s % 2
  | 0, _ => rfl
  | n + 1, s => by
    have ihF := acceptWeight_congr_emod D step accept hpq n (step s false)
    have ihT := acceptWeight_congr_emod D step accept hpq n (step s true)
    have hsub : (D - p s) % 2 = (D - q s) % 2 := by
      rw [Int.sub_emod, hpq s, ← Int.sub_emod]
    simp only [acceptWeight]
    rw [Int.add_emod, Int.mul_emod (D - p s), Int.mul_emod (p s), hsub, hpq s, ihF, ihT,
      ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

open Classical in
/-- If `H (a, w)` is congruent to `if w ∈ A then 1 else 0` modulo `2` for every query `w`, then
`weightedReplay machine input T (fun _ => 1) H a` is congruent modulo `2` to the accepting
indicator of the deterministic oracle computation with oracle `A`. -/
private theorem weightedReplay_emod_two {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (input : α → List Bool) (T : α → ℕ) (H : α × List Bool → ℤ) (a : α)
    (hw : ∀ w, H (a, w) % 2 = if w ∈ A then 1 else 0) :
    weightedReplay machine input T (fun _ => 1) H a % 2 =
      if (OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (T a) (input a))).headD false then 1 else 0 := by
  let H₀ : α × List Bool → ℤ := fun x => if x.2 ∈ A then 1 else 0
  have hcongr : weightedReplay machine input T (fun _ => 1) H a % 2 =
      weightedReplay machine input T (fun _ => 1) H₀ a % 2 :=
    acceptWeight_congr_emod 1 machine.replyStep _ (fun cfg => by
      split_ifs with hq
      · simp only [H₀, hw (machine.pendingRequest cfg)]
        split_ifs <;> rfl
      · rfl) _ _
  rw [hcongr, weightedReplay_eq_exact (A := A) machine input T (fun _ => 1) H₀ a fun _ _ => rfl,
    one_pow, one_mul]
  split_ifs <;> rfl

/-- Every function in `SharpPWithOracle A enc` for `A ∈ ParityP encBits` agrees modulo `2` with
some function in `GapP enc`. -/
private theorem exists_GapP_emod_two_of_mem_SharpPWithOracle_of_mem_ParityP
    (hA : A ∈ ParityP encBits) {c : α → ℕ} (hc : c ∈ SharpPWithOracle A enc) :
    ∃ g ∈ GapP enc, ∀ a, g a % 2 = (c a : ℤ) % 2 := by
  obtain ⟨fYes, hfYes, hmem⟩ := mem_ParityP_iff_exists_SharpP.mp hA
  have hfYes_mod (w : List Bool) :
      ((fYes w : ℕ) : ℤ) % 2 = open Classical in if w ∈ A then 1 else 0 := by
    have hcast : ((fYes w : ℕ) : ℤ) % 2 = ((fYes w % 2 : ℕ) : ℤ) := (Int.natCast_emod _ 2).symm
    rw [hcast]
    by_cases hw : w ∈ A
    · simp only [hw, ↓reduceIte, Nat.odd_iff.mp ((hmem w).mp hw), Nat.cast_one]
    · have heven : fYes w % 2 = 0 :=
        (Nat.mod_two_eq_zero_or_one (fYes w)).resolve_right fun h1 =>
          hw ((hmem w).mpr (Nat.odd_iff.mpr h1))
      simp only [hw, ↓reduceIte, heven, Nat.cast_zero]
  obtain ⟨p, V, ⟨program, hprogram, hV⟩, hc_eq⟩ := hc
  obtain ⟨k, m, machine, c₀, d₀, hrun⟩ :=
    Probability.IsOraclePPTOn.exists_fin_run_pure_false hprogram
  let r : α → ℕ := fun a => p.eval (enc a).length
  let T : α → ℕ := fun a => c₀ * (2 * (enc a).length + 1 + r a + 1) ^ d₀
  let F := weightedReplay machine (encProd enc encBits) (fun x => T x.1) (fun _ => 1)
    fun x : (α × List Bool) × List Bool => (fYes x.2 : ℤ)
  have hF : F ∈ GapP (encProd enc encBits) :=
    GapP.weightedReplay_mem machine (by fun_prop) (by dsimp [T, r]; fun_prop)
      GapP.one_mem (SharpP.natCast_mem_GapP (SharpP.comp_mem hfYes (by fun_prop)))
  refine ⟨fun a => ∑ w : Fin (r a) → Bool, F (a, List.ofFn w),
    GapP.sum_bits_mem hF (by dsimp [r]; fun_prop), fun a => ?_⟩
  have hF_mod (w : Fin (r a) → Bool) :
      F (a, List.ofFn w) % 2 = if V (a, List.ofFn w) then 1 else 0 := by
    have hout : OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (T a) (encProd enc encBits (a, List.ofFn w))) = encBool (V (a, List.ofFn w)) := by
      simpa only [T, r, length_encProd, encBits_apply, List.length_ofFn, hV] using
        hrun (a, List.ofFn w) (languageOracle A)
    simpa only [F, hout, encBool_apply, List.headD_cons] using
      weightedReplay_emod_two (A := A) machine (encProd enc encBits) (fun x => T x.1)
        (fun x => (fYes x.2 : ℤ)) (a, List.ofFn w) hfYes_mod
  have hboole : ∀ w : Fin (r a) → Bool,
      ((if V (a, List.ofFn w) then (1 : ℤ) else 0) % 2) = if V (a, List.ofFn w) then 1 else 0 :=
    fun w => by split_ifs <;> rfl
  rw [Finset.sum_int_mod, Finset.sum_congr rfl fun w _ => (hF_mod w).trans (hboole w).symm,
    ← Finset.sum_int_mod, hc_eq a, acceptCount, ← Finset.sum_boole]

/-! ### Papadimitriou–Zachos self-lowness (`⊕P^{⊕P} = ⊕P`, `P^{⊕P} = ⊕P`, `Low(⊕P) = ⊕P`) -/

/-- **Papadimitriou–Zachos self-lowness (`⊕P^{⊕P} = ⊕P`)** [PapadimitriouZachos1983]:
for every oracle `A ∈ ParityP encBits` and every instance encoding `enc`,
`ParityPWithOracle A enc = ParityP enc`. -/
theorem ParityPWithOracle_eq_ParityP_of_mem_ParityP
    (hA : A ∈ ParityP encBits) (enc : α ↪ List Bool) :
    ParityPWithOracle A enc = ParityP enc := by
  apply Set.Subset.antisymm ?_ (ParityP_subset_ParityPWithOracle A enc)
  rintro L ⟨c, hc, hL⟩
  obtain ⟨g, hg, hmod⟩ := exists_GapP_emod_two_of_mem_SharpPWithOracle_of_mem_ParityP hA hc
  rw [← ModP_two, mem_ModP_iff_exists_GapP two_pos]
  refine ⟨g, hg, fun a => ?_⟩
  rw [hL a]
  change Odd (c a) ↔ g a % 2 ≠ 0
  have hcast : ((c a : ℕ) : ℤ) % 2 = ((c a % 2 : ℕ) : ℤ) := (Int.natCast_emod (c a) 2).symm
  rw [hmod a, hcast, ne_eq, Int.natCast_eq_zero, Nat.odd_iff]
  omega

/-- Every `P^A` problem lies in `ParityPWithOracle A`: a deterministic oracle decider ignores an
empty witness (`p = 0`). -/
theorem PWithOracle_subset_ParityPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ ParityPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨fun a => if f a then 1 else 0,
    ⟨0, fun x => f x.1, hf.preprocess (by fun_prop), fun a => by
      simp only [Polynomial.eval_zero, acceptCount_zero]⟩,
    fun a => ?_⟩
  rw [hL a]
  cases hfa : f a <;> simp [hfa]

/-- Every oracle `A` lies in `ParityPWithOracle A encBits`. -/
theorem mem_ParityPWithOracle_self (A : Set (List Bool)) : A ∈ ParityPWithOracle A encBits :=
  PWithOracle_subset_ParityPWithOracle A encBits (mem_PWithOracle_self A)

/-- **Exact characterization of `⊕P` oracle lowness (`Low(⊕P) = ⊕P`)**
[PapadimitriouZachos1983]: `ParityPWithOracle A encBits = ParityP encBits` if and only if
`A ∈ ParityP encBits`. -/
theorem ParityPWithOracle_eq_ParityP_iff :
    ParityPWithOracle A encBits = ParityP encBits ↔ A ∈ ParityP encBits :=
  ⟨fun h => h ▸ mem_ParityPWithOracle_self A,
    fun hA => ParityPWithOracle_eq_ParityP_of_mem_ParityP hA encBits⟩

/-- **`P^{⊕P} ⊆ ⊕P`** [PapadimitriouZachos1983]: polynomial-time adaptive Turing reductions to any
`⊕P` oracle stay inside `⊕P`, for every instance encoding `enc`. -/
theorem PWithOracle_subset_ParityP_of_mem_ParityP
    (hA : A ∈ ParityP encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ ParityP enc :=
  (PWithOracle_subset_ParityPWithOracle A enc).trans
    (ParityPWithOracle_eq_ParityP_of_mem_ParityP hA enc).le

/-- **The union of `⊕P^A` over `A ∈ ⊕P` is `⊕P`.** -/
theorem iUnion_ParityPWithOracle_ParityP (enc : α ↪ List Bool) :
    (⋃ A ∈ ParityP encBits, ParityPWithOracle A enc) = ParityP enc :=
  (Set.iUnion₂_congr fun _ hA => ParityPWithOracle_eq_ParityP_of_mem_ParityP hA enc).trans
    (Set.biUnion_const ⟨∅, P_subset_ParityP empty_mem_P⟩ _)

/-- **The union of `P^A` over `A ∈ ⊕P` on bit strings is `⊕P`.** -/
theorem iUnion_PWithOracle_ParityP :
    (⋃ A ∈ ParityP encBits, PWithOracle A encBits) = ParityP encBits := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun _ hA => PWithOracle_subset_ParityP_of_mem_ParityP hA encBits)
    fun A hA => Set.mem_iUnion₂.mpr ⟨A, hA, mem_PWithOracle_self A⟩

/-! ### Encoded images of `ParityP` and encoding transfer for `ParityP ⊆ P/poly` -/

/-- **Images of problems in `⊕P`**: the encoded image `encB '' B` of a `ParityP encB` problem lies
in `ParityP encBits` whenever `encB` has a polynomial-time decoder, by intersecting the
polynomial-time validity check `encB (D.decode w) = w` with the pullback `D.decode ⁻¹' B`. -/
theorem mem_ParityP_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ ParityP encB) : encB '' B ∈ ParityP encBits := by
  have henc : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  have hvalid : ({w : List Bool | encB (D.decode w) = w} : Set (List Bool)) ∈ P encBits :=
    ⟨fun w => decide (encB (D.decode w) = w),
      by have := D.computableInPolyTime; fun_prop, fun _ => by simp⟩
  have hpre : (D.decode ⁻¹' B) ∈ ParityP encBits :=
    PolyTimeReducible.mem_ParityP ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩ hB
  have heq : encB '' B = {w : List Bool | encB (D.decode w) = w} ∩ (D.decode ⁻¹' B) := by
    ext w
    exact ⟨fun ⟨b, hb, hbw⟩ => hbw ▸ ⟨congrArg encB (D.decode_enc b), by simpa [D.decode_enc]⟩,
      fun ⟨hw, hb⟩ => ⟨D.decode w, hb, hw⟩⟩
  exact heq ▸ inter_mem_ParityP (P_subset_ParityP hvalid) hpre

/-- Raw-word `ParityP encBits ⊆ PPolyOn encBits` transfers to every instance encoding `enc`, via
the `⊕P`-completeness of `ParitySAT` and `cnfDecoder`. -/
theorem ParityP_subset_PPolyOn_of_encBits
    (h : ParityP encBits ⊆ PPolyOn encBits) (enc : α ↪ List Bool) :
    ParityP enc ⊆ PPolyOn enc := by
  intro L hL
  obtain ⟨f, hf, hiff⟩ := ParitySAT_parityPComplete.2 enc L hL
  have hSAT_bits : encCNF '' ParitySAT ∈ ParityP encBits :=
    mem_ParityP_image cnfDecoder ParitySAT_parityPComplete.1
  have hred : PolyTimeReducible enc encBits L (encCNF '' ParitySAT) :=
    ⟨fun a => encCNF (f a), hf.encoding_comp,
      fun a => (hiff a).trans encCNF.injective.mem_set_image.symm⟩
  exact hred.mem_PPolyOn (h hSAT_bits)

end Cslib.Complexity
