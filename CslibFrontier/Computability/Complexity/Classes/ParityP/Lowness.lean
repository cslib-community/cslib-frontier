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
import CslibFrontier.Computability.Complexity.Classes.ParityP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.WeightedReplay
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.ZMod.Basic

/-!
# Oracle self-lowness of `⊕P` (`⊕P^{⊕P} = ⊕P` and `P^{⊕P} = ⊕P`)

This module formalizes the self-lowness of parity polynomial time (`⊕P^{⊕P} = ⊕P` and
`P^{⊕P} = ⊕P`), proved by Papadimitriou and Zachos [PapadimitriouZachos1983] (see also
[BeigelGillHertrampf1990], [AroraBarak09]).

Given an oracle `A ∈ ParityP encBits` witnessed by `fYes ∈ SharpP encBits` with
`w ∈ A ↔ Odd (fYes w)`, applying `Cslib.Complexity.SharpPWithOracle.exists_clock_weightedReplay`
along `Int.castRingHom (ZMod 2)` with unit denominator `D = 1` and query numerator
`H (a, w) = (fYes w : ℤ)` yields a `GapP` function agreeing with the `SharpPWithOracle A`
acceptance count in `ZMod 2`, placing `ParityPWithOracle A enc ⊆ ParityP enc` via
`mem_ModP_iff_exists_GapP` and `ModP_two`.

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

open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encBits)
open Circuits.Boolean

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### Papadimitriou–Zachos self-lowness (`⊕P^{⊕P} = ⊕P`, `P^{⊕P} = ⊕P`, `Low(⊕P) = ⊕P`) -/

/-- **Papadimitriou–Zachos self-lowness (`⊕P^{⊕P} = ⊕P`)** [PapadimitriouZachos1983]:
for every oracle `A ∈ ParityP encBits` and every instance encoding `enc`,
`ParityPWithOracle A enc = ParityP enc`. -/
theorem ParityPWithOracle_eq_ParityP_of_mem_ParityP
    (hA : A ∈ ParityP encBits) (enc : α ↪ List Bool) :
    ParityPWithOracle A enc = ParityP enc := by
  apply Set.Subset.antisymm ?_ (ParityP_subset_ParityPWithOracle A enc)
  rintro L ⟨c, hc, hL⟩
  obtain ⟨fYes, hfYes, hmem⟩ := mem_ParityP_iff_exists_SharpP.mp hA
  obtain ⟨_, -, hsim⟩ :=
    SharpPWithOracle.exists_clock_weightedReplay (Int.castRingHom (ZMod 2)) hc
  obtain ⟨g, hg, hmod⟩ := hsim (D := fun _ => 1) (H := fun x => (fYes x.2 : ℤ))
    GapP.one_mem (SharpP.natCast_mem_GapP (SharpP.comp_mem hfYes (by fun_prop)))
  rw [← ModP_two, mem_ModP_iff_exists_GapP two_pos]
  refine ⟨g, hg, fun a => ?_⟩
  have hga : (g a : ZMod 2) = (c a : ZMod 2) := by
    simpa only [Int.coe_castRingHom, Int.cast_one, one_pow, one_mul] using
      hmod a fun w _ => by
        simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_one]
        split_ifs with hw
        · rw [← ZMod.natCast_mod, Nat.odd_iff.mp ((hmem w).mp hw), Nat.cast_one]
        · exact (ZMod.natCast_eq_zero_iff _ 2).mpr
            (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mt (hmem w).mpr hw)))
  rw [hL a, ne_eq, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hga,
    ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]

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
