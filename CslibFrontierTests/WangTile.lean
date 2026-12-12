/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict
import CslibFrontier.Computability.WangTile.Compactness
import CslibFrontier.Computability.WangTile.Pointed
import CslibFrontier.Computability.WangTile.Robinson.Reduction
import CslibFrontier.Computability.WangTile.Routing
import CslibFrontier.Computability.WangTile.SeededUndecidable
import CslibFrontier.Computability.WangTile.TilesPlaneOfEveryTileOccurs
import CslibFrontier.Computability.WangTile.Undecidable
import Mathlib.Tactic.FinCases

/-!
# Wang tilings, pointed extensions, sublists, routing, and undecidability tests

Checked positive and negative instances for plane/quadrant/pointed tilings, TM0 equivalence,
every-tile-occurs sublists, seed removal, undecidability, and routed scaffolds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WangTile

open Cslib Cslib.WangTile

/-! ### Encoding preservation and basic plane / quadrant / pointed / TM0 checks -/

-- Ordinary imports expose the documented tuple coding of both records.
example (t : WangTile) :
    Encodable.encode t = Encodable.encode (t.top, t.bottom, t.left, t.right) := rfl

example (I : SeededInstance) : Encodable.encode I = Encodable.encode (I.tiles, I.seed) := rfl

example : (⟨0, 0, 0, 0⟩ : WangTile) ∈ [⟨1, 2, 3, 4⟩, ⟨0, 0, 0, 0⟩] ∧
    (⟨0, 0, 0, 0⟩ : WangTile) ≠ ⟨1, 2, 3, 4⟩ := by decide

private def monochrome : WangTile := ⟨0, 0, 0, 0⟩
private def mismatch : WangTile := ⟨0, 0, 0, 1⟩
private def useless : WangTile := ⟨1, 2, 3, 4⟩

private theorem monochrome_tiles : TilesPlane [monochrome] :=
  ⟨fun _ _ => monochrome, by simp [monochrome]⟩

example :
    ¬ TilesPlane [] ∧
    EveryTileOccurs [] ∧
    (∀ n, Nonempty (Rectangle [monochrome] (n + 1) (n + 1))) ∧
    ¬ TilesPlane [mismatch] ∧
    ¬ TilesQuadrant ⟨[monochrome], mismatch⟩ ∧
    TilesQuadrant ⟨[monochrome], monochrome⟩ ∧
    TilesPlane [monochrome, useless] ∧
    ¬ EveryTileOccurs [monochrome, useless] := by
  refine ⟨fun ⟨f, hf⟩ => by simpa using (hf 0 0).1, by simp [EveryTileOccurs],
    (tilesPlane_iff_squares [monochrome]).mp monochrome_tiles, ?_, ?_, ?_,
    ⟨fun _ _ => monochrome, fun _ _ => ⟨by simp, rfl, rfl⟩⟩, ?_⟩
  · rintro ⟨f, hf⟩
    have h₀ : f 0 0 = mismatch := by simpa using (hf 0 0).1
    have h₁ : f 1 0 = mismatch := by simpa using (hf 1 0).1
    have he := (hf 0 0).2.1
    simp [h₀, h₁, mismatch] at he
  · rintro ⟨f, hseed, hf⟩
    have hm := (hf 0 0).1
    rw [hseed] at hm
    simp [monochrome, mismatch] at hm
  · apply (tilesQuadrant_iff_seededSquares _).mpr
    intro n
    exact ⟨{
      tile := fun _ _ => monochrome
      mem := by simp
      horizontal := by simp [monochrome]
      vertical := by simp [monochrome]
      corner := rfl }⟩
  · intro h
    obtain ⟨f, h₀, hf⟩ := h useless (by simp)
    have h₁ := (hf 1 0).1
    have := (hf 0 0).2.1
    obtain h₁ | h₁ : f 1 0 = monochrome ∨ f 1 0 = useless := by simpa using h₁
    all_goals simp_all [monochrome, useless]

private def haltM : Turing.TM0.Machine Bool Unit := fun _ _ => none
private def moveM : Turing.TM0.Machine Bool Unit := fun _ _ => some ((), .move .right)
private def crossM : Turing.TM0.Machine Bool (Fin 2) := fun q a =>
  if q = 0 then some (1, .move .left) else if a then some (1, .write true) else none

private theorem not_tilesQuadrant_haltM (input : List Bool) :
    ¬ TilesQuadrant (OfTM0.seededInstance haltM input) := by
  intro h
  apply (OfTM0.tilesQuadrant_seededInstance_iff haltM input).mp h
  apply (Turing.TM0.eval_dom_iff haltM input).mpr
  exact ⟨_, Relation.ReflTransGen.refl, rfl⟩

private theorem tilesQuadrant_moveM (input : List Bool) :
    TilesQuadrant (OfTM0.seededInstance moveM input) := by
  apply (OfTM0.tilesQuadrant_seededInstance_iff moveM input).mpr
  intro h
  obtain ⟨cfg, _, hc⟩ := (Turing.TM0.eval_dom_iff moveM input).mp h
  obtain ⟨q, x, L, R, rfl⟩ := Turing.TM0.exists_cfgOf cfg
  rw [Turing.TM0.step_of_eq_right (M := moveM) (q := q) (a := x) (q' := ()) rfl L R] at hc
  cases hc

/-- TM0 boundary (left move onto blank), pointed extensions, and concrete seed removal. -/
example (input : List Bool) :
    ¬ TilesQuadrant (OfTM0.seededInstance crossM [true]) ∧
    TilesAtOrigin (pointedExtension (OfTM0.seededInstance moveM input)) ∧
    ¬ TilesAtOrigin (pointedExtension (OfTM0.seededInstance haltM input)) ∧
    ¬ TilesAtOrigin (pointedExtension ⟨[], monochrome⟩) ∧
    ¬ Nonempty (SeededSquare (pointedExtension ⟨[mismatch], mismatch⟩) 1) ∧
    TilesPlane (Robinson.removeSeed ⟨[⟨3, 3, 3, 3⟩], ⟨3, 3, 3, 3⟩⟩) ∧
    ¬ TilesPlane (Robinson.removeSeed ⟨[], ⟨3, 3, 3, 3⟩⟩) := by
  refine ⟨?_, (tilesAtOrigin_pointedExtension_iff _).mpr (tilesQuadrant_moveM input),
    fun h => not_tilesQuadrant_haltM input ((tilesAtOrigin_pointedExtension_iff _).mp h),
    fun h => by
      obtain ⟨f, _, hf⟩ := (tilesAtOrigin_pointedExtension_iff _).mp h
      simpa using (hf 0 0).1,
    ?_, ?_, ?_⟩
  · intro h
    apply (OfTM0.tilesQuadrant_seededInstance_iff crossM [true]).mp h
    apply (Turing.TM0.eval_dom_iff crossM [true]).mpr
    refine ⟨Turing.TM0.cfgOf 1 false [] [true], Relation.ReflTransGen.single ?_, rfl⟩
    change Turing.TM0.step crossM (Turing.TM0.cfgOf 0 true [] []) =
      some (Turing.TM0.cfgOf 1 false [] [true])
    exact Turing.TM0.step_of_eq_left (M := crossM) (q := 0) (a := true) (q' := 1) rfl [] []
  · intro h
    obtain ⟨s⟩ := seededSquare_of_pointedExtension h
    have h₀ : s.tile 0 0 = mismatch := by simpa using s.mem 0 0
    have h₁ : s.tile 1 0 = mismatch := by simpa using s.mem 1 0
    have he := s.horizontal 0 0 (by decide)
    simp [h₀, h₁, mismatch] at he
  · exact (Robinson.tilesPlane_removeSeed_iff _).mpr
      ⟨fun _ _ => ⟨3, 3, 3, 3⟩, rfl, fun _ _ => ⟨by simp, rfl, rfl⟩⟩
  · intro h
    obtain ⟨f, _, hf⟩ := (Robinson.tilesPlane_removeSeed_iff _).mp h
    simpa using (hf 0 0).1

-- Ordinary `module` imports expose `Supports.inhabited`, so `(hS.inhabited.default).val = default`
-- and the default `hd := by rfl` proof of `eval_restrict_dom` hold by `rfl`, including on
-- non-subsingleton state types such as `Fin 2`.
example {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) {S : Set Λ}
    (hS : Turing.TM0.Supports M S) (l : List Γ) :
    let _ := hS.inhabited
    (hS.inhabited.default).val = default ∧
      ((Turing.TM0.eval (Turing.TM0.restrict M hS) l).Dom ↔ (Turing.TM0.eval M l).Dom) :=
  let _ := hS.inhabited
  ⟨rfl, Turing.TM0.eval_restrict_dom M hS (l := l)⟩

private theorem supports_crossM : Turing.TM0.Supports crossM {q : Fin 2 | q = 0 ∨ q = 1} :=
  ⟨Or.inl rfl, fun {q a q' s} _ _ => by fin_cases q' <;> simp⟩

example (l : List Bool) :
    let _ := supports_crossM.inhabited
    (supports_crossM.inhabited.default).val = (default : Fin 2) ∧
      ((Turing.TM0.eval (Turing.TM0.restrict crossM supports_crossM) l).Dom ↔
        (Turing.TM0.eval crossM l).Dom) :=
  let _ := supports_crossM.inhabited
  ⟨rfl, Turing.TM0.eval_restrict_dom crossM supports_crossM (l := l)⟩

example (f : List Cslib.WangTile → Bool) (hf : Computable f) :
    ¬ ∀ τ, f τ = true ↔ TilesPlane τ := by
  intro decides
  apply not_computablePred_tilesPlane
  have hp : ComputablePred (fun τ => f τ = true) :=
    ⟨inferInstance, hf.of_eq fun _ => by simp⟩
  exact hp.of_eq decides

/-! ### Routed scaffolds: realization without forcing, and spaced carrier wires -/

private def uniformScaffold (role : RouteRole) : RoutedScaffold where
  tiles := [monochrome]
  role := fun _ => role

private def activeAddressing (n : ℕ) : AddressedSquare (uniformScaffold .active) n where
  base := {
    tile := fun _ _ => monochrome
    mem := fun _ _ => List.mem_cons_self
    horizontal := fun _ _ _ => rfl
    vertical := fun _ _ _ => rfl }
  point := fun i j => (i.val, j.val)
  horizontalSource := fun _ _ => (0, 0)
  verticalSource := fun _ _ => (0, 0)
  corner_zero := fun _ _ h => RouteRole.noConfusion h
  hstep := fun _ _ _ _ _ => by simp [uniformScaffold, RouteRole.horizontalOutgoing]
  vstep := fun _ _ _ _ _ => by simp [uniformScaffold, RouteRole.verticalOutgoing]

/-- Active scaffolds realize every pointed plane yet fail `Forces`. -/
example : Realizes (uniformScaffold .active) ∧ ¬ Forces (uniformScaffold .active) := by
  refine ⟨realizes_of_addressedSquares fun n => ⟨n, le_rfl, ⟨activeAddressing n⟩⟩, fun forces => ?_⟩
  let I : SeededInstance := ⟨[monochrome], ⟨1, 1, 1, 1⟩⟩
  have combined : TilesPlane (combine (uniformScaffold .active) I) :=
    ⟨fun _ _ => layer monochrome monochrome, fun _ _ =>
      ⟨mem_combine.mpr ⟨monochrome, List.mem_cons_self, monochrome,
        mem_routedPayloads.mpr List.mem_cons_self, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨square⟩ := forces I combined 0
  have hm := square.mem 0 0
  rw [square.corner] at hm
  have ht := congrArg WangTile.top (List.mem_singleton.mp hm)
  simp [I, monochrome] at ht

private def wireTile (x y : ℤ) : WangTile :=
  ⟨((y + 1) % 2).toNat, (y % 2).toNat, (x % 2).toNat, ((x + 1) % 2).toNat⟩

private def wireScaffold : RoutedScaffold where
  tiles := [⟨1, 0, 0, 1⟩, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 1, 0⟩]
  role t := if t.bottom = 0 then
    if t.left = 0 then .corner else .horizontal
    else if t.left = 0 then .vertical else .inactive

private def wirePlane : Plane wireScaffold.tiles where
  tile := wireTile
  mem x y := by simp only [wireScaffold, wireTile, List.mem_cons, WangTile.mk.injEq]; omega
  horizontal := fun _ _ => rfl
  vertical := fun _ _ => rfl

private def spacedGrid (n : ℕ) : RoutedGrid wireScaffold wirePlane n where
  column i := 2 * (i.val : ℤ)
  row j := 2 * (j.val : ℤ)
  column_strictMono := fun i j h => by
    change 2 * (i.val : ℤ) < 2 * (j.val : ℤ); have : i.val < j.val := h; omega
  row_strictMono := fun i j h => by
    change 2 * (i.val : ℤ) < 2 * (j.val : ℤ); have : i.val < j.val := h; omega
  crossing := fun i j => Or.inr (by simp [wireScaffold, wirePlane, wireTile])
  corner := rfl
  horizontal i j x h₁ h₂ := by
    have hx : x = 2 * (i.val : ℤ) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂; omega
    simp [wireScaffold, wirePlane, wireTile, hx, Int.add_emod]
  vertical i j y h₁ h₂ := by
    have hy : y = 2 * (j.val : ℤ) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂; omega
    simp [wireScaffold, wirePlane, wireTile, hy, Int.add_emod]

private def spacedAddressing : AddressedSquare wireScaffold 1 where
  base := {
    tile := fun i j => wireTile i.val j.val
    mem := by decide +kernel
    horizontal := by decide +kernel
    vertical := by decide +kernel }
  point := fun _ _ => (0, 0)
  horizontalSource := fun _ _ => (0, 0)
  verticalSource := fun _ _ => (0, 0)
  corner_zero := by decide +kernel
  hstep := by
    intro i j hi
    have hi0 : i = 0 := Fin.ext
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)))
    subst i
    fin_cases j <;> simp [wireScaffold, wireTile,
      RouteRole.horizontalCarrier, RouteRole.horizontalOutgoing]
  vstep := by
    intro i j hj
    have hj0 : j = 0 := Fin.ext
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hj)))
    subst j
    fin_cases i <;> simp [wireScaffold, wireTile,
      RouteRole.verticalCarrier, RouteRole.verticalOutgoing]

example :
    (spacedGrid 1).column 0 < 1 ∧ 1 < (spacedGrid 1).column 1 ∧
    wireScaffold.role (wirePlane.tile 1 0) = .horizontal ∧
    (spacedGrid 1).row 0 < 1 ∧ 1 < (spacedGrid 1).row 1 ∧
    wireScaffold.role (wirePlane.tile 0 1) = .vertical ∧
    wireScaffold.role (spacedAddressing.base.tile 0 0) = .corner ∧
    spacedAddressing.point 0 0 = (0, 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, spacedAddressing.corner_zero 0 0 rfl⟩

end CslibFrontierTests.WangTile
