/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Instance
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Memory
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Tactic.Realize

/-!
# Input Factor Parsing (`initFactors`)

Reads `factors.length` serialized `encodeFactor` payloads from the input word array and emits a
contiguous array of 4-word descriptors (`HoldsFactorList`). Parallel with bucket elimination steps.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.initFactors`: serialized factor descriptor parser.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem holdsIn_encodeFactor_cons {curRaw : ℕ} {f : FactorTable ℕ ℕ}
    {rest : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hraw : HoldsIn curRaw ((f :: rest).flatMap encodeFactor) s) :
    curRaw < s.frontier ∧
      curRaw + 1 < s.frontier ∧
      s.mem curRaw = f.scope.length ∧
      s.mem (curRaw + 1) = f.entries.size ∧
      HoldsIn (curRaw + 2) f.scope s ∧
      HoldsIn (curRaw + 2 + f.scope.length) f.entries.toList s ∧
      HoldsIn (curRaw + 2 + f.scope.length + f.entries.size)
        (rest.flatMap encodeFactor) s := by
  simp only [List.flatMap_cons, encodeFactor, List.cons_append, List.nil_append,
    List.append_assoc] at hraw
  obtain ⟨h1, hm_sc, hr1⟩ := hraw.cons
  obtain ⟨h2, hm_en, hr2⟩ := hr1.cons
  rw [Nat.add_assoc] at hr2
  obtain ⟨hsc, hr3⟩ := HoldsIn.append_iff.mp hr2
  obtain ⟨hen, hrest⟩ := HoldsIn.append_iff.mp hr3
  exact ⟨h1, h2, hm_sc, hm_en, hsc, hen, by simpa [Array.length_toList] using hrest⟩

private def initFactorBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let scLen ← Memory.read x.2
  let enLen ← Memory.read (x.2 + 1)
  writeDesc ⟨x.1.1 + 4 * x.1.2, x.2 + 2, scLen, x.2 + 2 + scLen, enLen⟩
  pure (x.2 + 2 + scLen + enLen)

private abbrev initFactorBodySafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 4 ∧ Fits w (x.2 + 2 + s.mem x.2 + s.mem (x.2 + 1)) ∧ Fits w (x.1.1 + 4 * x.1.2 + 3)

/-- Parse serialized raw `encodeFactor` records into a 4-word descriptor array. -/
def initFactors (args : ℕ × ℕ) : Memory.Prog ℕ := do
  let descBase ← Memory.allocDirty (4 * args.2)
  let _ ← forRangeFoldProg initFactorBody descBase args.2 args.1
  pure descBase

/-- Invariant of the loop of `initFactors` after `k` records, for the input state `s`: the
descriptors of the first `k` factors sit at `s.frontier` and survive every later step that keeps
the cells below the next descriptor. -/
private abbrev InitInv (w L : ℕ) (factors : List (FactorTable ℕ ℕ)) (s : Memory.State) (k : ℕ)
    (cur : ℕ) (t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧ t.frontier = s.frontier + 4 * L ∧
    HoldsIn cur ((factors.drop k).flatMap encodeFactor) s ∧
    ∀ t', PreservesBelow (s.frontier + 4 * k) t t' → HoldsFactorList s.frontier (factors.take k) t'

private theorem initFactorBody_framed {w L k cur : ℕ} {factors : List (FactorTable ℕ ℕ)}
    {s t : Memory.State} (hlen : factors.length = L) (hk : k < L)
    (hpres : PreservesBelow s.frontier s t) (hinv : InitInv w L factors s k cur t) :
    initFactorBodySafe w ((s.frontier, k), cur) t ∧
      Memory.FramedTriple w t (initFactorBody ((s.frontier, k), cur)) 6 (Set.Ici s.frontier)
        (InitInv w L factors s (k + 1)) := by
  obtain ⟨hwf_t, hfr, hraw_t, hhold⟩ := hinv
  rw [List.drop_eq_getElem_cons (by omega)] at hraw_t
  obtain ⟨h1, h2, hm_sc, hm_en, hsc, hen, hrest⟩ := holdsIn_encodeFactor_cons hraw_t
  have hen_bd : cur + 2 + factors[k].scope.length + factors[k].entries.size ≤ s.frontier := by
    simpa [Array.length_toList] using hen.1
  have hr₀ : t.mem cur = factors[k].scope.length := (hpres.2.2 _ h1).trans hm_sc
  have hr₁ : t.mem (cur + 1) = factors[k].entries.size := (hpres.2.2 _ h2).trans hm_en
  obtain ⟨hv, hfr₁, hwf₁, -, hout, hhf, hm0, hm2⟩ := writeDesc_spec (w := w) (F := s.frontier)
    ⟨s.frontier + 4 * k, cur + 2, t.mem cur, cur + 2 + t.mem cur, t.mem (cur + 1)⟩ hwf_t
    (Nat.le_add_right _ _) (by dsimp only; omega) (Or.inl (hsc.1.trans (Nat.le_add_right _ _)))
    (Or.inl (by dsimp only; omega)) hr₀ hr₁
    (hsc.mono_frontier hpres) (hr₀ ▸ hen.mono_frontier hpres)
  have hwd := writeDesc_framed (F := s.frontier) _ hv (Nat.le_add_right _ _)
  dsimp only [initFactorBodySafe] at hout hhf hm0 hm2 ⊢
  refine ⟨⟨by fits [hwf_t.frontier_fits],
    hr₀.symm ▸ hr₁.symm ▸ by fits [hwf_t.frontier_fits], by fits [hwf_t.frontier_fits]⟩, ?_⟩
  unfold initFactorBody
  framed_triple
  · refine ⟨hwf₁, hfr₁.trans hfr, by rw [hr₀, hr₁]; exact hrest, fun t' hp => ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      holdsFactorList_append, List.length_take_of_le (by omega)]
    have hf := hhf.mono le_rfl (by rw [hm0]; omega) (by rw [hm2]; omega) hp
    exact ⟨hhold t' (PreservesBelow.trans ⟨by omega, hfr₁.ge, fun a ha => hout a (Or.inl ha)⟩
      (hp.mono_bound (by omega))), hf, hf.1⟩

private theorem initFactors_loop {w rawPtr facLen : ℕ} {factors : List (FactorTable ℕ ℕ)}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hlen : factors.length = facLen)
    (hraw : HoldsIn rawPtr (factors.flatMap encodeFactor) s)
    (hfit : Fits w (s.frontier + 4 * facLen)) :
    forRangeFoldSafe initFactorBody initFactorBodySafe w s.frontier facLen rawPtr
      ⟨s.mem, s.frontier + 4 * facLen⟩ ∧
      Memory.FramedTriple w ⟨s.mem, s.frontier + 4 * facLen⟩
        (forRangeFoldProg initFactorBody s.frontier facLen rawPtr) (6 * facLen)
        (Set.Ici s.frontier) (InitInv w facLen factors s facLen) :=
  forRangeFoldProg_framed (InitInv w facLen factors s)
    ⟨⟨hfit, hwf.mem_fits⟩, rfl, by simpa using hraw, fun t' hp => by
      simpa [HoldsFactorList] using (Nat.le_add_right _ _).trans hp.2.1⟩
    (fun k hk _ t hinv hmod => initFactorBody_framed hlen hk
      (preservesBelow_of_modifies hmod ⟨le_rfl, Nat.le_add_right _ _, fun _ _ => rfl⟩) hinv)
    fun _ _ h _ => h

theorem initFactors_spec {w : ℕ} {rawPtr facLen : ℕ}
    {factors : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hlen : factors.length = facLen)
    (hraw : HoldsIn rawPtr (factors.flatMap encodeFactor) s)
    (hfit : Fits w (s.frontier + 4 * facLen)) :
    let res := (Memory.spec 0).clientResult s (initFactors (rawPtr, facLen))
    let s' := (Memory.spec 0).clientState s (initFactors (rawPtr, facLen))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initFactors (rawPtr, facLen))) ∧
      s'.frontier = s.frontier + 4 * facLen ∧
      PreservesBelow s.frontier s s' ∧
      res = s.frontier ∧
      HoldsFactorList res factors s' ∧
      memoryCost (initFactors (rawPtr, facLen)) s ≤ 1 + 6 * facLen := by
  subst hlen
  obtain ⟨hv, hc, hm, hfr, hres, hholds⟩ := framedTriple_iff_realization.mp <|
    Memory.FramedTriple.allocDirty_bind (s := s)
      (next := fun b => forRangeFoldProg initFactorBody b factors.length rawPtr >>= fun _ => pure b)
      hfit ((initFactors_loop hwf rfl hraw hfit).2.call (c₂ := 0) subset_rfl fun _ t h _ =>
        Memory.FramedTriple.pure (Q := fun r t => t.frontier = s.frontier + 4 * factors.length ∧
          r = s.frontier ∧ HoldsFactorList r factors t)
          ⟨h.2.1, rfl, by simpa using h.2.2.2 t (PreservesBelow.refl (by omega))⟩)
  exact ⟨hv, hfr, preservesBelow_of_modifies hm (.refl le_rfl), hres, hholds, hc.trans (by omega)⟩

theorem initFactors_realizes :
    Realizes .exact initFactors WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        ∃ (factors : List (FactorTable ℕ ℕ)),
          Fits w 4 ∧
          Fits w (s.frontier + 4 * args.2) ∧
          factors.length = args.2 ∧
          HoldsIn args.1 (factors.flatMap encodeFactor) s)
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg (body := initFactorBody) (bodySafe := initFactorBodySafe)
    (by
      unfold initFactorBody
      realize [writeDesc_realizes]
      all_goals fits [h.1, h.2.1, h.2.2])
    fun _ _ => (memoryCost_bind' ..).symm ▸ Nat.le_add_right 1 _
  unfold initFactors
  realize [hloop]
  · fits [h.choose_spec.2.1]
  · exact (initFactors_loop hmem h.choose_spec.2.2.1 h.choose_spec.2.2.2 h.choose_spec.2.1).1

end Cslib.Algorithms.WordRAM.VariableElimination
