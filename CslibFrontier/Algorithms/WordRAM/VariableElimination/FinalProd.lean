/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Horner
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Final Scalar-Table Product (`finalResultProd`)

Multiplies the constant (`index 0`) entry of each remaining factor table after eliminating all
ordered variables, yielding `ElimState.result`. Independent of `BuildEntries`, `Partition`,
`OutScope`, `ElimVar`, and `ElimLoop`.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.finalResultProd`: final scalar product program.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Final scalar-table product (`finalResultProd`) and factor parsing (`initFactors`) -/

private theorem getD_zero_le_capFactor (f : FactorTable ℕ ℕ) :
    f.entries.getD 0 0 ≤ capFactor f := by
  unfold Array.getD capFactor
  split_ifs with h0
  · refine le_trans ?_ (le_max_right 1 _)
    have hmem : f.entries[0] ∈ f.entries.toList := by
      rw [← Array.getElem_toList (xs := f.entries) (i := 0) (by simpa using h0)]
      exact List.getElem_mem _
    exact List.mem_le_foldl_max hmem
  · omega

/-- Arguments `(livePtr, liveLen)` for `finalResultProd`. -/
structure FinalProdArgs where
  /-- Field `livePtr` of `FinalProdArgs`. -/
  livePtr : ℕ
  /-- Field `liveLen` of `FinalProdArgs`. -/
  liveLen : ℕ
  /-- Field `scalar` of `FinalProdArgs`. -/
  scalar : ℕ

/-- Faithful three-word encoding of `FinalProdArgs`. -/
word_enc_structure encFinalProdArgs : FinalProdArgs where
  livePtr : wordWords, liveLen : wordWords, scalar : wordWords

instance : WordEncoding FinalProdArgs := ⟨3, encFinalProdArgs⟩

private def finalProdBody : (ℕ × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ⟨(livePtr, k), acc⟩ => do
    let enPtr ← Memory.read (livePtr + 4 * k + 2)
    let enLen ← Memory.read (livePtr + 4 * k + 3)
    let e0 ← if enLen = 0 then pure 0 else Memory.read enPtr
    pure (acc * e0)

/-- Multiply the `0`-th entries of all final scalar factor tables. -/
def finalResultProd (args : FinalProdArgs) : Memory.Prog ℕ :=
  forRangeFoldProg finalProdBody args.livePtr args.liveLen args.scalar

private theorem mul_getD_zero_le {acc B : ℕ} {f : FactorTable ℕ ℕ}
    {rest : List (FactorTable ℕ ℕ)} (h : acc * (capFactor f * (rest.map capFactor).prod) ≤ B) :
    acc * f.entries.getD 0 0 * (rest.map capFactor).prod ≤ B :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (getD_zero_le_capFactor f))).trans
    ((Nat.mul_assoc _ _ _).trans_le h)

/-- Entry `0` of a factor table matches the conditional memory read on its descriptor. -/
private theorem holdsFactor_entry0 {cur : ℕ} {f : FactorTable ℕ ℕ} {s : Memory.State}
    (hf : HoldsFactor cur f s) :
    (if s.mem (cur + 3) = 0 then 0 else s.mem (s.mem (cur + 2))) = f.entries.getD 0 0 := by
  obtain ⟨-, -, hel, -, hent⟩ := hf
  split_ifs with h0
  · simp [Array.getD, show ¬0 < f.entries.size by omega]
  · have hpos : 0 < f.entries.size := by omega
    have hget := hent.2.get 0 (by rw [Array.length_toList]; exact hpos)
    simp only [Nat.add_zero, Array.getElem_toList] at hget
    simp only [Array.getD, hpos, ↓reduceDIte]
    exact hget

private theorem finalProdBody_framed {w livePtr k acc : ℕ} {f : FactorTable ℕ ℕ} {s : Memory.State}
    (hf : HoldsFactor (livePtr + 4 * k) f s) :
    Memory.FramedTriple w s (finalProdBody ((livePtr, k), acc)) 3 ∅ fun r t =>
      r = acc * f.entries.getD 0 0 ∧ t = s := by
  have he0 := holdsFactor_entry0 hf
  obtain ⟨hd, -, hel, -, hent⟩ := hf
  have hbd := hent.1
  rw [Array.length_toList] at hbd
  unfold finalProdBody
  framed_triple
  · exact ⟨by rw [← he0, ite_eq_left ‹_›], rfl⟩
  · exact ⟨by rw [← he0, ite_eq_right ‹_›], rfl⟩

theorem finalResultProd_spec {w : ℕ} {args : FinalProdArgs}
    {es : ElimState ℕ ℕ} {s : Memory.State}
    (hsc : args.scalar = es.scalar) (hlen : args.liveLen = es.live.length)
    (hlive : HoldsFactorList args.livePtr es.live s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (finalResultProd args)) ∧
      (Memory.spec 0).clientState s (finalResultProd args) = s ∧
      (Memory.spec 0).clientResult s (finalResultProd args) = es.result ∧
      memoryCost (finalResultProd args) s ≤ 3 * args.liveLen := by
  obtain ⟨hv, hc, -, hres, hst⟩ := framedTriple_iff_realization.mp <|
    forRangeFoldProg_framed_triple (w := w) (body := finalProdBody) (env := args.livePtr)
      (n := args.liveLen) (init := args.scalar) (s := s) (c := 3) (S := ∅)
      (Q := fun r t => r = es.result ∧ t = s)
      (fun k acc t => t = s ∧
        acc * ((es.live.drop k).map fun f => f.entries.getD 0 0).prod = es.result)
      ⟨rfl, by rw [List.drop_zero, hsc]; rfl⟩
      (fun k hk acc t ⟨ht, hres⟩ _ => by
        subst ht
        have hkl : k < es.live.length := by omega
        refine (finalProdBody_framed (hf := hlive.getElem hkl)).mono le_rfl
          fun _ _ ⟨hr, ht⟩ => ⟨ht, ?_⟩
        rw [List.drop_eq_getElem_cons hkl, List.map_cons, List.prod_cons] at hres
        rw [hr, Nat.mul_assoc, hres])
      fun _ t ⟨ht, hres⟩ _ => by
        rw [List.drop_eq_nil_of_le (by omega), List.map_nil, List.prod_nil, Nat.mul_one] at hres
        exact ⟨hres, ht⟩
  exact ⟨hv, hst, hres, hc⟩

theorem finalResultProd_realizes :
    Realizes .exact finalResultProd WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        ∃ live B,
          Fits w 4 ∧
          live.length = args.liveLen ∧
          HoldsFactorList args.livePtr live s ∧
          args.scalar * (live.map capFactor).prod ≤ B ∧
          Fits w B)
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg (body := finalProdBody)
    (bodySafe := fun w x s =>
      let cur := x.1.1 + 4 * x.1.2
      Fits w 4 ∧ Fits w (cur + 3) ∧
        Fits w (x.2 * (if s.mem (cur + 3) = 0 then 0 else s.mem (s.mem (cur + 2)))))
    (by
      unfold finalProdBody
      realize
      all_goals fits [h.1, h.2.1, h.2.2])
    fun _ _ => (memoryCost_bind' ..).symm ▸ Nat.le_add_right 1 _
  unfold finalResultProd
  realize [hloop]
  obtain ⟨live₀, B, h4, hlen₀, hlive₀, hcap₀, hB⟩ := h
  refine forRangeFoldSafe_of_inv
    (fun k acc t => t = s ∧ acc * ((live₀.drop k).map capFactor).prod ≤ B)
    ⟨rfl, by simpa using hcap₀⟩
    fun k hk acc t ⟨ht_eq, hcap_t⟩ => ?_
  subst ht_eq
  have hkl : k < live₀.length := by omega
  have hf := hlive₀.getElem hkl
  rw [List.drop_eq_getElem_cons hkl, List.map_cons, List.prod_cons] at hcap_t
  have hcap' := mul_getD_zero_le hcap_t
  have h1 : 1 ≤ ((live₀.drop (k + 1)).map capFactor).prod :=
    List.one_le_prod_of_one_le fun _ hx =>
      (List.mem_map.mp hx).elim fun _ h => h.2 ▸ one_le_capFactor _
  obtain ⟨-, -, -, hres, hst⟩ :=
    framedTriple_iff_realization.mp (finalProdBody_framed (w := w) (acc := acc) hf)
  have hd := hf.1
  dsimp only
  rw [hst, hres, holdsFactor_entry0 hf]
  exact ⟨⟨h4, by fits, hB.of_le ((Nat.le_mul_of_pos_right _ h1).trans hcap')⟩, rfl, hcap'⟩

end Cslib.Algorithms.WordRAM.VariableElimination
