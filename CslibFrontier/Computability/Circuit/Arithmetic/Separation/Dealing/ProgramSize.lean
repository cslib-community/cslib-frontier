/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Dealing.Cut
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Dealing.StepSize
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.AccSize
import CslibFrontier.Tactic.CircuitBound

/-!
# The size of the dealing program

The dealing program of [AnthropicVPVNP2026] (`Codes.dealProgram`) has size at most
`(dealBaseSize + 3000) * (X * Lc) ^ 4` (`size_dealProgram_le`), where `dealBaseSize` is the size
of the dealing formula with empty letters, names, binary numbers, steps and templates, `X` bounds
the numbers of the dealing program and `Lc` the lengths of its codes (`Codes.SizeBounds`). The
formula has size linear in the sizes of its letters, names, steps and templates; its steps have
size `O(X ^ 4 * Lc)` in all (`size_listT_dealSteps_le`), and its templates `O(X ^ 3 * Lc)` each.

## Main definitions

* `dealBaseSize`: the size of the dealing formula with empty letters, names, binary numbers, steps
  and templates.

## Main results

* `size_dealProgram_le`: the size of the dealing program.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the program `G` in the proof
of Theorem J.3 (p. 53: some program of size at most `v^a₀` cuts). Ported from the source module
`Nc.Dl.SizeDeal` (the templates and the program).
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Dealing

open Function Finset Interpreter Interpreter.Tree Cut GroupProgram

/-- The size of the dealing formula whose letters are the empty tree and whose names, binary
numbers, steps and templates are empty. -/
def dealBaseSize : ℕ := (dealFormula .nil .nil [] [] [] [] [] []).code.size

/-- **The size of the dealing formula**: at most `dealBaseSize`, plus `4` times the size of the
bits `nub`, the size of the bits `nl`, twice the sizes of the letters, and the sizes of the lists
of the names, the steps and the templates. -/
private theorem size_dealFormula_le (t0 t1 : Tree) (names : List (List Bool))
    (nl nub : List Bool) (sts sts' : List DStep) (ts : List Tm) :
    (dealFormula t0 t1 names nl nub sts sts' ts).code.size ≤
      dealBaseSize + 4 * (ofBits nub).size + (ofBits nl).size + 2 * t0.size + 2 * t1.size +
        (listT (names.map ofBits)).size + (listT (sts.map DStep.tree)).size +
          (listT (sts'.map DStep.tree)).size + (listT (ts.map Tm.tree)).size := by
  simp only [dealBaseSize, dealFormula, dstepsF, dstepF, bitsF, partsF, wordF, wordB, tmsF, foldF,
    foldB, mapF, mapB, lett, app, Fm.code, Tree.size, List.map_nil, listT, ofBits]
  omega

@[circuit_bound] private theorem size_listTm_le {ts : List Tm} {s : ℕ}
    (h : ∀ t ∈ ts, t.tree.size ≤ s) : (listTm ts).tree.size ≤ ts.length * (s + 7) + 3 := by
  induction ts with
  | nil => simp [listTm, Tm.tree, Tree.size, num]
  | cons t ts ih =>
    have := h t List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [listTm, Tm.tree, Tree.size, List.length_cons, num]
    rw [Nat.succ_mul]
    omega

@[circuit_bound] private theorem size_listTm_map_le {α : Type*} {l : List α} {f : α → Tm} {s : ℕ}
    (h : ∀ a ∈ l, (f a).tree.size ≤ s) :
    (listTm (l.map f)).tree.size ≤ l.length * (s + 7) + 3 := by
  simpa using size_listTm_le (ts := l.map f) (by simpa using h)

@[circuit_bound] private theorem size_catTm_map_le {α : Type*} {l : List α} {f : α → Tm} {s : ℕ}
    (h : ∀ a ∈ l, (f a).tree.size ≤ s) :
    (catTm (l.map f)).tree.size ≤ l.length * (s + 11) + 3 := by
  induction l with
  | nil => simp [catTm, Tm.tree, Tree.size, num]
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, catTm, Tm.tree, Tree.size, List.length_cons, num]
    rw [Nat.succ_mul]
    omega

private theorem size_catTm_map_mul_le {α : Type*} {l : List α} {f : α → Tm} {c n b : ℕ}
    (hl : l.length ≤ n) (hb : 1 ≤ b) (h : ∀ a ∈ l, (f a).tree.size ≤ c * b) :
    (catTm (l.map f)).tree.size ≤ (c + 11) * (n * b) + 3 := by
  refine (size_catTm_map_le h).trans (Nat.add_le_add_right ?_ 3)
  have h1 : l.length * (c * b + 11) ≤ n * ((c + 11) * b) :=
    Nat.mul_le_mul hl (by rw [Nat.add_mul]; have := Nat.le_mul_of_pos_right 11 hb; omega)
  rwa [← mul_assoc, mul_comm n (c + 11), mul_assoc] at h1

@[circuit_bound] private theorem size_catTm_append (a b : List Tm) :
    (catTm (a ++ b)).tree.size ≤ (catTm a).tree.size + (catTm b).tree.size := by
  induction a with
  | nil => simp [catTm, Tm.tree, Tree.size, num]
  | cons t a ih => simp only [List.cons_append, catTm, Tm.tree, Tree.size, num]; omega

variable {F : Type} [CommSemiring F] {K A' E U0 U1 D nI pS mm : ℕ}
  {M : Moves F (K + K + A') E} {S Q : Type} [Fintype S] [Fintype Q] {C : Codes S M U0 U1 D pS}
  {qn : Q → ℕ} {tg : M.Role → ℕ} {X Lc : ℕ} {P : Plan M U0 U1}
  {grp : PlanInput M U0 U1 → Fin (K + K + A') → Fin mm} (tab : SlpTab P grp D nI pS)
  {hD : 1 < D} (H : C.SizeBounds qn tg X Lc)
include H

private theorem size_basesTm (p : Fin (K + K)) : (C.basesTm p).tree.size ≤ 140 * (X * Lc) := by
  have := H.name; have := H.tapes; have := H.parties; have := H.one_le_Lc; have := H.le_mul_X Lc
  have : X ≤ X * Lc := Nat.le_mul_of_pos_right X H.one_le_Lc
  induction p using Fin.addCases <;>
    circuit_bound [Codes.basesTm, Codes.baseTm, Codes.bodyTm, Codes.valueTm, Fin.addCases_left,
      Fin.addCases_right, Tm.tree, Tree.size, num, tapes, Finset.length_toList, Finset.card_univ,
      List.length_ofFn]

private theorem size_slotTm (z : M.Slot) (a : Fin (K + K + A')) :
    (C.slotTm tab hD z a).tree.size ≤ 47 * (X * Lc) := by
  have := H.name; have := H.digit; have := H.key; have := H.units
  have := H.one_le_Lc; have := H.le_mul_X Lc
  have : X ≤ X * Lc := Nat.le_mul_of_pos_right X H.one_le_Lc
  circuit_bound [Codes.slotTm, ifTm, Codes.digitTree, UnitId.list, Tm.tree, listT, Tree.size, num,
    List.length_reverse, Finset.length_toList, Finset.card_univ]

private theorem size_roleTm (r : M.Role) : (C.roleTm tab tg hD r).tree.size ≤
    120 * (X * (X * Lc)) := by
  have := H.name; have := H.slotsAt r; have := H.channelsAt r; have := H.roleNum r
  have := H.one_le_Lc; have := H.le_mul_X Lc; have := H.le_mul_X (X * Lc)
  have : X ≤ X * Lc := Nat.le_mul_of_pos_right X H.one_le_Lc
  have := size_slotTm (hD := hD) tab H
  circuit_bound [Codes.roleTm, Codes.valueTm, Tm.tree, Tree.size, num, Finset.length_toList,
    Finset.card_univ]

private theorem size_endTm (hmm : mm ≤ D) (g : Fin mm) (u : UnitId (K + K) U0 M.Channel U1) :
    (C.endTm tab hD hmm g u).tree.size ≤ 300 * Lc := by
  have := H.name; have := H.key; have := H.digit; have := H.one_le_Lc
  simp only [Codes.endTm, ifTm, Codes.fixedTm, Codes.valueTm, Codes.digitTree, listTm, Tm.tree,
    Tree.size, Instruction.enc, listT, num]
  circuit_bound

private theorem size_pieceTm {bT bub : List Bool} (hbT : bT.length ≤ Lc) (hbub : bub.length ≤ Lc)
    (hmm : mm ≤ D) {gp : Tree} (hgp : gp.size ≤ X) (g : Fin mm) :
    (C.pieceTm tab tg bT bub hD hmm gp g).tree.size ≤ 700 * (X * (X * (X * Lc))) := by
  have h1 := H.le_mul_X Lc; have h2 := H.le_mul_X (X * Lc); have h3 := H.le_mul_X (X * (X * Lc))
  have hX : X ≤ X * Lc := Nat.le_mul_of_pos_right X H.one_le_Lc
  have hb1 : 1 ≤ X * Lc := H.one_le_Lc.trans h1
  have hb2 : 1 ≤ X * (X * Lc) := hb1.trans h2
  have hL1 := size_catTm_map_mul_le (l := List.finRange (K + K)) (c := 164) (n := X) (b := X * Lc)
    (by simpa using H.parties) hb1
    (f := fun p => ifTm (C.name (.gate (tab.groupGate (Fin.castAdd A' p))))
      (C.digitTree (Fin.castLE hmm g)) (C.basesTm p))
    fun p _ => by
      have := H.size_ofBits_le (H.name (.gate (tab.groupGate (Fin.castAdd A' p))))
      have := H.size_ofBits_le (H.digit (Fin.castLE hmm g))
      have := size_basesTm H p
      simp only [ifTm, Codes.digitTree, Tm.tree, Tree.size, num]
      omega
  have hL2 := size_catTm_map_mul_le (l := allRoles M) (c := 156) (n := X) (b := X * (X * Lc))
    ((List.Nodup.length_le_card ((pairwise_allRoles M).imp And.left)).trans H.roles) hb2
    (f := fun r => ifTm (C.name (.gate (tab.groupGate (M.roleParty r))))
      (C.digitTree (Fin.castLE hmm g)) (listTm [C.roleTm tab tg hD r]))
    fun r _ => by
      have := H.size_ofBits_le (H.name (.gate (tab.groupGate (M.roleParty r))))
      have := H.size_ofBits_le (H.digit (Fin.castLE hmm g))
      have := size_roleTm (hD := hD) tab H r
      simp only [ifTm, Codes.digitTree, listTm, Tm.tree, Tree.size, num]
      omega
  have hL3 := size_catTm_map_mul_le (l := UnitId.list (K + K) U0 M.Channel U1) (c := 300)
    (n := X) (b := Lc)
    (by simp only [UnitId.list, Finset.length_toList, Finset.card_univ]; exact H.units) H.one_le_Lc
    (f := C.endTm tab hD hmm g) fun u _ => size_endTm (hD := hD) tab H hmm g u
  have hcat := (size_catTm_append _ _).trans (Nat.add_le_add
    ((size_catTm_append _ _).trans (Nat.add_le_add hL1 hL2)) hL3)
  have hbT' := H.size_ofBits_le hbT
  have hbub' := H.size_ofBits_le hbub
  simp only [Codes.pieceTm, Codes.scriptTm, Tm.tree, Tree.size, num]
  omega

variable {Γ : Type} {c : ℕ}

/-- **The size of the dealing program.** If `X` and `Lc` bound the numbers and the lengths of the
codes of the dealing program (`Codes.SizeBounds`), `X` also bounds the number `mm` of groups, the
length `c` of the codes of the letters and the size of the code `gp` of GROUP, and `Lc` the
lengths of the binary numbers `nl`, `nub`, `bT` and `bub`, then the dealing program has size at
most `(dealBaseSize + 3000) * (X * Lc) ^ 4`. -/
theorem size_dealProgram_le (hmX : mm ≤ X) (hc : c ≤ X) {nl nub bT bub : List Bool}
    (hnl : nl.length ≤ Lc) (hnub : nub.length ≤ Lc) (hbT : bT.length ≤ Lc)
    (hbub : bub.length ≤ Lc) (hmm : mm ≤ D) {gp : Tree} (hgp : gp.size ≤ X)
    (cb : Option Γ → Fin c → Bool) (bt : Bool → Γ) (i e : Q) (hU0 : U0 < D) (hU1 : U1 ≤ D) :
    (C.dealProgram tab qn tg bT bub nl nub hD hmm gp cb bt i e hU0 hU1).code.size ≤
      (dealBaseSize + 3000) * (X * Lc) ^ 4 := by
  have hX := H.one_le_X
  have hLc := H.one_le_Lc
  have h1 := H.le_mul_X Lc
  have h2 := H.le_mul_X (X * Lc)
  have h3 := H.le_mul_X (X * (X * Lc))
  have h4 := H.le_mul_X (X * (X * (X * Lc)))
  have hXL : X ≤ X * Lc := Nat.le_mul_of_pos_right X hLc
  have hlet : ∀ d, (ofBits (letterCode cb (bt d))).size ≤ 4 * X + 1 := fun d =>
    (Tree.size_ofBits _).trans (by
      simp only [letterCode, List.length_ofFn]
      omega)
  have hbt0 := hlet false
  have hbt1 := hlet true
  have hnl' := H.size_ofBits_le hnl
  have hnub' := H.size_ofBits_le hnub
  have hds := size_listT_dealSteps_le H tab i e hU0 hU1
  have hcs := size_listT_contentSteps_le H
  have hP : X * (X * (X * (X * Lc))) ≤ (X * Lc) ^ 4 := by
    calc X * (X * (X * (X * Lc))) = X ^ 4 * Lc := by ring
      _ ≤ X ^ 4 * Lc ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) Lc)
      _ = (X * Lc) ^ 4 := by ring
  have hnames : (listT (((List.finRange K).map fun κ => C.name (.part κ)).map ofBits)).size ≤
      7 * (X * Lc) :=
    size_listT_le_mul hX hLc (by simpa using (Nat.le_add_right K 1).trans H.blocks) fun t ht => by
      simp only [List.mem_map] at ht
      rcases ht with ⟨_, ⟨κ, _, rfl⟩, rfl⟩
      exact H.size_ofBits_le (H.name (.part κ))
  have hpieces : (listT (((List.finRange mm).map (C.pieceTm tab tg bT bub hD hmm gp)).map
      Tm.tree)).size ≤ 702 * (X * (X * (X * (X * Lc)))) :=
    size_listT_le_mul hX (hLc.trans (h1.trans (h2.trans h3))) (by simpa using hmX) fun t ht => by
      simp only [List.mem_map] at ht
      rcases ht with ⟨_, ⟨g, _, rfl⟩, rfl⟩
      exact size_pieceTm (hD := hD) tab H hbT hbub hmm hgp g
  have hdb : dealBaseSize ≤ dealBaseSize * (X * Lc) ^ 4 :=
    Nat.le_mul_of_pos_right dealBaseSize (Nat.one_le_pow _ _ (Nat.mul_le_mul hX hLc))
  have hform := size_dealFormula_le (ofBits (letterCode cb (bt false)))
    (ofBits (letterCode cb (bt true))) ((List.finRange K).map fun κ => C.name (.part κ))
    nl nub (C.dealSteps tab qn i e hU0 hU1) C.contentSteps
    ((List.finRange mm).map (C.pieceTm tab tg bT bub hD hmm gp))
  dsimp only [Codes.dealProgram]
  rw [Nat.add_mul]
  omega

end Cslib.Circuits.Arithmetic.Separation.Dealing
