/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.DNFSwitching
public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.GenAndL1
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-stage switching for generalized `AC⁰(ZMod p)` circuits over `(ZMod p)^n`

This module defines acyclic unbounded fan-in `AC⁰(ZMod p)` circuits `FpCircuit p n` over arbitrary
cyclic alphabets `ZMod p` (prime or composite; zero internal `MOD_p` gates) with unary literals
`xᵢ ∈ S`, `NOT`, unbounded `AND`, and unbounded `OR` gates, extracts width-`d` generalized DNFs from
depth-`d` `p`-ary decision trees (`FpTree.toDNF`), proves the multi-stage switching theorem
`fpCircuit_card_not_shallow_le` via the `p`-ary Razborov encoding in `DNFSwitching` [Hastad1986],
and deduces both the exponential lower bound `2^s ≤ C.size` for computing generalized parity
`∑ xᵢ = 0` over `ZMod p` (`fpCircuit_genParityZero_size_ge`; cf. [Wang2026]) and the
Linial–Mansour–Nisan `L₂` Fourier tail bound `W^{≥k}[C] ≤ 2 * C.size / 2^s`
(`fpCircuit_fpFourierTail_le`, [LinialMansourNisan1993]).

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTree.toDNF`: extracts an equivalent width-`d`
  generalized DNF from a `p`-ary decision tree of depth `d`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpGate`: unary literal, `NOT`, unbounded `AND`/`OR`
  gate referencing strictly earlier gates.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpCircuit`: acyclic unbounded fan-in `𝔽_p` circuit.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.ShallowFp.mono`: restriction monotonicity of
  `p`-ary decision tree shallowness.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_card_not_shallow_le`: multi-stage random
  restriction switching bound for `FpCircuit p n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_genParityZero_size_ge`: exponential
  circuit-size lower bound `2^s ≤ C.size` for generalized parity `∑ xᵢ = 0` over `𝔽_p`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_fpFourierTail_le`: Linial–Mansour–Nisan
  `L₂` Fourier tail bound `W^{≥k}[C] ≤ 2 * C.size / 2^s` for `FpCircuit p n`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [Y. Wang, *A Fourier-Analytic Switching Lemma over `𝔽_p` and the `AC⁰` Lower Bound for
  Generalized Parity*][Wang2026]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset Cslib.Fourier

variable {p n : ℕ}

/-! ### Decision-tree transformations and DNF extraction -/

/-- Apply `g` to every leaf of a `p`-ary decision tree. -/
@[expose] def FpTree.mapLeaf (g : ℂ → ℂ) : FpTree p n → FpTree p n
  | .leaf v => .leaf (g v)
  | .branch i c => .branch i fun a => (c a).mapLeaf g

/-- Restrict a `p`-ary decision tree by `ρ : FpRestrict p n`. -/
@[expose] def FpTree.restrict (ρ : FpRestrict p n) : FpTree p n → FpTree p n
  | .leaf v => .leaf v
  | .branch i c =>
    match ρ i with
    | some a => (c a).restrict ρ
    | none => .branch i fun a => (c a).restrict ρ

theorem FpTree.eval_mapLeaf (g : ℂ → ℂ) (t : FpTree p n) (x : Fin n → ZMod p) :
    (t.mapLeaf g).eval x = g (t.eval x) := by
  induction t with
  | leaf v => rfl
  | branch i c ih => exact ih (x i)

theorem FpTree.depth_mapLeaf [NeZero p] (g : ℂ → ℂ) (t : FpTree p n) :
    (t.mapLeaf g).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch i c ih => simp [FpTree.mapLeaf, FpTree.depth, ih]

theorem FpTree.eval_restrict (ρ : FpRestrict p n) (t : FpTree p n) (x : Fin n → ZMod p) :
    (t.restrict ρ).eval x = t.eval (fill ρ x) := by
  induction t with
  | leaf _ => rfl
  | branch i c ih =>
    cases hρ : ρ i <;> simp [FpTree.restrict, FpTree.eval, fill, hρ, ih]

theorem FpTree.depth_restrict_le [NeZero p] (ρ : FpRestrict p n) (t : FpTree p n) :
    (t.restrict ρ).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [FpTree.restrict, FpTree.depth]
  | branch i c ih =>
    simp only [FpTree.restrict, FpTree.depth]
    cases ρ i with
    | none => exact Nat.add_le_add_left (Finset.sup_mono_fun fun a _ => ih a) 1
    | some a =>
      exact (ih a).trans ((le_sup (f := fun b => (c b).depth) (mem_univ a)).trans
        (Nat.le_add_left _ _))

/-- Shallowness is monotone under extending a restriction. -/
theorem ShallowFp.mono [NeZero p] {s : ℕ} {ρ θ : FpRestrict p n} {f : (Fin n → ZMod p) → Bool}
    (hExt : Extends θ ρ) (hsh : ShallowFp s ρ f) : ShallowFp s θ f := by
  rcases hsh with ⟨t, ht, hd⟩
  refine ⟨t.restrict θ, fun x => ?_, (t.depth_restrict_le θ).trans_lt hd⟩
  rw [t.eval_restrict, ht, hExt.fill_eq]

/-- Shallowness is closed under Boolean negation. -/
theorem ShallowFp.not [NeZero p] {s : ℕ} {ρ : FpRestrict p n} {f : (Fin n → ZMod p) → Bool}
    (hsh : ShallowFp s ρ f) : ShallowFp s ρ (fun x => !f x) := by
  rcases hsh with ⟨t, ht, hd⟩
  refine ⟨t.mapLeaf (fun v => 1 - v), fun x => ?_, by rw [t.depth_mapLeaf]; exact hd⟩
  rw [t.eval_mapLeaf, ht]
  cases hf : f (fill ρ x) <;> simp [hf]

private def FpTree.NoQuery (i : Fin n) : FpTree p n → Prop
  | .leaf _ => True
  | .branch j c => j ≠ i ∧ ∀ a, (c a).NoQuery i

private lemma FpTree.noQuery_subst (i : Fin n) (a : ZMod p) (t : FpTree p n) :
    (t.subst i a).NoQuery i := by
  induction t with
  | leaf _ => trivial
  | branch j c ih =>
    by_cases hji : j = i <;> simp [FpTree.subst, hji, FpTree.NoQuery, ih]

private lemma FpTree.noQuery_subst_of_noQuery {i j : Fin n} (a : ZMod p) {t : FpTree p n}
    (h : t.NoQuery i) : (t.subst j a).NoQuery i := by
  induction t with
  | leaf _ => trivial
  | branch k c ih =>
    by_cases hkj : k = j <;>
      simp [FpTree.subst, hkj, FpTree.NoQuery, h.1, fun b => ih b (h.2 b)]

/-- Extract a width-`t.depth` generalized DNF whose evaluation equals `t.eval x = target`. -/
@[expose] noncomputable def FpTree.toDNF [NeZero p] (target : ℂ) : FpTree p n → FpDNF p n
  | .leaf v => if v = target then [[]] else []
  | .branch i c =>
    (univ : Finset (ZMod p)).toList.flatMap fun a =>
      (((c a).subst i a).toDNF target).map fun term => (i, {a}) :: term
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

private lemma FpTree.toDNF_notMem_of_noQuery [NeZero p] (target : ℂ) (i : Fin n) :
    ∀ (t : FpTree p n), t.NoQuery i → ∀ term ∈ t.toDNF target, i ∉ term.map Prod.fst
  | .leaf v, _, term, hterm => by
    simp only [FpTree.toDNF] at hterm
    split_ifs at hterm <;> simp_all
  | .branch j c, hnq, term, hterm => by
    simp only [FpTree.toDNF, List.mem_flatMap, List.mem_map] at hterm
    rcases hterm with ⟨a, _, term', hterm', rfl⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨Ne.symm hnq.1,
      toDNF_notMem_of_noQuery target i _ (noQuery_subst_of_noQuery a (hnq.2 a)) term' hterm'⟩
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch j c a

theorem FpTree.toDNF_wellFormed [NeZero p] (target : ℂ) :
    ∀ (t : FpTree p n), (t.toDNF target).WellFormed t.depth
  | .leaf v => fun term hterm => by
    simp only [FpTree.toDNF] at hterm
    split_ifs at hterm
    · rcases List.mem_singleton.1 hterm with rfl
      exact ⟨Nat.zero_le _, List.nodup_nil, fun _ h => nomatch h⟩
    · cases hterm
  | .branch i c => fun term hterm => by
    simp only [FpTree.toDNF, List.mem_flatMap, List.mem_map] at hterm
    rcases hterm with ⟨a, _, term', hterm', rfl⟩
    have hwf := toDNF_wellFormed target ((c a).subst i a) term' hterm'
    have hni := toDNF_notMem_of_noQuery target i _ (noQuery_subst i a (c a)) term' hterm'
    have hda : ((c a).subst i a).depth + 1 ≤ (FpTree.branch i c).depth := by
      have := (FpTree.depth_subst_le (c a) i a).trans
        (le_sup (f := fun b => (c b).depth) (mem_univ a))
      simp only [FpTree.depth]
      omega
    refine ⟨by simp only [List.length_cons]; have := hwf.1; omega,
      by simp only [List.map_cons, List.nodup_cons]; exact ⟨hni, hwf.2.1⟩, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl'
    · exact singleton_nonempty a
    · exact hwf.2.2 l hl'
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

theorem FpTree.toDNF_eval [NeZero p] (target : ℂ) :
    ∀ (t : FpTree p n) (x : Fin n → ZMod p),
      (t.toDNF target).eval x = true ↔ t.eval x = target
  | .leaf v, x => by
    by_cases hv : v = target <;> simp [FpTree.toDNF, hv, FpDNF.eval, FpTerm.eval, FpTree.eval]
  | .branch i c, x => by
    have hiff : ((FpTree.branch i c).toDNF target).eval x = true ↔
        (((c (x i)).subst i (x i)).toDNF target).eval x = true := by
      simp only [FpTree.toDNF, FpDNF.eval, List.any_eq_true, List.mem_flatMap, List.mem_map,
        Finset.mem_toList, mem_univ, true_and]
      refine ⟨?_, fun ⟨term', ht, hrest⟩ => ⟨(i, {x i}) :: term', ⟨x i, term', ht, rfl⟩, by
        simpa [FpTerm.eval] using hrest⟩⟩
      rintro ⟨_, ⟨a, term', ht, rfl⟩, hev⟩
      simp only [FpTerm.eval, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
        mem_singleton] at hev
      exact ⟨term', hev.1 ▸ ht, hev.2⟩
    rw [hiff, toDNF_eval target ((c (x i)).subst i (x i)) x, FpTree.eval_subst,
      Function.update_eq_self, FpTree.eval]
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c (x i)

/-! ### Acyclic unbounded fan-in circuits over `𝔽_p` -/

/-- A gate in an acyclic unbounded fan-in circuit over `𝔽_p`, referencing strictly earlier gates. -/
inductive FpGate (p n : ℕ) (k : ℕ) where
  | lit (i : Fin n) (S : Finset (ZMod p))
  | not (src : Fin k)
  | and (srcs : List (Fin k))
  | or (srcs : List (Fin k))

/-- An acyclic unbounded fan-in circuit over `(ZMod p)^n` with `size` gates and output `out`. -/
structure FpCircuit (p n : ℕ) where
  /-- Number of gates in the circuit. -/
  size : ℕ
  /-- Gate specification for each gate index `k < size`, referencing strictly earlier gates. -/
  gate : ∀ k : Fin size, FpGate p n k.val
  /-- Index of the output gate. -/
  out : Fin size

/-- Evaluate gate `k` of `C : FpCircuit p n` on input `x`. -/
@[expose] def FpCircuit.evalGate (C : FpCircuit p n) (x : Fin n → ZMod p) (k : Fin C.size) : Bool :=
  match C.gate k with
  | .lit i S => decide (x i ∈ S)
  | .not src => !C.evalGate x ⟨src.val, src.isLt.trans k.isLt⟩
  | .and srcs => srcs.attach.all fun s => C.evalGate x ⟨s.val.val, s.val.isLt.trans k.isLt⟩
  | .or srcs => srcs.attach.any fun s => C.evalGate x ⟨s.val.val, s.val.isLt.trans k.isLt⟩
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Depth of gate `k` in `C : FpCircuit p n` (literals have depth `0`). -/
@[expose] def FpCircuit.gateDepth (C : FpCircuit p n) (k : Fin C.size) : ℕ :=
  match C.gate k with
  | .lit _ _ => 0
  | .not src => 1 + C.gateDepth ⟨src.val, src.isLt.trans k.isLt⟩
  | .and srcs =>
    1 + (srcs.attach.map fun s => C.gateDepth ⟨s.val.val, s.val.isLt.trans k.isLt⟩).foldr max 0
  | .or srcs =>
    1 + (srcs.attach.map fun s => C.gateDepth ⟨s.val.val, s.val.isLt.trans k.isLt⟩).foldr max 0
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Evaluate the output gate of `C : FpCircuit p n` on `x`. -/
@[expose] def FpCircuit.eval (C : FpCircuit p n) (x : Fin n → ZMod p) : Bool :=
  C.evalGate x C.out

/-- Output depth of `C : FpCircuit p n`. -/
@[expose] def FpCircuit.depth (C : FpCircuit p n) : ℕ :=
  C.gateDepth C.out

/-- Every element of a list of natural numbers is bounded by `L.foldr max 0`. -/
private theorem le_foldr_max {L : List ℕ} {a : ℕ} (ha : a ∈ L) : a ≤ L.foldr max 0 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact (ih hxs).trans (Nat.le_max_right _ _)

private lemma shallowFp_lit [NeZero p] {s : ℕ} (hs : 2 ≤ s) (ρ : FpRestrict p n)
    (i : Fin n) (S : Finset (ZMod p)) :
    ShallowFp s ρ (fun x => decide (x i ∈ S)) :=
  ⟨(FpTree.branch i fun a => .leaf (if a ∈ S then 1 else 0)).restrict ρ,
    fun x => by simp [FpTree.eval_restrict, FpTree.eval],
    (FpTree.depth_restrict_le ρ _).trans_lt (by
      have h0 : (univ.sup fun _ : ZMod p => (0 : ℕ)) = 0 := by simp
      simp only [FpTree.depth, h0]
      omega)⟩

private lemma shallowFp_congr [NeZero p] {s : ℕ} {ρ : FpRestrict p n}
    {f g : (Fin n → ZMod p) → Bool} (hfg : ∀ x, f (fill ρ x) = g (fill ρ x)) :
    ShallowFp s ρ f ↔ ShallowFp s ρ g := by
  constructor <;> rintro ⟨t, ht, hd⟩ <;> exact ⟨t, fun x => by rw [ht, hfg x], hd⟩

private lemma exists_fpDNF_of_shallow_list [NeZero p] {s : ℕ} (C : FpCircuit p n)
    {k : Fin C.size} (srcs : List (Fin k.val)) {ρ₁ : FpRestrict p n} (want : Bool)
    (hsh : ∀ src ∈ srcs, ShallowFp s ρ₁ (fun x => C.evalGate x ⟨src.val, src.isLt.trans k.isLt⟩)) :
    ∃ F : FpDNF p n, F.WellFormed s ∧
      ∀ ρ₂, Extends ρ₂ ρ₁ → ∀ x, F.eval (fill ρ₂ x) = true ↔
        ∃ src ∈ srcs, C.evalGate (fill ρ₂ x) ⟨src.val, src.isLt.trans k.isLt⟩ = want := by
  classical
  let target : ℂ := if want then 1 else 0
  let F : FpDNF p n := srcs.attach.flatMap fun s => (hsh s.val s.property).choose.toDNF target
  refine ⟨F, fun term hterm => ?_, fun ρ₂ hExt x => ?_⟩
  · rcases List.mem_flatMap.1 hterm with ⟨⟨src, hsrc⟩, _, ht⟩
    have hwf := FpTree.toDNF_wellFormed target _ term ht
    exact ⟨hwf.1.trans (hsh src hsrc).choose_spec.2.le, hwf.2.1, hwf.2.2⟩
  · simp only [F, FpDNF.eval, List.any_eq_true, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨term, ⟨src, hsrc, ht⟩, hev⟩
      have hdnf : ((hsh src hsrc).choose.toDNF target).eval (fill ρ₂ x) = true :=
        List.any_eq_true.2 ⟨term, ht, hev⟩
      rw [FpTree.toDNF_eval, (hsh src hsrc).choose_spec.1, hExt.fill_eq] at hdnf
      refine ⟨src, hsrc, ?_⟩
      cases hb : C.evalGate (fill ρ₂ x) ⟨src.val, src.isLt.trans k.isLt⟩ <;> cases want <;>
        simp [hb, target] at hdnf ⊢
    · rintro ⟨src, hsrc, hev⟩
      have hdnf : ((hsh src hsrc).choose.toDNF target).eval (fill ρ₂ x) = true := by
        simp [FpTree.toDNF_eval, (hsh src hsrc).choose_spec.1, hExt.fill_eq, hev, target]
      rcases List.any_eq_true.1 hdnf with ⟨term, ht, hterm⟩
      exact ⟨term, ⟨src, hsrc, ht⟩, hterm⟩

private lemma gate_card_not_shallow_of_dnf [NeZero p] {s j ℓ₂ : ℕ} (C : FpCircuit p n)
    {k : Fin C.size} (hdk : C.gateDepth k = j + 1) {ρ₁ : FpRestrict p n}
    (hℓ : (4 * p ^ 2 * s + 1) * ℓ₂ ≤ #(freeCoords ρ₁))
    (hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j → ShallowFp s ρ₁ (fun x => C.evalGate x k'))
    {srcs : List (Fin k.val)}
    (hdepth : C.gateDepth k = 1 + (srcs.attach.map fun t =>
      C.gateDepth ⟨t.val.val, t.val.isLt.trans k.isLt⟩).foldr max 0)
    (b : Bool)
    (hiff : ∀ (F : FpDNF p n) (ρ₂ : FpRestrict p n), Extends ρ₂ ρ₁ →
      (∀ x, F.eval (fill ρ₂ x) = true ↔
        ∃ src ∈ srcs, C.evalGate (fill ρ₂ x) ⟨src.val, src.isLt.trans k.isLt⟩ = b) →
      (ShallowFp s ρ₂ (fun x => C.evalGate x k) ↔ ShallowFp s ρ₂ F.eval))
    [DecidablePred fun ρ₂ : FpRestrict p n => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)] :
    2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)) ≤
      #(withFreeExt ρ₁ ℓ₂) := by
  classical
  obtain ⟨F, hF, hFeq⟩ := exists_fpDNF_of_shallow_list C srcs b fun src hsrc =>
    hprev _ (by
      have hmem : C.gateDepth ⟨src.val, src.isLt.trans k.isLt⟩ ∈
          srcs.attach.map fun t => C.gateDepth ⟨t.val.val, t.val.isLt.trans k.isLt⟩ :=
        List.mem_map.2 ⟨⟨src, hsrc⟩, List.mem_attach _ _, rfl⟩
      linarith [le_foldr_max hmem])
  rw [filter_congr fun ρ₂ hρ₂ =>
    not_congr (hiff F ρ₂ (mem_withFreeExt_iff.1 hρ₂).1 (hFeq ρ₂ (mem_withFreeExt_iff.1 hρ₂).1))]
  exact fpDNF_card_not_shallow_le hF ρ₁ hℓ

private lemma gate_card_not_shallow_le [NeZero p] {s j ℓ₂ : ℕ} (C : FpCircuit p n)
    {k : Fin C.size} (hdk : C.gateDepth k = j + 1) {ρ₁ : FpRestrict p n}
    (hℓ : (4 * p ^ 2 * s + 1) * ℓ₂ ≤ #(freeCoords ρ₁))
    (hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j → ShallowFp s ρ₁ (fun x => C.evalGate x k'))
    [DecidablePred fun ρ₂ : FpRestrict p n => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)] :
    2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)) ≤
      #(withFreeExt ρ₁ ℓ₂) := by
  classical
  cases hgate : C.gate k with
  | lit i S =>
    have : C.gateDepth k = 0 := by unfold FpCircuit.gateDepth; simp [hgate]
    omega
  | not src =>
    have hd_src : C.gateDepth ⟨src.val, src.isLt.trans k.isLt⟩ ≤ j := by
      conv_lhs at hdk => unfold FpCircuit.gateDepth
      simp only [hgate] at hdk
      omega
    rw [filter_eq_empty_iff.2 fun ρ₂ hρ₂ hns => hns <| (shallowFp_congr fun x => by
      conv_rhs => unfold FpCircuit.evalGate
      simp [hgate]).1 ((hprev _ hd_src).mono (mem_withFreeExt_iff.1 hρ₂).1).not]
    simp
  | or srcs =>
    refine gate_card_not_shallow_of_dnf (srcs := srcs) C hdk hℓ hprev
      (by conv_lhs => unfold FpCircuit.gateDepth
          simp [hgate]) true
      (fun F ρ₂ _ hFeq => (shallowFp_congr fun x => Bool.eq_iff_iff.2 <| by
        rw [hFeq x]
        conv_rhs => unfold FpCircuit.evalGate
        simp only [hgate, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨a, h, hp⟩ => ⟨a, h, hp⟩, fun ⟨a, h, hp⟩ => ⟨a, h, hp⟩⟩).symm)
  | and srcs =>
    refine gate_card_not_shallow_of_dnf (srcs := srcs) C hdk hℓ hprev
      (by conv_lhs => unfold FpCircuit.gateDepth
          simp [hgate]) false (fun F ρ₂ _ hFeq => ?_)
    have hiff := shallowFp_congr (s := s) (ρ := ρ₂) (f := F.eval) (g := fun x => !C.evalGate x k)
      fun x => Bool.eq_iff_iff.2 <| by
        rw [hFeq x]
        conv_rhs => unfold FpCircuit.evalGate
        simp only [hgate, Bool.not_eq_true', List.all_eq_false, List.mem_attach, true_and,
          Subtype.exists, Bool.not_eq_true]
        exact ⟨fun ⟨a, h, hp⟩ => ⟨a, h, hp⟩, fun ⟨a, h, hp⟩ => ⟨a, h, hp⟩⟩
    exact ⟨fun h => hiff.2 h.not, fun h => by simpa [Bool.not_not] using (hiff.1 h).not⟩

private lemma fpCircuit_depth_zero_shallow [NeZero p] {s : ℕ} (hs : 2 ≤ s) (C : FpCircuit p n)
    (ρ : FpRestrict p n) {k : Fin C.size} (hk0 : C.gateDepth k ≤ 0) :
    ShallowFp s ρ (fun x => C.evalGate x k) := by
  cases hgate : C.gate k with
  | lit i S =>
    refine (shallowFp_congr fun x => ?_).1 (shallowFp_lit hs ρ i S)
    conv_rhs => unfold FpCircuit.evalGate
    simp [hgate]
  | not _ | and _ | or _ =>
    conv_lhs at hk0 => unfold FpCircuit.gateDepth
    simp [hgate] at hk0

private lemma card_gateDepth_le_succ (C : FpCircuit p n) (j : ℕ) :
    #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j) +
      #(univ.filter fun k : Fin C.size => C.gateDepth k = j + 1) =
      #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j + 1) := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h1 h2 => by omega)]
  congr 1
  ext k
  simp only [mem_union, mem_filter, mem_univ, true_and]
  omega

private lemma fpCircuit_stage_card_not_shallow_le [NeZero p] {s : ℕ} (hs : 2 ≤ s)
    (C : FpCircuit p n) (j : ℕ) :
    let q := 4 * p ^ 2 * s + 1
    let ℓ := n / q ^ j
    open Classical in
    2 ^ s * #((withFree p n ℓ).filter fun ρ =>
        ∃ k : Fin C.size, C.gateDepth k ≤ j ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)) ≤
      #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j) * #(withFree p n ℓ) := by
  classical
  dsimp only
  set q := 4 * p ^ 2 * s + 1
  induction j with
  | zero =>
    rw [filter_eq_empty_iff.2 fun ρ _ ⟨k, hk0, hns⟩ =>
      hns (fpCircuit_depth_zero_shallow hs C ρ hk0)]
    simp
  | succ j ih =>
    set ℓ₁ := n / q ^ j
    set ℓ₂ := n / q ^ (j + 1)
    have hdiv : ℓ₂ = ℓ₁ / q := by simp only [ℓ₁, ℓ₂, pow_succ, ← Nat.div_div_eq_div_mul]
    have hqℓ : q * ℓ₂ ≤ ℓ₁ := hdiv ▸ Nat.mul_div_le ℓ₁ q
    have hℓle : ℓ₂ ≤ ℓ₁ := hdiv ▸ Nat.div_le_self _ _
    let B₁ := (withFree p n ℓ₁).filter fun ρ =>
      ∃ k : Fin C.size, C.gateDepth k ≤ j ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)
    let P (ρ : FpRestrict p n) : Prop :=
      ∃ k : Fin C.size, C.gateDepth k ≤ j + 1 ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)
    rw [← card_gateDepth_le_succ C j]
    refine card_filter_withFree_step hℓle (Nat.div_le_self _ _) B₁ P ih fun ρ₁ hρ₁ hnotB₁ => ?_
    have hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j →
        ShallowFp s ρ₁ (fun x => C.evalGate x k') := fun k' hk' =>
      by_contra fun hns => hnotB₁ (mem_filter.2 ⟨hρ₁, k', hk', hns⟩)
    have hsub : (withFreeExt ρ₁ ℓ₂).filter P ⊆
        (univ.filter fun k : Fin C.size => C.gateDepth k = j + 1).biUnion fun k =>
          (withFreeExt ρ₁ ℓ₂).filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k) := by
      intro ρ₂ hρ₂
      rcases mem_filter.1 hρ₂ with ⟨hExt₂, k, hk, hns⟩
      have hdk : C.gateDepth k = j + 1 := (Nat.le_succ_iff.1 hk).resolve_left fun hle =>
        hns ((hprev k hle).mono (mem_withFreeExt_iff.1 hExt₂).1)
      exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ k, hdk⟩, mem_filter.2 ⟨hExt₂, hns⟩⟩
    calc 2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter P)
        ≤ ∑ k ∈ univ.filter (fun k : Fin C.size => C.gateDepth k = j + 1),
            2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter fun ρ₂ =>
              ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)) := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ #(univ.filter fun k : Fin C.size => C.gateDepth k = j + 1) * #(withFreeExt ρ₁ ℓ₂) := by
          simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ #(withFreeExt ρ₁ ℓ₂) fun k hk =>
            gate_card_not_shallow_le C (mem_filter.1 hk).2 ((mem_filter.1 hρ₁).2.symm ▸ hqℓ) hprev

/-- **Multi-stage switching theorem for generalized `AC⁰` circuits over `𝔽_p`**: for any acyclic
unbounded fan-in circuit `C : FpCircuit p n` of depth `d` and size `g`, and any `s ≥ 2`, at most a
`g / 2^s` fraction of restrictions in `withFree p n (n / (4 * p^2 * s + 1)^d)` fail to reduce
`C.eval` to a `p`-ary decision tree of depth `< s`. -/
theorem fpCircuit_card_not_shallow_le [NeZero p] {s : ℕ} (hs : 2 ≤ s) (C : FpCircuit p n)
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ C.eval] :
    let ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
    2 ^ s * #((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) ≤
      C.size * #(withFree p n ℓ) := by
  classical
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  have hsub : ((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) ⊆
      ((withFree p n ℓ).filter fun ρ =>
        ∃ k : Fin C.size, C.gateDepth k ≤ C.depth ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)) :=
    fun ρ hρ => by
      rcases mem_filter.1 hρ with ⟨hmem, hns⟩
      exact mem_filter.2 ⟨hmem, C.out, le_rfl, hns⟩
  exact ((Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    (fpCircuit_stage_card_not_shallow_le hs C C.depth)).trans
    (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin C.size)))

/-- **Fourier-analytic non-shallowness of restricted generalized parity**: for `p ≥ 2` and any
restriction `ρ` leaving at least `s` free coordinates, `genParityZero` is not `s`-shallow. -/
theorem not_shallowFp_genParityZero [NeZero p] (hp : 2 ≤ p) {s : ℕ}
    {ρ : FpRestrict p n} (hfc : s ≤ #(freeCoords ρ)) :
    ¬ ShallowFp s ρ (fun x => decide (∑ i, x i = 0)) := by
  rintro ⟨t, ht, hd⟩
  have : Fact (1 < p) := ⟨by omega⟩
  set J := freeCoords ρ
  let z : Fin n → ZMod p := fun i => (ρ i).getD 0
  let β : Fin n → ZMod p := fun i => if i ∈ J then 1 else 0
  have hsupp : freqSupp β = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [freqSupp, β, hi]
  have hzero : fourierCoeff t.eval (zmodPiChar β) = 0 :=
    fpFourierCoeff_eval_eq_zero_of_depth_lt t (by rw [hsupp]; omega)
  have hfill (x : Fin n → ZMod p) : fill ρ x = J.piecewise x z := funext fun i => by
    cases hρ : ρ i <;> simp [fill, z, J, freeCoords, hρ]
  rw [show t.eval = fun x => genParityZero p n (J.piecewise x z) from
      funext fun x => by simp [ht x, hfill x, genParityZero], fourierCoeff_piecewise] at hzero
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (by omega : 0 < #J)
  have hn1 : 1 ≤ n := i₀.pos
  have hsum : (∑ α : Fin n → ZMod p with J.piecewise α 0 = β,
      fourierCoeff (genParityZero p n) (zmodPiChar α) * zmodPiChar (Jᶜ.piecewise α 0) z) =
      (p : ℂ)⁻¹ * zmodPiChar (Jᶜ.piecewise (fun _ => 1) 0) z := by
    have hα1 : (fun _ : Fin n => (1 : ZMod p)) ∈
        univ.filter (fun α : Fin n → ZMod p => J.piecewise α 0 = β) :=
      mem_filter.2 ⟨mem_univ _, funext fun i => by by_cases hi : i ∈ J <;> simp [β, hi]⟩
    rw [sum_eq_single_of_mem (fun _ : Fin n => (1 : ZMod p)) hα1]
    · rw [fpFourierCoeff_genParityZero hn1, ite_eq_left ⟨1, rfl⟩]
    · intro α hα hne
      rw [fpFourierCoeff_genParityZero hn1]
      split_ifs with hr
      · rcases hr with ⟨r, rfl⟩
        have hr1 : r = 1 := by simpa [β, hi₀] using congrFun (mem_filter.1 hα).2 i₀
        exact absurd (hr1 ▸ rfl) hne
      · simp
  have hnorm := congrArg norm (hsum ▸ hzero)
  simp only [norm_mul, norm_inv, Complex.norm_natCast, AddChar.norm_apply, mul_one,
    norm_zero, inv_eq_zero, Nat.cast_eq_zero] at hnorm
  omega

/-- **Exponential generalized-parity lower bound for `AC⁰` over `𝔽_p`**: any acyclic unbounded
fan-in `𝔽_p` circuit `C` computing `1[∑ xᵢ = 0]` with `s ≤ n / (4 * p^2 * s + 1)^C.depth`
(`p ≥ 2`, `s ≥ 2`) has at least `2^s` gates. -/
theorem fpCircuit_genParityZero_size_ge [NeZero p] (hp : 2 ≤ p) {s : ℕ} (hs : 2 ≤ s)
    (C : FpCircuit p n) (hC : ∀ x, C.eval x = decide (∑ i, x i = 0))
    (hn : s ≤ n / (4 * p ^ 2 * s + 1) ^ C.depth) : 2 ^ s ≤ C.size := by
  classical
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  have hsw := fpCircuit_card_not_shallow_le hs C
  dsimp only at hsw
  have hall : ((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) = withFree p n ℓ :=
    filter_eq_self.2 fun ρ hρ h => not_shallowFp_genParityZero hp
      ((mem_filter.1 hρ).2.symm ▸ hn) ((shallowFp_congr fun x => hC (fill ρ x)).1 h)
  have hpos : 0 < #(withFree p n ℓ) := by
    rw [card_withFree]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (pow_pos (by omega) _)
  rw [hall] at hsw
  exact Nat.le_of_mul_le_mul_right hsw hpos

/-- Hypergeometric `1 / 2`-hitting bound on `(univ : Finset (Fin n)).powersetCard ℓ` for frequency
supports of size at least `k`. -/
private theorem powersetCard_hitting_ge_half {s k ℓ : ℕ} (hn : 1 ≤ n) (hℓn : ℓ ≤ n)
    (hk : max 8 (2 * s) * n ≤ k * ℓ) {α : Fin n → ZMod p} (hα : k ≤ #(freqSupp α)) :
    (1 / 2 : ℝ) ≤ ∑ J with s ≤ #(freqSupp α ∩ J),
      if J ∈ (univ : Finset (Fin n)).powersetCard ℓ then (n.choose ℓ : ℝ)⁻¹ else 0 := by
  have hch_pos : (0 : ℝ) < n.choose ℓ := Nat.cast_pos.2 (Nat.choose_pos hℓn)
  have hmul : max 8 (2 * s) * #(univ : Finset (Fin n)) ≤ #(freqSupp α) * ℓ := by
    rw [card_univ, Fintype.card_fin]
    exact hk.trans (Nat.mul_le_mul_right ℓ hα)
  have hlt := Cslib.two_mul_card_filter_card_inter_lt_le (s := (univ : Finset (Fin n)))
    (U := freqSupp α) (ℓ := ℓ) (subset_univ _) (by simp only [card_univ, Fintype.card_fin]; omega)
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hmul)
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hmul)
  have hsum_c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard ℓ)
    (p := fun J => #(freqSupp α ∩ J) < s)
  simp only [card_powersetCard, card_univ, Fintype.card_fin, not_lt] at hlt hsum_c
  have hEq : (∑ J with s ≤ #(freqSupp α ∩ J),
        if J ∈ (univ : Finset (Fin n)).powersetCard ℓ then (n.choose ℓ : ℝ)⁻¹ else 0) =
      (#(((univ : Finset (Fin n)).powersetCard ℓ).filter fun J => s ≤ #(freqSupp α ∩ J)) : ℝ) /
        n.choose ℓ := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    congr 3
    ext J
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  rw [hEq, div_le_div_iff₀ zero_lt_two hch_pos]
  have hge : (n.choose ℓ : ℝ) ≤ 2 * #(((univ : Finset (Fin n)).powersetCard ℓ).filter
      fun J => s ≤ #(freqSupp α ∩ J)) := by exact_mod_cast (by omega : n.choose ℓ ≤ _)
  linarith

/-- Average bad-restriction fraction of `C : FpCircuit p n` over uniform `ℓ`-subsets
`ℓ = ⌊n / (4 p² s + 1)^C.depth⌋`. -/
private theorem fpCircuit_powersetCard_sw_le [NeZero p] {s : ℕ} (hs : 2 ≤ s) (C : FpCircuit p n)
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ C.eval] :
    let ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
    ∑ J : Finset (Fin n),
      (if J ∈ (univ : Finset (Fin n)).powersetCard ℓ then (n.choose ℓ : ℝ)⁻¹ else 0) *
      (((p : ℝ) ^ n)⁻¹ * (#(univ.filter fun z : Fin n → ZMod p =>
        ¬ ShallowFp s (outside J z) C.eval) : ℝ)) ≤ (C.size : ℝ) / (2 : ℝ) ^ s := by
  dsimp only
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  have hch_pos : (0 : ℝ) < n.choose ℓ := Nat.cast_pos.2 (Nat.choose_pos hℓn)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsum_out : ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
      (#(univ.filter fun z : Fin n → ZMod p => ¬ ShallowFp s (outside J z) C.eval) : ℝ) =
      (p : ℝ) ^ ℓ * #((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) := by
    exact_mod_cast sum_card_filter_outside ℓ (fun ρ => ¬ ShallowFp s ρ C.eval)
  have hswR : (2 : ℝ) ^ s * #((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) ≤
      (C.size : ℝ) * ((n.choose ℓ : ℝ) * (p : ℝ) ^ (n - ℓ)) := by
    have h := fpCircuit_card_not_shallow_le hs C
    dsimp only at h
    rw [card_withFree] at h
    exact_mod_cast h
  have hL : (∑ J : Finset (Fin n),
      (if J ∈ (univ : Finset (Fin n)).powersetCard ℓ then (n.choose ℓ : ℝ)⁻¹ else 0) *
      (((p : ℝ) ^ n)⁻¹ * #(univ.filter fun z : Fin n → ZMod p =>
        ¬ ShallowFp s (outside J z) C.eval))) =
      (#((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) : ℝ) /
        ((n.choose ℓ : ℝ) * (p : ℝ) ^ (n - ℓ)) := by
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum,
      hsum_out]
    rw [show (p : ℝ) ^ n = (p : ℝ) ^ ℓ * (p : ℝ) ^ (n - ℓ) by
      rw [← pow_add, Nat.add_sub_of_le hℓn]]
    field_simp
  rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Linial–Mansour–Nisan `L₂` Fourier tail bound over `𝔽_p`** ([LinialMansourNisan1993]):
for any acyclic unbounded fan-in circuit `C : FpCircuit p n`, letting
`ℓ = ⌊n / (4 p² s + 1)^C.depth⌋`, whenever `max 8 (2 * s) * n ≤ k * ℓ` (`n ≥ 1`), the
degree-`≥ k` `L₂` Fourier tail of `C`'s `{0, 1}`-indicator is at most `2 * C.size / 2^s`. -/
theorem fpCircuit_fpFourierTail_le [NeZero p] {s k : ℕ} (hn : 1 ≤ n)
    (C : FpCircuit p n)
    (hk : max 8 (2 * s) * n ≤ k * (n / (4 * p ^ 2 * s + 1) ^ C.depth)) :
    fourierTail (fun x => if C.eval x then (1 : ℂ) else 0) k ≤
      2 * (C.size : ℝ) / (2 : ℝ) ^ s := by
  classical
  let f : (Fin n → ZMod p) → ℂ := fun x => if C.eval x then 1 else 0
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by dsimp only [f]; split_ifs <;> simp
  by_cases hs : 2 ≤ s
  case neg =>
    have hsz : (1 : ℝ) ≤ C.size := Nat.one_le_cast.2 (Fin.pos C.out)
    have h2s : (2 : ℝ) ^ s ≤ 2 := by interval_cases s <;> norm_num
    exact (fourierTail_le_one hf1 k).trans <| (le_div_iff₀ (by positivity)).2 (by nlinarith)
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  let μ : Finset (Fin n) → ℝ := fun J =>
    if J ∈ (univ : Finset (Fin n)).powersetCard ℓ then (n.choose ℓ : ℝ)⁻¹ else 0
  have hμ : ∀ J, 0 ≤ μ J := fun J => by dsimp only [μ]; split_ifs <;> positivity
  have hpt (J : Finset (Fin n)) (z : Fin n → ZMod p) :
      fourierTail (fun x => f (J.piecewise x z)) s ≤
        if ¬ ShallowFp s (outside J z) C.eval then 1 else 0 := by
    split_ifs with hsh
    · rcases hsh with ⟨t, ht, hd⟩
      rw [show (fun x => f (J.piecewise x z)) = t.eval from
        funext fun x => by rw [ht x, fill_outside], fourierTail_eq_sum]
      exact (sum_eq_zero fun β hβ => by
        rw [fpFourierCoeff_eval_eq_zero_of_depth_lt t (hd.trans_le (mem_filter.1 hβ).2),
          norm_zero, zero_pow two_ne_zero]).le
    · exact fourierTail_le_one (fun x => hf1 _) s
  have hhalf : (1 / 2 : ℝ) * fourierTail f k ≤ (C.size : ℝ) / (2 : ℝ) ^ s :=
    calc (1 / 2 : ℝ) * fourierTail f k
        = ∑ α with k ≤ #(freqSupp α), (1 / 2 : ℝ) * ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
          rw [fourierTail_eq_sum, mul_sum]
      _ ≤ ∑ α with k ≤ #(freqSupp α), (∑ J with s ≤ #(freqSupp α ∩ J), μ J) *
            ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 :=
          sum_le_sum fun α hα => mul_le_mul_of_nonneg_right
            (powersetCard_hitting_ge_half hn (Nat.div_le_self _ _) hk (mem_filter.1 hα).2)
            (sq_nonneg _)
      _ ≤ ∑ α, (∑ J with s ≤ #(freqSupp α ∩ J), μ J) * ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            mul_nonneg (sum_nonneg fun J _ => hμ J) (sq_nonneg _)
      _ = ∑ J, μ J * ∑ α with s ≤ #(freqSupp α ∩ J), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
          simp_rw [sum_filter, sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          simp_rw [mul_sum, mul_ite, mul_zero]
      _ = ∑ J, μ J * (((p : ℝ) ^ n)⁻¹ * ∑ z, fourierTail (fun x => f (J.piecewise x z)) s) :=
          sum_congr rfl fun J _ => by rw [avg_fpFourierTail_restrictFp]
      _ ≤ ∑ J, μ J * (((p : ℝ) ^ n)⁻¹ * #(univ.filter fun z : Fin n → ZMod p =>
            ¬ ShallowFp s (outside J z) C.eval)) :=
          sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((sum_le_sum fun z _ => hpt J z).trans_eq (by rw [sum_boole])) (by positivity)) (hμ J)
      _ ≤ (C.size : ℝ) / (2 : ℝ) ^ s := fpCircuit_powersetCard_sw_le hs C
  dsimp only [f] at hhalf
  linarith [mul_div_assoc (2 : ℝ) (C.size : ℝ) ((2 : ℝ) ^ s)]

end Cslib.Circuits.Boolean.FpFourierSwitching

