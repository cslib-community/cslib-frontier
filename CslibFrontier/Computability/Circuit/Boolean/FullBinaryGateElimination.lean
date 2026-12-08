/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.GateElimination
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Gate elimination over the full binary basis `B₂`

This module formalizes Schnorr's unconditional `2n - 3` gate-elimination lower bound over the
unrestricted full binary basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) [Schnorr1974] [Savage1998] [Jukna2012], together with the
exact `n - 1` `B₂` circuit complexity of `PARITY_n` contrasting De Morgan's `3(n - 1)` bound
(`Cslib.Circuits.Boolean.three_mul_le_cost_of_computes_parity`).

All lower bounds instantiate the basis-generic `GateElimination` layer
(`GateElimination.restricted`, `GateElimination.NonRedundant`, `GateElimination.nonRedundant`,
`GateElimination.card_nonRedundant_le`, `GateElimination.nonRedundant_update_subset`,
`GateElimination.exists_first`) at `(fullInterpretation, SemiCircuit.binaryB2Cost)`—charging `1`
only for the ten genuinely two-variable `B₂` operations and `0` for constants and unary
projections/negations—and therefore immediately imply the corresponding total `Circuit.size` and
`complexity` lower bounds without rewriting circuits.

1. **Exact `PARITY_n = n - 1` separation over `B₂`:**
   - Every `B₂` circuit computing `parityOn Finset.univ` uses at least `n - 1` genuinely binary
     gates (`sub_one_le_cost_of_eval_eq_parity_b2`, `sub_one_le_size_of_eval_eq_parity_b2`).
   - Chaining `n - 1` XOR gates achieves `C.size = n - 1` for `1 ≤ n`
     (`exists_circuit_b2_parity`), pinning
     `complexity fullInterpretation (single (parity n)) = n - 1` (`complexity_parity_b2`)—a strict
     factor-of-3 separation from De Morgan circuits (`three_mul_complexity_parity_b2_le_deMorgan`).
2. **Schnorr's (1974) `2n - 3` lower bound for `ThreeDistinctPair` classes (`Q_{2,3}`):**
   - `ThreeDistinctPairOn s f` (and `ThreeDistinctPair f := ThreeDistinctPairOn Finset.univ f`)
     expresses cast-free that every distinct pair of coordinates in `s` admits at least three
     distinct residual functions.
   - At `3` free variables, `ThreeDistinctPairOn` forces at least `3` nonredundant `B₂` gates;
     at `≥ 4` free variables, the first effective nonredundant gate `k₀` reads two distinct free
     bits `(i, j)`, and `ThreeDistinctPairOn` prevents the output from factoring through the single
     bit `k₀(x_i, x_j)`, forcing a second effective nonredundant gate `k₁ ≠ k₀` reading `i` or `j`.
     Fixing that bit makes both `k₀` and `k₁` redundant.
   - This yields `2 * n - 3 ≤ C.program.cost binaryB2Cost` and `2 * n - 3 ≤ C.size` for every
     restriction-closed `ThreeDistinctPair` family
     (`two_mul_sub_three_le_cost_of_threeDistinctPair`,
     `two_mul_sub_three_le_size_of_threeDistinctPair`).
3. **Unconditional `2n - 3` lower bound and linear `4(n - 1) + 1` upper bound for `MOD₃^r`:**
   - For every weighted mod-3 indicator `modThreePred c r` with all weights `c i ≠ 0` and `3 ≤ n`,
     every `B₂` circuit computing `modThreePred c r` (or its negation) satisfies
     `2 * n - 3 ≤ C.program.cost binaryB2Cost` and `2 * n - 3 ≤ C.size`
     (`two_mul_sub_three_le_cost_modThree`, `two_mul_sub_three_le_size_modThree`,
     `two_mul_sub_three_le_complexity_modThree`), and likewise for canonical `modGate 3`.
   - An explicit 4-gate-per-bit mod-3 accumulator achieves `C.size ≤ 4 * (n - 1) + 1` for every
     `n : ℕ` (`exists_circuit_b2_modThree_le`).

## Main definitions

* `Cslib.Circuits.Boolean.setPair`: assign two coordinates of an input bit string.
* `Cslib.Circuits.Boolean.ThreeDistinctPairOn`, `Cslib.Circuits.Boolean.ThreeDistinctPair`:
  Schnorr's `Q_{2,3}` property (at least three distinct subfunctions on every pair of variables).
* `Cslib.Circuits.Boolean.modThreePred`: weighted modulo-3 indicator Boolean function.

## Main results

* `Cslib.Circuits.Boolean.sub_one_le_cost_of_eval_eq_parity_b2`,
  `Cslib.Circuits.Boolean.sub_one_le_size_of_eval_eq_parity_b2`,
  `Cslib.Circuits.Boolean.exists_circuit_b2_parity`,
  `Cslib.Circuits.Boolean.complexity_parity_b2`,
  `Cslib.Circuits.Boolean.three_mul_complexity_parity_b2_le_deMorgan`: exact `n - 1` `B₂`
  complexity of `PARITY_n` and `3x` separation against De Morgan circuits.
* `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_of_threeDistinctPair`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_of_threeDistinctPair`: Schnorr's (1974)
  unconditional `2n - 3` gate-elimination lower bound over `B₂`.
* `Cslib.Circuits.Boolean.threeDistinctPair_modThreePred`,
  `Cslib.Circuits.Boolean.modGate_three_eq_xor_modThreePred`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_complexity_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_modGate_three`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_modGate_three`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_complexity_modGate_three`,
  `Cslib.Circuits.Boolean.exists_circuit_b2_modThree_le`: `2n - 3` lower bounds (for both
  `modThreePred` and canonical `modGate 3`) and matching `4(n - 1) + 1` upper bound for `MOD₃^r`
  over `B₂`.

## References

* [C.-P. Schnorr, *Zwei lineare untere Schranken für die Komplexität Boolescher
  Funktionen*][Schnorr1974]
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function Relation BitString Cslib.Circuits
open Cslib.Circuits.Boolean.GateElimination Cslib.Circuits.Boolean.SemiCircuit

/-! ### Pair restrictions and `ThreeDistinctPair` -/

/-- Fix coordinates `i` and `j` of an input to `u.1` and `u.2` before evaluating `f`. -/
@[expose] def setPair {n : ℕ} (f : BooleanFunction n) (i j : Fin n) (u : Bool × Bool) :
    BooleanFunction n :=
  fun x => f (update (update x i u.1) j u.2)

/-- Every pair of distinct coordinates in `s` yields at least three distinct residual functions of
`f` as the pair varies over `Bool × Bool`. -/
@[expose] def ThreeDistinctPairOn {n : ℕ} (s : Finset (Fin n)) (f : BooleanFunction n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∃ p : Fin 3 → Bool × Bool,
      Pairwise fun a b => ∃ x : BitString n, setPair f i j (p a) x ≠ setPair f i j (p b) x

/-- Every pair of distinct coordinates of `f` admits at least three distinct subfunctions
(Schnorr's `Q_{2,3}` condition). -/
abbrev ThreeDistinctPair {n : ℕ} (f : BooleanFunction n) : Prop :=
  ThreeDistinctPairOn Finset.univ f

/-- Weighted modulo-3 indicator: outputs `true` iff the weighted sum of active input bits in
`ZMod 3` equals `r`. -/
@[expose] def modThreePred {n : ℕ} (c : Fin n → ZMod 3) (r : ZMod 3) : BooleanFunction n :=
  fun x => decide ((∑ i, if x i then c i else 0) = r)

namespace FullBinaryGateElimination

variable {n g : ℕ}

/-! ### `B₂`-specific gate analysis and `ThreeDistinctPairOn` helpers -/

private theorem isConst_or_eqUpToNeg_of_eq_comp {φ ψ : BooleanFunction n}
    (u : Bool → Bool) (h : ∀ x, φ x = u (ψ x)) : IsConst φ ∨ EqUpToNeg φ ψ := by
  cases h0 : u false <;> cases h1 : u true
  · exact Or.inl fun x y => by rw [h, h]; cases ψ x <;> cases ψ y <;> simp [h0, h1]
  · exact Or.inr ⟨false, fun x => by rw [h]; cases ψ x <;> simp [h0, h1]⟩
  · exact Or.inr ⟨true, fun x => by rw [h]; cases ψ x <;> simp [h0, h1]⟩
  · exact Or.inl fun x y => by rw [h, h]; cases ψ x <;> cases ψ y <;> simp [h0, h1]

private theorem exists_pair_eq_bool (h : Fin 3 → Bool) : ∃ a b : Fin 3, a ≠ b ∧ h a = h b := by
  cases h0 : h 0 <;> cases h1 : h 1 <;> cases h2 : h 2 <;>
    first
    | exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    | exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    | exact ⟨1, 2, by decide, h1.trans h2.symm⟩

private theorem threeDistinctPairOn_of_eqUpToNeg {s : Finset (Fin n)} {φ ψ : BooleanFunction n}
    (h : EqUpToNeg φ ψ) (hψ : ThreeDistinctPairOn s ψ) : ThreeDistinctPairOn s φ := by
  obtain ⟨c, hc⟩ := h
  intro i hi j hj hij
  obtain ⟨q, hq⟩ := hψ i hi j hj hij
  refine ⟨q, fun a b hab => ?_⟩
  obtain ⟨x, hx⟩ := hq hab
  exact ⟨x, fun heq => hx <| by
    simp only [setPair, hc] at heq
    have hxor := congrArg (· ^^ c) heq
    simpa only [setPair, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hxor⟩

private theorem not_dependsOn_of_threeDistinctPairOn {s : Finset (Fin n)} {φ : BooleanFunction n}
    (hφ : ThreeDistinctPairOn s φ) (hs : 2 ≤ #s) {i : Fin n} (hi : i ∈ s) :
    ¬DependsOn φ {i}ᶜ := by
  intro hdep
  obtain ⟨j, hj, hji⟩ := exists_mem_ne hs i
  obtain ⟨q, hq⟩ := hφ i hi j hj hji.symm
  obtain ⟨a, b, hab, hsnd⟩ := exists_pair_eq_bool fun t => (q t).2
  obtain ⟨x, hx⟩ := hq hab
  apply hx
  apply hdep
  intro u hu
  have hui : u ≠ i := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hu
  rcases eq_or_ne u j with rfl | huj
  · simp only [update_self, hsnd]
  · simp only [update_of_ne huj, update_of_ne hui]

private theorem not_isConstOrLiteral_of_threeDistinctPairOn {s : Finset (Fin n)}
    {φ : BooleanFunction n} (hφ : ThreeDistinctPairOn s φ) (hs : 2 ≤ #s) :
    ¬IsConstOrLiteral φ := by
  rintro (hc | ⟨u, hu⟩)
  · obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #s)
    exact not_dependsOn_of_threeDistinctPairOn hφ hs hi fun _ _ _ => hc _ _
  · obtain ⟨i, hi, hiu⟩ := exists_mem_ne hs u
    exact not_dependsOn_of_threeDistinctPairOn hφ hs hi
      (hu.dependsOn fun _ _ hxy => hxy u (by simpa only [Set.mem_compl_iff,
        Set.mem_singleton_iff] using hiu.symm))

section Line

variable (ℓ : Line (fullSignature 2 Bool) n g) (G : Wire n g → BooleanFunction n)

private abbrev arg0 {op : (Fin 2 → Bool) → Bool} :
    Fin ((fullSignature 2 Bool).Arity (.fn op)) :=
  ⟨0, Nat.zero_lt_two⟩

private abbrev arg1 {op : (Fin 2 → Bool) → Bool} :
    Fin ((fullSignature 2 Bool).Arity (.fn op)) :=
  ⟨1, Nat.one_lt_two⟩

private theorem fin_arity_fn_eq {op : (Fin 2 → Bool) → Bool}
    (s : Fin ((fullSignature 2 Bool).Arity (.fn op))) : s = arg0 ∨ s = arg1 := by
  rcases s with ⟨v, hv⟩
  change v < 2 at hv
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hv' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem vec_fin_two (v : Fin 2 → Bool) :
    v = ![v ⟨0, Nat.zero_lt_two⟩, v ⟨1, Nat.one_lt_two⟩] := by
  funext s
  fin_cases s <;> rfl

private theorem isConst_or_eqUpToNeg_of_fn_comp {op : (Fin 2 → Bool) → Bool}
    {wires : Fin ((fullSignature 2 Bool).Arity (.fn op)) → Wire n g}
    (s : Fin ((fullSignature 2 Bool).Arity (.fn op))) (u : Bool → Bool)
    (h : ∀ x, op ![G (wires arg0) x, G (wires arg1) x] = u (G (wires s) x)) :
    IsConst (lineFunction fullInterpretation ⟨.fn op, wires⟩ G) ∨
      ∃ t, EqUpToNeg (lineFunction fullInterpretation ⟨.fn op, wires⟩ G) (G (wires t)) :=
  (isConst_or_eqUpToNeg_of_eq_comp u fun x => by
    change op (fun t : Fin 2 => G (wires t) x) = _
    rw [vec_fin_two (fun t : Fin 2 => G (wires t) x)]
    exact h x).imp_right fun h' => ⟨s, h'⟩

/-- Any `fullSignature 2 Bool` gate with `binaryB2Cost ≠ 1` computes a constant or one of its
arguments up to negation. -/
private theorem b2_zero (h : binaryB2Cost ℓ.op ≠ 1) :
    IsConst (lineFunction fullInterpretation ℓ G) ∨
      ∃ s, EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires s)) := by
  obtain ⟨op | c, wires⟩ := ℓ
  · simp only [binaryB2Cost, ne_eq, ite_eq_right_iff, zero_ne_one, imp_false, not_not] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg0 (fun a => op ![a, false]) fun x => by
        cases G (wires arg0) x <;> cases G (wires arg1) x <;> simp [h0, h1]
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg1 (fun b => op ![false, b]) fun x => by
        cases G (wires arg0) x <;> cases G (wires arg1) x <;> simp [h0, h1]
  · exact Or.inl fun _ _ => rfl

/-- Any `fullSignature 2 Bool` gate with a constant argument computes a constant or one of its
arguments up to negation. -/
private theorem b2_const_arg (s : Fin ((fullSignature 2 Bool).Arity ℓ.op))
    (_ : binaryB2Cost ℓ.op = 1) (hs : IsConst (G (ℓ.wires s))) :
    IsConst (lineFunction fullInterpretation ℓ G) ∨
      ∃ t, EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires t)) := by
  obtain ⟨op | c, wires⟩ := ℓ
  · obtain ⟨v, hv⟩ := isConst_iff_exists_forall_eq.1 hs
    rcases fin_arity_fn_eq s with rfl | rfl
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg1 (fun b => op ![v, b])
        fun x => congrArg (fun a => op ![a, G (wires arg1) x]) (hv x)
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg0 (fun a => op ![a, v])
        fun x => congrArg (fun b => op ![G (wires arg0) x, b]) (hv x)
  · exact Or.inl fun _ _ => rfl

/-- A nonredundant `B₂` gate whose arguments are constants or literals must read two distinct
input bits `i ≠ j` (up to negation) and compute a binary Boolean operation on `(x i, x j)`. -/
private theorem exists_two_literals (hbin : binaryB2Cost ℓ.op = 1)
    (hG : ∀ s, IsConstOrLiteral (G (ℓ.wires s)))
    (hℓ : ¬IsConstOrLiteral (lineFunction fullInterpretation ℓ G))
    (hs : ∀ s, ¬EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires s))) :
    ∃ (op : (Fin 2 → Bool) → Bool) (i j : Fin n) (c d : Bool), i ≠ j ∧
      (∃ s₀, EqUpToNeg (G (ℓ.wires s₀)) (· i)) ∧
      (∃ s₁, EqUpToNeg (G (ℓ.wires s₁)) (· j)) ∧
      ∀ x, lineFunction fullInterpretation ℓ G x = op ![x i ^^ c, x j ^^ d] := by
  obtain ⟨op | b, wires⟩ := ℓ
  · have lit : ∀ s : Fin ((fullSignature 2 Bool).Arity (.fn op)),
        ∃ i, EqUpToNeg (G (wires s)) (· i) := fun s =>
      (hG s).resolve_left fun hc => by
        rcases b2_const_arg ⟨.fn op, wires⟩ G s hbin hc with hcon | ⟨t, ht⟩
        · exact hℓ (Or.inl hcon)
        · exact hs t ht
    obtain ⟨i, c, hi⟩ := lit arg0
    obtain ⟨j, d, hj⟩ := lit arg1
    have hfun : ∀ x, lineFunction fullInterpretation ⟨.fn op, wires⟩ G x =
        op ![x i ^^ c, x j ^^ d] := fun x => by
      change op (fun t : Fin 2 => G (wires t) x) = _
      rw [vec_fin_two (fun t : Fin 2 => G (wires t) x)]
      change op ![G (wires arg0) x, G (wires arg1) x] = _
      rw [hi x, hj x]
    have hij : i ≠ j := by
      rintro rfl
      exact hℓ (isConstOrLiteral_of_eq_comp (i := i) (fun t => op ![t ^^ c, t ^^ d]) hfun)
    exact ⟨op, i, j, c, d, hij, ⟨arg0, c, hi⟩, ⟨arg1, d, hj⟩, hfun⟩
  · simp [binaryB2Cost] at hbin

end Line

/-! ### Factoring obstruction, `n = 3` base case, and `B₂` elimination steps -/

section SchnorrSteps

variable {p : Program (fullSignature 2 Bool) n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g}

private theorem eq_none_of_eqUpToNeg_literal {i : Fin n} {w : Wire n g}
    (h : EqUpToNeg (restricted fullInterpretation p ρ w) (· i)) : ρ i = none := by
  by_contra hi
  obtain ⟨c, hc⟩ := h
  have h1 := restricted_update_of_ne_none fullInterpretation (p := p) hi w (fun _ => false) true
  simp only [hc, update_self] at h1
  cases c <;> simp at h1

/-- If no effective nonredundant `B₂` gate other than `k₀` reads bit `i` or bit `j` up to negation,
then every effective wire either is bit `i` or bit `j` up to negation, or factors through
`(k₀, {i, j}ᶜ)`. -/
private theorem effective_eqUpToNeg_or_factors {i j : Fin n} {k₀ : Fin g}
    (hread : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k →
      Effective fullInterpretation binaryB2Cost p ρ o (.gate k) → k ≠ k₀ →
      ∀ s, ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· i) ∧
        ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· j))
    {v : Wire n g} (hv : Effective fullInterpretation binaryB2Cost p ρ o v) :
    EqUpToNeg (restricted fullInterpretation p ρ v) (· i) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v) (· j) ∨
      (∀ x y : BitString n, (∀ u, u ≠ i → u ≠ j → x u = y u) →
        restricted fullInterpretation p ρ (.gate k₀) x =
          restricted fullInterpretation p ρ (.gate k₀) y →
        restricted fullInterpretation p ρ v x = restricted fullInterpretation p ρ v y) := by
  have from_const_or_lit : ∀ {φ : BooleanFunction n}, IsConstOrLiteral φ →
      EqUpToNeg φ (· i) ∨ EqUpToNeg φ (· j) ∨
        (∀ x y : BitString n, (∀ u, u ≠ i → u ≠ j → x u = y u) →
          restricted fullInterpretation p ρ (.gate k₀) x =
            restricted fullInterpretation p ρ (.gate k₀) y → φ x = φ y) := by
    rintro φ (hc | ⟨u, hu⟩)
    · exact Or.inr (Or.inr fun x y _ _ => hc x y)
    · by_cases hui : u = i
      · exact Or.inl (hui ▸ hu)
      · by_cases huj : u = j
        · exact Or.inr (Or.inl (huj ▸ hu))
        · refine Or.inr (Or.inr fun x y hxy _ => ?_)
          obtain ⟨c, hc⟩ := hu
          simp only [hc, hxy u hui huj]
  induction v using p.wire_induction with
  | input u => exact from_const_or_lit (isConstOrLiteral_restricted_input fullInterpretation p ρ u)
  | gate k ih =>
    by_cases hkk : k = k₀
    · exact Or.inr (Or.inr fun _ _ _ hg => hkk ▸ hg)
    by_cases hk : NonRedundant fullInterpretation binaryB2Cost p ρ k
    · refine Or.inr (Or.inr fun x y hxy hg => ?_)
      rw [restricted_gate_apply, restricted_gate_apply]
      congr 1 with s : 1
      rcases ih s (hv.arg fullInterpretation binaryB2Cost (Or.inl hk)) with hi' | hj' | hfac
      · exact absurd hi' (hread k hk hv hkk s).1
      · exact absurd hj' (hread k hk hv hkk s).2
      · exact hfac x y hxy hg
    · rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant fullInterpretation binaryB2Cost
          b2_zero hk with h | ⟨s, h⟩
      · exact from_const_or_lit h
      · rcases ih s (hv.arg fullInterpretation binaryB2Cost (Or.inr h)) with hi' | hj' | hfac
        · exact Or.inl (h.trans hi')
        · exact Or.inr (Or.inl (h.trans hj'))
        · refine Or.inr (Or.inr fun x y hxy hg => ?_)
          obtain ⟨c, hc⟩ := h
          rw [hc x, hc y, hfac x y hxy hg]

/-- Under `ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)`, if the first
effective nonredundant gate `k₀` computes `op ![x i ^^ c, x j ^^ d]` on two distinct free bits
`i ≠ j`, then some other effective nonredundant gate `k₁ ≠ k₀` reads either `i` or `j` up to
negation. -/
private theorem exists_second_reader
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 2 ≤ #ρ.free)
    {k₀ : Fin g} {op : (Fin 2 → Bool) → Bool} {i j : Fin n} {c d : Bool}
    (hij : i ≠ j) (hi : ρ i = none) (hj : ρ j = none)
    (hk₀ : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = op ![x i ^^ c, x j ^^ d]) :
    ∃ k₁, NonRedundant fullInterpretation binaryB2Cost p ρ k₁ ∧
      Effective fullInterpretation binaryB2Cost p ρ o (.gate k₁) ∧ k₁ ≠ k₀ ∧
      ∃ s, EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires s)) (· i) ∨
        EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires s)) (· j) := by
  by_contra hno
  have hread : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k →
      Effective fullInterpretation binaryB2Cost p ρ o (.gate k) → k ≠ k₀ →
      ∀ s, ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· i) ∧
        ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· j) := by
    intro k hk he hne s
    exact ⟨fun hi' => hno ⟨k, hk, he, hne, s, Or.inl hi'⟩,
      fun hj' => hno ⟨k, hk, he, hne, s, Or.inr hj'⟩⟩
  have hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o) :=
    not_isConstOrLiteral_of_threeDistinctPairOn h3 hV
  have hfac : ∀ x y : BitString n, (∀ u, u ≠ i → u ≠ j → x u = y u) →
      restricted fullInterpretation p ρ (.gate k₀) x =
        restricted fullInterpretation p ρ (.gate k₀) y →
      restricted fullInterpretation p ρ o x = restricted fullInterpretation p ρ o y := by
    rcases effective_eqUpToNeg_or_factors hread
        (Effective.self fullInterpretation binaryB2Cost) with hi' | hj' | hf
    · exact absurd (Or.inr ⟨i, hi'⟩) hF
    · exact absurd (Or.inr ⟨j, hj'⟩) hF
    · exact hf
  obtain ⟨q, hq⟩ := h3 i (PartialAssignment.mem_free.2 hi) j (PartialAssignment.mem_free.2 hj) hij
  obtain ⟨a, b, hab, hval⟩ := exists_pair_eq_bool fun t => op ![(q t).1 ^^ c, (q t).2 ^^ d]
  obtain ⟨x, hx⟩ := hq hab
  apply hx
  apply hfac
  · intro u hui huj
    simp only [update_of_ne huj, update_of_ne hui]
  · simp only [hk₀, update_of_ne hij, update_self, hval]

/-- In a `B₂` program with at most two nonredundant gates `{k₀, k₁}`, every wire is constant, a
literal, or equal up to negation to `k₀` or `k₁`. -/
private theorem wire_eq_of_nonRedundant_subset_pair {k₀ k₁ : Fin g}
    (hsub : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k → k = k₀ ∨ k = k₁)
    (v : Wire n g) :
    IsConstOrLiteral (restricted fullInterpretation p ρ v) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v)
        (restricted fullInterpretation p ρ (.gate k₀)) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v)
        (restricted fullInterpretation p ρ (.gate k₁)) := by
  induction v using p.wire_induction with
  | input u => exact Or.inl (isConstOrLiteral_restricted_input fullInterpretation p ρ u)
  | gate k ih =>
    by_cases hk0 : k = k₀
    · exact Or.inr (Or.inl (hk0 ▸ EqUpToNeg.refl _))
    by_cases hk1 : k = k₁
    · exact Or.inr (Or.inr (hk1 ▸ EqUpToNeg.refl _))
    have hnr : ¬NonRedundant fullInterpretation binaryB2Cost p ρ k :=
      fun hk => (hsub k hk).elim hk0 hk1
    rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant fullInterpretation binaryB2Cost
        b2_zero hnr with h | ⟨s, h⟩
    · exact Or.inl h
    · rcases ih s with h' | h' | h'
      · exact Or.inl (h.isConstOrLiteral h')
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))

/-- Helper: picking a third free coordinate distinct from `u` and `v` when `3 ≤ #s`. -/
private theorem exists_mem_ne_two {s : Finset (Fin n)} (hs : 3 ≤ #s) (u v : Fin n) :
    ∃ w ∈ s, w ≠ u ∧ w ≠ v := by
  have hpos : 0 < #(s \ {u, v}) := by
    have hcard : #({u, v} : Finset (Fin n)) ≤ 2 := card_le_two
    have hsdiff := le_card_sdiff {u, v} s
    omega
  obtain ⟨w, hw⟩ := card_pos.1 hpos
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2⟩

/-- Extract the first effective nonredundant `B₂` gate together with the two distinct free
coordinates it reads. -/
private theorem exists_first_binary_pair
    (hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o)) :
    ∃ (k₀ : Fin g) (op₀ : (Fin 2 → Bool) → Bool) (i j : Fin n) (c d : Bool),
      k₀ ∈ nonRedundant fullInterpretation binaryB2Cost p ρ ∧ i ≠ j ∧ ρ i = none ∧ ρ j = none ∧
      ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = op₀ ![x i ^^ c, x j ^^ d] := by
  obtain ⟨k₀, hk₀N, _, hargs⟩ := exists_first fullInterpretation binaryB2Cost b2_zero hF
  obtain ⟨op₀, i, j, c, d, hij, ⟨_, hs₀⟩, ⟨_, hs₁⟩, hk₀_eq⟩ := exists_two_literals _ _ hk₀N.1 hargs
    (restricted_gate fullInterpretation p ρ k₀ ▸ hk₀N.2.1)
    (fun s => restricted_gate fullInterpretation p ρ k₀ ▸ hk₀N.2.2 s)
  rw [← restricted_gate] at hk₀_eq
  exact ⟨k₀, op₀, i, j, c, d, (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk₀N, hij,
    eq_none_of_eqUpToNeg_literal hs₀, eq_none_of_eqUpToNeg_literal hs₁, hk₀_eq⟩

/-- Fixing one of the two free variables of a binary gate on two literals makes it redundant. -/
private theorem not_mem_nonRedundant_of_fix_pair {k₀ : Fin g} {u v : Fin n} (huv : u ≠ v)
    (hu : ρ u = none) (hv : ρ v = none) (b : Bool) (fn : Bool → Bool → Bool)
    (hk₀ : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = fn (x u) (x v)) :
    k₀ ∉ nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)) := by
  intro hmem
  have hlit : IsConstOrLiteral (restricted fullInterpretation p (update ρ u (some b)) (.gate k₀)) :=
    isConstOrLiteral_of_eq_comp (i := v) (fun t => fn b t) fun x => by
      rw [restricted_update fullInterpretation hu, comp_apply, hk₀,
        PartialAssignment.fill_of_eq_some (update_self ..),
        PartialAssignment.fill_of_eq_none ((update_of_ne huv.symm _ _).trans hv)]
  exact ((mem_nonRedundant fullInterpretation binaryB2Cost).1 hmem).2.1 hlit

/-- Two nonredundant `B₂` gates `{k₀, k₁}` where `k₀` depends only on `{i, j}` and `k₁` reads
`i` or `j` cannot compute a `ThreeDistinctPairOn` function on `≥ 3` free bits. -/
private theorem not_nonRedundant_subset_pair
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 3 ≤ #ρ.free)
    {k₀ k₁ : Fin g} {op₀ : (Fin 2 → Bool) → Bool} {i j : Fin n} {c d : Bool}
    (hk₀_eq : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = op₀ ![x i ^^ c, x j ^^ d])
    (hk₁N : NonRedundant fullInterpretation binaryB2Cost p ρ k₁)
    {t₁ : Fin ((fullSignature 2 Bool).Arity (p.lines k₁).op)}
    (ht₁ : EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· i) ∨
      EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· j))
    (hsub : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k → k = k₀ ∨ k = k₁) :
    False := by
  have hk₀_dep : ∀ m, m ≠ i → m ≠ j →
      DependsOn (restricted fullInterpretation p ρ (.gate k₀)) {m}ᶜ := fun m hmi hmj x y hxy => by
    rw [hk₀_eq, hk₀_eq,
      hxy i (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hmi.symm),
      hxy j (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hmj.symm)]
  have ho_eq_k₁ : EqUpToNeg (restricted fullInterpretation p ρ o)
      (restricted fullInterpretation p ρ (.gate k₁)) := by
    rcases wire_eq_of_nonRedundant_subset_pair hsub o with h | h | h
    · exact absurd h (not_isConstOrLiteral_of_threeDistinctPairOn h3 (by omega))
    · obtain ⟨m, hm, hmi, hmj⟩ := exists_mem_ne_two hV i j
      exact absurd (h.dependsOn (hk₀_dep m hmi hmj))
        (not_dependsOn_of_threeDistinctPairOn h3 (by omega) hm)
    · exact h
  obtain ⟨u, hu_mem, ht₁u⟩ : ∃ u, (u = i ∨ u = j) ∧
      EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· u) :=
    ht₁.elim (fun h => ⟨i, Or.inl rfl, h⟩) (fun h => ⟨j, Or.inr rfl, h⟩)
  have harity : (fullSignature 2 Bool).Arity (p.lines k₁).op = 2 := by
    cases hop : (p.lines k₁).op with
    | fn _ => rfl
    | con _ => have h1 := hk₁N.1; rw [hop, binaryB2Cost_con] at h1; omega
  let t₂ : Fin ((fullSignature 2 Bool).Arity (p.lines k₁).op) := ⟨1 - t₁.val, by omega⟩
  have hcontra : ∀ {m : Fin n}, m ∈ ρ.free → m ≠ u →
      DependsOn (restricted fullInterpretation p ρ ((p.lines k₁).wires t₂)) {m}ᶜ → False := by
    intro m hm hmu hdep₂
    refine not_dependsOn_of_threeDistinctPairOn h3 (by omega) hm (ho_eq_k₁.dependsOn ?_)
    rw [restricted_gate]
    refine dependsOn_of_forall_dependsOn fullInterpretation _ _ fun s => ?_
    by_cases hst : s = t₁
    · exact hst ▸ ht₁u.dependsOn fun _ _ hxy =>
        hxy u (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hmu.symm)
    · have hs₂ : s = t₂ := Fin.ext (by dsimp only [t₂]; have := s.isLt; have := t₁.isLt; omega)
      exact hs₂ ▸ hdep₂
  rcases wire_eq_of_nonRedundant_subset_pair hsub ((p.lines k₁).wires t₂) with hw₂ | hw₂ | hw₂
  · rcases hw₂ with hc | ⟨v, hv⟩
    · exact not_nonRedundant_of_isConst_wires fullInterpretation binaryB2Cost b2_const_arg hc hk₁N
    · obtain ⟨m, hm, hmu, hmv⟩ := exists_mem_ne_two hV u v
      exact hcontra hm hmu (hv.dependsOn fun _ _ hxy =>
        hxy v (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hmv.symm))
  · obtain ⟨m, hm, hmi, hmj⟩ := exists_mem_ne_two hV i j
    exact hcontra hm (hu_mem.elim (fun h => h ▸ hmi) (fun h => h ▸ hmj))
      (hw₂.dependsOn (hk₀_dep m hmi hmj))
  · exact hk₁N.2.2 t₂ hw₂.symm

/-- **Base case (`3` free variables):** any `B₂` program whose output wire satisfies
`ThreeDistinctPairOn ρ.free` with `3 ≤ #ρ.free` has at least `3` nonredundant binary gates. -/
private theorem three_le_card_nonRedundant_of_threeDistinctPairOn
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 3 ≤ #ρ.free) :
    3 ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  have hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o) :=
    not_isConstOrLiteral_of_threeDistinctPairOn h3 (by omega)
  obtain ⟨k₀, op₀, i, j, c, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ := exists_first_binary_pair hF
  obtain ⟨k₁, hk₁N, _, hk₁₀, t₁, ht₁⟩ :=
    exists_second_reader h3 (by omega) hij hi hj hk₀_eq
  by_contra hlt
  have hpair_sub : ({k₀, k₁} : Finset (Fin g)) ⊆
      nonRedundant fullInterpretation binaryB2Cost p ρ := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    exact hk.elim (fun h => h ▸ hk₀_mem)
      (fun h => h ▸ (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk₁N)
  have hcard_pair : #({k₀, k₁} : Finset (Fin g)) = 2 := card_pair hk₁₀.symm
  have hnr_eq : nonRedundant fullInterpretation binaryB2Cost p ρ = {k₀, k₁} :=
    (eq_of_subset_of_card_le hpair_sub (by have := card_le_card hpair_sub; omega)).symm
  refine not_nonRedundant_subset_pair h3 hV hk₀_eq hk₁N ht₁ fun k hk => ?_
  have : k ∈ ({k₀, k₁} : Finset (Fin g)) :=
    hnr_eq ▸ (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk
  simpa only [mem_insert, mem_singleton] using this

/-- **Schnorr's `B₂` 2-gate elimination step:** under
`ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)` with `2 ≤ #ρ.free`, there exists
a free coordinate `i` such that fixing `x i := b` (for any `b`) makes at least `2` nonredundant
`B₂` gates redundant. -/
private theorem exists_card_add_two_le
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 2 ≤ #ρ.free) :
    ∃ i, ρ i = none ∧ ∀ b : Bool,
      #(nonRedundant fullInterpretation binaryB2Cost p (update ρ i (some b))) + 2 ≤
        #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  have hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o) :=
    not_isConstOrLiteral_of_threeDistinctPairOn h3 hV
  obtain ⟨k₀, op₀, i, j, c, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ := exists_first_binary_pair hF
  obtain ⟨k₁, hk₁N, _, hk₁₀, t₁, ht₁⟩ := exists_second_reader h3 hV hij hi hj hk₀_eq
  have hk₁_mem : k₁ ∈ nonRedundant fullInterpretation binaryB2Cost p ρ :=
    (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk₁N
  have hstep_for : ∀ {u v : Fin n} (huv : u ≠ v) (hu : ρ u = none) (hv : ρ v = none)
      (fn : Bool → Bool → Bool),
      (∀ x, restricted fullInterpretation p ρ (.gate k₀) x = fn (x u) (x v)) →
      EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· u) →
      ∃ w, ρ w = none ∧ ∀ b : Bool,
        #(nonRedundant fullInterpretation binaryB2Cost p (update ρ w (some b))) + 2 ≤
          #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
    intro u v huv hu hv fn hfn ht₁u
    refine ⟨u, hu, fun b => ?_⟩
    have hk₀' : k₀ ∉ nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)) :=
      not_mem_nonRedundant_of_fix_pair huv hu hv b fn hfn
    have hk₁' : k₁ ∉ nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)) :=
      fun hmem => not_nonRedundant_of_isConst_wires fullInterpretation binaryB2Cost b2_const_arg
        (isConst_update_of_eqUpToNeg_bit fullInterpretation hu b ht₁u)
        ((mem_nonRedundant fullInterpretation binaryB2Cost).1 hmem)
    have hsub : nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)) ∪ {k₀, k₁} ⊆
        nonRedundant fullInterpretation binaryB2Cost p ρ :=
      union_subset (nonRedundant_update_subset fullInterpretation binaryB2Cost hu b) (by
        simp [insert_subset_iff, hk₀_mem, hk₁_mem])
    have hdisj : Disjoint (nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)))
        {k₀, k₁} :=
      disjoint_left.2 fun k hk hk' => by
        simp only [mem_insert, mem_singleton] at hk'
        rcases hk' with rfl | rfl
        exacts [hk₀' hk, hk₁' hk]
    have := card_le_card hsub
    rwa [card_union_of_disjoint hdisj, card_pair hk₁₀.symm] at this
  rcases ht₁ with ht₁i | ht₁j
  · exact hstep_for hij hi hj (fun a b => op₀ ![a ^^ c, b ^^ d]) hk₀_eq ht₁i
  · exact hstep_for hij.symm hj hi (fun b a => op₀ ![a ^^ c, b ^^ d]) hk₀_eq ht₁j

/-- **1-gate elimination step for `PARITY`:** when `o` computes the parity of `≥ 2` free bits (up
to negation), fixing a suitable free bit eliminates at least `1` nonredundant `B₂` gate. -/
private theorem exists_card_add_one_le_parity {c : Bool}
    (ho : ∀ x, restricted fullInterpretation p ρ o x = (c ^^ parityOn ρ.free x))
    (hV : 2 ≤ #ρ.free) :
    ∃ i, ρ i = none ∧
      #(nonRedundant fullInterpretation binaryB2Cost p (update ρ i (some false))) + 1 ≤
        #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  have hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o) :=
    (funext ho).symm ▸ not_isConstOrLiteral_parityOn hV c
  obtain ⟨k₀, op₀, i, j, a, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ := exists_first_binary_pair hF
  refine ⟨i, hi, ?_⟩
  have hk₀_not : k₀ ∉ nonRedundant fullInterpretation binaryB2Cost p (update ρ i (some false)) :=
    not_mem_nonRedundant_of_fix_pair hij hi hj false (fun u v => op₀ ![u ^^ a, v ^^ d]) hk₀_eq
  have hss : nonRedundant fullInterpretation binaryB2Cost p (update ρ i (some false)) ⊂
      nonRedundant fullInterpretation binaryB2Cost p ρ :=
    Finset.ssubset_iff_subset_ne.2
      ⟨nonRedundant_update_subset fullInterpretation binaryB2Cost hi false,
        fun heq => hk₀_not (heq ▸ hk₀_mem)⟩
  exact card_lt_card hss

variable (p o) in
private theorem le_card_nonRedundant_parity (m : ℕ) (ρ : PartialAssignment (Fin n)) (c : Bool)
    (hρ : #ρ.free = m + 1)
    (ho : ∀ x, restricted fullInterpretation p ρ o x = (c ^^ parityOn ρ.free x)) :
    m ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  induction m generalizing ρ c with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨i, hi, hcard⟩ := exists_card_add_one_le_parity ho (by omega)
    have hih := ih (update ρ i (some false)) (c ^^ false)
      (by
        rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hi)]
        omega)
      (restricted_update_of_parity fullInterpretation hi false ho)
    omega

end SchnorrSteps

/-! ### Bridging `PartialAssignment` restrictions and `Fin.insertNth` -/

section InsertNthBridge

private theorem orderIso_unique {α : Type*} [LinearOrder α] {k : ℕ} (e₁ e₂ : Fin k ≃o α)
    (t : Fin k) : e₁ t = e₂ t := by
  let f := e₁.trans e₂.symm
  have hf : f t = t := le_antisymm
    (by simpa only [id_eq, OrderIso.symm_apply_apply] using f.symm.strictMono.id_le (f t))
    (f.strictMono.id_le t)
  exact e₂.symm.injective (hf.trans (e₂.symm_apply_apply t).symm)

/-- Embed a `k`-bit string into the `k` free coordinates of `ρ` (in increasing order), fixing all
other coordinates to their values in `ρ`. -/
private def embed {n k : ℕ} (ρ : PartialAssignment (Fin n)) (hk : #ρ.free = k)
    (y : BitString k) : BitString n :=
  fun u =>
    if h : ρ u = none then
      y ((ρ.free.orderIsoOfFin hk).symm ⟨u, PartialAssignment.mem_free.2 h⟩)
    else
      (ρ u).getD false

private theorem embed_empty {n : ℕ}
    (hk : #(PartialAssignment.empty : PartialAssignment (Fin n)).free = n)
    (y : BitString n) : embed PartialAssignment.empty hk y = y := by
  funext u
  simp only [embed, PartialAssignment.empty_apply, ↓reduceDIte]
  let e := (PartialAssignment.empty : PartialAssignment (Fin n)).free.orderIsoOfFin hk
  let eUniv : Fin n ≃o (PartialAssignment.empty : PartialAssignment (Fin n)).free :=
    { toFun := fun t => ⟨t, by simp⟩
      invFun := fun s => s.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heq : e u = ⟨u, by simp⟩ := orderIso_unique e eUniv u
  exact congrArg y (by rw [← heq, OrderIso.symm_apply_apply])

private theorem orderIso_free_update {n k : ℕ} (ρ : PartialAssignment (Fin n)) {i : Fin n}
    (hi : ρ i = none) (b : Bool) (hk : #ρ.free = k + 1)
    (hk' : #(PartialAssignment.free (update ρ i (some b))) = k) (t : Fin k) :
    ((PartialAssignment.free (update ρ i (some b))).orderIsoOfFin hk' t).val =
      ((ρ.free.orderIsoOfFin hk)
        (((ρ.free.orderIsoOfFin hk).symm ⟨i, PartialAssignment.mem_free.2 hi⟩).succAbove t)).val :=
  by
  let e := ρ.free.orderIsoOfFin hk
  let i₀ : Fin (k + 1) := e.symm ⟨i, PartialAssignment.mem_free.2 hi⟩
  have hsub_mem : ∀ s : Fin k,
      (e (i₀.succAbove s)).val ∈ PartialAssignment.free (update ρ i (some b)) := by
    intro s
    rw [PartialAssignment.free_update, mem_erase]
    refine ⟨fun h => Fin.succAbove_ne i₀ s ?_, (e (i₀.succAbove s)).property⟩
    have heq : e (i₀.succAbove s) = ⟨i, PartialAssignment.mem_free.2 hi⟩ := Subtype.ext h
    have := congrArg e.symm heq
    simpa only [OrderIso.symm_apply_apply] using this
  let φFun : Fin k → PartialAssignment.free (update ρ i (some b)) :=
    fun s => ⟨(e (i₀.succAbove s)).val, hsub_mem s⟩
  have hφ_inj : Function.Injective φFun := fun a₁ a₂ h => by
    have hv : (φFun a₁).val = (φFun a₂).val := congrArg Subtype.val h
    exact Fin.succAbove_right_injective (e.injective (Subtype.ext hv))
  have hφ_bij : Function.Bijective φFun :=
    (Fintype.bijective_iff_injective_and_card φFun).2
      ⟨hφ_inj, by simp only [Fintype.card_fin, Fintype.card_coe, hk']⟩
  let φ : Fin k ≃o PartialAssignment.free (update ρ i (some b)) :=
    { toEquiv := Equiv.ofBijective φFun hφ_bij
      map_rel_iff' := fun {a₁ a₂} => by
        change (e (i₀.succAbove a₁)).val ≤ (e (i₀.succAbove a₂)).val ↔ a₁ ≤ a₂
        exact (e.map_rel_iff).trans (Fin.strictMono_succAbove i₀).le_iff_le }
  exact congrArg Subtype.val
    (orderIso_unique ((PartialAssignment.free (update ρ i (some b))).orderIsoOfFin hk') φ t)

private theorem embed_update {n k : ℕ} (ρ : PartialAssignment (Fin n)) {i : Fin n} (hi : ρ i = none)
    (b : Bool) (hk : #ρ.free = k + 1)
    (hk' : #(PartialAssignment.free (update ρ i (some b))) = k) (y : BitString k) :
    embed (update ρ i (some b)) hk' y =
      embed ρ hk (Fin.insertNth
        ((ρ.free.orderIsoOfFin hk).symm ⟨i, PartialAssignment.mem_free.2 hi⟩) b y) := by
  let e := ρ.free.orderIsoOfFin hk
  let e' := (PartialAssignment.free (update ρ i (some b))).orderIsoOfFin hk'
  let i₀ : Fin (k + 1) := e.symm ⟨i, PartialAssignment.mem_free.2 hi⟩
  funext u
  by_cases hui : u = i
  · subst hui
    simp only [embed, update_self, reduceCtorEq, ↓reduceDIte, Option.getD_some, hi]
    exact (Fin.insertNth_apply_same (α := fun _ => Bool) i₀ b y).symm
  · by_cases hρu : ρ u = none
    · have hu' : update ρ i (some b) u = none := by rw [update_of_ne hui, hρu]
      simp only [embed, hu', hρu, ↓reduceDIte]
      have hmem' : u ∈ PartialAssignment.free (update ρ i (some b)) :=
        PartialAssignment.mem_free.2 hu'
      let t : Fin k := e'.symm ⟨u, hmem'⟩
      have hφt : (e (i₀.succAbove t)).val = u :=
        (orderIso_free_update ρ hi b hk hk' t).symm.trans
          (congrArg Subtype.val (e'.apply_symm_apply ⟨u, hmem'⟩))
      have he_symm : e.symm ⟨u, PartialAssignment.mem_free.2 hρu⟩ = i₀.succAbove t := by
        apply e.injective
        rw [OrderIso.apply_symm_apply]
        exact Subtype.ext hφt.symm
      change y t = Fin.insertNth (α := fun _ => Bool) i₀ b y
        (e.symm ⟨u, PartialAssignment.mem_free.2 hρu⟩)
      rw [he_symm, Fin.insertNth_apply_succAbove]
    · simp only [embed, update_of_ne hui, hρu, ↓reduceDIte]

private theorem fill_update_update_embed {n k : ℕ} (ρ : PartialAssignment (Fin n))
    (hk : #ρ.free = k) {i j : Fin n} (hi : ρ i = none) (hj : ρ j = none)
    (u : Bool × Bool) (y : BitString k) :
    ρ.fill (update (update (embed ρ hk y) i u.1) j u.2) =
      embed ρ hk
        (update (update y ((ρ.free.orderIsoOfFin hk).symm ⟨i, PartialAssignment.mem_free.2 hi⟩) u.1)
          ((ρ.free.orderIsoOfFin hk).symm ⟨j, PartialAssignment.mem_free.2 hj⟩) u.2) := by
  let e := ρ.free.orderIsoOfFin hk
  let i₀ := e.symm ⟨i, PartialAssignment.mem_free.2 hi⟩
  let j₀ := e.symm ⟨j, PartialAssignment.mem_free.2 hj⟩
  funext w
  by_cases hwj : w = j
  · subst hwj
    simp only [PartialAssignment.fill_of_eq_none hj, update_self, embed, hj, ↓reduceDIte]
  · by_cases hwi : w = i
    · subst hwi
      have hij₀ : i₀ ≠ j₀ := fun h => hwj (congrArg Subtype.val (e.symm.injective h))
      simp only [PartialAssignment.fill_of_eq_none hi, update_of_ne hwj, update_self, embed, hi,
        ↓reduceDIte]
      change u.1 = update (update y i₀ u.1) j₀ u.2 i₀
      rw [update_of_ne hij₀, update_self]
    · by_cases hρw : ρ w = none
      · have hwi₀ : e.symm ⟨w, PartialAssignment.mem_free.2 hρw⟩ ≠ i₀ :=
          fun h => hwi (congrArg Subtype.val (e.symm.injective h))
        have hwj₀ : e.symm ⟨w, PartialAssignment.mem_free.2 hρw⟩ ≠ j₀ :=
          fun h => hwj (congrArg Subtype.val (e.symm.injective h))
        simp only [PartialAssignment.fill_of_eq_none hρw, update_of_ne hwj, update_of_ne hwi,
          embed, hρw, ↓reduceDIte]
        change y (e.symm ⟨w, PartialAssignment.mem_free.2 hρw⟩) =
          update (update y i₀ u.1) j₀ u.2 (e.symm ⟨w, PartialAssignment.mem_free.2 hρw⟩)
        rw [update_of_ne hwj₀, update_of_ne hwi₀]
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hρw
        simp only [PartialAssignment.fill_of_eq_some hc, embed, hc, reduceCtorEq, ↓reduceDIte,
          Option.getD_some]

private theorem threeDistinctPairOn_of_embed {n k : ℕ} {ρ : PartialAssignment (Fin n)}
    (hk : #ρ.free = k) {f : BooleanFunction n}
    (h3 : ThreeDistinctPair (f ∘ embed ρ hk)) :
    ThreeDistinctPairOn ρ.free (f ∘ ρ.fill) := by
  let e := ρ.free.orderIsoOfFin hk
  intro i hi j hj hij
  have hi' : ρ i = none := PartialAssignment.mem_free.1 hi
  have hj' : ρ j = none := PartialAssignment.mem_free.1 hj
  let i₀ := e.symm ⟨i, hi⟩
  let j₀ := e.symm ⟨j, hj⟩
  have hij₀ : i₀ ≠ j₀ := fun h => hij (congrArg Subtype.val (e.symm.injective h))
  obtain ⟨q, hq⟩ := h3 i₀ (mem_univ _) j₀ (mem_univ _) hij₀
  refine ⟨q, fun a b hab => ?_⟩
  obtain ⟨y, hy⟩ := hq hab
  refine ⟨embed ρ hk y, ?_⟩
  simp only [setPair, comp_apply, fill_update_update_embed ρ hk hi' hj']
  exact hy

/-- Inductive `2k - 3` lower bound on `#(nonRedundant fullInterpretation binaryB2Cost p ρ)` under a
restriction-closed `ThreeDistinctPair` predicate `P`. -/
private theorem two_mul_sub_three_le_card_nonRedundant_of_P
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {h : BooleanFunction m}, P h → ThreeDistinctPair h)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {h : BooleanFunction (m + 1)}, P h →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => h (Fin.insertNth i b y)))
    {p : Program (fullSignature 2 Bool) n g} {o : Wire n g} {f : BooleanFunction n}
    (ho : EqUpToNeg (p.wireFunction fullInterpretation o) f) :
    ∀ (m : ℕ) (ρ : PartialAssignment (Fin n)) (hk : #ρ.free = m + 3),
      P (f ∘ embed ρ hk) →
      2 * (m + 3) - 3 ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  have mk3 : ∀ {m : ℕ} {ρ : PartialAssignment (Fin n)} (hk : #ρ.free = m + 3),
      P (f ∘ embed ρ hk) → ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o) :=
    fun {_} {ρ} hk hP => threeDistinctPairOn_of_eqUpToNeg (ho.comp_right ρ.fill)
      (threeDistinctPairOn_of_embed hk (hThree (by omega) hP))
  intro m
  induction m with
  | zero =>
    intro ρ hk hP
    exact three_le_card_nonRedundant_of_threeDistinctPairOn (mk3 hk hP) (by omega)
  | succ m ih =>
    intro ρ hk hP
    obtain ⟨i, hi, hstep⟩ := exists_card_add_two_le (mk3 hk hP) (by omega)
    have hk' : #(PartialAssignment.free (update ρ i (some false))) = m + 3 := by
      rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hi)]
      omega
    have hP' : P (f ∘ embed (update ρ i (some false)) hk') := by
      have heq : f ∘ embed (update ρ i (some false)) hk' =
          fun y : BitString (m + 3) =>
            (f ∘ embed ρ hk) (Fin.insertNth
              ((ρ.free.orderIsoOfFin hk).symm ⟨i, PartialAssignment.mem_free.2 hi⟩) false y) :=
        funext fun y => by simp only [comp_apply, embed_update ρ hi false hk hk' y]
      rw [heq]
      exact hRestr (by omega) hP _ false
    have hih := ih (update ρ i (some false)) hk' hP'
    have h2 := hstep false
    omega

end InsertNthBridge

end FullBinaryGateElimination

/-! ### Exact `PARITY_n = n - 1` separation over `B₂` -/

open FullBinaryGateElimination in
/-- Every `B₂` circuit computing `PARITY_n` uses at least `n - 1` genuinely binary gates
(`binaryB2Cost`, with constants and unary gates free). -/
theorem sub_one_le_cost_of_eval_eq_parity_b2 {n : ℕ}
    (C : Circuit (fullSignature 2 Bool) n 1)
    (h : ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x) :
    n - 1 ≤ C.program.cost binaryB2Cost := by
  rcases n with _ | m
  · simp
  · refine (le_card_nonRedundant_parity C.program (C.outputs 0) m (fun _ => none) false
      (by simp) fun x => ?_).trans
      (card_nonRedundant_le fullInterpretation binaryB2Cost binaryB2Cost_le_one _ _)
    simp only [restricted, comp_apply, PartialAssignment.fill_none,
      PartialAssignment.free_none, Bool.false_xor]
    exact h x

/-- Every `B₂` circuit computing `PARITY_n` has size at least `n - 1`. -/
theorem sub_one_le_size_of_eval_eq_parity_b2 {n : ℕ}
    (C : Circuit (fullSignature 2 Bool) n 1)
    (h : ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x) :
    n - 1 ≤ C.size :=
  (sub_one_le_cost_of_eval_eq_parity_b2 C h).trans (cost_binaryB2Cost_le_size C)

private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 ^^ v 1

private theorem binaryB2Cost_xorOpB2 : binaryB2Cost xorOpB2 = 1 := by
  decide

private theorem trace_gate_castSucc_gate {n g : ℕ} (q : Program (fullSignature 2 Bool) n g)
    (l : Line (fullSignature 2 Bool) n g) (k : Fin g) (x : BitString n) :
    (q.gate l).trace fullInterpretation x (.gate k.castSucc) =
      q.trace fullInterpretation x (.gate k) :=
  Program.trace_gate_castSucc q l fullInterpretation x (.gate k)

private theorem trace_gate_binOp {n g : ℕ} (q : Program (fullSignature 2 Bool) n g)
    (op : (Fin 2 → Bool) → Bool) (u v : Wire n g) (x : BitString n) :
    (q.gate ⟨.fn op, ![u, v]⟩).trace fullInterpretation x (.gate (Fin.last g)) =
      op ![q.trace fullInterpretation x u, q.trace fullInterpretation x v] := by
  rw [Program.trace_gate_last]
  change op (fun s : Fin 2 => q.trace fullInterpretation x (![u, v] s)) = _
  rw [FullBinaryGateElimination.vec_fin_two (fun s : Fin 2 => _)]
  rfl

private def parityProgramB2 {n : ℕ} :
    (k : ℕ) → k < n → Program (fullSignature 2 Bool) n k × Wire n k
  | 0, hk => (.empty, .input ⟨0, hk⟩)
  | k + 1, hk =>
    let pw := parityProgramB2 k (by omega)
    (pw.1.gate ⟨xorOpB2, ![pw.2, .input ⟨k + 1, hk⟩]⟩, .gate (Fin.last k))

private theorem trace_parityProgramB2 {n : ℕ} (k : ℕ) (hk : k < n) (x : BitString n) :
    (parityProgramB2 k hk).1.trace fullInterpretation x (parityProgramB2 k hk).2 =
      parityOn (Iic ⟨k, hk⟩) x := by
  induction k with
  | zero =>
    have hIic : Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
      ext i
      simp [Fin.le_def, Fin.ext_iff]
    simp [parityProgramB2, Program.trace, hIic]
  | succ k ih =>
    have hIic : Iic (⟨k + 1, hk⟩ : Fin n) = insert ⟨k + 1, hk⟩ (Iic ⟨k, by omega⟩) := by
      ext i
      simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    rw [hIic, parityOn_insert (by simp [Fin.le_def]), ← ih (by omega), Bool.xor_comm]
    simp only [parityProgramB2, xorOpB2, trace_gate_binOp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Program.trace_input]

private theorem cost_parityProgramB2 {n : ℕ} (k : ℕ) (hk : k < n) :
    (parityProgramB2 k hk).1.cost binaryB2Cost = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityProgramB2, Program.cost_gate, binaryB2Cost_xorOpB2, ih (by omega)]

/-- Exact `n - 1` `B₂` circuit construction for `PARITY_n` (`1 ≤ n`). -/
theorem exists_circuit_b2_parity (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.size = n - 1 ∧ C.program.cost binaryB2Cost = n - 1 ∧
      ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x := by
  cases n with
  | zero => omega
  | succ m =>
    let pw := parityProgramB2 m m.lt_succ_self
    refine ⟨⟨pw.1, fun _ => pw.2⟩, rfl, cost_parityProgramB2 m m.lt_succ_self, fun x => ?_⟩
    exact (trace_parityProgramB2 m m.lt_succ_self x).trans (congrArg (parityOn · x) Iic_top)

/-- The exact `B₂` circuit complexity of `parity n` (`1 ≤ n`) is `n - 1`. -/
theorem complexity_parity_b2 {n : ℕ} (hn : 1 ≤ n) :
    complexity (fullInterpretation (k := 2)) (single (parity n)) = n - 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hsize, -, heval⟩ := exists_circuit_b2_parity n hn
    have hcomp : C.Computes (fullInterpretation (k := 2)) (single (parity n)) := fun x =>
      funext fun i => by rw [Fin.eq_zero i]; exact heval x
    exact hsize ▸ complexity_le_of_computes C hcomp
  · exact le_complexity_iff.2 fun C hC =>
      sub_one_le_size_of_eval_eq_parity_b2 C fun x => congrFun (hC x) 0

/-- Exact factor-of-3 basis separation on `PARITY_n`: De Morgan circuit complexity is at least
`3` times the full binary basis `B₂` complexity (`3(n - 1)` vs. `n - 1`). -/
theorem three_mul_complexity_parity_b2_le_deMorgan {n : ℕ} (hn : 1 ≤ n) :
    3 * complexity (fullInterpretation (k := 2)) (single (parity n)) ≤
      complexity interpretation (single (parity n)) := by
  rw [complexity_parity_b2 hn]
  exact three_mul_le_complexity_parity n

/-! ### Schnorr's (1974) unconditional `2n - 3` lower bound over `B₂` -/

open FullBinaryGateElimination in
/-- **Schnorr (1974)** unconditional `2n - 3` binary-gate lower bound over `B₂`
[Schnorr1974] [Savage1998]: for any restriction-closed family `P` of `ThreeDistinctPair`
functions, every `B₂` circuit computing `f` or `¬f` on `n ≥ 3` bits uses at least `2n - 3`
genuinely binary gates (`binaryB2Cost`, with constants and unary gates free). -/
theorem two_mul_sub_three_le_cost_of_threeDistinctPair
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction m}, P f → ThreeDistinctPair f)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction (m + 1)}, P f →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => f (Fin.insertNth i b y)))
    {n : ℕ} (hn : 3 ≤ n) {f : BooleanFunction n} (hP : P f)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∃ inv, ∀ x, C.eval fullInterpretation x 0 = (f x ^^ inv)) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : #(PartialAssignment.empty : PartialAssignment (Fin (m + 3))).free = m + 3 := by
    simp
  have hP' : P (f ∘ embed PartialAssignment.empty hk) := by
    have : f ∘ embed PartialAssignment.empty hk = f :=
      funext fun x => by simp only [comp_apply, embed_empty]
    rwa [this]
  have ho : EqUpToNeg (C.program.wireFunction fullInterpretation (C.outputs 0)) f := hC
  exact (two_mul_sub_three_le_card_nonRedundant_of_P P hThree hRestr ho m
    PartialAssignment.empty hk hP').trans
    (card_nonRedundant_le fullInterpretation binaryB2Cost binaryB2Cost_le_one _ _)

/-- **Schnorr (1974)** unconditional `2n - 3` circuit-size lower bound over `B₂` [Schnorr1974]. -/
theorem two_mul_sub_three_le_size_of_threeDistinctPair
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction m}, P f → ThreeDistinctPair f)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction (m + 1)}, P f →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => f (Fin.insertNth i b y)))
    {n : ℕ} (hn : 3 ≤ n) {f : BooleanFunction n} (hP : P f)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∃ inv, ∀ x, C.eval fullInterpretation x 0 = (f x ^^ inv)) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_of_threeDistinctPair P hThree hRestr hn hP C hC).trans
    (cost_binaryB2Cost_le_size C)

/-! ### Application to `MOD₃^r`: unconditional `2n - 3` lower bound and linear upper bound -/

private theorem zmod3_pair_surj {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (t : ZMod 3) :
    ∃ u : Bool × Bool, (if u.1 then a else 0) + (if u.2 then b else 0) = t := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | exact ⟨(false, false), rfl⟩
    | exact ⟨(true, false), rfl⟩
    | exact ⟨(false, true), rfl⟩
    | exact ⟨(true, true), rfl⟩

private theorem zmod3_three_distinct {r c : ZMod 3} (hc : c ≠ 0) :
    ∃ t : Fin 3 → ZMod 3,
      t 0 = r ∧ t 1 = r - c ∧ t 2 = r + c ∧
      t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2 := by
  refine ⟨![r, r - c, r + c], rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals fin_cases r <;> fin_cases c <;> dsimp only at * <;>
    first | exact absurd rfl hc | decide

private theorem sum_update_triple {n : ℕ} (c : Fin n → ZMod 3) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (b : Bool) (u : Bool × Bool) :
    (∑ m : Fin n,
      if update (update (update (fun _ => false) k b) i u.1) j u.2 m then c m else 0) =
      (if u.1 then c i else 0) + (if u.2 then c j else 0) + (if b then c k else 0) := by
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hkj, mem_erase.2 ⟨hki, mem_univ k⟩⟩)]
  have hrest : ∑ m ∈ ((univ.erase i).erase j).erase k,
      (if update (update (update (fun _ => false) k b) i u.1) j u.2 m then c m else 0) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hmk : m ≠ k := (mem_erase.1 hm).1
    have hmj : m ≠ j := (mem_erase.1 (mem_erase.1 hm).2).1
    have hmi : m ≠ i := (mem_erase.1 (mem_erase.1 (mem_erase.1 hm).2).2).1
    simp only [update_of_ne hmj, update_of_ne hmi, update_of_ne hmk, Bool.false_eq_true, ↓reduceIte]
  rw [hrest, add_zero, update_of_ne hij, update_self, update_self,
    update_of_ne hkj, update_of_ne hki, update_self, ← add_assoc]

/-- Every non-degenerate weighted mod-3 indicator on `n ≥ 3` bits satisfies `ThreeDistinctPair`. -/
theorem threeDistinctPair_modThreePred {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3) :
    ThreeDistinctPair (modThreePred c r) := by
  intro i _ j _ hij
  obtain ⟨k, _, hki, hkj⟩ :=
    FullBinaryGateElimination.exists_mem_ne_two (s := (Finset.univ : Finset (Fin n)))
      (by simpa only [card_univ, Fintype.card_fin] using hn) i j
  obtain ⟨t, ht0, ht1, ht2, ht01, ht02, ht12⟩ := zmod3_three_distinct (r := r) (hc k)
  choose q hq using fun a : Fin 3 => zmod3_pair_surj (hc i) (hc j) (t a)
  refine ⟨q, fun a b hab => ?_⟩
  let x₀ : BitString n := update (fun _ => false) k false
  let x₁ : BitString n := update (fun _ => false) k true
  have hval0 : ∀ a : Fin 3, setPair (modThreePred c r) i j (q a) x₀ = decide (t a = r) :=
    fun a => by
      simp only [setPair, modThreePred, x₀, sum_update_triple c hij hki hkj false,
        Bool.false_eq_true, ↓reduceIte, add_zero, hq]
  have hval1 : ∀ a : Fin 3, setPair (modThreePred c r) i j (q a) x₁ = decide (t a + c k = r) :=
    fun a => by
      simp only [setPair, modThreePred, x₁, sum_update_triple c hij hki hkj true, ↓reduceIte, hq]
  have hne_sub : r + c k + c k ≠ r := by
    intro h
    have h2 : c k + c k = 0 := by
      have := congrArg (· - r) h
      simpa only [add_assoc, add_sub_cancel_left, sub_self] using this
    exact ht12 (by rw [ht1, ht2]; exact eq_of_sub_eq_zero (by
      have : r - c k - (r + c k) = -(c k + c k) := by ring
      rw [this, h2, neg_zero]))
  have h01 : setPair (modThreePred c r) i j (q 0) x₀ ≠ setPair (modThreePred c r) i j (q 1) x₀ := by
    rw [hval0, hval0, ht0, decide_eq_true rfl, decide_eq_false (ht0 ▸ ht01.symm)]; decide
  have h02 : setPair (modThreePred c r) i j (q 0) x₀ ≠ setPair (modThreePred c r) i j (q 2) x₀ := by
    rw [hval0, hval0, ht0, decide_eq_true rfl, decide_eq_false (ht0 ▸ ht02.symm)]; decide
  have h12 : setPair (modThreePred c r) i j (q 1) x₁ ≠ setPair (modThreePred c r) i j (q 2) x₁ := by
    rw [hval1, hval1, ht1, ht2, sub_add_cancel, decide_eq_true rfl,
      decide_eq_false hne_sub]; decide
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact ⟨x₀, h01⟩ | exact ⟨x₀, h02⟩ | exact ⟨x₀, h01.symm⟩
    | exact ⟨x₁, h12⟩ | exact ⟨x₀, h02.symm⟩ | exact ⟨x₁, h12.symm⟩

private def IsModThree {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ (c : Fin n → ZMod 3) (r : ZMod 3), (∀ i, c i ≠ 0) ∧ f = modThreePred c r

private theorem isModThree_insertNth {n : ℕ} {f : BooleanFunction (n + 1)} (hf : IsModThree f)
    (i : Fin (n + 1)) (b : Bool) :
    IsModThree (fun y : BitString n => f (Fin.insertNth i b y)) := by
  obtain ⟨c, r, hc, rfl⟩ := hf
  refine ⟨fun j => c (i.succAbove j), r - (if b then c i else 0), fun j => hc _, ?_⟩
  funext y
  simp only [modThreePred]
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  exact decide_eq_decide.2 eq_sub_iff_add_eq'.symm

private theorem two_mul_sub_three_le_cost_modThree_upToNeg {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1) (inv : Bool)
    (hC : ∀ x, C.eval fullInterpretation x 0 = (modThreePred c r x ^^ inv)) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_of_threeDistinctPair IsModThree
    (fun {_} hm {_} hf => by
      obtain ⟨_, _, hc', rfl⟩ := hf
      exact threeDistinctPair_modThreePred hm hc' _)
    (fun {_} _ {_} hf i b => isModThree_insertNth hf i b)
    hn ⟨c, r, hc, rfl⟩ C ⟨inv, hC⟩

/-- **Unconditional `2n - 3` binary-gate lower bound over `B₂`** [Schnorr1974] [Savage1998]:
every non-degenerate weighted mod-3 indicator (`MOD₃^r`) on `n ≥ 3` bits requires at least `2n - 3`
genuinely binary `B₂` gates (`binaryB2Cost`). -/
theorem two_mul_sub_three_le_cost_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modThreePred c r x) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_modThree_upToNeg hn hc r C false
    fun x => by simpa only [Bool.xor_false] using hC x

/-- **Unconditional `2n - 3` circuit-size lower bound over `B₂`** [Schnorr1974] [Savage1998]:
every non-degenerate weighted mod-3 indicator (`MOD₃^r`) on `n ≥ 3` bits requires at least `2n - 3`
`B₂` gates. -/
theorem two_mul_sub_three_le_size_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modThreePred c r x) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_modThree hn hc r C hC).trans (cost_binaryB2Cost_le_size C)

/-- The `B₂` circuit complexity of every non-degenerate weighted mod-3 indicator on `n ≥ 3` bits
is at least `2n - 3` [Schnorr1974] [Savage1998]. -/
theorem two_mul_sub_three_le_complexity_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3) :
    2 * n - 3 ≤ complexity (fullInterpretation (k := 2)) (single (modThreePred c r)) :=
  le_complexity_iff.2 fun C hC =>
    two_mul_sub_three_le_size_modThree hn hc r C fun x => congrFun (hC x) 0

/-- Canonical `modGate 3 n` (`#{i | x i = true} % 3 ≠ 0`) is the bitwise negation of
`modThreePred (fun _ => 1) 0`. -/
theorem modGate_three_eq_xor_modThreePred (n : ℕ) (x : BitString n) :
    modGate 3 n x = (modThreePred (fun _ => 1) 0 x ^^ true) := by
  have hsum : (∑ i : Fin n, if x i then (1 : ZMod 3) else 0) =
      (((Finset.univ.filter fun i : Fin n => x i = true).card : ℕ) : ZMod 3) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [modGate, modThreePred, hsum, Bool.xor_true]
  rw [← decide_not]
  exact decide_eq_decide.mpr
    (not_congr ((ZMod.natCast_eq_zero_iff _ 3).trans Nat.dvd_iff_mod_eq_zero).symm)

/-- **Unconditional `2n - 3` binary-gate lower bound over `B₂` for canonical `modGate 3`**
[Schnorr1974] [Savage1998]: every `B₂` circuit computing `Cslib.Circuits.Boolean.modGate 3 n` on
`n ≥ 3` bits uses at least `2n - 3` genuinely binary `B₂` gates (`binaryB2Cost`). -/
theorem two_mul_sub_three_le_cost_modGate_three {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modGate 3 n x) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_modThree_upToNeg hn (fun _ => one_ne_zero) 0 C true
    fun x => (hC x).trans (modGate_three_eq_xor_modThreePred n x)

/-- **Unconditional `2n - 3` circuit-size lower bound over `B₂` for canonical `modGate 3`**
[Schnorr1974] [Savage1998]: every `B₂` circuit computing `Cslib.Circuits.Boolean.modGate 3 n` on
`n ≥ 3` bits has size at least `2n - 3`. -/
theorem two_mul_sub_three_le_size_modGate_three {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modGate 3 n x) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_modGate_three hn C hC).trans (cost_binaryB2Cost_le_size C)

/-- The `B₂` circuit complexity of canonical `Cslib.Circuits.Boolean.modGate 3 n` (`n ≥ 3`) is at
least `2n - 3` [Schnorr1974] [Savage1998]. -/
theorem two_mul_sub_three_le_complexity_modGate_three {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 3 ≤ complexity (fullInterpretation (k := 2)) (single (modGate 3 n)) :=
  le_complexity_iff.2 fun C hC =>
    two_mul_sub_three_le_size_modGate_three hn C fun x => congrFun (hC x) 0

/-! ### Matching linear `B₂` upper bound for `MOD₃^r` (`≤ 4(n - 1) + 1`) -/

private def andOpB2 : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
private def norOpB2 : (fullSignature 2 Bool).Op := .fn fun v => !(v 0 || v 1)
private def notAndOpB2 : (fullSignature 2 Bool).Op := .fn fun v => !v 0 && v 1
private def andNotOpB2 : (fullSignature 2 Bool).Op := .fn fun v => v 0 && !v 1
private def notFstOpB2 : (fullSignature 2 Bool).Op := .fn fun v => !v 0

/-- 4-gate `B₂` mod-3 accumulator step: given `(a, b)` encoding `s ∈ ZMod 3` as
`(decide (s = 1), decide (s = 2))` and an input bit `x`, outputs `(a', b')` encoding
`s + (if x then 1 else 0)`. -/
private def appendModThreeStep {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (a b x : Wire n g) :
    Program (fullSignature 2 Bool) n (g + 4) × Wire n (g + 4) × Wire n (g + 4) :=
  let p1 := p.gate ⟨xorOpB2, ![a, b]⟩
  let p2 := p1.gate ⟨xorOpB2, ![a.castSucc, x.castSucc]⟩
  let p3 := p2.gate ⟨notAndOpB2, ![b.castSucc.castSucc, .gate (Fin.last (g + 1))]⟩
  let p4 := p3.gate ⟨andNotOpB2, ![.gate (Fin.last g).castSucc.castSucc,
    .gate (Fin.last (g + 1)).castSucc]⟩
  (p4, .gate (Fin.last (g + 2)).castSucc, .gate (Fin.last (g + 3)))

private theorem trace_appendModThreeStep {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (a b x : Wire n g) (v : BitString n) (s : ZMod 3)
    (ha : p.trace fullInterpretation v a = decide (s = 1))
    (hb : p.trace fullInterpretation v b = decide (s = 2)) :
    let res := appendModThreeStep p a b x
    res.1.trace fullInterpretation v res.2.1 =
        decide (s + (if p.trace fullInterpretation v x then 1 else 0) = 1) ∧
      res.1.trace fullInterpretation v res.2.2 =
        decide (s + (if p.trace fullInterpretation v x then 1 else 0) = 2) := by
  dsimp only [appendModThreeStep]
  simp only [trace_gate_castSucc_gate, Program.trace_gate_castSucc, xorOpB2, notAndOpB2,
    andNotOpB2, trace_gate_binOp, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
  cases p.trace fullInterpretation v x <;> fin_cases s <;> decide

private def modThreeAccProgram {n : ℕ} :
    (k : ℕ) → k + 1 < n →
      Program (fullSignature 2 Bool) n (2 + 4 * k) × Wire n (2 + 4 * k) × Wire n (2 + 4 * k)
  | 0, hk =>
    let p1 := Program.empty.gate ⟨xorOpB2, ![.input ⟨0, by omega⟩, .input ⟨1, hk⟩]⟩
    let p2 := p1.gate ⟨andOpB2, ![.input ⟨0, by omega⟩, .input ⟨1, hk⟩]⟩
    (p2, .gate ⟨0, by decide⟩, .gate ⟨1, by decide⟩)
  | k + 1, hk =>
    let prev := modThreeAccProgram k (by omega)
    appendModThreeStep prev.1 prev.2.1 prev.2.2 (.input ⟨k + 2, hk⟩)

private theorem trace_modThreeAccProgram {n : ℕ} (k : ℕ) (hk : k + 1 < n) (x : BitString n) :
    let res := modThreeAccProgram k hk
    res.1.trace fullInterpretation x res.2.1 =
        decide ((∑ i ∈ Iic ⟨k + 1, hk⟩, if x i then (1 : ZMod 3) else 0) = 1) ∧
      res.1.trace fullInterpretation x res.2.2 =
        decide ((∑ i ∈ Iic ⟨k + 1, hk⟩, if x i then (1 : ZMod 3) else 0) = 2) := by
  induction k with
  | zero =>
    have hIic : Iic (⟨1, hk⟩ : Fin n) = {⟨0, by omega⟩, ⟨1, hk⟩} := by
      ext i
      simp only [mem_Iic, mem_insert, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have hsum : (∑ i ∈ Iic (⟨1, hk⟩ : Fin n), if x i then (1 : ZMod 3) else 0) =
        (if x ⟨0, by omega⟩ then (1 : ZMod 3) else 0) + (if x ⟨1, hk⟩ then 1 else 0) := by
      rw [hIic, sum_pair (by simp [Fin.ext_iff])]
    dsimp only [modThreeAccProgram]
    change (((Program.empty.gate _).gate _).trace fullInterpretation x
        (Wire.castSucc (.gate (Fin.last 0))) = _ ∧
      ((Program.empty.gate _).gate _).trace fullInterpretation x (.gate (Fin.last 1)) = _)
    simp only [Program.trace_gate_castSucc, xorOpB2, andOpB2, trace_gate_binOp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace_input, hsum]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, hk⟩ <;> decide
  | succ k ih =>
    have hIic : Iic (⟨k + 2, hk⟩ : Fin n) = insert ⟨k + 2, hk⟩ (Iic ⟨k + 1, by omega⟩) := by
      ext i
      simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hsum : (∑ i ∈ Iic (⟨k + 2, hk⟩ : Fin n), if x i then (1 : ZMod 3) else 0) =
        (∑ i ∈ Iic (⟨k + 1, by omega⟩ : Fin n), if x i then (1 : ZMod 3) else 0) +
          (if x ⟨k + 2, hk⟩ then 1 else 0) := by
      rw [hIic, sum_insert (by simp [Fin.le_def]), add_comm]
    obtain ⟨ha, hb⟩ := ih (by omega)
    dsimp only [modThreeAccProgram]
    rw [hsum]
    exact trace_appendModThreeStep _ _ _ (.input ⟨k + 2, hk⟩) x _ ha hb

private theorem exists_circuit_b2_modThree_one (r : ZMod 3) :
    ∃ C : Circuit (fullSignature 2 Bool) 1 1,
      C.size ≤ 1 ∧ ∀ x, C.eval fullInterpretation x 0 = modThreePred (fun _ => 1) r x := by
  fin_cases r
  · refine ⟨⟨Program.empty.gate ⟨notFstOpB2, ![.input 0, .input 0]⟩,
      fun _ => .gate (Fin.last 0)⟩, le_rfl, fun x => ?_⟩
    dsimp only [Circuit.eval, comp_apply, modThreePred]
    rw [Fin.sum_univ_one]
    simp only [notFstOpB2, trace_gate_binOp, Matrix.cons_val_zero, Program.trace_input]
    cases x 0 <;> decide
  · refine ⟨⟨Program.empty, fun _ => .input 0⟩, Nat.zero_le 1, fun x => ?_⟩
    dsimp only [Circuit.eval, comp_apply, modThreePred]
    rw [Program.trace_input, Fin.sum_univ_one]
    cases x 0 <;> decide
  · refine ⟨⟨Program.empty.gate ⟨.con false, Fin.elim0⟩, fun _ => .gate (Fin.last 0)⟩,
      le_rfl, fun x => ?_⟩
    dsimp only [Circuit.eval, comp_apply, modThreePred]
    rw [Program.trace_gate_last, Fin.sum_univ_one]
    simp only [fullInterpretation]
    cases x 0 <;> decide

/-- Matching linear `B₂` upper bound for `MOD₃^r`: for every `n : ℕ` and `r : ZMod 3`,
`modThreePred (fun _ => 1) r` is computed by a `B₂` circuit of size at most `4 * (n - 1) + 1`
(which is `4 * n - 3 ≤ 4 * n` for all `n ≥ 1`, and `≤ 1` for `n ≤ 1`). -/
theorem exists_circuit_b2_modThree_le (n : ℕ) (r : ZMod 3) :
    ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.size ≤ 4 * (n - 1) + 1 ∧
      ∀ x, C.eval fullInterpretation x 0 = modThreePred (fun _ => 1) r x := by
  match n with
  | 0 =>
    refine ⟨⟨Program.empty.gate ⟨.con (decide ((0 : ZMod 3) = r)), Fin.elim0⟩,
      fun _ => .gate (Fin.last 0)⟩, le_rfl, fun x => ?_⟩
    dsimp only [Circuit.eval, comp_apply, modThreePred]
    rw [Program.trace_gate_last]
    simp [fullInterpretation]
  | 1 => exact exists_circuit_b2_modThree_one r
  | k + 2 =>
    let acc := modThreeAccProgram k (by omega : k + 1 < k + 2)
    have hacc : ∀ x : BitString (k + 2),
        acc.1.trace fullInterpretation x acc.2.1 =
          decide ((∑ i : Fin (k + 2), if x i then (1 : ZMod 3) else 0) = 1) ∧
        acc.1.trace fullInterpretation x acc.2.2 =
          decide ((∑ i : Fin (k + 2), if x i then (1 : ZMod 3) else 0) = 2) := fun x => by
      have h := trace_modThreeAccProgram k (by omega : k + 1 < k + 2) x
      rwa [show Iic (⟨k + 1, by omega⟩ : Fin (k + 2)) = Finset.univ from Iic_top] at h
    fin_cases r
    · refine ⟨⟨acc.1.gate ⟨norOpB2, ![acc.2.1, acc.2.2]⟩, fun _ => .gate (Fin.last _)⟩,
        by change 2 + 4 * k + 1 ≤ 4 * (k + 2 - 1) + 1; omega, fun x => ?_⟩
      obtain ⟨h1, h2⟩ := hacc x
      simp only [Circuit.eval, comp_apply, norOpB2, trace_gate_binOp, Matrix.cons_val_zero,
        Matrix.cons_val_one, h1, h2, modThreePred]
      generalize (∑ i : Fin (k + 2), if x i then (1 : ZMod 3) else 0) = s
      fin_cases s <;> decide
    · refine ⟨⟨acc.1, fun _ => acc.2.1⟩,
        by change 2 + 4 * k ≤ 4 * (k + 2 - 1) + 1; omega, fun x => (hacc x).1⟩
    · refine ⟨⟨acc.1, fun _ => acc.2.2⟩,
        by change 2 + 4 * k ≤ 4 * (k + 2 - 1) + 1; omega, fun x => (hacc x).2⟩

end Cslib.Circuits.Boolean
