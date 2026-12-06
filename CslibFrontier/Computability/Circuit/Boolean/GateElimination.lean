/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Parity
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Computability.Circuit.Program
public import Mathlib.Logic.Relation

/-!
# Gate elimination: generic layer and De Morgan parity bound `3 (n - 1)`

A De Morgan circuit computing the parity of `n` bits has at least `3 (n - 1)` AND and OR gates,
however many negations and constants it uses (`three_mul_le_cost_of_computes_parity`). This is
Schnorr's bound [Schnorr1974], [Jukna, Section 1.6][Jukna2012]. It is attained by chaining
`x ⊕ y = (x ∨ y) ∧ ¬(x ∧ y)`, which spends three binary gates on each bit after the first
(`exists_computes_parity`), so `3 (n - 1)` is the exact count (`isLeast_cost_parity`). It is the
prototypical *gate-elimination* argument: fixing one bit suitably makes three binary gates
superfluous and leaves the parity of the other bits, possibly negated.

The proof does not rewrite circuits. Over any Boolean basis `(σ, I)` with a `{0, 1}`-valued binary
gate cost `cost : σ.Op → ℕ`, for a restriction (partial assignment) `ρ` it counts the
*nonredundant* gates: cost-`1` gates whose function, once the bits fixed by `ρ` are hardwired, is
neither constant, nor a literal, nor one of its arguments up to negation
(`GateElimination.NonRedundant`). Fixing more bits never makes a redundant gate nonredundant
(`GateElimination.nonRedundant_update_subset`), and the number of nonredundant gates bounds the
binary-gate cost `p.cost cost` (`GateElimination.card_nonRedundant_le`). This generic layer is
instantiated here at De Morgan (`interpretation`, `binaryCost`) and in
`FullBinaryGateElimination.lean` at the full binary basis `B₂` (`fullInterpretation`,
`SemiCircuit.binaryB2Cost`).

The De Morgan step follows Schnorr. Consider the nonredundant gates from which a chain of
nonredundant gates, negations and gates that compute one of their arguments up to negation leads to
the output. The first of them reads two different bits `xᵢ` and `xⱼ`, each of which, suitably fixed,
makes it constant. Another of them reads `xᵢ`: otherwise fixing `xⱼ` would make the output ignore
`xᵢ`. Fixing `xᵢ` then makes three of them redundant: the first gate, the other reader of `xᵢ`, and
a gate reading the first one, or reading the other reader of `xᵢ` if that is the same gate.

## Main definitions

* `Cslib.Circuits.Boolean.GateElimination.EqUpToNeg`,
  `Cslib.Circuits.Boolean.GateElimination.IsConstOrLiteral`: equality of Boolean functions up to
  negation, and functions that are constant or a literal.
* `Cslib.Circuits.Boolean.GateElimination.lineFunction`,
  `Cslib.Circuits.Boolean.GateElimination.restricted`: the function of a line and of a wire under a
  restriction, parameterized by any Boolean basis `(σ, I)`.
* `Cslib.Circuits.Boolean.GateElimination.NonRedundant`,
  `Cslib.Circuits.Boolean.GateElimination.nonRedundant`: the predicate and finite set of
  nonredundant cost-`1` gates under a restriction.
* `Cslib.Circuits.Boolean.GateElimination.Feeds`,
  `Cslib.Circuits.Boolean.GateElimination.Effective`: wires feeding an output through nonredundant
  or negation/copy gates.

## Main results

* `Cslib.Circuits.Boolean.GateElimination.card_nonRedundant_le`,
  `Cslib.Circuits.Boolean.GateElimination.nonRedundant_update_subset`,
  `Cslib.Circuits.Boolean.GateElimination.exists_first`: basis-generic nonredundant-gate counting,
  monotonicity under restriction, and first effective nonredundant gate.
* `Cslib.Circuits.Boolean.three_mul_le_cost_of_computes_parity`: a De Morgan circuit computing the
  parity of `n` bits has at least `3 (n - 1)` AND and OR gates.
* `Cslib.Circuits.Boolean.isLeast_cost_parity`: and some circuit has exactly that many.
* `Cslib.Circuits.Boolean.three_mul_le_size_of_computes_parity`,
  `Cslib.Circuits.Boolean.three_mul_le_complexity_parity`: the De Morgan circuit complexity of
  parity is at least `3 (n - 1)`.

## References

* [C.-P. Schnorr, *Zwei lineare untere Schranken für die Komplexität Boolescher
  Funktionen*][Schnorr1974]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Function Relation BitString

variable {n g : ℕ}

namespace GateElimination

/-! ### Constants, literals and negations -/

section Functions

variable {φ ψ χ : BooleanFunction n} {i : Fin n}

/-- `φ` is `ψ` or its negation. -/
def EqUpToNeg (φ ψ : BooleanFunction n) : Prop :=
  ∃ c, ∀ x, φ x = (ψ x ^^ c)

/-- `φ` is constant or a literal. -/
def IsConstOrLiteral (φ : BooleanFunction n) : Prop :=
  IsConst φ ∨ ∃ i, EqUpToNeg φ (· i)

/-- Every Boolean function is equal to itself up to negation. -/
@[refl] theorem EqUpToNeg.refl (φ : BooleanFunction n) : EqUpToNeg φ φ :=
  ⟨false, fun _ => (Bool.xor_false _).symm⟩

/-- Equality up to negation is symmetric. -/
@[symm] theorem EqUpToNeg.symm (h : EqUpToNeg φ ψ) : EqUpToNeg ψ φ :=
  h.imp fun c h x => by rw [h x, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Equality up to negation is transitive. -/
@[trans] theorem EqUpToNeg.trans (h₁ : EqUpToNeg φ ψ) (h₂ : EqUpToNeg ψ χ) : EqUpToNeg φ χ :=
  h₁.elim fun c h₁ => h₂.elim fun d h₂ =>
    ⟨d ^^ c, fun x => by rw [h₁ x, h₂ x, Bool.xor_assoc]⟩

private theorem EqUpToNeg.isConst (h : EqUpToNeg φ ψ) (hψ : IsConst ψ) : IsConst φ :=
  h.elim fun _ h x y => by rw [h, h, hψ x y]

/-- Equality up to negation preserves being constant or a literal. -/
theorem EqUpToNeg.isConstOrLiteral (h : EqUpToNeg φ ψ) (hψ : IsConstOrLiteral ψ) :
    IsConstOrLiteral φ :=
  hψ.imp h.isConst fun ⟨i, hi⟩ => ⟨i, h.trans hi⟩

/-- Equality up to negation preserves depending only on a set of coordinates. -/
theorem EqUpToNeg.dependsOn {s : Set (Fin n)} (h : EqUpToNeg φ ψ) (hψ : DependsOn ψ s) :
    DependsOn φ s :=
  h.elim fun _ h x y hxy => by rw [h, h, hψ hxy]

/-- Equality up to negation is preserved under precomposition. -/
theorem EqUpToNeg.comp_right (h : EqUpToNeg φ ψ) (f : BitString n → BitString n) :
    EqUpToNeg (φ ∘ f) (ψ ∘ f) :=
  h.imp fun _ h _ => h _

private theorem isConstOrLiteral_literal (i : Fin n) :
    IsConstOrLiteral fun x : BitString n => x i :=
  Or.inr ⟨i, EqUpToNeg.refl _⟩

/-- A function of bit `i` alone is constant or a literal. -/
theorem isConstOrLiteral_of_eq_comp (f : Bool → Bool) (h : ∀ x, φ x = f (x i)) :
    IsConstOrLiteral φ := by
  cases h0 : f false <;> cases h1 : f true
  · exact Or.inl fun x y => by rw [h, h]; cases x i <;> cases y i <;> simp [h0, h1]
  · exact Or.inr ⟨i, false, fun x => by simp only [h]; cases x i <;> simp [h0, h1]⟩
  · exact Or.inr ⟨i, true, fun x => by simp only [h]; cases x i <;> simp [h0, h1]⟩
  · exact Or.inl fun x y => by rw [h, h]; cases x i <;> cases y i <;> simp [h0, h1]

private theorem IsConstOrLiteral.comp_fill (h : IsConstOrLiteral φ)
    (ρ : PartialAssignment (Fin n)) :
    IsConstOrLiteral (φ ∘ ρ.fill) := by
  rcases h with h | ⟨i, c, h⟩
  · exact Or.inl fun x y => h _ _
  · cases hi : ρ i with
    | none => exact Or.inr ⟨i, c, fun x => by simp [h, hi]⟩
    | some b => exact Or.inl fun x y => by simp [h, hi]

private theorem IsConstOrLiteral.eqUpToNeg_or_dependsOn (h : IsConstOrLiteral φ) (i : Fin n) :
    EqUpToNeg φ (· i) ∨ DependsOn φ {i}ᶜ := by
  rcases h with h | ⟨u, hu⟩
  · exact Or.inr fun x y _ => h x y
  · by_cases hui : u = i
    · exact Or.inl (hui ▸ hu)
    · exact Or.inr (hu.dependsOn fun x y hxy => hxy u (by simpa using hui))

/-- The parity of at least two bits (possibly negated) is neither constant nor a literal. -/
theorem not_isConstOrLiteral_parityOn {s : Finset (Fin n)} (hs : 2 ≤ #s) (c : Bool) :
    ¬IsConstOrLiteral fun x => c ^^ parityOn s x := by
  rintro (h | ⟨u, hu⟩)
  · exact not_isConst_parityOn (card_pos.1 (by omega)) c h
  · obtain ⟨v, hv, hvu⟩ := exists_mem_ne hs u
    exact not_dependsOn_parityOn hv c (hu.dependsOn fun x y hxy => hxy u (by simpa using hvu.symm))

end Functions

/-! ### Basis-generic restricted programs, nonredundant gates, and effective wires -/

section Generic

variable {σ : Signature} (I : Interpretation σ Bool) (cost : σ.Op → ℕ)

/-- The Boolean function computed by a line `ℓ` under interpretation `I`, given the wire functions
`G`. -/
def lineFunction (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n) : BooleanFunction n :=
  fun x => I ℓ.op fun s => G (ℓ.wires s) x

private theorem isConst_of_forall_isConst (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n)
    (h : ∀ s, IsConst (G (ℓ.wires s))) : IsConst (lineFunction I ℓ G) :=
  fun x y => congrArg (I ℓ.op) (funext fun s => h s x y)

/-- A gate whose arguments depend only on `S` depends only on `S`. -/
theorem dependsOn_of_forall_dependsOn (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n)
    {S : Set (Fin n)} (h : ∀ s, DependsOn (G (ℓ.wires s)) S) :
    DependsOn (lineFunction I ℓ G) S :=
  fun _ _ hxy => congrArg (I ℓ.op) (funext fun s => h s hxy)

/-- The function computed at wire `w` under `I` once the bits fixed by `ρ` are hardwired. -/
def restricted (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (w : Wire n g) :
    BooleanFunction n :=
  p.wireFunction I w ∘ ρ.fill

/-- The restricted function at gate `k` applies the operation of line `k` to the restricted
functions of its input wires. -/
theorem restricted_gate_apply (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (k : Fin g)
    (x : BitString n) :
    restricted I p ρ (.gate k) x =
      I (p.lines k).op fun s => restricted I p ρ ((p.lines k).wires s) x := by
  rw [restricted, comp_apply, Program.wireFunction_gate, Program.gateFunction_apply, ← p.lines_eval]
  rfl

/-- The restricted function at gate `k` is `lineFunction` of line `k`. -/
theorem restricted_gate (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (k : Fin g) :
    restricted I p ρ (.gate k) = lineFunction I (p.lines k) (restricted I p ρ) :=
  funext (restricted_gate_apply I p ρ k)

/-- An input wire under a restriction computes a constant or a literal. -/
theorem isConstOrLiteral_restricted_input (p : Program σ n g) (ρ : PartialAssignment (Fin n))
    (i : Fin n) : IsConstOrLiteral (restricted I p ρ (.input i)) :=
  (isConstOrLiteral_literal i).comp_fill ρ

/-- Fixing one more free bit is restricting the restricted function. -/
theorem restricted_update {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {i : Fin n}
    (hi : ρ i = none) (b : Bool) (w : Wire n g) :
    restricted I p (update ρ i (some b)) w =
      restricted I p ρ w ∘ PartialAssignment.fill (update ρ i (some b)) :=
  funext fun _ => by simp only [restricted, comp_apply, PartialAssignment.fill_fill_update hi]

/-- Changing a coordinate already fixed by `ρ` does not change `restricted I p ρ w`. -/
theorem restricted_update_of_ne_none {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {i : Fin n}
    (hi : ρ i ≠ none) (w : Wire n g) (x : BitString n) (c : Bool) :
    restricted I p ρ w (update x i c) = restricted I p ρ w x := by
  simp only [restricted, comp_apply, PartialAssignment.fill_update_of_ne_none hi]

private theorem isConst_update_of_eqUpToNeg {p : Program σ n g} {ρ : PartialAssignment (Fin n)}
    {i : Fin n} (hi : ρ i = none) (a : Bool) {w w' : Wire n g}
    (h : EqUpToNeg (restricted I p ρ w) (restricted I p ρ w'))
    (hc : IsConst (restricted I p (update ρ i (some a)) w')) :
    IsConst (restricted I p (update ρ i (some a)) w) := by
  rw [restricted_update I hi] at hc ⊢
  exact (h.comp_right _).isConst hc

/-- Fixing a free bit makes any wire equal to that bit (up to negation) constant. -/
theorem isConst_update_of_eqUpToNeg_bit {p : Program σ n g} {ρ : PartialAssignment (Fin n)}
    {i : Fin n} (hi : ρ i = none) (a : Bool) {w : Wire n g}
    (h : EqUpToNeg (restricted I p ρ w) (· i)) :
    IsConst (restricted I p (update ρ i (some a)) w) := by
  obtain ⟨e, he⟩ := h
  exact IsConst.of_forall_eq (a ^^ e) fun x => by
    simp only [restricted_update I hi, comp_apply, he,
      PartialAssignment.fill_of_eq_some (update_self ..)]

/-- Fixing a free bit of the parity of all free bits leaves the parity of the others, possibly
negated. -/
theorem restricted_update_of_parity {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {i : Fin n}
    {o : Wire n g} (hi : ρ i = none) (b : Bool) {c : Bool}
    (ho : ∀ x, restricted I p ρ o x = (c ^^ parityOn ρ.free x)) (x : BitString n) :
    restricted I p (update ρ i (some b)) o x =
      ((c ^^ b) ^^ parityOn (PartialAssignment.free (update ρ i (some b))) x) := by
  rw [restricted_update I hi, comp_apply, ho,
    parityOn_eq_xor_erase (PartialAssignment.mem_free.2 hi), PartialAssignment.free_update,
    PartialAssignment.fill_of_eq_some (update_self ..), Bool.xor_assoc]
  congr 2
  exact parityOn_congr fun j hj => PartialAssignment.fill_of_eq_none
    ((update_of_ne (mem_erase.1 hj).1 _ _).trans (PartialAssignment.mem_free.1 (mem_erase.1 hj).2))
    x

/-- Gate `k` is a *nonredundant* cost-`1` gate under restriction `ρ`: a gate with `cost = 1` whose
restricted function is neither constant, nor a literal, nor one of its arguments up to negation. -/
def NonRedundant (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (k : Fin g) : Prop :=
  cost (p.lines k).op = 1 ∧ ¬IsConstOrLiteral (restricted I p ρ (.gate k)) ∧
    ∀ s, ¬EqUpToNeg (restricted I p ρ (.gate k)) (restricted I p ρ ((p.lines k).wires s))

open scoped Classical in
/-- The finite set of nonredundant cost-`1` gates of `p` under `ρ`. -/
noncomputable def nonRedundant (p : Program σ n g) (ρ : PartialAssignment (Fin n)) :
    Finset (Fin g) :=
  {k | NonRedundant I cost p ρ k}

/-- Membership in `nonRedundant I cost p ρ` is `NonRedundant I cost p ρ`. -/
@[simp] theorem mem_nonRedundant {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {k : Fin g} :
    k ∈ nonRedundant I cost p ρ ↔ NonRedundant I cost p ρ k := by
  simp [nonRedundant]

/-- When `cost` is `{0, 1}`-valued, the number of nonredundant gates is at most `p.cost cost`. -/
theorem card_nonRedundant_le (hcost : ∀ op, cost op ≤ 1) (p : Program σ n g)
    (ρ : PartialAssignment (Fin n)) :
    #(nonRedundant I cost p ρ) ≤ p.cost cost := by
  rw [Program.cost_eq_sum]
  have hsum : ∑ k : Fin g, cost (p.lines k).op =
      ∑ k : Fin g, if cost (p.lines k).op = 1 then 1 else 0 :=
    Finset.sum_congr rfl fun k _ => by
      have hle := hcost (p.lines k).op
      split_ifs <;> omega
  rw [hsum, ← card_filter]
  exact card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, (mem_nonRedundant I cost).1 hk |>.1⟩

/-- Fixing one more bit only makes gates redundant. -/
theorem nonRedundant_update_subset {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {i : Fin n}
    (hi : ρ i = none) (b : Bool) :
    nonRedundant I cost p (update ρ i (some b)) ⊆ nonRedundant I cost p ρ := by
  intro k hk
  obtain ⟨hb, ht, hs⟩ := (mem_nonRedundant I cost).1 hk
  refine (mem_nonRedundant I cost).2 ⟨hb,
    fun h => ht (restricted_update I hi b (.gate k) ▸ h.comp_fill _), fun s h => hs s ?_⟩
  rw [restricted_update I hi, restricted_update I hi]
  exact h.comp_right _

/-- A gate that is not nonredundant computes a constant, a literal, or one of its arguments up to
negation, provided every cost-`≠ 1` gate computes a constant or one of its arguments up to
negation. -/
theorem isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant {p : Program σ n g}
    {ρ : PartialAssignment (Fin n)} {k : Fin g}
    (hzero : ∀ (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n), cost ℓ.op ≠ 1 →
      IsConst (lineFunction I ℓ G) ∨ ∃ s, EqUpToNeg (lineFunction I ℓ G) (G (ℓ.wires s)))
    (hk : ¬NonRedundant I cost p ρ k) :
    IsConstOrLiteral (restricted I p ρ (.gate k)) ∨
      ∃ s, EqUpToNeg (restricted I p ρ (.gate k)) (restricted I p ρ ((p.lines k).wires s)) := by
  by_cases hb : cost (p.lines k).op = 1
  · simp only [NonRedundant, hb, true_and, not_and, not_forall, not_not] at hk
    exact (Classical.em _).imp_right hk
  · exact (restricted_gate I p ρ k ▸ hzero (p.lines k) (restricted I p ρ) hb).imp_left Or.inl

/-- A gate with a constant argument is redundant whenever every cost-`1` gate with a constant
argument computes a constant or one of its arguments up to negation. -/
theorem not_nonRedundant_of_isConst_wires {p : Program σ n g} {ρ : PartialAssignment (Fin n)}
    {k : Fin g} {s : Fin (σ.Arity (p.lines k).op)}
    (harg : ∀ (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n) (t : Fin (σ.Arity ℓ.op)),
      cost ℓ.op = 1 → IsConst (G (ℓ.wires t)) →
      IsConst (lineFunction I ℓ G) ∨ ∃ u, EqUpToNeg (lineFunction I ℓ G) (G (ℓ.wires u)))
    (h : IsConst (restricted I p ρ ((p.lines k).wires s))) : ¬NonRedundant I cost p ρ k := by
  rintro ⟨hb, hnt, hns⟩
  rcases restricted_gate I p ρ k ▸ harg (p.lines k) (restricted I p ρ) s hb h with hc | ⟨t, ht⟩
  · exact hnt (Or.inl hc)
  · exact hns t ht

/-- Under `ρ`, wire `v` feeds wire `w` when `w` is a gate that reads `v` and is nonredundant or
computes `v` up to negation. -/
def Feeds (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (v w : Wire n g) : Prop :=
  ∃ k s, w = .gate k ∧ v = (p.lines k).wires s ∧
    (NonRedundant I cost p ρ k ∨
      EqUpToNeg (restricted I p ρ (.gate k)) (restricted I p ρ v))

/-- The wires from which a chain of `Feeds` leads to `o`. This over-approximates the wires whose
value matters to `o`. -/
def Effective (p : Program σ n g) (ρ : PartialAssignment (Fin n)) (o v : Wire n g) : Prop :=
  ReflTransGen (Feeds I cost p ρ) v o

/-- Every wire is effective for itself. -/
theorem Effective.self {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g} :
    Effective I cost p ρ o o :=
  ReflTransGen.refl

/-- An argument wire feeding an effective gate is effective. -/
theorem Effective.arg {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g}
    {k : Fin g} (hk : Effective I cost p ρ o (.gate k)) {s : Fin (σ.Arity (p.lines k).op)}
    (h : NonRedundant I cost p ρ k ∨
      EqUpToNeg (restricted I p ρ (.gate k)) (restricted I p ρ ((p.lines k).wires s))) :
    Effective I cost p ρ o ((p.lines k).wires s) :=
  ReflTransGen.head ⟨k, s, rfl, rfl, h⟩ hk

private theorem Effective.eqUpToNeg_or_exists {p : Program σ n g} {ρ : PartialAssignment (Fin n)}
    {o v : Wire n g} (h : Effective I cost p ρ o v) :
    EqUpToNeg (restricted I p ρ o) (restricted I p ρ v) ∨
      ∃ k, NonRedundant I cost p ρ k ∧ Effective I cost p ρ o (.gate k) ∧
        ∃ s, EqUpToNeg (restricted I p ρ ((p.lines k).wires s)) (restricted I p ρ v) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Or.inl (EqUpToNeg.refl _)
  | head hfeeds hrest ih =>
    obtain ⟨k, s, rfl, rfl, hk⟩ := hfeeds
    rcases hk with hk | hk
    · exact Or.inr ⟨k, hk, hrest, s, EqUpToNeg.refl _⟩
    · rcases ih with ih | ⟨k', hk', hk'e, s', ih⟩
      · exact Or.inl (ih.trans hk)
      · exact Or.inr ⟨k', hk', hk'e, s', ih.trans hk⟩

private theorem Effective.isConstOrLiteral {p : Program σ n g} {ρ : PartialAssignment (Fin n)}
    {o v : Wire n g}
    (hzero : ∀ (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n), cost ℓ.op ≠ 1 →
      IsConst (lineFunction I ℓ G) ∨ ∃ s, EqUpToNeg (lineFunction I ℓ G) (G (ℓ.wires s)))
    (hv : Effective I cost p ρ o v)
    (hlow : ∀ k, NonRedundant I cost p ρ k → Effective I cost p ρ o (.gate k) →
      ∀ j, v = .gate j → j < k) :
    IsConstOrLiteral (restricted I p ρ v) := by
  induction v using p.wire_induction with
  | input i => exact isConstOrLiteral_restricted_input I p ρ i
  | gate k ih =>
    have hk : ¬NonRedundant I cost p ρ k := fun hk => lt_irrefl k (hlow k hk hv k rfl)
    rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant I cost hzero hk with h | ⟨s, h⟩
    · exact h
    · exact h.isConstOrLiteral (ih s (hv.arg I cost (Or.inr h)) fun k' hk' he j hj =>
        (p.lt_of_lines_wires_eq_gate k s j hj).trans (hlow k' hk' he k rfl))

/-- The first nonredundant gate that may matter to `o` reads constants or literals. -/
theorem exists_first {p : Program σ n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g}
    (hzero : ∀ (ℓ : Line σ n g) (G : Wire n g → BooleanFunction n), cost ℓ.op ≠ 1 →
      IsConst (lineFunction I ℓ G) ∨ ∃ s, EqUpToNeg (lineFunction I ℓ G) (G (ℓ.wires s)))
    (hF : ¬IsConstOrLiteral (restricted I p ρ o)) :
    ∃ k₀, NonRedundant I cost p ρ k₀ ∧ Effective I cost p ρ o (.gate k₀) ∧
      ∀ s, IsConstOrLiteral (restricted I p ρ ((p.lines k₀).wires s)) := by
  by_cases hne : ∃ k, NonRedundant I cost p ρ k ∧ Effective I cost p ρ o (.gate k)
  · obtain ⟨k₀, ⟨hN, hE⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
      {k | NonRedundant I cost p ρ k ∧ Effective I cost p ρ o (.gate k)} hne
    refine ⟨k₀, hN, hE, fun s =>
      (hE.arg I cost (Or.inl hN)).isConstOrLiteral I cost hzero fun k hk he j hj => ?_⟩
    exact (p.lt_of_lines_wires_eq_gate k₀ s j hj).trans_le (not_lt.1 (hmin k ⟨hk, he⟩))
  · push Not at hne
    exact absurd
      ((Effective.self I cost).isConstOrLiteral I cost hzero fun k hk he => absurd he (hne k hk))
      hF

end Generic

/-! ### De Morgan gates and Schnorr's `3 (n - 1)` parity lower bound -/

section DeMorgan

private theorem binaryCost_le_one (op : Op) : binaryCost op ≤ 1 := by
  cases op <;> simp [binaryCost]

private theorem binaryCost_eq_one_iff {op : Op} : binaryCost op = 1 ↔ op.IsBinary := by
  cases op <;> simp [binaryCost, Op.IsBinary]

private theorem fin_two : ∀ s : Fin (signature.Arity Op.and), s = 0 ∨ s = 1 := by
  decide

private theorem deMorgan_zero (ℓ : Line signature n g) (G : Wire n g → BooleanFunction n)
    (h : binaryCost ℓ.op ≠ 1) :
    IsConst (lineFunction interpretation ℓ G) ∨
      ∃ s, EqUpToNeg (lineFunction interpretation ℓ G) (G (ℓ.wires s)) := by
  obtain ⟨op, wires⟩ := ℓ
  cases op with
  | const c => exact Or.inl fun _ _ => rfl
  | not => exact Or.inr ⟨0, true, fun x => (Bool.xor_true _).symm⟩
  | and => exact absurd rfl h
  | or => exact absurd rfl h

private theorem deMorgan_const_arg (ℓ : Line signature n g) (G : Wire n g → BooleanFunction n)
    (s : Fin (signature.Arity ℓ.op)) (h : binaryCost ℓ.op = 1) (hs : IsConst (G (ℓ.wires s))) :
    IsConst (lineFunction interpretation ℓ G) ∨
      ∃ t, EqUpToNeg (lineFunction interpretation ℓ G) (G (ℓ.wires t)) := by
  obtain ⟨op, wires⟩ := ℓ
  obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.1 hs
  rcases Op.isBinary_iff.1 (binaryCost_eq_one_iff.1 h) with rfl | rfl <;>
    rcases fin_two s with rfl | rfl <;>
    simp only at hc <;> cases c <;>
  first
  | (refine Or.inr ⟨0, false, fun x => ?_⟩; simp [lineFunction, interpretation, hc]; done)
  | (refine Or.inr ⟨1, false, fun x => ?_⟩; simp [lineFunction, interpretation, hc])

private theorem exists_two_literals (ℓ : Line signature n g) (G : Wire n g → BooleanFunction n)
    (h : binaryCost ℓ.op = 1) (hG : ∀ s, IsConstOrLiteral (G (ℓ.wires s)))
    (hℓ : ¬IsConstOrLiteral (lineFunction interpretation ℓ G))
    (hs : ∀ s, ¬EqUpToNeg (lineFunction interpretation ℓ G) (G (ℓ.wires s))) :
    ∃ s i j, i ≠ j ∧ EqUpToNeg (G (ℓ.wires s)) (· i) ∧
      (∃ a d, ∀ x, x i = a → lineFunction interpretation ℓ G x = d) ∧
        ∃ b d, ∀ x, x j = b → lineFunction interpretation ℓ G x = d := by
  have lit : ∀ s, ∃ i, EqUpToNeg (G (ℓ.wires s)) (· i) := fun s =>
    (hG s).resolve_left fun hc => by
      rcases deMorgan_const_arg ℓ G s h hc with hcon | ⟨t, ht⟩
      · exact hℓ (Or.inl hcon)
      · exact hs t ht
  obtain ⟨op, wires⟩ := ℓ
  rcases Op.isBinary_iff.1 (binaryCost_eq_one_iff.1 h) with rfl | rfl
  · obtain ⟨i, c, hi⟩ := lit 0
    obtain ⟨j, d, hj⟩ := lit 1
    refine ⟨0, i, j, fun he => hℓ (isConstOrLiteral_of_eq_comp (i := i)
      (fun t => (t ^^ c) && (t ^^ d)) fun x => by
        simp only [lineFunction, interpretation, hi x, he ▸ hj x]), ⟨c, hi⟩,
      ⟨c, false, fun x hx => by simp [lineFunction, interpretation, hi x, hx]⟩,
      ⟨d, false, fun x hx => by simp [lineFunction, interpretation, hj x, hx]⟩⟩
  · obtain ⟨i, c, hi⟩ := lit 0
    obtain ⟨j, d, hj⟩ := lit 1
    refine ⟨0, i, j, fun he => hℓ (isConstOrLiteral_of_eq_comp (i := i)
      (fun t => (t ^^ c) || (t ^^ d)) fun x => by
        simp only [lineFunction, interpretation, hi x, he ▸ hj x]), ⟨c, hi⟩,
      ⟨!c, true, fun x hx => by simp [lineFunction, interpretation, hi x, hx]⟩,
      ⟨!d, true, fun x hx => by simp [lineFunction, interpretation, hj x, hx]⟩⟩

variable {p : Program signature n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g}

private theorem effective_eqUpToNeg_or_dependsOn {i j : Fin n} (hj : ρ j = none) (b : Bool)
    {k₀ : Fin g} (hk₀ : IsConst (restricted interpretation p (update ρ j (some b)) (.gate k₀)))
    (hread : ∀ k, NonRedundant interpretation binaryCost p ρ k →
      Effective interpretation binaryCost p ρ o (.gate k) → k ≠ k₀ →
      ∀ s, ¬EqUpToNeg (restricted interpretation p ρ ((p.lines k).wires s)) (· i))
    {v : Wire n g} (hv : Effective interpretation binaryCost p ρ o v) :
    EqUpToNeg (restricted interpretation p ρ v) (· i) ∨
      DependsOn (restricted interpretation p (update ρ j (some b)) v) {i}ᶜ := by
  induction v using p.wire_induction with
  | input u =>
    rw [restricted_update interpretation hj]
    exact ((isConstOrLiteral_restricted_input interpretation p ρ u).eqUpToNeg_or_dependsOn i)
      |>.imp_right (PartialAssignment.dependsOn_comp_fill · _)
  | gate k ih =>
    by_cases hkk : k = k₀
    · exact Or.inr fun x y _ => hkk ▸ hk₀ x y
    by_cases hk : NonRedundant interpretation binaryCost p ρ k
    · exact Or.inr (restricted_gate interpretation p (update ρ j (some b)) k ▸
        dependsOn_of_forall_dependsOn interpretation _ _ fun s =>
          (ih s (hv.arg interpretation binaryCost (Or.inl hk))).resolve_left (hread k hk hv hkk s))
    · rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant interpretation binaryCost
          deMorgan_zero hk with h | ⟨s, h⟩
      · rw [restricted_update interpretation hj]
        exact (h.eqUpToNeg_or_dependsOn i).imp_right (PartialAssignment.dependsOn_comp_fill · _)
      · rcases ih s (hv.arg interpretation binaryCost (Or.inr h)) with h' | h'
        · exact Or.inl (h.trans h')
        · refine Or.inr ?_
          rw [restricted_update interpretation hj] at h' ⊢
          exact (h.comp_right _).dependsOn h'

private theorem exists_second_reader {c : Bool}
    (ho : ∀ x, restricted interpretation p ρ o x = (c ^^ parityOn ρ.free x)) (hV : 2 ≤ #ρ.free)
    {k₀ : Fin g} {i j : Fin n} {b : Bool} (hij : i ≠ j) (hi : ρ i = none) (hj : ρ j = none)
    (hk₀ : IsConst (restricted interpretation p (update ρ j (some b)) (.gate k₀))) :
    ∃ k₁, NonRedundant interpretation binaryCost p ρ k₁ ∧
      Effective interpretation binaryCost p ρ o (.gate k₁) ∧ k₁ ≠ k₀ ∧
      ∃ s, EqUpToNeg (restricted interpretation p ρ ((p.lines k₁).wires s)) (· i) := by
  by_contra! hno
  rcases effective_eqUpToNeg_or_dependsOn hj b hk₀ hno (Effective.self interpretation binaryCost)
    with h | h
  · exact not_isConstOrLiteral_parityOn hV c
      (funext ho ▸ h.isConstOrLiteral (isConstOrLiteral_literal i))
  · refine not_dependsOn_parityOn (s := PartialAssignment.free (update ρ j (some b))) (i := i)
      (by simp [hij, hi]) (c ^^ b) ?_
    rwa [funext (restricted_update_of_parity interpretation hj b ho)] at h

private theorem exists_reader_of_isConst {i : Fin n} (hi : ρ i = none) (a : Bool) {k : Fin g}
    (hk : Effective interpretation binaryCost p ρ o (.gate k))
    (hc : IsConst (restricted interpretation p (update ρ i (some a)) (.gate k)))
    (hout : ¬IsConst (restricted interpretation p (update ρ i (some a)) o)) :
    ∃ k', NonRedundant interpretation binaryCost p ρ k' ∧
      Effective interpretation binaryCost p ρ o (.gate k') ∧
      (∃ s, EqUpToNeg (restricted interpretation p ρ ((p.lines k').wires s))
        (restricted interpretation p ρ (.gate k))) ∧
        ¬NonRedundant interpretation binaryCost p (update ρ i (some a)) k' := by
  rcases hk.eqUpToNeg_or_exists interpretation binaryCost with h | ⟨k', hk'N, hk'E, s, hs⟩
  · exact absurd (isConst_update_of_eqUpToNeg interpretation hi a h hc) hout
  · exact ⟨k', hk'N, hk'E, ⟨s, hs⟩,
      not_nonRedundant_of_isConst_wires interpretation binaryCost deMorgan_const_arg
        (isConst_update_of_eqUpToNeg interpretation hi a hs hc)⟩

private theorem exists_third_gate {i : Fin n} (hi : ρ i = none) (a : Bool) {k₀ k₁ : Fin g}
    (hk₀N : NonRedundant interpretation binaryCost p ρ k₀)
    (hk₀E : Effective interpretation binaryCost p ρ o (.gate k₀))
    (hargs : ∀ s, IsConstOrLiteral (restricted interpretation p ρ ((p.lines k₀).wires s)))
    (hk₀' : IsConst (restricted interpretation p (update ρ i (some a)) (.gate k₀)))
    {s₁ : Fin (signature.Arity (p.lines k₁).op)}
    (hs₁ : EqUpToNeg (restricted interpretation p ρ ((p.lines k₁).wires s₁)) (· i))
    (hout : ¬IsConst (restricted interpretation p (update ρ i (some a)) o)) :
    ∃ k₃, NonRedundant interpretation binaryCost p ρ k₃ ∧
      ¬NonRedundant interpretation binaryCost p (update ρ i (some a)) k₃ ∧
      k₃ ≠ k₀ ∧ k₃ ≠ k₁ := by
  obtain ⟨k₂, hk₂N, hk₂E, ⟨s₂, hs₂⟩, hk₂'⟩ := exists_reader_of_isConst hi a hk₀E hk₀' hout
  have hk₂₀ : k₂ ≠ k₀ := by rintro rfl; exact hk₀N.2.2 s₂ hs₂.symm
  by_cases hk₂₁ : k₂ = k₁
  · subst hk₂₁
    have hsne : s₁ ≠ s₂ := fun h =>
      hk₀N.2.1 ((hs₂.symm.trans (h ▸ hs₁)).isConstOrLiteral (isConstOrLiteral_literal i))
    have hc : IsConst (restricted interpretation p (update ρ i (some a)) (.gate k₂)) := by
      rw [restricted_gate]
      refine isConst_of_forall_isConst interpretation _ _ fun t => ?_
      rcases (binaryCost_eq_one_iff.1 hk₂N.1).eq_or_eq hsne t with rfl | rfl
      · exact isConst_update_of_eqUpToNeg_bit interpretation hi a hs₁
      · exact isConst_update_of_eqUpToNeg interpretation hi a hs₂ hk₀'
    obtain ⟨k₃, hk₃N, -, ⟨s₃, hs₃⟩, hk₃'⟩ := exists_reader_of_isConst hi a hk₂E hc hout
    refine ⟨k₃, hk₃N, hk₃', ?_, ?_⟩
    · rintro rfl
      exact hk₂N.2.1 (hs₃.symm.isConstOrLiteral (hargs s₃))
    · rintro rfl
      exact hk₃N.2.2 s₃ hs₃.symm
  · exact ⟨k₂, hk₂N, hk₂', hk₂₀, hk₂₁⟩

private theorem card_add_three_le {α : Type*} [DecidableEq α] {s t : Finset α} {a b c : α}
    (hst : s ⊆ t) (ha : a ∈ t \ s) (hb : b ∈ t \ s) (hc : c ∈ t \ s) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : #s + 3 ≤ #t := by
  have hsub : s ∪ {a, b, c} ⊆ t := union_subset hst (by
    simp [insert_subset_iff, (mem_sdiff.1 ha).1, (mem_sdiff.1 hb).1, (mem_sdiff.1 hc).1])
  have hdisj : Disjoint s {a, b, c} := disjoint_left.2 fun x hx hx' => by
    simp only [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    exacts [(mem_sdiff.1 ha).2 hx, (mem_sdiff.1 hb).2 hx, (mem_sdiff.1 hc).2 hx]
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at this

variable (p o) in
/-- **Schnorr's elimination step.** If, under `ρ`, the wire `o` computes the parity of all free
bits, possibly negated, and at least two bits are free, then fixing one free bit suitably makes at
least three nonredundant gates redundant. -/
private theorem exists_card_add_three_le {c : Bool}
    (ho : ∀ x, restricted interpretation p ρ o x = (c ^^ parityOn ρ.free x)) (hV : 2 ≤ #ρ.free) :
    ∃ i b, ρ i = none ∧
      #(nonRedundant interpretation binaryCost p (update ρ i (some b))) + 3 ≤
        #(nonRedundant interpretation binaryCost p ρ) := by
  classical
  have hF : ¬IsConstOrLiteral (restricted interpretation p ρ o) :=
    (funext ho).symm ▸ not_isConstOrLiteral_parityOn hV c
  obtain ⟨k₀, hk₀N, hk₀E, hargs⟩ := exists_first interpretation binaryCost deMorgan_zero hF
  have hk₀_mem : k₀ ∈ nonRedundant interpretation binaryCost p ρ :=
    (mem_nonRedundant interpretation binaryCost).2 hk₀N
  obtain ⟨hbin, hnt, hns⟩ := hk₀N
  rw [restricted_gate] at hnt hns
  obtain ⟨s₀, i, j, hij, hs₀, ⟨a, d₁, hka⟩, ⟨b, d₂, hkb⟩⟩ :=
    exists_two_literals _ _ hbin hargs hnt hns
  rw [← restricted_gate] at hka hkb hnt hns
  have hk₀N' : NonRedundant interpretation binaryCost p ρ k₀ := ⟨hbin, hnt, hns⟩
  have hi : ρ i = none := Classical.byContradiction fun h => hs₀.elim fun e he => by
    simpa [he] using restricted_update_of_ne_none interpretation (p := p) h
      ((p.lines k₀).wires s₀) (fun _ => false) true
  have hfix {l : Fin n} (hl : ρ l = none) {e d : Bool}
      (h : ∀ x, x l = e → restricted interpretation p ρ (.gate k₀) x = d) :
      IsConst (restricted interpretation p (update ρ l (some e)) (.gate k₀)) :=
    IsConst.of_forall_eq d fun x => by
      rw [restricted_update interpretation hl, comp_apply]
      exact h _ (PartialAssignment.fill_of_eq_some (update_self ..) x)
  have hj : ρ j = none := by
    by_contra h
    exact hnt (Or.inl (IsConst.of_forall_eq d₂ fun x =>
      restricted_update_of_ne_none interpretation h _ x b ▸ hkb _ (update_self ..)))
  obtain ⟨k₁, hk₁N, _, hk₁₀, s₁, hs₁⟩ := exists_second_reader ho hV hij hi hj (hfix hj hkb)
  have hk₀' := hfix hi hka
  have hout : ¬IsConst (restricted interpretation p (update ρ i (some a)) o) := by
    rw [funext (restricted_update_of_parity interpretation hi a ho)]
    exact not_isConst_parityOn ⟨j, by simp [hij.symm, hj]⟩ _
  obtain ⟨k₃, hk₃N, hk₃', hk₃₀, hk₃₁⟩ := exists_third_gate hi a hk₀N' hk₀E hargs hk₀' hs₁ hout
  refine ⟨i, a, hi, card_add_three_le (nonRedundant_update_subset interpretation binaryCost hi a)
    (a := k₀) (b := k₁) (c := k₃) ?_ ?_ ?_ hk₁₀.symm hk₃₀.symm hk₃₁.symm⟩
  · exact mem_sdiff.2 ⟨hk₀_mem,
      fun h => ((mem_nonRedundant interpretation binaryCost).1 h).2.1 (Or.inl hk₀')⟩
  · exact mem_sdiff.2 ⟨(mem_nonRedundant interpretation binaryCost).2 hk₁N, fun h =>
      not_nonRedundant_of_isConst_wires interpretation binaryCost deMorgan_const_arg
        (isConst_update_of_eqUpToNeg_bit interpretation hi a hs₁)
        ((mem_nonRedundant interpretation binaryCost).1 h)⟩
  · exact mem_sdiff.2 ⟨(mem_nonRedundant interpretation binaryCost).2 hk₃N,
      fun h => hk₃' ((mem_nonRedundant interpretation binaryCost).1 h)⟩

variable (p o) in
/-- Under a restriction leaving `m + 1` bits free for which the wire `o` computes their parity,
possibly negated, at least `3 m` gates are nonredundant. -/
private theorem three_mul_le_card_nonRedundant (m : ℕ) (ρ : PartialAssignment (Fin n)) (c : Bool)
    (hρ : #ρ.free = m + 1)
    (ho : ∀ x, restricted interpretation p ρ o x = (c ^^ parityOn ρ.free x)) :
    3 * m ≤ #(nonRedundant interpretation binaryCost p ρ) := by
  induction m generalizing ρ c with
  | zero => simp
  | succ m ih =>
    obtain ⟨i, b, hi, hcard⟩ := exists_card_add_three_le p o ho (by omega)
    have := ih (update ρ i (some b)) (c ^^ b)
      (by
        rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hi)]
        omega)
      (restricted_update_of_parity interpretation hi b ho)
    omega

end DeMorgan

end GateElimination

open GateElimination in
/-- **Schnorr's bound.** A De Morgan circuit computing the parity of `n` bits has at least
`3 (n - 1)` AND and OR gates, however many negations and constants it uses. -/
theorem three_mul_le_cost_of_computes_parity {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single (parity n))) :
    3 * (n - 1) ≤ C.program.cost binaryCost := by
  rcases n with _ | n
  · simp
  · refine (three_mul_le_card_nonRedundant C.program (C.outputs 0) n (fun _ => none) false
      (by simp) fun x => ?_).trans
      (card_nonRedundant_le interpretation binaryCost binaryCost_le_one _ _)
    simp only [restricted, comp_apply, PartialAssignment.fill_none, PartialAssignment.free_none,
      Bool.false_xor]
    exact congrFun (hC x) 0

/-- The least number of AND and OR gates in a De Morgan circuit computing the parity of `n` bits
is `3 (n - 1)`. -/
theorem isLeast_cost_parity (n : ℕ) :
    IsLeast {k | ∃ C : Circuit signature n 1,
      C.Computes interpretation (single (parity n)) ∧ C.program.cost binaryCost = k}
      (3 * (n - 1)) := by
  refine ⟨?_, fun k ⟨C, hC, hk⟩ => hk ▸ three_mul_le_cost_of_computes_parity hC⟩
  rcases n with _ | n
  · exact exists_computes_parity_zero
  · obtain ⟨C, hC, hcost, -⟩ := exists_computes_parity n
    exact ⟨C, hC, by simpa using hcost⟩

/-- A De Morgan circuit computing the parity of `n` bits has at least `3 (n - 1)` gates. -/
theorem three_mul_le_size_of_computes_parity {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single (parity n))) : 3 * (n - 1) ≤ C.size :=
  (three_mul_le_cost_of_computes_parity hC).trans (Program.cost_binaryCost_le _)

/-- The De Morgan circuit complexity of the parity of `n` bits is at least `3 (n - 1)`. -/
theorem three_mul_le_complexity_parity (n : ℕ) :
    3 * (n - 1) ≤ complexity interpretation (single (parity n)) :=
  le_complexity_iff.2 fun _ hC => three_mul_le_size_of_computes_parity hC

end Cslib.Circuits.Boolean
