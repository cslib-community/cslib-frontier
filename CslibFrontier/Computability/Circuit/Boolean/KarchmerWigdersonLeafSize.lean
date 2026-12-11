/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Partition
public import Mathlib.Data.ENat.Pow
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Fin

/-!
# Karchmer–Wigderson protocol-leaf formula-size equivalence

While `Cslib.Circuits.Boolean.formulaDepth_eq_ecomplexity` equates the least binary-gate depth of a
De Morgan formula for `f` with the communication complexity (minimum protocol depth) of its
Karchmer–Wigderson game, the same bidirectional translations `Formula.kwProtocol` and
`Protocol.kwFormula` also preserve **leaf counts** [KarchmerWigderson1990],
[KarchmerRazWigderson1995], [Jukna, Chapter 6][Jukna2012],
[Kushilevitz and Nisan, Chapter 10][KushilevitzNisan1997].

For any relation `R` on `A × B`, `Protocol.minLeafCount R A B` is the minimum number of leaves of a
deterministic protocol solving `R` on `A × B` (or `⊤` if none exists). For every De Morgan
protocol `p`, `p.kwFormula A B` has at most `p.leafCount` input leaves
(`Protocol.leafSize_kwFormula_le`), and the same holds for `p.monotoneKWFormula A B`
(`Protocol.leafSize_monotoneKWFormula_le`). Conversely, on any constant-free (`NoNullary`) De Morgan
or monotone formula `F`, the induced protocol has **exact** leaf count `F.leafSize`
(`Formula.leafCount_kwProtocol_eq_of_noNullary`,
`Formula.leafCount_monotoneKWProtocol_eq_of_noNullary`); after constant propagation via
`Formula.restrict`, the leaf count is `max 1 (F.restrict ρ).leafSize`
(`Formula.leafCount_kwProtocol_restrict_eq_max_one`).

Combining both directions yields the exact protocol-leaf formula-size identity
`(max 1 (formulaSize f) : ℕ∞) = Protocol.minLeafCount DiffersAt {x | f x = true} {y | f y = false}`
for every Boolean function `f` on `n ≥ 1` bits (`Boolean.max_one_formulaSize_eq_minLeafCount`),
and `(formulaSize f : ℕ∞) = Protocol.minLeafCount DiffersAt {x | f x = true} {y | f y = false}`
for every non-constant (`Function.Surjective`) Boolean function `f`
(`Boolean.formulaSize_eq_minLeafCount`). As a direct consequence, any lower bound `k ≤ P.size` on
monochromatic labelled rectangle partitions of the Karchmer–Wigderson game transfers to
`k ≤ formulaSize f` with constant `1` and zero Spira exponent loss
(`Boolean.le_formulaSize_of_forall_rectanglePartition`).

## Main definitions

* `Cslib.Communication.Protocol.minLeafCount`: minimum leaf count of a deterministic protocol
  solving a relation on `A × B`.

## Main results

* `Cslib.Communication.Protocol.minLeafCount_le_leafCount`,
  `Cslib.Communication.Protocol.le_minLeafCount_iff`,
  `Cslib.Communication.Protocol.exists_solves_leafCount_eq_minLeafCount`,
  `Cslib.Communication.Protocol.minLeafCount_le_two_pow_ecomplexity`: interface and depth bridge
  for `minLeafCount`.
* `Cslib.Communication.Protocol.leafSize_kwFormula_le`,
  `Cslib.Communication.Protocol.leafSize_monotoneKWFormula_le`: protocol-to-formula leaf bounds.
* `Cslib.Circuits.Formula.leafCount_kwProtocol_eq_of_noNullary`,
  `Cslib.Circuits.Formula.leafCount_kwProtocol_restrict_eq_max_one`,
  `Cslib.Circuits.Formula.leafCount_monotoneKWProtocol_eq_of_noNullary`: formula-to-protocol leaf
  identities.
* `Cslib.Circuits.Boolean.max_one_formulaSize_eq_minLeafCount`,
  `Cslib.Circuits.Boolean.formulaSize_eq_minLeafCount`,
  `Cslib.Circuits.Boolean.formulaSize_eq_zero_of_not_surjective`: exact Karchmer–Wigderson
  protocol-leaf formula-size equivalence and constant-function formula-size characterization.
* `Cslib.Circuits.Boolean.le_formulaSize_of_forall_rectanglePartition`: constant-`1`
  rectangle-partition lower-bound transfer to `formulaSize`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 10][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication.Protocol

/-- Minimum leaf count `PL(R, A, B)` among deterministic protocols solving `R` on `A × B`, or `⊤`
if no protocol solves `R` on `A × B`. -/
noncomputable def minLeafCount {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ p : {p : Protocol X Y Z // p.Solves R A B}, (p.val.leafCount : ℕ∞)

/-- Any protocol solving `R` on `A × B` bounds `minLeafCount R A B` from above by its leaf count. -/
theorem minLeafCount_le_leafCount {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {p : Protocol X Y Z} (hp : p.Solves R A B) :
    minLeafCount R A B ≤ p.leafCount :=
  ENat.iInf_subtype_natCast_le hp

/-- Lower bounds on `minLeafCount R A B` are exactly lower bounds on the leaf count of every
protocol solving `R` on `A × B`. -/
theorem le_minLeafCount_iff {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {k : ℕ∞} :
    k ≤ minLeafCount R A B ↔ ∀ p : Protocol X Y Z, p.Solves R A B → k ≤ p.leafCount :=
  ENat.le_iInf_subtype_natCast_iff

/-- When `minLeafCount R A B ≠ ⊤`, some protocol solving `R` on `A × B` attains it. -/
theorem exists_solves_leafCount_eq_minLeafCount {X Y Z : Type*}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    (hne : minLeafCount R A B ≠ ⊤) :
    ∃ p : Protocol X Y Z, p.Solves R A B ∧ (p.leafCount : ℕ∞) = minLeafCount R A B :=
  ENat.exists_eq_iInf_subtype_natCast (ENat.iInf_subtype_natCast_ne_top_iff.mp hne)

/-- A relation of communication complexity `d` admits a deterministic protocol with at most `2 ^ d`
leaves. -/
theorem minLeafCount_le_two_pow_ecomplexity {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) :
    minLeafCount R A B ≤ 2 ^ ecomplexity R A B := by
  by_cases h : ∃ p : Protocol X Y Z, p.Solves R A B
  · obtain ⟨p, hp, hd⟩ := exists_solves_depth_eq_ecomplexity h
    rw [← hd, ENat.epow_natCast]
    exact (minLeafCount_le_leafCount hp).trans (by exact_mod_cast p.leafCount_le_two_pow_depth)
  · have htop : ecomplexity R A B = ⊤ :=
      not_ne_iff.1 (ecomplexity_ne_top_iff.not.2 h)
    rw [htop, ENat.epow_top (by exact_mod_cast Nat.one_lt_two)]
    exact le_top

/-- Every protocol `p` yields a De Morgan formula `p.kwFormula A B` with at most `p.leafCount`
input leaves (`0` on constant-pruned empty branches, `1` on literal leaves). -/
theorem leafSize_kwFormula_le {n : ℕ} (p : KWProtocol (Fin n))
    (A B : Set (BitString n)) :
    (p.kwFormula A B).leafSize ≤ p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [kwFormula, leafCount_output]
    split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [kwFormula, Circuits.Formula.leafSize_or, leafCount_alice]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [kwFormula, Circuits.Formula.leafSize_and, leafCount_bob]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)

/-- Monotone counterpart: `(p.monotoneKWFormula A B).leafSize ≤ p.leafCount`. -/
theorem leafSize_monotoneKWFormula_le {n : ℕ} (p : KWProtocol (Fin n))
    (A B : Set (BitString n)) :
    (p.monotoneKWFormula A B).leafSize ≤ p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [monotoneKWFormula, leafCount_output]
    split_ifs <;> simp [Circuits.Monotone.const]
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [monotoneKWFormula, Circuits.Monotone.or, Circuits.Formula.leafSize_gate,
      Fin.sum_univ_two, leafCount_alice]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [monotoneKWFormula, Circuits.Monotone.and, Circuits.Formula.leafSize_gate,
      Fin.sum_univ_two, leafCount_bob]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)

end Cslib.Communication.Protocol

namespace Cslib.Circuits.Formula

/-- On any constant-free De Morgan formula (`F.NoNullary`), `F.kwProtocol onAlice` has exact leaf
count `F.leafSize`. -/
theorem leafCount_kwProtocol_eq_of_noNullary {n : ℕ} [NeZero n]
    {F : Formula Boolean.signature n} (hF : F.NoNullary) (onAlice : Bool) :
    (F.kwProtocol onAlice).leafCount = F.leafSize := by
  induction F generalizing onAlice with
  | input i => rfl
  | gate op args ih =>
    obtain ⟨har, hargs⟩ := hF
    cases op with
    | const c => exact absurd har (Nat.lt_irrefl 0)
    | not =>
      simp only [kwProtocol, leafSize_gate, Fin.sum_univ_one]
      exact ih 0 (hargs 0) (!onAlice)
    | and =>
      cases onAlice <;>
        simp only [kwProtocol, Bool.cond_false, Bool.cond_true,
          Communication.Protocol.leafCount_alice, Communication.Protocol.leafCount_bob,
          leafSize_gate, Fin.sum_univ_two, ih 0 (hargs 0), ih 1 (hargs 1)]
    | or =>
      cases onAlice <;>
        simp only [kwProtocol, Bool.cond_false, Bool.cond_true,
          Communication.Protocol.leafCount_alice, Communication.Protocol.leafCount_bob,
          leafSize_gate, Fin.sum_univ_two, ih 0 (hargs 0), ih 1 (hargs 1), Nat.add_comm]

/-- A simplified De Morgan formula has no nullary (constant) gates. -/
private theorem isSimplified_noNullary {n : ℕ} {F : Formula Boolean.signature n}
    (hF : F.IsSimplified) : F.NoNullary := by
  induction hF with
  | input _ => trivial
  | not_input _ => exact ⟨Nat.zero_lt_one, fun | 0 => trivial⟩
  | and _ _ ihF ihG | or _ _ ihF ihG =>
    exact ⟨Nat.zero_lt_two, fun | 0 => ihF | 1 => ihG⟩
  | not_and _ _ ihF ihG | not_or _ _ ihF ihG =>
    exact ⟨Nat.zero_lt_one, fun | 0 => ⟨Nat.zero_lt_two, fun | 0 => ihF | 1 => ihG⟩⟩

/-- After constant propagation (`F.restrict ρ`), `kwProtocol` has exact leaf count
`max 1 (F.restrict ρ).leafSize`: `1` when the restricted formula collapses to a constant, and
`(F.restrict ρ).leafSize` when it is simplified. -/
theorem leafCount_kwProtocol_restrict_eq_max_one {n : ℕ} [NeZero n]
    (ρ : BitString.PartialAssignment (Fin n)) (F : Formula Boolean.signature n) (onAlice : Bool) :
    ((F.restrict ρ).kwProtocol onAlice).leafCount = max 1 (F.restrict ρ).leafSize := by
  rcases restrict_eq_const_or_isSimplified ρ F with ⟨b, hb⟩ | hsimp
  · rw [hb]
    rfl
  · rw [leafCount_kwProtocol_eq_of_noNullary (isSimplified_noNullary hsimp) onAlice,
      max_eq_right hsimp.one_le_leafSize]

/-- On any constant-free monotone formula (`F.NoNullary`), `F.monotoneKWProtocol` has exact leaf
count `F.leafSize`. -/
theorem leafCount_monotoneKWProtocol_eq_of_noNullary {n : ℕ} [NeZero n]
    {F : Formula Monotone.signature n} (hF : F.NoNullary) :
    F.monotoneKWProtocol.leafCount = F.leafSize := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    obtain ⟨har, hargs⟩ := hF
    cases op with
    | const c => exact absurd har (Nat.lt_irrefl 0)
    | and =>
      simp only [monotoneKWProtocol, Communication.Protocol.leafCount_bob,
        leafSize_gate, Fin.sum_univ_two, ih 0 (hargs 0), ih 1 (hargs 1)]
    | or =>
      simp only [monotoneKWProtocol, Communication.Protocol.leafCount_alice,
        leafSize_gate, Fin.sum_univ_two, ih 0 (hargs 0), ih 1 (hargs 1), Nat.add_comm]

end Cslib.Circuits.Formula

namespace Cslib.Circuits.Boolean

open Cslib.Communication

/-- **Karchmer–Wigderson protocol-leaf formula-size theorem (all functions):**
For every Boolean function `f : BooleanFunction n` (`[NeZero n]`), the minimum leaf count of a
deterministic protocol solving the Karchmer–Wigderson game of `f` equals `max 1 (formulaSize f)`
(`1` when `f` is constant, since every `Protocol` has at least one leaf, and `formulaSize f`
otherwise). -/
theorem max_one_formulaSize_eq_minLeafCount {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    max 1 (formulaSize f : ℕ∞) =
      Protocol.minLeafCount DiffersAt {x | f x = true} {y | f y = false} := by
  refine le_antisymm (Protocol.le_minLeafCount_iff.2 fun p hp => ?_) ?_
  · have hcomp : (p.kwFormula {x | f x = true} {y | f y = false}).Computes interpretation f := by
      intro x
      cases h : f x
      exacts [Protocol.eval_kwFormula_of_mem_right hp h, Protocol.eval_kwFormula_of_mem_left hp h]
    have h1 : 1 ≤ p.leafCount := p.leafCount_pos
    have h2 : formulaSize f ≤ p.leafCount :=
      (formulaSize_le hcomp).trans (p.leafSize_kwFormula_le _ _)
    exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    let F' := F.restrict BitString.PartialAssignment.empty
    have hF' : F'.Computes interpretation f := fun x => by
      rw [Formula.eval_restrict, BitString.PartialAssignment.fill_empty, hF]
    have hL' : F'.leafSize ≤ formulaSize f := by
      simpa only [F', hL, BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
        Formula.leafSize_restrict_le BitString.PartialAssignment.empty F
    have hsolves : (F'.kwProtocol true).Solves DiffersAt {x | f x = true} {y | f y = false} :=
      fun x hx y hy => F'.differsAt_run_kwProtocol true ((hF' x).trans hx) ((hF' y).trans hy)
    refine (Protocol.minLeafCount_le_leafCount hsolves).trans ?_
    rw [Formula.leafCount_kwProtocol_restrict_eq_max_one]
    rcases le_total 1 F'.leafSize with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right (by exact_mod_cast hL')
    · rw [max_eq_left h]
      exact le_max_left _ _

/-- **Karchmer–Wigderson protocol-leaf formula-size theorem (`L(f) = PL(KW_f)`):**
For every non-constant (`Function.Surjective`) Boolean function `f : BooleanFunction n`
(`[NeZero n]`), the minimum De Morgan formula leaf size `(formulaSize f : ℕ∞)` equals the minimum
leaf count of a deterministic protocol solving its Karchmer–Wigderson game. -/
theorem formulaSize_eq_minLeafCount {n : ℕ} [NeZero n] {f : BooleanFunction n}
    (hf : Function.Surjective f) :
    (formulaSize f : ℕ∞) =
      Protocol.minLeafCount DiffersAt {x | f x = true} {y | f y = false} := by
  have h1 : 1 ≤ formulaSize f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    by_contra h0
    have hzero : F.leafSize = 0 := by omega
    obtain ⟨x, hx⟩ := hf true
    obtain ⟨y, hy⟩ := hf false
    have hxy := Formula.eval_eq_of_leafSize_eq_zero hzero interpretation x y
    rw [hF x, hF y, hx, hy] at hxy
    exact Bool.noConfusion hxy
  have h1' : (1 : ℕ∞) ≤ formulaSize f := by exact_mod_cast h1
  simpa only [max_eq_right h1'] using max_one_formulaSize_eq_minLeafCount f

/-- Every non-surjective (constant) Boolean function has De Morgan formula leaf size `0`. -/
theorem formulaSize_eq_zero_of_not_surjective {n : ℕ} {f : BooleanFunction n}
    (hf : ¬ Function.Surjective f) : formulaSize f = 0 := by
  rw [Function.Surjective] at hf
  push Not at hf
  obtain ⟨b, hb⟩ := hf
  have hconst : (Formula.gate (Op.const (!b)) Fin.elim0 : Formula signature n).Computes
      interpretation f := fun x => by
    simp only [Formula.eval_gate, interpretation]
    cases hfx : f x <;> cases b <;> simp_all
  exact Nat.eq_zero_of_le_zero <| by
    simpa only [Formula.leafSize_gate, Finset.univ_eq_empty, Finset.sum_empty] using
      formulaSize_le hconst

/-- **Constant-`1` rectangle-partition lower-bound transfer to `formulaSize`:**
For any non-constant (`Function.Surjective`) Boolean function `f : BooleanFunction n`
(`[NeZero n]`), if every labelled rectangle partition
`P : RectanglePartition (BitString n) (BitString n) (Fin n)` whose pieces are monochromatic for
`DiffersAt` on `{f = true} × {f = false}` has `k ≤ P.size`, then `k ≤ formulaSize f` — with
constant `1` and zero Spira exponent loss. -/
theorem le_formulaSize_of_forall_rectanglePartition {n k : ℕ} [NeZero n]
    {f : BooleanFunction n} (hf : Function.Surjective f)
    (hpart : ∀ P : RectanglePartition (BitString n) (BitString n) (Fin n),
      (∀ r, ∀ x, f x = true → x ∈ P.alice r → ∀ y, f y = false → y ∈ P.bob r →
        DiffersAt x y (P.output r)) → k ≤ P.size) :
    k ≤ formulaSize f := by
  have hle : (k : ℕ∞) ≤ (formulaSize f : ℕ∞) := by
    rw [formulaSize_eq_minLeafCount hf, Protocol.le_minLeafCount_iff]
    intro p hp
    exact_mod_cast hpart p.toRectanglePartition fun r x hx hxa y hy hyb =>
      hp.solves_leafOutput r x ⟨hx, hxa⟩ y ⟨hy, hyb⟩
  exact_mod_cast hle

end Cslib.Circuits.Boolean
