/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Plan
public import CslibFrontier.Computability.Circuit.SlpCostPow
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Capacity
import CslibFrontier.Tactic.LinarithCast

/-!
# The straight-line program of the tower plan

The numbers, tree structure, and unit assignments of the tower plan of [AnthropicVPVNP2026]
(Theorem H.2(d)) are computed by a straight-line program over `Fin K` built in stages of `Y ^ 12`
gates (`Cslib.Circuits.StepBase.stage`). From inputs in range (`ProgramBound`, `InputBound`,
`InputsIn`), the program computes static data (`StaticIn`, `static_stage`), loads from move counts
(`loads_stage`), vertex and relay choices (`ChoicesIn`, `choices_stage`), all counts and loads by
looping over time (`CountsIn`, `counts_stage`), parent pointers and tree units (`TreeIn`,
`tree_stage`), and finally the unit-level predicates, ranks, slots, end units, and good-outcome
flags (`UnitBound`, `UnitsIn`, `units_stage`).

## Main definitions

* `ProgramBound`, `InputBound`, `InputsIn`, `StaticIn`: program size bounds, input bounds, and
  static computed functions.
* `ChoicesIn`, `CountsIn`, `TreeIn`: computed choices, time-loop counts/loads, and tree data.
* `UnitBound`, `UnitsIn`: unit-level bounds and computed unit functions.

## Main results

* `loadGiven_le_numUnits`, `static_stage`, `loads_stage`: load upper bound and static/load stages.
* `costP_active`, `choices_stage`, `counts_stage`, `tree_stage`: relay activity, choices, time
  loop, and tree stages.
* `InputBound.ofPlan`, `units_stage`: plan input range and the nine unit-computation stages.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem H.2(d) and (e), p. 46, and its proof ("For (d)", p. 48); modules `Nc.Tow.Slp1`,
  `Nc.Tow.Slp2`, `Nc.Tow.Slp3`, `Nc.Tow.Slp4`, `Nc.Tow.Slp5`
-/

/-! ## Straight-line program: bounds and loads -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A U0 U1 : ℕ} {T : Tower h b D J r}

section Bounds

variable (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T)

/-- The bounds for the program of the tower plan: the square of the number of base parties, the
number of units, the numbers of channels, moves, targets, nodes, pairs of places and kinds of
laws, the number of types, the end of time, and a bound for the numbers of units at the vertices
are at most `Y`. -/
structure ProgramBound (U0 U1 Y : ℕ) : Prop where
  base_mul_base_le : A * A ≤ Y
  numUnits_le : numUnits R ch FL U0 U1 ≤ Y
  card_channel_le : Fintype.card (MoveChannel R ch FL) ≤ Y
  card_move_le : Fintype.card (Move R ch FL) ≤ Y
  card_target_le : Fintype.card (Target T m A) ≤ Y
  card_node_le : Fintype.card T.Node ≤ Y
  card_pair_le : Fintype.card (Sym2 T.Fl) ≤ Y
  card_kind_le : Fintype.card FL.Kind ≤ Y
  types_le : h ≤ Y
  endTime_le : endTime J m ≤ Y
  units_le : b * Fintype.card (Sym2 T.Fl) * numUnits R ch FL U0 U1 + 2 ≤ Y

namespace ProgramBound

variable {R ch FL} {Y : ℕ} (hB : ProgramBound R ch FL U0 U1 Y)
include hB

private theorem base_le : A ≤ Y :=
  (Nat.le_mul_self A).trans hB.base_mul_base_le

private theorem initial_le (a : Fin A) : U0 ≤ Y :=
  (Nat.le_mul_of_pos_left U0 (Nat.mul_pos a.pos a.pos)).trans
    ((Nat.le_add_right _ _).trans hB.numUnits_le)

private theorem outcome_le (ν : MoveChannel R ch FL) : U1 ≤ Y :=
  (Nat.le_mul_of_pos_left U1 (Fintype.card_pos_iff.2 ⟨ν⟩)).trans
    ((Nat.le_add_left _ _).trans hB.numUnits_le)

theorem card_vertexMove_le : Fintype.card (VertexMove FL) ≤ Y :=
  (Fintype.card_le_of_injective (Move.vertex (R := R) (ch := ch)) fun _ _ he => by
    cases he; rfl).trans hB.card_move_le

theorem card_law_channel_le (l : VertexMove FL) : Fintype.card (FL.law l.kind).Channel ≤ Y :=
  (Fintype.card_le_of_injective (Sigma.mk (β := fun mv : Move R ch FL => mv.law.Channel)
    (.vertex l)) sigma_mk_injective).trans hB.card_channel_le

end ProgramBound

end Bounds

variable {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}

private theorem sum_card_initialTarget_le {n : Fin A → Fin A → ℕ} (hn : ∀ a c, n a c ≤ U0)
    (τ : Target T m A) :
    ∑ a, ∑ c, ((range (n a c)).filter fun k => initialTarget R ch a c k = τ).card ≤
      A * A * U0 :=
  (sum_le_card_nsmul _ _ (A * U0) fun a _ => (sum_le_card_nsmul _ _ U0 fun c _ =>
    (card_filter_le _ _).trans ((card_range _).trans_le (hn a c))).trans_eq (by simp)).trans_eq
      (by simp [mul_assoc])

/-- The loads are at most `numUnits` when the numbers of initial units and the outcomes are at
most `U0` and `U1`, whatever numbers of units the moves use. -/
theorem loadGiven_le_numUnits {lhat : ℕ} {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}
    (hn : ∀ a c, n a c ≤ U0) (ho : ∀ ν, o ν ≤ U1) (N : Move R ch FL → ℕ) (τ : Target T m A) :
    loadGiven lhat n o N τ ≤ numUnits R ch FL U0 U1 := by
  refine add_le_add ?_ ((sum_le_card_nsmul _ _ U1 fun ν _ => ?_).trans_eq (by simp))
  · unfold initialLoad
    split_ifs
    exacts [sum_card_initialTarget_le hn τ, Nat.zero_le _]
  · split_ifs
    exacts [(aliveGiven_le _ _).trans (ho ν), Nat.zero_le _]

section Program

variable {Inp : Type} {K Y N p c : ℕ} {inp : Fin N → Inp → Fin K} {H H' : Set (Inp → ℕ)}
  (nx : Inp → Fin A → Fin A → ℕ) (ox : Inp → MoveChannel R ch FL → ℕ) (lhat : ℕ)

/-- The numbers of initial units and the outcomes, at every input `x` of the program, are at most
`U0` and `U1`. -/
structure InputBound (U0 U1 : ℕ) : Prop where
  initial_le : ∀ x a c, nx x a c ≤ U0
  outcome_le : ∀ x ν, ox x ν ≤ U1

/-- The numbers of initial units and the outcomes are among the functions `H`. -/
structure InputsIn (H : Set (Inp → ℕ)) : Prop where
  initial : ∀ a c, (fun x => nx x a c) ∈ H
  outcome : ∀ ν, (fun x => ox x ν) ∈ H

/-- What does not change in time is among the functions `H`: the inputs, the indicator of the
bound for the initial units, the initial units with every target, and the sum of the squares of
the outcomes of every law move. -/
structure StaticIn (H : Set (Inp → ℕ)) : Prop extends InputsIn nx ox H where
  initialBound : {x | InitialBound lhat (nx x)}.indicator 1 ∈ H
  initialLoad : ∀ τ, (fun x => initialLoad R ch lhat (nx x) τ) ∈ H
  sqOutcome : ∀ l : VertexMove FL,
    (fun x => ∑ ν : (FL.law l.kind).Channel, ox x ⟨.vertex l, ν⟩ ^ 2) ∈ H

variable {nx ox lhat}

theorem InputsIn.mono (hi : InputsIn nx ox H) (hH : H ⊆ H') : InputsIn nx ox H' :=
  ⟨fun a c => hH (hi.initial a c), fun ν => hH (hi.outcome ν)⟩

theorem StaticIn.mono (hs : StaticIn nx ox lhat H) (hH : H ⊆ H') : StaticIn nx ox lhat H' :=
  ⟨hs.toInputsIn.mono hH, hH hs.initialBound, fun τ => hH (hs.initialLoad τ),
    fun l => hH (hs.sqOutcome l)⟩

variable (hY : StepBase K Y) (hB : ProgramBound R ch FL U0 U1 Y) (hR : InputBound nx ox U0 U1)
include hY hB hR

private theorem costP_initialBound (hi : InputsIn nx ox H) :
    CostP K H (Y ^ 6) fun x => InitialBound lhat (nx x) := by
  have hn x a c : nx x a c ≤ Y := (hR.initial_le x a c).trans (hB.initial_le a)
  have hA : (univ : Finset (Fin A)).card ≤ Y := by simpa using hB.base_le
  refine hY.forall_univ (by simpa using hB.base_le) fun a => hY.rel1 (· ≤ lhat) <|
    hY.sum univ hA (fun c _ => ?_) fun x => hY.lt_of_le_two_mul_pow_three ?_
  · by_cases hca : c = a
    · simpa only [hca, ↓reduceIte] using hY.const (H := H) (a := 1) 0 hY.zero_lt
    · simpa only [hca, ↓reduceIte] using hY.op (· + ·) (Cost.of_mem (hi.initial a c))
        (Cost.of_mem (hi.initial c a)) fun x => hY.lt_of_le_two_mul_pow_three (by
          nlinarith [hn x a c, hn x c a, Nat.le_self_pow (by norm_num : 3 ≠ 0) Y])
  · refine (sum_le_card_nsmul _ _ (2 * Y) fun c _ => ?_).trans ?_
    · split_ifs <;> linarith [hn x a c, hn x c a]
    · simp only [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith [hB.base_le, Nat.pow_le_pow_right hY.pos (show 2 ≤ 3 by norm_num) (n := Y)]

private theorem cost_initialLoad (hi : InputsIn nx ox H)
    (hv : {x | InitialBound lhat (nx x)}.indicator 1 ∈ H) (τ : Target T m A) :
    Cost K H (Y ^ 7) fun x => initialLoad R ch lhat (nx x) τ := by
  have hle x := (sum_card_initialTarget_le (R := R) (ch := ch) (hR.initial_le x) τ).trans
    ((Nat.le_add_right _ _).trans hB.numUnits_le)
  have hA : (univ : Finset (Fin A)).card ≤ Y := by simpa using hB.base_le
  refine hY.ite (CostP.of_mem hv) (hY.sum univ hA (fun a _ => hY.sum univ hA (fun c _ => ?_)
    fun x => hY.lt_of_le ?_) fun x => hY.lt_of_le (hle x)) (hY.const 0 hY.zero_lt)
    (fun x => hY.lt_of_le (hle x)) fun _ => hY.zero_lt
  · exact hY.op1 (fun s => ((range s).filter fun k => initialTarget R ch a c k = τ).card)
      (Cost.of_mem (hi.initial a c)) fun x => hY.lt_of_le <| (card_filter_le _ _).trans <|
        (card_range _).trans_le ((hR.initial_le x a c).trans (hB.initial_le a))
  · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans (hle x)

private theorem cost_sqOutcome (hi : InputsIn nx ox H) (l : VertexMove FL) :
    Cost K H (Y ^ 3) fun x => ∑ ν : (FL.law l.kind).Channel, ox x ⟨.vertex l, ν⟩ ^ 2 := by
  have hsq x (ν : (FL.law l.kind).Channel) : ox x ⟨.vertex l, ν⟩ ^ 2 ≤ Y ^ 2 :=
    Nat.pow_le_pow_left ((hR.outcome_le x _).trans (hB.outcome_le ⟨.vertex l, ν⟩)) 2
  have h23 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY.pos (by norm_num)
  refine hY.sum univ (by simpa using hB.card_law_channel_le l) (fun ν _ => hY.op1 (· ^ 2)
    (Cost.of_mem (hi.outcome ⟨.vertex l, ν⟩)) fun x => hY.lt_of_le_two_mul_pow_three
      ((hsq x ν).trans (h23.trans (Nat.le_mul_of_pos_left _ two_pos))))
    fun x => hY.lt_of_le_two_mul_pow_three ?_
  refine (sum_le_card_nsmul _ _ _ fun ν _ => hsq x ν).trans ?_
  have := hB.card_law_channel_le l
  simp only [card_univ, smul_eq_mul]
  nlinarith [Nat.mul_le_mul_right (Y ^ 2) this, show Y * Y ^ 2 = Y ^ 3 by ring]

/-- **What does not change in time** takes three stages: the indicator of the bound for the
initial units, the initial units with every target, and the sums of the squares of the outcomes
of the law moves. -/
theorem static_stage (hS : SlpN inp (p + c * Y ^ 12) H) (hi : InputsIn nx ox H) :
    ∃ H', SlpN inp (p + (c + 3) * Y ^ 12) H' ∧ H ⊆ H' ∧ StaticIn nx ox lhat H' := by
  obtain ⟨H1, s1, u1, f1⟩ := hY.stage hS (κ := Unit)
    (fun _ => {x | InitialBound lhat (nx x)}.indicator 1) (e := 0) (by simp)
    (fun _ => costP_iff.1 (costP_initialBound hY hB hR hi)) (by norm_num)
  obtain ⟨H2, s2, u2, f2⟩ := hY.stage s1 (fun τ x => initialLoad R ch lhat (nx x) τ) (e := 1)
    (by simpa using hB.card_target_le)
    (fun τ => cost_initialLoad hY hB hR (hi.mono u1) (f1 ()) τ) (by norm_num)
  obtain ⟨H3, s3, u3, f3⟩ := hY.stage s2
    (fun (l : VertexMove FL) x => ∑ ν : (FL.law l.kind).Channel, ox x ⟨.vertex l, ν⟩ ^ 2) (e := 1)
    (by simpa using hB.card_vertexMove_le) (fun l => cost_sqOutcome hY hB hR (hi.mono
      (u1.trans u2)) l) (by norm_num)
  exact ⟨H3, s3, u1.trans (u2.trans u3), ⟨hi.mono (u1.trans (u2.trans u3)), u3 (u2 (f1 ())),
    fun τ => u3 (f2 τ), f3⟩⟩

variable {Nf : Inp → Move R ch FL → ℕ}

private theorem cost_aliveGiven (hs : StaticIn nx ox lhat H) (hN : ∀ mv, (fun x => Nf x mv) ∈ H)
    (ν : MoveChannel R ch FL) : Cost K H (Y ^ 3) fun x => aliveGiven (ox x) ν (Nf x ν.1) := by
  have ho x : ox x ν ≤ Y := (hR.outcome_le x ν).trans (hB.outcome_le ν)
  rcases ν with ⟨⟨y, hy⟩ | l, ν⟩
  · refine (hY.op (fun s t => if s = t then t else 0) (Cost.of_mem (hs.outcome _))
      (Cost.of_mem (hN _)) fun x => hY.lt_of_le ?_).mono
        (Nat.pow_le_pow_right hY.pos (show 1 ≤ 3 by norm_num))
    exact (aliveGiven_le (o := ox x) ⟨.relay y hy, ν⟩ _).trans (ho x)
  · exact hY.ite (hY.rel (fun q t => r * b * q ≤ FL.lengthBound * t ^ 2)
      (Cost.of_mem (hs.sqOutcome l)) (Cost.of_mem (hN _))) (Cost.of_mem (hs.outcome _))
      (hY.op min (Cost.of_mem (hs.outcome _)) (Cost.of_mem (hN _)) fun x =>
        hY.lt_of_le ((min_le_left _ _).trans (ho x)))
      (fun x => hY.lt_of_le (ho x)) fun x => hY.lt_of_le ((min_le_left _ _).trans (ho x))

private theorem cost_loadGiven (hs : StaticIn nx ox lhat H)
    (ha : ∀ ν, (fun x => aliveGiven (ox x) ν (Nf x ν.1)) ∈ H) (τ : Target T m A) :
    Cost K H (Y ^ 3) fun x => loadGiven lhat (nx x) (ox x) (Nf x) τ := by
  have hle x : loadGiven lhat (nx x) (ox x) (Nf x) τ ≤ Y :=
    (loadGiven_le_numUnits (hR.initial_le x) (hR.outcome_le x) _ τ).trans hB.numUnits_le
  have e x : loadGiven lhat (nx x) (ox x) (Nf x) τ = initialLoad R ch lhat (nx x) τ +
      ∑ ν ∈ univ.filter (fun ν : MoveChannel R ch FL => ν.1.target ν.2 = τ),
        aliveGiven (ox x) ν (Nf x ν.1) := by
    rw [sum_filter]
    rfl
  refine (hY.op (· + ·) (Cost.of_mem (hs.initialLoad τ)) (hY.sum _
    ((card_filter_le _ _).trans hB.card_channel_le) (fun ν _ => Cost.of_mem (ha ν))
    fun x => hY.lt_of_le ?_) fun x => (e x).symm ▸ hY.lt_of_le (hle x)).congr fun x => (e x).symm
  have h1 := hle x
  rw [e x] at h1
  omega

/-- **The loads from the numbers of units** take two stages: the alive units of every channel and
the load of every target, when the moves use the numbers `Nf x` of units. -/
theorem loads_stage (hS : SlpN inp (p + c * Y ^ 12) H) (hs : StaticIn nx ox lhat H)
    (hN : ∀ mv, (fun x => Nf x mv) ∈ H) :
    ∃ H', SlpN inp (p + (c + 2) * Y ^ 12) H' ∧ H ⊆ H' ∧
      (∀ ν, (fun x => aliveGiven (ox x) ν (Nf x ν.1)) ∈ H') ∧
      ∀ τ, (fun x => loadGiven lhat (nx x) (ox x) (Nf x) τ) ∈ H' := by
  obtain ⟨H1, s1, u1, f1⟩ := hY.stage hS (fun ν x => aliveGiven (ox x) ν (Nf x ν.1)) (e := 1)
    (by simpa using hB.card_channel_le) (cost_aliveGiven hY hB hR hs hN) (by norm_num)
  obtain ⟨H2, s2, u2, f2⟩ := hY.stage s1 (fun τ x => loadGiven lhat (nx x) (ox x) (Nf x) τ)
    (e := 1) (by simpa using hB.card_target_le) (cost_loadGiven hY hB hR (hs.mono u1) f1)
    (by norm_num)
  exact ⟨H2, s2, u1.trans u2, fun ν => u2 (f1 ν), f2⟩

end Program

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Straight-line program: choices, time loop, and tree -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}
  {Inp : Type} {K Y N p c a : ℕ} {inp : Fin N → Inp → Fin K} {H H' : Set (Inp → ℕ)}

private theorem ProgramBound.card_edge_le {Y : ℕ} (hB : ProgramBound R ch FL U0 U1 Y)
    (j : Fin (J + 1)) : Fintype.card (T.Ed j) ≤ Y :=
  (Fintype.card_le_of_injective (Target.edge (m := m) (A := A) j) fun _ _ he => by
    cases he; rfl).trans hB.card_target_le

/-! ### The number of units at a vertex -/

private theorem minUnits_lt (hb : 0 < b) {L : Target T m A → ℕ} {w : ℕ} (hL : ∀ τ, L τ ≤ w)
    (l : VertexMove FL) : l.minUnits L < b * Fintype.card (Sym2 T.Fl) * w + 2 := by
  set s := Fintype.card (Sym2 T.Fl)
  have h1 := VertexMove.scale_mul_minUnits_le L l (n' := fun _ => w) fun q => hL _
  have hN : T.NN2 (fun _ => w) ≤ ((b * s * w : ℕ) : ℝ) ^ 2 := by
    have e1 : (∑ q : Sym2 T.Fl, if q.IsDiag then (0 : ℝ) else (w : ℝ) ^ 2) ≤ s * (w : ℝ) ^ 2 :=
      (sum_le_card_nsmul _ _ ((w : ℝ) ^ 2) fun q _ => by
        split_ifs <;> [positivity; exact le_rfl]).trans_eq (by simp [s, nsmul_eq_mul])
    rw [Tower.NN2_def]
    calc _ ≤ (b : ℝ) * (b - 1) / 2 * (s * (w : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left e1 (by cast_nlinarith)
      _ ≤ (b : ℝ) ^ 2 * ((s : ℝ) ^ 2 * (w : ℝ) ^ 2) := by
          gcongr <;> cast_nlinarith [Nat.le_self_pow two_ne_zero s]
      _ = _ := by push_cast; ring
  have h2 : √(T.NN2 fun _ => w) ≤ (b * s * w : ℕ) :=
    (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have h3 : (l.minUnits L : ℝ) ≤ (b * s * w : ℕ) + 1 := by
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 FL.scale_pos)
    cast_nlinarith [FL.scale_pos, Nat.cast_nonneg (α := ℝ) (b * s * w)]
  have : l.minUnits L ≤ b * s * w + 1 := by exact_mod_cast h3
  omega

private theorem minUnits_eq_card {L : Target T m A → ℕ} {l : VertexMove FL} {B : ℕ}
    (hB : l.minUnits L < B) :
    l.minUnits L = ((range B).filter fun s => ¬ ∃ d, (l.withKind d).Fits L s).card := by
  have e : (range B).filter (fun s => ¬ ∃ d, (l.withKind d).Fits L s) = range (l.minUnits L) := by
    ext s
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨_, hs⟩ => not_le.1 fun hle => hs ?_, fun hs => ⟨hs.trans hB, fun ⟨d, hd⟩ =>
      (Nat.sInf_le (⟨d, hd⟩ : s ∈ {t | ∃ d, (l.withKind d).Fits L t})).not_gt hs⟩⟩
    obtain ⟨d, hd⟩ := VertexMove.exists_fits_minUnits L l
    exact ⟨d, fun q hq => (hd q hq).trans (Nat.mul_le_mul_left _ hle)⟩
  rw [e, card_range]

/-! ### Choices from the loads -/

variable (R ch FL) in
/-- The choices from the loads `L x` are among the functions `H`: the indicators of the chosen
types of the stages, the numbers of units at the vertices, the indicators of the kinds of laws
that are used, and the numbers of units of the moves. -/
structure ChoicesIn (L : Inp → Target T m A → ℕ) (H : Set (Inp → ℕ)) : Prop where
  chosenType : ∀ (j : Fin J) i, {x | T.IsChosenType (edgeLoads (L x) j) i}.indicator 1 ∈ H
  minUnits : ∀ l : VertexMove FL, (fun x => l.minUnits (L x)) ∈ H
  isPicked : ∀ l : VertexMove FL, {x | l.IsPicked (L x)}.indicator 1 ∈ H
  countOfLoad : ∀ mv : Move R ch FL, (fun x => countOfLoad (L x) mv) ∈ H

private theorem ChoicesIn.mono {L : Inp → Target T m A → ℕ} (hc : ChoicesIn R ch FL L H)
    (hH : H ⊆ H') : ChoicesIn R ch FL L H' :=
  ⟨fun j i => hH (hc.chosenType j i), fun l => hH (hc.minUnits l), fun l => hH (hc.isPicked l),
    fun mv => hH (hc.countOfLoad mv)⟩

section Choices

variable {L : Inp → Target T m A → ℕ} (hY : StepBase K Y) (hB : ProgramBound R ch FL U0 U1 Y)
include hY hB

private theorem costP_fits (hm : ∀ τ, (fun x => L x τ) ∈ H) (l : VertexMove FL) {s : Inp → ℕ}
    (hs : Cost K H (Y ^ a) s) : CostP K H (Y ^ (a + 3)) fun x => l.Fits (L x) (s x) :=
  (hY.forall_mem (univ.filter fun q : Sym2 T.Fl => ¬ q.IsDiag)
    ((card_filter_le _ _).trans hB.card_pair_le) fun q _ =>
      hY.rel (fun u t => u ≤ FL.slotCount l.kind q * t)
        (Cost.of_mem (hm (.segment l.stage l.type l.vertex q))) hs).congr
    fun x => by simp only [VertexMove.Fits, mem_filter, mem_univ, true_and]

private theorem costP_isChosenType {j : ℕ} (hq : ∀ i, (fun x => T.sqLoad (edgeLoads (L x) j) i) ∈ H)
    (i : Fin h) : CostP K H (Y ^ 7) fun x => T.IsChosenType (edgeLoads (L x) j) i := by
  have h1 i : CostP K H (Y ^ 3) fun x => ∀ i', T.sqLoad (edgeLoads (L x) j) i ≤
      T.sqLoad (edgeLoads (L x) j) i' :=
    hY.forall_univ (by simpa using hB.types_le) fun i' =>
      hY.rel (· ≤ ·) (Cost.of_mem (hq i)) (Cost.of_mem (hq i'))
  refine (hY.and ((h1 i).mono (Nat.pow_le_pow_right hY.pos (by norm_num)))
    (hY.forall_mem (univ.filter (· < i)) ((card_filter_le _ _).trans (by simpa using hB.types_le))
      fun i' _ => hY.not (h1 i'))).congr fun x => ?_
  simp only [Tower.IsChosenType, IsLeast, lowerBounds, Set.mem_ofPred_eq, mem_filter, mem_univ,
    true_and]
  exact and_congr_right' ⟨fun h i' h' => not_lt.1 fun hi' => h i' hi' h',
    fun h i' hi' h' => (not_le.2 hi') (h h')⟩

private theorem cost_sqLoad (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hm : ∀ τ, (fun x => L x τ) ∈ H) (j : Fin J) (i : Fin h) :
    Cost K H (Y ^ 3) fun x => T.sqLoad (edgeLoads (L x) j) i := by
  have hle x (e : T.Ed j) : L x (.edge j.castSucc e) ^ 2 ≤ Y ^ 2 :=
    Nat.pow_le_pow_left ((hL x _).trans hB.numUnits_le) 2
  have h23 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY.pos (by norm_num)
  have e x : T.sqLoad (edgeLoads (L x) j) i =
      ∑ e ∈ univ.filter (T.ty · = i), L x (.edge j.castSucc e) ^ 2 := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by rw [edgeLoads_of_lt _ (by omega)]; rfl
  refine (hY.sum _ ((card_filter_le _ _).trans (hB.card_edge_le j.castSucc)) (fun e _ =>
    hY.op1 (· ^ 2) (Cost.of_mem (hm (.edge j.castSucc e))) fun x => hY.lt_of_le_two_mul_pow_three
      ((hle x e).trans (h23.trans (Nat.le_mul_of_pos_left _ two_pos)))) fun x =>
        hY.lt_of_le_two_mul_pow_three ?_).congr fun x => (e x).symm
  refine (sum_le_card_nsmul _ _ _ fun e _ => hle x e).trans ?_
  have := (card_filter_le univ (T.ty · = i)).trans (hB.card_edge_le j.castSucc)
  rw [smul_eq_mul]
  nlinarith [Nat.mul_le_mul_right (Y ^ 2) this, show Y * Y ^ 2 = Y ^ 3 by ring]

private theorem cost_minUnits (hb : 0 < b) (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hm : ∀ τ, (fun x => L x τ) ∈ H) (l : VertexMove FL) :
    Cost K H (Y ^ 8) fun x => l.minUnits (L x) :=
  (hY.card_filter (range Y) (by simp) fun s hs => hY.not (hY.exists_univ hB.card_kind_le
    fun d => costP_fits hY hB hm (l.withKind d) (hY.const (a := 0) s
      (hY.lt_of_le (mem_range.1 hs).le)))).congr fun x =>
        (minUnits_eq_card ((minUnits_lt hb (hL x) l).trans_le hB.units_le)).symm

private theorem costP_isPicked (hm : ∀ τ, (fun x => L x τ) ∈ H)
    (hu : ∀ l : VertexMove FL, (fun x => l.minUnits (L x)) ∈ H) (l : VertexMove FL) :
    CostP K H (Y ^ 7) fun x => l.IsPicked (L x) := by
  have h d : CostP K H (Y ^ 3) fun x => (l.withKind d).Fits (L x) (l.minUnits (L x)) :=
    costP_fits hY hB hm _ (Cost.of_mem (hu l))
  refine (hY.and ((h l.kind).mono (Nat.pow_le_pow_right hY.pos (by norm_num)))
    (hY.forall_mem (univ.filter fun d => Fintype.equivFin FL.Kind d <
      Fintype.equivFin FL.Kind l.kind) ((card_filter_le _ _).trans hB.card_kind_le)
        fun d _ => hY.not (h d))).congr fun x => ?_
  simp only [VertexMove.IsPicked, mem_filter, mem_univ, true_and]
  rfl

omit hB in
/-- Whether a relay is used is decided from the indicators of the chosen types in any number of
steps. -/
theorem costP_active
    (hi : ∀ (j : Fin J) i, {x | T.IsChosenType (edgeLoads (L x) j) i}.indicator 1 ∈ H)
    (y : Relay T m A) : CostP K H (Y ^ a) fun x => y.Active (L x) := by
  rcases y with ⟨-, -, -, -⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · exact hY.constP True
  · exact CostP.of_mem (hi j i)
  · by_cases hs : s = 0
    · exact (CostP.of_mem (hi j (T.ty e))).congr fun x => ⟨fun h _ => h, fun h => h hs⟩
    · exact (hY.constP True).congr fun x => ⟨fun _ h => absurd h hs, fun _ => trivial⟩
  · exact hY.constP True

private theorem cost_countOfLoad (hb : 0 < b) (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hm : ∀ τ, (fun x => L x τ) ∈ H)
    (hi : ∀ (j : Fin J) i, {x | T.IsChosenType (edgeLoads (L x) j) i}.indicator 1 ∈ H)
    (hu : ∀ l : VertexMove FL, (fun x => l.minUnits (L x)) ∈ H)
    (hp : ∀ l : VertexMove FL, {x | l.IsPicked (L x)}.indicator 1 ∈ H) (mv : Move R ch FL) :
    Cost K H (Y ^ 2) fun x => countOfLoad (L x) mv := by
  rcases mv with ⟨y, hy⟩ | l
  · exact hY.ite (costP_active hY hi y) (Cost.of_mem (hm y.input)) (hY.const 0 hY.zero_lt)
      (fun x => hY.lt_of_le ((hL x _).trans hB.numUnits_le)) fun _ => hY.zero_lt
  · exact hY.ite (CostP.of_mem (hp l)) (Cost.of_mem (hu l)) (hY.const 0 hY.zero_lt)
      (fun x => hY.lt_of_le ((minUnits_lt hb (hL x) l).trans_le hB.units_le).le)
      fun _ => hY.zero_lt

/-- **The choices from the loads** take five stages: the sums of the squares of the loads of the
types, the indicators of the chosen types, the numbers of units at the vertices, the indicators
of the kinds of laws that are used, and the numbers of units of the moves. -/
theorem choices_stage (hb : 0 < b) (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hS : SlpN inp (p + c * Y ^ 12) H) (hm : ∀ τ, (fun x => L x τ) ∈ H) :
    ∃ H', SlpN inp (p + (c + 5) * Y ^ 12) H' ∧ H ⊆ H' ∧ ChoicesIn R ch FL L H' := by
  have hJh : Fintype.card (Fin J × Fin h) ≤ Y ^ 2 := by
    have := hB.endTime_le
    simp only [endTime] at this
    simpa [pow_two] using Nat.mul_le_mul (show J ≤ Y by omega) hB.types_le
  have hl : Fintype.card (VertexMove FL) ≤ Y ^ 1 := by simpa using hB.card_vertexMove_le
  obtain ⟨H1, s1, u1, f1⟩ := hY.stage hS
    (fun (q : Fin J × Fin h) x => T.sqLoad (edgeLoads (L x) q.1) q.2) hJh
    (fun q => cost_sqLoad hY hB hL hm q.1 q.2) (by norm_num)
  obtain ⟨H2, s2, u2, f2⟩ := hY.stage s1
    (fun q : Fin J × Fin h => {x | T.IsChosenType (edgeLoads (L x) q.1) q.2}.indicator 1) hJh
    (fun q => costP_iff.1 (costP_isChosenType hY hB (fun i => f1 (q.1, i)) q.2)) (by norm_num)
  have m2 τ : (fun x => L x τ) ∈ H2 := u2 (u1 (hm τ))
  obtain ⟨H3, s3, u3, f3⟩ := hY.stage s2 (fun l x => l.minUnits (L x)) hl
    (cost_minUnits hY hB hb hL m2) (by norm_num)
  obtain ⟨H4, s4, u4, f4⟩ := hY.stage s3
    (fun l : VertexMove FL => {x | l.IsPicked (L x)}.indicator 1) hl
    (fun l => costP_iff.1 (costP_isPicked hY hB (fun τ => u3 (m2 τ)) f3 l)) (by norm_num)
  obtain ⟨H5, s5, u5, f5⟩ := hY.stage s4 (fun mv x => countOfLoad (L x) mv) (e := 1)
    (by simpa using hB.card_move_le) (cost_countOfLoad hY hB hb hL (fun τ => u4 (u3 (m2 τ)))
      (fun j i => u4 (u3 (f2 (j, i)))) (fun l => u4 (f3 l)) f4) (by norm_num)
  exact ⟨H5, s5, u1.trans (u2.trans (u3.trans (u4.trans u5))), fun j i => u5 (u4 (u3 (f2 (j, i)))),
    fun l => u5 (u4 (f3 l)), fun l => u5 (f4 l), f5⟩

/-! ### The tree -/

variable (hh : 0 < h)

omit hB in
private theorem costP_parent
    (hi : ∀ (j : Fin J) i, {x | T.IsChosenType (edgeLoads (L x) j) i}.indicator 1 ∈ H)
    (hhY : h ≤ Y) (P P' : T.Node) :
    CostP K H (Y ^ 2) fun x => P.parent hh (edgeLoads (L x)) = P' := by
  rcases P with _ | ⟨j, c⟩
  · exact (hY.constP (.root = P')).congr fun _ => Iff.rfl
  by_cases hj : (j : ℕ) + 1 ≤ J
  · refine (hY.exists_mem (univ.filter fun i => Tower.Node.ofChamber hj (T.hostOf i c) = P')
      ((card_filter_le _ _).trans (by simpa using hhY)) fun i _ =>
        CostP.of_mem (hi ⟨j, hj⟩ i)).congr fun x => ?_
    simp only [Tower.Node.parent, hj, dite_true, mem_filter, mem_univ, true_and,
      Tower.parentChamber, Tower.isChosenType_iff hh]
    exact ⟨fun ⟨i, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, h, rfl⟩⟩
  · exact (hY.constP (.root = P')).congr fun _ => by simp [Tower.Node.parent, hj]

private theorem cost_parentUnits (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hm : ∀ τ, (fun x => L x τ) ∈ H) (P : T.Node) :
    Cost K H (Y ^ 2) fun x => P.lift (T.parentUnits (edgeLoads (L x))) 0 := by
  rcases P with _ | ⟨j, c⟩
  · exact hY.const 0 hY.zero_lt
  have hcard := (card_filter_le univ fun e : T.Ed j => T.e0 e = c ∨ T.e1 e = c).trans
    (hB.card_edge_le j)
  refine (hY.sum _ hcard (fun e _ => Cost.of_mem (hm (.edge j e))) fun x =>
    hY.lt_of_le_two_mul_pow_three ?_).congr fun x =>
      sum_congr rfl fun e _ => (edgeLoads_of_lt _ j.isLt e).symm
  refine (sum_le_card_nsmul _ _ Y fun e _ => (hL x _).trans hB.numUnits_le).trans ?_
  rw [smul_eq_mul]
  nlinarith [Nat.mul_le_mul_right Y hcard, Nat.pow_le_pow_right hY.pos (show 2 ≤ 3 by norm_num)]

omit hY hB in
/-- The tree for the loads `L x` is among the functions `H`: the indicators of the parents of
the nodes, and the units between the nodes and their parents (`0` at the root). -/
structure TreeIn (hh : 0 < h) (L : Inp → Target T m A → ℕ) (H : Set (Inp → ℕ)) : Prop where
  parent : ∀ P P' : T.Node, {x | P.parent hh (edgeLoads (L x)) = P'}.indicator 1 ∈ H
  parentUnits : ∀ P : T.Node, (fun x => P.lift (T.parentUnits (edgeLoads (L x))) 0) ∈ H

/-- **The tree** takes two stages: the indicators of the parents of the nodes, and the units
between the nodes and their parents. -/
theorem tree_stage (hL : ∀ x τ, L x τ ≤ numUnits R ch FL U0 U1)
    (hS : SlpN inp (p + c * Y ^ 12) H) (hm : ∀ τ, (fun x => L x τ) ∈ H)
    (hc : ChoicesIn R ch FL L H) :
    ∃ H', SlpN inp (p + (c + 2) * Y ^ 12) H' ∧ H ⊆ H' ∧ TreeIn hh L H' := by
  obtain ⟨H1, s1, u1, f1⟩ := hY.stage hS
    (fun q : T.Node × T.Node => {x | q.1.parent hh (edgeLoads (L x)) = q.2}.indicator 1) (e := 2)
    (by simpa [pow_two] using Nat.mul_le_mul hB.card_node_le hB.card_node_le)
    (fun q => costP_iff.1 (costP_parent hY hh hc.chosenType hB.types_le q.1 q.2)) (by norm_num)
  obtain ⟨H2, s2, u2, f2⟩ := hY.stage s1
    (fun (P : T.Node) x => P.lift (T.parentUnits (edgeLoads (L x))) 0) (e := 1)
    (by simpa using hB.card_node_le) (cost_parentUnits hY hB hL fun τ => u1 (hm τ)) (by norm_num)
  exact ⟨H2, s2, u1.trans u2, fun P P' => u2 (f1 (P, P')), f2⟩

end Choices

/-! ### The loop over time -/

variable {nx : Inp → Fin A → Fin A → ℕ} {ox : Inp → MoveChannel R ch FL → ℕ} {lhat : ℕ}

variable (nx ox lhat) in
/-- The numbers of the plan are among the functions `H`: what does not change in time, the
choices from the loads of the plan, the numbers of units of the moves, the alive units of the
channels and the loads of the targets. -/
structure CountsIn (H : Set (Inp → ℕ)) : Prop extends StaticIn nx ox lhat H,
    ChoicesIn R ch FL (fun x => load lhat (nx x) (ox x)) H where
  count : ∀ mv, (fun x => moveCount lhat (nx x) (ox x) mv) ∈ H
  alive : ∀ ν, (fun x => alive lhat (nx x) (ox x) ν) ∈ H
  load : ∀ τ, (fun x => load lhat (nx x) (ox x) τ) ∈ H

theorem CountsIn.mono (hc : CountsIn nx ox lhat H) (hH : H ⊆ H') : CountsIn nx ox lhat H' where
  toStaticIn := hc.toStaticIn.mono hH
  toChoicesIn := hc.toChoicesIn.mono hH
  count mv := hH (hc.count mv)
  alive ν := hH (hc.alive ν)
  load τ := hH (hc.load τ)

variable (hY : StepBase K Y) (hB : ProgramBound R ch FL U0 U1 Y) (hR : InputBound nx ox U0 U1)
  (hb : 0 < b)
include hY hB hR hb

private theorem countBefore_stage (hS : SlpN inp (p + c * Y ^ 12) H) (hs : StaticIn nx ox lhat H)
    (t : ℕ) : ∃ H', SlpN inp (p + (c + 1 + 8 * t) * Y ^ 12) H' ∧ H ⊆ H' ∧
      ∀ mv, (fun x => countBefore lhat (nx x) (ox x) t mv) ∈ H' := by
  induction t with
  | zero =>
    exact hY.stage hS (fun mv x => countBefore lhat (nx x) (ox x) 0 mv) (a := 0) (e := 1)
      (by simpa using hB.card_move_le)
      (fun mv => (hY.const 0 hY.zero_lt).congr fun x => (countBefore_zero mv).symm) (by norm_num)
  | succ t ih =>
    obtain ⟨H0, s0, u0, f0⟩ := ih
    obtain ⟨H1, s1, u1, f1, g1⟩ := loads_stage hY hB hR s0 (hs.mono u0) f0
    obtain ⟨H2, s2, u2, f2⟩ := choices_stage hY hB hb
      (fun x τ => loadGiven_le_numUnits (hR.initial_le x) (hR.outcome_le x) _ τ) s1 g1
    have hc mv : Cost K H2 (Y ^ 0) fun x => countBefore lhat (nx x) (ox x) (t + 1) mv := by
      by_cases ht : mv.time = t
      · exact Cost.of_mem (f2.countOfLoad mv) |>.congr fun x => by
          simp only [countBefore_succ, ht, ↓reduceIte]
      · exact Cost.of_mem (u2 (u1 (f0 mv))) |>.congr fun x => by
          simp only [countBefore_succ, ht, ↓reduceIte]
    obtain ⟨H3, s3, u3, f3⟩ := hY.stage s2
      (fun mv x => countBefore lhat (nx x) (ox x) (t + 1) mv) (e := 1)
      (by simpa using hB.card_move_le) hc (by norm_num)
    exact ⟨H3, (show c + 1 + 8 * t + 2 + 5 + 1 = c + 1 + 8 * (t + 1) by ring) ▸ s3,
      u0.trans (u1.trans (u2.trans u3)), f3⟩

/-- **The numbers of the plan** take `11 + 8 Y` stages: what does not change in time, the loop
over time, eight stages for every time, the alive units and the loads, and the choices from the
loads. -/
theorem counts_stage (hS : SlpN inp (p + c * Y ^ 12) H) (hi : InputsIn nx ox H) :
    ∃ H', SlpN inp (p + (c + 11 + 8 * Y) * Y ^ 12) H' ∧ H ⊆ H' ∧ CountsIn nx ox lhat H' := by
  obtain ⟨H1, s1, u1, f1⟩ := static_stage (lhat := lhat) hY hB hR hS hi
  obtain ⟨H2, s2, u2, f2⟩ := countBefore_stage hY hB hR hb s1 f1 (endTime J m)
  obtain ⟨H3, s3, u3, f3, g3⟩ := loads_stage hY hB hR s2 (f1.mono u2)
    (Nf := fun x => moveCount lhat (nx x) (ox x)) f2
  obtain ⟨H4, s4, u4, f4⟩ := choices_stage (L := fun x => load lhat (nx x) (ox x)) hY hB hb
    (fun x τ => loadGiven_le_numUnits (hR.initial_le x) (hR.outcome_le x) _ τ) s3 g3
  refine ⟨H4, s4.le hY.zero_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _),
    u1.trans (u2.trans (u3.trans u4)), f1.mono (u2.trans (u3.trans u4)), f4,
    fun mv => u4 (u3 (f2 mv)), fun ν => u4 (f3 ν), fun τ => u4 (g3 τ)⟩
  have := hB.endTime_le
  omega

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Straight-line program: units -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {Pl : Placement T ch A'}
  {lhat : ℕ} {Inp : Type} {K Y N p c TM : ℕ} {inp : Fin N → Inp → Fin K} {H H' : Set (Inp → ℕ)}
  {nI : Inp → Fin A → Fin A → Fin (U0 + 1)} {oI : Inp → (moves R FL Pl).Channel → Fin U1}

variable (R FL Pl) in
/-- The bounds for the units: the numbers of slots and of units, and `TM`, are at most `Y`. -/
structure UnitBound (U0 U1 Y TM : ℕ) : Prop where
  card_slot_le : Fintype.card (MoveSlot R ch FL) ≤ Y
  card_unit_le : Fintype.card (PlanUnit R FL Pl U0 U1) ≤ Y
  padding_le : TM ≤ Y

variable (nI oI) in
/-- The numbers of initial units and the outcomes of the play are at most `U0` and `U1`. -/
theorem InputBound.ofPlan :
    InputBound (fun x => initialCounts (nI x)) (fun x => outcomeOf R FL Pl (oI x)) U0 U1 :=
  ⟨fun x a c => Nat.le_of_lt_succ (nI x a c).isLt, fun x _ => (oI x _).isLt.le⟩

/-- The units of the play are among the functions `H`: the indicators of the units given at the
slots, the numbers of units of the moves, the indicators of the numbers `k < TM` below them and,
at every slot, between the number of units given and the number of units of the move, the
indicators of the units left at the end and of the good outcomes, and the indicator of the bound
for the initial units. -/
structure UnitsIn (nI : Inp → Fin A → Fin A → Fin (U0 + 1))
    (oI : Inp → (moves R FL Pl).Channel → Fin U1) (lhat TM : ℕ) (H : Set (Inp → ℕ)) : Prop where
  given : ∀ (z : MoveSlot R ch FL) (u : PlanUnit R FL Pl U0 U1),
    {x | u ∈ givenUnits R FL Pl lhat (nI x) (oI x) z}.indicator 1 ∈ H
  count : ∀ mv : Move R ch FL,
    (fun x => moveCount lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) mv) ∈ H
  lt_count : ∀ (mv : Move R ch FL) (k : Fin TM), {x | (k : ℕ) <
    moveCount lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) mv}.indicator 1 ∈ H
  padding : ∀ (z : MoveSlot R ch FL) (k : Fin TM),
    {x | (givenUnits R FL Pl lhat (nI x) (oI x) z).card ≤ k ∧ (k : ℕ) <
      moveCount lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) z.1}.indicator 1 ∈ H
  cur : ∀ u : PlanUnit R FL Pl U0 U1, {x | u ∈ (towerPlan R FL Pl lhat U0 U1).cur (nI x) (oI x)
    (Fintype.card (Move R ch FL))}.indicator 1 ∈ H
  good : ∀ mv : Move R ch FL, {x | GoodOutcome lhat (initialCounts (nI x))
    (outcomeOf R FL Pl (oI x)) mv}.indicator 1 ∈ H
  allGood : {x | ∀ mv : Move R ch FL, GoodOutcome lhat (initialCounts (nI x))
    (outcomeOf R FL Pl (oI x)) mv}.indicator 1 ∈ H
  initialBound : {x | InitialBound lhat (initialCounts (nI x))}.indicator 1 ∈ H

theorem UnitsIn.mono (hu : UnitsIn nI oI lhat TM H) (hH : H ⊆ H') : UnitsIn nI oI lhat TM H' :=
  ⟨fun z u => hH (hu.given z u), fun mv => hH (hu.count mv), fun mv k => hH (hu.lt_count mv k),
    fun z k => hH (hu.padding z k), fun u => hH (hu.cur u), fun mv => hH (hu.good mv),
    hH hu.allGood, hH hu.initialBound⟩

variable (hY : StepBase K Y) (hB : ProgramBound R ch FL U0 U1 Y)
  (hB' : UnitBound R FL Pl U0 U1 Y TM)
include hY hB hB'

omit hB hB' in
private theorem costP_isAlive (ha : CountsIn (fun x => initialCounts (nI x))
      (fun x => outcomeOf R FL Pl (oI x)) lhat H) (u : PlanUnit R FL Pl U0 U1) :
    CostP K H (Y ^ 2) fun x => IsAlive R FL Pl lhat (nI x) (oI x) u := by
  rcases u with ⟨a, c, k⟩ | ⟨ν, k⟩
  · exact hY.and (CostP.of_mem ha.initialBound) (hY.rel1 (k < ·) (Cost.of_mem (ha.initial a c)))
  · exact hY.rel1 (k < ·) (Cost.of_mem (ha.alive _))

omit hB in
private theorem cost_unitRank
    (hal : ∀ u, {x | IsAlive R FL Pl lhat (nI x) (oI x) u}.indicator 1 ∈ H)
    (u : PlanUnit R FL Pl U0 U1) :
    Cost K H (Y ^ 2) fun x => unitRank R FL Pl lhat (nI x) (oI x) u := by
  refine (hY.card_filter (univ.filter fun v => unitTarget R FL Pl v = unitTarget R FL Pl u ∧
    unitIndex R FL Pl v < unitIndex R FL Pl u) ((card_filter_le _ _).trans hB'.card_unit_le)
      fun v _ => CostP.of_mem (hal v)).congr fun x => ?_
  rw [unitRank, rk_eq]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_aliveUnits]
  tauto

omit hB hB' in
private theorem costP_mem_givenUnits (ha : CountsIn (fun x => initialCounts (nI x))
      (fun x => outcomeOf R FL Pl (oI x)) lhat H)
    (hal : ∀ u, {x | IsAlive R FL Pl lhat (nI x) (oI x) u}.indicator 1 ∈ H)
    (hrk : ∀ u, (fun x => unitRank R FL Pl lhat (nI x) (oI x) u) ∈ H) (z : MoveSlot R ch FL)
    (u : PlanUnit R FL Pl U0 U1) :
    CostP K H (Y ^ 5) fun x => u ∈ givenUnits R FL Pl lhat (nI x) (oI x) z := by
  rcases z with ⟨⟨y, hy⟩ | l, e⟩
  · exact (hY.and (costP_active hY ha.chosenType y) (hY.and (CostP.of_mem (hal u))
      (hY.constP _))).congr fun x => mem_givenUnits_relay.symm
  · exact (hY.and (CostP.of_mem (ha.isPicked l)) (hY.and (CostP.of_mem (hal u)) (hY.and
      (hY.constP _) (hY.and
        (hY.rel (fun s t => FL.slotRank l.kind e * s ≤ t) (Cost.of_mem (ha.count _))
          (Cost.of_mem (hrk u)))
        (hY.rel (fun s t => t < (FL.slotRank l.kind e + 1) * s) (Cost.of_mem (ha.count _))
          (Cost.of_mem (hrk u))))))).congr fun x => mem_givenUnits_vertex.symm

omit hB in
private theorem costP_mem_cur (ha : CountsIn (fun x => initialCounts (nI x))
      (fun x => outcomeOf R FL Pl (oI x)) lhat H)
    (hg : ∀ z u, {x | u ∈ givenUnits R FL Pl lhat (nI x) (oI x) z}.indicator 1 ∈ H)
    (u : PlanUnit R FL Pl U0 U1) : CostP K H (Y ^ 4) fun x =>
      u ∈ (towerPlan R FL Pl lhat U0 U1).cur (nI x) (oI x) (Fintype.card (Move R ch FL)) := by
  have h1 : CostP K H (Y ^ 3) fun x => u.index < u.count (nI x) (oI x) := by
    rcases u with ⟨a, c, k⟩ | ⟨ν, k⟩
    · exact hY.rel1 (k < ·) (Cost.of_mem (ha.initial a c))
    · exact (hY.rel1 (fun s => k < s + 1) (Cost.of_mem (ha.outcome (moveChannelEquiv R FL Pl ν))))
        |>.congr fun x => by simp [outcomeOf, UnitId.index, UnitId.count]
  refine (hY.and h1 (hY.not (hY.exists_univ hB'.card_slot_le fun z => CostP.of_mem (hg z u))))
    |>.congr fun x => ?_
  rw [Plan.mem_cur, Plan.mem_seenAt_end]
  refine and_congr_right' ⟨fun h z _ hz => h ⟨_, hz⟩, fun h ⟨z, hz⟩ =>
    h ((moveSlotEquiv R FL Pl).symm z) ((moveSlotEquiv R FL Pl).symm z).1.isLt ?_⟩
  simpa [towerPlan] using hz

omit hB' in
private theorem costP_goodOutcome (ha : CountsIn (fun x => initialCounts (nI x))
      (fun x => outcomeOf R FL Pl (oI x)) lhat H) (mv : Move R ch FL) :
    CostP K H (Y ^ 4) fun x =>
      GoodOutcome lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) mv := by
  rcases mv with ⟨y, hy⟩ | l
  · exact hY.forall_univ (by simpa using (show 2 ≤ Y by have := hY.three_le; omega)) fun ν =>
      hY.rel (· = ·) (Cost.of_mem (ha.outcome _)) (Cost.of_mem (ha.count _))
  · exact hY.and (hY.rel (fun q t => r * b * q ≤ FL.lengthBound * t ^ 2)
      (Cost.of_mem (ha.sqOutcome l)) (Cost.of_mem (ha.count _)))
      (hY.forall_univ (hB.card_law_channel_le l) fun ν =>
        hY.rel (· ≤ ·) (Cost.of_mem (ha.count _)) (Cost.of_mem (ha.outcome _)))

/-- **The units** take nine stages: the indicators of the alive units, their ranks, the
indicators of the units given at the slots and their numbers, the indicators of the numbers below
`TM` that are below the numbers of units of the moves, and below them and at least the numbers
of units given at the slots, the indicators of the units left at the end, and those of the good
outcomes of every move and of all moves. -/
theorem units_stage (hS : SlpN inp (p + c * Y ^ 12) H)
    (ha : CountsIn (fun x => initialCounts (nI x)) (fun x => outcomeOf R FL Pl (oI x)) lhat H) :
    ∃ H', SlpN inp (p + (c + 9) * Y ^ 12) H' ∧ H ⊆ H' ∧ UnitsIn nI oI lhat TM H' := by
  have hun : Fintype.card (PlanUnit R FL Pl U0 U1) ≤ Y ^ 1 := by simpa using hB'.card_unit_le
  have hsq {α β : Type} [Fintype α] [Fintype β] (h1 : Fintype.card α ≤ Y)
      (h2 : Fintype.card β ≤ Y) : Fintype.card (α × β) ≤ Y ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul h1 h2
  have hTM : Fintype.card (Fin TM) ≤ Y := by simpa using hB'.padding_le
  obtain ⟨H1, s1, u1, f1⟩ := hY.stage hS
    (fun u => {x | IsAlive R FL Pl lhat (nI x) (oI x) u}.indicator 1) hun
    (fun u => costP_iff.1 (costP_isAlive hY ha u)) (by norm_num)
  obtain ⟨H2, s2, u2, f2⟩ := hY.stage s1 (fun u x => unitRank R FL Pl lhat (nI x) (oI x) u) hun
    (cost_unitRank hY hB' f1) (by norm_num)
  have a2 := ha.mono (u1.trans u2)
  obtain ⟨H3, s3, u3, f3⟩ := hY.stage s2 (fun q : MoveSlot R ch FL × PlanUnit R FL Pl U0 U1 =>
      {x | q.2 ∈ givenUnits R FL Pl lhat (nI x) (oI x) q.1}.indicator 1)
    (hsq hB'.card_slot_le hB'.card_unit_le)
    (fun q => costP_iff.1 (costP_mem_givenUnits hY a2 (fun u => u2 (f1 u)) f2 q.1 q.2))
    (by norm_num)
  have g3 z u : {x | u ∈ givenUnits R FL Pl lhat (nI x) (oI x) z}.indicator 1 ∈ H3 := f3 (z, u)
  obtain ⟨H4, s4, u4, f4⟩ := hY.stage s3
    (fun z x => (givenUnits R FL Pl lhat (nI x) (oI x) z).card) (e := 1)
    (by simpa using hB'.card_slot_le) (fun z => (hY.card_filter (a := 0) univ hB'.card_unit_le
      fun u _ => CostP.of_mem (g3 z u)).congr fun x => by rw [filter_mem_eq_inter, univ_inter])
    (by norm_num)
  have a4 := a2.mono (u3.trans u4)
  obtain ⟨H5, s5, u5, f5⟩ := hY.stage s4 (fun q : Move R ch FL × Fin TM => {x | (q.2 : ℕ) <
      moveCount lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) q.1}.indicator 1)
    (hsq hB.card_move_le hTM)
    (fun q => costP_iff.1 (hY.rel1 (a := 0) _ (Cost.of_mem (a4.count q.1)))) (by norm_num)
  obtain ⟨H6, s6, u6, f6⟩ := hY.stage s5 (fun q : MoveSlot R ch FL × Fin TM =>
      {x | (givenUnits R FL Pl lhat (nI x) (oI x) q.1).card ≤ q.2 ∧ (q.2 : ℕ) <
        moveCount lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) q.1.fst}.indicator 1)
    (hsq hB'.card_slot_le hTM) (fun q => costP_iff.1 (hY.and (hY.rel1 (a := 0) (· ≤ q.2)
      (Cost.of_mem (u5 (f4 q.1)))) (hY.rel1 _ (Cost.of_mem (u5 (a4.count q.1.fst))))))
    (by norm_num)
  have a6 := a4.mono (u5.trans u6)
  obtain ⟨H7, s7, u7, f7⟩ := hY.stage s6 (fun u => {x | u ∈ (towerPlan R FL Pl lhat U0 U1).cur
      (nI x) (oI x) (Fintype.card (Move R ch FL))}.indicator 1) hun
    (fun u => costP_iff.1 (costP_mem_cur hY hB' a6 (fun z u => u6 (u5 (u4 (g3 z u)))) u))
    (by norm_num)
  have a7 := a6.mono u7
  obtain ⟨H8, s8, u8, f8⟩ := hY.stage s7 (fun mv => {x | GoodOutcome lhat (initialCounts (nI x))
      (outcomeOf R FL Pl (oI x)) mv}.indicator 1) (e := 1) (by simpa using hB.card_move_le)
    (fun mv => costP_iff.1 (costP_goodOutcome hY hB a7 mv)) (by norm_num)
  obtain ⟨H9, s9, u9, f9⟩ := hY.stage s8 (κ := Unit) (fun _ => {x | ∀ mv,
      GoodOutcome lhat (initialCounts (nI x)) (outcomeOf R FL Pl (oI x)) mv}.indicator 1)
    (e := 0) (by simp) (fun _ => costP_iff.1 (hY.forall_univ (a := 0) hB.card_move_le
      fun mv => CostP.of_mem (f8 mv))) (by norm_num)
  have v := u8.trans u9
  exact ⟨H9, s9, u1.trans (u2.trans (u3.trans (u4.trans (u5.trans (u6.trans (u7.trans v)))))),
    fun z u => v (u7 (u6 (u5 (u4 (g3 z u))))), fun mv => v (a7.count mv),
    fun mv k => v (u7 (u6 (f5 (mv, k)))), fun z k => v (u7 (f6 (z, k))), fun u => v (f7 u),
    fun mv => u9 (f8 mv), f9 (), v a7.initialBound⟩

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end
