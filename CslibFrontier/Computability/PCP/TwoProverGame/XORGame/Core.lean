/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame.TsirelsonVectors
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Tactic.SumRing

/-!
# General XOR games, classical bias, and Tsirelson vector characterization

In a binary nonlocal game (`TwoProverGame X Y Bool Bool`), Alice and Bob each answer one bit; it is
an **XOR game** (`Cslib.PCP.TwoProverGame.IsXORGame`, `Cslib.PCP.TwoProverGame.xorGame`) when the
referee's verdict depends only on `a ^^ b`
([Cleve, Høyer, Toner, Watrous, §5][CleveHoyerTonerWatrous2004], `arXiv:quant-ph/0404076v2`).

## Main definitions

* `Cslib.PCP.TwoProverGame.IsXORGame`: predicate that acceptance depends only on `a ^^ b`.
* `Cslib.PCP.TwoProverGame.xorGame`: canonical XOR game for question distribution `μ` and target
  parity `f`.
* `Cslib.PCP.TwoProverGame.trivialWinProb`: trivial random winning probability `τ(G)`.
* `Cslib.PCP.TwoProverGame.xorCoeff`: bias coefficient `V(0 | x, y) - V(1 | x, y)`.

## Main results

* `Cslib.PCP.TwoProverGame.value_sub_trivialWinProb`: classical bias formula `ω_c(G) - τ(G)`.
* `Cslib.PCP.TwoProverGame.exists_max_unit_vectors_xorGame` and
  `Cslib.PCP.TwoProverGame.quantumValue_sub_trivialWinProb`:
  [Cleve, Høyer, Toner, Watrous, §5.3, Proposition 5][CleveHoyerTonerWatrous2004].
* `Cslib.PCP.TwoProverGame.exists_maxEntangled_optimal_strategy`:
  [Cleve, Høyer, Toner, Watrous, §5.4, Theorem 10][CleveHoyerTonerWatrous2004].

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Quantum Finset Real
open Cslib.BitString (signVal)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

section XOR

variable {X Y : Type*}

/-- A binary game is an **XOR game** when its acceptance predicate depends only on `a ^^ b`
([Cleve, Høyer, Toner, Watrous, §5][CleveHoyerTonerWatrous2004]). -/
@[expose] def IsXORGame (G : TwoProverGame X Y Bool Bool) : Prop :=
  ∀ x y a b, G.accepts x y a b ↔ G.accepts x y (a ^^ b) false

/-- The canonical **XOR game** with question distribution `μ` and target parity `f x y`, accepted
when `(a ^^ b) = f x y`. -/
@[expose] noncomputable def xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    TwoProverGame X Y Bool Bool where
  questions := μ
  accepts x y a b := (a ^^ b) = f x y

instance (μ : PMF (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) (a b : Bool) :
    Decidable ((xorGame μ f).accepts x y a b) :=
  inferInstanceAs (Decidable ((a ^^ b) = f x y))

theorem isXORGame_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).IsXORGame := by
  intro x y a b
  simp [xorGame]

/-- `chsh` is the uniform `xorGame` for `x && y`. -/
theorem chsh_eq_xorGame :
    chsh = xorGame (uniformOfFintype (Bool × Bool)) (fun x y => x && y) :=
  rfl

/-- The **trivial random winning probability** `τ(G)` when Alice and Bob ignore their questions and
output independent uniform bits
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
noncomputable def trivialWinProb (G : TwoProverGame X Y Bool Bool) : ℝ :=
  G.answersWinProb (fun _ _ => uniformOfFintype (Bool × Bool))

theorem trivialWinProb_eq (G : TwoProverGame X Y Bool Bool) :
    G.trivialWinProb = G.answersWinProb (fun _ _ => uniformOfFintype (Bool × Bool)) := by
  rfl

/-- The XOR bias coefficient `V(0 | x, y) - V(1 | x, y)` in `{ -1, 0, 1 }`. -/
@[expose]
def xorCoeff (G : TwoProverGame X Y Bool Bool) [∀ x y a b, Decidable (G.accepts x y a b)]
    (x : X) (y : Y) : ℝ :=
  (if G.accepts x y false false then 1 else 0) - (if G.accepts x y true false then 1 else 0)

@[simp] theorem xorCoeff_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) :
    (xorGame μ f).xorCoeff x y = signVal (f x y) := by
  cases h : f x y <;> simp [xorCoeff, xorGame, signVal, h]

section FiniteQuestions

variable [Fintype X] [Fintype Y]

/-- Explicit sum formula for `τ(G)` on an XOR game, matching
`τ(G) = ½ ∑_{c ∈ {0,1}} ∑_{x,y} π(x,y) V(c | x,y)`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem trivialWinProb_eq_sum {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    G.trivialWinProb = (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal *
      ((if G.accepts x y false false then (1 : ℝ) else 0) +
        (if G.accepts x y true false then 1 else 0)) := by
  have hunif (p : Bool × Bool) : ((uniformOfFintype (Bool × Bool)) p).toReal = 1 / 4 := by
    rw [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool]
    norm_num
  have h01 (x : X) (y : Y) : G.accepts x y false true = G.accepts x y true false :=
    propext (hG x y false true)
  have h11 (x : X) (y : Y) : G.accepts x y true true = G.accepts x y false false :=
    propext (hG x y true true)
  have hite (p : Prop) [Decidable p] :
      (if p then (1 / 4 : ℝ) else 0) = (1 / 4 : ℝ) * if p then 1 else 0 := by split_ifs <;> ring
  sum_ring [trivialWinProb, answersWinProb_eq_sum, Fintype.sum_bool, hunif, h01, h11, hite]

end FiniteQuestions

@[simp] theorem trivialWinProb_xorGame [Finite X] [Finite Y] (μ : PMF (X × Y))
    (f : X → Y → Bool) :
    (xorGame μ f).trivialWinProb = 1 / 2 := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [trivialWinProb_eq_sum (isXORGame_xorGame μ f)]
  have h1 (x : X) (y : Y) :
      ((if (xorGame μ f).accepts x y false false then (1 : ℝ) else 0) +
        (if (xorGame μ f).accepts x y true false then 1 else 0)) = 1 := by
    cases h : f x y <;> simp [xorGame, h]
  simp_rw [h1, mul_one]
  have hsum : (∑ x : X, ∑ y : Y, (μ (x, y)).toReal) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun p => (μ p).toReal)]
    exact Cslib.Probability.PMF.sum_toReal μ
  dsimp only [xorGame]
  rw [hsum, mul_one]

section FiniteQuestions2

variable [Fintype X] [Fintype Y]

/-- Quantum advantage over the trivial random strategy in terms of `S.correlation`
([Cleve, Høyer, Toner, Watrous, proof of Proposition 5][CleveHoyerTonerWatrous2004]). -/
theorem quantumWinProb_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) :
    G.quantumWinProb S - G.trivialWinProb =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal * G.xorCoeff x y * S.correlation x y := by
  rw [quantumWinProb_eq_sum, trivialWinProb_eq_sum hG, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_p := S.sum_prob x y
  have hcorr := S.correlation_eq x y
  rw [Fintype.sum_bool] at hsum_p ⊢
  simp only [Fintype.sum_bool] at hsum_p ⊢
  change (G.questions (x, y)).toReal *
      ((if G.accepts x y true true then S.prob x y true true else 0) +
        (if G.accepts x y true false then S.prob x y true false else 0) +
        ((if G.accepts x y false true then S.prob x y false true else 0) +
          (if G.accepts x y false false then S.prob x y false false else 0))) - _ = _
  have h01 : G.accepts x y false true = G.accepts x y true false := propext (hG x y false true)
  have h11 : G.accepts x y true true = G.accepts x y false false := propext (hG x y true true)
  unfold xorCoeff
  by_cases hf : G.accepts x y false false <;> by_cases ht : G.accepts x y true false <;>
    simp only [h01, h11, hf, ht, ↓reduceIte]
  · linear_combination (G.questions (x, y)).toReal * hsum_p
  · linear_combination (1 / 2 : ℝ) * (G.questions (x, y)).toReal * (hsum_p - hcorr)
  · linear_combination (1 / 2 : ℝ) * (G.questions (x, y)).toReal * (hsum_p + hcorr)
  · ring

/-- Deterministic advantage over `τ(G)` as a `±1` sign bilinear form. -/
theorem winProb_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame)
    (ha : X → Bool) (hb : Y → Bool) :
    G.winProb ha hb - G.trivialWinProb =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y)) := by
  rw [← G.quantumWinProb_ofDeterministic ha hb, quantumWinProb_sub_trivialWinProb hG]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [QuantumStrategy.correlation_eq]
  have hp (a b : Bool) :
      (QuantumStrategy.ofDeterministic ha hb).prob x y a b =
        if a = ha x ∧ b = hb y then 1 else 0 := by
    simp only [QuantumStrategy.prob_eq, QuantumStrategy.ofDeterministic, POVM.const]
    by_cases h1 : a = ha x <;> by_cases h2 : b = hb y <;> simp [h1, h2]
  simp only [hp]
  cases ha x <;> cases hb y <;> simp [signVal]

/-- **Classical bias characterization of XOR games**
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]):
`ω_c(G) - τ(G) = ½ max_{a,b : {±1}} ∑_{x,y} π(x,y) xorCoeff(x,y) a(x) b(y)`. -/
theorem value_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    G.value - G.trivialWinProb =
      (1 / 2 : ℝ) * ⨆ (ha : X → Bool) (hb : Y → Bool),
        ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y)) := by
  let B (ha : X → Bool) (hb : Y → Bool) : ℝ :=
    ∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y))
  have hb_bdd1 (ha : X → Bool) : BddAbove (Set.range (B ha)) := (Set.finite_range _).bddAbove
  have hb_bdd2 : BddAbove (Set.range fun ha : X → Bool => ⨆ hb : Y → Bool, B ha hb) :=
    (Set.finite_range _).bddAbove
  obtain ⟨ha₀, hb₀, hmax⟩ := G.exists_winProb_eq_value
  apply le_antisymm
  · rw [← hmax, winProb_sub_trivialWinProb hG ha₀ hb₀]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (le_ciSup (hb_bdd1 ha₀) hb₀).trans (le_ciSup hb_bdd2 ha₀)
  · obtain ⟨ha₁, hha₁⟩ := exists_eq_ciSup_of_finite (f := fun ha : X → Bool => ⨆ hb, B ha hb)
    obtain ⟨hb₁, hhb₁⟩ := exists_eq_ciSup_of_finite (f := B ha₁)
    rw [← hha₁, ← hhb₁]
    change (1 / 2 : ℝ) * B ha₁ hb₁ ≤ G.value - G.trivialWinProb
    rw [← winProb_sub_trivialWinProb hG ha₁ hb₁]
    linarith [G.winProb_le_value ha₁ hb₁]

/-- **Proposition 5 (attainment form)** of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]: for every XOR game `G` on
nonempty finite question sets and `m = min(|X|, |Y|)`, there exist real unit vectors in `ℝ^m`
maximizing the vector objective across all dimensions and attaining `ω_q(G) - τ(G)`. -/
theorem exists_max_unit_vectors_xorGame [Nonempty X] [Nonempty Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    let m := min (Fintype.card X) (Fintype.card Y)
    ∃ (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧
      (∀ {M : ℕ} (u' : X → EuclideanSpace ℝ (Fin M)) (v' : Y → EuclideanSpace ℝ (Fin M)),
        (∀ x, ‖u' x‖ = 1) → (∀ y, ‖v' y‖ = 1) →
        ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u' x) (v' y) ≤
          ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y)) ∧
      G.quantumValue - G.trivialWinProb =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y) := by
  intro m
  have hm_pos : 0 < m := lt_min Fintype.card_pos Fintype.card_pos
  let W (x : X) (y : Y) : ℝ := (G.questions (x, y)).toReal * G.xorCoeff x y
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have : Nonempty Sph :=
    ⟨⟨EuclideanSpace.single ⟨0, hm_pos⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Dom := (X → Sph) × (Y → Sph)
  let F (uv : Dom) : ℝ :=
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (uv.1 x : EuclideanSpace ℝ (Fin m)) (uv.2 y)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum Finset.univ fun x _ =>
      continuous_finsetSum Finset.univ fun y _ => ?_
    exact continuous_const.mul <| Continuous.inner
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst))
      (continuous_subtypeVal.comp ((continuous_apply y).comp continuous_snd))
  obtain ⟨⟨u₀, v₀⟩, _, hmax_dom⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.continuousOn
  let u (x : X) : EuclideanSpace ℝ (Fin m) := (u₀ x).val
  let v (y : Y) : EuclideanSpace ℝ (Fin m) := (v₀ y).val
  have hu (x : X) : ‖u x‖ = 1 := mem_sphere_zero_iff_norm.mp (u₀ x).property
  have hv (y : Y) : ‖v y‖ = 1 := mem_sphere_zero_iff_norm.mp (v₀ y).property
  have hmax_all : ∀ {M : ℕ} (u' : X → EuclideanSpace ℝ (Fin M)) (v' : Y → EuclideanSpace ℝ (Fin M)),
      (∀ x, ‖u' x‖ = 1) → (∀ y, ‖v' y‖ = 1) →
      ∑ x : X, ∑ y : Y, W x y * inner ℝ (u' x) (v' y) ≤
        ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := by
    intro M u' v' hu' hv'
    obtain ⟨u'', v'', hu'', hv'', hle⟩ := exists_unit_vectors_dim_min W u' hu' v' hv'
    let p : Dom :=
      (fun x => ⟨u'' x, mem_sphere_zero_iff_norm.mpr (hu'' x)⟩,
        fun y => ⟨v'' y, mem_sphere_zero_iff_norm.mpr (hv'' y)⟩)
    exact hle.trans (isMaxOn_iff.mp hmax_dom p (Set.mem_univ p))
  refine ⟨u, v, hu, hv, fun u' v' hu' hv' => hmax_all u' v' hu' hv', ?_⟩
  let S_opt := QuantumStrategy.ofUnitVectors u hu v hv
  have hS_opt : G.quantumWinProb S_opt = G.trivialWinProb +
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := by
    have hsub := quantumWinProb_sub_trivialWinProb hG S_opt
    dsimp only [S_opt] at hsub
    simp only [QuantumStrategy.correlation_ofUnitVectors] at hsub
    linarith
  have hval_le : G.quantumValue ≤ G.quantumWinProb S_opt := by
    refine G.quantumValue_le (G.quantumWinProb_nonneg S_opt) fun {ι κ} _ _ _ _ S => ?_
    obtain ⟨M, _, uS, vS, huS, hvS, hcorrS⟩ := S.exists_unit_vectors_correlation
    have hsubS := quantumWinProb_sub_trivialWinProb hG S
    have hrew : (∑ x : X, ∑ y : Y, W x y * S.correlation x y) =
        ∑ x : X, ∑ y : Y, W x y * inner ℝ (uS x) (vS y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hcorrS]
    have hle := hmax_all uS vS huS hvS
    linarith
  have hopt_le : G.quantumWinProb S_opt ≤ G.quantumValue := G.quantumWinProb_le_quantumValue S_opt
  linarith

/-- **Proposition 5 (supremum / SDP form)** of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]: `ω_q(G) - τ(G)` is half the
supremum over real unit vectors in `ℝ^(min(|X|, |Y|))`. -/
theorem quantumValue_sub_trivialWinProb [Nonempty X] [Nonempty Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    let m := min (Fintype.card X) (Fintype.card Y)
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
    G.quantumValue - G.trivialWinProb =
      (1 / 2 : ℝ) * ⨆ (u : X → Sph) (v : Y → Sph),
        ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y *
            inner ℝ (u x : EuclideanSpace ℝ (Fin m)) (v y) := by
  intro m Sph
  obtain ⟨u₀, v₀, hu₀, hv₀, hmax, hval⟩ := exists_max_unit_vectors_xorGame hG
  let obj (u : X → Sph) (v : Y → Sph) : ℝ :=
    ∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y *
        inner ℝ (u x : EuclideanSpace ℝ (Fin m)) (v y)
  let topVal : ℝ :=
    ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u₀ x) (v₀ y)
  let uSph : X → Sph := fun x => ⟨u₀ x, mem_sphere_zero_iff_norm.mpr (hu₀ x)⟩
  let vSph : Y → Sph := fun y => ⟨v₀ y, mem_sphere_zero_iff_norm.mpr (hv₀ y)⟩
  have : Nonempty Sph := ⟨uSph (Classical.arbitrary X)⟩
  have hub (u : X → Sph) (v : Y → Sph) : obj u v ≤ topVal :=
    hmax (fun x => (u x).val) (fun y => (v y).val)
      (fun x => mem_sphere_zero_iff_norm.mp (u x).property)
      (fun y => mem_sphere_zero_iff_norm.mp (v y).property)
  have hbdd1 (u : X → Sph) : BddAbove (Set.range (obj u)) :=
    ⟨topVal, Set.forall_mem_range.mpr (hub u)⟩
  have hbdd2 : BddAbove (Set.range fun u : X → Sph => ⨆ v : Y → Sph, obj u v) :=
    ⟨topVal, Set.forall_mem_range.mpr fun u => ciSup_le (hub u)⟩
  have heq : (⨆ (u : X → Sph) (v : Y → Sph), obj u v) = topVal := by
    apply le_antisymm
    · exact ciSup_le fun u => ciSup_le (hub u)
    · calc
        topVal = obj uSph vSph := rfl
        _ ≤ ⨆ v : Y → Sph, obj uSph v := le_ciSup (hbdd1 uSph) vSph
        _ ≤ ⨆ (u : X → Sph) (v : Y → Sph), obj u v := le_ciSup hbdd2 uSph
  rw [hval, heq]

/-- **Theorem 10** of [Cleve, Høyer, Toner, Watrous, §5.4][CleveHoyerTonerWatrous2004]: every XOR
game on nonempty finite question sets has an optimal quantum strategy sharing a maximally entangled
state on `⌈min(|X|, |Y|) / 2⌉` qubits. -/
theorem exists_maxEntangled_optimal_strategy [Nonempty X] [Nonempty Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    let k := (min (Fintype.card X) (Fintype.card Y) + 1) / 2
    ∃ S : QuantumStrategy X Y Bool Bool (Fin k → Bool) (Fin k → Bool),
      S.state = maxEntangled (Fin k → Bool) ∧ G.quantumWinProb S = G.quantumValue := by
  classical
  intro k
  obtain ⟨u, v, hu, hv, _, hval⟩ := exists_max_unit_vectors_xorGame hG
  let S := QuantumStrategy.ofUnitVectors u hu v hv
  refine ⟨S, rfl, ?_⟩
  have hsub := quantumWinProb_sub_trivialWinProb hG S
  dsimp only [S] at hsub
  simp only [QuantumStrategy.correlation_ofUnitVectors] at hsub
  linarith

end FiniteQuestions2

end XOR

end Cslib.PCP.TwoProverGame
