/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.LampComparison
public import CslibFrontier.Probability.MarkovChain.LampWalk
public import CslibFrontier.Probability.Product

/-!
# The physical walk and the demand move on lamps and reservoirs

The two walks of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1] as Markov chains on
reservoirs `Fin r → V` and lamp arrays `Fin m → A`:

* the *physical walk* `Cslib.Probability.MarkovChain.Lamp.physWalk`: with probability `1 - 1/r` a
  uniform cell moves by the kernel `P`, otherwise the hash of the reservoir is added to a uniform
  lamp. It is equivariant (`Cslib.Probability.MarkovChain.Lamp.isEquivariant_physWalk`), and from
  independent cells of law `π` and uniform lamps its energy is `physEnergy`
  (`Cslib.Probability.MarkovChain.Lamp.crossEnergy_physWalk`);
* the *demand move* `Cslib.Probability.MarkovChain.Lamp.demandWalk`: at a reservoir in `B` all
  lamps are refreshed uniformly, elsewhere it holds. Its energy is `demandEnergy`
  (`Cslib.Probability.MarkovChain.Lamp.crossEnergy_demandWalk`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Lamp

/-- A move of the physical walk: a cell, a kind, and a lamp. A move of kind `0` adds the hash of
the reservoir to its lamp; any other kind moves its cell. -/
structure Move (r m : ℕ) where
  /-- The cell moved by a move of nonzero kind. -/
  cell : Fin r
  /-- The kind of the move: `0` for a lamp addition. -/
  kind : Fin r
  /-- The lamp written by a move of kind `0`. -/
  lamp : Fin m
deriving DecidableEq

namespace Move

variable {r m : ℕ}

/-- Moves as triples. -/
@[expose] def equiv : Move r m ≃ Fin r × Fin r × Fin m where
  toFun t := (t.cell, t.kind, t.lamp)
  invFun := fun ⟨i, k, j⟩ => ⟨i, k, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype (Move r m) := Fintype.ofEquiv _ equiv.symm

instance [NeZero r] [NeZero m] : Nonempty (Move r m) := ⟨⟨0, 0, 0⟩⟩

theorem card : Fintype.card (Move r m) = r * (r * m) := by
  rw [Fintype.card_congr equiv]; simp

theorem sum_eq {β : Type*} [AddCommMonoid β] (f : Move r m → β) :
    ∑ t, f t = ∑ i, ∑ k, ∑ j, f ⟨i, k, j⟩ := by
  rw [← equiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

end Move

variable {V A : Type} [Fintype A] [AddCommGroup A] {r m : ℕ}

/-- One physical step from the reservoir `u` with lamps at zero: for a uniform move, add the hash
to its lamp if its kind is `0`, otherwise move its cell by `P`. -/
@[expose] noncomputable def physStep [NeZero r] [NeZero m] (P : V → PMF V)
    (hash : (Fin r → V) → A) (u : Fin r → V) : PMF ((Fin r → V) × (Fin m → A)) :=
  (PMF.uniformOfFintype (Move r m)).bind fun t =>
    if t.kind.val = 0 then PMF.pure (u, Pi.single t.lamp (hash u))
    else (P (u t.cell)).map fun v => (Function.update u t.cell v, 0)

/-- The physical walk: a physical step followed by the translation of the lamps. -/
@[expose] noncomputable def physWalk [NeZero r] [NeZero m] (P : V → PMF V)
    (hash : (Fin r → V) → A) : MarkovChain ((Fin r → V) × (Fin m → A)) :=
  ⟨fun p => (physStep P hash p.1).map (shift p.2)⟩

omit [Fintype A] in
theorem isEquivariant_physWalk [NeZero r] [NeZero m] (P : V → PMF V)
    (hash : (Fin r → V) → A) : IsEquivariant (physWalk (m := m) P hash) := by
  intro u s
  change (physStep P hash u).map (shift s) =
    ((physStep P hash u).map (shift 0)).map (shift s)
  rw [PMF.map_comp]
  congr 1
  funext p
  simp [shift]

/-- Counting the triples: `∑_k (if k = 0 then c else d) = c + (r - 1) d`. -/
theorem sum_fin_ite_zero [NeZero r] (c d : ℝ) :
    ∑ k : Fin r, (if k.val = 0 then c else d) = c + ((r : ℝ) - 1) * d := by
  rw [← add_sum_erase univ _ (mem_univ (0 : Fin r))]
  simp only [Fin.val_zero, ite_true]
  have h : ∑ k ∈ univ.erase (0 : Fin r), (if (k : ℕ) = 0 then c else d) =
      ∑ _k ∈ univ.erase (0 : Fin r), d :=
    sum_congr rfl fun k hk => ite_eq_right (fun h => (ne_of_mem_erase hk) (Fin.ext h))
  rw [h, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (NeZero.one_le), Nat.cast_one]

variable {Y : Type*} [MetricSpace Y]

/-- **The energy of the physical walk** from independent cells of law `π` and uniform lamps is
`physEnergy`. -/
theorem crossEnergy_physWalk [Fintype V] [NeZero r] [NeZero m] (π : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) (F : (Fin r → V) × (Fin m → A) → Y) :
    crossEnergy (withLamps (PMF.pi fun _ : Fin r => π)) (physWalk P hash) F F =
      LampComparison.physEnergy (fun a => (π a).toReal) (fun a b => (P a b).toReal) hash F := by
  classical
  simp only [crossEnergy, MarkovChain.stepOp_apply, withLamps]
  rw [PMF.sum_bind_mul]
  simp only [PMF.sum_map_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  -- One step from `(u, s)`.
  set cell : (Fin r → V) → (Fin m → A) → Fin r → ℝ := fun u s i => ∑ v, (P (u i) v).toReal *
    dist (F (u, s)) (F (Function.update u i v, s)) ^ 2 with hcell
  set lamp : (Fin r → V) → (Fin m → A) → Fin m → ℝ := fun u s j =>
    dist (F (u, s)) (F (u, s + Pi.single j (hash u))) ^ 2 with hlamp
  have hstep : ∀ (u : Fin r → V) (s : Fin m → A),
      ∑ y, ((physWalk P hash) (u, s) y).toReal * dist (F (u, s)) (F y) ^ 2 =
        (1 - 1 / (r : ℝ)) * (1 / r) * ∑ i, cell u s i + 1 / r * (1 / m) * ∑ j, lamp u s j := by
    intro u s
    change ∑ y, (((physStep P hash u).map (shift s)) y).toReal * dist (F (u, s)) (F y) ^ 2 = _
    rw [PMF.sum_map_mul, physStep, PMF.sum_bind_mul]
    have hbranch : ∀ t : Move r m, ∑ p, ((if t.kind.val = 0 then
        PMF.pure (u, Pi.single t.lamp (hash u)) else
        (P (u t.cell)).map fun v => (Function.update u t.cell v, (0 : Fin m → A))) p).toReal *
          dist (F (u, s)) (F (shift s p)) ^ 2 =
        if t.kind.val = 0 then lamp u s t.lamp else cell u s t.cell := by
      intro t
      split_ifs
      · rw [PMF.sum_pure_toReal_mul (mem_univ _)]
        simp [shift, hlamp]
      · rw [PMF.sum_map_mul]
        simp [shift, hcell]
    simp only [hbranch, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Move.card]
    rw [← mul_sum, Move.sum_eq]
    have hinner : ∀ i : Fin r, ∑ k : Fin r, ∑ j : Fin m,
        (if k.val = 0 then lamp u s j else cell u s i) =
        ∑ j, lamp u s j + ((r : ℝ) - 1) * m * cell u s i := by
      intro i
      rw [sum_comm]
      simp only [sum_fin_ite_zero, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp only [hinner, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum]
    have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    push_cast
    field_simp
    ring
  simp only [hstep]
  unfold LampComparison.physEnergy LampComparison.cellEnergy LampComparison.addEnergy
    LampComparison.πr
  simp only [PMF.pi_apply, ENNReal.toReal_prod, Fintype.expect_eq_sum_div_card, hcell, hlamp]
  simp only [mul_add, sum_add_distrib, mul_sum, sum_div, Fintype.card_pi, Fintype.card_fin,
    prod_const, card_univ]
  rw [sum_comm (γ := Fin r), sum_comm (γ := Fin m)]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => sum_congr rfl fun v _ => by
      push_cast; ring
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by push_cast; ring

/-! ### Stationarity -/

/-- The uniform law on a finite group is invariant under translation. -/
theorem uniform_map_add (z : A) :
    (PMF.uniformOfFintype A).map (· + z) = PMF.uniformOfFintype A := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - z)]
  · simp
  · intro b hb
    rw [ite_eq_right]
    rintro rfl
    exact hb (by simp)

omit [Fintype A] [AddCommGroup A] in
/-- **One stationary coordinate move preserves independent stationary cells.** -/
theorem pi_bind_update [Finite V] (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (i : Fin r) :
    (PMF.pi fun _ : Fin r => π).bind (fun u => (P (u i)).map (Function.update u i)) =
      PMF.pi fun _ : Fin r => π := by
  classical
  have := Fintype.ofFinite V
  ext u'
  rw [PMF.bind_apply, tsum_fintype]
  have hiff : ∀ (u w : Fin r → V) (v : V),
      w = Function.update u i v ↔ (∀ k, k ≠ i → u k = w k) ∧ v = w i := by
    intro u w v
    constructor
    · rintro rfl
      exact ⟨fun k hk => by simp [hk], by simp⟩
    · rintro ⟨h1, rfl⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, h1 k hk]
  have hmap : ∀ u : Fin r → V, ((P (u i)).map (Function.update u i)) u' =
      ∑ a, (if u = Function.update u' i a then P a (u' i) else 0) := by
    intro u
    rw [PMF.map_apply, tsum_fintype]
    simp only [hiff u u', hiff u' u, ite_and]
    by_cases hc : ∀ k, k ≠ i → u k = u' k
    · have hc' : ∀ k, k ≠ i → u' k = u k := fun k hk => (hc k hk).symm
      rw [sum_congr rfl fun v _ => ite_eq_left hc, sum_congr rfl fun a _ => ite_eq_left hc']
      simp [sum_ite_eq']
    · have hc' : ¬ ∀ k, k ≠ i → u' k = u k := fun h => hc fun k hk => (h k hk).symm
      rw [sum_congr rfl fun v _ => ite_eq_right hc, sum_congr rfl fun a _ => ite_eq_right hc']
  simp only [hmap, mul_sum]
  rw [sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, PMF.pi_apply]
  have hP' : ∑ a, π a * P a (u' i) = π (u' i) := by
    have := congrArg (fun μ : PMF V => μ (u' i)) hP
    simpa [PMF.bind_apply, tsum_fintype] using this
  calc ∑ a, (∏ k, π (Function.update u' i a k)) * P a (u' i)
      = ∑ a, (∏ k ∈ univ.erase i, π (u' k)) * (π a * P a (u' i)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ i)]
        simp only [Function.update_self]
        rw [prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
        ring
    _ = ∏ k, π (u' k) := by
        rw [← mul_sum, hP', ← mul_prod_erase univ _ (mem_univ i), mul_comm]

/-- The physical walk keeps independent stationary cells and uniform lamps. -/
theorem isStationary_physWalk [Finite V] [NeZero r] [NeZero m] (π : PMF V) (P : V → PMF V)
    (hP : π.bind P = π) (hash : (Fin r → V) → A) :
    (physWalk P hash).IsStationary
      (withLamps (Λ := Fin m → A) (PMF.pi fun _ : Fin r => π)) := by
  classical
  have := Fintype.ofFinite V
  unfold MarkovChain.IsStationary withLamps
  set πR := PMF.pi fun _ : Fin r => π
  -- Push the uniform lamps through the step.
  have h1 : (πR.bind fun u => (PMF.uniformOfFintype (Fin m → A)).map fun s => (u, s)).bind
      (physWalk P hash) = πR.bind fun u => (physStep (m := m) P hash u).bind fun p =>
        (PMF.uniformOfFintype (Fin m → A)).map fun s => (p.1, s) := by
    rw [PMF.bind_bind]
    congr 1
    funext u
    rw [PMF.bind_map]
    change ((PMF.uniformOfFintype (Fin m → A)).bind fun s => (physStep P hash u).map (shift s)) = _
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    congr 1
    funext p
    have key : (PMF.uniformOfFintype (Fin m → A)).map (fun s => (p.1, s + p.2)) =
        (PMF.uniformOfFintype (Fin m → A)).map (fun s => (p.1, s)) := by
      have h := uniform_map_add (A := Fin m → A) p.2
      calc (PMF.uniformOfFintype (Fin m → A)).map (fun s => (p.1, s + p.2))
          = ((PMF.uniformOfFintype (Fin m → A)).map (· + p.2)).map (fun s => (p.1, s)) := by
            rw [PMF.map_comp]; rfl
        _ = _ := by rw [h]
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp] at key
    exact key
  rw [h1]
  -- The reservoir marginal of a step keeps `πR`.
  have h2 : (πR.bind fun u =>
      (physStep P hash u : PMF ((Fin r → V) × (Fin m → A))).map Prod.fst) = πR := by
    simp only [physStep, PMF.map_bind]
    rw [PMF.bind_comm]
    conv_rhs => rw [← PMF.bind_const (PMF.uniformOfFintype (Move r m)) πR]
    congr 1
    funext t
    split_ifs
    · simp [PMF.pure_map]
    · simp only [PMF.map_comp]
      exact pi_bind_update π P hP t.cell
  calc (πR.bind fun u => (physStep (m := m) P hash u).bind fun p =>
        (PMF.uniformOfFintype (Fin m → A)).map fun s => (p.1, s))
      = (πR.bind fun u =>
          (physStep P hash u : PMF ((Fin r → V) × (Fin m → A))).map Prod.fst).bind fun u' =>
          (PMF.uniformOfFintype (Fin m → A)).map fun s => (u', s) := by
        rw [PMF.bind_bind]
        congr 1
        funext u
        rw [PMF.bind_map]
        rfl
    _ = _ := by rw [h2]

/-! ### The demand move -/

open Classical in
/-- The demand move: at a reservoir in `B`, refresh all lamps uniformly; elsewhere hold. -/
@[expose] noncomputable def demandWalk (B : Finset (Fin r → V)) :
    MarkovChain ((Fin r → V) × (Fin m → A)) :=
  ⟨fun p => if p.1 ∈ B then (PMF.uniformOfFintype (Fin m → A)).map fun s => (p.1, s)
    else PMF.pure p⟩

/-- **The energy of the demand move** is `demandEnergy`. -/
theorem crossEnergy_demandWalk [Fintype V] (π : PMF V) (B : Finset (Fin r → V))
    (F : (Fin r → V) × (Fin m → A) → Y) :
    crossEnergy (withLamps (PMF.pi fun _ : Fin r => π)) (demandWalk B) F F =
      LampComparison.demandEnergy (fun a => (π a).toReal) B F := by
  classical
  simp only [crossEnergy, MarkovChain.stepOp_apply, withLamps]
  rw [PMF.sum_bind_mul]
  simp only [PMF.sum_map_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hstep : ∀ (u : Fin r → V) (s : Fin m → A),
      ∑ y, ((demandWalk B) (u, s) y).toReal * dist (F (u, s)) (F y) ^ 2 =
        if u ∈ B then 𝔼 s', dist (F (u, s)) (F (u, s')) ^ 2 else 0 := by
    intro u s
    change ∑ y, ((if u ∈ B then (PMF.uniformOfFintype (Fin m → A)).map fun s' => (u, s')
      else PMF.pure (u, s)) y).toReal * dist (F (u, s)) (F y) ^ 2 = _
    split_ifs
    · rw [PMF.sum_map_mul, Fintype.expect_eq_sum_div_card, sum_div]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact sum_congr rfl fun s' _ => by ring
    · rw [PMF.sum_pure_toReal_mul (mem_univ _)]
      simp
  simp only [hstep]
  unfold LampComparison.demandEnergy LampComparison.πr
  simp only [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ B)]
  rw [sum_eq_zero (s := univ.filter (· ∉ B)) fun u hu => by
    rw [mem_filter] at hu
    simp [hu.2]]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun u hu => ?_
  simp only [hu, ite_true]
  rw [Fintype.expect_eq_sum_div_card, sum_div]
  exact congrArg _ (sum_congr rfl fun s _ => by ring)

/-- The demand move keeps independent cells and uniform lamps. -/
theorem isStationary_demandWalk [Finite V] (π : PMF V) (B : Finset (Fin r → V)) :
    (demandWalk (m := m) B).IsStationary
      (withLamps (Λ := Fin m → A) (PMF.pi fun _ : Fin r => π)) := by
  classical
  unfold MarkovChain.IsStationary withLamps
  rw [PMF.bind_bind]
  congr 1
  funext u
  rw [PMF.bind_map]
  change ((PMF.uniformOfFintype (Fin m → A)).bind fun s => if u ∈ B then
    (PMF.uniformOfFintype (Fin m → A)).map (fun s' => (u, s')) else PMF.pure (u, s)) = _
  split_ifs
  · exact PMF.bind_const _ _
  · rw [← PMF.bind_pure_comp]
    rfl

end Cslib.Probability.MarkovChain.Lamp
