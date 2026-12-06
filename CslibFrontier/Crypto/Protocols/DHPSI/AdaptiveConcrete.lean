/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant.BruteForce
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.DHPSI
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.IID
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Event

/-!
# Concrete correctness of DH-PSI against adaptive adversaries

`CslibFrontier.Crypto.Protocols.DHPSI` proves that both parties output the intersection whenever
the hash function has no collision between the two input sets (`clientOutput_eq_inter`,
`serverOutput_eq_inter`). This module bounds the probability of a wrong output when the hash
function is a uniformly random function `X → G` and the input sets are chosen by an adversary that
may query it first.

In `adaptiveCorrectnessGame` a uniform hash function is drawn, a randomized adversary with oracle
access to it outputs the two input sets, and the adversary wins when `WrongOutput` holds: the
client's two-message output or the server's three-message output differs from the intersection.
An adversary that makes at most `queries` hash queries and outputs sets with at most `pairs` cross
pairs, `A.card * B.card ≤ pairs`, wins with probability at most
`(queries.choose 2 + pairs) / |G|` (`adaptiveCorrectnessGame_succWithin`). A wrong output needs a
collision `H x = H y` between distinct elements of the two sets. Either two queried points collide,
which by lazy sampling has probability at most `queries.choose 2 / |G|`, or one of `x` and `y` was
not queried, and then its hash value is uniform given everything the adversary saw, so each of the
at most `pairs` cross pairs collides with probability at most `1 / |G|`.

The term `queries.choose 2 / |G|` cannot be dropped. The `birthdayAdversary` queries `k` distinct
points and outputs two of them that collide as two singletons. It outputs at most one cross pair
and wins exactly when `k` independent uniform values of `G` are not distinct
(`succProbability_adaptiveCorrectnessGame_birthdayAdversary`), hence with probability at least
`min (k * (k - 1) / (4 * |G|)) 0.63`
(`min_le_succProbability_adaptiveCorrectnessGame_birthdayAdversary`). So the bound `pairs / |G|`,
which is the case `queries = 0` of an adversary that fixes the inputs before the hash function is
drawn, fails for adaptive adversaries; at `pairs = 1` and in the pre-saturation regime
`k * (k - 1) ≤ 4 * 0.63 * |G|`, the upper bound matches the birthday lower bound up to a constant
factor (at most `4` for `k ≥ 2`, approaching `2` as `k` grows, and capped at `0.63` past
saturation; tightness in `pairs` is not proved).

The blinding keys are arbitrary units: correctness does not depend on them. The statement is about
correctness only. It bounds the number of hash queries, not the running time, uses no hardness
assumption, and says nothing about privacy.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.WrongOutput`: some party's output differs from the intersection.
* `Cslib.Crypto.Protocols.DHPSI.adaptiveCorrectnessGame`: the adaptive correctness game.
* `Cslib.Crypto.Protocols.DHPSI.AdaptiveBudget`: the number of hash queries and of cross pairs.
* `Cslib.Crypto.Protocols.DHPSI.birthdayAdversary`: query `k` points and output a collision.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.adaptiveCorrectnessGame_succWithin`: the probability of a wrong
  output is at most `(queries.choose 2 + pairs) / |G|`.
* `Cslib.Crypto.Protocols.DHPSI.succProbability_adaptiveCorrectnessGame_birthdayAdversary`: the
  birthday adversary wins exactly with the collision probability of `k` uniform values.
* `Cslib.Crypto.Protocols.DHPSI.min_le_succProbability_adaptiveCorrectnessGame_birthdayAdversary`:
  that probability is at least `min (k * (k - 1) / (4 * |G|)) 0.63`.
* `Cslib.Crypto.Protocols.DHPSI.isQueryBounded_birthdayAdversary`,
  `Cslib.Crypto.Protocols.DHPSI.card_mul_card_le_one_of_mem_support_birthdayAdversary`: the
  birthday adversary makes `k` queries and outputs at most one cross pair.

## References

The protocol is the one formalized in the underlying module, which names its background sources
and states that they were not consulted; none was consulted here. The game, the bound and the
attack are this module's formulation. The lower bound on the collision probability is
`Cslib.Probability.PMF.min_le_iid_not_injective`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

section Fixed

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ} [Module (ZMod q) G]
  {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype G] [Fintype X] in
/-- With hash function `H` and keys `α`, `β`, some party's output on the input sets `A` and `B`
is wrong: the client's two-message output or the server's three-message output is not `A ∩ B`. -/
@[expose] def WrongOutput (H : X → G) (α β : (ZMod q)ˣ) (A B : Finset X) : Prop :=
  clientOutput H α β A B ≠ A ∩ B ∨ serverOutput H α β A B ≠ A ∩ B

instance (H : X → G) (α β : (ZMod q)ˣ) (A B : Finset X) : Decidable (WrongOutput H α β A B) :=
  inferInstanceAs (Decidable (_ ∨ _))

omit [Fintype G] [Fintype X] in
/-- A wrong output needs a collision of `H` between distinct elements of the two sets. -/
private theorem exists_collision_of_wrongOutput {H : X → G} {α β : (ZMod q)ˣ} {A B : Finset X}
    (h : WrongOutput H α β A B) : ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ H x = H y := by
  by_contra hno
  have hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y := fun x hx y hy hxy => by
    by_contra hne
    exact hno ⟨x, hx, y, hy, hne, hxy⟩
  exact h.elim (fun h => h (clientOutput_eq_inter H α β hH))
    fun h => h (serverOutput_eq_inter H α β hH)

/-- The adaptive correctness game of DH-PSI with a random hash function into `G`: a uniform
`H : X → G` is drawn, the adversary `A` runs with oracle access to `H` and outputs the client's and
the server's input set, and it wins when some party's output is wrong. -/
@[expose] noncomputable def adaptiveCorrectnessGame (G : Type) [AddCommGroup G] [DecidableEq G]
    [Fintype G] [Module (ZMod q) G] (α β : (ZMod q)ˣ)
    (A : ProbOracleComp (fun _ : X => G) (Finset X × Finset X)) : Game :=
  (PMF.uniformOfFintype (X → G)).bind fun H =>
    (A.run fun x => pure (H x)).eval.map fun s => decide (WrongOutput H α β s.1 s.2)

/-- Two distinct cached points have the same hash value. -/
private def CacheCollides (c : Cache (fun _ : X => G)) : Prop :=
  ∃ x y u, x ≠ y ∧ c x = some u ∧ c y = some u

omit [DecidableEq X] in
/-- Under a completion of a cache, two distinct points of which one is not cached collide with
probability `1 / |G|`. -/
private theorem complete_map_decide_eq_apply_true (c : Cache (fun _ : X => G)) {x y : X}
    (hxy : x ≠ y) (hx : c x = none) :
    ((complete (fun _ => PMF.uniformOfFintype G) c).map fun H => decide (H x = H y)) true =
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hset : (fun H : X → G => decide (H x = H y)) ⁻¹' {true} = {H | H x = H y} :=
    Set.ext fun _ => by simp
  rw [hset]
  exact PMF.toOuterMeasure_pi_eq_of_uniform _ hxy (by simp [hx])

/-- Under a completion of a collision-free cache, some party's output on fixed sets is wrong with
probability at most `A.card * B.card / |G|`. -/
private theorem complete_map_wrongOutput_apply_true_le (c : Cache (fun _ : X => G))
    (hc : ¬ CacheCollides c) (α β : (ZMod q)ˣ) (A B : Finset X) :
    ((complete (fun _ => PMF.uniformOfFintype G) c).map fun H =>
      decide (WrongOutput H α β A B)) true ≤
        (A.card * B.card : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  let P : Finset (X × X) := (A ×ˢ B).filter fun p => p.1 ≠ p.2
  have hpair : ∀ p ∈ P, ((complete (fun _ => PMF.uniformOfFintype G) c).map fun H =>
      decide (H p.1 = H p.2)) true ≤ (Fintype.card G : ℝ≥0∞)⁻¹ := fun p hp => by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    cases hx : c p.1 with
    | none => exact (complete_map_decide_eq_apply_true c hne hx).le
    | some u =>
      cases hy : c p.2 with
      | none =>
        simpa only [eq_comm] using (complete_map_decide_eq_apply_true c hne.symm hy).le
      | some v =>
        refine (PMF.map_true_mono _ (F := fun _ => false) fun H hH hE => ?_).trans
          (by simp)
        rw [complete_agrees _ c H hH _ u hx, complete_agrees _ c H hH _ v hy] at hE
        exact absurd ⟨_, _, u, hne, hx, of_decide_eq_true hE ▸ hy⟩ hc
  refine (PMF.map_true_le_sum _ P (F := fun p H => decide (H p.1 = H p.2))
    fun H _ hfail => ?_).trans ?_
  · obtain ⟨x, hx, y, hy, hne, hxy⟩ := exists_collision_of_wrongOutput (of_decide_eq_true hfail)
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩,
      decide_eq_true hxy⟩
  · calc ∑ p ∈ P, ((complete (fun _ => PMF.uniformOfFintype G) c).map fun H =>
          decide (H p.1 = H p.2)) true
        ≤ ∑ _p ∈ P, (Fintype.card G : ℝ≥0∞)⁻¹ := Finset.sum_le_sum hpair
      _ = (P.card : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card * B.card : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
          gcongr
          exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)

omit [DecidableEq G] [Fintype X] in
/-- The lazily sampled oracle of an adversary with at most `n` queries has two distinct cached
points with the same hash value with probability at most `n.choose 2 / |G|`. -/
private theorem runWith_answer_collision_le
    {A : ProbOracleComp (fun _ : X => G) (Finset X × Finset X)} {n : ℕ}
    (hA : A.IsQueryBounded n) :
    (ProbOracleComp.runWith (answer fun _ : X => PMF.uniformOfFintype G) A
      fun _ => none).toOuterMeasure {p | CacheCollides p.2} ≤
        (n.choose 2 : ℝ≥0∞) / Fintype.card G := by
  rw [← ofList_nil,
    ← run_interpret_memoize_prob (fun _ : X => PMF.uniformOfFintype G) A [],
    PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono fun p hp => ?_).trans
    (toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le hA)
  obtain ⟨x, y, u, hxy, hx, hy⟩ := hp
  obtain ⟨_, _, hlx, _⟩ := List.lookup_eq_some_iff.mp hx
  obtain ⟨_, _, hly, _⟩ := List.lookup_eq_some_iff.mp hy
  exact ⟨(x, u), by simp [hlx], (y, u), by simp [hly], hxy, rfl⟩

/-- An adversary with at most `n` hash queries whose inputs have at most `m` cross pairs wins the
adaptive correctness game with probability at most `(n.choose 2 + m) / |G|`. -/
private theorem adaptiveCorrectnessGame_apply_true_le (α β : (ZMod q)ˣ)
    {A : ProbOracleComp (fun _ : X => G) (Finset X × Finset X)} {n m : ℕ}
    (hA : A.IsQueryBounded n)
    (hm : ∀ H : X → G, ∀ s ∈ (A.run fun x => pure (H x)).eval.support,
      s.1.card * s.2.card ≤ m) :
    (adaptiveCorrectnessGame G α β A) true ≤
      (n.choose 2 + m : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  classical
  let μ := ProbOracleComp.runWith (answer fun _ : X => PMF.uniformOfFintype G) A fun _ => none
  have hjoint := run_interpret_answer_complete_prob (fun _ : X => PMF.uniformOfFintype G) A
    fun _ => none
  simp only [PMF.monad_bind_eq_bind, complete_empty, PMF.pi_uniformOfFintype,
    ProbOracleComp.interpret_pure_eq_eval_run] at hjoint
  have hgame : adaptiveCorrectnessGame G α β A =
      μ.bind fun ⟨⟨A', B'⟩, c⟩ => (complete (fun _ => PMF.uniformOfFintype G) c).map fun H =>
        decide (WrongOutput H α β A' B') := by
    have h := congrArg (PMF.map fun ⟨⟨A', B'⟩, H⟩ =>
      decide (WrongOutput H α β A' B')) hjoint
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
    rw [adaptiveCorrectnessGame]
    exact h.symm
  have hsupp : ∀ A' B' c, ((A', B'), c) ∈ μ.support → A'.card * B'.card ≤ m := fun A' B' c hp => by
    have hfst : (A', B') ∈ (μ.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨((A', B'), c), hp, rfl⟩
    rw [← uniform_interpret_prob_eq_lazy A, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hfst
    obtain ⟨H, -, hH⟩ := hfst
    rw [ProbOracleComp.interpret_pure_eq_eval_run] at hH
    exact hm H (A', B') hH
  rw [hgame]
  refine (PMF.bind_apply_le_add_const_on_support μ true
    (g := fun p => PMF.pure (decide (CacheCollides p.2)))
    (c := (m : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹) fun ⟨⟨A', B'⟩, c⟩ hp => ?_).trans ?_
  · by_cases hcol : CacheCollides c
    · simp only [hcol, decide_true, PMF.pure_apply, ↓reduceIte]
      exact le_add_of_le_left (PMF.coe_le_one _ _)
    · refine le_add_of_le_right ((complete_map_wrongOutput_apply_true_le c hcol α β A' B').trans ?_)
      gcongr
      exact_mod_cast hsupp A' B' c hp
  · rw [PMF.bind_pure_decide_apply_true μ fun p => CacheCollides p.2, Nat.cast_add, add_mul]
    exact add_le_add ((runWith_answer_collision_le hA).trans_eq (div_eq_mul_inv _ _)) le_rfl

/-! ### The birthday adversary -/

/-- The birthday adversary: query the hash function at the `k` distinct points `xs`, and output
two of them that collide as the two input sets, or empty sets if none do. -/
def birthdayAdversary {k : ℕ} (xs : Fin k ↪ X) :
    ProbOracleComp (fun _ : X => G) (Finset X × Finset X) :=
  (Option.elim · (∅, ∅) fun ⟨m, m', _⟩ => ({m}, {m'})) <$>
    bruteForceFinder (fun x => ProbOracleComp.query (spec := fun _ : X => G) x) xs

omit [AddCommGroup G] [Fintype G] [Fintype X] in
/-- The birthday adversary makes at most `k` hash queries. -/
theorem isQueryBounded_birthdayAdversary {k : ℕ} (xs : Fin k ↪ X) :
    (birthdayAdversary (G := G) xs).IsQueryBounded k := by
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  simpa using isQueryBounded_bruteForceFinder (spec := fun _ : X => G)
    (digest := fun x => ProbOracleComp.query (spec := fun _ : X => G) x)
    (ms := xs) fun i => ProbOracleComp.IsQueryBounded.query (xs i)

omit [AddCommGroup G] [Fintype G] [Fintype X] in
/-- The birthday adversary outputs at most one cross pair. -/
theorem card_mul_card_le_one_of_mem_support_birthdayAdversary {k : ℕ} (xs : Fin k ↪ X)
    (H : X → G) {s : Finset X × Finset X}
    (hs : s ∈ ((birthdayAdversary xs).run fun x => pure (H x)).eval.support) :
    s.1.card * s.2.card ≤ 1 := by
  rw [birthdayAdversary, ProbOracleComp.run_map, ProbComp.eval_map,
    eval_run_bruteForceFinder H H (fun _ => rfl), PMF.pure_map, PMF.mem_support_pure_iff] at hs
  subst hs
  cases collidingPair? xs (fun i => H (xs i)) <;> simp

omit [Fintype G] [Fintype X] in
/-- The sets extracted from `collidingPair?` give a wrong output for some party exactly when two
of the hash values collide. -/
private theorem wrongOutput_collidingPair_iff {k : ℕ} (xs : Fin k ↪ X) (H : X → G)
    (α β : (ZMod q)ˣ) :
    let s : Finset X × Finset X :=
      Option.elim (collidingPair? xs fun i => H (xs i)) (∅, ∅) fun ⟨m, m', _⟩ => ({m}, {m'})
    WrongOutput H α β s.1 s.2 ↔ ¬ Function.Injective fun i => H (xs i) := by
  cases hc : collidingPair? xs (fun i => H (xs i)) with
  | none =>
    simp only [Option.elim_none]
    have hinj : Function.Injective fun i => H (xs i) := fun i j hij => by
      by_contra hne
      have hsome : (collidingPair? xs fun i => H (xs i)).isSome :=
        isSome_collidingPair?_iff.mpr ⟨i, j, hij, xs.injective.ne hne⟩
      simp [hc] at hsome
    refine iff_of_false (fun hw => ?_) (not_not.mpr hinj)
    obtain ⟨x, hx, -⟩ := exists_collision_of_wrongOutput hw
    exact absurd hx (Finset.notMem_empty x)
  | some p =>
    rcases p with ⟨m, m', d⟩
    obtain ⟨hne, i, j, rfl, rfl, hd, hd'⟩ := collidingPair?_eq_some hc
    have heq : H (xs i) = H (xs j) := hd.trans hd'.symm
    simp only [Option.elim_some]
    refine iff_of_true (Or.inl ?_) fun hinj => hne (congrArg xs (hinj heq))
    simp [clientOutput_eq_filter, heq, mul_comm β α, hne]

/-- **The birthday term is real.** The birthday adversary with `k` distinct points wins the
adaptive correctness game exactly when two of `k` independent uniform hash values collide. It
makes `k` queries and outputs at most one cross pair. -/
theorem succProbability_adaptiveCorrectnessGame_birthdayAdversary (α β : (ZMod q)ˣ) {k : ℕ}
    (xs : Fin k ↪ X) :
    Game.succProbability (adaptiveCorrectnessGame G α β (birthdayAdversary xs)) =
      ((PMF.iid (PMF.uniformOfFintype G) k).toOuterMeasure
        {v | ¬ Function.Injective v}).toNNReal := by
  classical
  have hgame : adaptiveCorrectnessGame G α β (birthdayAdversary xs) =
      ((PMF.uniformOfFintype (X → G)).map fun H i => H (xs i)).bind fun v =>
        PMF.pure (decide (¬ Function.Injective v)) := by
    rw [adaptiveCorrectnessGame, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun H => ?_)
    rw [birthdayAdversary, ProbOracleComp.run_map, ProbComp.eval_map,
      eval_run_bruteForceFinder H H (fun _ => rfl), PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure (decide_eq_decide.mpr (wrongOutput_collidingPair_iff xs H α β))
  rw [hgame, PMF.uniformOfFintype_pi_map_comp_embedding xs, ← PMF.iid_uniformOfFintype,
    Game.succProbability, PMF.bind_pure_decide_apply_true]

/-- **The birthday term is necessary.** The birthday adversary with `k` distinct points, which
makes `k` queries and outputs at most one cross pair, wins the adaptive correctness game with
probability at least `min (k * (k - 1) / (4 * |G|)) 0.63`. -/
theorem min_le_succProbability_adaptiveCorrectnessGame_birthdayAdversary (α β : (ZMod q)ˣ)
    {k : ℕ} (xs : Fin k ↪ X) :
    min ((k : ℝ) * (k - 1) / (4 * Fintype.card G)) 0.63 ≤
      (Game.succProbability (adaptiveCorrectnessGame G α β (birthdayAdversary xs)) : ℝ) := by
  rw [succProbability_adaptiveCorrectnessGame_birthdayAdversary]
  exact PMF.min_le_iid_not_injective _ k

end Fixed

/-- The budget of an adaptive adversary: the number of hash queries and the number of cross pairs
of its two input sets. -/
structure AdaptiveBudget where
  /-- The number of hash queries. -/
  queries : ℕ
  /-- The largest product of the sizes of the two input sets. -/
  pairs : ℕ

variable {G X : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, DecidableEq (G κ)]
  [∀ κ, Fintype (G κ)] {q : ℕ → ℕ} [∀ κ, Module (ZMod (q κ)) (G κ)] [∀ κ, Fintype (X κ)]
  [∀ κ, DecidableEq (X κ)]

/-- **Correctness of DH-PSI against adaptive adversaries, concretely.** A randomized adversary
with oracle access to a uniform hash function that makes at most `queries` hash queries and
outputs input sets with at most `pairs` cross pairs makes some party's output wrong with
probability at most `(queries.choose 2 + pairs) / |G|`, for any blinding keys: either two queried
points collide, or the collision involves a point that the adversary did not query. -/
theorem adaptiveCorrectnessGame_succWithin (α β : ∀ κ, (ZMod (q κ))ˣ) :
    Game.SuccWithin (fun A κ => adaptiveCorrectnessGame (G κ) (α κ) (β κ) (A κ))
      (fun κ (r : AdaptiveBudget)
          (A : ∀ κ, ProbOracleComp (fun _ : X κ => G κ) (Finset (X κ) × Finset (X κ))) =>
        (A κ).IsQueryBounded r.queries ∧ ∀ H : X κ → G κ,
          ∀ s ∈ ((A κ).run fun x => pure (H x)).eval.support, s.1.card * s.2.card ≤ r.pairs)
      (fun κ r => ((r.queries.choose 2 + r.pairs : ℕ) : ℝ≥0) / Fintype.card (G κ)) :=
  fun κ r A hA => by
    refine (ENNReal.toNNReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
      (adaptiveCorrectnessGame_apply_true_le (α κ) (β κ) hA.1 hA.2)).trans_eq ?_
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
    exact (div_eq_mul_inv _ _).symm

end Cslib.Crypto.Protocols.DHPSI
