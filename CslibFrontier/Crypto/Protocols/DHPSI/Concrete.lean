/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.DHPSI
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform

/-!
# Concrete correctness error of Diffie–Hellman private set intersection

`CslibFrontier.Crypto.Protocols.DHPSI` proves that both parties output the intersection whenever
the hash function has no collision between the two input sets (`clientOutput_eq_inter`,
`serverOutput_eq_inter`). This module bounds the probability that it has one when the hash function
is a uniformly random function `X → G`.

In `correctnessGame` an adversary chooses the two input sets (`Inputs`), a uniform hash function is
drawn, and the adversary wins when the run `Fails`: the client's two-message output or the server's
three-message output differs from the intersection. For every adversary whose inputs have at most
`n` cross pairs, `client.card * server.card ≤ n`, the run fails with probability at most `n / |G|`
(`correctnessGame_succWithin`): a failure needs a collision `H x = H y` between distinct elements
of the two sets, each pair collides with probability `1 / |G|`, and there are at most `n` pairs.
For two distinct singletons the failure probability is exactly `1 / |G|`
(`succProbability_correctnessGame_singleton`), so the bound is attained at `n = 1`.

The adversary chooses the inputs before the hash function is drawn and has no access to it. The
blinding keys are arbitrary units: correctness does not depend on them. The statement is about
correctness only. It uses no hardness assumption and says nothing about privacy.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.Inputs`: the two parties' input sets.
* `Cslib.Crypto.Protocols.DHPSI.Fails`: some party's output differs from the intersection.
* `Cslib.Crypto.Protocols.DHPSI.correctnessGame`: the correctness game.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.correctnessGame_succWithin`: the failure probability is at most
  `n / |G|` for inputs with at most `n` cross pairs.
* `Cslib.Crypto.Protocols.DHPSI.succProbability_correctnessGame_singleton`: it is exactly `1 / |G|`
  for two distinct singletons.

## References

The protocol is the one formalized in the underlying module, which names its background sources
and states that they were not consulted; none was consulted here. The game and the bound are this
module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib Cslib.Probability
open scoped NNReal ENNReal

/-- The input sets of the two parties. -/
structure Inputs (X : Type) where
  /-- The client's set. -/
  client : Finset X
  /-- The server's set. -/
  server : Finset X

section Fixed

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ} [Module (ZMod q) G]
  {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype G] [Fintype X] in
/-- The run with hash function `H` and keys `α`, `β` fails on the inputs `s`: the client's
two-message output or the server's three-message output is not the intersection. -/
@[expose] def Fails (H : X → G) (α β : (ZMod q)ˣ) (s : Inputs X) : Prop :=
  clientOutput H α β s.client s.server ≠ s.client ∩ s.server ∨
    serverOutput H α β s.client s.server ≠ s.client ∩ s.server

omit [Fintype G] [Fintype X] in
instance (H : X → G) (α β : (ZMod q)ˣ) (s : Inputs X) : Decidable (Fails H α β s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The correctness game of DH-PSI with a random hash function into `G`: the adversary `A` outputs
the input sets, a uniform `H : X → G` is drawn, and the adversary wins when the run `Fails`. -/
@[expose] noncomputable def correctnessGame (G : Type) [AddCommGroup G] [DecidableEq G]
    [Fintype G] [Module (ZMod q) G] (α β : (ZMod q)ˣ) (A : ProbComp (Inputs X)) : Game :=
  A.eval.bind fun s => (PMF.uniformOfFintype (X → G)).map fun H => decide (Fails H α β s)

/-- A uniform function collides at two distinct points with probability `1 / |G|`. -/
private theorem map_decide_apply_eq_apply_true {x y : X} (hxy : x ≠ y) :
    ((PMF.uniformOfFintype (X → G)).map fun H => decide (H x = H y)) true =
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hpair : (PMF.uniformOfFintype (X → G)).map (fun H => (H x, H y)) =
      PMF.uniformOfFintype (G × G) := by
    simpa only [Finset.sum_singleton] using PMF.uniformOfFintype_map_sum_pair ({x} : Finset X)
      {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
      (Finset.singleton_injective.ne hxy)
  rw [show (fun H : X → G => decide (H x = H y)) =
      (fun p : G × G => decide (p.1 = p.2)) ∘ fun H => (H x, H y) from rfl,
    ← PMF.map_comp, hpair, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  refine PMF.bind_apply_of_forall _ fun a => ?_
  simp only [PMF.map_comp, Function.comp_def]
  rw [← PMF.bind_pure_comp]
  exact PMF.uniformOfFintype_bind_decide_eq_apply_true a

/-- For fixed inputs, the run fails with probability at most `client.card * server.card / |G|`:
a failure needs a collision between distinct elements of the two sets. -/
private theorem map_fails_apply_true_le (α β : (ZMod q)ˣ) (s : Inputs X) :
    ((PMF.uniformOfFintype (X → G)).map fun H => decide (Fails H α β s)) true ≤
      (s.client.card * s.server.card : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  let P : Finset (X × X) := (s.client ×ˢ s.server).filter fun p => p.1 ≠ p.2
  refine (PMF.map_true_le_sum _ P (F := fun p H => decide (H p.1 = H p.2))
    fun H _ hfail => ?_).trans ?_
  · by_contra hno
    have hH : ∀ x ∈ s.client, ∀ y ∈ s.server, H x = H y → x = y := fun x hx y hy hxy => by
      by_contra hne
      exact hno ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩,
        decide_eq_true hxy⟩
    exact (of_decide_eq_true hfail).elim (fun h => h (clientOutput_eq_inter H α β hH))
      fun h => h (serverOutput_eq_inter H α β hH)
  · calc ∑ p ∈ P, ((PMF.uniformOfFintype (X → G)).map fun H => decide (H p.1 = H p.2)) true
        = ∑ _p ∈ P, (Fintype.card G : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun p hp =>
          map_decide_apply_eq_apply_true (Finset.mem_filter.mp hp).2
      _ = (P.card : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.client.card * s.server.card : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
          gcongr
          exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)

/-- **The bound is attained at one cross pair.** For two distinct singletons the run fails with
probability exactly `1 / |G|`: it fails exactly when the two elements collide. -/
theorem succProbability_correctnessGame_singleton (α β : (ZMod q)ˣ) {x y : X} (hxy : x ≠ y) :
    Game.succProbability (correctnessGame G α β (pure ⟨{x}, {y}⟩)) =
      (Fintype.card G : ℝ≥0)⁻¹ := by
  have hiff : ∀ H : X → G, Fails H α β ⟨{x}, {y}⟩ ↔ H x = H y := fun H => by
    refine ⟨fun hfail => ?_, fun h => Or.inl ?_⟩
    · by_contra hne
      have hH : ∀ a ∈ ({x} : Finset X), ∀ b ∈ ({y} : Finset X), H a = H b → a = b :=
        fun a ha b hb hab => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd hab hne
      exact hfail.elim (fun h => h (clientOutput_eq_inter H α β hH))
        fun h => h (serverOutput_eq_inter H α β hH)
    · simp [clientOutput_eq_filter, h, mul_comm β α, hxy]
  simp only [correctnessGame, ProbComp.eval_pure, PMF.pure_bind, hiff, Game.succProbability,
    map_decide_apply_eq_apply_true hxy]
  simp

end Fixed

variable {G X : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, DecidableEq (G κ)]
  [∀ κ, Fintype (G κ)] {q : ℕ → ℕ} [∀ κ, Module (ZMod (q κ)) (G κ)] [∀ κ, Fintype (X κ)]
  [∀ κ, DecidableEq (X κ)]

/-- **Correctness of DH-PSI with a random hash function, concretely.** An adversary that chooses
the inputs without access to the hash function, with at most `n` cross pairs, makes the run fail
with probability at most `n / |G|`, for any blinding keys. -/
theorem correctnessGame_succWithin (α β : ∀ κ, (ZMod (q κ))ˣ) :
    Game.SuccWithin (fun A κ => correctnessGame (G κ) (α κ) (β κ) (A κ))
      (fun κ n (A : ∀ κ, ProbComp (Inputs (X κ))) =>
        ∀ s ∈ (A κ).eval.support, s.client.card * s.server.card ≤ n)
      (fun κ n => (n : ℝ≥0) / Fintype.card (G κ)) := fun κ n A hA => by
  have hle : (correctnessGame (G κ) (α κ) (β κ) (A κ)) true ≤
      (n : ℝ≥0∞) * (Fintype.card (G κ) : ℝ≥0∞)⁻¹ :=
    PMF.bind_apply_le_on_support _ fun s hs =>
      (map_fails_apply_true_le (α κ) (β κ) s).trans (by gcongr; exact_mod_cast hA s hs)
  exact (ENNReal.toNNReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (by simp))
    hle).trans_eq (by simp [div_eq_mul_inv])

end Cslib.Crypto.Protocols.DHPSI
