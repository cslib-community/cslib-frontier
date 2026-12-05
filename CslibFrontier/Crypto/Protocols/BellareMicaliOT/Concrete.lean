/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BellareMicaliOT
public import CslibFrontier.Crypto.Game.Concrete
import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete receiver-privacy bounds and degeneracy refutations for DH OT

This module packages the information-theoretic receiver-privacy characterizations of
`CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean` as `0`-error concrete
`Game.IndistinguishableWithin` theorems over arbitrary resource predicates `Within`, together
with concrete advantage-`1` refutations when the sender's parameter fails to lie in `⟨g⟩` (including
the `g = 0` degeneracy):

1. **Bellare–Micali OT (`bmReceiverGame`):** Exact `0`-error concrete receiver choice-bit privacy
   whenever `u` is a scalar multiple of `g` (`bmReceiver_indistinguishableWithin`), paired with
   advantage-`1` concrete refutations whenever `¬ ∃ c, u = c • g`
   (`bmReceiver_not_indistinguishableWithin_of_not_smul`) or when `g = 0` and `u ≠ 0`
   (`bmReceiver_not_indistinguishableWithin_zeroGen`).
2. **Chou–Orlandi OT (`coReceiverGame`):** Exact `0`-error concrete receiver choice-bit privacy
   whenever `A = a • g` (`coReceiver_indistinguishableWithin`), paired with advantage-`1` concrete
   refutations in prime order when `c ≠ c'` and `¬ ∃ t, A = t • g`
   (`coReceiver_not_indistinguishableWithin_of_not_smul`) or when `g = 0`, `A ≠ 0`, and `c = 0`,
   `c' = 1` (`coReceiver_not_indistinguishableWithin_zeroGen`).

## Main definitions

* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiverGame`: receiver's message experiment in
  Bellare–Micali OT.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiverGame`: receiver's message experiment in
  Chou–Orlandi OT.

## Main results

* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiver_indistinguishableWithin`: `0`-error concrete
  receiver privacy in Bellare–Micali OT when `u = c • g`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiver_not_indistinguishableWithin_of_not_smul`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiver_not_indistinguishableWithin_zeroGen`:
  advantage-`1` refutations when `u ∉ ⟨g⟩` or `g = 0, u ≠ 0`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_indistinguishableWithin`: `0`-error concrete
  receiver privacy in Chou–Orlandi OT when `A = a • g`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_not_indistinguishableWithin_of_not_smul`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_not_indistinguishableWithin_zeroGen`:
  advantage-`1` refutations when `A ∉ ⟨g⟩` or `g = 0, A ≠ 0`.

## References

* M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and Applications", CRYPTO 1989.
* T. Chou and C. Orlandi, "The Simplest Protocol for Oblivious Transfer", LATINCRYPT 2015.
-/

public section

namespace Cslib.Crypto.Protocols.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped NNReal

/-! ### Bellare–Micali receiver privacy -/

section BellareMicali

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- The Bellare–Micali receiver message experiment with choice bit `σ` against sender message `u`.
-/
@[expose] noncomputable def bmReceiverGame (g u : G) (σ : Bool)
    (adversary : ℕ → G × G → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup ((PMF.uniformOfFintype (ZMod q)).map fun b => ddhOTReceiverMsg g σ b u)
    (adversary n)

/-- **Concrete receiver privacy for Bellare–Micali OT:** whenever `u = c • g`, both receiver
message games have identical distribution and achieve `0` concrete distinguishing advantage over
every resource predicate `Within`. -/
theorem bmReceiver_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → G × G → ProbComp Bool) → Prop}
    {g u : G} (hu : ∃ c : ZMod q, u = c • g) :
    Game.IndistinguishableWithin (bmReceiverGame (q := q) g u false)
      (bmReceiverGame (q := q) g u true) Within fun _ _ => 0 := by
  intro n r adversary _
  simp only [bmReceiverGame, (map_ddhOTReceiverMsg_eq_iff g u).mpr hu, Game.advantage_self,
    le_refl]

private theorem eval_bmReceiverGame_const (g u : G) (σ : Bool) (p : G × G → Bool) (n : ℕ)
    {σ' : Bool} (hp : ∀ b : ZMod q, p (ddhOTReceiverMsg g σ b u) = σ') :
    bmReceiverGame (q := q) g u σ (fun _ msg => pure (p msg)) n = PMF.pure σ' := by
  rw [bmReceiverGame, Game.withSetup, PMF.bind_map]
  simp only [Function.comp_def, ProbComp.eval_pure, hp, PMF.bind_const]

/-- **Non-vacuity refutation for Bellare–Micali OT:** when `u` is not a multiple of `g`, an
explicit sender distinguisher achieves advantage `1`, refuting `Game.IndistinguishableWithin` below
`1`. -/
theorem bmReceiver_not_indistinguishableWithin_of_not_smul {g u : G}
    (hu : ¬ ∃ c : ZMod q, u = c • g) {Resource : Type*} {n : ℕ} {r : Resource}
    {ε : ℕ → Resource → ℝ≥0} (hsmall : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (bmReceiverGame (q := q) g u false)
        (bmReceiverGame (q := q) g u true) (fun _ _ _ => True) ε := by
  classical
  let p : G × G → Bool := fun msg => decide (∃ b : ZMod q, msg.1 = b • g)
  let adv : ℕ → G × G → ProbComp Bool := fun _ msg => pure (p msg)
  have hfalse : bmReceiverGame (q := q) g u false adv n = PMF.pure true :=
    eval_bmReceiverGame_const g u false p n fun b => by
      dsimp [p, ddhOTReceiverMsg]
      exact decide_eq_true ⟨b, rfl⟩
  have htrue : bmReceiverGame (q := q) g u true adv n = PMF.pure false :=
    eval_bmReceiverGame_const g u true p n fun b' => by
      rw [decide_eq_false_iff_not]
      rintro ⟨b, hb⟩
      apply hu
      refine ⟨b + b', ?_⟩
      change u - b' • g = b • g at hb
      rw [add_smul, ← hb, sub_add_cancel]
  intro h
  have hadv := h n r adv trivial
  rw [hfalse, htrue, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hadv
  exact hsmall.not_ge hadv

/-- **Degenerate-generator refutation (`g = 0`):** when `g = 0` and `u ≠ 0`, the constant-time
test `msg.1 = 0` breaks Bellare–Micali receiver privacy with advantage `1`. -/
theorem bmReceiver_not_indistinguishableWithin_zeroGen {u : G} (hu : u ≠ 0)
    {Resource : Type*} {n : ℕ} {r : Resource} {ε : ℕ → Resource → ℝ≥0} (hsmall : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (bmReceiverGame (q := q) (0 : G) u false)
        (bmReceiverGame (q := q) (0 : G) u true) (fun _ _ _ => True) ε := by
  classical
  let p : G × G → Bool := fun msg => decide (msg.1 = 0)
  let adv : ℕ → G × G → ProbComp Bool := fun _ msg => pure (p msg)
  have hfalse : bmReceiverGame (q := q) (0 : G) u false adv n = PMF.pure true :=
    eval_bmReceiverGame_const (0 : G) u false p n fun b => by simp [p, ddhOTReceiverMsg]
  have htrue : bmReceiverGame (q := q) (0 : G) u true adv n = PMF.pure false :=
    eval_bmReceiverGame_const (0 : G) u true p n fun b => by simp [p, ddhOTReceiverMsg, hu]
  intro h
  have hadv := h n r adv trivial
  rw [hfalse, htrue, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hadv
  exact hsmall.not_ge hadv

end BellareMicali

/-! ### Chou–Orlandi receiver privacy -/

section ChouOrlandi

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- The Chou–Orlandi receiver message experiment for choice `c` against sender message `A`. -/
@[expose] noncomputable def coReceiverGame (g A : G) (c : ZMod q)
    (adversary : ℕ → G → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup ((PMF.uniformOfFintype (ZMod q)).map (coReceiverMsg g A c)) (adversary n)

/-- **Concrete receiver privacy for Chou–Orlandi OT:** whenever `A = a • g`, the receiver's
message distribution is uniform over `⟨g⟩` independent of the choice `c`, giving `0` concrete
advantage over every resource predicate `Within`. -/
theorem coReceiver_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → G → ProbComp Bool) → Prop}
    {g A : G} (hA : ∃ a : ZMod q, A = a • g) (c c' : ZMod q) :
    Game.IndistinguishableWithin (coReceiverGame g A c) (coReceiverGame g A c') Within
      fun _ _ => 0 := by
  intro n r adversary _
  obtain ⟨a, rfl⟩ := hA
  simp only [coReceiverGame, map_coReceiverMsg, Game.advantage_self, le_refl]

private theorem eval_coReceiverGame_const (g A : G) (c : ZMod q) (p : G → Bool) (n : ℕ)
    {σ' : Bool} (hp : ∀ k : ZMod q, p (coReceiverMsg g A c k) = σ') :
    coReceiverGame g A c (fun _ B => pure (p B)) n = PMF.pure σ' := by
  rw [coReceiverGame, Game.withSetup, PMF.bind_map]
  simp only [Function.comp_def, ProbComp.eval_pure, hp, PMF.bind_const]

/-- **Non-vacuity refutation for Chou–Orlandi OT in prime order:** when `c ≠ c'` and `A` is not a
multiple of `g`, an explicit distinguisher achieves advantage `1`, refuting
`Game.IndistinguishableWithin` below `1`. -/
theorem coReceiver_not_indistinguishableWithin_of_not_smul [Fact q.Prime]
    {g A : G} {c c' : ZMod q} (hc : c ≠ c') (hA : ¬ ∃ t : ZMod q, A = t • g)
    {Resource : Type*} {n : ℕ} {r : Resource} {ε : ℕ → Resource → ℝ≥0} (hsmall : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coReceiverGame g A c) (coReceiverGame g A c')
        (fun _ _ _ => True) ε := by
  classical
  let p : G → Bool := fun B => decide (∃ k : ZMod q, B = coReceiverMsg g A c k)
  let adv : ℕ → G → ProbComp Bool := fun _ B => pure (p B)
  have h1 : coReceiverGame g A c adv n = PMF.pure true :=
    eval_coReceiverGame_const g A c p n fun k => decide_eq_true ⟨k, rfl⟩
  have h2 : coReceiverGame g A c' adv n = PMF.pure false :=
    eval_coReceiverGame_const g A c' p n fun k' => by
      rw [decide_eq_false_iff_not]
      rintro ⟨k, hk⟩
      exact hA ((exists_coReceiverMsg_eq_iff g A hc).mp ⟨k, k', hk.symm⟩)
  intro h
  have hadv := h n r adv trivial
  rw [h1, h2, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hadv
  exact hsmall.not_ge hadv

/-- **Degenerate-generator refutation (`g = 0`):** when `g = 0` and `A ≠ 0` (which forces
`q ≥ 2`), the constant-time test `B = 0` distinguishes choices `0` and `1` with advantage `1`. -/
theorem coReceiver_not_indistinguishableWithin_zeroGen {A : G} (hA : A ≠ 0)
    {Resource : Type*} {n : ℕ} {r : Resource}
    {ε : ℕ → Resource → ℝ≥0} (hsmall : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coReceiverGame (q := q) (0 : G) A 0)
        (coReceiverGame (q := q) (0 : G) A 1) (fun _ _ _ => True) ε := by
  classical
  let p : G → Bool := fun B => decide (B = 0)
  let adv : ℕ → G → ProbComp Bool := fun _ B => pure (p B)
  have h0 : coReceiverGame (q := q) (0 : G) A 0 adv n = PMF.pure true :=
    eval_coReceiverGame_const (0 : G) A 0 p n fun k => by simp [p, coReceiverMsg]
  have h1 : coReceiverGame (q := q) (0 : G) A 1 adv n = PMF.pure false :=
    eval_coReceiverGame_const (0 : G) A 1 p n fun k => by simp [p, coReceiverMsg, hA]
  intro h
  have hadv := h n r adv trivial
  rw [h0, h1, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hadv
  exact hsmall.not_ge hadv

end ChouOrlandi

end Cslib.Crypto.Protocols.BellareMicaliOT
