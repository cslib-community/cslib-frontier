/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.ProxyReEncryption
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Computational.UnitSampling

/-!
# Concrete single-ciphertext hiding bound for `BBS` proxy re-encryption

A pointwise concrete `DDH` reduction for fixed-message single-ciphertext hiding in `BBS` over a
finite `ZMod q`-module (`Cslib.Crypto.ddhAdvantage`). Secret keys are sampled uniformly from
`(ZMod q)ˣ`, so every key is invertible and decryptable.

## Scope

Fixed-group single-ciphertext games (`ProbComp`, fixed `(m₀, m₁)` with no encryption or
re-encryption oracles, so **not** full IND-CPA). Polynomial-time Turing encodings (`IsPPT`) and full
CCA/PRE oracles are out of scope (#5285, #11120). Sampling keys over `(ZMod q)ˣ`
(`Game.advantage_bind_units_le`) costs `(q - q.totient) / q` at each challenge bit, which is `q⁻¹`
for prime `q`. The reduction reuses `Cslib.Crypto.ddhRealExperiment`, `ddhRandomExperiment`,
`ddhAdvantage`, and `Cslib.Crypto.uniformOfFintype_bind_smul_add` from
`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`.

The second-level `AFGH` scheme is not covered: its symmetric pairing breaks `DDH` in the source
group, so its hiding needs a target-group bilinear assumption.

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.bbsSingleMsgExperiment`,
  `Cslib.Crypto.ProxyReEncryption.ddhToBbsSingleMsg`: fixed-message single-ciphertext hiding
  experiment and `DDH` distinguisher map for `BBS`.

## Main results

* `Cslib.Crypto.ProxyReEncryption.ddhRandomExperiment_ddhToBbsSingleMsg_eq`: in the random-triple
  world the reduction's view does not depend on the message when `· • g` is surjective.
* `Cslib.Crypto.ProxyReEncryption.advantage_bbsSingleMsgExperiment_le_ddh`: pointwise `DDH` bound
  for `bbsSingleMsgExperiment`.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section BBSConcrete

/-- `BBS` fixed-message single-ciphertext hiding experiment encrypting `m₀` (`false`) or `m₁`
(`true`) under a uniform unit secret key `a ← (ZMod q)ˣ` (NOT full IND-CPA). -/
noncomputable def bbsSingleMsgExperiment (q : ℕ) [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G]
    (g m₀ m₁ : G) (b : Bool) (D : G → G × G → ProbComp Bool) : Experiment := do
  let a ← $ᵗ (ZMod q)ˣ
  let r ← $ᵗ ZMod q
  D ((a : ZMod q) • g) (BBS.enc g ((a : ZMod q) • g) (if b then m₁ else m₀) r)

/-- Unfolding equation for `bbsSingleMsgExperiment`. -/
theorem bbsSingleMsgExperiment_eq (q : ℕ) [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G]
    (g m₀ m₁ : G) (b : Bool) (D : G → G × G → ProbComp Bool) :
    bbsSingleMsgExperiment q g m₀ m₁ b D = (do
      let a ← $ᵗ (ZMod q)ˣ
      let r ← $ᵗ ZMod q
      D ((a : ZMod q) • g) (BBS.enc g ((a : ZMod q) • g) (if b then m₁ else m₀) r)) := by
  simp only [bbsSingleMsgExperiment]

/-- Reduction distinguisher mapping `DDH` triples `(x, y, w)` to `BBS` ciphertext input
`(x, (w, m + y))`. -/
@[expose] def ddhToBbsSingleMsg {G : Type} [AddCommGroup G]
    (m : G) (D : G → G × G → ProbComp Bool) (x y w : G) : ProbComp Bool :=
  D x (w, m + y)

/-- Exact `0`-advantage hiding in the `DDH` random-triple world for `ddhToBbsSingleMsg` whenever
`· • g` is surjective. -/
theorem ddhRandomExperiment_ddhToBbsSingleMsg_eq {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] {g : G}
    (hg : Function.Surjective fun r : ZMod q => r • g)
    (m₀ m₁ : G) (D : G → G × G → ProbComp Bool) :
    ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₀ D)) =
      ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₁ D)) := by
  simp only [eval_ddhRandomExperiment, ddhToBbsSingleMsg]
  congr 1; funext a
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext u
  have hr (m : G) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval (D (a • g) (u • g, m + r • g))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval (D (a • g) (u • g, r • g)) := by
    simpa only [add_comm m _] using
      Cslib.Crypto.uniformOfFintype_bind_smul_add hg m
        fun x => ProbComp.eval (D (a • g) (u • g, x))
  exact (hr m₀).trans (hr m₁).symm

/-- Pointwise fixed-message single-ciphertext `DDH -> BBS` hiding bound:
for surjective `· • g`, the distinguishing advantage in `bbsSingleMsgExperiment` is at most
`2 * ((q - q.totient) / q)` (equal to `2 * q⁻¹` for prime `q`) plus the `DDH` advantages of
`ddhToBbsSingleMsg m₀ D` and `ddhToBbsSingleMsg m₁ D`. -/
theorem advantage_bbsSingleMsgExperiment_le_ddh {q : ℕ} [NeZero q] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] {g : G}
    (hg : Function.Surjective fun r : ZMod q => r • g)
    (m₀ m₁ : G) (D : G → G × G → ProbComp Bool) :
    Experiment.advantage (bbsSingleMsgExperiment q g m₀ m₁ false D)
        (bbsSingleMsgExperiment q g m₀ m₁ true D) ≤
      2 * (((q - q.totient : ℕ) : ℝ≥0) / q) +
        ddhAdvantage q g (ddhToBbsSingleMsg m₀ D) +
        ddhAdvantage q g (ddhToBbsSingleMsg m₁ D) := by
  have henc (a r : ZMod q) (m : G) : BBS.enc g (a • g) m r = ((a * r) • g, m + r • g) := by
    simp [BBS.enc, smul_smul, mul_comm r a]
  let unifBody (m : G) (a : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun r =>
      ProbComp.eval (D (a • g) (BBS.enc g (a • g) m r))
  have hexp (b : Bool) :
      ProbComp.eval (bbsSingleMsgExperiment q g m₀ m₁ b D) =
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun a => unifBody (if b then m₁ else m₀) a := by
    simp only [bbsSingleMsgExperiment, unifBody, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hunif (m : G) :
      ProbComp.eval (ddhRealExperiment q g (ddhToBbsSingleMsg m D)) =
        (PMF.uniformOfFintype (ZMod q)).bind (unifBody m) := by
    simp only [eval_ddhRealExperiment, unifBody, ddhToBbsSingleMsg, henc]
  have hu0 :
      Game.advantage (ProbComp.eval (bbsSingleMsgExperiment q g m₀ m₁ false D))
          ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₀)) ≤
        ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [hexp false, Game.advantage_comm]
    exact Game.advantage_bind_units_le q (unifBody m₀)
  have hu1 :
      Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₁))
          (ProbComp.eval (bbsSingleMsgExperiment q g m₀ m₁ true D)) ≤
        ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [hexp true]
    exact Game.advantage_bind_units_le q (unifBody m₁)
  have hd0 :
      Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₀))
          (ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₀ D))) =
        ddhAdvantage q g (ddhToBbsSingleMsg m₀ D) := by
    rw [← hunif m₀]; rfl
  have hd1 :
      Game.advantage (ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₁ D)))
          ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₁)) =
        ddhAdvantage q g (ddhToBbsSingleMsg m₁ D) := by
    rw [Game.advantage_comm, ← hunif m₁]; rfl
  have hhalf0 := (Game.advantage_triangle _ _ _).trans (add_le_add hu0 hd0.le)
  have hhalf1 :
      Game.advantage (ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₀ D)))
          (ProbComp.eval (bbsSingleMsgExperiment q g m₀ m₁ true D)) ≤
        ddhAdvantage q g (ddhToBbsSingleMsg m₁ D) + ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [ddhRandomExperiment_ddhToBbsSingleMsg_eq hg m₀ m₁ D]
    exact (Game.advantage_triangle _ _ _).trans (add_le_add hd1.le hu1)
  have hfull := (Game.advantage_triangle _ _ _).trans (add_le_add hhalf0 hhalf1)
  simpa only [Experiment.advantage, two_mul, add_assoc, add_left_comm, add_comm] using hfull

end BBSConcrete

end Cslib.Crypto.ProxyReEncryption
