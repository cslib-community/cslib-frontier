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
# Concrete single-ciphertext hiding bounds for `BBS` and `AFGH` proxy re-encryption

Pointwise concrete `DDH` reductions for fixed-message single-ciphertext hiding in `BBS` and
second-level `AFGH` over finite `ZMod q`-modules (`Cslib.Crypto.ddhAdvantage`), sampling secret
keys uniformly from `(ZMod q)ˣ` so every key is invertible and decryptable.

## Scope

Fixed-group single-ciphertext games (`ProbComp`, fixed `(m₀, m₁)` with no encryption or
re-encryption oracles — **not** full IND-CPA); polynomial-time Turing encodings (`IsPPT`) and full
CCA/PRE oracles are out of scope (`#5285`, `#11120`). Secret keys are sampled uniformly over
`(ZMod q)ˣ` (`Game.advantage_bind_units_le` pays the `(q - q.totient) / q` hop at each challenge
bit, simplifying to `q⁻¹` when `q` is prime), avoiding non-decryptable `a = 0` keys. Both reductions
reuse `Cslib.Crypto.ddhRealExperiment` / `ddhRandomExperiment` / `ddhAdvantage` and
`Cslib.Crypto.uniformOfFintype_bind_smul_add` from
`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean` directly.

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.bbsSingleMsgExperiment`,
  `Cslib.Crypto.ProxyReEncryption.ddhToBbsSingleMsg`: fixed-message single-ciphertext hiding
  experiment and `DDH` distinguisher map for `BBS`.
* `Cslib.Crypto.ProxyReEncryption.afghSingleMsgExperiment`,
  `Cslib.Crypto.ProxyReEncryption.ddhToAfghSingleMsg`: fixed-message second-level hiding experiment
  and `G`-`DDH` distinguisher map for `AFGH`.

## Main results

* `Cslib.Crypto.ProxyReEncryption.ddhRandomExperiment_ddhToBbsSingleMsg_eq`,
  `Cslib.Crypto.ProxyReEncryption.advantage_bbsSingleMsgExperiment_le_ddh`: exact `0`-error hiding
  in the random-triple world when `· • g` is surjective, and pointwise `DDH` bound for
  `bbsSingleMsgExperiment`.
* `Cslib.Crypto.ProxyReEncryption.ddhRandomExperiment_ddhToAfghSingleMsg_eq`,
  `Cslib.Crypto.ProxyReEncryption.advantage_afghSingleMsgExperiment_le_ddh`: exact `0`-error
  hiding in the random-triple world when `· • P.Z` is surjective, and pointwise `G`-`DDH` bound for
  `afghSingleMsgExperiment`.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section SharedReduction

private theorem eval_ddhRandom_add_smul_eq {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [Module (ZMod q) M]
    {g : G} {z : M} (hz : Function.Surjective fun r : ZMod q => r • z)
    (toM : G → M) (htom : ∀ r : ZMod q, toM (r • g) = r • z)
    (D : G → G → M → ProbComp Bool) (m₀ m₁ : M) :
    ProbComp.eval (ddhRandomExperiment q g fun x y w => D x w (m₀ + toM y)) =
      ProbComp.eval (ddhRandomExperiment q g fun x y w => D x w (m₁ + toM y)) := by
  simp only [eval_ddhRandomExperiment]
  congr 1; funext a
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext u
  have hr (m : M) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval (D (a • g) (u • g) (m + toM (r • g)))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval (D (a • g) (u • g) (r • z)) := by
    simp only [htom]
    simpa only [add_comm m _] using
      Cslib.Crypto.uniformOfFintype_bind_smul_add hz m
        fun x => ProbComp.eval (D (a • g) (u • g) x)
  exact (hr m₀).trans (hr m₁).symm

private theorem advantage_singleMsg_le_ddh {q : ℕ} [NeZero q] {G M : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup M] [Module (ZMod q) M]
    {g : G} {z : M} (hz : Function.Surjective fun r : ZMod q => r • z)
    (toM : G → M) (htom : ∀ r : ZMod q, toM (r • g) = r • z)
    (enc : G → M → ZMod q → G × M)
    (henc : ∀ (a r : ZMod q) (m : M), enc (a • g) m r = ((a * r) • g, m + toM (r • g)))
    (m₀ m₁ : M) (D : G → G × M → ProbComp Bool) :
    let exp (b : Bool) : Experiment := do
      let a ← $ᵗ (ZMod q)ˣ
      let r ← $ᵗ ZMod q
      D ((a : ZMod q) • g) (enc ((a : ZMod q) • g) (if b then m₁ else m₀) r)
    let ddhD (m : M) (x y w : G) : ProbComp Bool := D x (w, m + toM y)
    Experiment.advantage (exp false) (exp true) ≤
      2 * (((q - q.totient : ℕ) : ℝ≥0) / q) +
        ddhAdvantage q g (ddhD m₀) + ddhAdvantage q g (ddhD m₁) := by
  intro exp ddhD
  let unifBody (m : M) (a : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun r =>
      ProbComp.eval (D (a • g) (enc (a • g) m r))
  have hexp (b : Bool) :
      ProbComp.eval (exp b) =
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun a => unifBody (if b then m₁ else m₀) a := by
    simp only [exp, unifBody, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hunif (m : M) :
      ProbComp.eval (ddhRealExperiment q g (ddhD m)) =
        (PMF.uniformOfFintype (ZMod q)).bind (unifBody m) := by
    simp only [eval_ddhRealExperiment, unifBody, ddhD, henc]
  have hu0 :
      Game.advantage (ProbComp.eval (exp false))
          ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₀)) ≤
        ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [hexp false, Game.advantage_comm]
    exact Game.advantage_bind_units_le q (unifBody m₀)
  have hu1 :
      Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₁))
          (ProbComp.eval (exp true)) ≤
        ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [hexp true]
    exact Game.advantage_bind_units_le q (unifBody m₁)
  have hd0 :
      Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₀))
          (ProbComp.eval (ddhRandomExperiment q g (ddhD m₀))) =
        ddhAdvantage q g (ddhD m₀) := by
    rw [← hunif m₀]; rfl
  have hd1 :
      Game.advantage (ProbComp.eval (ddhRandomExperiment q g (ddhD m₁)))
          ((PMF.uniformOfFintype (ZMod q)).bind (unifBody m₁)) =
        ddhAdvantage q g (ddhD m₁) := by
    rw [Game.advantage_comm, ← hunif m₁]; rfl
  have hrand :
      ProbComp.eval (ddhRandomExperiment q g (ddhD m₀)) =
        ProbComp.eval (ddhRandomExperiment q g (ddhD m₁)) :=
    eval_ddhRandom_add_smul_eq hz toM htom (fun x w c => D x (w, c)) m₀ m₁
  have hhalf0 :
      Game.advantage (ProbComp.eval (exp false))
          (ProbComp.eval (ddhRandomExperiment q g (ddhD m₀))) ≤
        ((q - q.totient : ℕ) : ℝ≥0) / q + ddhAdvantage q g (ddhD m₀) :=
    (Game.advantage_triangle _ _ _).trans (add_le_add hu0 hd0.le)
  have hhalf1 :
      Game.advantage (ProbComp.eval (ddhRandomExperiment q g (ddhD m₀)))
          (ProbComp.eval (exp true)) ≤
        ddhAdvantage q g (ddhD m₁) + ((q - q.totient : ℕ) : ℝ≥0) / q := by
    rw [hrand]
    exact (Game.advantage_triangle _ _ _).trans (add_le_add hd1.le hu1)
  have hfull := (Game.advantage_triangle _ _ _).trans (add_le_add hhalf0 hhalf1)
  simpa only [Experiment.advantage, two_mul, add_assoc, add_left_comm, add_comm] using hfull

end SharedReduction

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
      ProbComp.eval (ddhRandomExperiment q g (ddhToBbsSingleMsg m₁ D)) :=
  eval_ddhRandom_add_smul_eq hg id (fun _ => rfl) (fun x w c => D x (w, c)) m₀ m₁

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
        ddhAdvantage q g (ddhToBbsSingleMsg m₁ D) :=
  advantage_singleMsg_le_ddh hg id (fun _ => rfl) (BBS.enc g)
    (fun a r m => by simp [BBS.enc, smul_smul, mul_comm r a]) m₀ m₁ D

end BBSConcrete

section AFGHConcrete

/-- `AFGH` fixed-message second-level single-ciphertext hiding experiment encrypting `m₀` (`false`)
or `m₁` (`true`) under a uniform unit secret key `a ← (ZMod q)ˣ` (NOT full IND-CPA). -/
noncomputable def afghSingleMsgExperiment {q : ℕ} [NeZero q] {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT) (m₀ m₁ : GT) (b : Bool)
    (D : G → G × GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ (ZMod q)ˣ
  let r ← $ᵗ ZMod q
  D ((a : ZMod q) • P.g) (P.enc2 ((a : ZMod q) • P.g) (if b then m₁ else m₀) r)

/-- Unfolding equation for `afghSingleMsgExperiment`. -/
theorem afghSingleMsgExperiment_eq {q : ℕ} [NeZero q] {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT) (m₀ m₁ : GT) (b : Bool)
    (D : G → G × GT → ProbComp Bool) :
    afghSingleMsgExperiment P m₀ m₁ b D = (do
      let a ← $ᵗ (ZMod q)ˣ
      let r ← $ᵗ ZMod q
      D ((a : ZMod q) • P.g) (P.enc2 ((a : ZMod q) • P.g) (if b then m₁ else m₀) r)) := by
  simp only [afghSingleMsgExperiment]

/-- Reduction distinguisher mapping `G`-`DDH` triples `(x, y, w)` to `AFGH` second-level
ciphertext input `(x, (w, m + P.pair y P.g))`. -/
@[expose] def ddhToAfghSingleMsg {q : ℕ} {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT) (m : GT) (D : G → G × GT → ProbComp Bool) (x y w : G) :
    ProbComp Bool :=
  D x (w, m + P.pair y P.g)

private theorem pair_smul_gen {q : ℕ} {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT) (r : ZMod q) : P.pair (r • P.g) P.g = r • P.Z := by
  rw [map_smul, LinearMap.smul_apply, AFGH.Params.Z]

/-- Exact `0`-advantage hiding in the `G`-`DDH` random-triple world for `ddhToAfghSingleMsg`
whenever `· • P.Z` is surjective. -/
theorem ddhRandomExperiment_ddhToAfghSingleMsg_eq {q : ℕ} [NeZero q] {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT)
    (hZ : Function.Surjective fun r : ZMod q => r • P.Z)
    (m₀ m₁ : GT) (D : G → G × GT → ProbComp Bool) :
    ProbComp.eval (ddhRandomExperiment q P.g (ddhToAfghSingleMsg P m₀ D)) =
      ProbComp.eval (ddhRandomExperiment q P.g (ddhToAfghSingleMsg P m₁ D)) :=
  eval_ddhRandom_add_smul_eq hZ (fun y => P.pair y P.g) (pair_smul_gen P)
    (fun x w c => D x (w, c)) m₀ m₁

/-- Pointwise fixed-message single-ciphertext `G`-`DDH -> AFGH` second-level hiding bound:
for surjective `· • P.Z`, the distinguishing advantage in `afghSingleMsgExperiment` is at most
`2 * ((q - q.totient) / q)` (equal to `2 * q⁻¹` for prime `q`) plus the `G`-`DDH` advantages of
`ddhToAfghSingleMsg P m₀ D` and `ddhToAfghSingleMsg P m₁ D`. -/
theorem advantage_afghSingleMsgExperiment_le_ddh {q : ℕ} [NeZero q] {G GT : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]
    (P : AFGH.Params q G GT)
    (hZ : Function.Surjective fun r : ZMod q => r • P.Z)
    (m₀ m₁ : GT) (D : G → G × GT → ProbComp Bool) :
    Experiment.advantage (afghSingleMsgExperiment P m₀ m₁ false D)
        (afghSingleMsgExperiment P m₀ m₁ true D) ≤
      2 * (((q - q.totient : ℕ) : ℝ≥0) / q) +
        ddhAdvantage q P.g (ddhToAfghSingleMsg P m₀ D) +
        ddhAdvantage q P.g (ddhToAfghSingleMsg P m₁ D) :=
  advantage_singleMsg_le_ddh hZ (fun y => P.pair y P.g) (pair_smul_gen P) P.enc2
    (fun a r m => by simp [AFGH.Params.enc2, AFGH.Params.Z, smul_smul, mul_comm r a])
    m₀ m₁ D

end AFGHConcrete

end Cslib.Crypto.ProxyReEncryption
