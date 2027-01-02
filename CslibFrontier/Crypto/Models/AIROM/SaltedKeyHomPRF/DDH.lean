/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.FiniteMultiDDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BF-ROM` DDH Reductions and Zero-Query Bounds for Salted Key-Homomorphic PRFs

Connects the adaptive single-key salted key-homomorphic PRF games from
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs` to a trapdoor-free
random-self-reducible DDH target game built directly on `Cslib.Crypto.ddhFixedURerandomize` and
`Cslib.Crypto.finiteMultiDDHRerandomizeLaw` from
`CslibFrontier.Crypto.Computational.DiffieHellman.FiniteMultiDDH`.

Also proves the unconditional zero-RO-query (`T = 0`) single-key `BF-ROM` bound
`P / |Salt| + 1 / q`.

**Scope disclosure (intermediate reduction steps, issue `#25914`):** `saltedKhPrfDDHRealGame`,
`saltedKhPrfDDHRandGame`, and `saltedKhPrfDDHNonTupleGame` embed the proof-built rerandomization
simulator without an adversary efficiency class or reduction efficiency certificate. Bounding their
advantage directly is an intermediate reduction step rather than standalone computational DDH
security (tracked in `#25914`). For `T >= 1`, such bounds require `P < |G|`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfDDHEval`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfDDHRealGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfDDHRandGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfDDHNonTupleGame`: trapdoor-free `BF-ROM` DDH
  target games.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_saltedKhPrfDDH_eq_mul_nonTuple`: exact scaling
  between standard DDH and non-DDH tuple distinguishing advantage (`(q - 1) / q`).
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le_of_nonTuple`: concrete `(P, T)`-`BF-ROM`
  single-key PRF bounds from DDH.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  single-key PRF bound `P / |Salt| + 1 / q`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto Cslib.Crypto.AIROM.SaltedFDH Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Trapdoor-Free `BF-ROM` DDH Target Games -/

section DDHDefs

variable {q : ℕ} {Salt X G State : Type}
  [NeZero q] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]

/-- Trapdoor-free `BF-ROM` evaluation of an arbitrary DDH triple `(u, v, w)` via
`finiteMultiDDHRerandomizeLaw` and `SaltedFDH.plantSlice`. -/
@[expose] public noncomputable def saltedKhPrfDDHEval {P : ℕ} (g u v w : G) (m : ℕ)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
      (finiteMultiDDHRerandomizeLaw q g X u v w).bind fun t =>
        ProbComp.eval ((saltedKhPrfTableLoop a (fun x => (t x).2) B m none).run
          fun p => pure (plantSlice a H0 (fun x => (t x).1) p))

/-- Real `BF-ROM` DDH target game `(alpha * g, beta * g, (alpha * beta) * g)` for `saltedKhPrf`. -/
@[expose] public noncomputable def saltedKhPrfDDHRealGame {P : ℕ} (g : G) (m : ℕ)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β) • g) m O B

/-- Random `BF-ROM` DDH target game `(alpha * g, beta * g, gamma * g)` with uniform
`gamma : ZMod q`. -/
@[expose] public noncomputable def saltedKhPrfDDHRandGame {P : ℕ} (g : G) (m : ℕ)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
        saltedKhPrfDDHEval (q := q) g (α • g) (β • g) (γ • g) m O B

/-- Non-DDH-tuple `BF-ROM` target game `(alpha * g, beta * g, (alpha * beta + delta) * g)` with
uniform unit `delta : (ZMod q)^x`. -/
@[expose] public noncomputable def saltedKhPrfDDHNonTupleGame {P : ℕ} (g : G)
    (m : ℕ) (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
        saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β + (δ : ZMod q)) • g) m O B

private theorem rand_ddh_inner_eq [Fact q.Prime] {P : ℕ} (g : G) (m : ℕ)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State)
    (α β : ZMod q) :
    (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      saltedKhPrfDDHEval (q := q) g (α • g) (β • g) (γ • g) m O B) : ℝ) =
    (q : ℝ)⁻¹ * (Game.succProbability
      (saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β) • g) m O B) : ℝ) +
    (((q - 1 : ℕ) : ℝ) / (q : ℝ)) *
      (Game.succProbability ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
        saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β + (δ : ZMod q)) • g) m O B) : ℝ) := by
  let φ (γ : ZMod q) : ℝ :=
    (Game.succProbability (saltedKhPrfDDHEval (q := q) g (α • g) (β • g) (γ • g) m O B) : ℝ)
  have hsplit : ∑ γ : ZMod q, φ γ = φ (α * β) + ∑ δ : (ZMod q)ˣ, φ (α * β + (δ : ZMod q)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (α * β))]
    congr 1
    refine Finset.sum_bij (fun γ hγ => Units.mk0 (γ - α * β)
        (sub_ne_zero.mpr (Finset.mem_erase.mp hγ).1))
      (fun _ _ => Finset.mem_univ _) (fun γ₁ _ γ₂ _ heq =>
        sub_left_inj (a := α * β) |>.mp (by simpa using congrArg Units.val heq))
      (fun δ _ => ⟨α * β + δ, Finset.mem_erase.mpr
        ⟨fun heq => δ.ne_zero (by simpa using congrArg (· - α * β) heq), Finset.mem_univ _⟩,
        Units.ext (by simp)⟩) (fun γ _ => by simp [φ])
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hu : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, ZMod.card, hu]
  change (q : ℝ)⁻¹ * ∑ γ : ZMod q, φ γ =
    (q : ℝ)⁻¹ * φ (α * β) + ((q - 1 : ℕ) : ℝ) / (q : ℝ) *
      (((q - 1 : ℕ) : ℝ)⁻¹ * ∑ δ : (ZMod q)ˣ, φ (α * β + (δ : ZMod q)))
  rw [hsplit]
  field_simp [hq, hq1]

/-- Exact gap identity between standard DDH and non-DDH-tuple distinguishing games. -/
public theorem advantage_saltedKhPrfDDH_eq_mul_nonTuple [Fact q.Prime] {P : ℕ} (g : G) (m : ℕ)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) :
    Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
      (saltedKhPrfDDHRandGame (q := q) g m O B) =
      (((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)) *
        Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
          (saltedKhPrfDDHNonTupleGame (q := q) g m O B) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hq1 : (q : ℝ)⁻¹ + ((q - 1 : ℕ) : ℝ) / (q : ℝ) = 1 := by
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (Fact.out : q.Prime).pos]
      simp
    rw [hcast]
    field_simp [hq]
    ring
  have hsum := Game.succProbability_bind_gap (PMF.uniformOfFintype (ZMod q × ZMod q))
    (fun p => saltedKhPrfDDHEval (q := q) g (p.1 • g) (p.2 • g) ((p.1 * p.2) • g) m O B)
    (fun p => (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      saltedKhPrfDDHEval (q := q) g (p.1 • g) (p.2 • g) (γ • g) m O B)
    (fun p => saltedKhPrfDDHEval (q := q) g (p.1 • g) (p.2 • g) ((p.1 * p.2) • g) m O B)
    (fun p => (PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
      saltedKhPrfDDHEval (q := q) g (p.1 • g) (p.2 • g) ((p.1 * p.2 + (δ : ZMod q)) • g) m O B)
    ((((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)) : ℝ)
    fun ⟨α, β⟩ _ => by
      dsimp only
      rw [rand_ddh_inner_eq g m O B α β]
      have hcast : ((((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)) : ℝ) = ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
        simp only [NNReal.coe_natCast]
      rw [hcast]
      set r : ℝ :=
        ((saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β) • g) m O B).succProbability : ℝ)
      set n : ℝ := (Game.succProbability ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
        saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β + (δ : ZMod q)) • g) m O B) : ℝ)
      linear_combination -r * hq1
  have hpair (F : ZMod q → ZMod q → Game) :
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind (fun p => F p.1 p.2) =
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β => F α β := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
  rw [hpair (fun α β => saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β) • g) m O B),
    hpair (fun α β => (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      saltedKhPrfDDHEval (q := q) g (α • g) (β • g) (γ • g) m O B),
    hpair (fun α β => (PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
      saltedKhPrfDDHEval (q := q) g (α • g) (β • g) ((α * β + (δ : ZMod q)) • g) m O B)] at hsum
  exact Game.advantage_eq_mul_of_sub_eq hsum

end DDHDefs

/-! ### Exact Per-Salt Equivalence and Single-Key `BF-ROM` Bounds -/

section SingleBounds

variable {q : ℕ} {Salt X G State : Type}

private theorem eval_realLoop_eq_tableLoop [DecidableEq Salt] [SMul (ZMod q) G]
    (a : Salt) (H0 : Salt × X → G) (h : X → G) (k : ZMod q)
    (B : SaltedKhPrfOnline Salt X G State) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      ProbComp.eval ((saltedKhPrfRealLoop a k B rem st).run
        fun p => pure (plantSlice a H0 h p)) =
      ProbComp.eval ((saltedKhPrfTableLoop a (fun x => k • h x) B rem st).run
        fun p => pure (plantSlice a H0 h p))
  | 0, _ => rfl
  | rem' + 1, st => by
    rw [saltedKhPrfRealLoop, saltedKhPrfTableLoop, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval x st' =>
      simp only [run_bind, run_query, pure_bind, plantSlice, ↓reduceIte]
      exact eval_realLoop_eq_tableLoop a H0 h k B rem' (some (st', k • h x))

private theorem eval_saltedKhPrfReal_slice_eq_ddhReal
    [NeZero q] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (a : Salt) (H0 : Salt × X → G) (m : ℕ) (B : SaltedKhPrfOnline Salt X G State) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
      (uniformOracle X G).bind fun h =>
        ProbComp.eval ((saltedKhPrfRealLoop a k B m none).run
          fun p => pure (plantSlice a H0 h p))) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        (finiteMultiDDHRerandomizeLaw q g X (α • g) (β • g) ((α * β) • g)).bind fun t =>
          ProbComp.eval ((saltedKhPrfTableLoop a (fun x => (t x).2) B m none).run
            fun p => pure (plantSlice a H0 (fun x => (t x).1) p))) := by
  let e : (X → ZMod q) ≃ (X → G) := Equiv.arrowCongr (Equiv.refl X) (Equiv.ofBijective _ hg)
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  simp_rw [finiteMultiDDHRerandomizeLaw_real q g X α, PMF.bind_const, finiteMultiDDHRealTupleLaw,
    PMF.bind_map]
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  dsimp only [Function.comp_def]
  rw [eval_realLoop_eq_tableLoop]
  simp only [mul_smul]
  rfl

private theorem eval_saltedKhPrfIdeal_slice_eq_ddhNonTuple [Fact q.Prime]
    [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (a : Salt) (H0 : Salt × X → G) (m : ℕ) (B : SaltedKhPrfOnline Salt X G State) :
    ((uniformOracle X G).bind fun h =>
      (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run
          fun p => pure (plantSlice a H0 h p))) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ =>
          (finiteMultiDDHRerandomizeLaw q g X (α • g) (β • g) ((α * β + (δ : ZMod q)) • g)).bind
            fun t => ProbComp.eval ((saltedKhPrfTableLoop a (fun x => (t x).2) B m none).run
              fun p => pure (plantSlice a H0 (fun x => (t x).1) p))) := by
  let splitEquiv : (X → ZMod q × ZMod q) ≃ (X → ZMod q) × (X → ZMod q) :=
    { toFun := fun f => (Prod.fst ∘ f, Prod.snd ∘ f)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : (X → ZMod q × ZMod q) ≃ (X → G) × (X → G) :=
    splitEquiv.trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl X) (Equiv.ofBijective _ hg))
        (Equiv.arrowCongr (Equiv.refl X) (Equiv.ofBijective _ hg)))
  have hrhs (α β : ZMod q) (δ : (ZMod q)ˣ) :
      finiteMultiDDHRerandomizeLaw q g X (α • g) (β • g) ((α * β + (δ : ZMod q)) • g) =
        finiteMultiDDHRandomTupleLaw q g X :=
    finiteMultiDDHRerandomizeLaw_random q g X (fun heq => δ.ne_zero (by
      simpa using congrArg (· - α * β) heq))
  simp_rw [hrhs, PMF.bind_const, finiteMultiDDHRandomTupleLaw, PMF.bind_map]
  unfold uniformOracle
  have hprod : (PMF.uniformOfFintype (X → G)).bind (fun h =>
      (PMF.uniformOfFintype (X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run
          fun p => pure (plantSlice a H0 h p))) =
      (PMF.uniformOfFintype ((X → G) × (X → G))).bind fun p =>
        ProbComp.eval ((saltedKhPrfTableLoop a p.2 B m none).run
          fun x => pure (plantSlice a H0 p.1 x)) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
  refine hprod.trans ?_
  rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

private theorem salt_slice_eq_of_not_bad
    [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P : ℕ} (O : BitFixingOracle (Salt × X) G P) {a : Salt}
    (ha : a ∉ O.fixed.image Prod.fst) (F : (Salt × X → G) → PMF Bool) :
    O.toPMF.bind F = O.toPMF.bind fun H0 => (uniformOracle X G).bind fun h =>
      F (plantSlice a H0 h) := by
  simpa only [extend_eq_plantSlice] using (O.toPMF_bind_bind_extend
    (e := fun x : X => (a, x)) (fun _ _ h => by simpa using h)
    (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)) F).symm

/-- Concrete `(P, T)`-`BF-ROM` single-key PRF bound from `saltedKhPrfDDHRealGame` vs
`saltedKhPrfDDHNonTupleGame` (valid for all `P, m, T`). -/
public theorem bfrom_saltedKhPrf_le_of_nonTuple [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) :
    (Game.advantage (bfromGame O (saltedKhPrfRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfIdealExperiment m) B) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
          (saltedKhPrfDDHNonTupleGame (q := q) g m O B) : ℝ) := by
  let bad : Finset Salt := O.fixed.image Prod.fst
  let dR (a : Salt) : Game := (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β => O.toPMF.bind fun H0 =>
      (finiteMultiDDHRerandomizeLaw q g X (α • g) (β • g) ((α * β) • g)).bind fun t =>
        ProbComp.eval ((saltedKhPrfTableLoop a (fun x => (t x).2) B m none).run
          fun p => pure (plantSlice a H0 (fun x => (t x).1) p))
  let dN (a : Salt) : Game := (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun δ => O.toPMF.bind fun H0 =>
        (finiteMultiDDHRerandomizeLaw q g X (α • g) (β • g) ((α * β + (δ : ZMod q)) • g)).bind
          fun t => ProbComp.eval ((saltedKhPrfTableLoop a (fun x => (t x).2) B m none).run
            fun p => pure (plantSlice a H0 (fun x => (t x).1) p))
  let rA (a : Salt) : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
    ProbComp.eval ((saltedKhPrfRealLoop a k B m none).run fun p => pure (H p))
  let iA (a : Salt) : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
    ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p))
  have hrEq : bfromGame O (saltedKhPrfRealExperiment (q := q) m) B =
      (PMF.uniformOfFintype Salt).bind rA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, rA] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ ZMod q) >>= fun k => saltedKhPrfRealLoop a k B m none)
  have hiEq : bfromGame O (saltedKhPrfIdealExperiment m) B =
      (PMF.uniformOfFintype Salt).bind iA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, iA, uniformOracle] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ (X → G)) >>= fun f => saltedKhPrfTableLoop a f B m none)
  have hdREq : saltedKhPrfDDHRealGame (q := q) g m O B = (PMF.uniformOfFintype Salt).bind dR :=
    (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)
  have hdNEq : saltedKhPrfDDHNonTupleGame (q := q) g m O B = (PMF.uniformOfFintype Salt).bind dN :=
    (congrArg (PMF.bind _) (funext fun _ =>
      (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans
        (PMF.bind_comm _ _ _))).trans (PMF.bind_comm _ _ _)
  have hreal_ok (a : Salt) (ha : a ∉ bad) : rA a = dR a := by
    rw [show rA a = _ from salt_slice_eq_of_not_bad O ha _]
    exact (congrArg (PMF.bind _) (funext fun H0 => (PMF.bind_comm _ _ _).trans
      (eval_saltedKhPrfReal_slice_eq_ddhReal hg a H0 m B))).trans
      ((PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)))
  have hideal_ok (a : Salt) (ha : a ∉ bad) : iA a = dN a := by
    rw [show iA a = _ from salt_slice_eq_of_not_bad O ha _]
    exact (congrArg (PMF.bind _) (funext fun H0 =>
      eval_saltedKhPrfIdeal_slice_eq_ddhNonTuple hg a H0 m B)).trans
      ((PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ =>
        (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)))))
  let badG := fun a : Salt => PMF.pure (if a ∈ bad then true else false)
  have hbind (f₁ f₂ : Salt → Game) (hok : ∀ a, a ∉ bad → f₁ a = f₂ a) :=
    Game.advantage_bind_le_succProbability_bind_on_support (PMF.uniformOfFintype Salt) f₁ f₂ badG
      fun a _ => by
        by_cases ha : a ∈ bad
        · simpa [badG, ha, Game.succProbability] using Game.advantage_le_one (f₁ a) (f₂ a)
        · simp [badG, ha, hok a ha]
  have htri := NNReal.coe_le_coe.mpr <|
    (Game.advantage_triangle _ ((PMF.uniformOfFintype Salt).bind dR) _).trans <|
      add_le_add (hbind rA dR hreal_ok) <|
        (Game.advantage_triangle _ ((PMF.uniformOfFintype Salt).bind dN) _).trans <|
          add_le_add le_rfl (hbind dN iA fun a ha => (hideal_ok a ha).symm)
  rw [hrEq, hiEq, hdREq, hdNEq]
  rw [NNReal.coe_add, NNReal.coe_add, Internal.bad_salt_prob_eq bad] at htri
  have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSpos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  linarith [div_le_div_of_nonneg_right hbad hSpos.le]

/-- Concrete `(P, T)`-`BF-ROM` single-key PRF bound from standard DDH
(`saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame`), valid for all `P, m, T`. -/
public theorem bfrom_saltedKhPrf_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfOnline Salt X G State) :
    (Game.advantage (bfromGame O (saltedKhPrfRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfIdealExperiment m) B) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
          (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
            (saltedKhPrfDDHRandGame (q := q) g m O B) : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  have hscale := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (advantage_saltedKhPrfDDH_eq_mul_nonTuple (q := q) g m O B)
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast] at hscale
  have hnt : (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
      (saltedKhPrfDDHNonTupleGame (q := q) g m O B) : ℝ) =
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
        (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
          (saltedKhPrfDDHRandGame (q := q) g m O B) : ℝ) := by
    rw [hscale]
    field_simp [hq, hq1]
  rw [← hnt]
  exact bfrom_saltedKhPrf_le_of_nonTuple hg O B

/-! ### Unconditional Zero-Query (`T = 0`) Single-Key `BF-ROM` Bound -/

private theorem eval_tableLoop_zero_eq
    (a : Salt) (H H' : Salt × X → G) (f : X → G) {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      ProbComp.eval ((saltedKhPrfTableLoop a f B rem st).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfTableLoop a f B rem st).run fun p => pure (H' p))
  | 0, st => by
    simp only [saltedKhPrfTableLoop, run_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB (a, st)) H H']
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | rem' + 1, st => by
    simp only [saltedKhPrfTableLoop, run_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB (a, st)) H H']
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval x st' => exact eval_tableLoop_zero_eq a H H' f hB rem' (some (st', f x))

private theorem unfixed_salt_zero_adv_le [Fact q.Prime]
    [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} (O : BitFixingOracle (Salt × X) G P) {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded 0) {a : Salt} (ha : a ∉ O.fixed.image Prod.fst) :
    (Game.advantage
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfRealLoop a k B m none).run fun p => pure (H p)))
      (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p))) : ℝ) ≤
      1 / (q : ℝ) := by
  let iA : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
    ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p))
  have hR : (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfRealLoop a k B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun k => O.toPMF.bind fun H0 =>
        (uniformOracle X G).bind fun h =>
          ProbComp.eval ((saltedKhPrfTableLoop a (fun x => k • h x) B m none).run
            fun p => pure (H0 p)) := by
    rw [salt_slice_eq_of_not_bad O ha _]
    refine (congrArg (PMF.bind O.toPMF) (funext fun H0 => (PMF.bind_comm _ _ _).trans <|
      congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun h => by
        rw [eval_realLoop_eq_tableLoop,
          eval_tableLoop_zero_eq a (plantSlice a H0 h) H0 (fun x => k • h x) hB])))).trans
      (PMF.bind_comm _ _ _)
  have hnz (k : ZMod q) (hk : k ≠ 0) :
      (O.toPMF.bind fun H0 => (uniformOracle X G).bind fun h =>
        ProbComp.eval ((saltedKhPrfTableLoop a (fun x => k • h x) B m none).run
          fun p => pure (H0 p))) = iA :=
    congrArg (PMF.bind O.toPMF) (funext fun _ => by
      have hbij : Function.Bijective fun h : X → G => fun x => k • h x :=
        Function.bijective_iff_has_inverse.mpr ⟨fun h x => k⁻¹ • h x,
          fun _ => funext fun _ => by simp [← mul_smul, inv_mul_cancel₀ hk],
          fun _ => funext fun _ => by simp [← mul_smul, mul_inv_cancel₀ hk]⟩
      conv_rhs =>
        rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij),
          PMF.bind_map]
      rfl)
  rw [hR, show (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
      ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun _ => iA from (PMF.bind_const _ _).symm]
  have hbd := NNReal.coe_le_coe.mpr <| Game.advantage_bind_le_succProbability_bind_on_support
    (PMF.uniformOfFintype (ZMod q))
    (fun k => O.toPMF.bind fun H0 => (uniformOracle X G).bind fun h =>
      ProbComp.eval ((saltedKhPrfTableLoop a (fun x => k • h x) B m none).run fun p => pure (H0 p)))
    (fun _ => iA) (fun k => PMF.pure (decide (k = 0)))
    fun k _ => by
      by_cases hk : k = 0
      · simpa [hk, Game.succProbability] using Game.advantage_le_one _ _
      · rw [hnz k hk]
        simp [hk]
  exact hbd.trans_eq (by simp [Game.coe_succProbability, ZMod.card, one_div])

/-- Unconditional zero-RO-query (`T = 0`) `BF-ROM` single-key PRF bound: `P / |Salt| + 1 / q`. -/
public theorem bfrom_saltedKhPrf_zero_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} (O : BitFixingOracle (Salt × X) G P) {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedKhPrfRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfIdealExperiment m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
  let bad : Finset Salt := O.fixed.image Prod.fst
  let rA (a : Salt) : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
    ProbComp.eval ((saltedKhPrfRealLoop a k B m none).run fun p => pure (H p))
  let iA (a : Salt) : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
    ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p))
  have hrEq : bfromGame O (saltedKhPrfRealExperiment (q := q) m) B =
      (PMF.uniformOfFintype Salt).bind rA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, rA] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ ZMod q) >>= fun k => saltedKhPrfRealLoop a k B m none)
  have hiEq : bfromGame O (saltedKhPrfIdealExperiment m) B =
      (PMF.uniformOfFintype Salt).bind iA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, iA, uniformOracle] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ (X → G)) >>= fun f => saltedKhPrfTableLoop a f B m none)
  have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hqne : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  let err (a : Salt) : ℝ≥0∞ := if a ∈ bad then 1 else ((q : ℝ≥0)⁻¹ : ℝ≥0∞)
  have havg := Game.coe_advantage_bind_le_affine_tsum (PMF.uniformOfFintype Salt) rA iA
    (b := 0) (c := 1) (err := err) fun a _ => by
      by_cases ha : a ∈ bad
      · simpa [err, ha] using ENNReal.coe_le_coe.mpr (Game.advantage_le_one (rA a) (iA a))
      · rw [show err a = _ from ite_eq_right ha, zero_add, one_mul, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_le_ofReal (by
          simpa [one_div] using unfixed_salt_zero_adv_le (q := q) (m := m) O hB ha)).trans_eq
          (by
            rw [ENNReal.ofReal_inv_of_pos hqpos, ENNReal.ofReal_natCast]
            simp)
  have hne : ∀ a : Salt, PMF.uniformOfFintype Salt a * err a ≠ ⊤ := fun _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      dsimp only [err]
      split_ifs <;> simp [hqne])
  have hreal := ENNReal.toReal_mono
    (by
      simp only [tsum_fintype, zero_add, one_mul]
      exact ENNReal.sum_ne_top.mpr fun a _ => hne a) havg
  simp only [ENNReal.coe_toReal, zero_add, one_mul, tsum_fintype] at hreal
  rw [ENNReal.toReal_sum fun a _ => hne a] at hreal
  rw [hrEq, hiEq]
  refine hreal.trans ?_
  calc ∑ a : Salt, (PMF.uniformOfFintype Salt a * err a).toReal
      = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (if a ∈ bad then (1 : ℝ) else 1 / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply_toReal]
        dsimp only [err]
        split_ifs <;> simp [one_div]
    _ ≤ (Fintype.card Salt : ℝ)⁻¹ *
          ∑ a : Salt, ((if a ∈ bad then (1 : ℝ) else 0) + 1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity]) (by positivity)
    _ = (bad.card : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by gcongr

end SingleBounds

/-! ### Closed `DDH` Target Game Non-Vacuity Witnesses -/

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : BitFixingOracle (BitString 4 × Bool) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedKhPrfOnline (BitString 4) Bool (ZMod 17) Unit :=
      fun _ => pure (.guess true)
    Game.succProbability (saltedKhPrfDDHEval (q := 17) (1 : ZMod 17) 0 0 0 1 O B) = 1 ∧
      Game.succProbability (saltedKhPrfDDHRealGame (q := 17) (1 : ZMod 17) 1 O B) = 1 ∧
      Game.succProbability (saltedKhPrfDDHRandGame (q := 17) (1 : ZMod 17) 1 O B) = 1 ∧
      Game.succProbability (saltedKhPrfDDHNonTupleGame (q := 17) (1 : ZMod 17) 1 O B) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O B
  simp [saltedKhPrfDDHRealGame, saltedKhPrfDDHRandGame, saltedKhPrfDDHNonTupleGame,
    saltedKhPrfDDHEval, saltedKhPrfTableLoop, B, Game.succProbability, PMF.bind_const]

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
