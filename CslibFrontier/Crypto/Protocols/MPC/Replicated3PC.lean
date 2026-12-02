/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# 3-Party 1-Private Replicated Secret Sharing and 1-Round Multiplication over Commutative Rings

This module formalizes 3-party 1-private replicated secret sharing (RSS) and 1-round honest-majority
3-party multiplication over an arbitrary finite commutative ring `R` (`[CommRing R] [Fintype R]
[DecidableEq R]`), including composite rings such as `ZMod (2^k)` where Shamir polynomial
interpolation fails due to zero-divisors:

1. **3-Party Replicated Secret Sharing (`RSS3Share`, `reconstruct`, `partyHold`, `rss3ShareDist`):**
   - A 3-additive sharing `x : Fin 3 → R` with reconstructed secret
     `reconstruct x = x 0 + x 1 + x 2 = ∑ i : Fin 3, x i`.
   - Each party `i : Fin 3` holds the cyclic pair `partyHold x i = (x i, x (i + 1))`.
   - **Linearity and 2-of-3 reconstruction (`reconstruct_add`, `reconstruct_smul`,
     `reconstruct_addConst`, `reconstructTwo_partyHold`, `eq_of_partyHold_eq_of_ne`):** linear
     operations reconstruct linearly, and any two distinct parties `i ≠ j` jointly hold all three
     additive components and uniquely determine `x`.
   - **Exact 1-privacy (`rss3ShareDist`, `reconstruct_rss3ShareDist`,
     `eval_partyHold_rss3ShareDist`):** built directly on `ProbComp.sampleAdditiveShares 3` from
     `CslibFrontier/Languages/Probabilistic/Sharing.lean` (so correlated zero-sharing is
     `ProbComp.sampleAdditiveShares 3 (0 : R)`), every single party's held pair `partyHold x i` is
     exact `PMF.uniformOfFintype (R × R)`, independent of `s`.
2. **1-Round 3PC Replicated Multiplication (`rss3MulLocal`, `rss3MulProtocol`,
   `perfectSemiHonestPrivateLeWithSetup_rss3Mul`):**
   - Each party `i` locally computes
     `rss3MulLocal x y α i = x i * y i + x i * y (i + 1) + x (i + 1) * y i + α i` using only
     `partyHold x i`, `partyHold y i`, and `α i`.
   - **Master algebraic identity (`reconstruct_rss3MulLocal`):** whenever `α 0 + α 1 + α 2 = 0`,
     `rss3MulLocal x y α` sums to `reconstruct x * reconstruct y` over any `CommRing R`.
   - **1-round resharing protocol (`rss3MulSchedule`, `rss3MulProtocol`):** in a single synchronous
     round of three point-to-point messages (`1 → 0`, `2 → 1`, `0 → 2`), party `i` sends `z i` to
     party `i + 2`, so every party `i` outputs `partyHold z i = (z i, z (i + 1))` forming a valid
     `RSS3Share` of `reconstruct x * reconstruct y` (`output_rss3MulProtocol`).
   - **Exact 1-party semi-honest privacy (`perfectSemiHonestPrivateLeWithSetup_rss3Mul`):** over
     the trusted zero-sharing setup `rss3ZeroSetup R`, the ideal and real joint view-and-output
     distributions agree for every static coalition `I` with `I.card ≤ 1` against the simulator
     `rss3MulSetupSim R I`.

## Scope

* Motivated by the 3-party 1-private replicated secret-sharing multiplication protocol of Araki,
  Furukawa, Lindell, Nof, and Ohara (CCS 2016), presented as a standalone algebraic and exact-`PMF`
  protocol without inspected proceedings locators or `CslibFrontierResults` claims.
* `perfectSemiHonestPrivateLeWithSetup_rss3Mul` proves information-theoretic distributional
  equality in the trusted zero-sharing setup model (`rss3ZeroSetup R`): `rss3MulSetupSim` has no
  PPT efficiency certificate, and `rss3MulFunctionality` is specified on consistent replicated
  shares `fun i => ⟨partyHold x i, partyHold y i⟩` (reading only `.fst` from each party's
  `RSS3MulHold` and ignoring `.snd` on inconsistent inputs).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3Share`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.partyHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.addConst`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstructTwo`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ShareDist`: 3-party replicated secret sharing,
  reconstruction, constant addition, and uniform sharing sampler via
  `ProbComp.sampleAdditiveShares 3`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulLocalOfHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulLocal`: local cross-product multiplication
  step.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3MulPartyInput`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulSchedule`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulViewOf`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ZeroSetup`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3MulHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulFunctionality`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulSetupSim`: 1-round synchronous 3PC
  multiplication protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic` and its 1-private
  simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_add`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_smul`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_addConst`: linear and affine share
  homomorphisms.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstructTwo_partyHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eq_of_partyHold_eq_of_ne`: 2-of-3 reconstruction and
  uniqueness.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_rss3ShareDist`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eval_partyHold_rss3ShareDist`: correctness and exact
  1-privacy of `rss3ShareDist`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_rss3MulLocal`: master ring multiplication
  identity.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.evalWith_rss3MulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.output_rss3MulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.perfectSemiHonestPrivateLeWithSetup_rss3Mul`:
  deterministic execution, output correctness, and exact 1-private semi-honest security of
  `rss3MulProtocol`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.5.1.2 (Definition 7.5.1,
  pp. 696–697).
* [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure Multiparty
  Computation*][AsharovLindell2017], Section 2.1 (Definition 2.1).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.MPC

/-! ### 1. 3-party Replicated Secret Sharing (`RSS3Share`) -/

/-- A 3-party replicated secret sharing over `R`, represented by its three additive components
`(x 0, x 1, x 2) : Fin 3 → R`. Party `i : Fin 3` holds `partyHold x i = (x i, x (i + 1))`. -/
abbrev RSS3Share (R : Type*) := Fin 3 → R

/-- Reconstruct the shared secret `x 0 + x 1 + x 2` from a 3-party replicated sharing `x`. -/
@[expose] def reconstruct {R : Type*} [AddCommMonoid R] (x : RSS3Share R) : R :=
  x 0 + x 1 + x 2

/-- The pair of additive components `(x i, x (i + 1))` held by party `i : Fin 3` (with cyclic
addition `0 + 1 = 1`, `1 + 1 = 2`, `2 + 1 = 0` in `Fin 3`). -/
@[expose] def partyHold {R : Type*} (x : RSS3Share R) (i : Fin 3) : R × R :=
  (x i, x (i + 1))

theorem reconstruct_eq_sum {R : Type*} [AddCommMonoid R] (x : RSS3Share R) :
    reconstruct x = ∑ i : Fin 3, x i := by
  simp only [reconstruct, Fin.sum_univ_three, add_assoc]

@[simp] theorem reconstruct_zero {R : Type*} [AddCommMonoid R] :
    reconstruct (0 : RSS3Share R) = 0 := by
  simp [reconstruct]

@[simp] theorem reconstruct_add {R : Type*} [AddCommMonoid R] (x y : RSS3Share R) :
    reconstruct (x + y) = reconstruct x + reconstruct y := by
  simp only [reconstruct, Pi.add_apply]
  abel

@[simp] theorem reconstruct_neg {R : Type*} [AddCommGroup R] (x : RSS3Share R) :
    reconstruct (-x) = -reconstruct x := by
  simp only [reconstruct, Pi.neg_apply]
  abel

@[simp] theorem reconstruct_sub {R : Type*} [AddCommGroup R] (x y : RSS3Share R) :
    reconstruct (x - y) = reconstruct x - reconstruct y := by
  simp only [reconstruct, Pi.sub_apply]
  abel

@[simp] theorem reconstruct_smul {R : Type*} [Semiring R] (c : R) (x : RSS3Share R) :
    reconstruct (c • x) = c * reconstruct x := by
  simp only [reconstruct, Pi.smul_apply, smul_eq_mul, mul_add]

/-- Add a public constant `c : R` to a 3-party replicated sharing by updating component `0` (held by
parties `0` and `2`). -/
@[expose] def addConst {R : Type*} [AddCommMonoid R] (x : RSS3Share R) (c : R) : RSS3Share R :=
  ![x 0 + c, x 1, x 2]

@[simp] theorem reconstruct_addConst {R : Type*} [AddCommMonoid R] (x : RSS3Share R) (c : R) :
    reconstruct (addConst x c) = reconstruct x + c := by
  simp only [reconstruct, addConst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change (x 0 + c) + x 1 + x 2 = x 0 + x 1 + x 2 + c
  abel

@[simp] theorem partyHold_add {R : Type*} [AddCommMonoid R] (x y : RSS3Share R) (i : Fin 3) :
    partyHold (x + y) i = (partyHold x i + partyHold y i) := rfl

@[simp] theorem partyHold_smul {R : Type*} [Semiring R] (c : R) (x : RSS3Share R) (i : Fin 3) :
    partyHold (c • x) i = c • partyHold x i := rfl

/-- Explicit reconstruction of the shared secret from the held pairs `hi = partyHold x i` and
`hj = partyHold x j` of any two distinct parties `i ≠ j`. -/
@[expose] def reconstructTwo {R : Type*} [AddCommMonoid R]
    (i j : Fin 3) (hi hj : R × R) : R :=
  if j = i + 1 then hi.fst + hj.fst + hj.snd else hj.fst + hi.fst + hi.snd

/-- Any two distinct parties `i ≠ j` reconstruct `reconstruct x` via `reconstructTwo`. -/
theorem reconstructTwo_partyHold {R : Type*} [AddCommMonoid R] (x : RSS3Share R)
    {i j : Fin 3} (hij : i ≠ j) :
    reconstructTwo i j (partyHold x i) (partyHold x j) = reconstruct x := by
  fin_cases i <;> fin_cases j <;>
    simp_all [reconstructTwo, partyHold, reconstruct] <;> abel

/-- Any two distinct parties `i ≠ j` uniquely determine the full sharing `x`. -/
theorem eq_of_partyHold_eq_of_ne {R : Type*} {x y : RSS3Share R} {i j : Fin 3} (hij : i ≠ j)
    (hi : partyHold x i = partyHold y i) (hj : partyHold x j = partyHold y j) :
    x = y := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [partyHold]

/-- Uniform 3-party replicated sharing distribution for secret `s : R`, reusing
`ProbComp.sampleAdditiveShares 3 s`. -/
@[expose] noncomputable def rss3ShareDist {R : Type} [CommRing R] [Fintype R]
    (s : R) : ProbComp (RSS3Share R) :=
  ProbComp.sampleAdditiveShares 3 s

/-- Every sharing in the support of `rss3ShareDist s` reconstructs to `s`. -/
theorem reconstruct_rss3ShareDist {R : Type} [CommRing R] [Fintype R] (s : R)
    {x : RSS3Share R} (hx : x ∈ (ProbComp.eval (rss3ShareDist s)).support) :
    reconstruct x = s :=
  (reconstruct_eq_sum x).trans (ProbComp.sum_sampleAdditiveShares s hx)

/-- **Exact 1-privacy of `RSS3Share`:** for every secret `s : R` and every single party
`i : Fin 3`, the marginal distribution of party `i`'s held pair `partyHold x i` under
`rss3ShareDist s` is exact `PMF.uniformOfFintype (R × R)`, independent of `s`. -/
theorem eval_partyHold_rss3ShareDist {R : Type} [CommRing R] [Fintype R]
    (s : R) (i : Fin 3) :
    (ProbComp.eval (rss3ShareDist s)).map (fun x => partyHold x i) =
      PMF.uniformOfFintype (R × R) := by
  let I : Finset (Fin 3) := {i, i + 1}
  have hI : I ≠ Finset.univ := by fin_cases i <;> decide
  let e : ((k : I) → R) ≃ (R × R) :=
    { toFun := fun v =>
        (v ⟨i, Finset.mem_insert_self i _⟩,
         v ⟨i + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      invFun := fun p k => if k.val = i then p.fst else p.snd
      left_inv := fun v => by
        ext ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp
        · rcases Finset.mem_singleton.mp hk with rfl
          have hne : i + 1 ≠ i := by fin_cases i <;> decide
          simp [hne]
      right_inv := fun ⟨a, b⟩ => by
        have hne : i + 1 ≠ i := by fin_cases i <;> decide
        simp [hne] }
  have hcomp : (fun x : RSS3Share R => partyHold x i) = e ∘ I.restrict := funext fun _ => rfl
  rw [rss3ShareDist, hcomp, ← PMF.map_comp,
    ProbComp.eval_restrict_sampleAdditiveShares I hI s, PMF.uniformOfFintype_map_equiv]

/-! ### 2. 1-round 3PC Replicated Multiplication (`rss3MulLocal`, `rss3MulProtocol`) -/

/-- Local cross-product computation for party `i` from its held input pairs `(xi, yi)` and its
zero-share `αi`: `xi.fst * yi.fst + xi.fst * yi.snd + xi.snd * yi.fst + αi`. -/
@[expose] def rss3MulLocalOfHold {R : Type*} [Ring R] (xi yi : R × R) (αi : R) : R :=
  xi.fst * yi.fst + xi.fst * yi.snd + xi.snd * yi.fst + αi

/-- Local cross-product share `x i * y i + x i * y (i + 1) + x (i + 1) * y i + α i` computed
by party `i : Fin 3`. -/
@[expose] def rss3MulLocal {R : Type*} [Ring R] (x y α : Fin 3 → R) (i : Fin 3) : R :=
  rss3MulLocalOfHold (partyHold x i) (partyHold y i) (α i)

/-- **Master algebraic identity for 3-party replicated multiplication:** over any commutative ring
`R` (including composite rings such as `ZMod (2^k)`), whenever `α 0 + α 1 + α 2 = 0`, the three
local cross-product terms sum to `reconstruct x * reconstruct y`. -/
theorem reconstruct_rss3MulLocal {R : Type*} [CommRing R] {x y α : Fin 3 → R}
    (hα : α 0 + α 1 + α 2 = 0) :
    reconstruct (rss3MulLocal x y α) = reconstruct x * reconstruct y := by
  have halg :
      rss3MulLocal x y α 0 + rss3MulLocal x y α 1 + rss3MulLocal x y α 2 =
        (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2) + (α 0 + α 1 + α 2) := by
    simp only [rss3MulLocal, rss3MulLocalOfHold, partyHold]
    change (x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + α 0) +
        (x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + α 1) +
        (x 2 * y 2 + x 2 * y 0 + x 0 * y 2 + α 2) =
      (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2) + (α 0 + α 1 + α 2)
    ring
  rw [reconstruct, halg, hα, add_zero, reconstruct, reconstruct]

/-- Local input of party `i` in `rss3MulProtocol`: its held shares `xHold = partyHold x i`,
`yHold = partyHold y i`, and its zero-sharing mask `alpha = α i`. -/
structure RSS3MulPartyInput (R : Type) where
  /-- Party `i`'s replicated share pair `(x i, x (i + 1))` of the first factor. -/
  xHold : R × R
  /-- Party `i`'s replicated share pair `(y i, y (i + 1))` of the second factor. -/
  yHold : R × R
  /-- Party `i`'s zero-sharing component `α i`. -/
  alpha : R
  deriving DecidableEq

/-- 1-round synchronous 3-party resharing schedule over `noOracleSpec`: party `1` sends `z 1` to
party `0`, party `2` sends `z 2` to party `1`, and party `0` sends `z 0` to party `2`. -/
@[expose, reducible] def rss3MulSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [.message 1 0 R, .message 2 1 R, .message 0 2 R]

/-- 1-round synchronous 3-party replicated multiplication protocol over `R` in `MPC.Basic`. Each
party `s` sends its local cross-product `z s = rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha`
to party `s + 2`, and each party `i` outputs `(z i, z (i + 1))`. -/
@[expose] noncomputable def rss3MulProtocol (R : Type) [Ring R] :
    Protocol 3 noOracleSpec (rss3MulSchedule R)
      (fun _ => RSS3MulPartyInput R) (fun _ => Unit) (fun _ => R × R) where
  sampleCoins _ := pure ()
  steps :=
    .message (sender := 1) (receiver := 0)
      (fun (inp, _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
      (.message (sender := 2) (receiver := 1)
        (fun ((inp, _), _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
        (.message (sender := 0) (receiver := 2)
          (fun (((inp, _), _), _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
          (.done fun i ((((inp, _), msg0), msg1), msg2) =>
            let zi := rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha
            let zNext := match i with
              | 0 => msg0 rfl
              | 1 => msg1 rfl
              | 2 => msg2 rfl
            (zi, zNext))))

/-- Party `i`'s complete `PartyView` in `rss3MulProtocol` from its local input `inp_i` and the
message `zNext` received from party `i + 1`. -/
@[expose] def rss3MulViewOf {R : Type} (i : Fin 3) (inp_i : RSS3MulPartyInput R) (zNext : R) :
    PartyView (fun _ => RSS3MulPartyInput R) (fun _ => Unit) (rss3MulSchedule R) i where
  input := inp_i
  coins := ()
  received := (fun _ => zNext, (fun _ => zNext, (fun _ => zNext, ())))

/-- Evaluating `rss3MulProtocol R` in `noOracleWorld` deterministically delivers `z (i + 1)` to
each party `i` and produces outputs `(z i, z (i + 1))`. -/
theorem evalWith_rss3MulProtocol (R : Type) [Ring R]
    (inp : Fin 3 → RSS3MulPartyInput R) :
    (rss3MulProtocol R).evalWith noOracleWorld inp =
      let z : Fin 3 → R := fun j =>
        rss3MulLocalOfHold (inp j).xHold (inp j).yHold (inp j).alpha
      PMF.pure
        (fun i => rss3MulViewOf i (inp i) (z (i + 1)),
         fun i => partyHold z i) := by
  rw [Protocol.evalWith_eq]
  simp only [rss3MulProtocol, ProbComp.eval_pi_pure, PMF.pure_bind,
    Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, Protocol.outputOfView,
    Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · refine PartyView.ext rfl rfl ?_
    fin_cases i <;>
      (refine Prod.ext (Round.received_message_ext fun h => ?_)
        (Prod.ext (Round.received_message_ext fun h => ?_)
          (Prod.ext (Round.received_message_ext fun h => ?_) rfl)) <;>
        first | exact absurd h (by decide) | rfl)
  · fin_cases i <;> rfl

/-- **Output correctness of `rss3MulProtocol`:** on replicated shares `x, y : RSS3Share R` and any
zero-sum mask `α` (`α 0 + α 1 + α 2 = 0`), the unique supported execution outputs `partyHold z i`
for every party `i`, where `z = rss3MulLocal x y α` satisfies
`reconstruct z = reconstruct x * reconstruct y`. -/
theorem output_rss3MulProtocol {R : Type} [CommRing R] {x y α : Fin 3 → R}
    (hα : α 0 + α 1 + α 2 = 0)
    {res : ((i : Fin 3) → PartyView (fun _ => RSS3MulPartyInput R) (fun _ => Unit)
      (rss3MulSchedule R) i) × (Fin 3 → R × R)}
    (hres : res ∈ ((rss3MulProtocol R).evalWith noOracleWorld
      (fun i => ⟨partyHold x i, partyHold y i, α i⟩)).support) :
    res.snd = (fun i => partyHold (rss3MulLocal x y α) i) ∧
      reconstruct (rss3MulLocal x y α) = reconstruct x * reconstruct y := by
  rw [evalWith_rss3MulProtocol, PMF.mem_support_pure_iff] at hres
  subst hres
  exact ⟨rfl, reconstruct_rss3MulLocal hα⟩

/-! ### 3. Exact 1-corrupt-party semi-honest privacy and simulation -/

/-- Trusted zero-sharing setup for `rss3MulProtocol`: given input sharings `(x, y)`, samples a
correlated zero-sharing `α ← ProbComp.sampleAdditiveShares 3 (0 : R)` and deals
`⟨partyHold x i, partyHold y i, α i⟩` to each party `i`. -/
@[expose] noncomputable def rss3ZeroSetup (R : Type) [CommRing R] [Fintype R]
    (xy : RSS3Share R × RSS3Share R) : ProbComp (Fin 3 → RSS3MulPartyInput R) := do
  let α ← ProbComp.sampleAdditiveShares 3 (0 : R)
  return fun i => ⟨partyHold xy.fst i, partyHold xy.snd i, α i⟩

/-- A single party's functionality input for 3-party replicated multiplication: strictly that
party's own held share pairs `(x i, x (i + 1))` and `(y i, y (i + 1))`, excluding the third
component held only by the other two parties. -/
structure RSS3MulHold (R : Type) where
  /-- Party `i`'s held share pair `(x i, x (i + 1))`. -/
  xHold : R × R
  /-- Party `i`'s held share pair `(y i, y (i + 1))`. -/
  yHold : R × R

/-- Ideal 3-party replicated multiplication functionality: each party `i` submits its own held
pairs `xy i : RSS3MulHold R`, the functionality reconstructs `xVal = ∑ i, (xy i).xHold.fst` and
`yVal = ∑ i, (xy i).yHold.fst`, samples a fresh uniform replicated sharing
`z ← rss3ShareDist (xVal * yVal)`, and outputs `partyHold z i` to each party `i`. (Specified on
consistent replicated inputs `fun i => ⟨partyHold x i, partyHold y i⟩`, ignoring `.snd` on
inconsistent inputs.) -/
@[expose] noncomputable def rss3MulFunctionality (R : Type) [CommRing R] [Fintype R] :
    Functionality 3 (fun _ => RSS3MulHold R) (fun _ => R × R) :=
  fun xy => do
    let xVal := reconstruct (fun i => (xy i).xHold.fst)
    let yVal := reconstruct (fun i => (xy i).yHold.fst)
    let z ← rss3ShareDist (xVal * yVal)
    return fun i => partyHold z i

/-- 1-corrupt-party setup simulator for `rss3MulProtocol` (`I.card ≤ 1`): given only each corrupted
party `i`'s own held share pairs `xyI i : RSS3MulHold R` and its ideal output `(z i, z (i + 1))`,
deterministically recovers party `i`'s simulated zero-share
`α_sim = z i - rss3MulLocalOfHold (xyI i).xHold (xyI i).yHold 0` and constructs party `i`'s
`PartyView` (exact information-theoretic `SetupSimulator`, with no PPT certificate). -/
@[expose] def rss3MulSetupSim (R : Type) [CommRing R] (I : Finset (Fin 3)) :
    SetupSimulator (rss3MulSchedule R)
      (fun _ => RSS3MulHold R)
      (fun _ => RSS3MulPartyInput R)
      (fun _ => Unit)
      (fun _ => R × R) I :=
  fun xyI outI =>
    pure fun i =>
      let h := xyI i
      let αSim := (outI i).fst - rss3MulLocalOfHold h.xHold h.yHold 0
      rss3MulViewOf i.val ⟨h.xHold, h.yHold, αSim⟩ (outI i).snd

/-- **Exact 1-private semi-honest security of `rss3MulProtocol` (`I.card ≤ 1`):** for every static
coalition `I : Finset (Fin 3)` of size at most `1` and every consistent pair of replicated input
sharings `(x, y)` (`fun i => ⟨partyHold x i, partyHold y i⟩ : Fin 3 → RSS3MulHold R`;
`rss3MulFunctionality` ignores `.snd` on inconsistent inputs), the ideal joint view-and-output
distribution under `rss3MulFunctionality R` and `rss3MulSetupSim R I` (with no PPT certificate)
is identical to the real joint view-and-output distribution of `rss3MulProtocol R` with zero-sharing
setup `rss3ZeroSetup R`. -/
theorem perfectSemiHonestPrivateLeWithSetup_rss3Mul (R : Type) [CommRing R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x y : RSS3Share R) :
    ProbComp.eval
        (idealJoint (rss3MulFunctionality R) I (rss3MulSetupSim R I)
          (fun i => ⟨partyHold x i, partyHold y i⟩)) =
      (ProbComp.eval (rss3ZeroSetup R (x, y))).bind
        ((rss3MulProtocol R).realJoint noOracleWorld I) := by
  have hne : I ≠ Finset.univ := fun h => by
    have hle : (Finset.univ : Finset (Fin 3)).card ≤ 1 := h ▸ hI
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hne)
  let E : Finset (Fin 3) := Finset.univ.erase j₀
  let c (k : Fin 3) : R := rss3MulLocalOfHold (partyHold x k) (partyHold y k) 0
  simp only [pmf_norm, idealJoint, rss3MulFunctionality, rss3MulSetupSim, rss3ShareDist,
    rss3ZeroSetup, Protocol.realJoint, evalWith_rss3MulProtocol, bind_pure_comp,
    Prod.map_apply, Finset.restrict,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀]
  conv_lhs =>
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.addLeft fun k : E => c k.val), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun αE => ?_)
  dsimp only [Function.comp_def, Equiv.coe_addLeft]
  refine congrArg PMF.pure ?_
  let α := ProbComp.completeSharesErase j₀ (0 : R) αE
  let z := rss3MulLocal x y α
  have hα : α 0 + α 1 + α 2 = 0 :=
    (reconstruct_eq_sum α).trans (ProbComp.sum_completeSharesErase j₀ 0 αE)
  have hz_sum : ∑ i : Fin 3, z i = reconstruct x * reconstruct y :=
    (reconstruct_eq_sum z).symm.trans (reconstruct_rss3MulLocal hα)
  have hzE : E.restrict z = (fun k : E => c k.val) + αE := by
    ext ⟨k, hk⟩
    have hαk : α k = αE ⟨k, hk⟩ := by
      simp [α, ProbComp.completeSharesErase, (Finset.mem_erase.mp hk).left]
    change rss3MulLocal x y α k = c k + αE ⟨k, hk⟩
    simp only [rss3MulLocal, c, rss3MulLocalOfHold, hαk]
    ring
  have hz_eq :
      ProbComp.completeSharesErase j₀ (reconstruct x * reconstruct y)
        ((fun k : E => c k.val) + αE) = z := by
    rw [← hzE]
    exact ProbComp.completeSharesErase_restrict_erase j₀ hz_sum
  have htx : (fun i => (partyHold x i).fst) = x := rfl
  have hty : (fun i => (partyHold y i).fst) = y := rfl
  rw [htx, hty, hz_eq]
  refine Prod.ext (funext fun i => ?_) rfl
  have hz_sub : z i.val - c i.val = α i.val := by
    simp only [z, rss3MulLocal, c, rss3MulLocalOfHold]
    ring
  change rss3MulViewOf i.val ⟨partyHold x i.val, partyHold y i.val, z i.val - c i.val⟩
      (z (i.val + 1)) =
    rss3MulViewOf i.val ⟨partyHold x i.val, partyHold y i.val, α i.val⟩ (z (i.val + 1))
  rw [hz_sub]

end Cslib.Crypto.Protocols.MPC.Replicated3PC
