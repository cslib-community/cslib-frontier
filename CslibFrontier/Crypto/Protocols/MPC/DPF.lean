/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bind

/-!
# Function Secret Sharing and Distributed Point Functions

This module formalizes two-party additive function secret sharing for point functions
([ChorGoldreichKushilevitzSudan1998]; Boyle, Gilboa, and Ishai, EUROCRYPT 2015 / CCS 2016):

1. **Point functions and two-party additive DPF interface (`pointFn`, `TwoPartyDPF`):**
   `pointFn α β x` evaluates to `β` at `x = α` and `0` elsewhere over an additive commutative
   group. `TwoPartyDPF` packages key-pair generation `gen` and party evaluation `eval`, together
   with correctness (`TwoPartyDPF.Correct`), full-domain evaluation (`TwoPartyDPF.evalAll`),
   weighted linear combinations (`TwoPartyDPF.evalLinear`) for multi-point queries, and 2-server
   Private Information Retrieval (`TwoPartyDPF.pirQuery`, `TwoPartyDPF.pirAnswer`,
   `TwoPartyDPF.pirReconstruct`, [ChorGoldreichKushilevitzSudan1998]).
2. **Information-theoretic full-domain DPF (`tableDPF`):**
   Samples a uniform function table `k₀ : X → G` and sets `k₁ x := pointFn α β x - k₀ x`. We
   prove exact correctness (`tableDPF_correct`), exact marginal uniformity of each key
   (`tableDPF_fst_eval`, `tableDPF_snd_eval`, hence zero distinguishing advantage for both DPF and
   2-server PIR single-server queries).
3. **Boyle–Gilboa–Ishai GGM-tree DPF (`treeDPF`):**
   Given a length-doubling PRG `prg : Generator (BitString κ) ((BitString κ × Bool) ×
   (BitString κ × Bool))` and an output conversion map `convert : BitString κ → Out`, keys consist
   of an initial root seed, `n` level correction words `(seedCW, ctrlL, ctrlR)` (`DPFCW`), and a
   final output correction word `cwOut : Out`.
   - `treeDPF_invariant`: proves the exact per-level tree invariant that along the prefix `α[0..k)`
     the parties hold opposite control bits (`xor st₀.ctrl st₁.ctrl = true`), whereas at any
     divergence before `k` they hold identical states `(st₀ = st₁)`.
   - `treeDPF_correct_of_seeds`, `treeDPF_correct`: exact additive reconstruction
     `eval false k₀ x + eval true k₁ x = pointFn α β x` for all `x`, `α`, `β`, and all initial
     seed pairs `(s₀, s₁)`.
   - `treeDPF_privacy_le`: concrete `n`-hop hybrid PRG reduction (`treeDPFReduction`) bounding the
     distinguishing advantage between party `b`'s real key distribution (`treeDPFKeyProg`) and
     an input-independent simulator key (`treeDPFSimKey` with uniform seed, uniform correction
     words, and uniform `cwOut`) by `n * prg.advantage (treeDPFReduction ...)` whenever `convert`
     maps uniform `BitString κ` to uniform `Out`.

## Scope

All constructions and security proofs in this module are finite-type, non-asymptotic statements at
fixed parameters `(κ, n, prg, D)`: `tableDPF` achieves exact information-theoretic privacy, and
`treeDPF_privacy_le` bounds arbitrary `PMF`-kernel distinguishers `D` by an explicit hybrid
reduction adversary `treeDPFReduction` without certifying polynomial running time or asymptotic PPT
indistinguishability.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.pointFn`, `Cslib.Crypto.Protocols.MPC.TwoPartyDPF`
* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.Correct`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.evalAll`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.evalLinear`
* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.pirQuery`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.pirAnswer`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.pirReconstruct`
* `Cslib.Crypto.Protocols.MPC.tableDPF`
* `Cslib.Crypto.Protocols.MPC.DPFCW`, `Cslib.Crypto.Protocols.MPC.DPFNode`,
  `Cslib.Crypto.Protocols.MPC.DPFTreeKey`, `Cslib.Crypto.Protocols.MPC.treeDPFGenOfSeeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF`, `Cslib.Crypto.Protocols.MPC.treeDPFKeyProg`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSimKey`, `Cslib.Crypto.Protocols.MPC.treeDPFReduction`

## Main results

* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.evalLinear_add_eq`
* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.pirReconstruct_pirAnswer_eq`
* `Cslib.Crypto.Protocols.MPC.tableDPF_correct`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_fst_eval`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_snd_eval`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_pir_private`
* `Cslib.Crypto.Protocols.MPC.treeDPF_invariant`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct_of_seeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_privacy_le`

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], Journal of the ACM 45(6), 1998.
* E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015, and
  *Function Secret Sharing: Improvements and Extensions*, ACM CCS 2016.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Probability
open scoped NNReal

section PointFunctions

/-- Point function equal to `β` at `α` and `0` everywhere else. -/
@[expose] def pointFn {X G : Type} [DecidableEq X] [Zero G] (α : X) (β : G) (x : X) : G :=
  if x = α then β else 0

@[simp]
theorem pointFn_self {X G : Type} [DecidableEq X] [Zero G] (α : X) (β : G) :
    pointFn α β α = β := by
  simp [pointFn]

@[simp]
theorem pointFn_of_ne {X G : Type} [DecidableEq X] [Zero G] {α x : X} (β : G) (h : x ≠ α) :
    pointFn α β x = 0 := by
  simp [pointFn, h]

theorem pointFn_add {X G : Type} [DecidableEq X] [AddZeroClass G] (α : X) (β₁ β₂ : G) (x : X) :
    pointFn α (β₁ + β₂) x = pointFn α β₁ x + pointFn α β₂ x := by
  by_cases h : x = α <;> simp [pointFn, h]

theorem pointFn_smul {X R G : Type} [DecidableEq X] [Monoid R] [AddMonoid G]
    [DistribMulAction R G] (c : R) (α : X) (β : G) (x : X) :
    pointFn α (c • β) x = c • pointFn α β x := by
  by_cases h : x = α <;> simp [pointFn, h]

end PointFunctions

section TwoPartyDPF

/-- A two-party additive distributed point function (DPF) for point functions `X → G` with keys in
`Key`. Party `false` (`0`) and party `true` (`1`) hold correlated key shares `(k₀, k₁)`. -/
structure TwoPartyDPF (X G Key : Type) [DecidableEq X] [AddCommGroup G] where
  /-- Key-pair generation sampling correlated key shares `(k₀, k₁)` for `pointFn α β`. -/
  gen : X → G → ProbComp (Key × Key)
  /-- Local single-point evaluation of key `k` by party `b`. -/
  eval : Bool → Key → X → G

namespace TwoPartyDPF

variable {X G Key : Type} [DecidableEq X] [AddCommGroup G]

/-- Additive correctness: for every `(k₀, k₁)` in the support of `gen α β` and every domain point
`x`, the two parties' shares sum to `pointFn α β x`. -/
@[expose] def Correct (dpf : TwoPartyDPF X G Key) : Prop :=
  ∀ α β x k₀ k₁, (k₀, k₁) ∈ (ProbComp.eval (dpf.gen α β)).support →
    dpf.eval false k₀ x + dpf.eval true k₁ x = pointFn α β x

/-- Full-domain evaluation returning party `b`'s vector of shares across `X`. -/
@[expose] def evalAll (dpf : TwoPartyDPF X G Key) (b : Bool) (k : Key) : X → G :=
  fun x => dpf.eval b k x

theorem evalAll_add_eq {dpf : TwoPartyDPF X G Key} (hcorr : dpf.Correct)
    {α : X} {β : G} {k₀ k₁ : Key} (hk : (k₀, k₁) ∈ (ProbComp.eval (dpf.gen α β)).support) :
    dpf.evalAll false k₀ + dpf.evalAll true k₁ = pointFn α β := by
  funext x
  exact hcorr α β x k₀ k₁ hk

/-- Weighted linear combination of `m` DPF evaluations by party `b`, implementing multi-point
linear FSS evaluation via the additive homomorphism of shares. -/
@[expose] def evalLinear {R : Type} [CommRing R] [Module R G] {m : ℕ}
    (dpf : TwoPartyDPF X G Key) (b : Bool) (k : Fin m → Key) (c : Fin m → R) (x : X) : G :=
  ∑ j : Fin m, c j • dpf.eval b (k j) x

theorem evalLinear_add_eq {R : Type} [CommRing R] [Module R G] {m : ℕ}
    {dpf : TwoPartyDPF X G Key} (hcorr : dpf.Correct)
    {α : Fin m → X} {β : Fin m → G} {k₀ k₁ : Fin m → Key} (c : Fin m → R) (x : X)
    (hk : ∀ j : Fin m, (k₀ j, k₁ j) ∈ (ProbComp.eval (dpf.gen (α j) (β j))).support) :
    dpf.evalLinear false k₀ c x + dpf.evalLinear true k₁ c x =
      ∑ j : Fin m, c j • pointFn (α j) (β j) x := by
  simp only [evalLinear, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcorr (α j) (β j) x (k₀ j) (k₁ j) (hk j)]

section TwoServerPIR

variable {R M : Type} [Fintype X] [CommRing R] [AddCommGroup M] [Module R M]

/-- Two-server PIR query for index `α : X` using a unit-ring-valued DPF
([ChorGoldreichKushilevitzSudan1998]). -/
@[expose] noncomputable def pirQuery (dpf : TwoPartyDPF X R Key) (α : X) :
    ProbComp (Key × Key) :=
  dpf.gen α (1 : R)

/-- Server `b`'s linear inner-product answer over database `db : X → M` for key share `k`. -/
@[expose] def pirAnswer (dpf : TwoPartyDPF X R Key) (db : X → M) (b : Bool) (k : Key) : M :=
  ∑ x : X, dpf.eval b k x • db x

/-- Client reconstruction adding both servers' answers. -/
@[expose] def pirReconstruct (a₀ a₁ : M) : M :=
  a₀ + a₁

theorem pirReconstruct_pirAnswer_eq {dpf : TwoPartyDPF X R Key} (hcorr : dpf.Correct)
    (db : X → M) {α : X} {k₀ k₁ : Key}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dpf.pirQuery α)).support) :
    pirReconstruct (dpf.pirAnswer db false k₀) (dpf.pirAnswer db true k₁) = db α := by
  have hpoint (x : X) : (dpf.eval false k₀ x + dpf.eval true k₁ x) • db x =
      pointFn α (1 : R) x • db x := by
    rw [hcorr α 1 x k₀ k₁ hk]
  simp only [pirReconstruct, pirAnswer, ← Finset.sum_add_distrib, ← add_smul, hpoint]
  rw [Finset.sum_eq_single α]
  · simp [pointFn]
  · intro x _ hx
    simp [pointFn, hx]
  · intro hmem
    exact absurd (Finset.mem_univ α) hmem

/-- Multi-key linear PIR query evaluated by server `b` against database `db : X → M`. -/
@[expose] def pirLinearAnswer {m : ℕ} (dpf : TwoPartyDPF X R Key) (db : X → M) (b : Bool)
    (k : Fin m → Key) (c : Fin m → R) : M :=
  ∑ x : X, dpf.evalLinear b k c x • db x

theorem pirReconstruct_pirLinearAnswer_eq {m : ℕ} {dpf : TwoPartyDPF X R Key}
    (hcorr : dpf.Correct) (db : X → M) {α : Fin m → X} {β : Fin m → R}
    {k₀ k₁ : Fin m → Key} (c : Fin m → R)
    (hk : ∀ j : Fin m, (k₀ j, k₁ j) ∈ (ProbComp.eval (dpf.gen (α j) (β j))).support) :
    pirReconstruct (dpf.pirLinearAnswer db false k₀ c) (dpf.pirLinearAnswer db true k₁ c) =
      ∑ j : Fin m, (c j * β j) • db (α j) := by
  simp only [pirReconstruct, pirLinearAnswer, ← Finset.sum_add_distrib, ← add_smul]
  have hlin (x : X) : (dpf.evalLinear false k₀ c x + dpf.evalLinear true k₁ c x) • db x =
      ∑ j : Fin m, (c j * pointFn (α j) (β j) x) • db x := by
    rw [dpf.evalLinear_add_eq hcorr c x hk, Finset.sum_smul]
    rfl
  simp_rw [hlin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (α j)]
  · simp [pointFn]
  · intro x _ hx
    simp [pointFn, hx]
  · intro hmem
    exact absurd (Finset.mem_univ (α j)) hmem

end TwoServerPIR

end TwoPartyDPF

end TwoPartyDPF

section TableDPF

/-- Information-theoretic full-domain DPF: samples `k₀ ← uniform (X → G)` and sets
`k₁ := fun x => pointFn α β x - k₀ x`. -/
@[expose] noncomputable def tableDPF (X G : Type) [Fintype X] [DecidableEq X]
    [AddCommGroup G] [Fintype G] [Nonempty G] : TwoPartyDPF X G (X → G) where
  gen α β := do
    let k₀ ← ProbComp.uniform (X → G)
    pure (k₀, fun x => pointFn α β x - k₀ x)
  eval _ k x := k x

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [Nonempty G]

theorem tableDPF_correct : (tableDPF X G).Correct := by
  intro α β x k₀ k₁ hk
  simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hk
  obtain ⟨r, _, hr₀, hr₁⟩ := hk
  subst hr₀
  subst hr₁
  exact add_sub_cancel (k₀ x) (pointFn α β x)

private def subPointFnEquiv (α : X) (β : G) : (X → G) ≃ (X → G) where
  toFun k x := pointFn α β x - k x
  invFun k x := pointFn α β x - k x
  left_inv k := funext fun x => sub_sub_cancel (pointFn α β x) (k x)
  right_inv k := funext fun x => sub_sub_cancel (pointFn α β x) (k x)

private theorem tableDPF_key_eval (b : Bool) (α : X) (β : G) :
    ProbComp.eval ((tableDPF X G).gen α β >>= fun p => pure (if b then p.2 else p.1)) =
      PMF.uniformOfFintype (X → G) := by
  cases b
  · simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte, PMF.bind_pure]
  · simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc, pure_bind, ↓reduceIte]
    change (PMF.uniformOfFintype (X → G)).map (subPointFnEquiv α β) =
      PMF.uniformOfFintype (X → G)
    exact PMF.uniformOfFintype_map_equiv (subPointFnEquiv α β)

/-- Exact perfect privacy for party `0`: `k₀` is uniformly distributed on `X → G`, completely
independent of `(α, β)`. -/
theorem tableDPF_fst_eval (α : X) (β : G) :
    ProbComp.eval ((tableDPF X G).gen α β >>= fun p => pure p.1) =
      PMF.uniformOfFintype (X → G) :=
  tableDPF_key_eval false α β

/-- Exact perfect privacy for party `1`: `k₁` is uniformly distributed on `X → G`, completely
independent of `(α, β)`. -/
theorem tableDPF_snd_eval (α : X) (β : G) :
    ProbComp.eval ((tableDPF X G).gen α β >>= fun p => pure p.2) =
      PMF.uniformOfFintype (X → G) :=
  tableDPF_key_eval true α β

/-- Every distinguisher has zero advantage between party `b`'s key from `tableDPF` and an
input-independent uniform table on `X → G`. -/
theorem tableDPF_distAdvantage_eq_zero (b : Bool) (α : X) (β : G)
    (D : (X → G) → Experiment) :
    distAdvantage ((tableDPF X G).gen α β >>= fun p => pure (if b then p.2 else p.1))
      (ProbComp.uniform (X → G)) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (by rw [tableDPF_key_eval, ProbComp.eval_uniform]) D

/-- Exact single-server privacy for 2-server PIR built on `tableDPF`: each server's query key is
uniformly distributed on `X → R`, independent of the retrieved index `α`. -/
theorem tableDPF_pir_private {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    (b : Bool) (α : X) (D : (X → R) → Experiment) :
    distAdvantage ((tableDPF X R).pirQuery α >>= fun p => pure (if b then p.2 else p.1))
      (ProbComp.uniform (X → R)) D = 0 :=
  tableDPF_distAdvantage_eq_zero b α 1 D

end TableDPF

section TreeDPF

/-- One per-level correction word `(seedCW, ctrlL, ctrlR)` in BGI's GGM-tree DPF. -/
@[ext]
structure DPFCW (κ : ℕ) where
  /-- Seed correction mask applied on the off-path child branch. -/
  seedCW : BitString κ
  /-- Control-bit correction mask for the left child (`dir = false`). -/
  ctrlL : Bool
  /-- Control-bit correction mask for the right child (`dir = true`). -/
  ctrlR : Bool
  deriving DecidableEq

/-- Equivalence between `DPFCW κ` and its product of fields. -/
@[expose] def dpfCWEquivProd (κ : ℕ) : DPFCW κ ≃ BitString κ × Bool × Bool where
  toFun cw := (cw.seedCW, cw.ctrlL, cw.ctrlR)
  invFun | (seedCW, ctrlL, ctrlR) => { seedCW, ctrlL, ctrlR }
  left_inv _ := rfl
  right_inv _ := rfl

instance (κ : ℕ) : Fintype (DPFCW κ) :=
  Fintype.ofEquiv _ (dpfCWEquivProd κ).symm

instance (κ : ℕ) : Nonempty (DPFCW κ) :=
  ⟨{ seedCW := 0, ctrlL := false, ctrlR := false }⟩

/-- Current node state `(seed, ctrl)` along a GGM-tree evaluation path. -/
@[ext]
structure DPFNode (κ : ℕ) where
  /-- Current PRG seed of length `κ`. -/
  seed : BitString κ
  /-- Current control bit. -/
  ctrl : Bool
  deriving DecidableEq

/-- A party's key for BGI's depth-`n` GGM-tree DPF over output group `Out`. -/
@[ext]
structure DPFTreeKey (κ n : ℕ) (Out : Type) where
  /-- Root seed for this party. -/
  initSeed : BitString κ
  /-- Per-level correction words, one for each level `0, …, n - 1`. -/
  cws : Fin n → DPFCW κ
  /-- Final output group conversion correction word. -/
  cwOut : Out
  deriving DecidableEq

/-- Equivalence between `DPFTreeKey κ n Out` and its product of fields. -/
@[expose] def dpfTreeKeyEquivProd (κ n : ℕ) (Out : Type) :
    DPFTreeKey κ n Out ≃ BitString κ × (Fin n → DPFCW κ) × Out where
  toFun k := (k.initSeed, k.cws, k.cwOut)
  invFun | (initSeed, cws, cwOut) => { initSeed, cws, cwOut }
  left_inv _ := rfl
  right_inv _ := rfl

instance (κ n : ℕ) (Out : Type) [Fintype Out] : Fintype (DPFTreeKey κ n Out) :=
  Fintype.ofEquiv _ (dpfTreeKeyEquivProd κ n Out).symm

instance (κ n : ℕ) (Out : Type) [Nonempty Out] : Nonempty (DPFTreeKey κ n Out) :=
  ⟨{ initSeed := 0, cws := fun _ => Classical.arbitrary _, cwOut := Classical.arbitrary _ }⟩

/-- Expand a node state using a PRG output pair and apply correction word `cw` along branch
`dir` (`false` = left, `true` = right). -/
@[expose] def dpfStepOut {κ : ℕ} (out : (BitString κ × Bool) × (BitString κ × Bool))
    (ctrl : Bool) (cw : DPFCW κ) (dir : Bool) : DPFNode κ :=
  match out with
  | ((sL, tL), (sR, tR)) =>
    if dir then
      { seed := if ctrl then sR + cw.seedCW else sR
        ctrl := xor tR (ctrl && cw.ctrlR) }
    else
      { seed := if ctrl then sL + cw.seedCW else sL
        ctrl := xor tL (ctrl && cw.ctrlL) }

/-- Advance one level along `dir` from node `st` using length-doubling generator `prg` and
correction word `cw`. -/
@[expose] def dpfStep {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (st : DPFNode κ) (cw : DPFCW κ) (dir : Bool) : DPFNode κ :=
  dpfStepOut (prg st.seed) st.ctrl cw dir

/-- Evaluate `k` levels of a GGM-tree DPF key along `x : Fin n → Bool` starting from node `st`. -/
@[expose] def dpfEvalPrefix {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))) :
    {n : ℕ} → DPFNode κ → (Fin n → DPFCW κ) → (Fin n → Bool) → ℕ → DPFNode κ
  | _, st, _, _, 0 => st
  | 0, st, _, _, _ + 1 => st
  | _ + 1, st, cws, x, k + 1 =>
    dpfEvalPrefix prg (dpfStep prg st (cws 0) (x 0)) (Fin.tail cws) (Fin.tail x) k

/-- Full `n`-level GGM-tree traversal to the leaf state for `x : Fin n → Bool`. -/
@[expose] def dpfEvalState {κ n : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (st : DPFNode κ) (cws : Fin n → DPFCW κ) (x : Fin n → Bool) : DPFNode κ :=
  dpfEvalPrefix prg st cws x n

/-- Convert a leaf state `(seed, ctrl)` and final correction word `cwOut` into party `b`'s
additive share in `Out`. -/
@[expose] def dpfLeafShare {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (b : Bool) (st : DPFNode κ) (cwOut : Out) : Out :=
  let raw := convert st.seed + if st.ctrl then cwOut else 0
  if b then -raw else raw

/-- Compute a level correction word from party `b`'s seed `sB` and the other party's PRG output
pair `outOther` so that branch `keep` keeps opposite control bits and `!keep` cancels. -/
@[expose] def dpfCWFromOut {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (outOther : (BitString κ × Bool) × (BitString κ × Bool))
    (keep : Bool) : DPFCW κ :=
  match prg sB, outOther with
  | ((sBL, tBL), (sBR, tBR)), ((uL, vL), (uR, vR)) =>
    if keep then
      { seedCW := sBL + uL
        ctrlL := xor tBL vL
        ctrlR := xor (xor tBR vR) true }
    else
      { seedCW := sBR + uR
        ctrlL := xor (xor tBL vL) true
        ctrlR := xor tBR vR }

/-- Correction word at a level for seeds `(s₀, s₁)` and target path bit `keep`. -/
@[expose] def dpfGenCW {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) : DPFCW κ :=
  dpfCWFromOut prg s₀ (prg s₁) keep

/-- Final group-conversion correction word given leaf nodes `(st₀, st₁)` and payload `β`. -/
@[expose] def dpfCWOut {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (st₀ st₁ : DPFNode κ) (β : Out) : Out :=
  let diff := β - convert st₀.seed + convert st₁.seed
  if st₁.ctrl then -diff else diff

/-- Deterministic level-by-level generation of correction words and `cwOut` starting from
two root/internal node states `(st₀, st₁)`. -/
@[expose] def dpfGenTail {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → DPFNode κ → DPFNode κ → (Fin n → Bool) → Out → (Fin n → DPFCW κ) × Out
  | 0, st₀, st₁, _, β => (Fin.elim0, dpfCWOut convert st₀ st₁ β)
  | _ + 1, st₀, st₁, α, β =>
    let cw := dpfGenCW prg st₀.seed st₁.seed (α 0)
    let st₀' := dpfStep prg st₀ cw (α 0)
    let st₁' := dpfStep prg st₁ cw (α 0)
    let (cws, cwOut) := dpfGenTail prg convert st₀' st₁' (Fin.tail α) β
    (Fin.cons cw cws, cwOut)

/-- Deterministic key-pair generation for BGI's GGM-tree DPF from explicit root seeds
`(s₀, s₁)`. -/
@[expose] def treeDPFGenOfSeeds {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : Out) :
    DPFTreeKey κ n Out × DPFTreeKey κ n Out :=
  let (cws, cwOut) := dpfGenTail prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ α β
  ({ initSeed := s₀, cws, cwOut }, { initSeed := s₁, cws, cwOut })

/-- Boyle–Gilboa–Ishai GGM-tree two-party DPF over depth `n`, seed length `κ`, PRG `prg`, and
output conversion `convert : BitString κ → Out`. -/
@[expose] noncomputable def treeDPF {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) : TwoPartyDPF (Fin n → Bool) Out (DPFTreeKey κ n Out) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString κ)
    let s₁ ← ProbComp.uniform (BitString κ)
    pure (treeDPFGenOfSeeds prg convert s₀ s₁ α β)
  eval b k x :=
    let st := dpfEvalState prg ⟨k.initSeed, b⟩ k.cws x
    dpfLeafShare convert b st k.cwOut

section TreeCorrectness

private theorem dpfStep_offPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true)
    {keep dir : Bool} (hne : dir ≠ keep) :
    dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) dir =
      dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) dir := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  simp only at hctrl
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  cases h₀ : prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases h₁ : prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> cases dir <;> try exact absurd rfl hne
  · cases t₀ <;> cases t₁ <;>
      first
      | exact absurd hctrl (by decide)
      | (simp only [↓reduceIte, Bool.false_eq_true, DPFNode.mk.injEq]
         exact ⟨by
           first
           | rw [← add_assoc, BitString.add_self, zero_add]
           | rw [add_comm s₀R s₁R, ← add_assoc, BitString.add_self, zero_add],
           by cases t₀R <;> cases t₁R <;> decide⟩)
  · cases t₀ <;> cases t₁ <;>
      first
      | exact absurd hctrl (by decide)
      | (simp only [↓reduceIte, Bool.false_eq_true, DPFNode.mk.injEq]
         exact ⟨by
           first
           | rw [← add_assoc, BitString.add_self, zero_add]
           | rw [add_comm s₀L s₁L, ← add_assoc, BitString.add_self, zero_add],
           by cases t₀L <;> cases t₁L <;> decide⟩)

private theorem dpfStep_onPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true) (keep : Bool) :
    xor (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl
      (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl = true := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  simp only at hctrl
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  cases h₀ : prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases h₁ : prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> cases t₀ <;> cases t₁ <;> cases t₀L <;> cases t₁L <;> cases t₀R <;>
    cases t₁R <;> simp_all

private theorem dpfEvalPrefix_invariant {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out) (k : ℕ),
        let (cws, _) := dpfGenTail prg convert st₀ st₁ α β
        let lf₀ := dpfEvalPrefix prg st₀ cws x k
        let lf₁ := dpfEvalPrefix prg st₁ cws x k
        (∀ i : Fin n, i.val < k → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true := by
  intro n
  induction n with
  | zero =>
    intro st₀ st₁ hctrl _ _ _ k _
    cases k <;> exact hctrl
  | succ m ih =>
    intro st₀ st₁ hctrl α x β k hagree
    cases k with
    | zero => exact hctrl
    | succ k' =>
      have hx0 : x 0 = α 0 := hagree 0 (Nat.zero_lt_succ k')
      dsimp only [dpfGenTail, dpfEvalPrefix]
      rw [Fin.cons_zero, Fin.tail_cons, hx0]
      exact ih
        (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep_onPath prg hctrl (α 0))
        (Fin.tail α) (Fin.tail x) β k'
        (fun j hj => hagree j.succ (Nat.succ_lt_succ hj))

private theorem dpfEvalPrefix_offPath {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out) (k : ℕ),
        (∃ i : Fin n, i.val < k ∧ x i ≠ α i) →
        let (cws, _) := dpfGenTail prg convert st₀ st₁ α β
        dpfEvalPrefix prg st₀ cws x k = dpfEvalPrefix prg st₁ cws x k := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    intro st₀ st₁ hctrl α x β k ⟨i, hik, hne⟩
    cases k with
    | zero => exact absurd hik (Nat.not_lt_zero _)
    | succ k' =>
      dsimp only [dpfGenTail, dpfEvalPrefix]
      rw [Fin.cons_zero, Fin.tail_cons]
      by_cases hx0 : x 0 = α 0
      · rw [hx0]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd hx0 hne
        · exact ih
            (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
            (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
            (dpfStep_onPath prg hctrl (α 0))
            (Fin.tail α) (Fin.tail x) β k' ⟨j, Nat.lt_of_succ_lt_succ hik, hne⟩
      · have hstep := dpfStep_offPath prg hctrl hx0
        rw [hstep]

/-- **BGI GGM-tree invariant**: at every depth `k`, starting from arbitrary root seeds `(s₀, s₁)`,
if `x` agrees with `α` on `0, …, k - 1`, the two parties hold opposite control bits; if `x`
disagrees with `α` strictly before `k`, they hold identical states `(seed, ctrl)`. -/
theorem treeDPF_invariant {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Out) (k : ℕ) :
    let (k₀, k₁) := treeDPFGenOfSeeds prg convert s₀ s₁ α β
    let lf₀ := dpfEvalPrefix prg ⟨k₀.initSeed, false⟩ k₀.cws x k
    let lf₁ := dpfEvalPrefix prg ⟨k₁.initSeed, true⟩ k₁.cws x k
    ((∀ i : Fin n, i.val < k → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true) ∧
      ((∃ i : Fin n, i.val < k ∧ x i ≠ α i) → lf₀ = lf₁) :=
  ⟨dpfEvalPrefix_invariant prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k,
   dpfEvalPrefix_offPath prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k⟩

private theorem dpfLeafShare_add_of_eq {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (st : DPFNode κ) (cwOut : Out) :
    dpfLeafShare convert false st cwOut + dpfLeafShare convert true st cwOut = 0 := by
  simp [dpfLeafShare]

private theorem dpfLeafShare_add_of_onPath {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) {st₀ st₁ : DPFNode κ}
    (hctrl : xor st₀.ctrl st₁.ctrl = true) (β : Out) :
    dpfLeafShare convert false st₀ (dpfCWOut convert st₀ st₁ β) +
      dpfLeafShare convert true st₁ (dpfCWOut convert st₀ st₁ β) = β := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  cases t₀ <;> cases t₁ <;> simp at hctrl
  · simp only [dpfLeafShare, dpfCWOut, ↓reduceIte, Bool.false_eq_true, add_zero]
    abel
  · simp only [dpfLeafShare, dpfCWOut, ↓reduceIte, Bool.false_eq_true, add_zero]
    abel

private theorem dpfGenTail_correct {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out),
        let (cws, cwOut) := dpfGenTail prg convert st₀ st₁ α β
        let lf₀ := dpfEvalState prg st₀ cws x
        let lf₁ := dpfEvalState prg st₁ cws x
        dpfLeafShare convert false lf₀ cwOut + dpfLeafShare convert true lf₁ cwOut =
          pointFn α β x
  | 0, st₀, st₁, hctrl, α, x, β => by
    have hx : x = α := Subsingleton.elim x α
    subst hx
    simpa [dpfGenTail, dpfEvalState, dpfEvalPrefix, pointFn] using
      dpfLeafShare_add_of_onPath convert hctrl β
  | m + 1, st₀, st₁, hctrl, α, x, β => by
    dsimp only [dpfGenTail, dpfEvalState, dpfEvalPrefix]
    rw [Fin.cons_zero, Fin.tail_cons]
    by_cases hx0 : x 0 = α 0
    · rw [hx0]
      have hsub := dpfGenTail_correct prg convert
        (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep_onPath prg hctrl (α 0))
        (Fin.tail α) (Fin.tail x) β
      have hpoint : pointFn (Fin.tail α) β (Fin.tail x) = pointFn α β x := by
        by_cases htail : Fin.tail x = Fin.tail α
        · have hx : x = α := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact hx0
            · exact congrFun htail j
          simp [hx, pointFn]
        · have hx : x ≠ α := fun h => htail (by subst h; rfl)
          simp [hx, htail, pointFn]
      simpa [dpfEvalState, hpoint] using hsub
    · have hstep := dpfStep_offPath prg hctrl hx0
      rw [hstep]
      have hx : x ≠ α := fun h => hx0 (by subst h; rfl)
      simp [dpfLeafShare_add_of_eq, hx, pointFn]

/-- **BGI GGM-tree correctness from arbitrary seeds**: for every initial seed pair `(s₀, s₁)`
and every `α, x : Fin n → Bool`, `β : Out`, the generated keys satisfy additive reconstruction. -/
theorem treeDPF_correct_of_seeds {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Out) :
    let (k₀, k₁) := treeDPFGenOfSeeds prg convert s₀ s₁ α β
    (treeDPF prg convert).eval false k₀ x + (treeDPF prg convert).eval true k₁ x =
      pointFn α β x :=
  dpfGenTail_correct prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β

/-- **BGI GGM-tree correctness** against the probabilistic key generator `treeDPF.gen`. -/
theorem treeDPF_correct {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) : (treeDPF (n := n) prg convert).Correct := by
  intro α β x k₀ k₁ hk
  simp only [treeDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨s₀, _, s₁, _, hgen⟩ := hk
  rcases Prod.mk.inj hgen with ⟨rfl, rfl⟩
  exact treeDPF_correct_of_seeds prg convert s₀ s₁ α x β

end TreeCorrectness

section TreePrivacy

/-- Party `b`'s single-key distribution from BGI's GGM-tree DPF `(treeDPF prg convert).gen α β`. -/
noncomputable def treeDPFKeyProg {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (b : Bool) (α : Fin n → Bool) (β : Out) :
    ProbComp (DPFTreeKey κ n Out) := do
  let (k₀, k₁) ← (treeDPF prg convert).gen α β
  pure (if b then k₁ else k₀)

/-- Input-independent simulator key sampling a uniform root seed, uniform per-level correction
words, and a uniform final output correction word. -/
noncomputable def treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp (DPFTreeKey κ n Out) := do
  let initSeed ← ProbComp.uniform (BitString κ)
  let cws ← ProbComp.uniform (Fin n → DPFCW κ)
  let cwOut ← ProbComp.uniform Out
  pure { initSeed, cws, cwOut }

private def finConsEquiv (α : Type) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun | (hd, tl) => Fin.cons hd tl
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    cases p
    simp [Fin.cons_zero, Fin.tail_cons]
  right_inv f := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl

theorem eval_treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp.eval (treeDPFSimKey κ n Out) = PMF.uniformOfFintype (DPFTreeKey κ n Out) := by
  simp only [treeDPFSimKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have heq :
      ((PMF.uniformOfFintype (BitString κ)).bind fun initSeed =>
        (PMF.uniformOfFintype (Fin n → DPFCW κ)).bind fun cws =>
          (PMF.uniformOfFintype Out).bind fun cwOut =>
            PMF.pure ({ initSeed, cws, cwOut } : DPFTreeKey κ n Out)) =
      (PMF.uniformOfFintype (BitString κ × (Fin n → DPFCW κ) × Out)).map
        (dpfTreeKeyEquivProd κ n Out).symm := by
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    congr 1 with initSeed : 1
    rw [PMF.map_comp, PMF.map_bind]
    congr 1 with cws : 1
    rw [PMF.map_comp]
    rfl
  rw [heq]
  exact PMF.uniformOfFintype_map_equiv (dpfTreeKeyEquivProd κ n Out).symm

/-- Symmetric tail generation seen from party `b`'s viewpoint given `(stB, stOther)`. -/
private def dpfGenTailParty {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) {n : ℕ} (b : Bool)
    (stB stOther : DPFNode κ) (α : Fin n → Bool) (β : Out) : (Fin n → DPFCW κ) × Out :=
  if b then dpfGenTail prg convert stOther stB α β
  else dpfGenTail prg convert stB stOther α β

private theorem dpfGenCW_comm {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) :
    dpfGenCW prg s₀ s₁ keep = dpfGenCW prg s₁ s₀ keep := by
  dsimp only [dpfGenCW, dpfCWFromOut]
  cases prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> simp only [↓reduceIte, add_comm, Bool.xor_comm]

private theorem dpfGenTailParty_succ {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) {n : ℕ} (b : Bool)
    (stB stOther : DPFNode κ) (α : Fin (n + 1) → Bool) (β : Out) :
    dpfGenTailParty prg convert b stB stOther α β =
      let cw := dpfCWFromOut prg stB.seed (prg stOther.seed) (α 0)
      let stB' := dpfStep prg stB cw (α 0)
      let stOther' := dpfStep prg stOther cw (α 0)
      let (cws, cwOut) := dpfGenTailParty prg convert b stB' stOther' (Fin.tail α) β
      (Fin.cons cw cws, cwOut) := by
  cases b
  · rfl
  · dsimp only [dpfGenTailParty, dpfGenTail, ↓reduceIte]
    have hcw : dpfGenCW prg stOther.seed stB.seed (α 0) =
        dpfCWFromOut prg stB.seed (prg stOther.seed) (α 0) :=
      dpfGenCW_comm prg stOther.seed stB.seed (α 0)
    rw [hcw]
    rfl

private theorem dpfCWOut_map_uniform {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (stB : DPFNode κ) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).map (fun sOther =>
      (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ (Fin.elim0 : Fin 0 → Bool) β).2) =
      PMF.uniformOfFintype Out := by
  have heq : (fun sOther : BitString κ =>
      (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ (Fin.elim0 : Fin 0 → Bool) β).2) =
      (if b then
        (fun y : Out =>
          if stB.ctrl then -(β - y + convert stB.seed) else β - y + convert stB.seed)
      else
        (fun y : Out =>
          if !stB.ctrl then -(β - convert stB.seed + y) else β - convert stB.seed + y)) ∘
        convert := by
    funext sOther
    cases b <;> rfl
  rw [heq, ← PMF.map_comp, hconv]
  cases b <;> cases ht : stB.ctrl <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
  · refine PMF.uniformOfFintype_map_equiv
      { toFun := fun y => -(β - convert stB.seed + y)
        invFun := fun w => -w - (β - convert stB.seed)
        left_inv := fun y => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun w => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
  · refine PMF.uniformOfFintype_map_equiv
      { toFun := fun y => β - convert stB.seed + y
        invFun := fun w => w - (β - convert stB.seed)
        left_inv := fun y => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun w => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
  · refine PMF.uniformOfFintype_map_equiv
      { toFun := fun y => β - y + convert stB.seed
        invFun := fun w => β + convert stB.seed - w
        left_inv := fun y => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun w => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
  · refine PMF.uniformOfFintype_map_equiv
      { toFun := fun y => -(β - y + convert stB.seed)
        invFun := fun w => w + β + convert stB.seed
        left_inv := fun y => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun w => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }

private theorem bit_cancel_left {κ : ℕ} (a b : BitString κ) : a + (a + b) = b := by
  rw [← add_assoc, BitString.add_self, zero_add]

private theorem bit_cancel_right {κ : ℕ} (a b : BitString κ) : (a + b) + b = a := by
  rw [add_assoc, BitString.add_self, add_zero]

private theorem bit_add_cancel_mid {κ : ℕ} (a b : BitString κ) : a + (b + a) = b := by
  rw [add_comm b a]
  exact bit_cancel_left a b

/-- Equivalence mapping a uniform PRG output pair `((uL, vL), (uR, vR))` to a uniform correction
word `cw` and next-level other-party seed `sOther'`, given `prg sB`, `tB`, and `keep`. -/
private def dpfHopEquiv {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (tB keep : Bool) :
    ((BitString κ × Bool) × (BitString κ × Bool)) ≃ DPFCW κ × BitString κ where
  toFun outOther :=
    let cw := dpfCWFromOut prg sB outOther keep
    let stOther' := dpfStepOut outOther (!tB) cw keep
    (cw, stOther'.seed)
  invFun p :=
    let cw := p.1
    let sOther' := p.2
    let sStep := if !tB then sOther' + cw.seedCW else sOther'
    match prg sB with
    | ((sBL, tBL), (sBR, tBR)) =>
      if keep then
        ((sBL + cw.seedCW, xor tBL cw.ctrlL), (sStep, xor (xor tBR cw.ctrlR) true))
      else
        ((sStep, xor (xor tBL cw.ctrlL) true), (sBR + cw.seedCW, xor tBR cw.ctrlR))
  left_inv outOther := by
    cases outOther with | mk pL pR =>
    cases pL with | mk uL vL =>
    cases pR with | mk uR vR =>
    dsimp only [dpfCWFromOut, dpfStepOut]
    cases prg sB with | mk pBL pBR =>
    cases pBL with | mk sBL tBL =>
    cases pBR with | mk sBR tBR =>
    cases keep <;> cases tB <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      dsimp only <;>
      first
      | exact bit_cancel_left _ _
      | exact bit_cancel_right _ _
      | (cases vL <;> cases vR <;> cases tBL <;> cases tBR <;> decide)
  right_inv p := by
    cases p with | mk cw sOther' =>
    cases cw with | mk seedCW ctrlL ctrlR =>
    dsimp only [dpfCWFromOut, dpfStepOut]
    cases prg sB with | mk pBL pBR =>
    cases pBL with | mk sBL tBL =>
    cases pBR with | mk sBR tBR =>
    cases keep <;> cases tB <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
      refine Prod.ext ?_ (by
        first
        | exact rfl
        | (rw [bit_cancel_left]; exact bit_cancel_right _ _)) <;>
      rw [DPFCW.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
      | exact bit_cancel_left _ _
      | (cases tBL <;> cases tBR <;> cases ctrlL <;> cases ctrlR <;> decide)

/-- Hybrid tail distribution after `j` levels of correction words have been replaced by independent
uniform `DPFCW κ` draws, starting from party `b`'s state `stB`. -/
private noncomputable def hybridTailDist {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → ℕ → Bool → DPFNode κ → (Fin n → Bool) → Out →
      PMF ((Fin n → DPFCW κ) × Out)
  | 0, _, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | _ + 1, 0, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | _ + 1, j + 1, b, stB, α, β =>
    (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
      (hybridTailDist prg convert j b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β).map fun tail =>
        (Fin.cons cw₀ tail.1, tail.2)

private theorem hybridTailDist_zero_eq_real {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (b : Bool) (α : Fin n → Bool) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
      (hybridTailDist prg convert 0 b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.1, cwOut := tail.2 } : DPFTreeKey κ n Out)) =
      ProbComp.eval (treeDPFKeyProg prg convert b α β) := by
  have hhyb (sB : BitString κ) :
      hybridTailDist prg convert 0 b ⟨sB, b⟩ α β =
        (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
          dpfGenTailParty prg convert b ⟨sB, b⟩ ⟨sOther, !b⟩ α β := by
    cases n <;> rfl
  simp only [hhyb, PMF.map_comp, treeDPFKeyProg, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Function.comp_def]
    rfl
  · simp only [↓reduceIte, Bool.not_true, Function.comp_def]
    rw [PMF.bind_comm]
    rfl

private theorem hybridTailDist_self_eq_uniform {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out) :
    ∀ {n : ℕ} (b : Bool) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out),
      hybridTailDist prg convert n b stB α β = PMF.uniformOfFintype ((Fin n → DPFCW κ) × Out)
  | 0, b, stB, α, β => by
    have helim (f : (Fin 0 → DPFCW κ) × Out) : (Fin.elim0, f.2) = f :=
      Prod.ext (funext fun i => Fin.elim0 i) rfl
    have heq :
        hybridTailDist prg convert 0 b stB α β =
          ((PMF.uniformOfFintype (BitString κ)).map fun sOther =>
            (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β).2).map
              fun out => (Fin.elim0, out) := by
      simp only [hybridTailDist]
      rw [PMF.map_comp]
      dsimp only [Function.comp_def]
      congr 1
      funext sOther
      exact (helim _).symm
    have hα : α = Fin.elim0 := Subsingleton.elim α Fin.elim0
    rw [heq, hα, dpfCWOut_map_uniform prg convert hconv b stB β]
    let e : Out ≃ (Fin 0 → DPFCW κ) × Out :=
      { toFun := fun out => (Fin.elim0, out)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun f => helim f }
    exact PMF.uniformOfFintype_map_equiv e
  | m + 1, b, stB, α, β => by
    simp only [hybridTailDist]
    have hih (cw₀ : DPFCW κ) :
        hybridTailDist prg convert m b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β =
          PMF.uniformOfFintype ((Fin m → DPFCW κ) × Out) :=
      hybridTailDist_self_eq_uniform prg convert hconv b (dpfStep prg stB cw₀ (α 0))
        (Fin.tail α) β
    simp_rw [hih]
    have hprod :
        ((PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
          (PMF.uniformOfFintype ((Fin m → DPFCW κ) × Out)).map fun tail =>
            (Fin.cons cw₀ tail.1, tail.2)) =
          (PMF.uniformOfFintype (DPFCW κ × (Fin m → DPFCW κ) × Out)).map
            (fun p : DPFCW κ × (Fin m → DPFCW κ) × Out =>
              ((Fin.cons p.1 p.2.1 : Fin (m + 1) → DPFCW κ), p.2.2)) := by
      conv_rhs => rw [← PMF.uniformOfFintype_prod]
      rw [PMF.map_bind]
      congr 1 with cw₀ : 1
      rw [PMF.map_comp]
      rfl
    rw [hprod]
    let e : (DPFCW κ × (Fin m → DPFCW κ) × Out) ≃ (Fin (m + 1) → DPFCW κ) × Out :=
      (Equiv.prodAssoc (DPFCW κ) (Fin m → DPFCW κ) Out).symm.trans
        (Equiv.prodCongr (finConsEquiv (DPFCW κ) m) (Equiv.refl Out))
    exact PMF.uniformOfFintype_map_equiv e

private theorem hybridTailDist_n_eq_sim {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
      (hybridTailDist prg convert n b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.1, cwOut := tail.2 } : DPFTreeKey κ n Out)) =
      ProbComp.eval (treeDPFSimKey κ n Out) := by
  simp_rw [hybridTailDist_self_eq_uniform prg convert hconv b _ α β]
  rw [eval_treeDPFSimKey]
  have hprod :
      ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        (PMF.uniformOfFintype ((Fin n → DPFCW κ) × Out)).map fun tail =>
          ({ initSeed := sB, cws := tail.1, cwOut := tail.2 } : DPFTreeKey κ n Out)) =
        (PMF.uniformOfFintype (BitString κ × (Fin n → DPFCW κ) × Out)).map
          (dpfTreeKeyEquivProd κ n Out).symm := by
    conv_rhs => rw [← PMF.uniformOfFintype_prod]
    rw [PMF.map_bind]
    congr 1 with sB : 1
    rw [PMF.map_comp]
    rfl
  rw [hprod]
  exact PMF.uniformOfFintype_map_equiv (dpfTreeKeyEquivProd κ n Out).symm

/-- Single-coordinate PRG reduction adversary for level `ω : Fin n`, given party `b`'s node
state `stB` at level `ω`. -/
private noncomputable def treeDPFStepAdv {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → Fin n → DPFNode κ → (Fin n → Bool) → Out →
      (((Fin n → DPFCW κ) × Out) → PMF Bool) →
      PRG.Adversary ((BitString κ × Bool) × (BitString κ × Bool))
  | _ + 1, ω, stB, α, β, D, prgOut =>
    Fin.cases
      (let cw := dpfCWFromOut prg stB.seed prgOut (α 0)
       let stB' := dpfStep prg stB cw (α 0)
       let stOther' := dpfStepOut prgOut (!stB.ctrl) cw (α 0)
       let tail := dpfGenTailParty prg convert b stB' stOther' (Fin.tail α) β
       D (Fin.cons cw tail.1, tail.2))
      (fun ω' =>
        (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
          treeDPFStepAdv b prg convert ω' (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
            (fun tail => D (Fin.cons cw₀ tail.1, tail.2)) prgOut)
      ω

private theorem eval_stepAdv_real_and_ideal {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out)
      (D : ((Fin n → DPFCW κ) × Out) → PMF Bool),
      prg.realExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert ω.val b stB α β).bind D ∧
      PRG.Generator.idealExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert (ω.val + 1) b stB α β).bind D
  | 0, ω, _, _, _, _ => Fin.elim0 ω
  | m + 1, ω, stB, α, β, D => by
    rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
    · constructor
      · simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map,
          treeDPFStepAdv, Fin.cases_zero, Fin.val_zero, hybridTailDist]
        change (PMF.uniformOfFintype (BitString κ)).bind _ =
          (PMF.uniformOfFintype (BitString κ)).bind _
        congr 1 with sOther : 1
        dsimp only [Function.comp_def]
        rw [dpfGenTailParty_succ]
        rfl
      · simp only [PRG.Generator.idealExperiment, treeDPFStepAdv, Fin.cases_zero, Fin.val_zero,
          hybridTailDist]
        rw [← PMF.uniformOfFintype_bind_bijective
          (dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm.bijective (fun _ => rfl)]
        have hsimp : (PMF.uniformOfFintype (DPFCW κ × BitString κ)).bind (fun p =>
            let outOther := (dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm p
            let cw := dpfCWFromOut prg stB.seed outOther (α 0)
            let stB' := dpfStep prg stB cw (α 0)
            let stOther' := dpfStepOut outOther (!stB.ctrl) cw (α 0)
            let tail := dpfGenTailParty prg convert b stB' stOther' (Fin.tail α) β
            D (Fin.cons cw tail.1, tail.2)) =
            ((PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
              ((PMF.uniformOfFintype (BitString κ)).map fun sOther' =>
                dpfGenTailParty prg convert b (dpfStep prg stB cw₀ (α 0))
                  ⟨sOther', !(dpfStep prg stB cw₀ (α 0)).ctrl⟩ (Fin.tail α) β).map fun tail =>
                (Fin.cons cw₀ tail.1, tail.2)).bind D := by
          rw [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_bind]
          congr 1 with cw₀ : 1
          rw [PMF.bind_map, PMF.bind_map, PMF.bind_map]
          congr 1 with sOther' : 1
          have hpair := (dpfHopEquiv prg stB.seed stB.ctrl (α 0)).apply_symm_apply (cw₀, sOther')
          have hcw : dpfCWFromOut prg stB.seed
              ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther')) (α 0) = cw₀ :=
            congrArg Prod.fst hpair
          have hs' : (dpfStepOut ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther'))
              (!stB.ctrl) cw₀ (α 0)).seed = sOther' := by
            have hs'' :
                (dpfStepOut ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther'))
                  (!stB.ctrl)
                  (dpfCWFromOut prg stB.seed
                    ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther')) (α 0))
                  (α 0)).seed = sOther' :=
              congrArg Prod.snd hpair
            rw [hcw] at hs''
            exact hs''
          have hctrl : (dpfStep prg stB cw₀ (α 0)).ctrl =
              !(dpfStepOut ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther'))
                (!stB.ctrl) cw₀ (α 0)).ctrl := by
            simp only [dpfHopEquiv, Equiv.coe_fn_symm_mk, dpfStep, dpfStepOut]
            cases prg stB.seed with | mk pBL pBR =>
            cases pBL with | mk sBL tBL =>
            cases pBR with | mk sBR tBR =>
            cases α 0 <;> cases stB.ctrl <;>
              simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
              cases tBL <;> cases tBR <;> cases cw₀.ctrlL <;> cases cw₀.ctrlR <;> decide
          have hnode : dpfStepOut ((dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm (cw₀, sOther'))
              (!stB.ctrl) cw₀ (α 0) =
              ⟨sOther', !(dpfStep prg stB cw₀ (α 0)).ctrl⟩ := by
            rw [DPFNode.mk.injEq]
            exact ⟨hs', by rw [hctrl, Bool.not_not]⟩
          dsimp only [Function.comp_def]
          rw [hcw, hnode]
        have hhyb1 : hybridTailDist prg convert 1 b stB α β =
            (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
              ((PMF.uniformOfFintype (BitString κ)).map fun sOther' =>
                dpfGenTailParty prg convert b (dpfStep prg stB cw₀ (α 0))
                  ⟨sOther', !(dpfStep prg stB cw₀ (α 0)).ctrl⟩ (Fin.tail α) β).map fun tail =>
                (Fin.cons cw₀ tail.1, tail.2) := by
          cases m <;> rfl
        rw [hsimp, ← hhyb1]
        rfl
    · have ih (cw₀ : DPFCW κ) := eval_stepAdv_real_and_ideal b prg convert ω'
        (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
        (fun tail => D (Fin.cons cw₀ tail.1, tail.2))
      constructor
      · simp only [PRG.Generator.realExperiment, treeDPFStepAdv, Fin.cases_succ, Fin.val_succ,
          hybridTailDist]
        rw [PMF.bind_comm, PMF.bind_bind]
        congr 1 with cw₀ : 1
        rw [PMF.bind_map]
        exact (ih cw₀).1
      · simp only [PRG.Generator.idealExperiment, treeDPFStepAdv, Fin.cases_succ, Fin.val_succ,
          hybridTailDist]
        rw [PMF.bind_comm, PMF.bind_bind]
        congr 1 with cw₀ : 1
        rw [PMF.bind_map]
        exact (ih cw₀).2

/-- Hybrid PRG reduction adversary for BGI's depth-`n` GGM-tree DPF when `NeZero n`: samples
a random root seed `sB` and uniform level index `ω : Fin n`, runs `treeDPFStepAdv` on the PRG
challenge `prgOut`, and evaluates distinguisher `D` on the resulting key. -/
noncomputable def treeDPFReduction {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    PRG.Adversary ((BitString κ × Bool) × (BitString κ × Bool)) :=
  fun prgOut =>
    (PMF.uniformOfFintype (Fin n)).bind fun ω =>
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        treeDPFStepAdv b prg convert ω ⟨sB, b⟩ α β
          (fun tail => D { initSeed := sB, cws := tail.1, cwOut := tail.2 }) prgOut

/-- **Exact hybrid privacy identity for BGI's GGM-tree DPF (`[NeZero n]`)**: the distinguishing
advantage between party `b`'s real key and a completely uniform key equals
`n * prg.advantage (treeDPFReduction ...)`. -/
theorem treeDPF_privacy_eq {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) =
      n * prg.advantage (treeDPFReduction b prg convert α β D) := by
  let games : ℕ → Game := fun j =>
    ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      (hybridTailDist prg convert j b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.1, cwOut := tail.2 } : DPFTreeKey κ n Out)).bind D
  have havg := Game.advantage_hybrid_average games n n le_rfl
  have h0 : games 0 = (ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D := by
    simp only [games, hybridTailDist_zero_eq_real]
  have hn_eq : games n = (ProbComp.eval (treeDPFSimKey κ n Out)).bind D := by
    simp only [games, hybridTailDist_n_eq_sim prg convert hconv]
  have hreal_red : prg.realExperiment (treeDPFReduction b prg convert α β D) =
      (PMF.uniformOfFintype (Fin n)).bind fun ω =>
        if ω.val < n then games ω.val else PMF.pure false := by
    unfold treeDPFReduction
    rw [PRG.Generator.realExperiment, PMF.bind_comm]
    congr 1 with ω : 1
    simp only [ω.isLt, ↓reduceIte, games]
    rw [PMF.bind_comm, PMF.bind_bind]
    congr 1 with sB : 1
    rw [PMF.bind_map]
    exact (eval_stepAdv_real_and_ideal b prg convert ω ⟨sB, b⟩ α β
      (fun tail => D { initSeed := sB, cws := tail.1, cwOut := tail.2 })).1
  have hideal_red : PRG.Generator.idealExperiment (treeDPFReduction b prg convert α β D) =
      (PMF.uniformOfFintype (Fin n)).bind fun ω =>
        if ω.val < n then games (ω.val + 1) else PMF.pure false := by
    unfold treeDPFReduction
    rw [PRG.Generator.idealExperiment, PMF.bind_comm]
    congr 1 with ω : 1
    simp only [ω.isLt, ↓reduceIte, games]
    rw [PMF.bind_comm, PMF.bind_bind]
    congr 1 with sB : 1
    rw [PMF.bind_map]
    exact (eval_stepAdv_real_and_ideal b prg convert ω ⟨sB, b⟩ α β
      (fun tail => D { initSeed := sB, cws := tail.1, cwOut := tail.2 })).2
  rw [h0, hn_eq, ← hreal_red, ← hideal_red] at havg
  rw [PRG.Generator.advantage_eq_game]
  have hcoe := congrArg ((↑) : ℝ≥0 → ℝ) havg
  simpa [NNReal.coe_mul, NNReal.coe_natCast] using hcoe

/-- **Concrete single-key privacy reduction for BGI's GGM-tree DPF (`[NeZero n]`)**: for any
party `b` and distinguisher `D`, the distinguishing advantage against the uniform simulator key
`treeDPFSimKey` is at most `n * prg.advantage (treeDPFReduction ...)`. -/
theorem treeDPF_privacy_le {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) ≤
      n * prg.advantage (treeDPFReduction b prg convert α β D) :=
  (treeDPF_privacy_eq prg convert hconv b α β D).le

/-- Exact single-key uniformity at depth `n = 0`: the key distribution matches `treeDPFSimKey`. -/
theorem eval_treeDPFKeyProg_zero {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin 0 → Bool) (β : Out) :
    ProbComp.eval (treeDPFKeyProg prg convert b α β) = ProbComp.eval (treeDPFSimKey κ 0 Out) := by
  rw [← hybridTailDist_zero_eq_real, ← hybridTailDist_n_eq_sim prg convert hconv]

/-- Concrete single-server privacy for 2-server PIR built on BGI's GGM-tree DPF (`[NeZero n]`). -/
theorem treeDPF_pir_privacy_le {κ n : ℕ} [NeZero n] {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → R)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype R)
    (b : Bool) (α : Fin n → Bool) (D : DPFTreeKey κ n R → PMF Bool) :
    (Game.advantage
      ((ProbComp.eval (do let (k₀, k₁) ← (treeDPF prg convert).pirQuery α
                          pure (if b then k₁ else k₀))).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n R)).bind D) : ℝ) ≤
      n * prg.advantage (treeDPFReduction b prg convert α 1 D) :=
  (treeDPF_privacy_eq prg convert hconv b α 1 D).le

end TreePrivacy

end TreeDPF

end Cslib.Crypto.Protocols.MPC
