/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Iterated Hash Chains in the `BF-ROM` and `AI-ROM`

Formalizes length-`L` salted random-oracle iterated hash chains `H^L(a, x)` (S/KEY one-time
passwords and Winternitz OTS chains, cf. `Cslib.Crypto.Protocols.HashChainAuth.otp`) in the
bit-fixing (`BF-ROM`) and auxiliary-input (`AI-ROM`) random oracle models.

Given uniform salt `a <- K` and uniform seed `x0 <- X`, the challenger computes `y = H^L(a, x0)`
and hands `(a, y)` to the adversary. For any rollback length `k >= 1`, the adversary wins by
outputting `x'` with `H^k(a, x') = y`. Specializing to `k = L` gives length-`L` chain inversion,
and `k = 1` gives single-step preimage inversion of `y`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainM`: pure and monadic `L`-fold chain iteration.
* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainRollbackExp`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainRollbackGame`: `k`-step rollback experiment
  and `AI-ROM` game on a length-`L` salted hash chain.
* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainInvExp`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainInvGame`: end-to-end inversion (`k = L`).
* `Cslib.Crypto.AIROM.SaltedHashChain.unsaltedHashChainAdversary`: zero-query unsalted (`K = Unit`)
  lookup-table preprocessing adversary when `|X| ^ |X| <= 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainM`,
  `Cslib.Crypto.AIROM.SaltedHashChain.run_saltedHashChainM`: query bound and evaluation law.
* `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainRollbackExp`,
  `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainInvExp`: experiment query
  bounds (`T + L + k` and `T + 2 * L`).
* `Cslib.Crypto.AIROM.SaltedHashChain.bfrom_saltedHashChainRollback_le`,
  `Cslib.Crypto.AIROM.SaltedHashChain.bfrom_saltedHashChainInv_le`: concrete `(P, T)`-`BF-ROM`
  bounds `P / |K| + (L * (L - 1) / 2 + (L + 1) * (T + k)) / |X|` (and `k = L`).
* `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le`,
  `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le_two`,
  `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainInv_le`,
  `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainInv_le_two`: concrete `(S, T)`-`AI-ROM`
  presampling bounds (valid for all real `slack`).
* `Cslib.Crypto.AIROM.SaltedHashChain.negligible_airom_saltedHashChainRollback`,
  `Cslib.Crypto.AIROM.SaltedHashChain.negligible_airom_saltedHashChainInv`: asymptotic `Negligible`
  hardness for polynomially bounded parameters.
* `Cslib.Crypto.AIROM.SaltedHashChain.succProbability_unsaltedHashChainRollback_eq_one`,
  `Cslib.Crypto.AIROM.SaltedHashChain.succProbability_unsaltedHashChainInv_eq_one`,
  `Cslib.Crypto.AIROM.SaltedHashChain.salted_vs_unsalted_hashchain_separation`: unsalted break
  with exact probability `1` and concrete separation (`= 1` unsalted vs `< 1 / 4` salted).

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (presampling engine in `AIROM.Core`)
-/

namespace Cslib.Crypto.AIROM.SaltedHashChain

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Salted Iterated Hash Chains and Games -/

/-- Pure `L`-fold iteration of the salted hash function `y |-> H (a, y)` starting at `x`. -/
@[expose] public def saltedHashChain {K X : Type} (H : K × X → X) (a : K) : ℕ → X → X
  | 0, x => x
  | L + 1, x => H (a, saltedHashChain H a L x)

/-- `saltedHashChain` agrees with `Function.iterate` of `fun y => H (a, y)`. -/
public theorem saltedHashChain_eq_iterate {K X : Type} (H : K × X → X) (a : K) :
    ∀ (L : ℕ) (x : X), saltedHashChain H a L x = (fun y => H (a, y))^[L] x
  | 0, _ => rfl
  | L + 1, x => by
    simp only [saltedHashChain, Function.iterate_succ_apply']
    exact congrArg (fun y => H (a, y)) (saltedHashChain_eq_iterate H a L x)

/-- Additive composition law for `saltedHashChain`. -/
public theorem saltedHashChain_add {K X : Type} (H : K × X → X) (a : K) (m n : ℕ) (x : X) :
    saltedHashChain H a (m + n) x = saltedHashChain H a m (saltedHashChain H a n x) := by
  simp only [saltedHashChain_eq_iterate, Function.iterate_add_apply]

/-- Monadic oracle evaluation of `saltedHashChain H a L x` making exactly `L` queries. -/
@[expose] public noncomputable def saltedHashChainM {K X : Type} (a : K) :
    ℕ → X → ProbOracleComp (fun _ : K × X => X) X
  | 0, x => pure x
  | L + 1, x => do
    let y ← saltedHashChainM a L x
    ProbOracleComp.query (a, y)

/-- `saltedHashChainM a L x` makes at most `L` oracle queries on every execution path. -/
public theorem isQueryBounded_saltedHashChainM {K X : Type} (a : K) :
    ∀ (L : ℕ) (x : X), (saltedHashChainM a L x).IsQueryBounded L
  | 0, x => .pure x 0
  | L + 1, x =>
    ((isQueryBounded_saltedHashChainM a L x).bind fun y => IsQueryBounded.query (a, y)).mono
      (by omega)

/-- Running `saltedHashChainM a L x` against a fixed oracle `H` returns `saltedHashChain H a L x`.
-/
@[simp] public theorem run_saltedHashChainM {K X : Type} (H : K × X → X) (a : K) :
    ∀ (L : ℕ) (x : X),
      (saltedHashChainM a L x).run (fun q => pure (H q)) = pure (saltedHashChain H a L x)
  | 0, x => by simp [saltedHashChainM, saltedHashChain, run_pure]
  | L + 1, x => by
    simp [saltedHashChainM, saltedHashChain, run_bind, run_query, run_saltedHashChainM]

/-- The `k`-step salted hash-chain rollback experiment on a length-`L` chain. -/
@[expose] public noncomputable def saltedHashChainRollbackExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] (L k : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    ProbOracleComp (fun _ : K × X => X) Bool :=
  open scoped Classical in do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let x0 ← ProbOracleComp.sample ($ᵗ X)
  let y ← saltedHashChainM a L x0
  let x' ← B (a, y)
  let y' ← saltedHashChainM a k x'
  return decide (y' = y)

/-- The end-to-end length-`L` salted hash-chain inversion experiment (`k = L`). -/
@[expose] public noncomputable def saltedHashChainInvExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] (L : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    ProbOracleComp (fun _ : K × X => X) Bool :=
  saltedHashChainRollbackExp L L B

/-- The `AI-ROM` game for `k`-step rollback on a length-`L` salted hash chain. -/
@[expose] public noncomputable def saltedHashChainRollbackGame {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {S : ℕ} (L k : ℕ)
    (A : AIROMAdversary (K × X) X S (K × X) X) : Game :=
  open scoped Classical in
  airomGame (saltedHashChainRollbackExp L k) A

/-- The `AI-ROM` game for end-to-end length-`L` salted hash-chain inversion. -/
@[expose] public noncomputable def saltedHashChainInvGame {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {S : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × X) X S (K × X) X) : Game :=
  saltedHashChainRollbackGame L L A

/-- `saltedHashChainRollbackExp L k` lifts a `T`-query adversary to a `(T + L + k)`-query
experiment. -/
public theorem isQueryBounded_saltedHashChainRollbackExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {L k T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × X => X) X} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHashChainRollbackExp L k B).IsQueryBounded (T + L + k) := by
  unfold saltedHashChainRollbackExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
      (isQueryBounded_saltedHashChainM a L x0).bind fun y =>
        (hB (a, y)).bind fun x' =>
          (isQueryBounded_saltedHashChainM a k x').bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedHashChainInvExp L` lifts a `T`-query adversary to a `(T + 2 * L)`-query experiment. -/
public theorem isQueryBounded_saltedHashChainInvExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {L T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × X => X) X} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHashChainInvExp L B).IsQueryBounded (T + 2 * L) :=
  (isQueryBounded_saltedHashChainRollbackExp hB).mono (by omega)

/-! ### Private Salt-Slicing and Unsalted Chain-Decoupling Helpers -/

section SaltSlice

variable {K X : Type}

private def plantSalt [DecidableEq K] (a : K) (H : K × X → X) (f : X → X) : K × X → X :=
  fun q => if q.1 = a then f q.2 else H q

private def plantSaltSet [DecidableEq K] [DecidableEq X] (a : K) (s : Finset X)
    (H : K × X → X) (f : X → X) : K × X → X :=
  fun q => if q.1 = a ∧ q.2 ∈ s then f q.2 else H q

private theorem toPMF_bind_plantSaltSet [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X]
    [DecidableEq X] {P : ℕ} (O : BitFixingOracle (K × X) X P) (a : K) :
    ∀ (s : Finset X), (∀ x ∈ s, (a, x) ∉ O.fixed) →
      (O.toPMF.bind fun H => (uniformOracle X X).map fun f => plantSaltSet a s H f) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : K × X → X) :
        ((uniformOracle X X).map fun f => plantSaltSet a ∅ H f) = PMF.pure H := by
      ext y
      have heq (f : X → X) : plantSaltSet a ∅ H f = H := funext fun _ => by simp [plantSaltSet]
      simp only [PMF.map_apply, heq, PMF.pure_apply, tsum_fintype]
      by_cases hy : y = H
      · simp only [hy, ↓reduceIte]
        exact (tsum_fintype (uniformOracle X X)).symm.trans (PMF.tsum_coe _)
      · simp [hy]
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert x s hxs ih =>
    intro hdisj
    have hcomm (H : K × X → X) (f : X → X) (y : X) :
        plantSaltSet a (insert x s) H (Function.update f x y) =
          plantSaltSet a s (Function.update H (a, x) y) f := by
      funext ⟨a', x'⟩
      by_cases h0 : (a', x') = (a, x)
      · obtain ⟨rfl, rfl⟩ := h0
        simp [plantSaltSet, hxs]
      · simp only [plantSaltSet, Finset.mem_insert, Function.update_of_ne h0]
        by_cases h2 : a' = a ∧ x' ∈ s
        · simp [h2, Function.update_of_ne (show x' ≠ x from fun h => hxs (h ▸ h2.2))]
        · have h1 : ¬ (a' = a ∧ (x' = x ∨ x' ∈ s)) := by
            rintro ⟨rfl, rfl | hms⟩ <;> [exact h0 rfl; exact h2 ⟨rfl, hms⟩]
          simp [h2, h1]
    have hstep (H : K × X → X) :
        ((uniformOracle X X).map fun f => plantSaltSet a (insert x s) H f) =
          (PMF.uniformOfFintype X).bind fun y =>
            (uniformOracle X X).map fun f => plantSaltSet a s (Function.update H (a, x) y) f := by
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update x]
      simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, hcomm]
    calc (O.toPMF.bind fun H => (uniformOracle X X).map fun f => plantSaltSet a (insert x s) H f)
        = ((O.toPMF.bind fun H => (PMF.uniformOfFintype X).map fun y =>
            Function.update H (a, x) y).bind fun H =>
              (uniformOracle X X).map fun f => plantSaltSet a s H f) := by
          rw [congrArg (O.toPMF.bind ·) (funext hstep)]
          simp only [pmf_norm, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform (hdisj x (Finset.mem_insert_self x s)),
            ih fun x' hx' => hdisj x' (Finset.mem_insert_of_mem hx')]

private theorem toPMF_bind_plantSalt [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X]
    [DecidableEq X] {P : ℕ} (O : BitFixingOracle (K × X) X P) (a : K)
    (hfree : ∀ x : X, (a, x) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle X X).map fun f => plantSalt a H f) = O.toPMF := by
  have heq : (fun (H : K × X → X) (f : X → X) => plantSaltSet a Finset.univ H f) =
      plantSalt a := by
    funext H f q
    simp [plantSaltSet, plantSalt]
  simpa only [heq] using toPMF_bind_plantSaltSet O a Finset.univ fun x _ => hfree x

private noncomputable def restrictSalt {α : Type} [DecidableEq K]
    (H : K × X → X) (a : K) :
    ProbOracleComp (fun _ : K × X => X) α → ProbOracleComp (fun _ : X => X) α
  | .pure v => .pure v
  | .liftBind (.inl m) cont => .liftBind (.inl m) fun c => restrictSalt H a (cont c)
  | .liftBind (.inr (a', x)) cont =>
      if a' = a then .liftBind (.inr x) fun r => restrictSalt H a (cont r)
      else restrictSalt H a (cont (H (a', x)))

private theorem isQueryBounded_restrictSalt {α : Type} [DecidableEq K]
    (H : K × X → X) (a : K) {p : ProbOracleComp (fun _ : K × X => X) α} {n : ℕ}
    (hp : p.IsQueryBounded n) : (restrictSalt H a p).IsQueryBounded n := by
  induction hp with
  | pure v m => exact .pure v m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      exact .liftBind (.inl d) (fun c => restrictSalt H a (cont c)) m ih
    | inr q =>
      rcases q with ⟨a', x⟩
      simp only [Sum.elim_inr]
      by_cases hqa : a' = a
      · change (restrictSalt H a (PFunctor.FreeM.liftBind (Sum.inr (a', x)) cont)).IsQueryBounded
          (m + 1)
        simp only [restrictSalt, hqa, ↓reduceIte]
        exact .liftBind (.inr x) (fun r => restrictSalt H a (cont r)) m ih
      · change (restrictSalt H a (PFunctor.FreeM.liftBind (Sum.inr (a', x)) cont)).IsQueryBounded
          (m + 1)
        simp only [restrictSalt, hqa, ↓reduceIte]
        exact (ih (H (a', x))).mono (by omega)

private theorem run_restrictSalt {α : Type} [DecidableEq K]
    (H : K × X → X) (a : K) (f : X → X) (p : ProbOracleComp (fun _ : K × X => X) α) :
    ProbOracleComp.run (restrictSalt H a p) (fun x => pure (f x)) =
      ProbOracleComp.run p (fun q => pure (plantSalt a H f q)) := by
  induction p using OracleComp.induction with
  | pure v => rfl
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun c =>
          restrictSalt H a (cont c)) _ =
        ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) _
      rw [run_bind, run_bind]
      exact congrArg (_ >>= ·) (funext ih)
    | inr q =>
      rcases q with ⟨a', x⟩
      change ProbOracleComp.run (if a' = a then OracleComp.query (Sum.inr x) >>= fun r =>
          restrictSalt H a (cont r) else restrictSalt H a (cont (H (a', x)))) _ =
        ProbOracleComp.run (OracleComp.query (Sum.inr (a', x)) >>= cont) _
      have hr : ProbOracleComp.run (OracleComp.query (Sum.inr (a', x)) >>= cont)
          (fun q => pure (plantSalt a H f q)) =
          ProbOracleComp.run (cont (plantSalt a H f (a', x)))
            (fun q => pure (plantSalt a H f q)) := by
        rw [run_bind]
        rfl
      rw [hr]
      by_cases hqa : a' = a
      · have hl : ProbOracleComp.run (OracleComp.query (Sum.inr x) >>= fun r =>
            restrictSalt H a (cont r)) (fun x => pure (f x)) =
            ProbOracleComp.run (restrictSalt H a (cont (f x))) (fun x => pure (f x)) := by
          rw [run_bind]
          rfl
        rw [ite_eq_left hqa, hl]
        simpa [plantSalt, hqa] using ih (f x)
      · rw [ite_eq_right hqa]
        simpa [plantSalt, hqa] using ih (H (a', x))

end SaltSlice

section UnsaltedChain

variable {X : Type}

private noncomputable def unsaltedChainM : ℕ → X → ProbOracleComp (fun _ : X => X) X
  | 0, x => pure x
  | m + 1, x => do
    let u ← unsaltedChainM m x
    ProbOracleComp.query u

private theorem run_unsaltedChainM (f : X → X) :
    ∀ (m : ℕ) (x : X), ProbOracleComp.run (unsaltedChainM m x) (fun q => pure (f q)) =
      pure (f^[m] x)
  | 0, x => by simp [unsaltedChainM, run_pure]
  | m + 1, x => by
    simp [unsaltedChainM, run_bind, run_query, run_unsaltedChainM, Function.iterate_succ_apply']

private theorem isQueryBounded_unsaltedChainM :
    ∀ (m : ℕ) (x : X), (unsaltedChainM m x).IsQueryBounded m
  | 0, x => .pure x 0
  | m + 1, x =>
    ((isQueryBounded_unsaltedChainM m x).bind fun u => IsQueryBounded.query u).mono (by omega)

private noncomputable def unsaltedStepProg [DecidableEq X] (k : ℕ)
    (B : X → ProbOracleComp (fun _ : X => X) X) (y : X) :
    ProbOracleComp (fun _ : X => X) Bool := do
  let x' ← B y
  let y' ← unsaltedChainM k x'
  return decide (y' = y)

private theorem isQueryBounded_unsaltedStepProg [DecidableEq X] {k T : ℕ}
    {B : X → ProbOracleComp (fun _ : X => X) X} (hB : ∀ y, (B y).IsQueryBounded T) (y : X) :
    (unsaltedStepProg k B y).IsQueryBounded (T + k) := by
  unfold unsaltedStepProg
  refine ((hB y).bind fun x' =>
    (isQueryBounded_unsaltedChainM k x').bind fun _ => .pure _ 0).mono (by omega)

private def plantTail [DecidableEq X] : (m : ℕ) → (X → X) → (Fin (m + 1) → X) → X → X
  | 0, f, _ => f
  | m + 1, f, z => Function.update (plantTail m f (Fin.tail z)) (z 0) (z 1)

private def distinctInit (L : ℕ) (f : X → X) (x0 : X) : Prop :=
  Function.Injective fun i : Fin L => f^[i.val] x0

private def distinctInitVec (L : ℕ) (z : Fin (L + 1) → X) : Prop :=
  Function.Injective fun i : Fin L => z i.castSucc

private theorem plantTail_apply_of_notMem [DecidableEq X] :
    ∀ (m : ℕ) (f : X → X) (z : Fin (m + 1) → X) (x : X),
      (∀ i : Fin m, x ≠ z i.castSucc) → plantTail m f z x = f x
  | 0, _, _, _, _ => rfl
  | m + 1, f, z, x, hne => by
    rw [plantTail, Function.update_of_ne (by simpa [Fin.castSucc_zero] using hne 0)]
    exact plantTail_apply_of_notMem m f (Fin.tail z) x fun i => by
      simpa [Fin.tail] using hne i.succ

private theorem plantTail_mem_agree [DecidableEq X] :
    ∀ (m : ℕ) (f : X → X) (z : Fin (m + 1) → X),
      distinctInitVec m z → ∀ i : Fin m, plantTail m f z (z i.castSucc) = z i.succ
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, z, hdist, i => by
    refine Fin.cases (by simp [plantTail, Fin.castSucc_zero]) (fun j => ?_) i
    have hne : z j.succ.castSucc ≠ z 0 := fun h =>
      absurd (hdist (by simpa [Fin.castSucc_zero] using h)) (Fin.succ_ne_zero j)
    rw [plantTail, Function.update_of_ne hne]
    have hdist' : distinctInitVec m (Fin.tail z) := fun a b hab =>
      Fin.succ_injective m (hdist (by simpa [Fin.tail] using hab))
    simpa [Fin.tail] using plantTail_mem_agree m f (Fin.tail z) hdist' j

private theorem iterate_eq_of_chain (f : X → X) {L : ℕ} (z : Fin (L + 1) → X)
    (hf : ∀ i : Fin L, f (z i.castSucc) = z i.succ) :
    ∀ (i : Fin (L + 1)), f^[i.val] (z 0) = z i
  | ⟨0, _⟩ => rfl
  | ⟨i + 1, hi⟩ => by
    rw [Function.iterate_succ_apply', iterate_eq_of_chain f z hf ⟨i, by omega⟩]
    exact hf ⟨i, by omega⟩

private theorem empty_bfrom_toPMF_eq_uniform [Fintype X] [Nonempty X] [DecidableEq X] :
    (({ fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ => Classical.choice ‹Nonempty X› } :
        BitFixingOracle X X 0).toPMF) = uniformOracle X X := by
  let O0 : BitFixingOracle X X 0 :=
    { fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ => Classical.choice ‹Nonempty X› }
  ext f
  have hcyl := O0.toPMF_cylinder_toReal (J := Finset.univ) (Finset.disjoint_empty_right _) f
  have hset : ({H : X → X | ∀ x ∈ (Finset.univ : Finset X), H x = f x} : Set (X → X)) = {f} :=
    Set.ext fun H => by simp [funext_iff]
  rw [hset, PMF.toOuterMeasure_apply_singleton, Finset.card_univ] at hcyl
  have hcard : (Fintype.card (X → X) : ℝ) = (Fintype.card X : ℝ) ^ Fintype.card X := by simp
  have heq : (O0.toPMF f).toReal = (uniformOracle X X f).toReal := by
    rw [hcyl, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard, one_div]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp heq

private theorem card_fiber_plantTail [Fintype X] [DecidableEq X]
    (L : ℕ) (z : Fin (L + 1) → X) (hdist : distinctInitVec L z)
    (f : X → X) (hf : ∀ i : Fin L, f (z i.castSucc) = z i.succ) :
    (Finset.univ.filter fun f' : X → X => plantTail L f' z = f).card =
      Fintype.card X ^ L := by
  classical
  let e : {f' : X → X // plantTail L f' z = f} ≃ (Fin L → X) :=
    { toFun := fun f' i => f'.val (z i.castSucc)
      invFun := fun g =>
        ⟨fun x => if h : ∃ i : Fin L, x = z i.castSucc then g h.choose else f x,
          funext fun x => by
            by_cases hx : ∃ i : Fin L, x = z i.castSucc
            · obtain ⟨i, rfl⟩ := hx
              rw [plantTail_mem_agree L _ z hdist i, hf i]
            · rw [plantTail_apply_of_notMem L _ z x (fun i hi => hx ⟨i, hi⟩), dite_eq_right hx]⟩
      left_inv := fun ⟨f', hf'⟩ => Subtype.ext <| funext fun x => by
        by_cases hx : ∃ i : Fin L, x = z i.castSucc
        · obtain ⟨i, rfl⟩ := hx
          have hc : ∃ j : Fin L, z i.castSucc = z j.castSucc := ⟨i, rfl⟩
          exact (dite_eq_left hc).trans
            (congrArg (fun j => f' (z j.castSucc)) (hdist hc.choose_spec.symm))
        · have hnot : ∀ i : Fin L, x ≠ z i.castSucc := fun i hi => hx ⟨i, hi⟩
          exact (dite_eq_right hx).trans ((congrFun hf' x).symm.trans
            (plantTail_apply_of_notMem L f' z x hnot))
      right_inv := fun g => funext fun i => by
        have hc : ∃ j : Fin L, z i.castSucc = z j.castSucc := ⟨i, rfl⟩
        exact (dite_eq_left hc).trans (congrArg g (hdist hc.choose_spec.symm)) }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans e)).trans (by simp)

private theorem sum_eval_mem_le [Fintype X] [Nonempty X] [DecidableEq X]
    (w : X) (S : Finset X) :
    ∑ f : X → X, (if f w ∈ S then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
  let O0 : BitFixingOracle X X 0 :=
    { fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ => Classical.choice ‹Nonempty X› }
  have hsingle (y : X) : ∑ f : X → X, (if f w = y then (1 : ℝ) else 0) =
      (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
    have hcyl := O0.toPMF_cylinder_toReal (J := {w}) (Finset.disjoint_empty_right _) (fun _ => y)
    have hprob : Pr[O0.toPMF, {f : X → X | ∀ x ∈ ({w} : Finset X), f x = y}] =
        ((Fintype.card X : ℝ) ^ Fintype.card X)⁻¹ *
          ∑ f : X → X, (if f w = y then (1 : ℝ) else 0) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum fun f _ => by
          unfold Set.indicator
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top,
        empty_bfrom_toPMF_eq_uniform, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold Set.indicator
      by_cases hf : f w = y
      · simp [hf, uniformOracle]
      · simp [hf]
    rw [hprob, Finset.card_singleton, pow_one] at hcyl
    have hpos : (0 : ℝ) < (Fintype.card X : ℝ) ^ Fintype.card X := by
      exact_mod_cast pow_pos Fintype.card_pos (Fintype.card X)
    have hmul := congrArg ((Fintype.card X : ℝ) ^ Fintype.card X * ·) hcyl
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul.trans (by ring)
  refine le_of_eq ?_
  calc ∑ f : X → X, (if f w ∈ S then (1 : ℝ) else 0)
      = ∑ f : X → X, ∑ y ∈ S, (if f w = y then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun f _ => by simp
    _ = ∑ y ∈ S, ∑ f : X → X, (if f w = y then (1 : ℝ) else 0) := Finset.sum_comm
    _ = (S.card : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
        simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul]
        ring

private noncomputable def badInitSet [Fintype X] [DecidableEq X] (L : ℕ) :
    Finset ((X → X) × X) :=
  open scoped Classical in
  Finset.univ.filter fun p => ¬ distinctInit L p.1 p.2

private noncomputable def badNewSet [Fintype X] [DecidableEq X] (m : ℕ) :
    Finset ((X → X) × X) :=
  open scoped Classical in
  Finset.univ.filter fun p =>
    distinctInit (m + 1) p.1 p.2 ∧ ∃ i : Fin (m + 1), p.1^[m + 1] p.2 = p.1^[i.val] p.2

private theorem sum_ag_eq_sum_plantTail [Fintype X] [Nonempty X] [DecidableEq X]
    (L : ℕ) (z : Fin (L + 1) → X) (hdist : distinctInitVec L z) (ψ : (X → X) → ℝ) :
    ∑ f ∈ Finset.univ.filter (fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ), ψ f =
      ((Fintype.card X : ℝ)⁻¹) ^ L * ∑ f' : X → X, ψ (plantTail L f' z) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let ag := Finset.univ.filter fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ
  have hsum : ∑ f' : X → X, ψ (plantTail L f' z) = (Fintype.card X : ℝ) ^ L * ∑ f ∈ ag, ψ f := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ag)
      (g := fun f' => plantTail L f' z)
      (fun f' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, plantTail_mem_agree L f' z hdist⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_congr rfl fun f' hf' => by rw [(Finset.mem_filter.mp hf').2],
      Finset.sum_const, nsmul_eq_mul,
      card_fiber_plantTail L z hdist f (Finset.mem_filter.mp hf).2]
    push_cast
    rfl
  rw [hsum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hX_pos.ne', one_pow, one_mul]

private noncomputable def distinctInitSet [Fintype X] (L : ℕ) :
    Finset (Fin (L + 1) → X) :=
  open scoped Classical in
  Finset.univ.filter (distinctInitVec L)

private theorem sum_distinctInit_eq_sum_ag [Fintype X] [DecidableEq X]
    (L : ℕ) (Ψ : (Fin (L + 1) → X) → (X → X) → ℝ) :
    ∑ p ∈ (badInitSet (X := X) L)ᶜ, Ψ (fun i => p.1^[i.val] p.2) p.1 =
      ∑ z ∈ distinctInitSet (X := X) L,
        ∑ f ∈ Finset.univ.filter (fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ),
          Ψ z f := by
  classical
  let Z := distinctInitSet (X := X) L
  rw [← Finset.sum_fiberwise_of_maps_to (s := (badInitSet (X := X) L)ᶜ) (t := Z)
    (g := fun p : (X → X) × X => fun i : Fin (L + 1) => p.1^[i.val] p.2)
    (fun p hp => by
      simp only [badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hdist : distinctInitVec L z := (Finset.mem_filter.mp hz).2
  refine Finset.sum_bij (fun p _ => p.1) (fun ⟨f, x0⟩ hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun f hf => ?_) (fun ⟨f, x0⟩ hp => by rw [(Finset.mem_filter.mp hp).2])
  · have hz' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have h1 : f^[i.val] x0 = z i.castSucc := congrFun hz' i.castSucc
    have h2 : f^[i.val + 1] x0 = z i.succ := congrFun hz' i.succ
    rw [← h1, ← h2, Function.iterate_succ_apply']
  · have h1 : p₁.2 = z 0 := by simpa using congrFun (Finset.mem_filter.mp hp₁).2 0
    have h2 : p₂.2 = z 0 := by simpa using congrFun (Finset.mem_filter.mp hp₂).2 0
    exact Prod.ext heq (h1.trans h2.symm)
  · have hiter := iterate_eq_of_chain f z (Finset.mem_filter.mp hf).2
    refine ⟨(f, z 0), Finset.mem_filter.mpr ⟨?_, funext hiter⟩, rfl⟩
    simp only [badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact fun a b hab => hdist ((hiter a.castSucc).symm.trans (hab.trans (hiter b.castSucc)))

private theorem card_badNew_le [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ) :
    ((badNewSet (X := X) m).card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
  classical
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let Z := distinctInitSet (X := X) m
  let Ψ (z : Fin (m + 1) → X) (f : X → X) : ℝ :=
    if (∀ i : Fin m, z (Fin.last m) ≠ z i.castSucc) ∧ f (z (Fin.last m)) ∈ Finset.univ.image z
    then 1 else 0
  have hle_sum : ((badNewSet (X := X) m).card : ℝ) ≤
      ∑ p ∈ (badInitSet (X := X) m)ᶜ, Ψ (fun i => p.1^[i.val] p.2) p.1 := by
    have hsub : badNewSet (X := X) m ⊆ (badInitSet (X := X) m)ᶜ := fun ⟨f, x0⟩ hp => by
      simp only [badNewSet, badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] at hp ⊢
      exact fun a b hab => Fin.castSucc_injective m (hp.1 (a₁ := a.castSucc) (a₂ := b.castSucc) hab)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun ⟨f, x0⟩ hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
        dsimp only [Ψ]
        split_ifs <;> norm_num)
    simp only [badNewSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hdist, i, hi⟩ := hp
    have hcond : (∀ j : Fin m, f^[Fin.last m] x0 ≠ f^[j.castSucc] x0) ∧
        f (f^[Fin.last m] x0) ∈ Finset.univ.image fun j : Fin (m + 1) => f^[j.val] x0 :=
      ⟨fun j hj => (Fin.castSucc_lt_last j).ne' (hdist (a₁ := Fin.last m) (a₂ := j.castSucc) hj),
       Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
         rw [Fin.val_last, ← Function.iterate_succ_apply' f m]
         exact hi.symm⟩⟩
    dsimp only [Ψ]
    rw [ite_eq_left hcond]
    norm_num
  have hfib (z : Fin (m + 1) → X) (hz : z ∈ Z) :
      ((Fintype.card X : ℝ)⁻¹) ^ m * ∑ f' : X → X, Ψ z (plantTail m f' z) ≤
        ((Fintype.card X : ℝ)⁻¹) ^ m *
          (((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hfresh : ∀ i : Fin m, z (Fin.last m) ≠ z i.castSucc
    · have heq : ∑ f' : X → X, Ψ z (plantTail m f' z) =
          ∑ f' : X → X, (if f' (z (Fin.last m)) ∈ Finset.univ.image z then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun f' _ => by
          dsimp only [Ψ]
          rw [plantTail_apply_of_notMem m f' z (z (Fin.last m)) hfresh]
          simp [hfresh]
      rw [heq]
      refine (sum_eval_mem_le (z (Fin.last m)) _).trans ?_
      gcongr
      exact_mod_cast (Finset.card_image_le (f := z)).trans_eq (Finset.card_fin (m + 1))
    · simp only [Ψ, hfresh, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ((badNewSet (X := X) m).card : ℝ)
      ≤ ∑ z ∈ Z, ((Fintype.card X : ℝ)⁻¹) ^ m * ∑ f' : X → X, Ψ z (plantTail m f' z) :=
        hle_sum.trans_eq ((sum_distinctInit_eq_sum_ag m Ψ).trans
          (Finset.sum_congr rfl fun z hz =>
            sum_ag_eq_sum_plantTail m z (Finset.mem_filter.mp hz).2 (Ψ z)))
    _ ≤ ∑ _z : Fin (m + 1) → X, ((Fintype.card X : ℝ)⁻¹) ^ m *
          (((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ)) :=
        (Finset.sum_le_sum hfib).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = ((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [hX_pos.ne']
        rw [pow_succ', mul_assoc, one_div, ← mul_pow, mul_inv_cancel₀ hX_pos.ne', one_pow, mul_one]

private theorem card_not_distinctInit_le [Fintype X] [DecidableEq X] [Nonempty X] :
    ∀ L : ℕ, ((badInitSet (X := X) L).card : ℝ) ≤
      ((L * (L - 1) / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X
  | 0 => by
    have h0 : badInitSet (X := X) 0 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hp => by
        simp [badInitSet, distinctInit, Function.Injective] at hp
    simp [h0]
  | 1 => by
    have h1 : badInitSet (X := X) 1 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hp => by
        simp [badInitSet, distinctInit, Function.Injective] at hp
    simp [h1]
  | m + 2 => by
    classical
    set L := m + 1
    have hsub : badInitSet (X := X) (L + 1) ⊆ badInitSet L ∪ badNewSet m := by
      intro ⟨f, x0⟩ hp
      simp only [badInitSet, badNewSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      by_cases hprev : distinctInit L f x0
      · right
        refine ⟨hprev, ?_⟩
        rw [distinctInit, Function.Injective] at hp
        push Not at hp
        obtain ⟨i, j, hij, hne⟩ := hp
        by_cases hi : i.val = L
        · exact ⟨⟨j.val, by omega⟩, hi ▸ hij⟩
        · by_cases hj : j.val = L
          · exact ⟨⟨i.val, by omega⟩, hj ▸ hij.symm⟩
          · have hfin : (⟨i.val, by omega⟩ : Fin L) = ⟨j.val, by omega⟩ := hprev hij
            have hval : i.val = j.val := congrArg (fun x : Fin L => x.val) hfin
            exact absurd (Fin.ext hval : i = j) hne
      · exact Or.inl hprev
    have hunion : ((badInitSet (X := X) (L + 1)).card : ℝ) ≤
        ((badInitSet (X := X) L).card : ℝ) + ((badNewSet (X := X) m).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have htri : (L * (L - 1) / 2 : ℕ) + L = (L + 1) * L / 2 := by
      have : L * (L - 1) + 2 * L = (L + 1) * L := by
        cases L with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
    calc _ ≤ ((badInitSet (X := X) L).card : ℝ) + ((badNewSet (X := X) m).card : ℝ) := hunion
      _ ≤ ((L * (L - 1) / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X +
            (L : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X :=
          add_le_add (card_not_distinctInit_le L) (card_badNew_le m)
      _ = (((L + 1) * L / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
          rw [← htri]
          push_cast
          ring

private theorem sum_distinctInit_le_sum_plantTail [Fintype X] [Nonempty X] [DecidableEq X]
    (L : ℕ) (φ : (X → X) → X → ℝ) (hφ : ∀ f y, 0 ≤ φ f y) :
    ∑ p ∈ (badInitSet (X := X) L)ᶜ, φ p.1 (p.1^[L] p.2) ≤
      ((Fintype.card X : ℝ)⁻¹) ^ L *
        ∑ z : Fin (L + 1) → X, ∑ f' : X → X, φ (plantTail L f' z) (z (Fin.last L)) := by
  classical
  have heq : ∑ p ∈ (badInitSet (X := X) L)ᶜ, φ p.1 (p.1^[L] p.2) =
      ∑ z ∈ distinctInitSet (X := X) L,
        ((Fintype.card X : ℝ)⁻¹) ^ L * ∑ f' : X → X, φ (plantTail L f' z) (z (Fin.last L)) := by
    refine (sum_distinctInit_eq_sum_ag L fun z f => φ f (z (Fin.last L))).trans
      (Finset.sum_congr rfl fun z hz =>
        sum_ag_eq_sum_plantTail L z (Finset.mem_filter.mp hz).2 fun f => φ f (z (Fin.last L)))
  rw [heq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => hφ _ _)
    (by positivity)

private theorem sum_plantTail_step [Fintype X] [Nonempty X] [DecidableEq X]
    {prog : X → ProbOracleComp (fun _ : X => X) Bool} {T_prog : ℕ}
    (hprog : ∀ y, (prog y).IsQueryBounded T_prog) (m : ℕ) :
    (Fintype.card X : ℝ)⁻¹ ^ (m + 2) *
      ∑ z : Fin (m + 2) → X, ∑ f : X → X,
        Pr[(prog (z (Fin.last (m + 1)))).run fun x => pure (plantTail (m + 1) f z x)] ≤
      (Fintype.card X : ℝ)⁻¹ ^ (m + 1) *
        ∑ t : Fin (m + 1) → X, ∑ f : X → X,
          Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)] +
        (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let e : X × (Fin (m + 1) → X) ≃ (Fin (m + 2) → X) := Fin.consEquiv fun _ => X
  have hsplit : ∑ z : Fin (m + 2) → X, ∑ f : X → X,
      Pr[(prog (z (Fin.last (m + 1)))).run fun x => pure (plantTail (m + 1) f z x)] =
      ∑ t : Fin (m + 1) → X, ∑ f : X → X, ∑ x : X,
        Pr[(prog (t (Fin.last m))).run fun q =>
          pure (Function.update (plantTail m f t) x (t 0) q)] := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => ?_)
    simp [e, plantTail]
  have hstep (t : Fin (m + 1) → X) (f : X → X) :
      ∑ x : X, Pr[(prog (t (Fin.last m))).run fun q =>
          pure (Function.update (plantTail m f t) x (t 0) q)] ≤
        (Fintype.card X : ℝ) *
          Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)] + (T_prog : ℝ) := by
    have hsens := pointUpdate_sensitivity_le (hprog (t (Fin.last m))) (plantTail m f t) (t 0)
    have hpt (x : X) :
        Pr[(prog (t (Fin.last m))).run fun q =>
            pure (Function.update (plantTail m f t) x (t 0) q)] ≤
          Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)] +
            |Pr[(prog (t (Fin.last m))).run fun q =>
                pure (Function.update (plantTail m f t) x (t 0) q)] -
              Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)]| := by
      linarith [le_abs_self
        (Pr[(prog (t (Fin.last m))).run fun q =>
            pure (Function.update (plantTail m f t) x (t 0) q)] -
          Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)])]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun f _ => hstep t f)
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hinv_pow : (Fintype.card X : ℝ) ^ (m + 1) * (Fintype.card X : ℝ)⁻¹ ^ (m + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hX_pos.ne', one_pow]
  have h1 : (Fintype.card X : ℝ)⁻¹ ^ (m + 2) * (Fintype.card X : ℝ) =
      (Fintype.card X : ℝ)⁻¹ ^ (m + 1) := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hX_pos.ne', mul_one]
  have h2 : (Fintype.card X : ℝ)⁻¹ ^ (m + 2) *
      ((Fintype.card X : ℝ) ^ Fintype.card X *
        ((Fintype.card X : ℝ) ^ (m + 1) * (T_prog : ℝ))) =
      (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
    rw [pow_succ' (Fintype.card X : ℝ)⁻¹ (m + 1), mul_assoc]
    have hperm : (Fintype.card X : ℝ)⁻¹ *
        ((Fintype.card X : ℝ)⁻¹ ^ (m + 1) *
          ((Fintype.card X : ℝ) ^ Fintype.card X *
            ((Fintype.card X : ℝ) ^ (m + 1) * (T_prog : ℝ)))) =
        ((Fintype.card X : ℝ) ^ (m + 1) * (Fintype.card X : ℝ)⁻¹ ^ (m + 1)) *
          ((T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X *
            (Fintype.card X : ℝ)⁻¹) := by ring
    rw [hperm, hinv_pow, one_mul, div_eq_mul_inv]
  rw [mul_add, ← mul_assoc, h1, h2]

private theorem sum_plantTail_le [Fintype X] [Nonempty X] [DecidableEq X]
    {prog : X → ProbOracleComp (fun _ : X => X) Bool} {T_prog : ℕ}
    (hprog : ∀ y, (prog y).IsQueryBounded T_prog) :
    ∀ m : ℕ,
      (Fintype.card X : ℝ)⁻¹ ^ (m + 1) *
        ∑ z : Fin (m + 1) → X, ∑ f : X → X,
          Pr[(prog (z (Fin.last m))).run fun x => pure (plantTail m f z x)] ≤
        (Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ f : X → X, Pr[(prog y).run fun x => pure (f x)] +
          (m : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ)
  | 0 => by
    let e : (Fin 1 → X) ≃ X :=
      ⟨fun z => z 0, fun y _ => y, fun z => funext fun i => by rw [Subsingleton.elim i 0],
        fun _ => rfl⟩
    simp only [zero_add, pow_one, plantTail, Fin.last_zero, Nat.cast_zero, zero_mul, zero_div,
      add_zero]
    exact le_of_eq <| congrArg ((Fintype.card X : ℝ)⁻¹ * ·) <|
      Equiv.sum_comp e fun y => ∑ f : X → X, Pr[(prog y).run fun x => pure (f x)]
  | m + 1 => by
    have hstep := sum_plantTail_step hprog m
    have hih := sum_plantTail_le hprog m
    linarith [show ((m + 1 : ℕ) : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X /
        (Fintype.card X : ℝ) =
        (m : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) +
          (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) by
      push_cast
      ring]

private theorem sum_unsaltedStepProg_le [Fintype X] [Nonempty X] [DecidableEq X]
    {k T : ℕ} (hk : 1 ≤ k) (B : X → ProbOracleComp (fun _ : X => X) X)
    (hB : ∀ y, (B y).IsQueryBounded T) :
    (Fintype.card X : ℝ)⁻¹ *
      ∑ y : X, ∑ f : X → X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)] ≤
      ((T + k : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
  have hcard : (Fintype.card (X → X) : ℝ) = (Fintype.card X : ℝ) ^ Fintype.card X := by simp
  let O0 : BitFixingOracle X X 0 :=
    { fixed := ∅, card_le := Nat.zero_le 0, vals := fun _ => Classical.choice ‹Nonempty X› }
  let B1 : X → ProbOracleComp (fun _ : X => X) X := fun y => B y >>= unsaltedChainM (k - 1)
  have hB1 : ∀ y, (B1 y).IsQueryBounded (T + (k - 1)) := fun y =>
    (hB y).bind fun x' => isQueryBounded_unsaltedChainM (k - 1) x'
  have hbf := bfrom_roPreimage_le O0 B1 hB1
  rw [Game.coe_succProbability, bfromGame, empty_bfrom_toPMF_eq_uniform, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal] at hbf
  have hprog_eq (f : X → X) (y : X) :
      Pr[(unsaltedStepProg k B y).run fun x => pure (f x)] =
        Pr[(B1 y >>= fun u => ProbOracleComp.query u >>= fun y' =>
          pure (decide (y' = y))).run fun x => pure (f x)] := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    simp [unsaltedStepProg, unsaltedChainM, B1, bind_assoc]
  have hrun_eq (f : X → X) :
      Pr[(roPreimageExp B1).run fun x => pure (f x)] =
        (Fintype.card X : ℝ)⁻¹ * ∑ y : X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)] := by
    unfold roPreimageExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, hprog_eq, ← Finset.mul_sum]
  simp_rw [hrun_eq, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard] at hbf
  have hlhs : ∑ f : X → X, ((Fintype.card X : ℝ) ^ Fintype.card X)⁻¹ *
      ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)]) =
      ((Fintype.card X : ℝ) ^ Fintype.card X)⁻¹ * ((Fintype.card X : ℝ)⁻¹ *
        ∑ y : X, ∑ f : X → X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)]) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hlhs, show 0 + (T + (k - 1)) + 1 = T + k by omega] at hbf
  have hmul := mul_le_mul_of_nonneg_left hbf (show 0 ≤ (Fintype.card X : ℝ) ^ Fintype.card X by
    positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  linarith [show (Fintype.card X : ℝ) ^ Fintype.card X * (((T + k : ℕ) : ℝ) / (Fintype.card X : ℝ))
      = ((T + k : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) by ring]

private theorem unsalted_chain_rollback_le [Fintype X] [Nonempty X] [DecidableEq X]
    {L k T : ℕ} (hk : 1 ≤ k) (B : X → ProbOracleComp (fun _ : X => X) X)
    (hB : ∀ y, (B y).IsQueryBounded T) :
    ∑ f : X → X, (uniformOracle X X f).toReal *
      ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        Pr[(unsaltedStepProg k B (f^[L] x0)).run fun x => pure (f x)]) ≤
      ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hcard : (Fintype.card (X → X) : ℝ) = (Fintype.card X : ℝ) ^ Fintype.card X := by simp
  let denom : ℝ := (Fintype.card X : ℝ) ^ Fintype.card X * (Fintype.card X : ℝ)
  have hrew : ∑ f : X → X, (uniformOracle X X f).toReal *
      ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        Pr[(unsaltedStepProg k B (f^[L] x0)).run fun x => pure (f x)]) =
      denom⁻¹ * ∑ p : (X → X) × X,
        Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)] := by
    rw [Fintype.sum_prod_type]
    simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x0 _ => ?_
    simp only [denom, mul_inv]
    ring
  have hsplit : ∑ p : (X → X) × X,
      Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)] ≤
      ((badInitSet (X := X) L).card : ℝ) +
        ∑ p ∈ (badInitSet (X := X) L)ᶜ,
          Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)] := by
    rw [← Finset.sum_add_sum_compl (badInitSet (X := X) L)]
    gcongr
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun p _ => by
      simpa only [Nat.cast_one] using Probability.PMF.toReal_apply_le_one _ _
  have hgood := mul_le_mul_of_nonneg_left
    (sum_distinctInit_le_sum_plantTail L
      (fun f y => Pr[(unsaltedStepProg k B y).run fun x => pure (f x)])
      (fun _ _ => ENNReal.toReal_nonneg))
    (show 0 ≤ (Fintype.card X : ℝ)⁻¹ by positivity)
  rw [← mul_assoc, ← pow_succ'] at hgood
  have hgood' := hgood.trans
    ((sum_plantTail_le (fun y => isQueryBounded_unsaltedStepProg hB y) L).trans
      (add_le_add (sum_unsaltedStepProg_le hk B hB) le_rfl))
  rw [hrew]
  calc denom⁻¹ * ∑ p : (X → X) × X,
          Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)]
      ≤ ((Fintype.card X : ℝ) ^ Fintype.card X)⁻¹ *
          ((Fintype.card X : ℝ)⁻¹ * ((badInitSet (X := X) L).card : ℝ) +
            (Fintype.card X : ℝ)⁻¹ * ∑ p ∈ (badInitSet (X := X) L)ᶜ,
              Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)]) := by
        rw [← mul_add, ← mul_assoc, ← mul_inv]
        exact mul_le_mul_of_nonneg_left hsplit (show 0 ≤ denom⁻¹ by positivity)
    _ ≤ ((Fintype.card X : ℝ) ^ Fintype.card X)⁻¹ *
          ((Fintype.card X : ℝ)⁻¹ *
            (((L * (L - 1) / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X) +
          (((T + k : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) +
            (L : ℝ) * ((T + k : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X /
              (Fintype.card X : ℝ))) := by
        gcongr
        exact card_not_distinctInit_le (X := X) L
    _ = ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
        push_cast
        field_simp [hX_pos.ne']
        ring

private theorem saltedCheck_run_eq {K X : Type} [DecidableEq K] [DecidableEq X]
    (a : K) (L k : ℕ) (B : K × X → ProbOracleComp (fun _ : K × X => X) X)
    (H : K × X → X) (f : X → X) (x0 : X) :
    Pr[(do
        let y ← saltedHashChainM a L x0
        let x' ← B (a, y)
        let y' ← saltedHashChainM a k x'
        return decide (y' = y)).run fun q => pure (plantSalt a H f q)] =
      Pr[(unsaltedStepProg k (fun y => restrictSalt H a (B (a, y))) (f^[L] x0)).run
        fun x => pure (f x)] := by
  have hchain (m : ℕ) (x : X) : saltedHashChain (plantSalt a H f) a m x = f^[m] x := by
    rw [saltedHashChain_eq_iterate]
    exact congrFun (congrArg (fun g => g^[m]) (funext fun y => by simp [plantSalt])) x
  simp only [unsaltedStepProg, run_bind, run_saltedHashChainM, run_unsaltedChainM,
    run_restrictSalt, hchain, run_pure, pure_bind]

end UnsaltedChain

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

private theorem bfrom_saltedHashChainRollback_good_salt {K X : Type}
    [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]
    {P L k T : ℕ} (hk : 1 ≤ k) (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (hB : ∀ c, (B c).IsQueryBounded T)
    {a : K} (hfree : ∀ x : X, (a, x) ∉ O.fixed) :
    let prog (x0 : X) : ProbOracleComp (fun _ : K × X => X) Bool := do
      let y ← saltedHashChainM a L x0
      let x' ← B (a, y)
      let y' ← saltedHashChainM a k x'
      return decide (y' = y)
    ∑ H : K × X → X, (O.toPMF H).toReal *
      ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(prog x0).run fun q => pure (H q)]) ≤
      ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  intro prog
  have hpmf_eq :
      ((O.toPMF.bind fun H0 => (uniformOracle X X).map fun f => plantSalt a H0 f).bind
        fun H => ProbComp.eval ((ProbOracleComp.sample ($ᵗ X) >>= prog).run fun q => pure (H q))) =
      (O.toPMF.bind fun H0 => (uniformOracle X X).bind fun f =>
        ProbComp.eval ((ProbOracleComp.sample ($ᵗ X) >>= prog).run
          fun q => pure (plantSalt a H0 f q))) := by
    simp only [PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
  have hrew := congrArg (fun μ : PMF Bool => Pr[μ]) hpmf_eq
  rw [toPMF_bind_plantSalt O a hfree] at hrew
  have hlhs : Pr[(O.toPMF.bind fun H =>
      ProbComp.eval ((ProbOracleComp.sample ($ᵗ X) >>= prog).run fun q => pure (H q)))] =
      ∑ H : K × X → X, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(prog x0).run fun q => pure (H q)]) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg ((O.toPMF H).toReal * ·) ?_
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  have hrhs : Pr[(O.toPMF.bind fun H0 => (uniformOracle X X).bind fun f =>
      ProbComp.eval ((ProbOracleComp.sample ($ᵗ X) >>= prog).run
        fun q => pure (plantSalt a H0 f q)))] =
      ∑ H0 : K × X → X, (O.toPMF H0).toReal *
        ∑ f : X → X, (uniformOracle X X f).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
            Pr[(prog x0).run fun q => pure (plantSalt a H0 f q)]) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H0 _ => congrArg ((O.toPMF H0).toReal * ·) ?_
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun f _ => congrArg ((uniformOracle X X f).toReal * ·) ?_
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  rw [← hlhs, hrew, hrhs]
  refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  dsimp only [prog]
  simp_rw [saltedCheck_run_eq a L k B H0]
  exact unsalted_chain_rollback_le hk (fun y => restrictSalt H0 a (B (a, y)))
    fun y => isQueryBounded_restrictSalt H0 a (hB (a, y))

private theorem bfrom_saltedHashChainRollback_eq_avg {K X : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]
    {P L k : ℕ} (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    (Game.succProbability (bfromGame O (saltedHashChainRollbackExp L k) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
        ∑ H : K × X → X, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(do
            let y ← saltedHashChainM a L x0
            let x' ← B (a, y)
            let y' ← saltedHashChainM a k x'
            return decide (y' = y)).run fun q => pure (H q)]) := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × X → X) :
      Pr[(saltedHashChainRollbackExp L k B).run fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
          (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(do
            let y ← saltedHashChainM a L x0
            let x' ← B (a, y)
            let y' ← saltedHashChainM a k x'
            return decide (y' = y)).run fun q => pure (H q)] := by
    unfold saltedHashChainRollbackExp
    simp only [run_bind, run_sample, run_saltedHashChainM, run_pure, pure_bind,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x' _ => congrArg (_ * ·) ?_))
    by_cases heq : saltedHashChain H a k x' = saltedHashChain H a L x0
    · simp [heq]
    · simp [heq]
  simp_rw [hrun, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => ?_
  ring_nf

/-- **BF-ROM Salted Hash-Chain Rollback Bound.** Against any `P`-bit-fixing oracle `O` on
`K x X -> X`, every `T`-query algorithm given a uniform salt `a <- K` and endpoint
`y = H^L(a, x0)` (for uniform `x0 <- X`) finds `x'` with `H^k(a, x') = y` (`1 <= k`) with
probability at most `P / |K| + (L * (L - 1) / 2 + (L + 1) * (T + k)) / |X|`. -/
public theorem bfrom_saltedHashChainRollback_le {K X : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]
    {P L k T : ℕ} (hk : 1 ≤ k) (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHashChainRollbackExp L k) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let badSalts : Finset K := O.fixed.image Prod.fst
  rw [bfrom_saltedHashChainRollback_eq_avg O B]
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
          ((if a ∈ badSalts then (1 : ℝ) else 0) +
            ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
        gcongr with a
        by_cases ha : a ∈ badSalts
        · rw [ite_eq_left ha]
          have h1 : ∑ H : K × X → X, (O.toPMF H).toReal *
              ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(do
                let y ← saltedHashChainM a L x0
                let x' ← B (a, y)
                let y' ← saltedHashChainM a k x'
                return decide (y' = y)).run fun q => pure (H q)]) ≤ 1 := by
            refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (by
              calc _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x0 : X, (1 : ℝ) := by
                    gcongr with x0
                    exact Probability.PMF.toReal_apply_le_one _ _
                _ = 1 := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := X))])
              ENNReal.toReal_nonneg).trans_eq (by simp [Probability.PMF.sum_toReal])
          exact h1.trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right ha, zero_add]
          exact bfrom_saltedHashChainRollback_good_salt hk O B hB
            fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)
    _ = (badSalts.card : ℝ) / (Fintype.card K : ℝ) +
          ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul, inv_mul_eq_div]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

/-- **BF-ROM Salted Hash-Chain Inversion Bound.** Specialization to `k = L` (`1 <= L`). -/
public theorem bfrom_saltedHashChainInv_le {K X : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]
    {P L T : ℕ} (hL : 1 ≤ L) (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHashChainInvExp L) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((L * (L - 1) / 2 + (L + 1) * (T + L) : ℕ) : ℝ) / (Fintype.card X : ℝ) :=
  bfrom_saltedHashChainRollback_le hL O B hB

/-- **AI-ROM Salted Hash-Chain Rollback Bound.** Valid for all real `slack`. -/
public theorem airom_saltedHashChainRollback_le {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L k T P : ℕ} (hk : 1 ≤ k) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · unfold saltedHashChainRollbackGame
    exact airom_to_bfrom_search_of_le (saltedHashChainRollbackExp L k)
      (fun _ hB => isQueryBounded_saltedHashChainRollbackExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedHashChainRollback_le hk O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card K : ℝ) +
          ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
      positivity
    linarith

/-- **AI-ROM Salted Hash-Chain Rollback Bound (Factor-2 Regime).** When
`(S + slack) * (T + L + k) <= P`, the multiplicative loss is at most `2` (for all real `slack`).
-/
public theorem airom_saltedHashChainRollback_le_two {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L k T P : ℕ} (hk : 1 ≤ k) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · have hbf : (bfromMaxSucc (K × X) X P T (saltedHashChainRollbackExp L k) : ℝ) ≤
        (P : ℝ) / (Fintype.card K : ℝ) +
          ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
      let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
        ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ≥0) / (Fintype.card X : ℝ≥0)
      have hle : bfromMaxSucc (K × X) X P T (saltedHashChainRollbackExp L k) ≤ bound :=
        bfromMaxSucc_le fun O B hB => by
          rw [← NNReal.coe_le_coe]
          simpa [bound] using bfrom_saltedHashChainRollback_le hk O B hB
      simpa [bound] using NNReal.coe_le_coe.mpr hle
    unfold saltedHashChainRollbackGame
    exact (airom_to_bfrom_search_two (saltedHashChainRollbackExp L k)
      (fun _ hB => isQueryBounded_saltedHashChainRollbackExp hB) A hA hslack hregime).trans
      (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)
  · have h1 : (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hnn : 0 ≤ 2 * ((P : ℝ) / (Fintype.card K : ℝ) +
        ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
      positivity
    linarith

/-- **AI-ROM Salted Hash-Chain Inversion Bound.** Specialization to `k = L` (`1 <= L`). -/
public theorem airom_saltedHashChainInv_le {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L T P : ℕ} (hL : 1 ≤ L) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedHashChainInvGame L A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + L : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + L) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedHashChainRollback_le hL A hA hP slack

/-- **AI-ROM Salted Hash-Chain Inversion Bound (Factor-2 Regime).** Specialization to `k = L`
(`1 <= L`). -/
public theorem airom_saltedHashChainInv_le_two {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L T P : ℕ} (hL : 1 ≤ L) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + L + L : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHashChainInvGame L A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + L) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedHashChainRollback_le_two hL A hA slack hregime

/-- **Asymptotic `AI-ROM` Salted Hash-Chain Rollback Resistance.** Negligible for polynomially
bounded `(S, T, L, k)` whenever eventually `1 <= k n`, `2 ^ n <= |K n|`, and `2 ^ n <= |X n|`. -/
public theorem negligible_airom_saltedHashChainRollback {K X : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {S T L k : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hL : PolynomiallyBounded L) (hk_poly : PolynomiallyBounded k)
    (hk_pos : ∀ᶠ n in Filter.atTop, 1 ≤ k n)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hcardX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × X n) (X n) (S n) (K n × X n) (X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHashChainRollbackGame (L n) (k n) (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + L n + k n)
  let Q : ℕ → ℕ := fun n => P n + (L n * L n + (L n + 1) * (T n + k n))
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul ((hT.add hL).add hk_poly)).add
      ((hL.mul hL).add ((hL.add (.const 1)).mul (hT.add hk_poly)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedHashChainRollbackGame (L n) (k n) (A n)) : ℝ) ≤
        2 * ((Q n : ℝ) / (2 : ℝ) ^ n) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hk_pos, hcardK, hcardX] with n hkn hKn hXn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + L n + k n : ℕ) : ℝ) ≤ (P n : ℝ) :=
      le_of_eq (by
        dsimp only [P]
        push_cast
        ring)
    have hb := airom_saltedHashChainRollback_le_two (L := L n) (P := P n) hkn (A n) (hA n)
      ((n + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
    have hnat : L n * (L n - 1) / 2 ≤ L n * L n :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hsum : (P n : ℝ) / (Fintype.card (K n) : ℝ) +
        ((L n * (L n - 1) / 2 + (L n + 1) * (T n + k n) : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) ≤
        (Q n : ℝ) / (2 : ℝ) ^ n := by
      calc _ ≤ (P n : ℝ) / (2 : ℝ) ^ n +
              ((L n * L n + (L n + 1) * (T n + k n) : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
        _ = (Q n : ℝ) / (2 : ℝ) ^ n := by
            rw [← add_div]
            simp only [Q]
            push_cast
            ring
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted Hash-Chain Inversion Resistance.** Specialization to `k = L`. -/
public theorem negligible_airom_saltedHashChainInv {K X : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {S T L : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hL : PolynomiallyBounded L) (hL_pos : ∀ᶠ n in Filter.atTop, 1 ≤ L n)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hcardX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × X n) (X n) (S n) (K n × X n) (X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHashChainInvGame (L n) (A n))) :=
  negligible_airom_saltedHashChainRollback hS hT hL hL hL_pos hcardK hcardX A hA

/-! ### Unsalted Separation -/

/-- Zero-query unsalted hash-chain rollback adversary (`K = Unit`): stores an `f^[k]`-preimage
lookup table when `|X| ^ |X| <= 2 ^ S`. -/
@[expose] public noncomputable def unsaltedHashChainAdversary {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) {S : ℕ} (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    AIROMAdversary (Unit × X) X S (Unit × X) X :=
  open scoped Classical in
  let hcard : Fintype.card (X → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (X → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let tbl (H : Unit × X → X) : X → X :=
    Function.extend (saltedHashChain H () k) id fun _ => Classical.choice ‹Nonempty X›
  { preprocess := fun H => emb (tbl H)
    online := fun σ c => pure (Function.invFun emb σ c.2) }

/-- `unsaltedHashChainAdversary` makes zero oracle queries. -/
public theorem isQueryBounded_unsaltedHashChainAdversary {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) {S : ℕ} (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    (unsaltedHashChainAdversary k hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted rollback break.** Without salt (`K = Unit`), whenever `k <= L` and
`|X| ^ |X| <= 2 ^ S`, `unsaltedHashChainAdversary k hS` wins with exact probability `1`. -/
public theorem succProbability_unsaltedHashChainRollback_eq_one {X : Type} [Fintype X] [Nonempty X]
    {L k S : ℕ} (hkL : k ≤ L) (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    Game.succProbability (saltedHashChainRollbackGame L k
      (unsaltedHashChainAdversary k hS)) = 1 := by
  classical
  have hcard : Fintype.card (X → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (X → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : saltedHashChainRollbackGame L k (unsaltedHashChainAdversary k hS) =
      PMF.pure true := by
    unfold saltedHashChainRollbackGame airomGame saltedHashChainRollbackExp
      unsaltedHashChainAdversary
    simp only [run_bind, run_sample, run_saltedHashChainM, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    have hex : ∃ x : X, saltedHashChain H () k x = saltedHashChain H () L x0 :=
      ⟨saltedHashChain H () (L - k) x0, by
        rw [← saltedHashChain_add, Nat.add_sub_cancel' hkL]⟩
    change PMF.pure (decide (saltedHashChain H () k
      (Function.invFun emb (emb (Function.extend (saltedHashChain H () k) id
        fun _ => Classical.choice ‹Nonempty X›)) (saltedHashChain H () L x0)) =
      saltedHashChain H () L x0)) = PMF.pure true
    rw [Function.leftInverse_invFun emb.injective, Function.extend_def, dite_eq_left hex,
      id_eq, Classical.choose_spec hex]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted end-to-end inversion break.** Specialization to `k = L`. -/
public theorem succProbability_unsaltedHashChainInv_eq_one {X : Type} [Fintype X] [Nonempty X]
    {L S : ℕ} (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    Game.succProbability (saltedHashChainInvGame L (unsaltedHashChainAdversary L hS)) = 1 :=
  succProbability_unsaltedHashChainRollback_eq_one le_rfl hS

/-- **Salted vs. Unsalted Hash-Chain Separation.** On `X = BitString 8`, `L = 2`, and `S = 2048`:
the unsalted (`K = Unit`) zero-query adversary wins `saltedHashChainInvGame 2` with exact
probability `1`, whereas every `(2048, 1)`-`AI-ROM` adversary against the salted chain with
`K = BitString 20` succeeds with probability strictly less than `1 / 4`. -/
public theorem salted_vs_unsalted_hashchain_separation :
    (∃ (hS : Fintype.card (BitString 8) ^ Fintype.card (BitString 8) ≤ 2 ^ 2048),
      (unsaltedHashChainAdversary 2 hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedHashChainInvGame 2 (unsaltedHashChainAdversary 2 hS)) = 1) ∧
    (∀ (A : AIROMAdversary (BitString 20 × BitString 8) (BitString 8) 2048
        (BitString 20 × BitString 8) (BitString 8)),
      A.IsQueryBounded 1 →
      (Game.succProbability (saltedHashChainInvGame 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 8) ^ Fintype.card (BitString 8) ≤ 2 ^ 2048 := by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [show (2 ^ 8) ^ (2 ^ 8) = 2 ^ (8 * 2 ^ 8) from (pow_mul 2 8 (2 ^ 8)).symm]
      exact pow_le_pow_right₀ (by decide) (by norm_num)
    exact ⟨hS, isQueryBounded_unsaltedHashChainAdversary 2 hS,
      succProbability_unsaltedHashChainInv_eq_one hS⟩
  · intro A hA
    have h := airom_saltedHashChainInv_le_two (L := 2) (P := 10260) (by decide) A hA 4
      (by norm_num)
    have hK_card : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hX_card : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, hX_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Fin 16) (Fin 16) 0)
      (saltedHashChainRollbackExp 2 1) fun p => pure p.2) : ℝ) ≤ 1 / 2 :=
  (bfrom_saltedHashChainRollback_le (by decide) _ _ fun _ => .pure _ 0).trans (by norm_num)

private example :
    Game.succProbability (saltedHashChainInvGame 2
      (unsaltedHashChainAdversary (X := Fin 2) 2 (S := 2) (by decide))) = 1 :=
  succProbability_unsaltedHashChainInv_eq_one _

end Cslib.Crypto.AIROM.SaltedHashChain
