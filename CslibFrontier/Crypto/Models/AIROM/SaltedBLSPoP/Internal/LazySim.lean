/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyPlant
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Single-Good-Salt Lazy-to-Eager Planting Bridge for Salted PoP-BLS

Internal helper module proving `goodSalt_blsPop_le_sim`: on any good salt slice `a` with uniform
`H(a, .) : M + G1 -> G0`, the adaptive `q`-signing-query multi-signature forgery probability with
PoP verification is bounded by
`((q + 1) * (2 * T + 1) + k) / |G0|` plus the sum over `idx : Fin ((q + 1) * (T + 1))` of the
trapdoor-free co-CDH simulation probability `saltedBLSPoPSimLoop`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal NNReal Probability

section Compile

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Internal query tag distinguishing non-sign message hashes (`inl (false, m)`), signing-oracle
message hashes (`inl (true, m)`), and cosigner PoP hashes (`inr pk`). -/
public abbrev PopQ (M G₁ : Type) : Type := (Bool × M) ⊕ G₁

/-- Forget the signing-oracle tag on a `PopQ` query. -/
@[expose] public def collapsePopQ : PopQ M G₁ → M ⊕ G₁
  | .inl (_, m) => .inl m
  | .inr pk => .inr pk

/-- Route an adversary query on salt `a` to `PopQ`, fixing `(a, inr pk1)` to `hStar` and other
salts to `H0`. -/
@[expose] public def routePopQ [DecidableEq Salt] [DecidableEq G₁]
    (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) :
    Salt × (M ⊕ G₁) → ProbOracleComp (fun _ : PopQ M G₁ => G₀) G₀
  | (a', .inl m) =>
    if a' ≠ a then pure (H0 (a', .inl m)) else ProbOracleComp.query (.inl (false, m))
  | (a', .inr pk) =>
    if a' ≠ a then pure (H0 (a', .inr pk))
    else if pk = pk₁ then pure hStar
    else ProbOracleComp.query (.inr pk)

/-- Check cosigner PoP pairing equations via `routePopQ`. -/
@[expose] public def checkPoPsQ [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (pops : G₁ → G₀) :
    List G₁ → ProbOracleComp (fun _ : PopQ M G₁ => G₀) Bool
  | [] => pure true
  | pk :: rest => do
    let h ← routePopQ a pk₁ H0 hStar (a, .inr pk)
    let restOk ← checkPoPsQ pair g₁ a pk₁ H0 hStar pops rest
    return decide (pair (pops pk) g₁ = pair h pk) && restOk

/-- Compiled multi-signature loop over `PopQ` returning `some m` on a valid forgery on `m`. -/
@[expose] public noncomputable def compileBLSLoopOpt [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ℕ → List M → Option (State × G₀) → ProbOracleComp (fun _ : PopQ M G₁ => G₀) (Option M)
  | rem, log, st => do
    let pk₁ := sk • g₁
    let resp ← ProbOracleComp.simulate (routePopQ a pk₁ H0 hStar) (B ⟨pk₁, sk • hStar, a, st⟩)
    match resp with
    | .forge m signers sig pops =>
      let y ← ProbOracleComp.query (.inl (false, m))
      let baseOk := decide (m ∉ log ∧ sig.salt = a ∧ pk₁ ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum)
      if baseOk then
        let ok ← checkPoPsQ pair g₁ a pk₁ H0 hStar pops (signers.erase pk₁)
        return if ok then some m else none
      else return none
    | .sign m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let y ← ProbOracleComp.query (.inl (true, m))
        compileBLSLoopOpt pair g₁ k sk a H0 hStar B rem' (m :: log) (some (st', sk • y))

/-- Cost counting non-sign message hash queries `inl (false, _)`. -/
@[expose] public def isROSigCost : PopQ M G₁ → ℕ
  | .inl (false, _) => 1
  | _ => 0

/-- Cost counting cosigner PoP queries `inr _`. -/
@[expose] public def isPopQCost : PopQ M G₁ → ℕ
  | .inr _ => 1
  | .inl _ => 0

omit [AddCommGroup G₀] [AddCommGroup G₁] in
/-- `routePopQ` performs at most one oracle call under any cost bounded by `1`. -/
public theorem isCostBounded_routePopQ [DecidableEq Salt] [DecidableEq G₁]
    (cost : PopQ M G₁ → ℕ) (h1 : ∀ q, cost q ≤ 1)
    (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (x : Salt × (M ⊕ G₁)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (routePopQ a pk₁ H0 hStar x) 1 := by
  rcases x with ⟨a', m | pk⟩
  · dsimp only [routePopQ]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    · exact (ProbOracleComp.isCostBounded_query cost (.inl (false, m))).mono (h1 _)
  · dsimp only [routePopQ]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    · exact (ProbOracleComp.isCostBounded_query cost (.inr pk)).mono (h1 _)

private theorem isCostBounded_checkPoPsQ_pop [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (pops : G₁ → G₀) :
    ∀ pks : List G₁,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isPopQCost)
        (checkPoPsQ pair g₁ a pk₁ H0 hStar pops pks) pks.length
  | [] => .pure true 0
  | pk :: rest => by
    unfold checkPoPsQ
    refine ((isCostBounded_routePopQ isPopQCost (fun q => by cases q <;> simp [isPopQCost])
      a pk₁ H0 hStar (a, .inr pk)).bind fun _ =>
      (isCostBounded_checkPoPsQ_pop pair g₁ a pk₁ H0 hStar pops rest).bind (m := 0) fun _ =>
        .pure _ 0).mono (by
          simp only [List.length_cons]
          omega)

/-- `checkPoPsQ` performs zero non-sign message hash queries. -/
public theorem isCostBounded_checkPoPsQ_ro [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (pops : G₁ → G₀) :
    ∀ pks : List G₁,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isROSigCost)
        (checkPoPsQ pair g₁ a pk₁ H0 hStar pops pks) 0
  | [] => .pure true 0
  | pk :: rest => by
    unfold checkPoPsQ
    have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isROSigCost)
        (routePopQ a pk₁ H0 hStar (a, .inr pk)) 0 := by
      dsimp only [routePopQ]
      split_ifs
      · exact .pure _ 0
      · exact .pure _ 0
      · exact (ProbOracleComp.isCostBounded_query isROSigCost (.inr pk)).mono
          (by simp [isROSigCost])
    exact hq.bind fun _ =>
      (isCostBounded_checkPoPsQ_ro pair g₁ a pk₁ H0 hStar pops rest).bind (m := 0) fun _ =>
        .pure _ 0

/-- `compileBLSLoopOpt` makes at most `(rem + 1) * T + k` cosigner PoP queries. -/
public theorem isCostBounded_compile_pop [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isPopQCost)
        (compileBLSLoopOpt pair g₁ k sk a H0 hStar B rem log st) ((rem + 1) * T + k)
  | rem, log, st => by
    unfold compileBLSLoopOpt
    have hrun := ProbOracleComp.isCostBounded_simulate (isCostBounded_routePopQ isPopQCost
      (fun q => by cases q <;> simp [isPopQCost]) a (sk • g₁) H0 hStar)
      (hB ⟨sk • g₁, sk • hStar, a, st⟩)
    refine (hrun.bind (m := rem * T + k) fun resp => ?_).mono (by
      have heq : T + (rem * T + k) = (rem + 1) * T + k := by ring
      exact heq.le)
    cases resp with
    | forge m signers sig pops =>
      refine ((ProbOracleComp.isCostBounded_query isPopQCost (.inl (false, m))).mono
        (by simp [isPopQCost])).bind fun y => ?_
      dsimp only
      split_ifs with hbase
      · simp only [decide_eq_true_eq] at hbase
        refine ((isCostBounded_checkPoPsQ_pop pair g₁ a (sk • g₁) H0 hStar pops
          (signers.erase (sk • g₁))).bind (m := 0) fun _ => .pure _ 0).mono ?_
        have h := List.length_erase_of_mem hbase.2.2.1
        omega
      · exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
    | sign m st' =>
      cases rem with
      | zero => exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
      | succ rem' =>
        have h := (ProbOracleComp.isCostBounded_query isPopQCost (.inl (true, m))).bind
          (m := (rem' + 1) * T + k) fun y =>
          isCostBounded_compile_pop pair g₁ k sk a H0 hStar hB rem' (m :: log)
            (some (st', sk • y))
        rw [show isPopQCost (.inl (true, m)) + ((rem' + 1) * T + k) = (rem' + 1) * T + k
          from zero_add _] at h
        exact h

/-- `compileBLSLoopOpt` makes at most `(rem + 1) * (T + 1)` non-sign message queries. -/
public theorem isCostBounded_compile_ro [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isROSigCost)
        (compileBLSLoopOpt pair g₁ k sk a H0 hStar B rem log st) ((rem + 1) * (T + 1))
  | rem, log, st => by
    unfold compileBLSLoopOpt
    have hrun := ProbOracleComp.isCostBounded_simulate (isCostBounded_routePopQ isROSigCost
      (fun q => by
        cases q with
        | inl p =>
          rcases p with ⟨b, _⟩
          cases b <;> simp [isROSigCost]
        | inr _ => simp [isROSigCost])
      a (sk • g₁) H0 hStar) (hB ⟨sk • g₁, sk • hStar, a, st⟩)
    refine (hrun.bind (m := 1 + rem * (T + 1)) fun resp => ?_).mono (by
      have heq : T + (1 + rem * (T + 1)) = (rem + 1) * (T + 1) := by ring
      exact heq.le)
    cases resp with
    | forge m signers sig pops =>
      refine ((ProbOracleComp.isCostBounded_query isROSigCost (.inl (false, m))).mono
        (by simp [isROSigCost])).bind fun y => ?_
      dsimp only
      split_ifs
      · exact ((isCostBounded_checkPoPsQ_ro pair g₁ a (sk • g₁) H0 hStar pops
          (signers.erase (sk • g₁))).bind (m := 0) fun _ => .pure _ 0).mono (Nat.zero_le _)
      · exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
    | sign m st' =>
      cases rem with
      | zero => exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
      | succ rem' =>
        have h := (ProbOracleComp.isCostBounded_query isROSigCost (.inl (true, m))).bind
          (m := (rem' + 1) * (T + 1)) fun y =>
          isCostBounded_compile_ro pair g₁ k sk a H0 hStar hB rem' (m :: log)
            (some (st', sk • y))
        rw [show isROSigCost (.inl (true, m)) + (rem' + 1) * (T + 1) = (rem' + 1) * (T + 1)
          from zero_add _] at h
        exact h.mono (Nat.le_add_left _ 1)

/-- Internal slice-planting helper overriding salt slice `a` of `H0` with `h`. -/
@[expose] public def blsPlantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) : Salt × M → X :=
  fun p => if p.1 = a then h p.2 else H0 p

private theorem run_checkPoPsQ_eq [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀) (pops : G₁ → G₀) :
    ∀ pks : List G₁,
      ProbComp.eval ((checkPoPsQ pair g₁ a (sk • g₁) H0 (h (.inr (sk • g₁))) pops pks).run
          fun q => pure (h (collapsePopQ q))) =
        ProbComp.eval ((checkPoPs pair g₁ a pops pks).run
          fun x => pure (blsPlantSlice a H0 h x))
  | [] => rfl
  | pk :: rest => by
    have ih := run_checkPoPsQ_eq pair g₁ sk a H0 h pops rest
    rw [checkPoPsQ, checkPoPs, run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    have hq : ProbComp.eval ((routePopQ a (sk • g₁) H0 (h (.inr (sk • g₁))) (a, .inr pk)).run
        fun q => pure (h (collapsePopQ q))) = PMF.pure (h (.inr pk)) := by
      dsimp only [routePopQ]
      by_cases hpk : pk = sk • g₁ <;> simp [hpk, collapsePopQ]
    rw [hq, run_query,
      show blsPlantSlice a H0 h (a, .inr pk) = h (.inr pk) by simp [blsPlantSlice],
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind]
    simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ih]

/-- Running `compileBLSLoopOpt` on `collapsePopQ` agrees with `blsMultiSigLoop` on
`blsPlantSlice`. -/
public theorem run_compileBLSLoopOpt_eq [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      ProbComp.eval ((Option.isSome <$>
          compileBLSLoopOpt pair g₁ k sk a H0 (h (.inr (sk • g₁))) B rem log st).run
          fun q => pure (h (collapsePopQ q))) =
        ProbComp.eval ((blsMultiSigLoop true pair g₁ k sk a (sk • h (.inr (sk • g₁))) B
          rem log st).run fun x => pure (blsPlantSlice a H0 h x))
  | rem, log, st => by
    have hB_eq (st0 : Option (State × G₀)) :
        (ProbOracleComp.simulate (routePopQ a (sk • g₁) H0 (h (.inr (sk • g₁))))
            (B ⟨sk • g₁, sk • h (.inr (sk • g₁)), a, st0⟩)).run
            (fun q => pure (h (collapsePopQ q))) =
          (B ⟨sk • g₁, sk • h (.inr (sk • g₁)), a, st0⟩).run
            (fun x => pure (blsPlantSlice a H0 h x)) := by
      rw [ProbOracleComp.run_simulate]
      congr 1
      funext ⟨a', q⟩
      cases q with
      | inl m => by_cases ha : a' = a <;> simp [routePopQ, blsPlantSlice, collapsePopQ, ha]
      | inr pk =>
        by_cases ha : a' = a <;> by_cases hpk : pk = sk • g₁ <;>
          simp [routePopQ, blsPlantSlice, collapsePopQ, ha, hpk]
    rw [compileBLSLoopOpt, blsMultiSigLoop]
    simp only [map_bind, run_bind, ProbComp.eval_bind, hB_eq]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | forge m signers sig pops =>
      simp only [map_bind, run_bind, run_query, blsPlantSlice, ↓reduceIte, Bool.and_true,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        show collapsePopQ (.inl (false, m)) = (Sum.inl m : M ⊕ G₁) from rfl]
      by_cases hbase : m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
          signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair (h (.inl m)) signers.sum
      · simp only [decide_eq_true hbase, ↓reduceIte, run_map, ProbComp.eval_map, run_bind,
          ProbComp.eval_bind, run_pure, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          run_checkPoPsQ_eq pair g₁ sk a H0 h pops (signers.erase (sk • g₁))]
        rw [show (fun a : Bool => PMF.pure (Option.isSome (if a = true then some m else none))) =
            PMF.pure from funext fun a => by cases a <;> rfl, PMF.bind_pure]
        rfl
      · simp [decide_eq_false hbase, run_pure, ProbComp.eval_pure]
    | sign m st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        simp only [map_bind, run_bind, run_query, blsPlantSlice, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact run_compileBLSLoopOpt_eq pair g₁ k sk a H0 h B rem' (m :: log)
          (some (st', sk • h (.inl m)))

end Compile

/-! ### Tracked Lazy Handler and `roList` Invariant -/

section TrackPlant

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- State tracked by `blsTrackPlant` during lazy planting. -/
public structure BLSPlantState (M G₁ G₀ : Type) where
  /-- Lazy RO cache for salt `a`. -/
  cache : RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀)
  /-- Ordered list of fresh non-sign message queries on salt `a`. -/
  roList : List M
  /-- Messages submitted to the signing oracle. -/
  signed : List M
  /-- Planted message and value, once `roList.length = targetIdx`. -/
  planted : Option (M × G₀)
  /-- Whether the planted message was subsequently queried to the signing oracle. -/
  aborted : Bool

/-- Lazy handler tracking non-sign message queries and planting `dY` at `targetIdx`. -/
@[expose] public noncomputable def blsTrackPlant [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) :
    PopQ M G₁ → StateT (BLSPlantState M G₁ G₀) PMF G₀
  | .inl (false, m), st =>
    match st.cache (.inl m) with
    | some v => PMF.pure (v, st)
    | none =>
      if st.planted.isNone ∧ st.roList.length = targetIdx then
        dY.map fun v =>
          (v, ⟨Function.update st.cache (.inl m) (some v), st.roList ++ [m], st.signed,
            some (m, v), st.aborted⟩)
      else
        (PMF.uniformOfFintype G₀).map fun v =>
          (v, ⟨Function.update st.cache (.inl m) (some v), st.roList ++ [m], st.signed,
            st.planted, st.aborted⟩)
  | .inl (true, m), st =>
    let ab := st.aborted || (st.planted.map Prod.fst == some m)
    match st.cache (.inl m) with
    | some v => PMF.pure (v, { st with signed := m :: st.signed, aborted := ab })
    | none => (PMF.uniformOfFintype G₀).map fun v =>
        (v, ⟨Function.update st.cache (.inl m) (some v), st.roList, m :: st.signed,
          st.planted, ab⟩)
  | .inr pk, st =>
    match st.cache (.inr pk) with
    | some v => PMF.pure (v, st)
    | none => (popDistNZ M G₁ G₀ (.inr pk)).map fun v =>
        (v, ⟨Function.update st.cache (.inr pk) (some v), st.roList, st.signed,
          st.planted, st.aborted⟩)

/-- Single-step invariant linking `roList`, `signed`, `cache`, `planted`, and `aborted`. -/
@[expose] public def PlantInv (targetIdx : ℕ) (st : BLSPlantState M G₁ G₀) : Prop :=
  (∀ m, (st.cache (.inl m)).isSome → m ∈ st.roList ∨ m ∈ st.signed) ∧
  (∀ m, m ∈ st.roList → (st.cache (.inl m)).isSome) ∧
  (∀ m v, st.planted = some (m, v) → st.cache (.inl m) = some v ∧ m ∈ st.roList ∧
    st.roList[targetIdx]? = some m) ∧
  (st.planted.isNone ↔ st.roList.length ≤ targetIdx) ∧
  (∀ m, st.roList[targetIdx]? = some m → ∃ v, st.planted = some (m, v)) ∧
  (st.aborted = true → ∃ m v, st.planted = some (m, v) ∧ m ∈ st.signed)

private theorem getElem?_append_mono {α : Type} (l : List α) (m : α) {i : ℕ} {x : α}
    (h : l[i]? = some x) : (l ++ [m])[i]? = some x := by
  have hlt : i < l.length := by
    by_contra hge
    push Not at hge
    simp [List.getElem?_eq_none hge] at h
  simpa [List.getElem?_append_left hlt] using h

omit [AddCommGroup G₀] [AddCommGroup G₁] in
private theorem blsTrackPlant_ro_none_inv [DecidableEq M] [DecidableEq G₁]
    (targetIdx : ℕ) (m : M) (u : G₀) (st : BLSPlantState M G₁ G₀)
    (hc : st.cache (.inl m) = none) (hinv : PlantInv targetIdx st) :
    let pl := if st.planted.isNone ∧ st.roList.length = targetIdx then some (m, u) else st.planted
    PlantInv targetIdx
      ⟨Function.update st.cache (.inl m) (some u), st.roList ++ [m], st.signed, pl,
        st.aborted⟩ := by
  obtain ⟨hcs, hrc, hpl, hlen, hidx, hab⟩ := hinv
  have hne_upd {x : M} (hxm : x ≠ m) :
      Function.update st.cache (.inl m) (some u) (.inl x) = st.cache (.inl x) :=
    Function.update_of_ne (by simp [hxm]) _ _
  have hnotro : m ∉ st.roList := fun hm => by simpa [hc] using hrc m hm
  have hcs' : ∀ x, (Function.update st.cache (.inl m) (some u) (.inl x)).isSome →
      x ∈ st.roList ++ [m] ∨ x ∈ st.signed := fun x hx =>
    (em (x = m)).elim (fun h => Or.inl (by simp [h])) fun hxm =>
      (hcs x (by simpa [hne_upd hxm] using hx)).imp_left (List.mem_append_left _)
  have hrc' : ∀ x ∈ st.roList ++ [m],
      (Function.update st.cache (.inl m) (some u) (.inl x)).isSome := fun x hx =>
    (List.mem_append.mp hx).elim
      (fun hxl => by
        simpa [hne_upd fun h => hnotro (h ▸ hxl)] using hrc x hxl)
      (fun hxr => by simp [List.mem_singleton.mp hxr])
  by_cases hhit : st.planted.isNone ∧ st.roList.length = targetIdx
  · simp only [hhit, and_self, ↓reduceIte]
    refine ⟨hcs', hrc', fun x w hpw => ?_, by simp [hhit.2], fun x hx => ?_, fun ha => ?_⟩
    · cases hpw
      simp [hhit.2]
    · rw [List.getElem?_append_right (le_of_eq hhit.2), hhit.2] at hx
      exact ⟨u, by simpa using hx⟩
    · obtain ⟨_, _, hpw, _⟩ := hab ha
      simp [hpw] at hhit
  · simp only [hhit, ↓reduceIte]
    refine ⟨hcs', hrc', fun x w hpw => ?_, ?_, fun x hx => ?_, hab⟩
    · obtain ⟨hcx, hxro, hxi⟩ := hpl x w hpw
      exact ⟨by simpa [hne_upd fun h => hnotro (h ▸ hxro)] using hcx,
        List.mem_append_left _ hxro, getElem?_append_mono st.roList m hxi⟩
    · cases hp0 : st.planted with
      | none =>
        have hlt := lt_of_le_of_ne (hlen.mp (by simp [hp0])) fun heq => hhit ⟨by simp [hp0], heq⟩
        simpa using Nat.succ_le_of_lt hlt
      | some _ =>
        have := hlen.not.mp (by simp [hp0])
        simp
        omega
    · cases hp0 : st.planted with
      | none =>
        have := hlen.mp (by simp [hp0])
        have : st.roList.length ≠ targetIdx := fun heq => hhit ⟨by simp [hp0], heq⟩
        have hge : (st.roList ++ [m]).length ≤ targetIdx := by
          simp
          omega
        simp [List.getElem?_eq_none hge] at hx
      | some _ =>
        have := hlen.not.mp (by simp [hp0])
        rw [List.getElem?_append_left (by omega : targetIdx < st.roList.length)] at hx
        rw [← hp0]
        exact hidx x hx

omit [AddCommGroup G₁] in
private theorem blsTrackPlant_pop_inv [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) (pk : G₁) (st st' : BLSPlantState M G₁ G₀) (v : G₀)
    (hinv : PlantInv targetIdx st)
    (hmem : (v, st') ∈ (blsTrackPlant dY targetIdx (.inr pk) st).support) :
    PlantInv targetIdx st' ∧ st'.roList.length ≤ st.roList.length ∧
      (∀ (i : ℕ) m, st.roList[i]? = some m → st'.roList[i]? = some m) ∧
      (∀ m, m ∈ st.signed → m ∈ st'.signed) := by
  obtain ⟨hcs, hrc, hpl, hlen, hidx, hab⟩ := hinv
  cases hc : st.cache (.inr pk) with
  | some _ =>
    simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2.symm ▸ ⟨⟨hcs, hrc, hpl, hlen, hidx, hab⟩, le_rfl, fun _ _ h => h, fun _ h => h⟩
  | none =>
    simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    obtain ⟨u, _, _, rfl⟩ := hmem
    exact ⟨⟨fun x hx => hcs x (by simpa [Function.update_of_ne Sum.inl_ne_inr] using hx),
      fun x hx => by simpa [Function.update_of_ne Sum.inl_ne_inr] using hrc x hx,
      fun x w hpw => let ⟨h1, h2, h3⟩ := hpl x w hpw
        ⟨by simpa [Function.update_of_ne Sum.inl_ne_inr] using h1, h2, h3⟩,
      hlen, hidx, hab⟩, le_rfl, fun _ _ h => h, fun _ h => h⟩

omit [AddCommGroup G₁] in
/-- Single-step invariant preservation for `blsTrackPlant`. -/
public theorem blsTrackPlant_step_inv [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) (q : PopQ M G₁) (st st' : BLSPlantState M G₁ G₀) (v : G₀)
    (hinv : PlantInv targetIdx st)
    (hmem : (v, st') ∈ (blsTrackPlant dY targetIdx q st).support) :
    PlantInv targetIdx st' ∧
      st'.roList.length ≤ st.roList.length + isROSigCost q ∧
      (∀ (i : ℕ) m, st.roList[i]? = some m → st'.roList[i]? = some m) ∧
      (∀ m, m ∈ st.signed → m ∈ st'.signed) := by
  have hinv0 := hinv
  obtain ⟨hcs, hrc, hpl, hlen, hidx, hab⟩ := hinv
  rcases q with ⟨isSign, m⟩ | pk
  · cases isSign
    · cases hc : st.cache (.inl m) with
      | some _ =>
        simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2.symm ▸ ⟨hinv0, Nat.le_add_right _ _, fun _ _ h => h, fun _ h => h⟩
      | none =>
        simp only [blsTrackPlant, hc] at hmem
        by_cases hhit : st.planted.isNone ∧ st.roList.length = targetIdx <;>
          simp only [hhit, and_self, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
        · obtain ⟨u, _, _, rfl⟩ := hmem
          have h := blsTrackPlant_ro_none_inv targetIdx m u st hc hinv0
          dsimp only at h
          rw [ite_eq_left hhit] at h
          exact ⟨h, by simp [isROSigCost], fun _ _ => getElem?_append_mono _ _, fun _ h => h⟩
        · obtain ⟨u, _, _, rfl⟩ := hmem
          have h := blsTrackPlant_ro_none_inv targetIdx m u st hc hinv0
          dsimp only at h
          rw [ite_eq_right hhit] at h
          exact ⟨h, by simp [isROSigCost], fun _ _ => getElem?_append_mono _ _, fun _ h => h⟩
    · have hab' (ha : (st.aborted || (st.planted.map Prod.fst == some m)) = true) :
          ∃ x w, st.planted = some (x, w) ∧ x ∈ m :: st.signed :=
        (Bool.or_eq_true_iff.mp ha).elim
          (fun h1 => (hab h1).imp fun _ ⟨w, hpw, hx⟩ => ⟨w, hpw, List.mem_cons_of_mem m hx⟩)
          fun h2 => match hp0 : st.planted with
            | none => by simp [hp0] at h2
            | some p => ⟨p.1, p.2, rfl, by simp [by simpa [hp0] using h2]⟩
      cases hc : st.cache (.inl m) with
      | some _ =>
        simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ ⟨⟨fun x hx => (hcs x hx).imp_right (List.mem_cons_of_mem m), hrc, hpl, hlen,
          hidx, hab'⟩, le_rfl, fun _ _ h => h, fun _ h => List.mem_cons_of_mem m h⟩
      | none =>
        simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
        obtain ⟨u, _, _, rfl⟩ := hmem
        have hupd {x : M} (hx : x ∈ st.roList) :
            Function.update st.cache (.inl m) (some u) (.inl x) = st.cache (.inl x) :=
          Function.update_of_ne (fun h => by simpa [congrArg st.cache h, hc] using hrc x hx) _ _
        refine ⟨⟨fun x hx => (em (x = m)).elim (fun h => Or.inr (by simp [h])) fun hxm =>
            (hcs x (by simpa [Function.update_of_ne (by simp [hxm] :
              (Sum.inl x : M ⊕ G₁) ≠ .inl m)] using hx)).imp_right (List.mem_cons_of_mem m),
          fun x hx => by simpa [hupd hx] using hrc x hx,
          fun x w hpw => let ⟨h1, h2, h3⟩ := hpl x w hpw; ⟨by simpa [hupd h2] using h1, h2, h3⟩,
          hlen, hidx, hab'⟩, le_rfl, fun _ _ h => h, fun _ h => List.mem_cons_of_mem m h⟩
  · exact blsTrackPlant_pop_inv dY targetIdx pk st st' v hinv0 hmem

omit [AddCommGroup G₁] in
/-- `blsTrackPlant` preserves `PlantInv` and increases `roList.length` by at most `isROSigCost`. -/
public theorem runWith_blsTrackPlant_inv [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) {α : Type} :
    ∀ {R : ℕ} (p : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
      (_ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) isROSigCost) p R)
      (st : BLSPlantState M G₁ G₀)
      (_ : PlantInv targetIdx st) {res : α} {st' : BLSPlantState M G₁ G₀},
      (res, st') ∈ (ProbOracleComp.runWith (blsTrackPlant dY targetIdx) p st).support →
      PlantInv targetIdx st' ∧ st'.roList.length ≤ st.roList.length + R ∧
        (∀ (i : ℕ) m, st.roList[i]? = some m → st'.roList[i]? = some m) ∧
        (∀ m, m ∈ st.signed → m ∈ st'.signed)
  | R, p, hp, st, hinv, res, st', hmem => by
    induction p using OracleComp.induction generalizing R st with
    | pure a =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact ⟨hinv, Nat.le_add_right _ _, fun _ _ h => h, fun _ h => h⟩
    | query_bind q cont ih =>
      obtain ⟨hqR, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
      rcases q with n | x
      · rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont =
            ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
              rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
          runWith_sample_bind, PMF.mem_support_bind_iff] at hmem
        obtain ⟨a, _, hm⟩ := hmem
        exact ih a R (by simpa [Sum.elim_inl, PFunctor.FreeM.pure_bind] using hcont a) st hinv hm
      · change (res, st') ∈ (ProbOracleComp.runWith (blsTrackPlant dY targetIdx)
            (ProbOracleComp.query x >>= cont) st).support at hmem
        simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hmem
        obtain ⟨⟨v, st1⟩, hstep, hm⟩ := hmem
        obtain ⟨hinv1, hlen1, hget1, hs1⟩ :=
          blsTrackPlant_step_inv dY targetIdx x st st1 v hinv hstep
        obtain ⟨hinv2, hlen2, hget2, hs2⟩ :=
          ih v (R - isROSigCost x) (by simpa [Sum.elim_inr, PFunctor.FreeM.pure_bind] using hcont v)
            st1 hinv1 hm
        simp only [Sum.elim_inr] at hqR
        exact ⟨hinv2, by omega, fun i m hi => hget2 i m (hget1 i m hi),
          fun m hm => hs2 m (hs1 m hm)⟩

omit [AddCommGroup G₁] in
/-- Once `aborted = true`, `blsTrackPlant` keeps `aborted = true` along every support trace. -/
public theorem blsTrackPlant_aborted_mono [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    (dY : PMF G₀) (idx : ℕ) (p : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
    (st : BLSPlantState M G₁ G₀) (ha : st.aborted = true)
    {res : α} {st' : BLSPlantState M G₁ G₀}
    (hm : (res, st') ∈ (ProbOracleComp.runWith (blsTrackPlant dY idx) p st).support) :
    st'.aborted = true := by
  induction p using OracleComp.induction generalizing st with
  | pure _ =>
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ ha
  | query_bind q cont ih =>
    rcases q with n | x
    · rw [PFunctor.FreeM.bind_eq_bind, show OracleComp.query (Sum.inl n) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by rw [ProbOracleComp.sample_unifFin],
        runWith_sample_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨u, _, hm'⟩ := hm
      exact ih u st ha hm'
    · change (res, st') ∈ (ProbOracleComp.runWith (blsTrackPlant dY idx)
          (ProbOracleComp.query x >>= cont) st).support at hm
      simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨u, s1⟩, hstep, hm'⟩ := hm
      refine ih u s1 ?_ hm'
      rcases x with ⟨isS, x'⟩ | pk
      · cases isS
        · cases hc : st.cache (.inl x') <;> simp only [blsTrackPlant, hc] at hstep
          · by_cases hhit : st.planted.isNone ∧ st.roList.length = idx <;>
              simp only [hhit, and_self, ↓reduceIte, PMF.mem_support_map_iff,
                Prod.mk.injEq] at hstep
            · obtain ⟨_, _, _, rfl⟩ := hstep
              exact ha
            · obtain ⟨_, _, _, rfl⟩ := hstep
              exact ha
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
            exact hstep.2 ▸ ha
        · cases hc : st.cache (.inl x') <;> simp only [blsTrackPlant, hc] at hstep
          · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
            obtain ⟨_, _, _, rfl⟩ := hstep
            simp [ha]
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
            exact hstep.2 ▸ (by simp [ha])
      · cases hc : st.cache (.inr pk) <;> simp only [blsTrackPlant, hc] at hstep
        · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
          obtain ⟨_, _, _, rfl⟩ := hstep
          exact ha
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
          exact hstep.2 ▸ ha

end TrackPlant

end Cslib.Crypto.AIROM.SaltedBLSPoP
