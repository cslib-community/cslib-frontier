/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Trapdoor-Free Bellare-Rogaway Co-CDH Target Games for Salted PoP-BLS

Defines the trapdoor-free Bellare-Rogaway co-CDH simulation games (`saltedBLSPoPCDHGame` and
`saltedBLSPoPKoaCDHGame`) for adaptive `EUF-CMA` and key-only `EUF-KOA` salted PoP-BLS
multi-signatures, together with zero-query simp lemmas and exact constant-adversary sanity
witnesses (`1 / (((q + 1) * (T + 1)) * |G0|)` and `1 / ((T + 1) * |G0|)`).

These target games carry no adversary efficiency class or reduction efficiency certificate, so
bounding them directly is a conditional reduction step (#25914) rather than a standalone
computational co-CDH assumption.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal

section TargetGame

variable {F G₀ G₁ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- Weighted sum of inverted cosigner proofs of possession:
`sum_{pk in pks} (rPop pk)^(-1) * pops pk`. Used by the trapdoor-free co-CDH reduction when
`H_pop(a, pk) = rPop pk * y`. -/
@[expose] public def sumPopInv (rPop : G₁ → Fˣ) (pops : G₁ → G₀) (pks : List G₁) : G₀ :=
  (pks.map fun pk => ((rPop pk : F)⁻¹) • pops pk).sum

/-- Trapdoor-free Bellare-Rogaway stateful RO handler for salted PoP-BLS: answers salts `a' != a`
from `H0`, answers `H_pop(a, pk1) = rStar * g0`, answers `H_pop(a, pk) = rPop pk * y` for
`pk != pk1`, and delegates message hashes `H_sig(a, m)` to `SaltedFDH.saltedFdhPlantOracle` using
`rSig m * g0` (planting `y` at the `targetIdx`-th fresh salt-`a` message query). Uses only `g0`
and never `sk`. -/
@[expose] public def saltedBLSPoPPlantOracle [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (y : G₀) (targetIdx : ℕ) :
    (Salt × (M ⊕ G₁)) → StateT (SaltedFdhSimState M) ProbComp G₀
  | (a', Sum.inl m), sim =>
    if a' ≠ a then pure (H0 (a', Sum.inl m), sim)
    else saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a (fun _ => 0)
      (fun m => rSig m • g₀) y targetIdx (a, m) sim
  | (a', Sum.inr pk), sim =>
    if a' ≠ a then pure (H0 (a', Sum.inr pk), sim)
    else if pk = pk₁ then pure (rStar • g₀, sim)
    else pure ((rPop pk : F) • y, sim)

/-- Trapdoor-free Bellare-Rogaway co-CDH simulation loop for salted PoP-BLS: receives only
`(pk0, pk1, y) = (sk * g0, sk * g1, y)` (never `sk`), supplies honest PoP `rStar * pk0`, answers
signing queries on non-planted messages with `rSig m * pk0` (aborting if `m` was planted), and
extracts `sig.elem - sumPopInv rPop pops (signers.erase pk1)` on forgery. -/
@[expose] public noncomputable def saltedBLSPoPSimLoop
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    (g₀ : G₀) (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (y : G₀) (targetIdx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ℕ → Option (State × G₀) → SaltedFdhSimState M → ProbComp (Option G₀)
  | rem, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨pk₁, rStar • pk₀, a, st⟩)
        (saltedBLSPoPPlantOracle g₀ a pk₁ H0 rSig rPop rStar y targetIdx)).run sim
    match resp with
    | .forge m signers sig pops =>
      let (_, sim'') ←
        (saltedBLSPoPPlantOracle g₀ a pk₁ H0 rSig rPop rStar y targetIdx (a, .inl m)).run sim'
      if sim''.planted = some m then
        return some (sig.elem - sumPopInv rPop pops (signers.erase pk₁))
      else return none
    | .sign m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        if sim'.planted = some m then return none
        else
          let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          saltedBLSPoPSimLoop g₀ pk₀ pk₁ a H0 rSig rPop rStar y targetIdx B
            rem' (some (st', rSig m • pk₀)) sim''

/-- Trapdoor-free Bellare-Rogaway co-CDH target game for adaptive `EUF-CMA` salted PoP-BLS:
samples uniform `sk <- F*`, `y <- G0`, `a <- Salt`, `H0 <- O.toPMF`, `rSig <- uniformOracle M F`,
`rPop <- uniformOracle G1 F*`, `rStar <- F`, and `idx <- Fin ((q + 1) * (T + 1))`, runs
`saltedBLSPoPSimLoop` using only `(sk * g0, sk * g1, y)` (never `sk`), and accepts iff `y != 0`
and the output `some w` equals `(sk : F) * y`. Returns `PMF.pure false` when `T = 0`. Carries no
adversary efficiency class or reduction efficiency certificate, so bounding it directly is a
conditional reduction step (#25914) rather than a standalone computational co-CDH assumption. -/
@[expose] public noncomputable def saltedBLSPoPCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q T : ℕ) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) : Game :=
  if 0 < T then
    haveI : Nonempty (Fin ((q + 1) * (T + 1))) :=
      ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T)⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        if y = 0 then PMF.pure false
        else
          (PMF.uniformOfFintype Salt).bind fun a =>
            O.toPMF.bind fun H0 =>
              (uniformOracle M F).bind fun rSig =>
                (uniformOracle G₁ Fˣ).bind fun rPop =>
                  (PMF.uniformOfFintype F).bind fun rStar =>
                    (PMF.uniformOfFintype (Fin ((q + 1) * (T + 1)))).bind fun idx =>
                      ProbComp.eval do
                        let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                          rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                        return match out with
                          | none => false
                          | some w => decide (w = (sk : F) • y)
  else PMF.pure false

/-- Trapdoor-free Bellare-Rogaway co-CDH target game for key-only (`EUF-KOA`) salted PoP-BLS,
sampling `idx <- Fin (T + 1)` (zero signing queries). -/
@[expose] public noncomputable def saltedBLSPoPKoaCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (T : ℕ) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPKoaOnline M G₁ Salt G₀) : Game :=
  saltedBLSPoPCDHGame (F := F) (State := Unit) g₀ g₁ 0 T O fun c => do
    let (m, signers, sig, pops) ← B ⟨c.pk, c.pop, c.salt⟩
    return .forge m signers sig pops

/-- When `T = 0`, `saltedBLSPoPCDHGame` has zero success probability. -/
@[simp] public theorem saltedBLSPoPCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q 0 O B) = 0 := by
  simp [saltedBLSPoPCDHGame, Game.succProbability, PMF.pure_apply]

/-- When `T = 0`, `saltedBLSPoPKoaCDHGame` has zero success probability. -/
@[simp] public theorem saltedBLSPoPKoaCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPKoaOnline M G₁ Salt G₀) :
    Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ 0 O B) = 0 := by
  simp [saltedBLSPoPKoaCDHGame]

private theorem eval_const_bls_pop_cdh_inner [Fintype G₀] [DecidableEq G₀]
    (sk : Fˣ) {w0 : G₀} (hw0 : w0 ≠ 0) :
    ((PMF.uniformOfFintype G₀).bind fun y =>
      if y = 0 then PMF.pure false else PMF.pure (decide (w0 = (sk : F) • y))) true =
      (Fintype.card G₀ : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((sk : F)⁻¹ • w0)]
  · have hyne : (sk : F)⁻¹ • w0 ≠ 0 := smul_ne_zero (inv_ne_zero sk.ne_zero) hw0
    simp [hyne, PMF.uniformOfFintype_apply, ← mul_smul]
  · intro y _ hne
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hne' : w0 ≠ (sk : F) • y := fun heq =>
        hne (by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul])
      simp [hy0, hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem eval_const_bls_pop_cdh_idx [DecidableEq G₀] [DecidableEq G₁]
    [DecidableEq Salt] [DecidableEq M] {q T : ℕ}
    (g₀ : G₀) (g₁ : G₁) (sk : Fˣ) (y : G₀) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (m0 : M) (a0 : Salt) (w0 : G₀) :
    ((PMF.uniformOfFintype (Fin ((q + 1) * (T + 1)))).bind fun idx =>
      ProbComp.eval do
        let out ← saltedBLSPoPSimLoop (State := State) g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
          rSig rPop rStar y idx.val
          (fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
            pure (.forge m0 [c.pk] ⟨a0, w0⟩ (fun _ => 0))) q none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) true =
      (((q + 1) * (T + 1) : ℕ) : ENNReal)⁻¹ * PMF.pure (decide (w0 = (sk : F) • y)) true := by
  have : Nonempty (Fin ((q + 1) * (T + 1))) :=
    ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T)⟩⟩
  have hstep (idx : Fin ((q + 1) * (T + 1))) :
      ProbComp.eval (do
        let out ← saltedBLSPoPSimLoop (State := State) g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
          rSig rPop rStar y idx.val
          (fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
            pure (.forge m0 [c.pk] ⟨a0, w0⟩ (fun _ => 0))) q none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) true =
      if idx.val = 0 then PMF.pure (decide (w0 = (sk : F) • y)) true else 0 := by
    rw [saltedBLSPoPSimLoop, ProbComp.eval_bind]
    have hq1 : ProbComp.eval ((ProbOracleComp.runState
        (ProbOracleComp.query (a, Sum.inl m0) >>= fun _ =>
          pure (SaltedBLSPoPQuery.forge (State := State) m0 [(sk : F) • g₁] ⟨a0, w0⟩ (fun _ => 0)))
        (saltedBLSPoPPlantOracle g₀ a ((sk : F) • g₁) H0 rSig rPop rStar y idx.val)).run
        ⟨[], 0, none⟩) =
        PMF.pure (SaltedBLSPoPQuery.forge (State := State) m0 [(sk : F) • g₁] ⟨a0, w0⟩ (fun _ => 0),
          if idx.val = 0 then ⟨[m0], 1, some m0⟩ else ⟨[m0], 1, none⟩) := by
      rw [runState_bind, runState_query, StateT.run_bind]
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
      change PMF.map _ (ProbComp.eval ((if a ≠ a then pure (H0 (a, Sum.inl m0), ⟨[], 0, none⟩)
        else saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a (fun _ => 0)
          (fun m => rSig m • g₀) y idx.val (a, m0) ⟨[], 0, none⟩))) = _
      by_cases h0 : idx.val = 0
      · simp [saltedFdhPlantOracle, h0]
      · simp [saltedFdhPlantOracle, h0, Ne.symm h0, ProbComp.eval_pure]
    rw [ProbComp.eval_bind, hq1, PMF.pure_bind]
    have hq2 (sim1 : SaltedFdhSimState M) :
        ProbComp.eval ((saltedBLSPoPPlantOracle g₀ a ((sk : F) • g₁) H0 rSig rPop rStar y idx.val
          (a, Sum.inl m0)).run sim1) =
          ProbComp.eval (saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a (fun _ => 0)
            (fun m => rSig m • g₀) y idx.val (a, m0) sim1) := by
      change ProbComp.eval (if a ≠ a then pure (H0 (a, Sum.inl m0), sim1)
        else saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a (fun _ => 0)
          (fun m => rSig m • g₀) y idx.val (a, m0) sim1) = _
      simp
    simp only [ProbComp.eval_bind, hq2]
    by_cases h0 : idx.val = 0
    · simp [h0, saltedFdhPlantOracle, sumPopInv, ProbComp.eval_pure]
    · simp [h0, saltedFdhPlantOracle, ProbComp.eval_pure, PMF.pure_apply]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : Fin ((q + 1) * (T + 1)))]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin, hstep 0, Fin.val_zero, ite_eq_left rfl]
  · intro idx _ hne
    have hval : idx.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [hstep idx, ite_eq_right hval, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem bind_true_eq_const_of_forall {α : Type} (p : PMF α) (f : α → PMF Bool)
    (c : ENNReal) (h : ∀ a, f a true = c) : (p.bind f) true = c := by
  rw [PMF.bind_apply]
  simp_rw [h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Trapdoor-free sanity witness: querying `(a, Sum.inl m0)` once and submitting `w0 != 0` with
no cosigners wins `saltedBLSPoPCDHGame` with exact probability
`1 / (((q + 1) * (T + 1)) * |G0|)` (strictly between `0` and `1`). -/
public theorem succProbability_saltedBLSPoPCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P q T : ℕ}
    (hT : 0 < T) (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (m0 : M) (a0 : Salt) {w0 : G₀} (hw0 : w0 ≠ 0) :
    (Game.succProbability (saltedBLSPoPCDHGame (F := F) (State := State) g₀ g₁ q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
        pure (.forge m0 [c.pk] ⟨a0, w0⟩ (fun _ => 0))) : ℝ) =
      1 / ((((q + 1) * (T + 1) : ℕ) : ℝ) * (Fintype.card G₀ : ℝ)) := by
  have heq : (saltedBLSPoPCDHGame (F := F) (State := State) g₀ g₁ q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
        pure (.forge m0 [c.pk] ⟨a0, w0⟩ (fun _ => 0))) true =
      (((q + 1) * (T + 1) : ℕ) : ENNReal)⁻¹ * (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold saltedBLSPoPCDHGame
    rw [ite_eq_left hT]
    refine bind_true_eq_const_of_forall _ _ _ fun sk => ?_
    rw [PMF.bind_apply]
    have hite (y : G₀) :
        (if y = 0 then PMF.pure false else
          (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H0 =>
            (uniformOracle M F).bind fun rSig => (uniformOracle G₁ Fˣ).bind fun rPop =>
              (PMF.uniformOfFintype F).bind fun rStar =>
                (PMF.uniformOfFintype (Fin ((q + 1) * (T + 1)))).bind fun idx =>
                  ProbComp.eval do
                    let out ← saltedBLSPoPSimLoop (State := State) g₀ ((sk : F) • g₀)
                      ((sk : F) • g₁) a H0 rSig rPop rStar y idx.val
                      (fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
                        pure (.forge m0 [c.pk] ⟨a0, w0⟩ (fun _ => 0))) q none ⟨[], 0, none⟩
                    return match out with | none => false | some w => decide (w = (sk : F) • y))
          true =
        (((q + 1) * (T + 1) : ℕ) : ENNReal)⁻¹ *
          (if y = 0 then PMF.pure false else PMF.pure (decide (w0 = (sk : F) • y))) true := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [ite_eq_right hy0, ite_eq_right hy0]
        exact bind_true_eq_const_of_forall _ _ _ fun a =>
          bind_true_eq_const_of_forall _ _ _ fun H0 =>
            bind_true_eq_const_of_forall _ _ _ fun rSig =>
              bind_true_eq_const_of_forall _ _ _ fun rPop =>
                bind_true_eq_const_of_forall _ _ _ fun rStar =>
                  eval_const_bls_pop_cdh_idx (State := State) (q := q) (T := T)
                    g₀ g₁ sk y a H0 rSig rPop rStar m0 a0 w0
    simp_rw [hite, mul_left_comm (PMF.uniformOfFintype G₀ _), ENNReal.tsum_mul_left,
      ← PMF.bind_apply, eval_const_bls_pop_cdh_inner sk hw0]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div, mul_inv_rev, mul_comm]

/-- Trapdoor-free sanity witness: querying `(a, Sum.inl m0)` once and submitting `w0 != 0` with
no cosigners wins `saltedBLSPoPKoaCDHGame` with exact probability `1 / ((T + 1) * |G0|)`. -/
public theorem succProbability_saltedBLSPoPKoaCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P T : ℕ}
    (hT : 0 < T) (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (m0 : M) (a0 : Salt) {w0 : G₀} (hw0 : w0 ≠ 0) :
    (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T O
      fun c => ProbOracleComp.query (c.salt, Sum.inl m0) >>= fun _ =>
        pure (m0, [c.pk], ⟨a0, w0⟩, fun _ => 0)) : ℝ) =
      1 / (((T + 1 : ℕ) : ℝ) * (Fintype.card G₀ : ℝ)) := by
  simpa only [saltedBLSPoPKoaCDHGame, zero_add, one_mul, bind_assoc, pure_bind] using
    succProbability_saltedBLSPoPCDHGame_const (F := F) (State := Unit) (q := 0) hT g₀ g₁ O m0 a0 hw0

end TargetGame

private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (Unit × (Unit ⊕ ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    (0 : ℝ) < (Game.succProbability (saltedBLSPoPCDHGame (F := ZMod 17) (State := Unit)
      (1 : ZMod 17) (1 : ZMod 17) 0 1 O
      fun c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
        pure (.forge () [c.pk] ⟨(), (1 : ZMod 17)⟩ (fun _ => 0))) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O
  rw [succProbability_saltedBLSPoPCDHGame_const (F := ZMod 17) Nat.one_pos
    (1 : ZMod 17) (1 : ZMod 17) O () () one_ne_zero, ZMod.card 17]
  norm_num

private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (Unit × (Unit ⊕ ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    (0 : ℝ) < (Game.succProbability (saltedBLSPoPKoaCDHGame (F := ZMod 17)
      (1 : ZMod 17) (1 : ZMod 17) 1 O
      fun c => ProbOracleComp.query (c.salt, Sum.inl ()) >>= fun _ =>
        pure ((), [c.pk], ⟨(), (1 : ZMod 17)⟩, fun _ => 0)) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O
  rw [succProbability_saltedBLSPoPKoaCDHGame_const (F := ZMod 17) Nat.one_pos
    (1 : ZMod 17) (1 : ZMod 17) O () () one_ne_zero, ZMod.card 17]
  norm_num

end Cslib.Crypto.AIROM.SaltedBLSPoP
