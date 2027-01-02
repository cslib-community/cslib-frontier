/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-!
# Trapdoor-Free BDOP04 Bilinear Diffie-Hellman (BDH) Target Game

Defines the trapdoor-free BDOP04 BDH simulation oracle, simulation loops, and target game
`saltedPEKSBDHGame` receiving only `(pk, u, y) = (sk * g, r * g, y)` (never `sk` or `r`), together
with its `T = 0` vanishing lemma and a single-`H2`-query sanity / non-triviality witness.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSSimState`: simulation state tracking seen salt-`a`
  keywords, fresh `H1` query count, planted target keyword, and logged `H2(a, -)` queries.
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSSimOracle`: trapdoor-free stateful RO handler planting
  `y` on the `targetIdx`-th fresh salt-`a` `H1` query and answering other `H1` queries via
  `alpha w * g`.
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSSimPostLoop`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSSimLoop`: trapdoor-free adaptive simulation loops
  answering allowed `trapdoor w` queries with `alpha w * pk` (aborting on the planted keyword).
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSBDHGame`: trapdoor-free BDH target game.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.succProbability_saltedPEKSBDHGame_zero_queries`: `T = 0` has
  winning probability `0`.
* `Cslib.Crypto.AIROM.SaltedPEKS.succProbability_saltedPEKSBDHGame_singleQuery`: exact winning
  probability `1 / (((q + 2) * T) * |G1|)` for a single-`H2`-query online adversary.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section TargetGame

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- State maintained by the trapdoor-free BDOP04 BDH simulation oracle: seen salt-`a` keywords
`seen`, count of fresh `H1(a, -)` queries `roCount`, planted target keyword `planted`, and logged
`H2(a, -)` pairing queries `log2`. -/
public structure SaltedPEKSSimState (W Gₜ : Type) where
  /-- Salt-`a` keywords already answered via `H1` or `trapdoor`. -/
  seen : List W
  /-- Number of fresh salt-`a` `H1` queries processed so far. -/
  roCount : ℕ
  /-- Keyword on which the BDH target `y : G1` was planted, if any. -/
  planted : Option W
  /-- Pairing elements queried by the adversary to `H2(a, -)`, newest first. -/
  log2 : List Gₜ
  deriving DecidableEq

/-- Trapdoor-free stateful RO handler for BDOP04 PEKS: answers salts `a' != a` via `H0`, logs and
answers `(a, Sum.inr t)` via `f2 t`, answers `(a, Sum.inl w)` with `(y, v1 w)` at the
`targetIdx`-th fresh salt-`a` `H1` query (recording `planted := some w`), and answers all other
salt-`a` `H1` queries with `(alpha w * g, v1 w)`. Uses only `g` and `y` (never `sk` or `r`). -/
@[expose] public def saltedPEKSSimOracle [DecidableEq Salt] [DecidableEq W]
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (targetIdx : ℕ) :
    SaltedPEKSDomain Salt W Gₜ → StateT (SaltedPEKSSimState W Gₜ) ProbComp (SaltedPEKSOut G₁ Tag) :=
  fun (a', q) sim =>
    if a' ≠ a then pure (H0 (a', q), sim)
    else match q with
      | Sum.inr t => pure (f2 t, ⟨sim.seen, sim.roCount, sim.planted, t :: sim.log2⟩)
      | Sum.inl w =>
        if sim.planted = some w then pure ((y, v1 w), sim)
        else if w ∈ sim.seen then pure ((α w • g, v1 w), sim)
        else if sim.planted = none ∧ sim.roCount = targetIdx then
          pure ((y, v1 w), ⟨w :: sim.seen, sim.roCount + 1, some w, sim.log2⟩)
        else
          pure ((α w • g, v1 w), ⟨w :: sim.seen, sim.roCount + 1, sim.planted, sim.log2⟩)

/-- Trapdoor-free post-challenge simulation loop: answers every allowed `trapdoor w` with
`alpha w * pk` (aborting with `none` if `sim'.planted = some w`) and returns `some sim'.log2` upon
termination. Receives only `pk = sk * g` (never `sk` or `r`). -/
@[expose] public noncomputable def saltedPEKSSimPostLoop [DecidableEq Salt] [DecidableEq W]
    (g pk : G₁) (forbid : Req → W → Bool) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (targetIdx : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ℕ → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) → SaltedPEKSSimState W Gₜ →
      ProbComp (Option (List Gₜ))
  | 0, st, sim => do
    let (_, sim') ←
      (ProbOracleComp.runState (B (a, pk, st))
        (saltedPEKSSimOracle g a H0 α v1 f2 y targetIdx)).run sim
    return some sim'.log2
  | rem' + 1, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B (a, pk, st))
        (saltedPEKSSimOracle g a H0 α v1 f2 y targetIdx)).run sim
    match resp with
    | .guess _ => return some sim'.log2
    | .challenge _ _ => return some sim'.log2
    | .trapdoor w st' =>
      if forbid req w then return some sim'.log2
      else if sim'.planted = some w then return none
      else
        let sim'' : SaltedPEKSSimState W Gₜ :=
          ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen,
            sim'.roCount, sim'.planted, sim'.log2⟩
        saltedPEKSSimPostLoop g pk forbid a H0 α v1 f2 y targetIdx B req rem'
          (some (st', .inl (α w • pk))) sim''

/-- Trapdoor-free adaptive BDOP04 BDH simulation loop: receives only `(pk, u, y) = (sk * g, r * g,
y)` (never `sk` or `r`), answers trapdoor queries via `alpha w * pk` (aborting if `w` is the
planted keyword), delivers challenge ciphertext `(u, tagStar)` for uniform `tagStar <- Tag`, and
returns `some log2` containing all adversary `H2(a, -)` queries. -/
@[expose] public noncomputable def saltedPEKSSimLoop [DecidableEq Salt] [DecidableEq W]
    [Fintype Tag] [Nonempty Tag] (g pk u : G₁) (forbid : Req → W → Bool) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (targetIdx : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ℕ → List W → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) → SaltedPEKSSimState W Gₜ →
      ProbComp (Option (List Gₜ))
  | rem, log, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B (a, pk, st))
        (saltedPEKSSimOracle g a H0 α v1 f2 y targetIdx)).run sim
    match resp with
    | .guess _ => return some sim'.log2
    | .challenge req stStar =>
      if log.all (fun w => !forbid req w) then do
        let tagStar ← ($ᵗ Tag)
        saltedPEKSSimPostLoop g pk forbid a H0 α v1 f2 y targetIdx B req rem
          (some (stStar, .inr ⟨u, tagStar⟩)) sim'
      else return some sim'.log2
    | .trapdoor w st' =>
      match rem with
      | 0 => return some sim'.log2
      | rem' + 1 =>
        if sim'.planted = some w then return none
        else
          let sim'' : SaltedPEKSSimState W Gₜ :=
            ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen,
              sim'.roCount, sim'.planted, sim'.log2⟩
          saltedPEKSSimLoop g pk u forbid a H0 α v1 f2 y targetIdx B rem' (w :: log)
            (some (st', .inl (α w • pk))) sim''

/-- Trapdoor-free BDOP04 Bilinear Diffie-Hellman (BDH) target game: samples `sk, r <- F*`,
`y <- G1`, `a <- Salt`, `H0 <- O.toPMF`, `alpha <- (W -> F)`, `v1 <- (W -> Tag)`,
`f2 <- (Gt -> G1 x Tag)`, `idx1 <- Fin ((q + 2) * T + 1)`, and `idx2 <- Fin ((q + 2) * T)`, runs
`saltedPEKSSimLoop` using only `(sk * g, r * g, y)` (never `sk` or `r`), and accepts iff the
`idx2`-th logged `H2(a, -)` query equals the BDH target `r * pair y (sk * g)`. Returns
`PMF.pure false` when `T = 0`. Carries no adversary efficiency class or reduction efficiency
witness (tracking issue #25914), so bounding it directly is an intermediate reduction step rather
than a standalone computational BDH hardness assumption. -/
@[expose] public noncomputable def saltedPEKSBDHGame [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (q T : ℕ)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype Fˣ).bind fun r =>
        (PMF.uniformOfFintype G₁).bind fun y =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            O.toPMF.bind fun H0 =>
              (uniformOracle W F).bind fun α =>
                (uniformOracle W Tag).bind fun v1 =>
                  (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
                    (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
                      (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
                        ProbComp.eval do
                          let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α
                            v1 f2 y idx1.val B q [] none ⟨[], 0, none, []⟩
                          return match out with
                            | none => false
                            | some log2 =>
                              match log2[idx2.val]? with
                              | none => false
                              | some t => decide (t = (r : F) • pair y ((sk : F) • g))
  else PMF.pure false

/-- When `T = 0`, `saltedPEKSBDHGame` has winning probability `0`. -/
public theorem succProbability_saltedPEKSBDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (q : ℕ)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    (Game.succProbability (saltedPEKSBDHGame pair g forbid q 0 O B) : ℝ) = 0 := by
  simp [saltedPEKSBDHGame, Game.coe_succProbability]

private theorem eval_zero_bdh_inner [Fintype G₁] [DecidableEq Gₜ]
    {pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ} {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g) (sk r : Fˣ) :
    ((PMF.uniformOfFintype G₁).bind fun y =>
      PMF.pure (decide ((0 : Gₜ) = (r : F) • pair y ((sk : F) • g)))) true =
      (Fintype.card G₁ : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : G₁)]
  · simp [PMF.uniformOfFintype_apply]
  · intro y _ hne
    have hne' : (0 : Gₜ) ≠ (r : F) • pair y ((sk : F) • g) := fun heq => by
      have h0 : (r : F) • pair (0 : G₁) ((sk : F) • g) = (r : F) • pair y ((sk : F) • g) := by
        simpa using heq
      exact hne ((pairing_smul_eq_iff hpair sk r 0 y).mp h0).symm
    rw [decide_eq_false hne']
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Trapdoor-free sanity and non-triviality witness: an online adversary that queries
`(a, Sum.inr 0)` once and immediately guesses wins `saltedPEKSBDHGame` with exact probability
`1 / (((q + 2) * T) * |G1|)` (both strictly positive and strictly below `1` for `|G1| >= 2`). -/
public theorem succProbability_saltedPEKSBDHGame_singleQuery [Fintype F] [DecidableEq F]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] {P q T : ℕ} (hT : 0 < T)
    {pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ} {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g) (forbid : Req → W → Bool)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P) :
    let B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State := fun c =>
      ProbOracleComp.query (c.1, Sum.inr (0 : Gₜ)) >>= fun _ => pure (.guess false)
    (Game.succProbability (saltedPEKSBDHGame pair g forbid q T O B) : ℝ) =
      1 / ((((q + 2) * T : ℕ) : ℝ) * (Fintype.card G₁ : ℝ)) := by
  intro B
  have hN : 0 < (q + 2) * T := Nat.mul_pos (Nat.succ_pos _) hT
  have : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, hN⟩⟩
  have hsim (sk r : Fˣ) (y : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → G₁ × Tag)
      (α : W → F) (v1 : W → Tag) (f2 : Gₜ → G₁ × Tag) (idx1 : ℕ) (idx2 : Fin ((q + 2) * T)) :
      ProbComp.eval (do
        let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2 y idx1 B
          q [] none ⟨[], 0, none, []⟩
        return match out with
          | none => false
          | some log2 => match log2[idx2.val]? with
            | none => false
            | some t => decide (t = (r : F) • pair y ((sk : F) • g))) =
      if idx2.val = 0 then PMF.pure (decide ((0 : Gₜ) = (r : F) • pair y ((sk : F) • g)))
      else PMF.pure false := by
    rw [saltedPEKSSimLoop]
    have hrun : (ProbOracleComp.runState (B (a, (sk : F) • g, none))
        (saltedPEKSSimOracle g a H0 α v1 f2 y idx1)).run ⟨[], 0, none, []⟩ =
        pure (.guess false, ⟨[], 0, none, [0]⟩) := by
      dsimp only [B]
      rw [runState_bind, StateT.run_bind, runState_query]
      dsimp only [StateT.run, saltedPEKSSimOracle]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind, runState_pure]
      rfl
    rw [hrun]
    simp only [pure_bind, ProbComp.eval_pure]
    cases h : idx2.val <;> simp
  have hidx2 (sk r : Fˣ) (y : G₁) :
      ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
        if idx2.val = 0 then PMF.pure (decide ((0 : Gₜ) = (r : F) • pair y ((sk : F) • g)))
        else PMF.pure false) true =
      (((q + 2) * T : ℕ) : ENNReal)⁻¹ *
        PMF.pure (decide ((0 : Gₜ) = (r : F) • pair y ((sk : F) • g))) true := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (⟨0, hN⟩ : Fin ((q + 2) * T))]
    · simp [PMF.uniformOfFintype_apply]
    · intro j _ hne
      have hj : j.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (saltedPEKSBDHGame pair g forbid q T O B) true =
      (((q + 2) * T : ℕ) : ENNReal)⁻¹ * (Fintype.card G₁ : ENNReal)⁻¹ := by
    unfold saltedPEKSBDHGame
    rw [dite_eq_left hT]
    simp_rw [hsim, PMF.bind_const]
    have hy (sk r : Fˣ) : ((PMF.uniformOfFintype G₁).bind fun y =>
        (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
          if idx2.val = 0 then PMF.pure (decide ((0 : Gₜ) = (r : F) • pair y ((sk : F) • g)))
          else PMF.pure false) true =
        (((q + 2) * T : ℕ) : ENNReal)⁻¹ * (Fintype.card G₁ : ENNReal)⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hidx2, mul_left_comm (PMF.uniformOfFintype G₁ _), ENNReal.tsum_mul_left,
        ← PMF.bind_apply, eval_zero_bdh_inner hpair sk r]
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply (PMF.uniformOfFintype Fˣ), hy, ENNReal.tsum_mul_right, PMF.tsum_coe,
      one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div, mul_inv]

end TargetGame

end Cslib.Crypto.AIROM.SaltedPEKS
