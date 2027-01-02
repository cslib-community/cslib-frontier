/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.SimProg
import CslibFrontier.Probability.PMF.Uniform

/-!
# Trapdoor-Free DLog Target Games for Salted FROST

Defines the trapdoor-free Bellare-Rogaway forking discrete-log target games `frostDLogGame`
(`EUF-CMA`) and `frostKoaDLogGame` (`EUF-KOA`), zero-query simplifications, and exact `1 / |F|`
`T = 1` guessing non-vacuity witnesses (`frostGuessAdv`, `frostKoaGuessAdv`).
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.AIROM.SaltedFROST.Internal
open scoped NNReal ENNReal Probability

/-! ### Trapdoor-Free DLog Target Games -/

section TargetGames

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Trapdoor-free Bellare-Rogaway forking DLog target game for adaptive `EUF-CMA` salted FROST.
Given `pk = sk * g` (never `sk`), runs the fork on `frostSimProg`, extracts
`sk' = (z1 - z2) * (h j - h' j)^-1`, and checks `sk' * g = pk`. Returns `PMF.pure false` when
`T = 0`. -/
@[expose] public noncomputable def frostDLogGame {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (q T : ℕ) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) : Game :=
  if 0 < T then
    let Q := (q + 1) * T + 1
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      let pk := (sk : F) • g
      (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 =>
          (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
            let prog := frostSimProg params I J hIJ g pk a H0 σ_J q Badv
            let algo := OracleComp.forkingAlgorithm (0 : F) Q (fun ω => fixCoins prog ω)
            (coinLaw prog).bind fun ω =>
              (PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
                (PMF.uniformOfFintype (Fin Q → F)).bind fun h' =>
                  match Probability.Forking.onTapes algo ω h h' with
                  | none => PMF.pure false
                  | some (j, ((_, _, z1, _), _), ((_, _, z2, _), _)) =>
                    PMF.pure (decide (((z1 - z2) * (h j - h' j)⁻¹) • g = pk))
  else PMF.pure false

/-- Trapdoor-free Bellare-Rogaway forking DLog target game for key-only (`EUF-KOA`) salted FROST.
Returns `PMF.pure false` when `T = 0`. -/
@[expose] public noncomputable def frostKoaDLogGame {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (T : ℕ) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) : Game :=
  if 0 < T then
    let Q := T + 1
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      let pk := (sk : F) • g
      (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 =>
          (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
            let prog := frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv
            let algo := OracleComp.forkingAlgorithm (0 : F) Q (fun ω => fixCoins prog ω)
            (coinLaw prog).bind fun ω =>
              (PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
                (PMF.uniformOfFintype (Fin Q → F)).bind fun h' =>
                  match Probability.Forking.onTapes algo ω h h' with
                  | none => PMF.pure false
                  | some (j, ((_, _, z1, _), _), ((_, _, z2, _), _)) =>
                    PMF.pure (decide (((z1 - z2) * (h j - h' j)⁻¹) • g = pk))
  else PMF.pure false

/-- When `T = 0`, `frostDLogGame` never succeeds. -/
@[simp] public theorem frostDLogGame_zero_queries {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (q : ℕ) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    Game.succProbability (frostDLogGame params I J hIJ g q 0 O Badv) = 0 := by
  simp [frostDLogGame, Game.succProbability]

/-- When `T = 0`, `frostKoaDLogGame` never succeeds. -/
@[simp] public theorem frostKoaDLogGame_zero_queries {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    Game.succProbability (frostKoaDLogGame params I J hIJ g 0 O Badv) = 0 := by
  simp [frostKoaDLogGame, Game.succProbability]

/-! ### Exact `1 / |F|` Guessing Non-Vacuity Witnesses -/

/-- `T = 1` guessing adversary that guesses `sk = 1` and queries `H(a, .sig pk 0 m0)`. -/
@[expose] public def frostGuessAdv (m0 : M)
    (params : Shamir.Params F Party) (I : Finset Party) :
    SaltedFrostOnline F Party G Salt M State params I :=
  fun ch => do
    let c ← ProbOracleComp.query (ch.salt, FrostROInput.sig (ch.commit 0) 0 m0)
    return .forge m0 ⟨ch.salt, 0, c⟩

/-- `T = 1` key-only guessing adversary that guesses `sk = 1` and queries `H(a, .sig pk 0 m0)`. -/
@[expose] public def frostKoaGuessAdv (m0 : M)
    (params : Shamir.Params F Party) (I : Finset Party) :
    SaltedFrostKoaOnline F Party G Salt M params I :=
  fun ch => do
    let c ← ProbOracleComp.query (ch.salt, FrostROInput.sig (ch.commit 0) 0 m0)
    return (m0, ⟨ch.salt, 0, c⟩)

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
/-- The zeroth interpolated Feldman coefficient commitment is the public key `pk`. -/
private theorem interpCoeffCommitOfShares_zero (params : Shamir.Params F Party) (g : G)
    (J : Finset Party) (pk : G) (σ_J : J → F) :
    Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J 0 = pk := by
  have hinj := params.pointOrZero_injective.injOn (s := ↑(Finset.insertNone J))
  have h0 : (0 : F) = params.pointOrZero none := params.pointOrZero_none.symm
  simp only [Shamir.Feldman.interpCoeffCommitOfShares, Shamir.Feldman.interpCoeffCommit,
    Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero]
  rw [h0, Lagrange.eval_basis_self hinj Finset.none_mem_insertNone, one_smul, add_eq_left]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Lagrange.eval_basis_of_ne (Option.some_ne_none l) Finset.none_mem_insertNone, zero_smul]

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
/-- The `EUF-CMA` simulator on `frostGuessAdv` asks one query and names it on success. -/
private theorem frostSimProg_guess (params : Shamir.Params F Party) (I J : Finset Party)
    (hIJ : I ⊆ J) (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (σ_J : J → F) (q : ℕ) (m0 : M) :
    frostSimProg params I J hIJ g pk a H0 σ_J q (frostGuessAdv (State := State) m0 params I) =
      ProbOracleComp.query (FrostROInput.sig pk 0 m0) >>= fun v =>
        pure (if v • g = v • pk then some 0 else none, (0, v, m0)) := by
  have hC := interpCoeffCommitOfShares_zero params g J pk σ_J
  rw [frostSimProg, frostSimLoop]
  simp only [frostGuessAdv, hC]
  rw [simRunAdv_query_bind_of_none _ _ _ rfl]
  simp [simRunAdv_pure, simRunAdv_query_of_some, FrostSimState.empty]

omit [Fintype F] [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
/-- The `EUF-KOA` simulator on `frostKoaGuessAdv` asks one query and names it on success. -/
private theorem frostKoaSimProg_guess (params : Shamir.Params F Party) (I J : Finset Party)
    (hIJ : I ⊆ J) (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (σ_J : J → F) (m0 : M) :
    frostKoaSimProg params I J hIJ g pk a H0 σ_J (frostKoaGuessAdv m0 params I) =
      ProbOracleComp.query (FrostROInput.sig pk 0 m0) >>= fun v =>
        pure (if v • g = v • pk then some 0 else none, (0, v, m0)) := by
  have hC := interpCoeffCommitOfShares_zero params g J pk σ_J
  simp only [frostKoaSimProg, frostKoaGuessAdv, hC]
  rw [simRunAdv_query_bind_of_none _ _ _ rfl]
  simp [simRunAdv_pure, simRunAdv_query_of_some, FrostSimState.empty]

omit [Fintype F] [Fintype G] [Fintype M] [DecidableEq M] in
/-- Fork outcome of a one-query guessing program that names its query iff
`v * g = v * pk`: the fork succeeds iff `sk = 1` and the two answers differ. -/
private theorem onTapes_guess {Query : Type} {n : ℕ} {g : G} (hg : g ≠ 0) (sk : Fˣ)
    (x : Query) (m0 : M) {prog : ProbOracleComp (fun _ : Query => F) (Option ℕ × (G × F × M))}
    (hprog : prog = ProbOracleComp.query x >>= fun v =>
      pure (if v • g = v • ((sk : F) • g) then some 0 else none, (0, v, m0)))
    (ω : Coins prog) (h h' : Fin (n + 1) → F) :
    Probability.Forking.onTapes
        (OracleComp.forkingAlgorithm (0 : F) (n + 1) fun ω => fixCoins prog ω) ω h h' =
      if (sk : F) = 1 ∧ h 0 ≠ h' 0 then
        some (0, ((some 0, (0, h 0, m0)), [x]), ((some 0, (0, h' 0, m0)), [x]))
      else none := by
  have hc (v : F) : v • g = v • ((sk : F) • g) ↔ (sk : F) = 1 ∨ v = 0 := by
    rw [smul_smul, smul_left_inj hg, eq_comm, mul_right_eq_self₀]
  simp only [hc] at hprog
  subst hprog
  have hrun (h : Fin (n + 1) → F) :
      OracleComp.forkingAlgorithm (0 : F) (n + 1) (fun ω => fixCoins _ ω) ω h =
        (if (sk : F) = 1 ∨ h 0 = 0 then some 0 else none,
          ((if (sk : F) = 1 ∨ h 0 = 0 then some 0 else none, (0, h 0, m0)), [x])) := by
    have hfix : fixCoins _ ω = OracleComp.query x >>= fun v =>
        pure (if (sk : F) = 1 ∨ v = 0 then some 0 else none, (0, v, m0)) := rfl
    simp [OracleComp.forkingAlgorithm, hfix, List.ofFn_succ, OracleComp.validIndex,
      OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput]
    split_ifs
    · rfl
    · rfl
  have hsp : Probability.Forking.splice 0 h h' = h' := by
    funext i
    simp [Probability.Forking.splice]
  simp only [Probability.Forking.onTapes, hrun]
  by_cases hs : (sk : F) = 1
  · simp [hs, hsp]
  by_cases h0 : h 0 = 0
  · simp [hs, h0, hsp, eq_comm]
  · simp [hs, h0]

omit [Fintype G] [DecidableEq G] in
/-- Two independent uniform tapes differ at `j` with probability `(|F| - 1) / |F|`. -/
private theorem prob_tap_ne {Q : ℕ} (j : Fin Q) :
    ((PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
      (PMF.uniformOfFintype (Fin Q → F)).bind fun h' =>
        PMF.pure (decide (h j ≠ h' j))) true =
      ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hinner (x : F) :
      ((PMF.uniformOfFintype (Fin Q → F)).bind fun h' => PMF.pure (decide (x ≠ h' j))) true =
        ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    classical
    rw [← PMF.toOuterMeasure_apply_singleton]
    change (((PMF.uniformOfFintype (Fin Q → F)).map
      ((fun y => decide (x ≠ y)) ∘ fun h' => h' j)).toOuterMeasure {true}) = _
    rw [← PMF.map_comp, PMF.uniformOfFintype_pi_map_eval, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype]
    simp [Finset.filter_ne, Finset.card_erase_of_mem]
  rw [PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Success probability of the nested guessing game once the fork check reduces to
`sk = 1 and h j0 != h' j0`. -/
private theorem guess_nest_apply {S A B : Type} {Q : ℕ} (j0 : Fin Q) (pS : PMF S)
    (pA : PMF A) (pB : PMF B) {C : Fˣ → S → A → B → Type} (pC : ∀ sk s a b, PMF (C sk s a b))
    (K : ∀ sk s a b, C sk s a b → (Fin Q → F) → (Fin Q → F) → PMF Bool)
    (hK : ∀ sk s a b ω h h', K sk s a b ω h h' =
      PMF.pure (decide ((sk : F) = 1 ∧ h j0 ≠ h' j0))) :
    (((PMF.uniformOfFintype Fˣ).bind fun sk => pS.bind fun s => pA.bind fun a =>
      pB.bind fun b => (pC sk s a b).bind fun ω =>
        (PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
          (PMF.uniformOfFintype (Fin Q → F)).bind fun h' => K sk s a b ω h h') true).toReal =
      1 / (Fintype.card F : ℝ) := by
  simp_rw [hK, PMF.bind_const]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single 1]
  · have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    simp only [Units.val_one, true_and]
    rw [prob_tap_ne, PMF.uniformOfFintype_apply, Fintype.card_units, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : Fintype.card F - 1 ≠ 0))
        (ENNReal.natCast_ne_top _), one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · intro sk _ hsk
    simp [hsk]
  · simp

/-- Exact `1 / |F|` non-vacuity witness for `frostDLogGame` (`T >= 1`, `g != 0`). -/
public theorem succProbability_frostDLogGame_guess {P q T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (m0 : M) :
    (Game.succProbability (frostDLogGame params I J hIJ g q T O
      (frostGuessAdv (State := State) m0 params I)) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  rw [Game.coe_succProbability, frostDLogGame, ite_eq_left hT]
  refine guess_nest_apply (0 : Fin _) _ _ _ _ _ fun sk a H0 σ_J ω h h' => ?_
  rw [onTapes_guess hg sk _ m0 (frostSimProg_guess params I J hIJ g _ a H0 σ_J q m0) ω h h']
  split_ifs with hc
  · simp [hc.1, hc.2, sub_ne_zero.mpr hc.2]
  · rw [decide_eq_false hc]

/-- Exact `1 / |F|` non-vacuity witness for `frostKoaDLogGame` (`T >= 1`, `g != 0`). -/
public theorem succProbability_frostKoaDLogGame_guess {P T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (m0 : M) :
    (Game.succProbability (frostKoaDLogGame params I J hIJ g T O
      (frostKoaGuessAdv m0 params I)) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  rw [Game.coe_succProbability, frostKoaDLogGame, ite_eq_left hT]
  refine guess_nest_apply (0 : Fin _) _ _ _ _ _ fun sk a H0 σ_J ω h h' => ?_
  rw [onTapes_guess hg sk _ m0 (frostKoaSimProg_guess params I J hIJ g _ a H0 σ_J m0) ω h h']
  split_ifs with hc
  · simp [hc.1, hc.2, sub_ne_zero.mpr hc.2]
  · rw [decide_eq_false hc]

end TargetGames

end Cslib.Crypto.AIROM.SaltedFROST
