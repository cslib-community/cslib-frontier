/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Signer-FDH Bridge and Zero-Query (`T = 0`) Blind-MAC Bound

Internal proof engine shared by `Immutability` and `SanitizerAccountability`:

1. Proves the unconditional `T = 0` `BF-ROM` bound `P / |Salt| + 1 / |R|` for
   `saltedFdhExp fSig q (sanitSignToFdh (fun pk => fSan pk) B)` by splitting the salt-`a` `.sig`
   slice via `BitFixingOracle.toPMF_bind_bind_extend` and applying
   `SaltedSlice.cylinderAcc_blindMacLoop_le`.
2. Combines `T = 0` with `SaltedFDH.bfrom_saltedFdh_le` (`T >= 1`, `T + 3 <= 4 * T`) into a single
   unified bound `bfrom_sanitSignToFdh_le` valid at all boundaries `P = 0`, `q = 0`, `T = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

section ZeroQuery

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

private def sigEmbed (a : Salt) (k : SanPK × FixMsg × R × R) :
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R :=
  let (pkSan, fm, tc, h) := k
  (a, .sig pkSan fm tc h)

private theorem sigEmbed_injective (a : Salt) :
    Function.Injective (sigEmbed (SanPK := SanPK) (FixMsg := FixMsg) (MutMsg := MutMsg)
      (Nonce := Nonce) (R := R) a) := by
  rintro ⟨pk1, fm1, tc1, h1⟩ ⟨pk2, fm2, tc2, h2⟩ heq
  simp only [sigEmbed, Prod.mk.injEq, SanitRoQuery.sig.injEq] at heq
  rcases heq with ⟨_, rfl, rfl, rfl, rfl⟩
  rfl

private theorem extend_sigEmbed_nonSig (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hSig : SanPK × FixMsg × R × R → R) (q' : SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (hns : ∀ pkSan fm tc h, q' ≠ .sig pkSan fm tc h) :
    Function.extend (sigEmbed a) hSig H0 (a, q') = H0 (a, q') :=
  Function.extend_apply' _ _ _ fun ⟨⟨pkSan, fm, tc, h⟩, hk⟩ =>
    hns pkSan fm tc h (by simpa [sigEmbed] using hk.symm)

private theorem extend_sigEmbed_cham (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hSig : SanPK × FixMsg × R × R → R) (u : ChamInput FixMsg MutMsg R) :
    Function.extend (sigEmbed (SanPK := SanPK) (Nonce := Nonce) a) hSig H0 (a, .cham u) =
      H0 (a, .cham u) :=
  extend_sigEmbed_nonSig a H0 hSig _ (by simp)

private theorem extend_sigEmbed_com (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hSig : SanPK × FixMsg × R × R → R) (x : Nonce) :
    Function.extend (sigEmbed (SanPK := SanPK) (FixMsg := FixMsg) (MutMsg := MutMsg) a) hSig H0
        (a, .com x) =
      H0 (a, .com x) :=
  extend_sigEmbed_nonSig a H0 hSig _ (by simp)

private theorem extend_sigEmbed_tag (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hSig : SanPK × FixMsg × R × R → R) (x : Nonce) (fm : FixMsg) (mm : MutMsg) :
    Function.extend (sigEmbed (SanPK := SanPK) a) hSig H0 (a, .tag x fm mm) =
      H0 (a, .tag x fm mm) :=
  extend_sigEmbed_nonSig a H0 hSig _ (by simp)

private noncomputable def blindSanitStep [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    Option (SanitSignFdhState Salt R State × R) →
      ProbComp (((SanPK × FixMsg × R × R) × SanitSignFdhState Salt R State) ⊕
        ((SanPK × FixMsg × R × R) × R))
  | st =>
    let advSt : Option (State × SanitSig Salt R) :=
      st.map fun (fs, y) =>
        (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, (fSig pkSig).symm y⟩)
    (B ⟨pkSig, a, advSt⟩).run (fun q => pure (H0 q)) >>= fun
      | .forge pkSan m sig =>
        let ch := H0 (a, .cham (sigChamInput m sig))
        let h := ch + fSan pkSan sig.rand
        pure (.inr ((pkSan, m.fixed, sig.tagCom, h), fSig pkSig sig.fdhPreimage))
      | .sign pkSan m st' => do
        let x ← $ᵗ Nonce
        let r ← $ᵗ R
        let tagCom := H0 (a, .com x)
        let tag := H0 (a, .tag x m.fixed m.mutable)
        let ch := H0 (a, .cham ⟨m.fixed, tagCom, m.mutable, tag⟩)
        let h := ch + fSan pkSan r
        return .inl ((pkSan, m.fixed, tagCom, h), ⟨st', tagCom, tag, r, a⟩)

private theorem prob_sanitFdhLoop_zero_le_blindMac [AddCommGroup R] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg]
    [DecidableEq Nonce] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hSig : SanPK × FixMsg × R × R → R)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (log : List (SanPK × FixMsg × R × R))
      (st : Option (SanitSignFdhState Salt R State × R)),
      Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) rem
          (log.map fun (pkSan, fm, tc, h) => SanitRoQuery.sig pkSan fm tc h)
          (st.map fun (fs, y) => (fs, ⟨a, (fSig pkSig).symm y⟩))).run
          fun q => pure (Function.extend (sigEmbed a) hSig H0 q)] ≤
        Pr[(blindMacLoop (blindSanitStep fSig fSan pkSig a H0 B) rem log st).run
          fun k => pure (hSig k)]
  | rem, log, st => by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [saltedFdhLoop, blindMacLoop, sanitSignToFdh, blindSanitStep]
    dsimp only
    rw [bind_assoc, run_bind, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    have hmapSt : (st.map fun (fs, y) => (fs, (⟨a, (fSig pkSig).symm y⟩ : SaltedFdhSig Salt R))).map
        (fun (fs, fdhSig) => (fs.advState,
          (⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩ : SanitSig Salt R))) =
        st.map (fun (fs, y) => (fs.advState,
          (⟨fs.salt, fs.tagCom, fs.tag, fs.rand, (fSig pkSig).symm y⟩ : SanitSig Salt R))) := by
      cases st <;> rfl
    rw [hmapSt,
      eval_run_eq_of_isQueryBounded_zero (hB _) (Function.extend (sigEmbed a) hSig H0) H0,
      PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge pkSan m sig =>
      let h := H0 (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand
      have hsig := (sigEmbed_injective (SanPK := SanPK) (Nonce := Nonce) a).extend_apply hSig H0
        (pkSan, m.fixed, sig.tagCom, h)
      simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
        extend_sigEmbed_cham]
      dsimp only [sigEmbed] at hsig
      rw [show H0 (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand = h from rfl, hsig]
      by_cases hwin : (pkSan, m.fixed, sig.tagCom, h) ∉ log ∧
          sig.salt = a ∧ fSig pkSig sig.fdhPreimage = hSig (pkSan, m.fixed, sig.tagCom, h)
      · have hmem : SanitRoQuery.sig (MutMsg := MutMsg) (Nonce := Nonce) pkSan m.fixed sig.tagCom
            h ∉ log.map (fun (p, fm, tc, h') => SanitRoQuery.sig p fm tc h') := by
          simpa [List.mem_map] using hwin.1
        rw [decide_eq_true ⟨hmem, hwin.2.1, hwin.2.2⟩, decide_eq_true ⟨hwin.1, hwin.2.2.symm⟩]
      · rw [decide_eq_false fun ⟨h1, h2, h3⟩ => hwin ⟨by simpa [List.mem_map] using h1, h2, h3⟩]
        simp
    | sign pkSan m st' =>
      simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        extend_sigEmbed_com, extend_sigEmbed_tag, extend_sigEmbed_cham]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        let k := (pkSan, m.fixed, H0 (a, .com x),
          H0 (a, .cham ⟨m.fixed, H0 (a, .com x), m.mutable, H0 (a, .tag x m.fixed m.mutable)⟩) +
            fSan pkSan r)
        have hsig := (sigEmbed_injective (SanPK := SanPK) (Nonce := Nonce) a).extend_apply hSig H0 k
        dsimp only [sigEmbed, k] at hsig
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, run_bind, run_query, pure_bind,
          hsig]
        exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          (prob_sanitFdhLoop_zero_le_blindMac fSig fSan pkSig a H0 hSig hB rem' (k :: log)
            (some (⟨st', H0 (a, .com x), H0 (a, .tag x m.fixed m.mutable), r, a⟩, hSig k)))

private theorem bfrom_sanitSignToFdh_zero_salt_le [AddCommGroup R]
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P q : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded 0) (pkSig : SigPK) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
            fun q => pure (H q)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card R : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (a : Salt) :
      ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
            fun q => pure (H q)] ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card R : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : ∑ H, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
            fun q => pure (H q)] ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      linarith [show (0 : ℝ) ≤ 1 / (Fintype.card R : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (O.toPMF_bind_bind_extend (e := sigEmbed a) (sigEmbed_injective a)
          (fun ⟨_, _, _, _⟩ hk => ha (Finset.mem_image.mpr ⟨sigEmbed a _, hk, rfl⟩))
          fun H => ProbComp.eval
            ((saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
              fun q => pure (H q))).symm
      simp_rw [Probability.PMF.bind_apply_toReal] at hres
      rw [hres]
      refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal,
          one_mul])
      refine (Finset.sum_le_sum fun hSig _ => mul_le_mul_of_nonneg_left
        (prob_sanitFdhLoop_zero_le_blindMac fSig fSan pkSig a H0 hSig hB q [] none)
        ENNReal.toReal_nonneg).trans ?_
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (blindSanitStep fSig fSan pkSig a H0 B) q [] none (fun _ => 0)
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

private theorem isQueryBounded_sanitSignToFdh [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] {T : ℕ} (fwdSan : SanPK → R → R)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge SigPK Salt R (SanitSignFdhState Salt R State)) :
    (sanitSignToFdh fwdSan B c).IsQueryBounded (T + 3) := by
  unfold sanitSignToFdh
  refine ((hB _).bind (m := 3) fun resp => ?_).mono le_rfl
  cases resp with
  | forge pkSan m sig =>
    exact ((IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  | sign pkSan m st' =>
    exact ((IsQueryBounded.sample ($ᵗ Nonce)).bind fun _ =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ =>
            (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Unified `(P, T)`-`BF-ROM` bound for `saltedFdhExp fSig q (sanitSignToFdh fSan B)`, valid at
all boundaries `P = 0`, `q = 0`, and `T = 0` (discharging `T = 0` unconditionally via the blind-MAC
bound and `T >= 1` via `SaltedFDH.bfrom_saltedFdh_le`). -/
public theorem bfrom_sanitSignToFdh_le [AddCommGroup R]
    [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedFdhExp fSig q)
      (sanitSignToFdh (fun pk => fSan pk) B)) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card R : ℝ) +
        (((q + 1) * (4 * T) : ℕ) : ℝ) *
          (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk)
            (fun pk => fSan pk) q T O B) : ℝ) := by
  by_cases hT : T = 0
  · subst hT
    have hsplit : (Game.succProbability (bfromGame O (saltedFdhExp fSig q)
        (sanitSignToFdh (fun pk => fSan pk) B)) : ℝ) =
        (Fintype.card SigPK : ℝ)⁻¹ * ∑ pkSig : SigPK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
            Pr[(saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) q [] none).run
              fun q => pure (H q)] := by
      rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
      simp_rw [saltedFdhExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun pk _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)
    have hPK : (Fintype.card SigPK : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := SigPK)
    rw [hsplit]
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pkSig _ =>
      bfrom_sanitSignToFdh_zero_salt_le fSig fSan O hB pkSig) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hPK, one_mul]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hB' : ∀ c, (sanitSignToFdh (fun pk => fSan pk) B c).IsQueryBounded (4 * T) := fun c =>
      (isQueryBounded_sanitSignToFdh (fun pk => fSan pk) hB c).mono (by omega)
    have hmain := bfrom_saltedFdh_le (q := q) (T := 4 * T) fSig O
      (sanitSignToFdh (fun pk => fSan pk) B) hB'
    simpa only [sanitSignTargetInvertGame, hTpos, ↓reduceIte] using hmain

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedSanitizableSig
