/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds -- shake: keep
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice -- shake: keep
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.ZeroQuery
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Immutability of Salted Sanitizable Signatures in `BF-ROM` and `AI-ROM`

Proves concrete `(P, T)`-`BF-ROM`, concrete `(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and
asymptotic `Filter.Eventually` `Negligible` Immutability bounds for salted random-oracle
sanitizable signatures against an adaptive `q`-signing-query malicious sanitizer holding the
sanitizer's trapdoor.

The proof reduces `immutExp` directly with zero loss to
`saltedFdhExp fSig q (sanitSignToFdh (fun pk => fSan pk) B)` and consumes the unified `BF-ROM`
bound `bfrom_sanitSignToFdh_le` (unconditional `P / |Salt| + 1 / |R|` at `T = 0`, and
`SaltedFDH.bfrom_saltedFdh_le` at `T >= 1`).

**Scope disclosure (intermediate reduction steps):** The `AI-ROM`, pure-ROM, and asymptotic
theorems below fall short of standalone computational TDP/OWP immutability security: each assumes
a bound (`hInv` / `hInvBound`) directly on the proof-built Bellare-Rogaway target-inversion game
`sanitSignTargetInvertGame` for a computationally unbounded `AIROMAdversary`, without an adversary
efficiency class or inverter efficiency witness (tracked in `#25914`). Standalone computational
TDP immutability remains open. For `T >= 1`, `hInvBound` requires `P n < |R n|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_immut_le`: concrete `(P, T)`-`BF-ROM` reduction
  `P / |Salt| + 1 / |R| + ((q + 1) * (4 * T)) * Pr[sanitSignTargetInvertGame]`.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_le_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_le_two_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_immut_zero_le_of_targetInvert_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM immutability reduction steps.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_immut_of_targetInvert_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` reduction step at the balanced budget
  `P n = (S n + n + 1) * ((q n + 1) * (T n + 4))`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

/-! ### Exact Zero-Loss Reduction from Immutability to Salted FDH -/

section BFROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

private theorem immutLoop_le_saltedFdhLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Nonce]
    [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (log : List (SanPK × FixMsg))
      (fdhLog : List (SanitRoQuery SanPK FixMsg MutMsg Nonce R))
      (fdhSt : Option (SanitSignFdhState Salt R State × SaltedFdhSig Salt R)),
      (∀ pkSan fm tc h, SanitRoQuery.sig pkSan fm tc h ∈ fdhLog → (pkSan, fm) ∈ log) →
      ProbComp.eval ((immutLoop fSig fSan pkSig a B rem log
        (fdhSt.map fun (fs, fdhSig) =>
          (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩))).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((saltedFdhLoop fSig pkSig a (sanitSignToFdh (fun pk => fSan pk) B) rem
        fdhLog fdhSt).run fun q => pure (H q)) true
  | rem, log, fdhLog, fdhSt, hinv => by
    rw [immutLoop, saltedFdhLoop, sanitSignToFdh, bind_assoc, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge pkSan m sig =>
      simp only [saltedSanitVerifyOracle, run_bind, run_query, run_pure, pure_bind,
        ProbComp.eval_pure]
      by_cases hwin : (pkSan, m.fixed) ∉ log ∧
          decide (sig.salt = a ∧ fSig pkSig sig.fdhPreimage =
            H (a, .sig pkSan m.fixed sig.tagCom
              (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand))) = true
      · have hnotMem : SanitRoQuery.sig pkSan m.fixed sig.tagCom
            (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand) ∉ fdhLog := fun hm =>
          hwin.1 (hinv _ _ _ _ hm)
        have hver := of_decide_eq_true hwin.2
        rw [decide_eq_true hwin, decide_eq_true ⟨hnotMem, hver.1, hver.2⟩]
      · rw [decide_eq_false hwin]
        simp
    | sign pkSan m st' =>
      cases rem with
      | zero =>
        simp [run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_const]
      | succ rem' =>
        simp only [saltedSanitSignOracle, run_bind, run_sample, run_query, run_pure, pure_bind,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind, PMF.bind_apply]
        refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
        refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
        exact immutLoop_le_saltedFdhLoop fSig fSan pkSig a H B rem'
          ((pkSan, m.fixed) :: log)
          (.sig pkSan m.fixed (H (a, .com x))
            (H (a, .cham ⟨m.fixed, H (a, .com x), m.mutable, H (a, .tag x m.fixed m.mutable)⟩) +
              fSan pkSan r) :: fdhLog)
          (some (⟨st', H (a, .com x), H (a, .tag x m.fixed m.mutable), r, a⟩,
            ⟨a, (fSig pkSig).symm (H (a, .sig pkSan m.fixed (H (a, .com x))
              (H (a, .cham ⟨m.fixed, H (a, .com x), m.mutable, H (a, .tag x m.fixed m.mutable)⟩) +
                fSan pkSan r)))⟩))
          fun pkSan' fm' tc' h' hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · injection heq with h1 h2
              subst h1 h2
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hinv _ _ _ _ hm')

/-- **BF-ROM Immutability Reduction.** Against any `P`-bit-fixing oracle `O`, every adaptive
`q`-signing-query malicious sanitizer `B` making at most `T` RO queries per round breaks
Immutability with probability at most
`P / |Salt| + 1 / |R| + ((q + 1) * (4 * T)) * Pr[sanitSignTargetInvertGame]`. Handles `P = 0`,
`q = 0`, and `T = 0` cleanly (unconditional `P / |Salt| + 1 / |R|` at `T = 0`). -/
public theorem bfrom_immut_le [AddCommGroup R]
    [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (immutExp fSig fSan q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card R : ℝ) +
        (((q + 1) * (4 * T) : ℕ) : ℝ) *
          (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk)
            (fun pk => fSan pk) q T O B) : ℝ) := by
  have hle : (Game.succProbability (bfromGame O (immutExp fSig fSan q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedFdhExp fSig q)
        (sanitSignToFdh (fun pk => fSan pk) B)) : ℝ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [bfromGame, evalAgainstOracle, PMF.bind_apply]
    refine tsum_le_tsum fun H => mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [immutExp, saltedFdhExp, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_apply]
    refine tsum_le_tsum fun pkSig => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
    exact immutLoop_le_saltedFdhLoop fSig fSan pkSig a H B q [] [] none (by simp)
  exact hle.trans (bfrom_sanitSignToFdh_le fSig fSan O B hB)

end BFROM

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Immutability Reduction Steps -/

section ConcreteAIROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_immut_le`, lifts the `(P, T)`-`BF-ROM` immutability reduction through bit-fixing
presampling for any `1 <= P` and `0 < slack`, assuming `hInv` directly on the proof-built
`sanitSignTargetInvertGame`. Standalone computational TDP immutability remains open. -/
public theorem airom_immut_le_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (immutGame fSig fSan q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 4) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card R : ℝ) +
            (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (immutExp fSig fSan q)
    (fun _ hB => isQueryBounded_immutExp fSig fSan hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_immut_le fSig fSan O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hInv O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_immut_le_of_targetInvert_le` to `(S + slack) * ((q + 1) * (T + 4)) <= P`. -/
public theorem airom_immut_le_two_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 4) : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (immutGame fSig fSan q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card R : ℝ) +
            (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (by omega)) hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_immut_le_of_targetInvert_le fSig fSan A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Intermediate reduction step (not a standalone computational security theorem): junk-free
pure-ROM (`S = 0`) immutability bound with no presampling budget `P` or failure `slack`. -/
public theorem airom_immut_zero_le_of_targetInvert_le {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State 0)
    (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hInv : (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (immutGame fSig fSan q A) : ℝ) ≤
      1 / (Fintype.card R : ℝ) + (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv := by
  rw [immutGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_immut_le (P := 0) (q := q) fSig fSan ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hInv
    (by positivity : (0 : ℝ) ≤ (((q + 1) * (4 * T) : ℕ) : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Immutability Lift -/

section Asymptotic

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : ℕ → Type}
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (SigPK n)] [∀ n, Nonempty (SigPK n)]
  [∀ n, Fintype (SanPK n)] [∀ n, DecidableEq (SanPK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (FixMsg n)] [∀ n, DecidableEq (FixMsg n)]
  [∀ n, Fintype (MutMsg n)] [∀ n, DecidableEq (MutMsg n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`airom_immut_le_two_of_targetInvert_le`, deduces negligible immutability advantage from a
negligible `Filter.Eventually` bound on `sanitSignTargetInvertGame` at the single balanced budget
`P n = (S n + n + 1) * ((q n + 1) * (T n + 4))`. Standalone computational TDP immutability remains
open. -/
public theorem negligible_airom_immut_of_targetInvert_le {S q T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (hInv : Negligible eps_inv)
    (fSig : ∀ n, SigPK n → R n ≃ R n) (fSan : ∀ n, SanPK n → R n ≃+ R n)
    (A : ∀ n, MalSanAdversary (SigPK n) (SanPK n) (Salt n) (FixMsg n) (MutMsg n) (Nonce n) (R n)
      (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × SanitRoQuery (SanPK n) (FixMsg n) (MutMsg n) (Nonce n)
          (R n)) (R n) ((S n + (n + 1)) * ((q n + 1) * (T n + 4)))) (σ : BitString (S n)),
        (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig n pk)
          (fun pk => fSan n pk) (q n) (T n) O ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (immutGame (fSig n) (fSan n) (q n) (A n))) := by
  have hInv4 : Negligible (fun n => 4 * eps_inv n) := by
    have hle : ∀ n, 4 * eps_inv n ≤ 4 * eps_inv n := fun _ => le_rfl
    negligible using hle
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := R) (S := S)
    (polyQ := fun n => (q n + 1) * (T n + 4)) ((hq.add (.const 1)).mul (hT.add (.const 4)))
    hSaltS hSalt hR hInv4 ?_
  filter_upwards [hInvBound] with n hInvn
  have hb := airom_immut_le_two_of_targetInvert_le (fSig n) (fSan n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 4) : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * (T n + 4)) : ℕ) : ℝ)) hInvn
  have ht3 : (((q n + 1) * (4 * T n) : ℕ) : ℝ) * (eps_inv n : ℝ) ≤
      (((q n + 1) * (T n + 4) : ℕ) : ℝ) * ((4 * eps_inv n : ℝ≥0) : ℝ) := by
    have hnat : (q n + 1) * (4 * T n) ≤ 4 * ((q n + 1) * (T n + 4)) := by
      calc (q n + 1) * (4 * T n) = 4 * ((q n + 1) * T n) := by ring
        _ ≤ 4 * ((q n + 1) * (T n + 4)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (q n + 1) (Nat.le_add_right _ 4))
    have hcast : (((q n + 1) * (4 * T n) : ℕ) : ℝ) ≤
        (4 * ((q n + 1) * (T n + 4) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hcast (NNReal.coe_nonneg (eps_inv n))
    push_cast at hmul ⊢
    linarith
  linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSanAdversary Unit Unit (BitString 16) Unit Unit Unit (Fin 8 → ZMod 2) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    (Game.succProbability (immutGame fSig fSan 1 A) : ℝ) < 1 / 4 := by
  intro fSig fSan A
  have h := airom_immut_le_two_of_targetInvert_le (S := 4) (q := 1) (T := 1) (P := 80)
    (slack := 4) (eps_inv := 1 / 256) fSig fSan A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig pk) (fun pk => fSan pk) O () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq ?_
      simp [ZMod.card]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hR, h2pow] at h
  linarith

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSanAdversary Unit Unit (BitString 8) Unit Unit Unit (Fin 8 → ZMod 2) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    (Game.succProbability (immutGame fSig fSan 1 A) : ℝ) ≤ 9 / 256 := by
  intro fSig fSan A
  have h := airom_immut_zero_le_of_targetInvert_le (q := 1) (T := 1) (eps_inv := 1 / 256)
    fSig fSan A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) <|
      (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig pk) (fun pk => fSan pk) ⟨∅, le_rfl, fun _ => 0⟩ () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq (by simp [ZMod.card])
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  rw [hR] at h
  linarith

private example :
    let fSig (n : ℕ) : Unit → (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := fun _ => Equiv.refl _
    let fSan (n : ℕ) : Unit → (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) := fun _ => AddEquiv.refl _
    let A (n : ℕ) : MalSanAdversary Unit Unit (BitString n) Unit Unit Unit (Fin n → ZMod 2)
        Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    Negligible (fun n => Game.succProbability (immutGame (fSig n) (fSan n) n (A n))) := by
  intro fSig fSan A
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_immut_of_targetInvert_le
    (eps_inv := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [ZMod.card]) hInv fSig fSan A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ =>
      (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig n pk) (fun pk => fSan n pk) O () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq (by simp [ZMod.card]))

end Cslib.Crypto.AIROM.SaltedSanitizableSig
