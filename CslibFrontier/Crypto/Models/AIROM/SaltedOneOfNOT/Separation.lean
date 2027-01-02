/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Bounds
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unsalted Separation for Salted Random-Oracle 1-out-of-n OT

Constructs a zero-random-oracle-query preprocessing adversary `unsaltedOneOfNOTTableAdversary`
against unsalted (`Salt = Unit`) 1-out-of-`n` OT using `S >= |G| * |G|` advice bits to store the
first bit of `H ((), pk, u, i0, oneOfNOTSenderKey ...)` indexed by `(pk, u) : G × G` for any
unchosen branch `i0 != c` (requiring no injectivity hypothesis on `k ↦ k • g`).

Proves exact advantage `1 / 2` in `Real` vs `Rand-except-c` and exact advantage `1` in left-vs-right
`IND-CPA` (agreeing at `c`), yielding `salted_vs_unsalted_oneOfNOT_separation` at `q = 3`,
`G = ZMod 3`, `g = 1`, `n = 2`, `c = 0`, `i0 = 1`, `mLen = 1`, `S = 9`, `T = 0`, and
`Salt = BitString 12` (`1 / 2` and `1` unsalted vs `< 1 / 4` salted in both games).

Closed `T = 1` non-vacuity witnesses and winning witnesses for every public security game are
included at the end of this module (and in `SqDH.lean` for `saltedSqDH*`/`saltedCDH*`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.unsaltedOneOfNOTTableAdversary`: zero-RO-query preprocessing
  distinguisher against unsalted (`Salt = Unit`) 1-out-of-`n` OT.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_unsaltedOneOfNOTTableAdversary`: zero queries.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.advantage_unsaltedOneOfNOTTableAdversary_realRand_eq`:
  exact `IND$-CPA` advantage `1 / 2`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.advantage_unsaltedOneOfNOTTableAdversary_lr_eq`:
  exact `IND-CPA` advantage `1`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.salted_vs_unsalted_oneOfNOT_separation`: concrete separation.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted `|G| ^ 2`-Bit Table Distinguisher -/

private noncomputable def otFirstBit {G : Type} (q : ℕ) [AddCommGroup G] [Module (ZMod q) G]
    {n mLen : ℕ} (g : G) (i₀ : Fin n)
    (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1)) (pk u : G) : Bool :=
  open scoped Classical in
  if h : ∃ x r : ZMod q, x • g = pk ∧ r • g = u then
    H ((), pk, u, i₀, oneOfNOTSenderKey g h.choose u i₀) 0
  else false

private theorem otFirstBit_smul {G : Type} {q n mLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (c i₀ : Fin n) (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1))
    (x r : ZMod q) :
    otFirstBit q g i₀ H (x • g) (oneOfNOTReceiverMsg g (x • g) c r) =
      H ((), x • g, oneOfNOTReceiverMsg g (x • g) c r, i₀,
        oneOfNOTSenderKey g x (oneOfNOTReceiverMsg g (x • g) c r) i₀) 0 := by
  let u := oneOfNOTReceiverMsg g (x • g) c r
  have hex : ∃ x' r' : ZMod q, x' • g = x • g ∧ r' • g = u :=
    ⟨x, (c.val : ZMod q) * x + r, rfl, by simp [u, oneOfNOTReceiverMsg, add_smul, mul_smul]⟩
  rw [otFirstBit, dite_eq_left hex]
  obtain ⟨hx', hr'⟩ := hex.choose_spec.choose_spec
  have hkey : oneOfNOTSenderKey g hex.choose u i₀ = oneOfNOTSenderKey g x u i₀ := by
    have hxu : hex.choose • u = x • u :=
      calc hex.choose • u
          = hex.choose • (hex.choose_spec.choose • g) := congrArg (hex.choose • ·) hr'.symm
        _ = hex.choose_spec.choose • (hex.choose • g) := by
            rw [← mul_smul, mul_comm, mul_smul]
        _ = hex.choose_spec.choose • (x • g) := congrArg (hex.choose_spec.choose • ·) hx'
        _ = x • (hex.choose_spec.choose • g) := by rw [← mul_smul, mul_comm, mul_smul]
        _ = x • u := congrArg (x • ·) hr'
    have hxsq : hex.choose • (hex.choose • g) = x • (x • g) :=
      calc hex.choose • (hex.choose • g)
          = hex.choose • (x • g) := congrArg (hex.choose • ·) hx'
        _ = x • (hex.choose • g) := by rw [← mul_smul, mul_comm, mul_smul]
        _ = x • (x • g) := congrArg (x • ·) hx'
    simp only [oneOfNOTSenderKey, smul_sub, hxu, smul_comm hex.choose (i₀.val : ZMod q),
      smul_comm x (i₀.val : ZMod q), hxsq]
  exact congrArg (fun k => H ((), x • g, u, i₀, k) 0) hkey

private noncomputable def otTableAdvice {G : Type} [Fintype G] {q n mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) (i₀ : Fin n)
    (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1)) : BitString S :=
  fun k =>
    if h : k.val < Fintype.card (G × G) then
      let p := (Fintype.equivFin (G × G)).symm ⟨k.val, h⟩
      otFirstBit q g i₀ H p.1 p.2
    else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) 1-out-of-`n` OT using
`S >= |G| * |G|` advice bits to store the first bit of branch `i0 != c` indexed by `(pk, u)`. -/
public noncomputable def unsaltedOneOfNOTTableAdversary {G Req : Type} [Fintype G]
    {q n mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (c i₀ : Fin n) (req : Req) (hS : Fintype.card G * Fintype.card G ≤ S) :
    SaltedOneOfNOTAdversary Unit G G Req q n (mLen + 1) S where
  preprocess H := otTableAdvice (q := q) g i₀ H
  online σ v :=
    match v.reply with
    | none => pure (Sum.inl (req, v.pk))
    | some (pk, ct) =>
      let u := oneOfNOTReceiverMsg g pk c v.recRand
      let idx := Fintype.equivFin (G × G) (pk, u)
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod] using hS)
      pure (Sum.inr (ct i₀ 0 == σ ⟨idx.val, hlt⟩))

/-- `unsaltedOneOfNOTTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOneOfNOTTableAdversary {G Req : Type} [Fintype G]
    {q n mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (c i₀ : Fin n) (req : Req) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ v => by
    dsimp only [unsaltedOneOfNOTTableAdversary]
    cases v.reply <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_table_real_eq {G Req : Type} [Fintype G] [DecidableEq G]
    {q n mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (c i₀ : Fin n) (sel : Req → Fin n → BitString (mLen + 1)) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.succProbability (airomGame (saltedOneOfNOTRealExp q g c sel)
      (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS)) : ℝ) =
      if sel req i₀ 0 then 0 else 1 := by
  have hrun (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1))
      (a : Unit) (x r : ZMod q) :
      Pr[(saltedOneOfNOTRealLoop g c sel a x r
        ((unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS).online
          (otTableAdvice (q := q) g i₀ H))).run fun d => pure (H d)] =
      if sel req i₀ 0 then 0 else 1 := by
    cases a
    let u := oneOfNOTReceiverMsg g (x • g) c r
    have hlt : (Fintype.equivFin (G × G) (x • g, u)).val < Fintype.card G * Fintype.card G := by
      simpa only [Fintype.card_prod] using (Fintype.equivFin (G × G) (x • g, u)).isLt
    have hidx : otTableAdvice (q := q) (S := S) g i₀ H
        ⟨(Fintype.equivFin (G × G) (x • g, u)).val, lt_of_lt_of_le hlt hS⟩ =
        H ((), x • g, u, i₀, oneOfNOTSenderKey g x u i₀) 0 := by
      simp only [otTableAdvice, Fintype.card_prod, dite_eq_left hlt]
      have hsymm : (Fintype.equivFin (G × G)).symm
          ⟨(Fintype.equivFin (G × G) (x • g, u)).val,
            by simpa only [Fintype.card_prod] using hlt⟩ = (x • g, u) :=
        (Fintype.equivFin (G × G)).symm_apply_apply (x • g, u)
      rw [hsymm, otFirstBit_smul]
    simp only [saltedOneOfNOTRealLoop, unsaltedOneOfNOTTableAdversary, run_bind, run_pure,
      pure_bind, ProbComp.eval_bind]
    have hpads := eval_run_oneOfNOTQueryPads g PUnit.unit x u H n le_rfl
    change Pr[(ProbComp.eval ((oneOfNOTQueryPads g PUnit.unit x u n le_rfl).run
      fun d => pure (H d))).bind fun pads =>
        ProbComp.eval (pure ((sel req i₀ + pads i₀) 0 ==
          otTableAdvice (q := q) (S := S) g i₀ H
            ⟨(Fintype.equivFin (G × G) (x • g, u)).val, lt_of_lt_of_le hlt hS⟩))] = _
    rw [hpads, ProbComp.eval_pure, PMF.pure_bind]
    simp only [i₀.isLt, ↓reduceIte, hidx]
    have hbit : (sel req i₀ + H ((), x • g, u, i₀, oneOfNOTSenderKey g x u i₀)) 0 =
        xor (sel req i₀ 0) (H ((), x • g, u, i₀, oneOfNOTSenderKey g x u i₀) 0) := rfl
    rw [hbit]
    cases sel req i₀ 0 <;> cases H ((), x • g, u, i₀, oneOfNOTSenderKey g x u i₀) 0 <;>
      simp [ProbComp.eval_pure]
  have hinner (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1)) :
      Pr[(saltedOneOfNOTRealExp q g c sel
        ((unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS).online
          (otTableAdvice (q := q) g i₀ H))).run fun d => pure (H d)] =
      if sel req i₀ 0 then 0 else 1 := by
    simp only [saltedOneOfNOTRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, hrun H, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hcongr : ∑ H, (uniformOracle (SaltedOneOfNOTDomain Unit G n) (BitString (mLen + 1)) H).toReal
        * Pr[(saltedOneOfNOTRealExp q g c sel
          ((unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS).online
            (otTableAdvice (q := q) g i₀ H))).run fun d => pure (H d)] =
      ∑ H, (uniformOracle (SaltedOneOfNOTDomain Unit G n) (BitString (mLen + 1)) H).toReal *
        (if sel req i₀ 0 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl fun H _ => by rw [hinner H]
  exact hcongr.trans (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem eval_samplePads_coord_ne {G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (a : Unit) (x : ZMod q) (c i₀ : Fin n) (hne : i₀ ≠ c) (u : G)
    (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1)) (b : Bool) :
    ∀ (k : ℕ) (hk : k ≤ n), i₀.val < k →
      ProbComp.eval (((oneOfNOTSamplePads g a x c u k hk).run fun d => pure (H d)) >>=
        fun pads => pure (pads i₀ 0 == b)) true = 2⁻¹
  | 0, _, hi₀ => absurd hi₀ (Nat.not_lt_zero _)
  | k + 1, hk, hi₀ => by
    simp only [oneOfNOTSamplePads, run_bind, ProbComp.eval_bind, PMF.bind_bind]
    by_cases heq : i₀ = ⟨k, hk⟩
    · have hck : (⟨k, hk⟩ : Fin n) ≠ c := heq ▸ hne
      simp only [ite_eq_right hck, run_bind, run_sample, run_pure,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      have hconst (pads : Fin n → BitString (mLen + 1)) :
          ((PMF.uniformOfFintype (BitString (mLen + 1))).bind fun pad =>
            PMF.pure (Function.update pads ⟨k, hk⟩ pad i₀ 0 == b)) true = 2⁻¹ := by
        simp only [heq, Function.update_self]
        have hbeq : (fun pad : BitString (mLen + 1) => PMF.pure (pad 0 == b)) =
            fun pad => PMF.pure (decide (b = pad 0)) :=
          funext fun pad => congrArg PMF.pure (by cases pad 0 <;> cases b <;> rfl)
        rw [hbeq]
        simpa only [Fintype.card_bool, Nat.cast_ofNat] using
          Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (mLen + 1)) (α := Bool) 0 b
      rw [PMF.bind_apply]
      refine (tsum_congr fun pads => congrArg (_ * ·) (hconst pads)).trans ?_
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · have hlt : i₀.val < k := by
        have hne' : i₀.val ≠ k := fun h => heq (Fin.ext h)
        omega
      have ih := eval_samplePads_coord_ne g a x c i₀ hne u H b k (Nat.le_of_succ_le hk) hlt
      simp only [ProbComp.eval_bind, ProbComp.eval_pure] at ih
      by_cases hck : (⟨k, hk⟩ : Fin n) = c
      · simp only [ite_eq_left hck, run_bind, run_query, run_pure, pure_bind,
          ProbComp.eval_pure, PMF.pure_bind, Function.update_of_ne heq]
        exact ih
      · simp only [ite_eq_right hck, run_bind, run_sample, run_pure,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind, Function.update_of_ne heq, PMF.bind_const]
        exact ih

/-- **Unsalted `IND$-CPA` Break.** Exact advantage `1 / 2` with zero RO queries and
`S >= |G| * |G|` advice bits for any unchosen index `i0 != c`. -/
public theorem advantage_unsaltedOneOfNOTTableAdversary_realRand_eq {G : Type}
    [Fintype G] [DecidableEq G] {q n mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (c i₀ : Fin n) (hne : i₀ ≠ c) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (saltedOneOfNOTRealGame (Salt := Unit) q g c
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ (fun _ _ => false) hS))
      (saltedOneOfNOTRandGame (Salt := Unit) q g c
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ (fun _ _ => false) hS))
      : ℝ) = 1 / 2 := by
  let A := unsaltedOneOfNOTTableAdversary (G := G) (Req := Fin n → BitString (mLen + 1))
    (q := q) (mLen := mLen) g c i₀ (fun _ _ => false) hS
  have hreal : (Game.succProbability (saltedOneOfNOTRealGame (Salt := Unit) q g c A) : ℝ) = 1 :=
    succProb_table_real_eq g c i₀ id (fun _ _ => false) hS
  have hrand : (Game.succProbability (saltedOneOfNOTRandGame (Salt := Unit) q g c A) : ℝ) =
      1 / 2 := by
    have hloop (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1))
        (a : Unit) (x r : ZMod q) :
        ProbComp.eval ((saltedOneOfNOTRandLoop g c id a x r (A.online (A.preprocess H))).run
          fun d => pure (H d)) true = 2⁻¹ := by
      cases a
      unfold saltedOneOfNOTRandLoop
      dsimp only [A, unsaltedOneOfNOTTableAdversary]
      simp only [run_bind, run_pure, pure_bind, hne, ↓reduceIte]
      exact eval_samplePads_coord_ne g PUnit.unit x c i₀ hne
        (oneOfNOTReceiverMsg g (x • g) c r) H
        (otTableAdvice (q := q) (S := S) g i₀ H
          ⟨↑((Fintype.equivFin (G × G)) (x • g, oneOfNOTReceiverMsg g (x • g) c r)),
            lt_of_lt_of_le (Fintype.equivFin (G × G) _).isLt
              (by simpa only [Fintype.card_prod] using hS)⟩)
        n le_rfl i₀.isLt
    have hinner (H : SaltedOneOfNOTDomain Unit G n → BitString (mLen + 1)) :
        ProbComp.eval ((saltedOneOfNOTRandExp q g c id (A.online (A.preprocess H))).run
          fun d => pure (H d)) true = 2⁻¹ := by
      simp only [saltedOneOfNOTRandExp, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_apply, hloop H, ENNReal.tsum_mul_right, PMF.tsum_coe,
        one_mul]
    rw [Game.coe_succProbability, saltedOneOfNOTRandGame, airomGame, PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Left-vs-Right `IND-CPA` Break.** Exact advantage `1` with zero RO queries and
`S >= |G| * |G|` advice bits for any unchosen index `i0 != c`. -/
public theorem advantage_unsaltedOneOfNOTTableAdversary_lr_eq {G : Type}
    [Fintype G] [DecidableEq G] {q n mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (c i₀ : Fin n) (hne : i₀ ≠ c) (hS : Fintype.card G * Fintype.card G ≤ S) :
    let req : (Fin n → BitString (mLen + 1)) × (Fin n → BitString (mLen + 1)) :=
      (fun _ _ => false, fun _ _ => true)
    (Game.advantage
      (saltedOneOfNOTLRGame (Salt := Unit) q g c false
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS))
      (saltedOneOfNOTLRGame (Salt := Unit) q g c true
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS))
      : ℝ) = 1 := by
  intro req
  have hL : (Game.succProbability (saltedOneOfNOTLRGame (Salt := Unit) q g c false
      (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS)) : ℝ) = 1 := by
    have heq : (saltedOneOfNOTLRGame (Salt := Unit) q g c false
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS)) =
      airomGame (saltedOneOfNOTRealExp q g c (lrSelect c false))
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS) := rfl
    rw [heq, succProb_table_real_eq (q := q) g c i₀ (lrSelect c false) req hS]
    simp [lrSelect, req]
  have hR : (Game.succProbability (saltedOneOfNOTLRGame (Salt := Unit) q g c true
      (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS)) : ℝ) = 0 := by
    have heq : (saltedOneOfNOTLRGame (Salt := Unit) q g c true
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS)) =
      airomGame (saltedOneOfNOTRealExp q g c (lrSelect c true))
        (unsaltedOneOfNOTTableAdversary (q := q) (mLen := mLen) g c i₀ req hS) := rfl
    rw [heq, succProb_table_real_eq (q := q) g c i₀ (lrSelect c true) req hS]
    simp [lrSelect, req, hne]
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted 1-out-of-`n` OT Separation.** At `q = 3`, `G = ZMod 3`, `g = 1`, `n = 2`,
`c = 0`, `i0 = 1`, `mLen = 1`, `S = 9`, and `T = 0`: unsalted achieves exact advantage `1 / 2`
(`IND$-CPA` except `c`) and `1` (`IND-CPA`), while every `(9, 0)`-`AI-ROM` adversary against
`Salt = BitString 12` achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_oneOfNOT_separation :
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9),
      let advR := unsaltedOneOfNOTTableAdversary (G := ZMod 3)
        (Req := Fin 2 → BitString 1) (q := 3) (mLen := 0) (1 : ZMod 3) 0 1 (fun _ _ => false) hS
      let advL := unsaltedOneOfNOTTableAdversary (G := ZMod 3)
        (Req := (Fin 2 → BitString 1) × (Fin 2 → BitString 1)) (q := 3) (mLen := 0)
        (1 : ZMod 3) 0 1 (fun _ _ => false, fun _ _ => true) hS
      advR.IsQueryBounded 0 ∧
      (Game.advantage (saltedOneOfNOTRealGame (Salt := Unit) 3 (1 : ZMod 3) 0 advR)
        (saltedOneOfNOTRandGame (Salt := Unit) 3 (1 : ZMod 3) 0 advR) : ℝ) = 1 / 2 ∧
      (Game.advantage (saltedOneOfNOTLRGame (Salt := Unit) 3 (1 : ZMod 3) 0 false advL)
        (saltedOneOfNOTLRGame (Salt := Unit) 3 (1 : ZMod 3) 0 true advL) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedOneOfNOTAdversary (BitString 12) (ZMod 3) State (Fin 2 → BitString 1) 3 2 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOneOfNOTRealGame 3 (1 : ZMod 3) 0 A)
        (saltedOneOfNOTRandGame 3 (1 : ZMod 3) 0 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedOneOfNOTAdversary (BitString 12) (ZMod 3) State
        ((Fin 2 → BitString 1) × (Fin 2 → BitString 1)) 3 2 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOneOfNOTLRGame 3 (1 : ZMod 3) 0 false A)
        (saltedOneOfNOTLRGame 3 (1 : ZMod 3) 0 true A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9 := by simp [ZMod.card]
  have hg3 : Function.Injective fun k : ZMod 3 => k • (1 : ZMod 3) := fun x y h => by
    simpa [smul_eq_mul] using h
  have hunit3 : ∀ i j : Fin 2, i ≠ j → IsUnit ((j.val : ZMod 3) - (i.val : ZMod 3)) :=
    fun _ _ h => isUnit_sub_of_prime (by decide : 2 ≤ 3) h
  have haux {adv : ℝ}
      (h : adv ≤ ((2048 : ℕ) : ℝ) / ((Fintype.card (BitString 12) : ℝ) * (3 : ℝ) ^ 2) + 0 +
        2 * Real.log 2 * ((9 : ℝ) + 4) * ((2 : ℕ) : ℝ) / (2048 : ℝ) + (2 : ℝ) ^ (-(4 : ℝ))) :
      adv < 1 / 4 := by
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    push_cast at h
    linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedOneOfNOTTableAdversary _ _ _ _ hS,
    advantage_unsaltedOneOfNOTTableAdversary_realRand_eq _ 0 1 (by decide) hS,
    advantage_unsaltedOneOfNOTTableAdversary_lr_eq _ 0 1 (by decide) hS⟩, ?_, ?_⟩
  · intro State A hA
    have h := airom_saltedOneOfNOTRealRand_of_sqdh_le (1 : ZMod 3) hg3 0 hunit3 A hA
      (P := 2048) (by norm_num) (slack := 4) (by norm_num) (eps := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    exact haux (by simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul,
      Nat.reduceSub, Nat.cast_ofNat] using h)
  · intro State A hA
    have h := airom_saltedOneOfNOTLR_of_sqdh_le (1 : ZMod 3) hg3 0 hunit3 A hA
      (P := 2048) (by norm_num) (slack := 4) (by norm_num) (eps := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    exact haux (by simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul,
      Nat.reduceSub, Nat.cast_ofNat] using h)

/-! ### Closed `T = 1` Non-Vacuity and Game-Winning Witnesses -/

private theorem injective_smul_one_zmod (p : ℕ) :
    Function.Injective fun k : ZMod p => k • (1 : ZMod p) := fun _ _ h => by
  simpa [smul_eq_mul] using h

private noncomputable def stage1QueryOnline {Salt Req : Type} {p n mLen : ℕ}
    (c : Fin n) (mk : BitString mLen → Req) :
    SaltedOneOfNOTOnline Salt (ZMod p) Unit Req p n mLen := fun v =>
  match v.reply with
  | none => ProbOracleComp.query (v.salt, v.pk, 0, c, 0) >>= fun pad => pure (Sum.inl (mk pad, ()))
  | some _ => pure (Sum.inr false)

private theorem isQueryBounded_stage1QueryOnline {Salt Req : Type} {p n mLen : ℕ}
    (c : Fin n) (mk : BitString mLen → Req) :
    ∀ v, (stage1QueryOnline (Salt := Salt) (p := p) c mk v).IsQueryBounded 1 := fun v => by
  dsimp only [stage1QueryOnline]
  cases v.reply
  · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ 1

private theorem prob_oneOfNOTToSqDH_stage1_query_zero {Salt Req : Type} {p n mLen : ℕ}
    [Fact p.Prime] (c : Fin n) (selC : Req → BitString mLen) (mk : BitString mLen → Req)
    (inp : SaltedPKInput Salt (ZMod p))
    (H : SaltedOneOfNOTDomain Salt (ZMod p) n → BitString mLen) :
    Pr[(fun w => decide (w = (0 : ZMod p))) <$>
      (oneOfNOTToSqDH (1 : ZMod p) c selC 1 (stage1QueryOnline c mk) inp).run
        fun d => pure (H d)] = 1 := by
  have hinner (r : ZMod p) :
      ((ProbComp.eval ((do
        let log ← oneOfNOTTwoStageLog (1 : ZMod p) c selC inp.salt inp.pk r
          (stage1QueryOnline c mk)
        let idx ← ProbOracleComp.sample ($ᵗ Fin 2)
        let u := oneOfNOTReceiverMsg (1 : ZMod p) inp.pk c r
        let (_, _, _, i, k) := log.getD idx.val (inp.salt, inp.pk, u, c, 0)
        pure (((c.val : ZMod p) - (i.val : ZMod p))⁻¹ • (k - r • inp.pk))).run
          fun d => pure (H d))).map fun w => decide (w = 0)) = PMF.pure true := by
    have hlog : (ProbOracleComp.simulateState (otTrace Salt (ZMod p) n mLen)
        (stage1QueryOnline c mk ⟨inp.salt, inp.pk, r, none⟩)).run [] =
        ProbOracleComp.query (inp.salt, inp.pk, 0, c, 0) >>= fun pad =>
          pure (Sum.inl (mk pad, ()), [(inp.salt, inp.pk, 0, c, 0)]) := by
      dsimp only [stage1QueryOnline]
      rw [simulateState_bind, simulateState_query, StateT.run_bind]
      simp only [StateT.run, otTrace, OracleComp.traceHandler_apply, simulateState_pure,
        List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
      rfl
    unfold oneOfNOTTwoStageLog
    rw [hlog]
    simp only [stage1QueryOnline, simulateState_pure, StateT.run_pure, run_bind, run_query,
      run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
    refine (congrArg (PMF.bind _) (funext fun idx => ?_)).trans (PMF.bind_const _ _)
    fin_cases idx <;> simp [sub_self, ZMod.inv_zero]
  unfold oneOfNOTToSqDH
  dsimp only
  rw [ProbComp.eval_map, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.map_bind]
  rw [congrArg (PMF.bind _) (funext hinner), PMF.bind_const]
  simp

private theorem stage1_sqdh_le {Salt Req : Type} {n mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt (ZMod 17) n) (BitString mLen) P)
    (c : Fin n) (selC : Req → BitString mLen) (mk : BitString mLen → Req) :
    (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractSqDHExp (1 : ZMod 17) c selC 1 (stage1QueryOnline c mk))) : ℝ) ≤
    1 / 17 :=
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  prob_const_zero_sqdh_le O _ fun inp H =>
    prob_oneOfNOTToSqDH_stage1_query_zero c selC mk inp H

private example :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedOneOfNOTDomain (BitString 4) (ZMod 17) 2) (BitString 2) 4 :=
      { fixed := ∅, card_le := by norm_num, vals := fun _ _ => false }
    let B := stage1QueryOnline (Salt := BitString 4) (p := 17) (0 : Fin 2)
      fun pad : BitString 2 => fun _ : Fin 2 => pad
    (Game.advantage (bfromGame O (saltedOneOfNOTRealExp 17 (1 : ZMod 17) 0 id) B)
      (bfromGame O (saltedOneOfNOTRandExp 17 (1 : ZMod 17) 0 id) B) : ℝ) < 1 := by
  intro _ O B
  have hbd := bfrom_saltedOneOfNOTRealRand_le (1 : ZMod 17) (injective_smul_one_zmod 17) 0
    (fun _ _ h => isUnit_sub_of_prime (by decide : 2 ≤ 17) h) O B
    (isQueryBounded_stage1QueryOnline 0 _)
  have hsq := stage1_sqdh_le O 0 (fun req => req 0) (fun pad _ => pad)
  dsimp only [B] at hbd ⊢
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hsq ⊢
  refine lt_of_le_of_lt hbd ?_
  calc (1 : ℝ) / 1156 + 2 * _ ≤ (1 : ℝ) / 1156 + 2 * (1 / 17) := by
          gcongr
          convert hsq
          congr!
    _ < 1 := by norm_num

private example :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedOneOfNOTDomain (BitString 4) (ZMod 17) 2) (BitString 2) 4 :=
      { fixed := ∅, card_le := by norm_num, vals := fun _ _ => false }
    let B := stage1QueryOnline (Salt := BitString 4) (p := 17) (0 : Fin 2)
      fun pad : BitString 2 => (fun _ : Fin 2 => pad, fun _ : Fin 2 => fun _ : Fin 2 => false)
    (Game.advantage (bfromGame O (saltedOneOfNOTLRExp 17 (1 : ZMod 17) 0 false) B)
      (bfromGame O (saltedOneOfNOTLRExp 17 (1 : ZMod 17) 0 true) B) : ℝ) < 1 := by
  intro _ O B
  have hbd := bfrom_saltedOneOfNOTLR_le (1 : ZMod 17) (injective_smul_one_zmod 17) 0
    (fun _ _ h => isUnit_sub_of_prime (by decide : 2 ≤ 17) h) O B
    (isQueryBounded_stage1QueryOnline 0 _)
  have hsq := stage1_sqdh_le O 0
    (fun p : (Fin 2 → BitString 2) × (Fin 2 → BitString 2) => p.1 0)
    (fun pad : BitString 2 => (fun _ : Fin 2 => pad, fun _ : Fin 2 => fun _ : Fin 2 => false))
  dsimp only [B] at hbd
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hsq ⊢
  linarith

private example :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let A : SaltedOneOfNOTAdversary (BitString 8) (ZMod 17) Unit (Fin 2 → BitString 2) 17 2 2 4 :=
      { preprocess := fun _ _ => false, online := fun _ => stage1QueryOnline 0 fun pad _ => pad }
    (Game.advantage (saltedOneOfNOTRealGame 17 (1 : ZMod 17) 0 A)
      (saltedOneOfNOTRandGame 17 (1 : ZMod 17) 0 A) : ℝ) < 1 := by
  intro _ A
  have hbd := airom_saltedOneOfNOTRealRand_of_sqdh_le (1 : ZMod 17) (injective_smul_one_zmod 17) 0
    (fun _ _ h => isUnit_sub_of_prime (by decide : 2 ≤ 17) h) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_stage1QueryOnline 0 _)
    (P := 512) (by norm_num) (slack := 4) (by norm_num) (eps := 1 / 17)
    fun O _ => stage1_sqdh_le O 0 (fun req => req 0) (fun pad _ => pad)
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  rw [h2pow] at hbd
  norm_num at hbd ⊢
  linarith

private example :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let A : SaltedOneOfNOTAdversary (BitString 4) (ZMod 17) Unit (Fin 2 → BitString 2) 17 2 2 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => stage1QueryOnline 0 fun pad _ => pad }
    (Game.advantage (saltedOneOfNOTRealGame 17 (1 : ZMod 17) 0 A)
      (saltedOneOfNOTRandGame 17 (1 : ZMod 17) 0 A) : ℝ) ≤ 2 / 17 := by
  intro _ A
  have hbd := airom_saltedOneOfNOTRealRand_zero_of_sqdh_le (1 : ZMod 17)
    (injective_smul_one_zmod 17) 0 (fun _ _ h => isUnit_sub_of_prime (by decide : 2 ≤ 17) h) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_stage1QueryOnline 0 _)
    (eps := 1 / 17) (stage1_sqdh_le _ 0 (fun req => req 0) (fun pad _ => pad))
  linarith

private example :
    let A : SaltedOneOfNOTAdversary Unit (ZMod 2) Unit (Fin 2 → BitString 1) 2 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure (Sum.inr true) }
    Game.succProbability (saltedOneOfNOTRealGame 2 (1 : ZMod 2) 0 A) = 1 := by
  intro A
  rw [← NNReal.coe_inj]
  simp [saltedOneOfNOTRealGame, airomGame, saltedOneOfNOTRealExp, saltedOneOfNOTRealLoop, A,
    Game.coe_succProbability, run_bind, run_sample, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_const]

private example :
    let A : SaltedOneOfNOTAdversary Unit (ZMod 2) Unit (Fin 2 → BitString 1) 2 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure (Sum.inr true) }
    Game.succProbability (saltedOneOfNOTRandGame 2 (1 : ZMod 2) 0 A) = 1 := by
  intro A
  rw [← NNReal.coe_inj]
  simp [saltedOneOfNOTRandGame, airomGame, saltedOneOfNOTRandExp, saltedOneOfNOTRandLoop, A,
    Game.coe_succProbability, run_bind, run_sample, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_const]

private example :
    let A : SaltedOneOfNOTAdversary Unit (ZMod 2) Unit
        ((Fin 2 → BitString 1) × (Fin 2 → BitString 1)) 2 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure (Sum.inr true) }
    Game.succProbability (saltedOneOfNOTLRGame 2 (1 : ZMod 2) 0 false A) = 1 := by
  intro A
  rw [← NNReal.coe_inj]
  simp [saltedOneOfNOTLRGame, airomGame, saltedOneOfNOTLRExp, saltedOneOfNOTRealExp,
    saltedOneOfNOTRealLoop, A, Game.coe_succProbability, run_bind, run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]

private example :
    let A : AIROMAdversary (SaltedOneOfNOTDomain Unit (ZMod 2) 2) (BitString 1) 0
        (SaltedPKInput Unit (ZMod 2)) (SaltedOneOfNOTTwoIndexOutput (ZMod 2) 2) :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure ⟨0, 0, 1, 0, 0⟩ }
    (Game.succProbability (saltedOneOfNOTTwoIndexGame 2 (1 : ZMod 2) A) : ℝ) = 1 / 2 := by
  intro A
  rw [Game.coe_succProbability, saltedOneOfNOTTwoIndexGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  dsimp only [A]
  have hi (H : SaltedOneOfNOTDomain Unit (ZMod 2) 2 → BitString 1) :
      Pr[(saltedOneOfNOTTwoIndexExp 2 (1 : ZMod 2)
        (fun _ => pure ⟨0, 0, 1, 0, 0⟩)).run fun d => pure (H d)] = 1 / 2 := by
    simp only [saltedOneOfNOTTwoIndexExp, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, Fintype.card_unique, ZMod.card,
      Nat.cast_one, Nat.cast_ofNat, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, div_one]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp [oneOfNOTSenderKey]
  simp_rw [hi, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private example :
    let p : ℕ → ℕ := fun lam => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ lam)))
    letI : ∀ lam, Fact (Nat.Prime (p lam)) := fun lam =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ lam)))).2⟩
    let A (lam : ℕ) : SaltedOneOfNOTAdversary (BitString lam) (ZMod (p lam)) Unit
        (Fin 2 → BitString 2) (p lam) 2 2 lam :=
      { preprocess := fun _ _ => false
        online := fun _ => stage1QueryOnline 0 fun pad _ => pad }
    Negligible fun lam =>
      Game.advantage (saltedOneOfNOTRealGame (p lam) (1 : ZMod (p lam)) 0 (A lam))
        (saltedOneOfNOTRandGame (p lam) (1 : ZMod (p lam)) 0 (A lam)) := by
  intro p A
  have (lam : ℕ) : Fact (Nat.Prime (p lam)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ lam)))).2⟩
  have hpGe (lam : ℕ) : 2 ^ lam ≤ p lam :=
    (le_max_right 4 (2 ^ lam)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ lam)))).1
  have hSD : Negligible fun lam =>
      (lam : ℝ≥0) / ((Fintype.card (BitString lam) : ℝ≥0) * (p lam : ℝ≥0) ^ 2) := by
    have hle : ∀ lam : ℕ,
        (lam : ℝ≥0) / ((Fintype.card (BitString lam) : ℝ≥0) * (p lam : ℝ≥0) ^ 2) ≤
        (lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := fun lam => by
      have hp1 : (1 : ℝ≥0) ≤ (p lam : ℝ≥0) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : (p lam).Prime).pos)
      have hcard : (Fintype.card (BitString lam) : ℝ≥0) = (2 : ℝ≥0) ^ lam := by simp [BitString]
      rw [hcard]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) hp1)
    negligible using hle
  have hEps : Negligible fun lam : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ lam := by
    have hle : ∀ lam : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ lam ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ lam :=
      fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedOneOfNOTRealRand_of_sqdh_le
    (eps := fun _ lam => (1 : ℝ≥0) / (2 : ℝ≥0) ^ lam)
    (PolynomiallyBounded.const 2) (PolynomiallyBounded.const 1) hSD (fun _ => hEps)
    (fun _ => (1 : ZMod _)) (fun lam => injective_smul_one_zmod (p lam)) (fun _ => 0)
    (fun lam _ _ h => isUnit_sub_of_prime
      (le_trans (by decide : 2 ≤ 4)
        ((le_max_left 4 (2 ^ lam)).trans
          (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ lam)))).1)) h)
    A (.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_stage1QueryOnline 0 _)
    (fun _ => .of_forall fun lam O _ => by
      refine (prob_const_zero_sqdh_le O _ fun inp H =>
        prob_oneOfNOTToSqDH_stage1_query_zero 0 (fun req => req 0)
          (fun pad _ => pad) inp H).trans ?_
      have hge : (2 : ℝ) ^ lam ≤ (p lam : ℝ) := by exact_mod_cast hpGe lam
      push_cast
      gcongr)

end Cslib.Crypto.AIROM.SaltedOneOfNOT
