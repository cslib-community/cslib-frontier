/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Break, Salted Separation, and Non-Vacuity Witnesses

Without a per-scheme public salt (`Salt = Unit`), a zero-online-RO-query preprocessing adversary
with `S >= |G| * |G|` advice bits (independent of `|Tag|`) picks a fixed tag `tag0 : Tag`, stores
the single-bit DH pad table `(pk0, u) |-> H((), tag0, pk0, u, CDH(pk0, u)) 0`, requests the
challenge under `tag0` with `extra = []`, and distinguishes real from random with exact advantage
`1 / 2` (`PUN-IND$-CPA`) and left from right with exact advantage `1` (`PUN-IND-CPA`) with no
injectivity assumption on `k |-> k smul g`.

In contrast, at identical parameters `q = 3`, `G = ZMod 3`, `g = 1`, `Tag = Bool`, `mLen = 1`,
`S = 9`, `T = 0`, every `(9, 0)`-`AI-ROM` adversary against `Salt = BitString 20` achieves
advantage strictly below `1 / 4` in both games.

This module also provides closed `private example` correctness, rejection-soundness, `T = 1`
concrete (`BF-ROM`, `AI-ROM`, pure-ROM `S = 0`), and asymptotic `Negligible` witnesses covering
every public security game in `Defs` and `Security`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.unsaltedPunPKETableAdversary`: zero-RO-query
  preprocessing adversary against unsalted (`Salt = Unit`) tag-puncturable PKE using `|G| * |G|`
  advice bits.

## Main results

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_unsaltedPunPKETableAdversary`: makes
  zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.advantage_unsaltedPunPKETableAdversary_realRand_eq`:
  exact `PUN-IND$-CPA` advantage `1 / 2` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.advantage_unsaltedPunPKETableAdversary_lr_eq`: exact
  `PUN-IND-CPA` advantage `1` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.salted_vs_unsalted_puncturable_pke_separation`:
  concrete separation witness at `q = 3`, `Tag = Bool`, `mLen = 1`, `S = 9`, `T = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedPuncturablePKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted `|G|^2`-Bit Table Distinguisher (Independent of `|Tag|`) -/

private noncomputable def punDhFirstBit {Tag G : Type} (q : ℕ) [AddCommGroup G] [Module (ZMod q) G]
    {mLen : ℕ} (g : G) (tag0 : Tag)
    (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1)) (pk0 u : G) : Bool :=
  open scoped Classical in
  if h : ∃ x r : ZMod q, x • g = pk0 ∧ r • g = u then
    H ((), tag0, pk0, u, (h.choose_spec.choose * h.choose) • g) 0
  else false

private theorem punDhFirstBit_smul {Tag G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (tag0 : Tag) (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1))
    (x r : ZMod q) :
    punDhFirstBit q g tag0 H (x • g) (r • g) = H ((), tag0, x • g, r • g, (r * x) • g) 0 := by
  have hex : ∃ x' r' : ZMod q, x' • g = x • g ∧ r' • g = r • g := ⟨x, r, rfl, rfl⟩
  simp only [punDhFirstBit, dite_eq_left hex]
  obtain ⟨hx', hr'⟩ := hex.choose_spec.choose_spec
  have hdh : (hex.choose_spec.choose * hex.choose) • g = (r * x) • g := by
    generalize hex.choose_spec.choose = r' at hr' ⊢
    generalize hex.choose = x' at hx' ⊢
    rw [mul_smul, hx', ← mul_smul, mul_comm, mul_smul, hr', ← mul_smul, mul_comm]
  rw [hdh]

private noncomputable def punDhTableAdvice {Tag G : Type} [Fintype G] {q mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) (tag0 : Tag)
    (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1)) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card (G × G) then
      let p := (Fintype.equivFin (G × G)).symm ⟨i.val, h⟩
      punDhFirstBit q g tag0 H p.1 p.2
    else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) tag-puncturable PKE
using `S >= |G| * |G|` advice bits (independent of `|Tag|`) to store the one-bit pad table for
a fixed challenge tag `tag0`. -/
public noncomputable def unsaltedPunPKETableAdversary {Tag G Req : Type} [Fintype G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] (g : G) (tag0 : Tag) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    SaltedPunPKEAdversary Unit Tag G G Req q (mLen + 1) S where
  preprocess H := punDhTableAdvice (q := q) g tag0 H
  online σ
    | (_, pk, none) => pure (Sum.inl ((tag0, [], req), pk tag0))
    | (_, _, some (pk0, _, ct)) =>
      let idx := Fintype.equivFin (G × G) (pk0, ct.head)
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod] using hS)
      pure (Sum.inr (ct.body 0 == σ ⟨idx.val, hlt⟩))

/-- `unsaltedPunPKETableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPunPKETableAdversary {Tag G Req : Type} [Fintype G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] (g : G) (tag0 : Tag) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0 req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPunPKETableAdversary]
    rcases c with ⟨_, _, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem sum_pmf_mul_const {α : Type} [Fintype α] (μ : PMF α) (c : ℝ) :
    (∑ a : α, (μ a).toReal * c) = c := by
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem succProb_table_real_eq {Tag G Req : Type} [Fintype Tag] [DecidableEq Tag]
    [Fintype G] [DecidableEq G] {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (tag0 : Tag) (sel : Req → BitString (mLen + 1)) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.succProbability (airomGame (saltedPunPKERealExp q g sel)
      (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0 req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  have hrun (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1))
      (u : Unit) (x : Tag → ZMod q) (r : ZMod q) :
      ((ProbComp.eval ((saltedPunPKERealLoop g sel u x r
        ((unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0 req hS).online
          (punDhTableAdvice (q := q) g tag0 H))).run fun d => pure (H d))) true).toReal =
      if sel req 0 then 0 else 1 := by
    have hidx := (Fintype.equivFin (G × G) (x tag0 • g, r • g)).isLt
    have hlt : (Fintype.equivFin (G × G) (x tag0 • g, r • g)).val < S :=
      lt_of_lt_of_le hidx (by simpa only [Fintype.card_prod] using hS)
    have hbit : punDhTableAdvice (q := q) g tag0 H ⟨_, hlt⟩ =
        H ((), tag0, x tag0 • g, r • g, (r * x tag0) • g) 0 := by
      simp only [punDhTableAdvice, hidx, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact punDhFirstBit_smul g tag0 H (x tag0) r
    cases u
    simp only [saltedPunPKERealLoop, unsaltedPunPKETableAdversary, run_bind, run_query, run_pure,
      pure_bind, ProbComp.eval_pure, PMF.pure_apply, hbit]
    rw [show (sel req + H ((), tag0, x tag0 • g, r • g, (r * x tag0) • g)) 0 =
        xor (sel req 0) (H ((), tag0, x tag0 • g, r • g, (r * x tag0) • g) 0) from rfl]
    cases sel req 0 <;> cases H ((), tag0, x tag0 • g, r • g, (r * x tag0) • g) 0 <;> simp
  have hconst (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1)) :
      ((ProbComp.eval ((saltedPunPKERealExp q g sel
        ((unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0 req hS).online
          (punDhTableAdvice (q := q) g tag0 H))).run fun d => pure (H d))) true).toReal =
      if sel req 0 then 0 else 1 := by
    simp only [saltedPunPKERealExp, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, Probability.PMF.bind_apply_toReal, hrun]
    simp only [sum_pmf_mul_const]
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_congr rfl fun H _ => congrArg _ (hconst H)).trans (sum_pmf_mul_const _ _)

/-- Exact `PUN-IND$-CPA` advantage `1 / 2` for `unsaltedPunPKETableAdversary` on `Salt = Unit`. -/
public theorem advantage_unsaltedPunPKETableAdversary_realRand_eq {Tag G : Type}
    [Fintype Tag] [DecidableEq Tag] [Fintype G] [DecidableEq G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (tag0 : Tag) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (saltedPunPKERealGame q g
        (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
          (fun _ => false : BitString (mLen + 1)) hS))
      (saltedPunPKERandGame q g
        (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
          (fun _ => false : BitString (mLen + 1)) hS)) : ℝ) = 1 / 2 := by
  have hreal := succProb_table_real_eq (q := q) (mLen := mLen) g tag0 id
    (fun _ => false : BitString (mLen + 1)) hS
  simp only [id, Bool.false_eq_true, ↓reduceIte] at hreal
  have hrand : (Game.succProbability (saltedPunPKERandGame q g
      (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
        (fun _ => false : BitString (mLen + 1)) hS)) : ℝ) = 1 / 2 := by
    have hinner (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1))
        (u : Unit) (x : Tag → ZMod q) (r : ZMod q) :
        ((ProbComp.eval ((saltedPunPKERandLoop g u x r
          ((unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
            (fun _ => false : BitString (mLen + 1)) hS).online
            (punDhTableAdvice (q := q) g tag0 H))).run fun d => pure (H d))) true).toReal =
        1 / 2 := by
      simp only [saltedPunPKERandLoop, unsaltedPunPKETableAdversary, run_bind, run_pure,
        run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hidx := (Fintype.equivFin (G × G) (x tag0 • g, r • g)).isLt
      have hlt : (Fintype.equivFin (G × G) (x tag0 • g, r • g)).val < S :=
        lt_of_lt_of_le hidx (by simpa only [Fintype.card_prod] using hS)
      rw [pmf_uniform_first_bit_beq (mLen := mLen) (punDhTableAdvice (q := q) g tag0 H ⟨_, hlt⟩)]
      norm_num
    have hconst (H : SaltedPunPKEDomain Unit Tag G → BitString (mLen + 1)) :
        ((ProbComp.eval ((saltedPunPKERandExp q g
          ((unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
            (fun _ => false : BitString (mLen + 1)) hS).online
            (punDhTableAdvice (q := q) g tag0 H))).run fun d => pure (H d))) true).toReal =
        1 / 2 := by
      simp only [saltedPunPKERandExp, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform, Probability.PMF.bind_apply_toReal, hinner]
      simp only [sum_pmf_mul_const]
    rw [Game.coe_succProbability, saltedPunPKERandGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    exact (Finset.sum_congr rfl fun H _ => congrArg _ (hconst H)).trans (sum_pmf_mul_const _ _)
  rw [Game.coe_advantage]
  change |((saltedPunPKERealGame q g _) true).toReal -
      ((saltedPunPKERandGame q g _) true).toReal| = 1 / 2
  rw [← Game.coe_succProbability, ← Game.coe_succProbability,
    saltedPunPKERealGame, hreal, hrand]
  norm_num

/-- Exact left-vs-right `PUN-IND-CPA` advantage `1` for `unsaltedPunPKETableAdversary` on
`Salt = Unit`. -/
public theorem advantage_unsaltedPunPKETableAdversary_lr_eq {Tag G : Type}
    [Fintype Tag] [DecidableEq Tag] [Fintype G] [DecidableEq G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (tag0 : Tag) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (saltedPunPKELRGame q g false
        (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
          (fun _ => false, fun _ => true) hS))
      (saltedPunPKELRGame q g true
        (unsaltedPunPKETableAdversary (q := q) (mLen := mLen) g tag0
          (fun _ => false, fun _ => true) hS)) : ℝ) = 1 := by
  let req : BitString (mLen + 1) × BitString (mLen + 1) := (fun _ => false, fun _ => true)
  have hL := succProb_table_real_eq (q := q) (mLen := mLen) g tag0 Prod.fst req hS
  have hR := succProb_table_real_eq (q := q) (mLen := mLen) g tag0 Prod.snd req hS
  simp only [req, Bool.false_eq_true, ↓reduceIte] at hL hR
  rw [Game.coe_advantage]
  change |((saltedPunPKELRGame q g false _) true).toReal -
      ((saltedPunPKELRGame q g true _) true).toReal| = 1
  rw [← Game.coe_succProbability, ← Game.coe_succProbability]
  change |(Game.succProbability (airomGame (saltedPunPKERealExp q g Prod.fst) _) : ℝ) -
      (Game.succProbability (airomGame (saltedPunPKERealExp q g Prod.snd) _) : ℝ)| = 1
  rw [hL, hR]
  norm_num

/-! ### Concrete Salted-vs-Unsalted Separation (`T = 0`) -/

/-- **Concrete Salted-vs-Unsalted Separation for Tag-Puncturable PKE.**
At identical parameters `q = 3`, `G = ZMod 3`, `g = 1`, `Tag = Bool`, `mLen = 1`, `S = 9`, and
`T = 0`: unsalted (`Salt = Unit`) achieves exact advantage `1 / 2` (`PUN-IND$-CPA`) and `1`
(`PUN-IND-CPA`), while every `(9, 0)`-`AI-ROM` adversary against `Salt = BitString 20` achieves
advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_puncturable_pke_separation :
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9),
      (unsaltedPunPKETableAdversary (Tag := Bool) (G := ZMod 3) (Req := BitString 1) (q := 3)
        (mLen := 0) (1 : ZMod 3) false (fun _ => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedPunPKERealGame (Salt := Unit) (Tag := Bool) 3 (1 : ZMod 3)
          (unsaltedPunPKETableAdversary (Tag := Bool) (G := ZMod 3) (Req := BitString 1) (q := 3)
            (mLen := 0) (1 : ZMod 3) false (fun _ => false) hS))
        (saltedPunPKERandGame (Salt := Unit) (Tag := Bool) 3 (1 : ZMod 3)
          (unsaltedPunPKETableAdversary (Tag := Bool) (G := ZMod 3) (Req := BitString 1) (q := 3)
            (mLen := 0) (1 : ZMod 3) false (fun _ => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedPunPKELRGame (Salt := Unit) (Tag := Bool) 3 (1 : ZMod 3) false
          (unsaltedPunPKETableAdversary (Tag := Bool) (G := ZMod 3)
            (Req := BitString 1 × BitString 1) (q := 3) (mLen := 0)
            (1 : ZMod 3) false (fun _ => false, fun _ => true) hS))
        (saltedPunPKELRGame (Salt := Unit) (Tag := Bool) 3 (1 : ZMod 3) true
          (unsaltedPunPKETableAdversary (Tag := Bool) (G := ZMod 3)
            (Req := BitString 1 × BitString 1) (q := 3) (mLen := 0)
            (1 : ZMod 3) false (fun _ => false, fun _ => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedPunPKEAdversary (BitString 20) Bool (ZMod 3) State (BitString 1) 3 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPunPKERealGame 3 (1 : ZMod 3) A)
        (saltedPunPKERandGame 3 (1 : ZMod 3) A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedPunPKEAdversary (BitString 20) Bool (ZMod 3) State
        (BitString 1 × BitString 1) 3 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPunPKELRGame 3 (1 : ZMod 3) false A)
        (saltedPunPKELRGame 3 (1 : ZMod 3) true A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9 := by simp [ZMod.card]
  have hg3 : Function.Injective (fun k : ZMod 3 => k • (1 : ZMod 3)) := by
    have h1 : ∀ z : ZMod 3, z • (1 : ZMod 3) = z := by decide
    intro x y h; simpa only [h1] using h
  have haux {adv : ℝ}
      (h : adv ≤ (512 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (3 : ℝ) ^ 2) +
        2 * (1 - Real.exp (-(Real.log 2 * ((9 : ℝ) + 5) * (1 : ℝ) / (512 : ℝ)))) +
        (2 : ℝ) ^ (-(5 : ℝ))) : adv < 1 / 4 := by
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hlin := Real.add_one_le_exp (-(Real.log 2 * ((9 : ℝ) + 5) * (1 : ℝ) / (512 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg zero_le_two]; norm_num
    rw [hSalt, h2pow] at h; linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedPunPKETableAdversary _ _ _ hS,
    advantage_unsaltedPunPKETableAdversary_realRand_eq _ _ hS,
    advantage_unsaltedPunPKETableAdversary_lr_eq _ _ hS⟩, ?_, ?_⟩
  · intro State A hA
    have h := airom_saltedPunPKERealRand_of_cdh_le (1 : ZMod 3) hg3 A hA
      (P := 512) (by norm_num) (slack := 5) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one]
      at h
    exact haux h
  · intro State A hA
    have h := airom_saltedPunPKELR_of_cdh_le (1 : ZMod 3) hg3 A hA
      (P := 512) (by norm_num) (slack := 5) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one]
      at h
    exact haux h

/-! ### Closed Correctness and `T = 1` Non-Vacuity Witnesses -/

/-- Closed sanity check for unpunctured decryption correctness and punctured-tag rejection
soundness on `ZMod 17`, `Tag = Bool`. -/
private example :
    let H : SaltedPunPKEDomain Unit Bool (ZMod 17) → BitString 2 := fun _ _ => false
    let x : Bool → ZMod 17 := fun b => if b then 5 else 3
    let sk : SaltedPunPKEKey Bool 17 := puncList (fun t => some (x t)) [true]
    let pk : SaltedPunPKEPublicKey Bool (ZMod 17) := fun t => x t • (1 : ZMod 17)
    let m : BitString 2 := fun i => decide (i.val = 0)
    saltedPunPKEDecrypt (q := 17) (1 : ZMod 17) H () sk
        (saltedPunPKEEncrypt (q := 17) (1 : ZMod 17) H () pk false 7 m) = some m ∧
      saltedPunPKEDecrypt (q := 17) (1 : ZMod 17) H () sk
        (saltedPunPKEEncrypt (q := 17) (1 : ZMod 17) H () pk true 7 m) = none := by
  intro H x sk pk m
  exact ⟨saltedPunPKEDecrypt_encrypt_of_not_mem (q := 17) (1 : ZMod 17) H () x [true]
      (by decide) 7 m,
    saltedPunPKEDecrypt_of_mem (q := 17) (1 : ZMod 17) H () (fun t => some (x t)) [true]
      (by decide)⟩

private theorem injective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun k : ZMod p => k • (1 : ZMod p)) := by
  intro x y h; simpa [smul_eq_mul] using h

private def dummyOnline {Salt Req : Type} {p mLen : ℕ} (req : Req) :
    SaltedPunPKEOnline Salt Bool (ZMod p) Unit Req p mLen := fun c =>
  match c.2.2 with
  | none => ProbOracleComp.query (c.1, false, c.2.1 false, 0, 0) >>=
      fun _ => pure (Sum.inl ((false, [], req), ()))
  | some _ => pure (Sum.inr false)

private theorem dummyOnline_isQueryBounded {Salt Req : Type} {p mLen : ℕ} (req : Req) :
    ∀ c, (dummyOnline (Salt := Salt) (p := p) (mLen := mLen) req c).IsQueryBounded 1 := fun c => by
  dsimp only [dummyOnline]; cases c.2.2
  · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ 1

private theorem dummy_isQueryBounded {Salt Req : Type} {p mLen S : ℕ}
    (prep : (SaltedPunPKEDomain Salt Bool (ZMod p) → BitString mLen) → BitString S) (req : Req) :
    ({ preprocess := prep, online := fun _ => dummyOnline req } :
      SaltedPunPKEAdversary Salt Bool (ZMod p) Unit Req p mLen S).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ => dummyOnline_isQueryBounded req

private theorem eval_eq_one_of_support_eq {α : Type} (μ : PMF α) (a : α)
    (h : ∀ x ∈ μ.support, x = a) : (μ a).toReal = 1 := by
  have h1 : μ a = 1 := by
    have hs := μ.tsum_coe
    rw [tsum_eq_single a fun z hz => by
      by_contra hz0; exact hz (h z ((μ.mem_support_iff z).mpr hz0))] at hs
    exact hs
  simp [h1]

private theorem prob_dummy_ecies_zero {Salt Req : Type} {p mLen : ℕ} [Fact p.Prime]
    (req : Req) (a : Salt) (gStar : Bool) (pk u : ZMod p)
    (H : SaltedPunPKEDomain Salt Bool (ZMod p) → BitString mLen) :
    ((ProbComp.eval ((SaltedECIES.eciesToCDH 1
        (wrapPunToECIES (1 : ZMod p) (dummyOnline req))
        ((a, gStar), pk, u)).run fun d => pure (H (punDomainEquiv Salt Bool (ZMod p) d))))
      0).toReal = 1 := by
  have htrace (q : SaltedECIES.SaltedECIESDomain (Salt × Bool) (ZMod p))
      (s : List (SaltedECIES.SaltedECIESDomain (Salt × Bool) (ZMod p))) :
      ((OracleComp.traceHandler
          (ProbOracleComp.query
            (spec := fun _ : SaltedECIES.SaltedECIESDomain (Salt × Bool) (ZMod p) =>
              BitString mLen))
          (fun d _ => [d]) q).run s).run
        (fun d => pure (H (punDomainEquiv Salt Bool (ZMod p) d))) =
      pure (H (punDomainEquiv Salt Bool (ZMod p) q), [q] ++ s) := by
    dsimp only [StateT.run]; rw [OracleComp.traceHandler_apply]
    simp only [map_eq_pure_bind, run_bind, run_query, run_pure, pure_bind]
  refine eval_eq_one_of_support_eq _ 0 fun w hw => ?_
  simp only [SaltedECIES.eciesToCDH, wrapPunToECIES, dummyOnline, liftPunQuery,
    simulate_bind, simulate_query, simulate_pure, run_bind, run_sample, run_pure,
    run_simulateState, runState_bind, runState_sample, runState_query, runState_pure,
    simulateState_pure, StateT.run_bind, StateT.run_pure, StateT.run_lift, htrace, pure_bind] at hw
  simp only [StateT.run, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff] at hw
  rcases hw with ⟨log, ⟨⟨r1, l1⟩, h1, hlog⟩, i, _, hi⟩
  rcases h1 with ⟨_, ⟨xRest, _, rfl⟩, _, ⟨_, rfl, rfl⟩, hrest⟩
  have hl1 : ∀ q ∈ l1, q.2.2.2 = 0 := by
    by_cases htag : false = gStar
    · simp only [htag, ↓reduceIte, runState_pure] at hrest
      change (r1, l1) ∈ (ProbComp.eval (pure _)).support at hrest
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hrest
      intro q hq
      rw [hrest.2, List.append_nil, List.mem_singleton] at hq
      subst hq; rfl
    · simp only [htag, ↓reduceIte, runState_bind, runState_sample, runState_pure] at hrest
      change (r1, l1) ∈ (ProbComp.eval
        ((($ᵗ Bool) >>= fun b => pure (b, _)) >>= fun p => pure (Sum.inr p.1, p.2))).support
        at hrest
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrest
      rcases hrest with ⟨_, ⟨_, _, rfl⟩, _, hlog1⟩
      intro q hq
      rw [hlog1, List.append_nil, List.mem_singleton] at hq
      subst hq; rfl
  have hlog0 : ∀ q ∈ log, q.2.2.2 = 0 := by
    cases r1 with
    | inr _ =>
      simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hlog
      exact hlog ▸ hl1
    | inl _ =>
      simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, PMF.mem_support_bind_iff,
        ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hlog
      rcases hlog with ⟨_, _, hlog'⟩
      exact hlog' ▸ hl1
  rw [hi, List.getD]
  cases hopt : (log.map fun q => q.2.2.2)[i.val]? with
  | none => rfl
  | some val =>
    rcases List.mem_map.mp (List.mem_of_getElem? hopt) with ⟨q, hq, hqw⟩
    exact hqw.symm.trans (hlog0 q hq)

private theorem card_mul_zero_le (p : ℕ) [Fact p.Prime] :
    ((Finset.univ.filter fun zr : ZMod p × ZMod p => zr.2 * zr.1 = 0).card : ℝ) ≤ 2 * (p : ℝ) := by
  have hsub : (Finset.univ.filter fun zr : ZMod p × ZMod p => zr.2 * zr.1 = 0) ⊆
      (Finset.univ.image fun r : ZMod p => ((0 : ZMod p), r)) ∪
      (Finset.univ.image fun x : ZMod p => (x, (0 : ZMod p))) := by
    intro ⟨x, r⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases mul_eq_zero.mp hmem with hr | hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp [hr]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [hx]⟩)
  have hnat : (Finset.univ.filter fun zr : ZMod p × ZMod p => zr.2 * zr.1 = 0).card ≤ p + p :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [ZMod.card])))
  have : ((Finset.univ.filter fun zr : ZMod p × ZMod p => zr.2 * zr.1 = 0).card : ℝ) ≤
      (p : ℝ) + (p : ℝ) := by exact_mod_cast hnat
  linarith

private theorem prob_dummy_extract_cdh_le {Salt Req : Type} {p mLen P : ℕ}
    [Fact p.Prime] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedPunPKEDomain Salt Bool (ZMod p)) (BitString mLen) P) (req : Req) :
    (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedPunPKEExtractCDHExp p (1 : ZMod p) 1 (dummyOnline req))) : ℝ) ≤ 2 / (p : ℝ) := by
  have hcell (a : Salt) (gStar : Bool) (x r : ZMod p)
      (H : SaltedPunPKEDomain Salt Bool (ZMod p) → BitString mLen) :
      (∑ w : ZMod p,
        ((ProbComp.eval ((SaltedECIES.eciesToCDH 1
            (wrapPunToECIES (1 : ZMod p) (dummyOnline req))
            ((a, gStar), x • (1 : ZMod p), r • (1 : ZMod p))).run
            fun d => pure (H (punDomainEquiv Salt Bool (ZMod p) d)))) w).toReal *
          ((PMF.pure (decide (w = (r * x) • (1 : ZMod p)))) true).toReal) ≤
        if r * x = 0 then 1 else 0 := by
    by_cases hrx : r * x = 0
    · rw [ite_eq_left hrx, ← Probability.PMF.bind_apply_toReal]
      exact PMF.toReal_apply_le_one _ true
    · rw [ite_eq_right hrx]
      let μ := ProbComp.eval ((SaltedECIES.eciesToCDH 1
        (wrapPunToECIES (1 : ZMod p) (dummyOnline req))
        ((a, gStar), x • (1 : ZMod p), r • (1 : ZMod p))).run
        fun d => pure (H (punDomainEquiv Salt Bool (ZMod p) d)))
      have h0 := prob_dummy_ecies_zero req a gStar (x • (1 : ZMod p)) (r • (1 : ZMod p)) H
      have hpair : (μ 0).toReal + (μ (r * x)).toReal ≤ 1 := by
        rw [← Probability.PMF.sum_toReal μ, ← Finset.sum_pair (f := fun w => (μ w).toReal)
          (Ne.symm hrx)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      have hz : (μ (r * x)).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := μ (r * x))]
      have hval (w : ZMod p) :
          (μ w).toReal * ((PMF.pure (decide (w = (r * x) • (1 : ZMod p)))) true).toReal =
          if w = r * x then (μ (r * x)).toReal else 0 := by
        by_cases hw : w = r * x
        · subst hw; simp [PMF.pure_apply]
        · simp [hw, PMF.pure_apply]
      rw [Finset.sum_congr rfl fun w _ => hval w, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), hz]
  rw [Game.coe_succProbability, saltedPunPKEExtractCDHExp, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  have hcard : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by exact_mod_cast ZMod.card p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hxr : (∑ x : ZMod p, ∑ r : ZMod p, if r * x = 0 then (1 : ℝ) else 0) ≤ 2 * (p : ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole]; exact card_mul_zero_le p
  have hH (H : SaltedPunPKEDomain Salt Bool (ZMod p) → BitString mLen) :
      ((ProbComp.eval ((ProbOracleComp.simulate
        (fun d => ProbOracleComp.query (punDomainEquiv Salt Bool (ZMod p) d))
        (SaltedECIES.saltedECIESExtractCDHExperiment (Salt := Salt × Bool) p (1 : ZMod p) 1
          (wrapPunToECIES (1 : ZMod p) (dummyOnline req)))).run
        fun d => pure (H d))) true).toReal ≤ 2 / (p : ℝ) := by
    simp only [run_simulate, run_query, SaltedECIES.saltedECIESExtractCDHExperiment,
      SaltedECIES.saltedCDHExperiment, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal, hcard]
    refine (Finset.sum_le_sum fun ag _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (by convert hcell ag.1 ag.2 x r H) (by positivity))
        (by positivity))
      (by positivity)).trans ?_
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hst : (Fintype.card (Salt × Bool) : ℝ)⁻¹ * (Fintype.card (Salt × Bool) : ℝ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    calc (Fintype.card (Salt × Bool) : ℝ)⁻¹ *
            ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((Fintype.card (Salt × Bool) : ℝ) *
              ∑ x : ZMod p, ∑ r : ZMod p, if r * x = 0 then (1 : ℝ) else 0)))
        = ((Fintype.card (Salt × Bool) : ℝ)⁻¹ * (Fintype.card (Salt × Bool) : ℝ)) *
            ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹ *
              ∑ x : ZMod p, ∑ r : ZMod p, if r * x = 0 then (1 : ℝ) else 0)) := by ring
      _ = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ *
            ∑ x : ZMod p, ∑ r : ZMod p, if r * x = 0 then (1 : ℝ) else 0) := by
          rw [hst, one_mul]
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * (2 * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxr (by positivity)) (by positivity)
      _ = 2 / (p : ℝ) := by field_simp [hp_pos.ne']
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hH H) ENNReal.toReal_nonneg).trans
    (sum_pmf_mul_const _ _).le

/-- Closed `T = 1` concrete `BF-ROM` `PUN-IND$-CPA` and `PUN-IND-CPA` witnesses on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedPunPKEDomain (BitString 8) Bool (ZMod 257)) (BitString 2) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B1 := dummyOnline (Salt := BitString 8) (p := 257) (mLen := 2)
      (fun _ => false : BitString 2)
    let B2 := dummyOnline (Salt := BitString 8) (p := 257) (mLen := 2)
      ((fun _ => false, fun _ => true) : BitString 2 × BitString 2)
    (Game.advantage (bfromGame O (saltedPunPKERealExp 257 (1 : ZMod 257) id) B1)
      (bfromGame O (saltedPunPKERandExp 257 (1 : ZMod 257)) B1) : ℝ) < 1 ∧
    (Game.advantage (bfromGame O (saltedPunPKELRExp 257 (1 : ZMod 257) false) B2)
      (bfromGame O (saltedPunPKELRExp 257 (1 : ZMod 257) true) B2) : ℝ) < 1 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B1 B2
  have h1 := bfrom_saltedPunPKERealRand_le (1 : ZMod 257) (injective_smul_one_zmod 257) O B1
    (dummyOnline_isQueryBounded _)
  have hc1 := prob_dummy_extract_cdh_le (p := 257) (mLen := 2) O (fun _ => false : BitString 2)
  have h2 := bfrom_saltedPunPKELR_le (1 : ZMod 257) (injective_smul_one_zmod 257) O B2
    (dummyOnline_isQueryBounded _)
  have hc2 := prob_dummy_extract_cdh_le (p := 257) (mLen := 2) O
    ((fun _ => false, fun _ => true) : BitString 2 × BitString 2)
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1 h2
  norm_num at h1 hc1 h2 hc2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Closed `T = 1` concrete `AI-ROM` and pure-ROM (`S = 0`) witnesses on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let r1 : BitString 2 := fun _ => false
    let r2 : BitString 2 × BitString 2 := (fun _ => false, fun _ => true)
    let A1 : SaltedPunPKEAdversary (BitString 8) Bool (ZMod 257) Unit (BitString 2) 257 2 4 :=
      { preprocess := fun _ _ => false, online := fun _ => dummyOnline r1 }
    let A10 : SaltedPunPKEAdversary (BitString 8) Bool (ZMod 257) Unit (BitString 2) 257 2 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => dummyOnline r1 }
    let A2 : SaltedPunPKEAdversary (BitString 8) Bool (ZMod 257) Unit
        (BitString 2 × BitString 2) 257 2 4 :=
      { preprocess := fun _ _ => false, online := fun _ => dummyOnline r2 }
    let A20 : SaltedPunPKEAdversary (BitString 8) Bool (ZMod 257) Unit
        (BitString 2 × BitString 2) 257 2 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => dummyOnline r2 }
    (Game.advantage (saltedPunPKERealGame 257 (1 : ZMod 257) A1)
      (saltedPunPKERandGame 257 (1 : ZMod 257) A1) : ℝ) < 1 ∧
    (Game.advantage (saltedPunPKERealGame 257 (1 : ZMod 257) A10)
      (saltedPunPKERandGame 257 (1 : ZMod 257) A10) : ℝ) < 1 ∧
    (Game.advantage (saltedPunPKELRGame 257 (1 : ZMod 257) false A2)
      (saltedPunPKELRGame 257 (1 : ZMod 257) true A2) : ℝ) < 1 ∧
    (Game.advantage (saltedPunPKELRGame 257 (1 : ZMod 257) false A20)
      (saltedPunPKELRGame 257 (1 : ZMod 257) true A20) : ℝ) < 1 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro r1 r2 A1 A10 A2 A20
  have h1 := airom_saltedPunPKERealRand_of_cdh_le (1 : ZMod 257) (injective_smul_one_zmod 257) A1
    (dummy_isQueryBounded _ r1) (P := 512) (by norm_num) (slack := 4) (by norm_num) (ε := 2 / 257)
    fun O _ => prob_dummy_extract_cdh_le (p := 257) (mLen := 2) O r1
  have h10 := airom_saltedPunPKERealRand_zero_of_cdh_le (1 : ZMod 257) (injective_smul_one_zmod 257)
    A10 (dummy_isQueryBounded _ r1) (ε := 2 / 257)
    (prob_dummy_extract_cdh_le (p := 257) (mLen := 2) _ r1)
  have h2 := airom_saltedPunPKELR_of_cdh_le (1 : ZMod 257) (injective_smul_one_zmod 257) A2
    (dummy_isQueryBounded _ r2) (P := 512) (by norm_num) (slack := 4) (by norm_num) (ε := 2 / 257)
    fun O _ => prob_dummy_extract_cdh_le (p := 257) (mLen := 2) O r2
  have h20 := airom_saltedPunPKELR_zero_of_cdh_le (1 : ZMod 257) (injective_smul_one_zmod 257) A20
    (dummy_isQueryBounded _ r2) (ε := 2 / 257)
    (prob_dummy_extract_cdh_le (p := 257) (mLen := 2) _ r2)
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (3 : ℝ) / (512 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [Real.rpow_neg zero_le_two]; norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1 h10 h2 h20
  rw [h2pow] at h1 h2
  norm_num at h1 h10 h2 h20 hlin ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness on a prime-order family `ZMod (p n)`
with `2 ^ n <= p n`, `Salt n = BitString n`, `Tag n = Bool`, `S n = n`, `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : SaltedPunPKEAdversary (BitString n) Bool (ZMod (p n)) Unit (BitString 2)
        (p n) 2 n :=
      { preprocess := fun _ _ => false, online := fun _ => dummyOnline (fun _ => false) }
    Negligible (fun n => Game.advantage
      (saltedPunPKERealGame (p n) (1 : ZMod (p n)) (A n))
      (saltedPunPKERandGame (p n) (1 : ZMod (p n)) (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hS : Negligible (fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0))) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      refine div_le_div_of_nonneg_left zero_le (by positivity) ?_
      have h1 : (1 : ℝ≥0) ≤ (p n : ℝ≥0) := by exact_mod_cast (Fact.out : (p n).Prime).pos
      rw [show (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n by simp [BitString]]
      exact le_mul_of_one_le_right zero_le h1
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => (2 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (2 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ 2 * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun n => by
      rw [mul_one_div]
    negligible using hle
  refine negligible_airom_saltedPunPKERealRand_of_cdh_le (Tag := fun _ => Bool)
    (eps_cdh := fun n => (2 : ℝ≥0) / (2 : ℝ≥0) ^ n)
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 2) hS (.of_forall hpGe) hCdh
    (fun _ => (1 : ZMod _)) (fun n => injective_smul_one_zmod (p n)) A
    (fun _ => dummy_isQueryBounded _ _)
    (.of_forall fun n O _ => by
      refine (prob_dummy_extract_cdh_le (p := p n) (mLen := 2) O
        (fun _ => false : BitString 2)).trans ?_
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hge)

end Cslib.Crypto.AIROM.SaltedPuncturablePKE
