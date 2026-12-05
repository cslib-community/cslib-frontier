/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PRGToOneWay
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card

/-!
# Concrete security of the PRG-to-OWF theorem

Concrete `(t, ε)` one-wayness of length-expanding pseudorandom generators via `PRGToOneWay.test`
([Goldreich1998Fragments], Exercise 3.12 / [BonehShoup2023], §8.11).

Given a polynomial-time generator `generator` with output length `ℓ n` and any inverter
`adversary` running in `WithinTimeUpTo encBits ℓ n t`, `PRGToOneWay.test generator adversary`
retains its `(n, word)` challenge across `adversary n word` via `OutputPrefix`, evaluates
`generator preimage == word`, and runs in `WithinTimeUpTo encBool ℓ n (mapTime n t)` where
`mapTime` is polynomial in `n + ℓ n + t` and independent of the inverter's machine. Concrete PRG
security `ε_PRG` then implies concrete one-wayness `Game.SuccWithin` with loss
`ε_PRG n (mapTime n t) + δ n`.

In accordance with the concrete-security resource convention, `Game.WithinTimeUpTo` quantifies
over per-parameter probabilistic Turing machines without bounding finite-control cardinality
(`codeSize`). Accordingly, these theorems provide finite conditional reductions rather than
standalone transition-only premises for asymptotic recovery; asymptotic `OneWay` from uniform
`IsPPT` inverters is proven in `CslibFrontier.Crypto.Computational.PRGToOneWay`.

## Main results

* `Cslib.Crypto.PRGToOneWay.exists_computesInTime_test`: concrete halting runtime transfer for
  `PRGToOneWay.test`.
* `Cslib.Crypto.PRGToOneWay.oneWayWithin_of_card_le`: general concrete one-wayness from preimage
  counting `|P n| ≤ δ n * 2 ^ ℓ n`.
* `Cslib.Crypto.PRGToOneWay.oneWayWithin`: concrete one-wayness for length-doubling PRGs
  (`2 * n ≤ ℓ n`) with explicit slack `2 * (2⁻¹) ^ n`.
* `Cslib.Crypto.PRGToOneWay.oneWayWithin_of_injective`: concrete one-wayness for injective `ℓ`
  with slack `(2⁻¹) ^ (ℓ n - n)`.

## References

* [O. Goldreich, *Foundations of Cryptography: A Primer / Fragments*][Goldreich1998Fragments],
  §3.3.2.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §8.11.1.
-/

public section

namespace Cslib.Crypto

open Probability Turing Turing.MultiTapeTM Turing.MultiTapeMachine
open scoped NNReal

namespace PRGToOneWay

private theorem runFrom_framePrefix :
    ∃ (k₀ : ℕ) (State₀ : Type) (_ : Finite State₀) (tm₀ : MultiTapeTM k₀ Bool State₀) (c₀ : ℕ),
      ∀ (p : ℕ × List Bool),
        tm₀.runFrom (tm₀.initCfg (encProd encUnary encBits p))
            (c₀ * ((encProd encUnary encBits p).length + 1)) =
          wordsCfg (encProd encUnary encBits p) none (fun _ => [])
            (delimit (encProd encUnary encBits p)) := by
  have hdeg : ComputableInDegree (fun p : ℕ × List Bool => delimit (encProd encUnary encBits p))
      (encProd encUnary encBits) encBits 1 1 :=
    ComputableInDegree.of_delimit
      (f := fun p : ℕ × List Bool => delimit (encProd encUnary encBits p)) fun _ => rfl
  rcases Internal.NormalForm.degree hdeg with ⟨t, s, ⟨c₀, hc₀⟩, -, htidy⟩
  rcases htidy with ⟨k₀, State₀, hfin₀, tm₀, htm₀⟩
  refine ⟨k₀, State₀, hfin₀, tm₀, c₀, ?_⟩
  intro p
  obtain ⟨u, hh, hl, ht, _⟩ := computesTidily_iff.mp (htm₀ p)
  have hhead : u.head = tm₀.initCfg (encProd encUnary encBits p) :=
    hh.trans (Cfg.init_eq_wordsCfg tm₀.q₀ (encProd encUnary encBits p)).symm
  have hrun : tm₀.runFrom (tm₀.initCfg (encProd encUnary encBits p)) u.time =
      wordsCfg (encProd encUnary encBits p) none (fun _ => [])
        (delimit (encProd encUnary encBits p)) :=
    hhead ▸ (runPath_apply_eq_runFrom u (.last _)).symm.trans hl
  have hhalt : (tm₀.runFrom (tm₀.initCfg (encProd encUnary encBits p)) u.time).Halted := by
    rw [hrun]; rfl
  have hle : u.time ≤ c₀ * ((encProd encUnary encBits p).length + 1) := by
    simpa only [pow_one] using ht.trans (hc₀ p)
  exact (tm₀.runFrom_eq_of_halt _ hle hhalt).trans hrun

private theorem runClosed_extendTapes_halted {k k' : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (e : Fin k ↪ Fin k') (fuel : ℕ) (input : List Bool)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom fuel (machine.initialConfig input))).support,
      final.tapes.state = none) :
    ∀ final ∈ (ProbComp.eval
      (MultiTapePTM.runClosedConfigFrom (machine.extendTapes e) fuel
        (MultiTapeMachine.initialConfig (machine.extendTapes e) input))).support,
      final.tapes.state = none := by
  intro final hfinal
  have hinit : MultiTapeMachine.initialConfig (machine.extendTapes e) input =
      (machine.initialConfig input).embed e (fun _ _ => none) (fun _ => 0) :=
    MultiTapeMachine.initialConfig_extendTapes machine e input
  change final ∈ (ProbComp.eval
    (MultiTapeMachine.runConfigFrom (machine.extendTapes e)
      (fun choices => choices <$> ($ᵗ Bool)) Empty.elim fuel
      (MultiTapeMachine.initialConfig (machine.extendTapes e) input))).support at hfinal
  rw [hinit, MultiTapeMachine.runConfigFrom_embed machine e
    (fun choices => choices <$> ($ᵗ Bool)) (fun f c => by rw [Functor.map_map]; rfl) Empty.elim,
    ProbComp.eval_map, PMF.mem_support_map_iff] at hfinal
  obtain ⟨orig, horig, rfl⟩ := hfinal
  exact hhalt orig horig

private theorem eval_runClosed_extendTapes {k k' : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (e : Fin k ↪ Fin k') (fuel : ℕ) (input : List Bool) :
    ProbComp.eval (MultiTapePTM.runClosed (machine.extendTapes e) fuel input) =
      ProbComp.eval (machine.runClosed fuel input) := by
  change ProbComp.eval (MultiTapeMachine.run (machine.extendTapes e)
      (fun choices => choices <$> ($ᵗ Bool)) Empty.elim fuel input) =
    ProbComp.eval (MultiTapeMachine.run machine (fun choices => choices <$> ($ᵗ Bool))
      Empty.elim fuel input)
  rw [MultiTapeMachine.run_extendTapes machine e (fun choices => choices <$> ($ᵗ Bool))
    (fun f c => by rw [Functor.map_map]; rfl) Empty.elim]

private theorem computesInTime_pair_challenge {c₀ : ℕ} {State₀ : Type} {k₀ : ℕ}
    [Finite State₀] (tm₀ : MultiTapeTM k₀ Bool State₀)
    (htm₀ : ∀ p : ℕ × List Bool,
      tm₀.runFrom (tm₀.initCfg (encProd encUnary encBits p))
          (c₀ * ((encProd encUnary encBits p).length + 1)) =
        wordsCfg (encProd encUnary encBits p) none (fun _ => [])
          (delimit (encProd encUnary encBits p)))
    {A : Inverter} {TA : ℕ → ℕ → ℕ} (hA : ComputesInTime encBits TA A) :
    ComputesInTimeOn (encProd encUnary encBits) (encProd (encProd encUnary encBits) encBits)
      (fun p => c₀ * ((encProd encUnary encBits p).length + 1) + TA p.1 p.2.length)
      (fun p => (fun preimage => (p, preimage)) <$> A p.1 p.2) := by
  obtain ⟨kA, StateA, _, mA, hmA⟩ := hA.on
  let srcPTM : MultiTapePTM (k₀ + kA) Bool StateA := mA.extendTapes (Fin.natAddEmb k₀)
  refine ⟨k₀ + kA, _, inferInstance,
    (MultiTapePTM.ofDeterministic (tm₀.extendTapes (Fin.castAddEmb kA))).seq srcPTM, fun p => ?_⟩
  let inp := encProd encUnary encBits p
  let pre := delimit inp
  let prepTM := tm₀.extendTapes (Fin.castAddEmb kA)
  let tf := c₀ * (inp.length + 1)
  have hview : viewCfg (Fin.castAddEmb kA) (prepTM.initCfg inp) = tm₀.initCfg inp := rfl
  have hprep : prepTM.runFrom (prepTM.initCfg inp) tf = wordsCfg inp none (fun _ => []) pre := by
    change (tm₀.extendTapes (Fin.castAddEmb kA)).runFrom (prepTM.initCfg inp) tf = _
    rw [runFrom_extendTapes, hview, htm₀ p,
      show prepTM.initCfg inp = wordsCfg inp (some prepTM.q₀) (fun _ => []) [] from
        Cfg.init_eq_wordsCfg _ _]
    exact embed_wordsCfg (Fin.castAddEmb kA) (fun _ => rfl) (fun _ _ => rfl)
  have hhalt : ∀ final ∈ (ProbComp.eval
      (MultiTapePTM.runClosedConfigFrom srcPTM (TA p.1 p.2.length)
        (MultiTapeMachine.initialConfig srcPTM inp))).support,
      final.tapes.state = none :=
    runClosed_extendTapes_halted mA (Fin.natAddEmb k₀) _ inp (hmA p).2
  refine ⟨?_, MultiTapePTM.seq_prependOutput_halted prepTM srcPTM inp pre tf _ hprep hhalt⟩
  rw [MultiTapePTM.eval_seq_prependOutput prepTM srcPTM inp pre tf _ hprep hhalt,
    eval_runClosed_extendTapes, ← (hmA p).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- There exist constants `c d` depending only on `generator` (and never on the inverter `A`) such
that `PRGToOneWay.test generator A` halts within `2 * TA n m + c * (n + m + TA n m + 1) ^ d`
steps whenever `A` halts within `TA n m` steps. -/
theorem exists_computesInTime_test {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ∃ c d : ℕ, ∀ (A : Inverter) (TA : ℕ → ℕ → ℕ), ComputesInTime encBits TA A →
      ComputesInTime encBool
        (fun n m => 2 * TA n m + c * (n + m + TA n m + 1) ^ d)
        (test generator A) := by
  obtain ⟨k₀, State₀, hfin₀, tm₀, c₀, htm₀⟩ := runFrom_framePrefix
  let check : (ℕ × List Bool) × List Bool → Bool :=
    fun q => decide (generator q.2 = q.1.2)
  have hcheck : ComputableInPolyTime check
      (encProd (encProd encUnary encBits) encBits) encBool := by
    unfold check
    exact ComputableInPolyTime.decide_eq'
      (hgen.comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
  obtain ⟨tp, sp, htp, _, hc⟩ := hcheck
  obtain ⟨ct, dt, htle⟩ := polynomiallyBounded_iff_le.mp htp
  refine ⟨2 * c₀ * 2 + ct * 5 ^ dt + 4, max 1 dt, fun A TA hA => ?_⟩
  have hpair := computesInTime_pair_challenge tm₀ htm₀ hA
  have hmap := hpair.map hc (tf' := fun p => ct * (2 * (2 * p.1 + p.2.length + 1) + 1 +
      TA p.1 p.2.length + 1) ^ dt) fun p q hq => by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
    rcases hq with ⟨preimage, hpre, rfl⟩
    have hpreLen : preimage.length ≤ TA p.1 p.2.length := hA.length_le p.1 p.2 hpre
    have hinLen : (encProd (encProd encUnary encBits) encBits (p, preimage)).length ≤
        2 * (2 * p.1 + p.2.length + 1) + 1 + TA p.1 p.2.length := by
      enc_len
    exact (htle _).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
  have hcongr : ComputesInTime encBool (fun n m =>
      2 * (c₀ * (2 * n + m + 2) + TA n m) +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4) (test generator A) :=
    (hmap.congr fun p => by
      simp only [test, check, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_comp]
      change PMF.bind _ _ = _
      congr 1; funext a; exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))).mono fun p => by
      have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * p.1 + p.2.length + 2 := by enc_len
      have h1 := Nat.mul_le_mul_left c₀ hlen
      dsimp only
      omega
  refine hcongr.mono fun n m => ?_
  have hd : dt ≤ max 1 dt := le_max_right 1 dt
  have h1 : 1 ≤ max 1 dt := le_max_left 1 dt
  have hp1 : 2 * n + m + 2 ≤ 2 * (n + m + TA n m + 1) ^ max 1 dt := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt h1) (n + m + TA n m + 1)
    nlinarith [Nat.zero_le (TA n m)]
  have hp2 : (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt ≤
      5 ^ dt * (n + m + TA n m + 1) ^ max 1 dt := by
    have hbase : 2 * (2 * n + m + 1) + 1 + TA n m + 1 ≤ 5 * (n + m + TA n m + 1) := by omega
    calc (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt
        ≤ (5 * (n + m + TA n m + 1)) ^ dt := Nat.pow_le_pow_left hbase dt
      _ = 5 ^ dt * (n + m + TA n m + 1) ^ dt := Nat.mul_pow 5 _ dt
      _ ≤ 5 ^ dt * (n + m + TA n m + 1) ^ max 1 dt :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  calc 2 * (c₀ * (2 * n + m + 2) + TA n m) +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4
      ≤ 2 * TA n m + (2 * c₀ * 2 + ct * 5 ^ dt + 4) * (n + m + TA n m + 1) ^ max 1 dt := by
        have hpospow : 1 ≤ (n + m + TA n m + 1) ^ max 1 dt := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith

/-- **General concrete PRG-to-OWF reduction** (`PRGToOneWay.oneWay_of_card_le` in concrete
`(t, ε)` form): whenever `|P n| ≤ δ n * 2 ^ ℓ n`, every `t`-time inverter against `generator` on
`ℓ n`-bit challenges has inversion probability at most `ε_PRG n (mapTime n t) + δ n` for a
monotone polynomial runtime transform `mapTime n t = 2 * t + c * (n + ℓ n + t + 1) ^ d`. -/
theorem oneWayWithin_of_card_le {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    {εPRG : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      (Game.WithinTimeUpTo encBool ℓ) εPRG)
    (P : ℕ → Finset (List Bool)) (hP : ∀ n (x : List Bool), ℓ x.length = ℓ n → x ∈ P n)
    {δ : ℕ → ℝ≥0} (hcard : ∀ n, ((P n).card : ℝ≥0) ≤ δ n * 2 ^ ℓ n) :
    ∃ c d : ℕ,
      Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
        (Game.WithinTimeUpTo encBits ℓ)
        (fun n t => εPRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) + δ n) := by
  obtain ⟨c, d, htest⟩ := exists_computesInTime_test hgen
  refine ⟨c, d, fun n t A hA => ?_⟩
  obtain ⟨TA, hTA_le, hTA⟩ := hA
  have htestWithin :
      Game.WithinTimeUpTo encBool ℓ n (2 * t + c * (n + ℓ n + t + 1) ^ d)
        (test generator A) := by
    refine ⟨_, fun m hm => ?_, htest A TA hTA⟩
    have hm_le : TA n m ≤ t := hTA_le m hm
    have hbase : n + m + TA n m + 1 ≤ n + ℓ n + t + 1 := by omega
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hm_le)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d))
  dsimp only
  rw [inversionGame_eq_prgRealGame, eval_prgRealGame]
  have hadv := hPRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) (test generator A) htestWithin
  dsimp only at hadv
  rw [eval_prgRealGame, eval_prgIdealGame] at hadv
  have hideal := succProbability_uniformList_test_le hlen A n (P n) (hP n) (δ n) (hcard n)
  exact ((NNReal.le_add_nndist _ _).trans_eq (add_comm _ _)).trans (add_le_add hadv hideal)

private theorem card_shortWords_sub_le {ℓ : ℕ → ℕ} (hdbl : ∀ n, 2 * n ≤ ℓ n) (n : ℕ) :
    ((BitString.shortWords (ℓ n - n)).card : ℝ≥0) ≤
      (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by
  have hlt : (BitString.shortWords (ℓ n - n)).card ≤ 2 ^ (ℓ n - n + 1) :=
    (BitString.card_shortWords_lt (ℓ n - n)).le
  have hle : n ≤ ℓ n := by have := hdbl n; omega
  have heq : (2 : ℝ≥0) ^ (ℓ n - n + 1) = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by
    calc
      (2 : ℝ≥0) ^ (ℓ n - n + 1) = 2 * (2 : ℝ≥0) ^ (ℓ n - n) := by rw [pow_succ']
      _ = 2 * (2 : ℝ≥0) ^ (ℓ n - n) * ((2⁻¹ : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * ((2 : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ n) := by ring
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ (ℓ n - n + n) := by rw [pow_add]
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by rw [Nat.sub_add_cancel hle]
  calc
    ((BitString.shortWords (ℓ n - n)).card : ℝ≥0) ≤ 2 ^ (ℓ n - n + 1) := by exact_mod_cast hlt
    _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := heq

/-- **Length-doubling concrete PRG-to-OWF reduction** (`2 * n ≤ ℓ n`): every `t`-time inverter
has success probability at most `ε_PRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) + 2 * (2⁻¹) ^ n`. -/
theorem oneWayWithin {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    (hdbl : ∀ n, 2 * n ≤ ℓ n)
    {εPRG : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      (Game.WithinTimeUpTo encBool ℓ) εPRG) :
    ∃ c d : ℕ,
      Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
        (Game.WithinTimeUpTo encBits ℓ)
        (fun n t => εPRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) + 2 * (2⁻¹ : ℝ≥0) ^ n) :=
  oneWayWithin_of_card_le hgen hlen hPRG (fun n => BitString.shortWords (ℓ n - n))
    (fun n x hx => BitString.mem_shortWords.mpr (by have := hdbl x.length; have := hdbl n; omega))
    (card_shortWords_sub_le hdbl)

private theorem card_wordsOfLength_sub_le {ℓ : ℕ → ℕ} (hgrow : ∀ n, n ≤ ℓ n) (n : ℕ) :
    ((BitString.wordsOfLength n).card : ℝ≥0) ≤ (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ ℓ n := by
  rw [BitString.card_wordsOfLength]
  have hsub : n + (ℓ n - n) = ℓ n := Nat.add_sub_of_le (hgrow n)
  refine le_of_eq ?_
  calc
    ((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n := by norm_cast
    _ = (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ (n + (ℓ n - n)) := by
        rw [pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
    _ = (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ ℓ n := by rw [hsub]

/-- **Injective-length concrete PRG-to-OWF reduction**: when `ℓ` is injective with `n ≤ ℓ n`,
every `t`-time inverter has success probability at most
`ε_PRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) + (2⁻¹) ^ (ℓ n - n)`. -/
theorem oneWayWithin_of_injective {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    (hinj : Function.Injective ℓ) (hgrow : ∀ n, n ≤ ℓ n)
    {εPRG : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      (Game.WithinTimeUpTo encBool ℓ) εPRG) :
    ∃ c d : ℕ,
      Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
        (Game.WithinTimeUpTo encBits ℓ)
        (fun n t => εPRG n (2 * t + c * (n + ℓ n + t + 1) ^ d) + (2⁻¹ : ℝ≥0) ^ (ℓ n - n)) :=
  oneWayWithin_of_card_le hgen hlen hPRG (fun n => BitString.wordsOfLength n)
    (fun _ _ hx => BitString.mem_wordsOfLength.mpr (hinj hx))
    (card_wordsOfLength_sub_le hgrow)

end PRGToOneWay

end Cslib.Crypto
