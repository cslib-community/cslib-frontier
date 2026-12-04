/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial

set_option linter.privateModule false

/-!
# Checked Tests for Word-Level GGM Puncturable PRF and Selective Security

Exercises `CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme` and
`CslibFrontier.Crypto.Computational.PuncturablePRF.Security` as a client:

1. **Concrete word puncturing & fixed-width bridge:** depth-`2` `toyBitPRG` checks via `decide`,
   length-mismatch / malformed-copath rejection boundaries, surplus-output truncation invariance,
   and exact agreement with `Cslib.Crypto.ggmPuncture` / `ggmEvalPunc`
   via `PuncturedKeyWord.ofFinite`.
2. **PPT & encoding client composition:** concrete `encPuncturedKeyWord` / `encPuncturedChallenge`
   separation checks, downstream `ComputableInPolyTime` client composing `ggmPunctureWord` and
   `ggmEvalPuncWord`, and `isPPT_pprfHopDistinguisher` on an explicit two-stage adversary.
3. **Out-of-domain stage-1 guard:** any adversary choosing `x*` of length `≠ inLen n` yields `0`
   advantage in `pprfSelectiveRealGame` vs. `pprfSelectiveIdealGame`.
4. **Non-vacuity / negative refutation (`zeroDoubler`):** the constant-zero doubler
   `seed ↦ replicate (2 * seed.length) false` achieves advantage `≥ 1 / 2` for all `n ≥ 1`
   against `zeroTargetAdversary`, refuting `GGM.SelectivePuncturedSecure zeroDoubler id` and (via
   `PseudorandomGenerator.ggmSelectivePuncturedSecure`) `PseudorandomGenerator zeroDoubler (2 * ·)`.
5. **Positive PRG client instantiation:** any uniform strict-PPT `PseudorandomGenerator` with
   `2 * n ≤ length n` satisfies `GGM.SelectivePuncturedSecure` for `id` and `fun n => 2 * n + 1`,
   and explicit hybrid reduction bounds match `pprfHopDistinguisher`.
-/

namespace CslibFrontierTests.Crypto.PuncturablePRFSecurity

open Cslib Cslib.Crypto Cslib.Crypto.GGM Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete word puncturing, boundary rejection, and fixed-width bridge -/

private def toyBitPRG : PRG.Generator (BitString 2) (BitString 4) :=
  ⟨fun s => Fin.cons (s 0) (Fin.cons (!(s 1)) (Fin.cons (!(s 0)) (Fin.cons (s 1) Fin.elim0)))⟩

private def toyGen : List Bool → List Bool :=
  listGenerator toyBitPRG

example :
    let pk := ggmPunctureWord toyGen [true, false] [false, true]
    pk.puncturedPoint = [false, true] ∧
      pk.copath.length = 2 ∧
      ggmEvalPuncWord toyGen pk [false, true] = none ∧
      ggmEvalPuncWord toyGen pk [false, false] =
        some (GGM.eval toyGen [true, false] [false, false]) ∧
      ggmEvalPuncWord toyGen pk [true, false] = some (GGM.eval toyGen [true, false] [true, false]) ∧
      ggmEvalPuncWord toyGen pk [true, true] = some (GGM.eval toyGen [true, false] [true, true]) ∧
      ggmEvalPuncWord toyGen pk [false] = none ∧
      ggmEvalPuncWord toyGen pk [false, true, false] = none ∧
      ggmEvalPuncWord toyGen ⟨[false, true], [[true, true]]⟩ [true, true] = none ∧
      ggmEvalPuncWord (fun s => toyGen s ++ [true, true])
        (ggmPunctureWord (fun s => toyGen s ++ [true, true]) [true, false] [false, true])
        [true, true] = some (GGM.eval toyGen [true, false] [true, true]) := by
  decide

private theorem toyBitPRG_bridge_check :
    let seed : BitString 2 := Fin.cons true (Fin.cons false Fin.elim0)
    let xStar : BitString 2 := Fin.cons false (Fin.cons true Fin.elim0)
    let x : BitString 2 := Fin.cons true (Fin.cons true Fin.elim0)
    PuncturedKeyWord.ofFinite (ggmPuncture toyBitPRG seed xStar) =
        ggmPunctureWord toyGen (List.ofFn seed) (List.ofFn xStar) ∧
      Option.map List.ofFn
          (ggmEvalPunc toyBitPRG (ggmPuncture toyBitPRG seed xStar) x) =
        ggmEvalPuncWord toyGen (PuncturedKeyWord.ofFinite (ggmPuncture toyBitPRG seed xStar))
          (List.ofFn x) ∧
      ggmEvalPuncWord toyGen (PuncturedKeyWord.ofFinite (ggmPuncture toyBitPRG seed xStar))
          (List.ofFn xStar) = none := by
  dsimp only [toyGen]
  refine ⟨ggmPunctureWord_ofFn toyBitPRG _ _, ?_, ?_⟩
  · exact (ggmEvalPuncWord_ofFn toyBitPRG _ _).symm
  · rw [← ggmPunctureWord_ofFn]
    exact ggmEvalPuncWord_puncturedPoint (listGenerator toyBitPRG) _

private theorem ggmEvalPuncWord_truncate_cons_check (generator : List Bool → List Bool)
    (a b c : Bool) (keyRest xRest yRest : List Bool) (hbc : b ≠ c)
    (hlen : yRest.length = xRest.length) :
    ggmEvalPuncWord (fun s => (generator s).take (2 * s.length))
        (ggmPunctureWord (fun s => (generator s).take (2 * s.length)) (a :: keyRest) (b :: xRest))
        (c :: yRest) =
      some (GGM.eval generator (GGM.child generator (a :: keyRest) c) yRest) ∧
      ∀ sib ∈ (ggmPunctureWord generator (a :: keyRest) (b :: xRest)).copath,
        sib.length ≤ (a :: keyRest).length := by
  rw [ggmPunctureWord_truncate, ggmEvalPuncWord_truncate]
  have heq : (c :: yRest).length = (b :: xRest).length := by simp [hlen]
  have hne : c :: yRest ≠ b :: xRest := fun h => hbc (List.cons.inj h).1.symm
  refine ⟨?_, mem_copath_ggmPunctureWord_length_le generator (a :: keyRest) (b :: xRest)⟩
  rw [ggmEvalPuncWord_of_ne generator (a :: keyRest) heq hne, GGM.eval_cons]

private theorem ggmEvalPuncWord_cons_diff_check (generator : List Bool → List Bool)
    (bStar b : Bool) (xStar xs sib : List Bool) (copath : List (List Bool))
    (hne : b ≠ bStar) (hlen : xs.length = xStar.length) (hco : copath.length = xStar.length) :
    ggmEvalPuncWord generator ⟨bStar :: xStar, sib :: copath⟩ (b :: xs) =
      some (GGM.eval generator sib xs) := by
  rw [ggmEvalPuncWord_cons _ _ _ _ _ _ _ hlen hco, ite_eq_right]
  intro h
  exact absurd h hne

private theorem ggmEvalPuncWord_none_iff_of_eq_len (generator : List Bool → List Bool)
    (key xStar x : List Bool) (hlen : x.length = xStar.length) :
    ggmEvalPuncWord generator (ggmPunctureWord generator key xStar) x = none ↔ x = xStar := by
  simpa [hlen, length_copath_ggmPunctureWord, puncturedPoint_ggmPunctureWord] using
    ggmEvalPuncWord_eq_none_iff generator (ggmPunctureWord generator key xStar) x

/-! ### 2. Encodings and uniform strict-PPT client composition -/

example :
    encPuncturedKeyWord ⟨[false, true], [[true, false], [false, false]]⟩ ≠
        encPuncturedKeyWord ⟨[false], [[true, false], [false, false]]⟩ ∧
      encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, true]⟩ ≠
        encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, false]⟩ := by
  decide

private def punctureAndEval (generator : List Bool → List Bool)
    (key xStar x : List Bool) : Option (List Bool) :=
  ggmEvalPuncWord generator (ggmPunctureWord generator key xStar) x

private theorem computableInPolyTime_punctureAndEval {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => punctureAndEval generator p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) (encSilentOption encBits) := by
  have hg :
      ComputableInPolyTime (fun p : List Bool × List Bool => ggmPunctureWord generator p.1 p.2)
        (encProd encBits encBits) encPuncturedKeyWord :=
    computableInPolyTime_ggmPunctureWord hgenerator
  have hev : ComputableInPolyTime
      (fun p : PuncturedKeyWord × List Bool => ggmEvalPuncWord generator p.1 p.2)
      (encProd encPuncturedKeyWord encBits) (encSilentOption encBits) :=
    computableInPolyTime_ggmEvalPuncWord hgenerator
  change ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool =>
      ggmEvalPuncWord generator (ggmPunctureWord generator p.1 p.2.1) p.2.2)
    (encProd encBits (encProd encBits encBits)) (encSilentOption encBits)
  fun_prop

/-! ### 3. Out-of-domain stage-1 target guard -/

private noncomputable def badLenAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool Unit := fun _ =>
  ⟨fun _ => pure ([], ()), fun _ _ => pure true⟩

private theorem twoStageIsPPT_badLenAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit badLenAdversary := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encProd encUnary encUnit) ([], ())).isPPTOn
  · exact (ComputableInPolyTime.const
      (encIn := encProd encUnary (encProd encUnit encPuncturedChallenge)) true).isPPTOn

private theorem advantage_badLenAdversary_eq_zero (generator : List Bool → List Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n)) =
      0 := by
  have hreal : ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n) =
      PMF.pure false := by
    simp [pprfSelectiveRealGame, badLenAdversary]
  have hideal :
      ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n) =
        PMF.pure false := by
    simp [pprfSelectiveIdealGame, badLenAdversary]
  simp [hreal, hideal, Game.advantage]

/-! ### 4. Negative non-vacuity check: constant zero doubler -/

private def zeroDoubler (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length) false

private theorem computableInPolyTime_zeroDoubler :
    ComputableInPolyTime zeroDoubler encBits encBits := by
  change ComputableInPolyTime (fun seed : List Bool => List.replicate (2 * seed.length) false)
    encBits encBits
  fun_prop

private noncomputable def zeroTargetAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool Unit := fun n =>
  ⟨fun _ => pure (List.replicate n false, ()),
   fun _ ch => pure (decide (ch.value = List.replicate n false))⟩

private theorem twoStageIsPPT_zeroTargetAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit zeroTargetAdversary := by
  refine ⟨?_, ?_⟩
  · change IsPPTOn (encProd encUnary encUnit) (encProd encBits encUnit)
      (fun p => pure (List.replicate p.1 false, ()))
    exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × Unit => (List.replicate p.1 false, ()))
      (encProd encUnary encUnit) (encProd encBits encUnit)).isPPTOn
  · change IsPPTOn (encProd encUnary (encProd encUnit encPuncturedChallenge)) encBool
      (fun p => pure (decide (p.2.2.value = List.replicate p.1 false)))
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × Unit × PuncturedChallenge =>
          decide (p.2.2.value = List.replicate p.1 false))
        (encProd encUnary (encProd encUnit encPuncturedChallenge)) encBool).isPPTOn

private theorem eval_zeroDoubler_replicate (key : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    GGM.eval zeroDoubler key (List.replicate k false) = List.replicate key.length false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [List.replicate_succ, GGM.eval_cons]
  have hfirst : GGM.child zeroDoubler key false = List.replicate key.length false := by
    simp only [GGM.child, GGM.selectChild, zeroDoubler, Bool.false_eq_true, ↓reduceIte,
      List.take_replicate, min_eq_left (by omega : key.length ≤ 2 * key.length)]
  rw [hfirst]
  clear hk
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, GGM.eval_cons]
      have hstep : GGM.child zeroDoubler (List.replicate key.length false) false =
          List.replicate key.length false := by
        simp only [GGM.child, GGM.selectChild, zeroDoubler, Bool.false_eq_true, ↓reduceIte,
          List.length_replicate, List.take_replicate,
          min_eq_left (by omega : key.length ≤ 2 * key.length)]
      simpa only [hstep] using ih

private theorem uniformList_replicate_false_le_half {n : ℕ} (hn : 1 ≤ n) :
    (PMF.bind (BitString.uniformList n) (fun y =>
        PMF.pure (decide (y = List.replicate n false))) true).toReal ≤ 1 / 2 := by
  have hprob : PMF.bind (BitString.uniformList n) (fun y =>
      PMF.pure (decide (y = List.replicate n false))) true =
      ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
    rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply]
    dsimp only [Function.comp_def]
    have hsingle : ∀ x : BitString n,
        (PMF.uniformOfFintype (BitString n)) x *
            (PMF.pure (decide (List.ofFn x = List.replicate n false))) true =
          if x = (fun _ => false) then ((2 ^ n : ℕ) : ENNReal)⁻¹ else 0 := by
      intro x
      by_cases hx : x = (fun _ => false)
      · subst hx
        simp [PMF.uniformOfFintype_apply]
      · have hne : List.ofFn x ≠ List.replicate n false := by
          intro heq
          apply hx
          funext i
          have hget := congrArg (fun l : List Bool => l.getD i.val false) heq
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
            Option.getD_some, Option.getD_some, List.getElem_ofFn, List.getElem_replicate] at hget
          exact hget
        simp [hx, hne]
    simp only [hsingle]
    rw [tsum_eq_single (fun _ : Fin n => false) fun _ hb => by simp [hb]]
    simp
  rw [hprob, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hpow : (2 : ℝ) ≤ (2 ^ n : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpow

private theorem advantage_pprfSelective_zeroDoubler_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) := by
  have hreal :
      ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n) true = 1 := by
    simp only [pprfSelectiveRealGame, zeroTargetAdversary, id_eq, List.length_replicate, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList, PMF.bind_apply]
    have hterm (key : List Bool) :
        (BitString.uniformList n) key *
            (PMF.pure (decide (GGM.eval zeroDoubler key (List.replicate n false) =
              List.replicate n false))) true =
          (BitString.uniformList n) key := by
      by_cases hk : (BitString.uniformList n) key = 0
      · simp [hk]
      · have hlen := BitString.length_of_mem_support_uniformList (by simpa using hk)
        simp [eval_zeroDoubler_replicate key hn, hlen]
    rw [tsum_congr hterm]
    exact PMF.tsum_coe _
  have hideal :
      ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n) =
        PMF.bind (BitString.uniformList n)
          (fun y => PMF.pure (decide (y = List.replicate n false))) := by
    simp only [pprfSelectiveIdealGame, zeroTargetAdversary, id_eq, List.length_replicate,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    have hconst :
        (fun a : List Bool =>
          PMF.bind (BitString.uniformList n) fun y =>
            PMF.pure (decide
              ((PuncturedChallenge.mk
                (ggmPunctureWord zeroDoubler a (List.replicate n false)) y).value =
                List.replicate n false))) =
          fun _ : List Bool =>
            PMF.bind (BitString.uniformList n) fun y =>
              PMF.pure (decide (y = List.replicate n false)) := by
      funext a
      congr 1
    rw [hconst, PMF.bind_const]
  rw [← NNReal.coe_le_coe]
  simp only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hreal,
    ENNReal.toReal_one, hideal]
  have hle := uniformList_replicate_false_le_half hn
  rw [abs_of_nonneg (by linarith)]
  push_cast
  linarith

private theorem not_selectivePuncturedSecure_zeroDoubler :
    ¬ GGM.SelectivePuncturedSecure zeroDoubler id := by
  intro hsec
  have hneg := hsec encUnit zeroTargetAdversary twoStageIsPPT_zeroTargetAdversary
  have hhalf : ¬ Negligible fun n => Game.advantage
      (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
      (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) :=
    not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      ((Filter.eventually_ge_atTop 1).mono fun _ hn => advantage_pprfSelective_zeroDoubler_ge hn)
  exact hhalf hneg

private theorem not_pseudorandomGenerator_zeroDoubler :
    ¬ ComputationallyIndistinguishable (generatorEnsemble zeroDoubler)
        (fun n => BitString.uniformList (2 * n)) ∧
      ¬ PseudorandomGenerator zeroDoubler (fun n => 2 * n) := by
  refine ⟨fun hind => ?_, fun hprg => ?_⟩
  · exact not_selectivePuncturedSecure_zeroDoubler
      (GGM.selectivePuncturedSecure_of_indistinguishable
        computableInPolyTime_zeroDoubler hind ComputableInPolyTime.id')
  · exact not_selectivePuncturedSecure_zeroDoubler
      (hprg.ggmSelectivePuncturedSecure (fun _ => le_rfl) ComputableInPolyTime.id')

/-! ### 5. Positive PRG client instantiations and PPT reduction composition -/

private theorem selectivePuncturedSecure_client_of_prg
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hprg : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n) :
    GGM.SelectivePuncturedSecure generator id ∧
      GGM.SelectivePuncturedSecure generator (fun n => 2 * n + 1) ∧
      IsPPT encBool (pprfHopDistinguisher generator id false zeroTargetAdversary) ∧
      Negligible (fun n => Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator id zeroTargetAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator id zeroTargetAdversary n))) := by
  have hid : GGM.SelectivePuncturedSecure generator id :=
    hprg.ggmSelectivePuncturedSecure hdouble ComputableInPolyTime.id'
  have hodd : GGM.SelectivePuncturedSecure generator (fun n => 2 * n + 1) :=
    hprg.ggmSelectivePuncturedSecure hdouble (by fun_prop)
  have hhop := isPPT_pprfHopDistinguisher hprg.polyTime ComputableInPolyTime.id' false
    twoStageIsPPT_zeroTargetAdversary
  have hadv := hid encUnit zeroTargetAdversary twoStageIsPPT_zeroTargetAdversary
  exact ⟨hid, hodd, hhop, hadv⟩

private theorem pprfHopDistinguisher_zeroDoubler_nonZero {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n)) = 0 ∧
        Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n)) = 0) := by
  intro ⟨h0, h1⟩
  have hle := advantage_pprfSelective_le zeroDoubler id zeroTargetAdversary n
  have hge := advantage_pprfSelective_zeroDoubler_ge hn
  rw [h0, h1, add_zero, mul_zero] at hle
  have hpos : (1 / 2 : ℝ≥0) ≤ 0 := hge.trans hle
  norm_num at hpos

end CslibFrontierTests.Crypto.PuncturablePRFSecurity
