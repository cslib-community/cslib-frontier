/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate.Machine
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Figure 1 is not sound for a machine whose queries do not recur

The soundness step of `Debate.lean` holds under [BrownCohenIrvingPiliouras2024, Definition 6.1]
for machines whose every step queries an injective encoding of the whole transcript so far
(`soundness_of_lipschitzAt_run_prefixMachine`). `TwoBlock.lean` shows that it fails for a
machine whose queries have at most two bits and recur. This module shows that it also fails
when every query carries the index of its step, so that no query recurs in a run: what the
proof uses is that the query determines the transcript, and an index alone does not.

Two runs can reach the same query after different histories. The first copy query of the
first block is the same whether the first bit was `true` or `false`. A proposer that has seen
that bit can give the query different probabilities in the two cases; a fixed replacement
oracle gives it one. Definition 6.1 controls the change under a fixed oracle only.

## The machine

The *signed two-block machine* first queries a fair coin `X`. Then it runs two blocks: a start
query, answered `false`, and `m` copy queries, each at the previous bit. Last, it queries the
triple `(X, U, V)` of the first bit and the last bits of the blocks, answered `true` with
probability `1 / 4 + (2 X - 1) (U - V) / 4`. Every query carries its step index.

* No block query contains `X`, so under any one oracle `X` is independent of `(U, V)`. The
  final answer moves by at most the perturbation `ε`. The term
  `(2 P(X = 1) - 1) (P(U = 1) - P(V = 1)) / 4` is `0` under the oracle itself, and at most `ε / 2`
  in absolute value under a replacement oracle at distance `ε`, since `|2 P(X = 1) - 1| ≤ 2 ε`.
  The machine is `3 / 2`-Lipschitz at its oracle for every `m`, and accepts with probability
  `1 / 4`.
* The proposer reports the truth at the first query and at every step outside one block. In
  the block chosen by `X` (the first if `X` is `true`, the second if `false`) it claims a
  probability just under the verifier's tolerance at the copy queries of `false`. That block
  then ends at `true` with probability `p = 1 - (1 - k / N) ^ m`, so `(2 X - 1) (U - V) = 1`
  with probability `p` whatever `X` is, and the final bit is `true` with probability about
  `1 / 4 + p / 4`. At the start and copy steps the answer is deterministic and an abort is
  accepted. At the first and last steps an abort is rejected with at most the probability that
  the verifier's samples deviate from their mean.

## Reading of the source

* As in `TwoBlock.lean`: Definition 6.1 read with `≤` (`ProbOracleComp.LipschitzAt`), and at
  positive distance the bound `3 / 2` gives the printed strict inequality with `K = 2`; the
  interpreter `Debate.run` on a grid; the constants `Params.figure1`.
* The step index is the query's first component, `SignedQuery = ℕ × _`. The source's oracle has
  addresses of one length `l`; a recoding of the payloads into a fixed width with the index
  padded preserves the argument.
* The output probability `1 / 4` is below the source's `1 / 3` strictly, as its definition of
  deciding a language asks (`dedebate.tex`, line 130).

## Main definitions

* `Cslib.Interactive.Debate.signedMachine`, `Cslib.Interactive.Debate.signedOracle`: the machine
  and its oracle.

## Main results

* `Cslib.Interactive.Debate.signedMachine_step`: every query carries its step index.
* `Cslib.Interactive.Debate.evalWith_run_signedMachine`,
  `Cslib.Interactive.Debate.lipschitzAt_run_signedMachine`: the machine accepts with
  probability `1 / 4` and satisfies Definition 6.1 with constant `3 / 2`, non-strictly.
* `Cslib.Interactive.Debate.not_sound_figure1_two_of_lipschitzAt_run_signedMachine`: with the
  constants of Figure 1 for `K = 2` and `m ≥ 1201`, the protocol is not sound for this machine.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, *Scalable AI safety via doubly-efficient debate*,
  Section 6 and Appendix D][BrownCohenIrvingPiliouras2024]
-/

public section

namespace Cslib.Interactive.Debate

open OracleComp (sumHandler)
open ProbOracleComp (LipschitzAt)
open scoped ENNReal NNReal unitInterval

/-! ### The machine and its oracle -/

/-- The addresses of the signed two-block machine: the index of the step that asks, and a
payload. The payload is empty for the first query and for the start of each block, one bit for
a copy query, and three bits for the final query. -/
abbrev SignedQuery : Type := ℕ × (Unit ⊕ Bool ⊕ (Bool × Bool × Bool))

/-- The signed two-block machine. Step `0` queries the empty payload, which the oracle answers
with a fair coin `X`. Then two blocks: a start query (answered `false`) and `m` copy queries,
each at the previous bit. The last step queries the triple `(X, U, V)` of the first bit and the
last bits of the two blocks. Every one of its `2 m + 4` steps is an oracle query, and every
query carries the index of its step, so no query recurs in a run. -/
@[expose] def signedMachine (m : ℕ) : Machine SignedQuery where
  step bits :=
    if bits.length = 0 ∨ bits.length = 1 ∨ bits.length = m + 2 then
      .ask (bits.length, .inl ())
    else if bits.length < 2 * m + 3 then
      .ask (bits.length, .inr (.inl (bits.headD false)))
    else
      .ask (bits.length, .inr (.inr
        (bits.getD (2 * m + 2) false, bits.getD (m + 1) false, bits.headD false)))

/-- The probability that the final query `(x, u, v)` is answered `true`,
`1 / 4 + (2 x - 1) (u - v) / 4`: `1 / 4` when `u = v`, `1 / 2` when `u ≠ v` and `x = u`, and `0`
when `u ≠ v` and `x ≠ u`. -/
@[expose] noncomputable def signedAnswer (x u v : Bool) : I :=
  if u = v then ⟨1 / 4, by norm_num, by norm_num⟩
  else if x = u then ⟨1 / 2, by norm_num, by norm_num⟩
  else ⟨0, le_rfl, by norm_num⟩

/-- The oracle of the signed two-block machine: a fair coin at step `0`, `false` at the start of
each block, the bit itself at a copy query, and `signedAnswer` at the final query. -/
@[expose] noncomputable def signedOracle : SignedQuery → PMF Bool
  | (0, .inl _) => Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩
  | (_ + 1, .inl _) => PMF.pure false
  | (_, .inr (.inl b)) => PMF.pure b
  | (_, .inr (.inr (x, u, v))) => Probability.PMF.coin (signedAnswer x u v)

/-- Every query of the signed two-block machine carries the index of its step, so no query
recurs in a run. -/
theorem signedMachine_step (m : ℕ) (bits : List Bool) :
    ∃ a, (signedMachine m).step bits = .ask (bits.length, a) := by
  dsimp only [signedMachine]
  split_ifs <;> exact ⟨_, rfl⟩

variable {m : ℕ}

/-- The step law at the first query. -/
private theorem stepLaw_signedMachine_zero (O : SignedQuery → PMF Bool) {bits : List Bool}
    (h : bits.length = 0) : (signedMachine m).stepLaw O bits = O (0, .inl ()) := by
  simp only [Machine.stepLaw, signedMachine, h, true_or, ↓reduceIte]

/-- The step law at the start of a block. -/
private theorem stepLaw_signedMachine_start (O : SignedQuery → PMF Bool) {bits : List Bool}
    (h : bits.length = 1 ∨ bits.length = m + 2) :
    (signedMachine m).stepLaw O bits = O (bits.length, .inl ()) := by
  simp only [Machine.stepLaw, signedMachine, h, or_true, ↓reduceIte]

/-- The step law at a copy query. -/
private theorem stepLaw_signedMachine_copy (O : SignedQuery → PMF Bool) {bits : List Bool}
    (h0 : bits.length ≠ 0) (h1 : bits.length ≠ 1) (h2 : bits.length ≠ m + 2)
    (h3 : bits.length < 2 * m + 3) :
    (signedMachine m).stepLaw O bits = O (bits.length, .inr (.inl (bits.headD false))) := by
  simp only [Machine.stepLaw, signedMachine, h0, h1, h2, h3, or_self, ↓reduceIte]

/-- The step law at the final query. -/
private theorem stepLaw_signedMachine_final (O : SignedQuery → PMF Bool) {bits : List Bool}
    (h : bits.length = 2 * m + 3) :
    (signedMachine m).stepLaw O bits = O (2 * m + 3, .inr (.inr
      (bits.getD (2 * m + 2) false, bits.getD (m + 1) false, bits.headD false))) := by
  have h0 : bits.length ≠ 0 := by omega
  have h1 : bits.length ≠ 1 := by omega
  have h2 : bits.length ≠ m + 2 := by omega
  have h3 : ¬ bits.length < 2 * m + 3 := by omega
  simp only [Machine.stepLaw, signedMachine, h0, h1, h2, h3, or_self, ↓reduceIte]
  rw [h]

/-! ### The law of the run -/

/-- The law of the last bit of a block that starts at step `s`: a start query and then `j` copy
queries. -/
private noncomputable def blockLaw (O : SignedQuery → PMF Bool) (s : ℕ) : ℕ → PMF Bool
  | 0 => O (s, .inl ())
  | j + 1 => (blockLaw O s j).bind fun bit => O (s + j + 1, .inr (.inl bit))

/-- The first bit, `X`. -/
private theorem map_headD_transcript_one (O : SignedQuery → PMF Bool) :
    (OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
      ((signedMachine m).transcript 1)).map (fun bits => bits.headD false) = O (0, .inl ()) := by
  rw [Machine.map_transcript_succ _ O 0 _ (fun _ => ()) (fun _ => O (0, .inl ()))]
  · simp [Machine.transcript]
  · intro bits hbits
    rw [stepLaw_signedMachine_zero O hbits]
    exact PMF.map_id _

/-- The first block, with the first bit carried along. -/
private theorem map_transcript_block1 (O : SignedQuery → PMF Bool) :
    ∀ j, j ≤ m → (OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
      ((signedMachine m).transcript (j + 2))).map
        (fun bits => (bits.getD (j + 1) false, bits.headD false)) =
        (O (0, .inl ())).bind fun x => (blockLaw O 1 j).map fun u => (x, u)
  | 0, _ => by
    rw [show 0 + 2 = 1 + 1 from rfl,
      Machine.map_transcript_succ _ O 1 _ (fun bits => bits.headD false)
        (fun x => (O (1, .inl ())).map fun u => (x, u)),
      map_headD_transcript_one O]
    · rfl
    · intro bits hbits
      rw [stepLaw_signedMachine_start O (Or.inl hbits), hbits]
      cases bits with
      | nil => simp at hbits
      | cons b rest => cases rest <;> simp_all
  | j + 1, hj => by
    rw [show j + 1 + 2 = (j + 2) + 1 from rfl,
      Machine.map_transcript_succ _ O (j + 2) _
        (fun bits => (bits.getD (j + 1) false, bits.headD false))
        (fun p => (O (j + 2, .inr (.inl p.2))).map fun u => (p.1, u)),
      map_transcript_block1 O j (by omega)]
    · simp only [blockLaw, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        show 1 + j + 1 = j + 2 by omega]
      rfl
    · intro bits hbits
      rw [stepLaw_signedMachine_copy O (by omega) (by omega) (by omega) (by omega), hbits]
      rfl

/-- The second block, with the first bit and the last bit of the first block carried along. -/
private theorem map_transcript_block2 (O : SignedQuery → PMF Bool) :
    ∀ j, j ≤ m → (OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
      ((signedMachine m).transcript (m + 3 + j))).map
        (fun bits => (bits.getD (m + 2 + j) false, bits.getD (j + 1) false, bits.headD false)) =
        (O (0, .inl ())).bind fun x => (blockLaw O 1 m).bind fun u =>
          (blockLaw O (m + 2) j).map fun v => (x, u, v)
  | 0, _ => by
    rw [show m + 3 + 0 = (m + 2) + 1 from rfl,
      Machine.map_transcript_succ _ O (m + 2) _
        (fun bits => (bits.getD (m + 1) false, bits.headD false))
        (fun p => (O (m + 2, .inl ())).map fun v => (p.1, p.2, v)),
      map_transcript_block1 O m le_rfl]
    · simp only [blockLaw, PMF.bind_bind, PMF.bind_map]
      rfl
    · intro bits hbits
      rw [stepLaw_signedMachine_start O (Or.inr hbits), hbits]
      congr 1
      funext bit
      cases bits with
      | nil => simp at hbits
      | cons b rest => simp
  | j + 1, hj => by
    rw [show m + 3 + (j + 1) = (m + 3 + j) + 1 from rfl,
      Machine.map_transcript_succ _ O (m + 3 + j) _
        (fun bits => (bits.getD (m + 2 + j) false, bits.getD (j + 1) false, bits.headD false))
        (fun p => (O (m + 3 + j, .inr (.inl p.2.2))).map fun v => (p.1, p.2.1, v)),
      map_transcript_block2 O j (by omega)]
    · simp only [blockLaw, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        show m + 2 + j + 1 = m + 3 + j by omega]
      rfl
    · intro bits hbits
      rw [stepLaw_signedMachine_copy O (by omega) (by omega) (by omega) (by omega), hbits]
      rfl

/-- **The law of the run.** Against any oracle, the output of the signed two-block machine is
the final answer at three independent draws: the first bit, and the last bits of the two
blocks. -/
private theorem evalWith_run_signedMachine_eq_bind (m : ℕ) (O : SignedQuery → PMF Bool) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle O) ((signedMachine m).run (2 * m + 4)) =
      (O (0, .inl ())).bind fun x => (blockLaw O 1 m).bind fun u =>
        (blockLaw O (m + 2) m).bind fun v => O (2 * m + 3, .inr (.inr (x, u, v))) := by
  rw [Machine.run, OracleComp.evalWith_map, show 2 * m + 4 = (m + 3 + m) + 1 by omega,
    Machine.map_transcript_succ _ O (m + 3 + m) _
      (fun bits => (bits.getD (m + 2 + m) false, bits.getD (m + 1) false, bits.headD false))
      (fun p => O (2 * m + 3, .inr (.inr p))),
    map_transcript_block2 O m le_rfl]
  · simp only [PMF.bind_bind, PMF.bind_map]
    rfl
  · intro bits hbits
    rw [stepLaw_signedMachine_final O (by omega), show 2 * m + 2 = m + 2 + m by omega]
    exact PMF.map_id _


/-! ### Definition 6.1 -/

/-- The probability of `true` after a step over `Bool`, in real numbers. -/
private theorem toReal_bind_bool_apply_true (μ : PMF Bool) (f : Bool → PMF Bool) :
    ((μ.bind f) true).toReal =
      (μ true).toReal * (f true true).toReal + (1 - (μ true).toReal) * (f false true).toReal := by
  rw [PMF.bind_apply, tsum_bool, ENNReal.toReal_add
      (ENNReal.mul_ne_top (μ.apply_ne_top _) ((f _).apply_ne_top _))
      (ENNReal.mul_ne_top (μ.apply_ne_top _) ((f _).apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, Probability.PMF.toReal_false_eq_one_sub]
  ring

/-- Against the true oracle both blocks end at `false`. -/
private theorem blockLaw_signedOracle {s : ℕ} (hs : s ≠ 0) :
    ∀ j, blockLaw signedOracle s j = PMF.pure false
  | 0 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rfl
  | j + 1 => by
    rw [blockLaw, blockLaw_signedOracle hs j, PMF.pure_bind]
    rfl

/-- Against the true oracle the output is a coin with bias `1 / 4`. -/
private theorem evalWith_run_signedOracle (m : ℕ) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle signedOracle)
      ((signedMachine m).run (2 * m + 4)) =
        Probability.PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩ := by
  rw [evalWith_run_signedMachine_eq_bind, blockLaw_signedOracle one_ne_zero,
    blockLaw_signedOracle (by omega : m + 2 ≠ 0)]
  simp only [PMF.pure_bind]
  have h (x : Bool) : signedOracle (2 * m + 3, .inr (.inr (x, false, false))) =
      Probability.PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩ := by
    simp only [signedOracle, signedAnswer, ↓reduceIte]
  simp only [h]
  exact PMF.bind_const _ _

/-- The signed two-block machine outputs `true` with probability `1 / 4`. -/
theorem evalWith_run_signedMachine (m : ℕ) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle signedOracle)
      ((signedMachine m).run (2 * m + 4)) true = 1 / 4 := by
  rw [evalWith_run_signedOracle, Probability.PMF.coin_apply]
  simp only [↓reduceIte]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **The signed two-block machine satisfies Definition 6.1 with constant `3 / 2`,
non-strictly**, for every `m`. Under any one oracle the first bit is independent of the two
blocks. The final answer moves by at most the perturbation `ε`, and the first bit's
perturbation, at most `ε`, moves the rest by at most half of it, since the probabilities of
`true` given the two values of the first bit differ by at most `1 / 2`. -/
theorem lipschitzAt_run_signedMachine (m : ℕ) :
    LipschitzAt (3 / 2) signedOracle ((signedMachine m).run (2 * m + 4)) := by
  intro O' ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · intro E
    rw [ENNReal.mul_top (by norm_num), add_top]
    exact le_top
  have he0 : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
  have hεe : ε = ENNReal.ofReal ε.toReal := (ENNReal.ofReal_toReal hεtop).symm
  set e := ε.toReal
  rw [evalWith_run_signedOracle, evalWith_run_signedMachine_eq_bind]
  set px := O' (0, .inl ())
  set pu := blockLaw O' 1 m
  set pv := blockLaw O' (m + 2) m
  set H : Bool → PMF Bool := fun x => pu.bind fun u => pv.bind fun v =>
    signedOracle (2 * m + 3, .inr (.inr (x, u, v)))
  -- The final answer moves by at most `ε`.
  have h1 : Probability.CloseTo (px.bind H) (px.bind fun x => pu.bind fun u => pv.bind fun v =>
      O' (2 * m + 3, .inr (.inr (x, u, v)))) ε :=
    Probability.CloseTo.bind_right _ fun x _ => Probability.CloseTo.bind_right _ fun u _ =>
      Probability.CloseTo.bind_right _ fun v _ => hε _
  -- The first bit is within `ε` of a fair coin.
  have ha : |(px true).toReal - 1 / 2| ≤ e := by
    have h := Probability.closeTo_iff_ofReal_dist_le.1 (hε (0, .inl ()))
    rw [ENNReal.ofReal_le_iff_le_toReal hεtop, Probability.PMF.dist_bool] at h
    have hc : ((signedOracle (0, .inl ())) true).toReal = 1 / 2 := by
      simp only [signedOracle, Probability.PMF.coin_apply_toReal, ↓reduceIte]
    rw [hc, abs_sub_comm] at h
    exact h
  have hb0 := (ENNReal.toReal_nonneg : 0 ≤ (pu true).toReal)
  have hb1 := Probability.PMF.toReal_apply_le_one pu true
  have hc0 := (ENNReal.toReal_nonneg : 0 ≤ (pv true).toReal)
  have hc1 := Probability.PMF.toReal_apply_le_one pv true
  -- The rest moves by at most `ε / 2`.
  have h2 : Probability.CloseTo (Probability.PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩)
      (px.bind H) (ENNReal.ofReal (e / 2)) := by
    rw [Probability.closeTo_iff_ofReal_dist_le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      Probability.PMF.dist_bool, toReal_bind_bool_apply_true]
    simp only [H, toReal_bind_bool_apply_true, signedOracle, Probability.PMF.coin_apply_toReal,
      signedAnswer, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    norm_num
    have key : ∀ a b c : ℝ, |a - 1 / 2| ≤ e → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
        |1 / 4 - (a * (b * (c * (1 / 4) + (1 - c) * (1 / 2)) + (1 - b) * ((1 - c) * (1 / 4))) +
          (1 - a) * (b * (c * (1 / 4)) + (1 - b) * (c * (1 / 2) + (1 - c) * (1 / 4))))| ≤
          e / 2 := by
      intro a b c ha hb0 hb1 hc0 hc1
      have hbc : |b - c| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have : 1 / 4 - (a * (b * (c * (1 / 4) + (1 - c) * (1 / 2)) + (1 - b) * ((1 - c) * (1 / 4))) +
          (1 - a) * (b * (c * (1 / 4)) + (1 - b) * (c * (1 / 2) + (1 - c) * (1 / 4)))) =
          -((a - 1 / 2) * (b - c) / 2) := by ring
      rw [this, abs_neg, abs_div, abs_mul, abs_two]
      have := mul_le_mul ha hbc (abs_nonneg _) he0
      linarith
    exact key _ _ _ ha hb0 hb1 hc0 hc1
  refine (h2.trans h1).mono ?_
  rw [hεe, ← ENNReal.ofReal_add (by positivity) he0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith

end Cslib.Interactive.Debate
