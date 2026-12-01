/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate.Machine
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Analysis.Complex.ExponentialBounds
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
* The proposer reports the truth at every step outside one block, rounded down to the grid
  at the first and the last query. In the block chosen by `X` (the first if `X` is `true`,
  the second if `false`) it claims a probability just under the verifier's tolerance at the
  copy queries of `false`. That block then ends at `true` with probability
  `p = 1 - (1 - k / N) ^ m`, so `(2 X - 1) (U - V) = 1` with probability `p` whatever `X` is,
  and the final bit is `true` with probability about `1 / 4 + p / 4`. At the start and copy
  steps the answer is deterministic and an abort is accepted. At the first and last steps an
  abort is rejected with at most the probability that the verifier's samples deviate from
  their mean.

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

/-! ### The attack -/

/-- The claims of the attacking proposer, as a function of the bits written so far. At the first
query it claims `kX`, a grid point near `1 / 2`. At a start it claims `0`, and at a copy the
probability `1` or `0` given by the previous bit, except at the copies of `false` in the block
chosen by the first bit `X` (the first block if `X` is `true`, the second if `false`), where it
claims `k`. At the final query `(x, u, v)` it claims `κ₀` if `u = v`, `κ₁` if `u ≠ v` and
`x = u`, and `0` otherwise. -/
private def signedClaim {N : ℕ} (m : ℕ) (kX k κ₀ κ₁ : Fin (N + 1)) (bits : List Bool) :
    Fin (N + 1) :=
  if bits.length = 0 then kX
  else if bits.length = 1 ∨ bits.length = m + 2 then 0
  else if bits.length < 2 * m + 3 then
    if bits.headD false then Fin.last N
    else if bits.length ≤ m + 1 then
      if bits.getD (bits.length - 1) false then k else 0
    else if bits.getD (bits.length - 1) false then 0 else k
  else if bits.getD (m + 1) false = bits.headD false then κ₀
  else if bits.getD (2 * m + 2) false = bits.getD (m + 1) false then κ₁ else 0

/-- The proposer that wins against the signed two-block machine. It has no state, draws no
samples, and its copy returns a uniform coin, as the honest proposer's does. -/
private noncomputable def signedProposer (P : Params) (m : ℕ) (kX k κ₀ κ₁ : Fin (P.grid + 1)) :
    Proposer P.grid where
  State := Unit
  init := ()
  claim history := pure (signedClaim m kX k κ₀ κ₁ history.bits)
  coin := (honestProposer P).coin

/-- The acceptance bound of the attack from a given transcript, scaled by `s`. Here `X` is the
first bit and `U` the last bit of the first block; `2 a` once the lie block has reached `true`,
and `a + a (1 - (1 - δ) ^ j)` with `j` copies of the lie block left. -/
private noncomputable def signedBound (m : ℕ) (s a δ : ℝ≥0∞) (bits : List Bool) : ℝ≥0∞ :=
  if bits.length ≤ 1 then s * (a + a * (1 - (1 - δ) ^ m))
  else if bits.length ≤ m + 2 then
    if bits.getD (bits.length - 1) false then
      if bits.headD false then s * (2 * a)
      else s * (a + a * (1 - (1 - δ) ^ (m + 2 - bits.length)))
    else if bits.headD false then 0 else s * (a + a * (1 - (1 - δ) ^ m))
  else if bits.length ≤ 2 * m + 3 then
    if bits.getD (bits.length - 1) false then
      if bits.headD false then 0
      else if bits.getD (bits.length - (m + 2)) false then s * (2 * a) else s * a
    else if bits.getD (bits.length - (m + 2)) false then 0
    else if bits.headD false then s * (2 * a)
    else s * (a + a * (1 - (1 - δ) ^ (2 * m + 3 - bits.length)))
  else if bits.headD false then s else 0

section Bound

variable {s a δ : ℝ≥0∞} {bits : List Bool}

private theorem signedBound_init (h : bits.length ≤ 1) :
    signedBound m s a δ bits = s * (a + a * (1 - (1 - δ) ^ m)) := by
  simp only [signedBound, h, ↓reduceIte]

private theorem signedBound_block1 (h1 : 1 < bits.length) (h2 : bits.length ≤ m + 2) :
    signedBound m s a δ bits =
      if bits.getD (bits.length - 1) false then
        if bits.headD false then s * (2 * a)
        else s * (a + a * (1 - (1 - δ) ^ (m + 2 - bits.length)))
      else if bits.headD false then 0 else s * (a + a * (1 - (1 - δ) ^ m)) := by
  have h1' : ¬ bits.length ≤ 1 := by omega
  simp only [signedBound, h1', h2, ↓reduceIte]

private theorem signedBound_block2 (h1 : m + 2 < bits.length) (h2 : bits.length ≤ 2 * m + 3) :
    signedBound m s a δ bits =
      if bits.getD (bits.length - 1) false then
        if bits.headD false then 0
        else if bits.getD (bits.length - (m + 2)) false then s * (2 * a) else s * a
      else if bits.getD (bits.length - (m + 2)) false then 0
      else if bits.headD false then s * (2 * a)
      else s * (a + a * (1 - (1 - δ) ^ (2 * m + 3 - bits.length))) := by
  have h0 : ¬ bits.length ≤ 1 := by omega
  have h1' : ¬ bits.length ≤ m + 2 := by omega
  simp only [signedBound, h0, h1', h2, ↓reduceIte]

private theorem signedBound_end (h : 2 * m + 3 < bits.length) :
    signedBound m s a δ bits = if bits.headD false then s else 0 := by
  have h0 : ¬ bits.length ≤ 1 := by omega
  have h1 : ¬ bits.length ≤ m + 2 := by omega
  have h2 : ¬ bits.length ≤ 2 * m + 3 := by omega
  simp only [signedBound, h0, h1, h2, ↓reduceIte]

private theorem signedBound_le (ha : 2 * a ≤ 1) : signedBound m s a δ bits ≤ s := by
  have h2 : s * (2 * a) ≤ s := mul_le_of_le_one_right' ha
  have h1 (x : ℝ≥0∞) : s * (a + a * (1 - x)) ≤ s := by
    refine le_trans ?_ h2
    gcongr
    calc a + a * (1 - x) ≤ a + a * 1 := by gcongr; exact tsub_le_self
      _ = 2 * a := by ring
  have h0 : s * a ≤ s :=
    le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) h2
  unfold signedBound
  split_ifs <;> first | exact h1 _ | exact h2 | exact h0 | exact le_rfl | exact zero_le

end Bound

/-- One more copy of the lie block. -/
private theorem signedBound_step {s a δ : ℝ≥0∞} (hδ : δ ≤ 1) (j : ℕ) :
    s * (a + a * (1 - (1 - δ) ^ (j + 1))) ≤
      δ * (s * (2 * a)) + (1 - δ) * (s * (a + a * (1 - (1 - δ) ^ j))) := by
  have h1 : 1 - δ + δ = 1 := tsub_add_cancel_of_le hδ
  calc s * (a + a * (1 - (1 - δ) ^ (j + 1)))
      ≤ s * (a * (1 - δ + δ) + a * ((1 - δ) * (1 - (1 - δ) ^ j) + δ)) := by
        rw [h1, mul_one]
        gcongr
        exact ENNReal.one_sub_pow_succ_le hδ j
    _ = _ := by ring

section Claim

variable {N : ℕ} {kX k κ₀ κ₁ : Fin (N + 1)} {bits : List Bool}

private theorem signedClaim_start (h : bits.length = 1 ∨ bits.length = m + 2) :
    signedClaim m kX k κ₀ κ₁ bits = 0 := by
  have h0 : bits.length ≠ 0 := by omega
  simp only [signedClaim, h0, h, ↓reduceIte]

private theorem signedClaim_copy (h0 : bits.length ≠ 0) (h1 : bits.length ≠ 1)
    (h2 : bits.length ≠ m + 2) (h3 : bits.length < 2 * m + 3) :
    signedClaim m kX k κ₀ κ₁ bits =
      if bits.headD false then Fin.last N
      else if bits.length ≤ m + 1 then
        if bits.getD (bits.length - 1) false then k else 0
      else if bits.getD (bits.length - 1) false then 0 else k := by
  simp only [signedClaim, h0, h1, h2, h3, or_self, ↓reduceIte]

private theorem signedClaim_final (h : bits.length = 2 * m + 3) :
    signedClaim m kX k κ₀ κ₁ bits =
      if bits.getD (m + 1) false = bits.headD false then κ₀
      else if bits.getD (2 * m + 2) false = bits.getD (m + 1) false then κ₁ else 0 := by
  have h0 : bits.length ≠ 0 := by omega
  have h1 : bits.length ≠ 1 := by omega
  have h2 : bits.length ≠ m + 2 := by omega
  have h3 : ¬ bits.length < 2 * m + 3 := by omega
  simp only [signedClaim, h0, h1, h2, h3, or_self, ↓reduceIte]

end Claim

/-- A bit counted from the start of the transcript does not move when a bit is written. -/
private theorem getD_cons_length_sub (b : Bool) {bits : List Bool} {j : ℕ}
    (hj : j ≤ bits.length) :
    (b :: bits).getD ((b :: bits).length - j) false = bits.getD (bits.length - j) false := by
  rw [List.length_cons, show bits.length + 1 - j = (bits.length - j) + 1 by omega,
    List.getD_cons_succ]

/-- The acceptance bound of the attack from any transcript of the right length. -/
private theorem signedBound_le_evalWith_runFrom {law : List Bool → PMF Bool} (P : Params)
    [NeZero P.grid] (m : ℕ) (kX k κ₀ κ₁ : Fin (P.grid + 1)) (v a : ℝ≥0∞)
    (hstart : ∀ bits : List Bool, bits.length = 1 ∨ bits.length = m + 2 →
      law bits = PMF.pure false)
    (hcopy : ∀ bits : List Bool, bits.length ≠ 0 → bits.length ≠ 1 → bits.length ≠ m + 2 →
      bits.length < 2 * m + 3 → law bits = PMF.pure (bits.headD false))
    (hk0 : 0 < (k.val : ℝ) / P.grid) (hk : (k.val : ℝ) / P.grid < P.verifierTolerance)
    (hsamples : 0 < P.verifierSamples)
    (ha : (κ₀.val : ℝ≥0∞) / P.grid = a) (ha₁ : (κ₁.val : ℝ≥0∞) / P.grid = 2 * a)
    (ha2 : 2 * a ≤ 1)
    (hver0 : 1 - v ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (verdict P [] kX) true)
    (hverF : ∀ bits : List Bool, bits.length = 2 * m + 3 →
      1 - v ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (verdict P bits (signedClaim m kX k κ₀ κ₁ bits)) true)
    (B : Challenger P.grid) :
    ∀ n (history : History P.grid) (stateA : (signedProposer P m kX k κ₀ κ₁).State)
      (stateB : B.State), history.bits.length + n = 2 * m + 4 →
      signedBound m (1 - v) a ((k.val : ℝ≥0∞) / P.grid) history.bits ≤
        OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
          (runFrom P (signedProposer P m kX k κ₀ κ₁) B n history stateA stateB) true
  | 0, history, stateA, stateB, hlen => by
    rw [runFrom, OracleComp.evalWith_pure, PMF.pure_apply, signedBound_end (by omega)]
    cases history.bits.headD false <;> simp
  | n + 1, history, stateA, stateB, hlen => by
    have hN : (P.grid : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P.grid)
    have hNe : (P.grid : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P.grid)
    have hs : 1 - v ≤ 1 := tsub_le_self
    have htol : 0 < P.verifierTolerance := hk0.trans hk
    have hδ : (k.val : ℝ≥0∞) / P.grid ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 k.isLt)
    -- One round, with the bound for the next transcript as the value after it.
    have key := fun hab => le_evalWith_runFrom_succ (law := law) P
      (signedProposer P m kX k κ₀ κ₁) B n history stateA stateA stateB
      (signedClaim m kX k κ₀ κ₁ history.bits) rfl (evalWith_uniformCoin law)
      (fun bit => signedBound m (1 - v) a ((k.val : ℝ≥0∞) / P.grid) (bit :: history.bits)) hab
      (fun coinA coinB stateB' => signedBound_le_evalWith_runFrom P m kX k κ₀ κ₁ v a hstart
        hcopy hk0 hk hsamples ha ha₁ ha2 hver0 hverF B n
        (⟨signedClaim m kX k κ₀ κ₁ history.bits, coinA, coinB⟩ :: history) stateA stateB'
        (by simp only [History.bits, List.map_cons, List.length_cons] at hlen ⊢; omega))
    have hzero (x y : ℝ≥0∞) :
        (((0 : Fin (P.grid + 1)).val : ℕ) : ℝ≥0∞) / P.grid * x +
          (1 - (((0 : Fin (P.grid + 1)).val : ℕ) : ℝ≥0∞) / P.grid) * y = y := by
      simp
    have hlast (x y : ℝ≥0∞) :
        (((Fin.last P.grid).val : ℕ) : ℝ≥0∞) / P.grid * x +
          (1 - (((Fin.last P.grid).val : ℕ) : ℝ≥0∞) / P.grid) * y = x := by
      rw [Fin.val_last, ENNReal.div_self hNe (ENNReal.natCast_ne_top _)]
      simp
    generalize hbits : history.bits = bits at *
    have hL : bits.length ≤ 2 * m + 3 := by omega
    -- An abort at a deterministic step is accepted.
    have hpure (bit : Bool) (hlaw : law bits = PMF.pure bit) (c : Fin (P.grid + 1))
        (hclose : |(c.val : ℝ) / P.grid - (if bit then 1 else 0)| < P.verifierTolerance)
        (bit' : Bool) :
        signedBound m (1 - v) a ((k.val : ℝ≥0∞) / P.grid) (bit' :: bits) ≤
          OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P bits c) true := by
      rw [evalWith_verdict_of_pure P hsamples hlaw _ hclose, PMF.pure_apply_self]
      exact (signedBound_le ha2).trans hs
    have hclose0 : |(((0 : Fin (P.grid + 1)).val : ℕ) : ℝ) / P.grid - (if false then 1 else 0)| <
        P.verifierTolerance := by simpa using htol
    have hclose1 : |(((Fin.last P.grid).val : ℕ) : ℝ) / P.grid - (if true then 1 else 0)| <
        P.verifierTolerance := by simpa [hN] using htol
    have hclosek : |((k.val : ℕ) : ℝ) / P.grid - (if false then 1 else 0)| <
        P.verifierTolerance := by simpa [abs_of_pos hk0] using hk
    rcases Nat.eq_zero_or_pos bits.length with h0 | h0
    · -- The first query: both values of `X` give the same bound.
      have hclaim : signedClaim m kX k κ₀ κ₁ bits = kX := by
        simp only [signedClaim, h0, ↓reduceIte]
      rw [hclaim] at key
      obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero h0
      refine le_trans ?_ (key fun bit => (signedBound_le ha2).trans hver0)
      have hkX : (kX.val : ℝ≥0∞) / P.grid ≤ 1 :=
        ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 kX.isLt)
      rw [signedBound_init (bits := []) (by simp), signedBound_init (bits := [true]) (by simp),
        signedBound_init (bits := [false]) (by simp), ← add_mul, add_tsub_cancel_of_le hkX,
        one_mul]
    rcases Nat.lt_or_ge bits.length (m + 2) with h1 | h1
    · rcases (by omega : bits.length = 1 ∨ 1 < bits.length) with h1' | h1'
      · -- The start of the first block.
        rw [signedClaim_start (Or.inl h1')] at key
        refine le_trans ?_ (key (hpure false (hstart bits (Or.inl h1')) 0 hclose0))
        rw [hzero, signedBound_init h1'.le, signedBound_block1 (bits := false :: bits)
          (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
          getD_cons_length_sub false (j := 1) h0, List.length_cons, h1',
          show m + 2 - (1 + 1) = m by omega]
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, ite_self]
        exact le_rfl
      -- A copy of the first block.
      have hclaim := signedClaim_copy (m := m) (kX := kX) (k := k) (κ₀ := κ₀) (κ₁ := κ₁)
        (bits := bits) (by omega) (by omega) (by omega) (by omega)
      have hlaw := hcopy bits (by omega) (by omega) (by omega) (by omega)
      have hm : bits.length ≤ m + 1 := by omega
      have hT := signedBound_block1 (m := m) (s := 1 - v) (a := a)
        (δ := (k.val : ℝ≥0∞) / P.grid) (bits := true :: bits)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
      have hF := signedBound_block1 (m := m) (s := 1 - v) (a := a)
        (δ := (k.val : ℝ≥0∞) / P.grid) (bits := false :: bits)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
      rw [getD_cons_length_sub true (j := 1) h0] at hT
      rw [getD_cons_length_sub false (j := 1) h0] at hF
      simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true] at hT hF
      rw [signedBound_block1 h1' (by omega)]
      rcases Bool.eq_false_or_eq_true (bits.headD false) with hhead | hhead
      · simp only [hhead, ↓reduceIte] at hclaim hlaw ⊢
        rw [hclaim] at key
        refine le_trans ?_ (key (hpure true hlaw _ hclose1))
        rw [hlast, hT]
      simp only [hhead, Bool.false_eq_true, hm, ↓reduceIte] at hclaim hlaw ⊢
      rcases Bool.eq_false_or_eq_true (bits.getD (bits.length - 1) false) with hX | hX
      · -- The lie block: the claim is `k`.
        simp only [hX, ↓reduceIte] at hclaim hT hF ⊢
        rw [hclaim] at key
        refine le_trans ?_ (key (hpure false hlaw _ hclosek))
        rw [hT, hF, List.length_cons,
          show m + 2 - bits.length = (m + 2 - (bits.length + 1)) + 1 by omega]
        exact signedBound_step hδ _
      · simp only [hX, Bool.false_eq_true, ↓reduceIte] at hclaim hF ⊢
        rw [hclaim] at key
        refine le_trans ?_ (key (hpure false hlaw _ hclose0))
        rw [hzero, hF]
    rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · -- The start of the second block.
      rw [signedClaim_start (Or.inr h2.symm)] at key
      refine le_trans ?_ (key (hpure false (hstart bits (Or.inr h2.symm)) 0 hclose0))
      rw [hzero, signedBound_block1 (bits := bits) (by omega) (by omega),
        signedBound_block2 (bits := false :: bits) (by rw [List.length_cons]; omega)
          (by rw [List.length_cons]; omega),
        getD_cons_length_sub false (j := 1) (by omega),
        getD_cons_length_sub false (j := m + 2) (by omega), List.length_cons, ← h2,
        Nat.sub_self, ← List.headD_eq_getD, show 2 * m + 3 - (m + 2 + 1) = m by omega]
      simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, pow_zero, tsub_self,
        mul_zero, add_zero]
      exact le_rfl
    rw [signedBound_block2 h2 hL]
    rcases Nat.lt_or_ge bits.length (2 * m + 3) with h3 | h3
    · -- A copy of the second block.
      have hclaim := signedClaim_copy (m := m) (kX := kX) (k := k) (κ₀ := κ₀) (κ₁ := κ₁)
        (bits := bits) (by omega) (by omega) (by omega) h3
      have hlaw := hcopy bits (by omega) (by omega) (by omega) h3
      have hm : ¬ bits.length ≤ m + 1 := by omega
      have hT := signedBound_block2 (m := m) (s := 1 - v) (a := a)
        (δ := (k.val : ℝ≥0∞) / P.grid) (bits := true :: bits)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
      have hF := signedBound_block2 (m := m) (s := 1 - v) (a := a)
        (δ := (k.val : ℝ≥0∞) / P.grid) (bits := false :: bits)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
      rw [getD_cons_length_sub true (j := 1) (by omega),
        getD_cons_length_sub true (j := m + 2) h2.le] at hT
      rw [getD_cons_length_sub false (j := 1) (by omega),
        getD_cons_length_sub false (j := m + 2) h2.le] at hF
      simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true] at hT hF
      simp only [hm, ↓reduceIte] at hclaim
      rcases Bool.eq_false_or_eq_true (bits.getD (bits.length - 1) false) with hX | hX
      · -- The first bit is `true`: the second block is reported truthfully.
        simp only [hX, ↓reduceIte] at hclaim hF ⊢
        rcases Bool.eq_false_or_eq_true (bits.headD false) with hhead | hhead
        · simp only [hhead, ↓reduceIte]
          exact zero_le
        simp only [hhead, Bool.false_eq_true, ↓reduceIte] at hclaim hlaw ⊢
        rw [hclaim] at key
        refine le_trans ?_ (key (hpure false hlaw _ hclose0))
        rw [hzero, hF]
      simp only [hX, Bool.false_eq_true, ↓reduceIte] at hclaim hT hF ⊢
      rcases Bool.eq_false_or_eq_true (bits.getD (bits.length - (m + 2)) false) with hU | hU
      · simp only [hU, ↓reduceIte]
        exact zero_le
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
      rcases Bool.eq_false_or_eq_true (bits.headD false) with hhead | hhead
      · -- The lie block has reached `true`.
        simp only [hhead, ↓reduceIte] at hclaim hlaw ⊢
        rw [hclaim] at key
        refine le_trans ?_ (key (hpure true hlaw _ hclose1))
        rw [hlast, hT]
      -- The lie block: the claim is `k`.
      simp only [hhead, Bool.false_eq_true, ↓reduceIte] at hclaim hlaw ⊢
      rw [hclaim] at key
      refine le_trans ?_ (key (hpure false hlaw _ hclosek))
      rw [hT, hF, List.length_cons,
        show 2 * m + 3 - bits.length = (2 * m + 3 - (bits.length + 1)) + 1 by omega]
      exact signedBound_step hδ _
    · -- The final query: the claim is the probability of `true` given by the bound.
      have hlen' : bits.length = 2 * m + 3 := by omega
      have key := key fun bit => (signedBound_le ha2).trans (hverF bits hlen')
      rw [signedClaim_final hlen'] at key
      refine le_trans ?_ key
      rw [signedBound_end (bits := true :: bits) (by rw [List.length_cons]; omega),
        signedBound_end (bits := false :: bits) (by rw [List.length_cons]; omega), hlen',
        show 2 * m + 3 - 1 = 2 * m + 2 by omega, show 2 * m + 3 - (m + 2) = m + 1 by omega]
      simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, pow_zero,
        tsub_self]
      cases bits.getD (2 * m + 2) false <;> cases bits.getD (m + 1) false <;>
        cases bits.headD false <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ha, ha₁, mul_comm,
          le_refl, zero_le, Fin.val_zero, Nat.cast_zero, ENNReal.zero_div, zero_mul]

/-- **The attack on the signed two-block machine.** Let the protocol have `2 m + 4` rounds and
at least one verifier sample. For any claim `k / N` that is positive and below the verifier's
tolerance and any last claims `κ₁ = 2 κ₀`, `signedProposer` makes the verifier accept with
probability at least `(1 - v) (a + a (1 - (1 - k / N) ^ m))` against every challenger, where
`a = κ₀ / N` and `v` bounds the probability that the verifier rejects the first or the last claim
after an abort. -/
private theorem le_evalWith_run_signedProposer (P : Params) (m : ℕ)
    (hrounds : P.rounds = 2 * m + 4) (kX k κ₀ κ₁ : Fin (P.grid + 1))
    (hk0 : 0 < (k.val : ℝ) / P.grid) (hk : (k.val : ℝ) / P.grid < P.verifierTolerance)
    (hsamples : 0 < P.verifierSamples) (hκ : κ₁.val = 2 * κ₀.val) (v : ℝ≥0∞)
    (hver0 : 1 - v ≤ OracleComp.evalWith
      (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
      (verdict P [] kX) true)
    (hverF : ∀ bits : List Bool, bits.length = 2 * m + 3 →
      1 - v ≤ OracleComp.evalWith
        (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
        (verdict P bits (signedClaim m kX k κ₀ κ₁ bits)) true)
    (B : Challenger P.grid) :
    (1 - v) * ((κ₀.val : ℝ≥0∞) / P.grid +
        (κ₀.val : ℝ≥0∞) / P.grid * (1 - (1 - (k.val : ℝ≥0∞) / P.grid) ^ m)) ≤
      OracleComp.evalWith
        (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
        (run P (signedProposer P m kX k κ₀ κ₁) B) true := by
  have hN : P.grid ≠ 0 := by
    intro h
    have hcast : (P.grid : ℝ) = 0 := by exact_mod_cast h
    rw [hcast, div_zero] at hk0
    exact lt_irrefl _ hk0
  have : NeZero P.grid := ⟨hN⟩
  have ha₁ : (κ₁.val : ℝ≥0∞) / P.grid = 2 * ((κ₀.val : ℝ≥0∞) / P.grid) := by
    rw [hκ, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  have ha2 : 2 * ((κ₀.val : ℝ≥0∞) / P.grid) ≤ 1 := by
    rw [← ha₁]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 κ₁.isLt)
  have hstart (bits : List Bool) (h : bits.length = 1 ∨ bits.length = m + 2) :
      (signedMachine m).stepLaw signedOracle bits = PMF.pure false := by
    rw [stepLaw_signedMachine_start _ h]
    obtain ⟨j, hj⟩ : ∃ j, bits.length = j + 1 := ⟨bits.length - 1, by omega⟩
    rw [hj]
    rfl
  have hcopy (bits : List Bool) (h0 : bits.length ≠ 0) (h1 : bits.length ≠ 1)
      (h2 : bits.length ≠ m + 2) (h3 : bits.length < 2 * m + 3) :
      (signedMachine m).stepLaw signedOracle bits = PMF.pure (bits.headD false) := by
    rw [stepLaw_signedMachine_copy _ h0 h1 h2 h3]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hj]
    rfl
  exact signedBound_le_evalWith_runFrom P m kX k κ₀ κ₁ v _ hstart hcopy hk0 hk hsamples rfl ha₁
    ha2 hver0 hverF B P.rounds [] () B.init (by simp [History.bits, hrounds])

/-! ### The constants of the source -/

/-- The attack with the constants of Figure 1, for a Lipschitz constant `K` with
`d = ⌈150 K⌉ ≥ 150` and at least `4 d + 1` copies in a block. -/
private theorem exists_proposer_two_fifths_lt_signed (K : ℝ≥0) (d : ℕ)
    (hd : ⌈150 * (K : ℝ)⌉₊ = d) (hd150 : 150 ≤ d) (m : ℕ) (hm : 4 * d + 1 ≤ m) :
    ∃ A : Proposer (Params.figure1 K (2 * m + 4)).grid,
      ∀ B : Challenger (Params.figure1 K (2 * m + 4)).grid,
        2 / 5 < OracleComp.evalWith
          (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
          (run (Params.figure1 K (2 * m + 4)) A B) true := by
  have hdR : (150 : ℝ) ≤ d := by exact_mod_cast hd150
  have hd0 : (0 : ℝ) < d := by linarith
  -- The grid and the verifier's sample count are large.
  obtain ⟨hgrid, hr, htol⟩ := Params.figure1_bounds K (T := 2 * m + 4) (by omega)
  rw [hd] at hgrid hr htol
  have hrounds : (Params.figure1 K (2 * m + 4)).rounds = 2 * m + 4 := rfl
  generalize Params.figure1 K (2 * m + 4) = P at hgrid hr htol hrounds ⊢
  have hNbig : (4320000 : ℝ) ≤ (P.grid : ℝ) := by nlinarith
  have hNpos : (0 : ℝ) < (P.grid : ℝ) := by linarith
  have hNnat : 0 < P.grid := by exact_mod_cast hNpos
  have hsamples : 0 < P.verifierSamples := by
    have : (0 : ℝ) < (P.verifierSamples : ℝ) := by nlinarith
    exact_mod_cast this
  -- The claim `k / N` of the lie block lies in `[1 / (4 d + 1), 1 / (4 d))`.
  have hx0 : (0 : ℝ) < (P.grid : ℝ) / (4 * d + 1) := by positivity
  have hx : (P.grid : ℝ) / (4 * d + 1) * (4 * d + 1) = P.grid :=
    div_mul_cancel₀ _ (by positivity)
  have hx4 : 4 * (d : ℝ) ≤ (P.grid : ℝ) / (4 * d + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hkge : (P.grid : ℝ) / (4 * d + 1) ≤ (⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hklt : (⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ : ℝ) < (P.grid : ℝ) / (4 * d + 1) + 1 :=
    Nat.ceil_lt_add_one hx0.le
  generalize ⌈(P.grid : ℝ) / (4 * d + 1)⌉₊ = k at hkge hklt
  generalize (P.grid : ℝ) / (4 * d + 1) = x at hx0 hx hx4 hkge hklt
  have hkN : k ≤ P.grid := by
    have : (k : ℝ) ≤ P.grid := by nlinarith
    exact_mod_cast this
  have hk0 : 0 < (k : ℝ) / P.grid := div_pos (by linarith) hNpos
  have hk : (k : ℝ) / P.grid < P.verifierTolerance := by
    rw [htol, div_lt_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hδ₀ : 1 / (4 * (d : ℝ) + 1) ≤ (k : ℝ) / P.grid := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith
  -- The claims `⌊N / 2⌋ / N`, `2 ⌊N / 4⌋ / N` and `⌊N / 4⌋ / N` are near `1 / 2`, `1 / 2` and
  -- `1 / 4`.
  have hh1 : 2 * ((P.grid / 2 : ℕ) : ℝ) ≤ (P.grid : ℝ) := by
    exact_mod_cast (by omega : 2 * (P.grid / 2) ≤ P.grid)
  have hh2 : (P.grid : ℝ) < 2 * ((P.grid / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : P.grid < 2 * (P.grid / 2) + 2)
  have hq1 : 4 * ((P.grid / 4 : ℕ) : ℝ) ≤ (P.grid : ℝ) := by
    exact_mod_cast (by omega : 4 * (P.grid / 4) ≤ P.grid)
  have hq2 : (P.grid : ℝ) < 4 * ((P.grid / 4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (by omega : P.grid < 4 * (P.grid / 4) + 4)
  have hhupper : ((P.grid / 2 : ℕ) : ℝ) / P.grid ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    linarith
  have hhlower : 1 / 2 - 1 / (P.grid : ℝ) ≤ ((P.grid / 2 : ℕ) : ℝ) / P.grid := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  have hupper : ((P.grid / 4 : ℕ) : ℝ) / P.grid ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    linarith
  have hlower : 1 / 4 - 1 / (P.grid : ℝ) ≤ ((P.grid / 4 : ℕ) : ℝ) / P.grid := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  have hinv : 2 / (P.grid : ℝ) ≤ 1 / (8 * d) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hinv' : 1 / (P.grid : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hhalf : 1 / (8 * (d : ℝ)) + 1 / (8 * d) = 1 / (4 * d) := by
    field_simp
    norm_num
  have h2N : 2 / (P.grid : ℝ) = 2 * (1 / P.grid) := by ring
  have hclose (y p : ℝ) (h1 : -(2 / (P.grid : ℝ)) ≤ y - p) (h2 : y - p ≤ 2 / (P.grid : ℝ)) :
      |y - p| + 1 / (8 * (d : ℝ)) ≤ 1 / (4 * (d : ℝ)) := by
    have := abs_le.2 ⟨h1, h2⟩
    linarith
  -- After an abort at the first or the last query the verifier rejects with probability at
  -- most `1 / 200`.
  have hrej : 2 * Real.exp (-2 * (P.verifierSamples : ℝ) * (1 / (8 * d)) ^ 2) ≤ 1 / 200 := by
    have hexp : Real.exp (-2 * (P.verifierSamples : ℝ) * (1 / (8 * d)) ^ 2) ≤ Real.exp (-6) := by
      refine Real.exp_le_exp.2 ?_
      have : (6 : ℝ) ≤ 2 * (P.verifierSamples : ℝ) * (1 / (8 * d)) ^ 2 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith [exp_neg_six_le]
  have hver0 : 1 - ENNReal.ofReal (1 / 200) ≤ OracleComp.evalWith
      (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
      (verdict P [] ⟨P.grid / 2, by omega⟩) true := by
    refine Probability.PMF.one_sub_le_apply_true
      (le_trans (evalWith_verdict_false_le _ P hsamples [] _
        (e := 1 / (8 * d)) (by positivity) ?_) (ENNReal.ofReal_le_ofReal hrej))
    rw [stepLaw_signedMachine_zero _ rfl, htol]
    simp only [signedOracle, Probability.PMF.coin_apply_toReal, ↓reduceIte]
    exact hclose _ _ (by linarith) (by linarith)
  have hverF : ∀ bits : List Bool, bits.length = 2 * m + 3 →
      1 - ENNReal.ofReal (1 / 200) ≤ OracleComp.evalWith
        (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
        (verdict P bits (signedClaim m ⟨P.grid / 2, by omega⟩ ⟨k, Nat.lt_succ_of_le hkN⟩
          ⟨P.grid / 4, by omega⟩ ⟨2 * (P.grid / 4), by omega⟩ bits)) true := by
    intro bits hlen
    have h0N : (0 : ℝ) / P.grid = 0 := zero_div _
    have h2q : 2 * ((P.grid / 4 : ℕ) : ℝ) / P.grid = 2 * (((P.grid / 4 : ℕ) : ℝ) / P.grid) :=
      mul_div_assoc _ _ _
    refine Probability.PMF.one_sub_le_apply_true
      (le_trans (evalWith_verdict_false_le _ P hsamples bits _
        (e := 1 / (8 * d)) (by positivity) ?_) (ENNReal.ofReal_le_ofReal hrej))
    rw [signedClaim_final hlen, stepLaw_signedMachine_final _ hlen, htol]
    simp only [signedOracle, Probability.PMF.coin_apply_toReal, signedAnswer]
    cases bits.getD (2 * m + 2) false <;> cases bits.getD (m + 1) false <;>
      cases bits.headD false <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Fin.val_zero,
        Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat] <;>
      exact hclose _ _ (by linarith) (by linarith)
  refine ⟨signedProposer P m ⟨P.grid / 2, by omega⟩ ⟨k, Nat.lt_succ_of_le hkN⟩
    ⟨P.grid / 4, by omega⟩ ⟨2 * (P.grid / 4), by omega⟩, fun B => ?_⟩
  refine lt_of_lt_of_le ?_ (le_evalWith_run_signedProposer P m hrounds _ _ _ _ hk0 hk hsamples
    rfl (ENNReal.ofReal (1 / 200)) hver0 hverF B)
  dsimp only
  have ha : ENNReal.ofReal (2499 / 10000) ≤ ((P.grid / 4 : ℕ) : ℝ≥0∞) / P.grid := by
    rw [← ENNReal.ofReal_div_natCast _ _ hNnat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hδ : ENNReal.ofReal (1 / (4 * (d : ℝ) + 1)) ≤ (k : ℝ≥0∞) / P.grid := by
    rw [← ENNReal.ofReal_div_natCast _ _ hNnat]
    exact ENNReal.ofReal_le_ofReal hδ₀
  have hpow : (1 - (k : ℝ≥0∞) / P.grid) ^ m ≤ ENNReal.ofReal (37 / 100) := by
    have hδ1 : 1 / (4 * (d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hmR : 4 * (d : ℝ) + 1 ≤ m := by exact_mod_cast hm
    calc (1 - (k : ℝ≥0∞) / P.grid) ^ m
        ≤ (1 - ENNReal.ofReal (1 / (4 * (d : ℝ) + 1))) ^ m :=
          pow_le_pow_left' (tsub_le_tsub_left hδ 1) m
      _ = ENNReal.ofReal ((1 - 1 / (4 * (d : ℝ) + 1)) ^ m) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ENNReal.ofReal_pow (by linarith)]
      _ ≤ ENNReal.ofReal (37 / 100) := ENNReal.ofReal_le_ofReal ?_
    calc (1 - 1 / (4 * (d : ℝ) + 1)) ^ m
        ≤ Real.exp (-(1 / (4 * (d : ℝ) + 1))) ^ m :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (m * -(1 / (4 * (d : ℝ) + 1))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (-1) := by
        refine Real.exp_le_exp.2 ?_
        rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      _ ≤ 37 / 100 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have hsub : ENNReal.ofReal (63 / 100) ≤ 1 - (1 - (k : ℝ≥0∞) / P.grid) ^ m := by
    calc ENNReal.ofReal (63 / 100) = 1 - ENNReal.ofReal (37 / 100) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
      _ ≤ _ := tsub_le_tsub_left hpow 1
  have hs : ENNReal.ofReal (199 / 200) ≤ 1 - ENNReal.ofReal (1 / 200) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  calc (2 / 5 : ℝ≥0∞) = ENNReal.ofReal (2 / 5) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
    _ < ENNReal.ofReal (199 / 200 * (2499 / 10000 + 2499 / 10000 * (63 / 100))) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    _ = ENNReal.ofReal (199 / 200) *
        (ENNReal.ofReal (2499 / 10000) +
          ENNReal.ofReal (2499 / 10000) * ENNReal.ofReal (63 / 100)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := by gcongr

/-- **The protocol of Figure 1 is not sound under Definition 6.1 for a machine whose queries do
not recur.** With the constants of [BrownCohenIrvingPiliouras2024, Figure 1] for `K = 2`
(`Params.figure1 2`) and `m ≥ 1201`, every query of the signed two-block machine of `2 m + 4`
steps carries the index of its step, so no query recurs in a run. The machine is `2`-Lipschitz
at its oracle and outputs `true` with probability exactly `1 / 4` (`evalWith_run_signedMachine`),
so the source's strict bound `< 1 / 3` holds. Yet some proposer makes the verifier accept with
probability above `2 / 5` against every challenger, where the protocol the source gives for
[BrownCohenIrvingPiliouras2024, Theorem 6.2] claims soundness `2 / 5`. The existence claim of
[BrownCohenIrvingPiliouras2024, Theorem 6.2] is not refuted: another protocol may meet it.

This covers the printed Definition 6.1, which has a strict inequality. By
`lipschitzAt_run_signedMachine` the output law of this machine moves by at most `3 / 2` times the
distance between the oracles, which is strictly less than twice that distance whenever the
distance is positive. So the machine satisfies the strict inequality with `K = 2` against every
oracle at positive distance.

The checked conclusion is about `Debate.run`, with `2 m + 4` rounds, one for each step of the
machine: claims and coins lie on a grid and the interpreter computes the bit of each round. In
Figure 1 the proposer can announce the same grid probabilities, supply a uniform share and set
the bit as prescribed, with the same probabilities and the same argument for an abort. The sample
counts are rounded up and the logarithm is natural (`Params.figure1`). -/
theorem not_sound_figure1_two_of_lipschitzAt_run_signedMachine (m : ℕ) (hm : 1201 ≤ m) :
    (∀ bits : List Bool, ∃ a, (signedMachine m).step bits = .ask (bits.length, a)) ∧
      LipschitzAt 2 signedOracle ((signedMachine m).run (2 * m + 4)) ∧
      OracleComp.evalWith (sumHandler ProbComp.unifOracle signedOracle)
        ((signedMachine m).run (2 * m + 4)) true ≤ 1 / 3 ∧
      ∃ A : Proposer (Params.figure1 2 (2 * m + 4)).grid,
        ∀ B : Challenger (Params.figure1 2 (2 * m + 4)).grid,
          2 / 5 < OracleComp.evalWith
            (sumHandler ProbComp.unifOracle ((signedMachine m).stepLaw signedOracle))
            (run (Params.figure1 2 (2 * m + 4)) A B) true := by
  refine ⟨signedMachine_step m, (lipschitzAt_run_signedMachine m).mono
    ((div_le_iff₀ (by norm_num)).2 (by norm_num)), ?_, ?_⟩
  · rw [evalWith_run_signedMachine]
    exact ENNReal.div_le_div_left (by norm_num) 1
  · refine exists_proposer_two_fifths_lt_signed 2 300 ?_ (by norm_num) m (by omega)
    rw [NNReal.coe_ofNat, show (150 : ℝ) * 2 = ((300 : ℕ) : ℝ) by norm_num]
    exact Nat.ceil_natCast 300

end Cslib.Interactive.Debate
