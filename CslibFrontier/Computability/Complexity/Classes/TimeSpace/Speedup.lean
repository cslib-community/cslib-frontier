/-
Copyright (c) 2026 Samuel Schlesinger, Vhalan Anandarajah, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vhalan Anandarajah, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import Mathlib.Data.Nat.Size
import CslibFrontier.Tactic.EncLen

/-!
# The time–space speedup for a machine on a virtual input

A machine running in time `T` and work space `S` is simulated in two-quantifier alternating time by
guessing configurations. The existential player writes `b = ⌊√T⌋ + 1` configurations of the
universal machine (`Turing.MultiTapeTM.Universal`), at distance `b` steps from one another. The
universal player picks one block, and the verifier recomputes that block of `b` steps and compares
the result with the next guessed configuration (`Cslib.Complexity.mem_SigmaTwoTIME_of_chain`).

This is the speedup lemma of [Kannan][Kannan1984], in the form of Arora and Barak ([AroraBarak09],
§5.4) and of
[Fortnow, Lipton, van Melkebeek and Viglas, Lemma 3.1][FortnowLiptonVanMelkebeekViglas2005].

The simulation reads the input through an oracle `look` (`Turing.MultiTapeTM.Universal.lookStep`),
not from the instance. The input of the simulated machine is then any word `ι a` that `look`
describes from a short parameter `P a`. The lower bound `NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})` needs
exactly this: it simulates a machine on an input padded to a polynomial length, without writing the
padding.

**The bound is weaker than the textbook one.** The verifier recomputes a block step by step, and
each step copies the whole configuration of `O(s + log n)` bits, so a block of `√T` steps costs
`√T · s` rather than `√T + s`. For a machine that reads its own instance,
`Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed` replaces the block check by the windowed
simulation and gets `√(t (n + s))` up to a logarithm, the textbook `√(t s)` for `n ≤ s ≤ t`.

## Main results

* `Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`: the speedup for a machine on an input
  described by an oracle, with an explicit cost bound.
* `Cslib.Complexity.mem_SigmaTwoTIME_succ_pow_of_virtualRun`: the same with polynomial bounds on
  the input length, the time, the space and the cost of a symbol.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### Honest runs of the simulation -/

section Honest

variable {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (M : MultiTapeTM k Bool State)

/-- An input symbol of a word of bits is encoded within two bits. -/
private lemma length_eSym_inputSymbol_le (y : List Bool) (q : ℕ) :
    (eSym (inputSymbol (y.map eBit) q)).length ≤ 2 := by
  unfold inputSymbol
  split_ifs
  · simp
  · rcases h : ((y.map eBit).drop (q - 1)).head? with _ | o
    · simp
    · obtain ⟨b, -, rfl⟩ : ∃ b ∈ y, eBit b = o := by
        have := List.mem_of_mem_head? h
        exact List.mem_map.mp (List.mem_of_mem_drop this)
      cases b <;> simp only [encSilentOption_some, List.length_cons, encUnary_apply,
        List.length_replicate] <;> decide

/-- **Honest configurations.** Along the simulation of the description of a machine within the
space `s`, the configuration is encoded within `O(s + log n)` bits, at most one symbol is
emitted while the machine computes a single bit, and the input head stays on the input. -/
lemma honest_bounds {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    (eCfg ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).1).length ≤
        (12 * descLen (desc eS eBit M) + 40) * (s + (encNat y.length).length + 2) ∧
      ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).2.length ≤ 1 ∧
      ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).1.inputPos ≤
        y.length + 1 := by
  set d := desc eS eBit M
  have hsim := simulate_desc eS eBit M y j
  have hout : ((stepOut d (y.map eBit))^[j] (init d, [])).2 =
      (M.runFrom (M.initCfg y) j).output.map eBit := congrArg Prod.fst hsim
  refine ⟨?_, ?_, ?_⟩
  · have hc := length_eCfg_le_space d (y.map eBit) j
    have hσ : simSpace d (y.map eBit) j ≤ s :=
      (simSpace_desc eS eBit M y j).trans_le (space_le_of_runsInSpace hM.2.2 j)
    have hE := length_encNat_add_le y.length 1
    have hk := tapes_le d
    simp only [List.length_map] at hc
    change (eCfg (run d (y.map eBit) j)).length ≤ _
    nlinarith
  · rw [hout, List.length_map]
    simpa using (hM.output_runFrom_prefix j).length_le
  · simpa using (inv_iterate d (y.map eBit) j).1.inputPos

/-- The time of a step without the input, in the length of the description, of the configuration
and of the position of the input head. -/
private lemma wTime_le (d : Desc) (c : SCfg) (o : Option ℕ) (ho : (eSym o).length ≤ 2)
    (hk : c.workTapes.length ≤ descLen d) :
    wTime ((d, c), o) ≤ (2 * descLen d + 1) * (descLen d + 1) *
      (4 * descLen d + 2 * (eCfg c).length + 12) + ((encNat c.inputPos).length + 1) ^ 2 := by
  have ht := table_le d
  have hl : (eWCtx ((d, c), o)).length + 1 ≤ 4 * descLen d + 2 * (eCfg c).length + 12 := by
    enc_len [eWCtx, descLen]
  unfold wTime
  simp only [WCtx.cfg, WCtx.desc]
  have h₁ : c.workTapes.length + d.table.length + 1 ≤ 2 * descLen d + 1 := by omega
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul h₁ (le_refl ((eDesc d).length + 1))) hl
  exact Nat.add_le_add_right h₂ _

/-- The constant of the cost of honest steps, for a description of length `D`. -/
private def honestK (D : ℕ) : ℕ :=
  (2 * D + 1) * (D + 1) * (4 * D + 12 + 4 * (12 * D + 40)) + 4 * (12 * D + 40) + 2 * D + 12

/-- **The cost of honest steps.** Along the run with a faithful oracle of the description of a
machine within the space `s`, every step with the oracle costs, and every configuration with its
output is encoded within, `honestK` times the space, the oracle cost `L`, the length of the
parameter and the square of the length of the input length. -/
private lemma honest_cost {π : Type} {encP : π ↪ List Bool} {look : π × ℕ → Option ℕ}
    {TL SL : π × ℕ → ℕ} {p : π} {y : List Bool} {b : Bool} {T s L : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s)
    (hlook : ∀ q ≤ y.length + 1, look (p, q) = inputSymbol (y.map eBit) q)
    (hL : ∀ q ≤ y.length + 1, TL (p, q) + SL (p, q) ≤ L) (j : ℕ) :
    lookStepTime (desc eS eBit M) look TL SL
        (p, (lookStep (desc eS eBit M) look p)^[j] (init (desc eS eBit M), [])) ≤
      honestK (descLen (desc eS eBit M)) *
        (s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2) ∧
    (encProd encP (encProd eCfg (encList encUnary))
        (p, (lookStep (desc eS eBit M) look p)^[j] (init (desc eS eBit M), []))).length ≤
      honestK (descLen (desc eS eBit M)) *
        (s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2) := by
  have hlook' : ∀ q ≤ (y.map eBit).length + 1, look (p, q) = inputSymbol (y.map eBit) q := by
    simpa only [List.length_map] using hlook
  rw [lookStep_iterate_eq_stepOut (desc eS eBit M) look (x := y.map eBit) hlook' j]
  obtain ⟨hc, hout, hpos⟩ := honest_bounds eS M hM j
  have hinv := inv_iterate (desc eS eBit M) (y.map eBit) j
  set d := desc eS eBit M
  set c := (stepOut d (y.map eBit))^[j] (init d, [])
  have htapes : c.1.workTapes.length ≤ descLen d := hinv.1.tapes
  have hsym : (eSym (look (p, c.1.inputPos))).length ≤ 2 := by
    rw [hlook _ hpos]; exact length_eSym_inputSymbol_le y _
  have hw := wTime_le d c.1 _ hsym htapes
  have hposE : (encNat c.1.inputPos).length ≤ (encNat y.length).length + 1 :=
    (length_encNat_mono hpos).trans
      (length_encNat_add_le y.length 1)
  have hL' := hL _ hpos
  have hlist : (encList encUnary c.2).length ≤ 2 * descLen d + 1 := by
    have h := length_encList_le encUnary c.2 (b := descLen d) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using hinv.2.2 o ho
    have : c.2.length * (2 * descLen d + 1) ≤ 1 * (2 * descLen d + 1) :=
      Nat.mul_le_mul_right _ hout
    omega
  have hsq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤
      4 * ((encNat y.length).length + 1) ^ 2 := by
    have h₁ : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ ((encNat y.length).length + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hE1 : (encNat y.length).length + 1 ≤ ((encNat y.length).length + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  obtain ⟨W, hW⟩ : ∃ W, W = s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hW]
  have hW1 : 1 ≤ W := by
    have := Nat.one_le_pow 2 ((encNat y.length).length + 1) (Nat.succ_pos _)
    omega
  have hsW : s + (encNat y.length).length + 2 ≤ 2 * W := by omega
  -- the inner factor of the step without the input
  have hinner : 4 * descLen d + 2 * (eCfg c.1).length + 12 ≤
      (4 * descLen d + 12 + 4 * (12 * descLen d + 40)) * W := by
    linarith [Nat.mul_le_mul_left (4 * descLen d + 12) hW1,
      Nat.mul_le_mul_left (12 * descLen d + 40) hsW]
  have hA := Nat.mul_le_mul_left ((2 * descLen d + 1) * (descLen d + 1)) hinner
  have hDW := Nat.mul_le_mul_left (2 * descLen d) hW1
  have h₀ : 0 ≤ (4 * (12 * descLen d + 40) + 2 * descLen d) * W := Nat.zero_le _
  have h₁ := Nat.mul_le_mul_left (12 * descLen d + 40) hsW
  unfold honestK
  simp only [lookStepTime, length_encProd]
  exact ⟨by linarith, by linarith⟩

end Honest

/-- The numeric core of the speedup: a block of `b + 1` steps of width `W + 1`, with
`b + 1 ≤ 2 (r + 1)` and `(r + 1) W ≤ C τ + C`, costs at most `4 K C (τ + 1)`. -/
private lemma speedup_arith {K b r W C τ : ℕ} (hb : b + 1 ≤ 2 * (r + 1)) (hW : 1 ≤ W)
    (hτ : (r + 1) * W ≤ C * τ + C) : K * ((b + 1) * (W + 1)) ≤ 4 * K * C * τ + 4 * K * C := by
  have h₁ : (b + 1) * (W + 1) ≤ (2 * (r + 1)) * (2 * W) := Nat.mul_le_mul hb (by omega)
  have h₂ : (2 * (r + 1)) * (2 * W) = 4 * ((r + 1) * W) := by ring
  calc K * ((b + 1) * (W + 1))
      ≤ K * (4 * (C * τ + C)) :=
        Nat.mul_le_mul_left K (h₁.trans (h₂ ▸ Nat.mul_le_mul_left 4 hτ))
    _ = 4 * K * C * τ + 4 * K * C := by ring

/-- The arithmetic of a checked block: with `X` the cost of a configuration (`X ≤ K W`), the
block of `b` steps with a counter of `z` bits (`(z + 1)² ≤ 4 W`) costs `O((b + 1) (W + 1))`. -/
private lemma block_arith {K W b z p X : ℕ} (hW : 1 ≤ W) (hp : p ≤ W) (hX : X ≤ K * W)
    (hz : (z + 1) ^ 2 ≤ 4 * W) :
    2 * p + 1 + (2 * X + 1 + (2 * z + 1)) + (b + 1) * (2 * (K * W) + (z + 1) ^ 2) +
        (2 * p + 1 + (2 * X + 1 + (2 * z + 1))) ≤
      (8 * K + 24) * ((b + 1) * (W + 1)) := by
  have _ := hW
  have hz1 : z + 1 ≤ (z + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h₃ : W + 1 ≤ (b + 1) * (W + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have h₄ := Nat.mul_le_mul_left K ((Nat.le_succ W).trans h₃)
  have h₅ : (b + 1) * (2 * (K * W) + (z + 1) ^ 2) ≤ (2 * K + 4) * ((b + 1) * (W + 1)) :=
    calc (b + 1) * (2 * (K * W) + (z + 1) ^ 2)
        ≤ (b + 1) * (2 * (K * W) + 4 * W) := by gcongr
      _ = (2 * K + 4) * ((b + 1) * W) := by ring
      _ ≤ (2 * K + 4) * ((b + 1) * (W + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ W))
  linarith

/-- The certificate: `b` configurations, each of cost `≤ K W`, and a counter of `z` bits. -/
private lemma cert_arith {K W b z X : ℕ} (hz : (z + 1) ^ 2 ≤ 4 * W)
    (hX : X ≤ b * (2 * (K * W) + 1)) :
    2 * z + 1 + X ≤ (8 * K + 24) * ((b + 1) * (W + 1)) := by
  have hz1 : z + 1 ≤ (z + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h₃ : W + 1 ≤ (b + 1) * (W + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have h₇ : b * W ≤ (b + 1) * (W + 1) := Nat.mul_le_mul (Nat.le_succ b) (Nat.le_succ W)
  have h₈ : b ≤ (b + 1) * (W + 1) :=
    (Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos W))
  nlinarith [Nat.mul_le_mul_left (2 * K) h₇]

/-- Blocks of `ofBits bw` steps compose. -/
private lemma iterate_lookRun {π : Type} (d : Desc) (look : π × ℕ → Option ℕ) (p : π)
    (bw : List Bool) (c : SCfg × List ℕ) (i : ℕ) :
    (fun s => lookRun d look (p, (s, bw)))^[i] c = (lookStep d look p)^[ofBits bw * i] c := by
  rw [Function.iterate_mul]
  rfl

/-- **The test of a chain's last state**: whether the output list of a state `(p, (c, o))` is
`[1]`, in linear time. -/
theorem computableInO_decide_one_eq_output {π X : Type} (eP : π ↪ List Bool)
    (eX : X ↪ List Bool) :
    ComputableInO (fun x : π × (X × List ℕ) => decide ([1] = x.2.2))
      (encProd eP (encProd eX (encList encUnary))) encBool
      (fun x => (encProd eP (encProd eX (encList encUnary)) x).length)
      (fun x => (encProd eP (encProd eX (encList encUnary)) x).length) := by
  have h := (ComputableInO.const (encIn := encProd eP (encProd eX (encList encUnary)))
    (encMid := encList encUnary) [1]).eq'
    (ComputableInO.snd eP (encProd eX (encList encUnary))).snd'
  have h1 : (encList encUnary [1]).length ≤ 4 := by decide
  have h2 (x : π × (X × List ℕ)) : (encList encUnary x.2.2).length ≤
      (encProd eP (encProd eX (encList encUnary)) x).length := by
    simp only [length_encProd]; omega
  refine h.mono 64 (fun x => ?_) (fun x => ?_)
  · nlinarith [h2 x]
  · have hx := h2 x
    enc_len at hx ⊢

variable {α : Type} {enc : α ↪ List Bool}

/-- **The speedup by a virtual run.** Let `M` compute the bit `g a` from the input `ι a` within
the time `T a` and the work space `S a`, and let the input be available through an oracle `look`
on a linear parameter `P a`, faithful on the positions the input head reaches and within the
cost `L a`. Then `{a | g a}` is in `Σ₂TIME(τ)` for every `τ` with
`(√T + 1) · (S + |P| + L + (log |ι a|)² + (log T)²) = O(τ)`: the existential player writes `√T`
configurations at distance `√T` steps, and the universal player checks one block of `√T` steps.
The logarithm is of the length `|ι a|` of the simulated input, not of the length `n = |enc a|` of
the instance; for a virtually padded input `|ι a|` is much larger than `n`. -/
theorem mem_SigmaTwoTIME_of_virtualRun {π : Type} [Inhabited π] {eP : π ↪ List Bool} {k : ℕ}
    {State : Type} [Finite State] {M : MultiTapeTM k Bool State} {ι : α → List Bool}
    {g : α → Bool} {T S : α → ℕ} (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [g a] (T a) (S a))
    {P : α → π} (hP : ComputableInO P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ}
    (hlook : ComputableInO look (encProd eP encNat) eSym TL SL)
    (hlookEq : ∀ a q, q ≤ (ι a).length + 1 → look (P a, q) = inputSymbol ((ι a).map eBit) q)
    {L : α → ℕ} (hL : ∀ a q, q ≤ (ι a).length + 1 → TL (P a, q) + SL (P a, q) ≤ L a)
    {τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ a, (Nat.sqrt (T a) + 1) * (S a + (eP (P a)).length + L a +
      ((ι a).length.size + 1) ^ 2 + ((T a).size + 1) ^ 2) ≤ C * τ (enc a).length + C) :
    {a | g a = true} ∈ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := desc eS eBit M
  let K := honestK (descLen d)
  -- the bounds of a block from a configuration
  let R : π × (SCfg × List ℕ) × List Bool → ℕ := fun q =>
    (Finset.range (ofBits q.2.2 + 1)).sup fun k =>
      lookStepTime d look TL SL (q.1, (lookStep d look q.1)^[k] q.2.1)
  let B : π × (SCfg × List ℕ) × List Bool → ℕ := fun q =>
    (Finset.range (ofBits q.2.2 + 1)).sup fun k =>
      (encProd eP (encProd eCfg (encList encUnary)) (q.1, (lookStep d look q.1)^[k] q.2.1)).length
  have hrun := lookRun_inO d look (R := R) (B := B) hlook
    (fun q k hk => Finset.le_sup (f := fun k =>
      lookStepTime d look TL SL (q.1, (lookStep d look q.1)^[k] q.2.1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (fun q k hk => Finset.le_sup (f := fun k =>
      (encProd eP (encProd eCfg (encList encUnary)) (q.1, (lookStep d look q.1)^[k] q.2.1)).length)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hnext := hrun.prod (ComputableInO.const (encMid := encBool) true)
  -- the test: the output is the bit `1`
  have hgoal := computableInO_decide_one_eq_output eP eCfg
  refine mem_SigmaTwoTIME_of_chain (eS := encProd eCfg (encList encUnary)) (t := τ)
    (s₀ := (init d, [])) (next := lookRun d look) hP hnext hgoal ?_ ?_
  · intro a bw m h
    rw [iterate_lookRun] at h
    have hfaith : ∀ q ≤ ((ι a).map eBit).length + 1,
        look (P a, q) = inputSymbol ((ι a).map eBit) q := by
      simpa only [List.length_map] using hlookEq a
    rw [lookStep_iterate_eq_stepOut d look hfaith] at h
    have hsim := congrArg Prod.fst (simulate_desc eS eBit M (ι a) (ofBits bw * m))
    simp only [simulate] at hsim
    rw [hsim] at h
    have h' : [1] = (M.runFrom (M.initCfg (ι a)) (ofBits bw * m)).output.map eBit :=
      of_decide_eq_true h
    obtain ⟨b, hb, h1⟩ := List.map_eq_singleton_iff.mp h'.symm
    have hpre := (hM a).output_runFrom_prefix (ofBits bw * m)
    rw [hb] at hpre
    have hbg : b = g a := by
      have := hpre.eq_of_length (by simp)
      simpa using this
    change g a = true
    rw [← hbg]
    cases b
    · exact absurd h1 (by decide)
    · rfl
  · refine ⟨4 * (8 * K + 24) * C + 1, fun a ha => ?_⟩
    have ha : g a = true := ha
    have hfaith : ∀ q ≤ ((ι a).map eBit).length + 1,
        look (P a, q) = inputSymbol ((ι a).map eBit) q := by
      simpa only [List.length_map] using hlookEq a
    obtain ⟨W, hW⟩ : ∃ W, W = S a + (eP (P a)).length + L a +
        ((encNat (ι a).length).length + 1) ^ 2 + ((T a).size + 1) ^ 2 := ⟨_, rfl⟩
    have hCW : (Nat.sqrt (T a) + 1) * W ≤ C * τ (enc a).length + C := by
      rw [hW, length_encNat_eq_size]; exact hC a
    have hW1 : 1 ≤ W := by
      have := Nat.one_le_pow 2 ((T a).size + 1) (Nat.succ_pos _); omega
    have hcost : ∀ j, lookStepTime d look TL SL
          (P a, (lookStep d look (P a))^[j] (init d, [])) ≤ K * W ∧
        (encProd eP (encProd eCfg (encList encUnary))
          (P a, (lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := by
      intro j
      obtain ⟨h₁, h₂⟩ := honest_cost eS M (encP := eP) (hM a) (hlookEq a) (hL a) j
      have h₃ : K * (S a + (eP (P a)).length + L a + ((encNat (ι a).length).length + 1) ^ 2) ≤
          K * W := Nat.mul_le_mul_left _ (by omega)
      exact ⟨h₁.trans h₃, h₂.trans h₃⟩
    have hcfg : ∀ j, (encProd eCfg (encList encUnary)
        ((lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := fun j => by
      have := (hcost j).2
      rw [length_encProd] at this
      dsimp only at this
      omega
    set b := Nat.sqrt (T a) + 1 with hb
    have hob : ofBits b.bits = b := Nat.foldr_bit_bits b
    have hiter : ∀ i, (fun s => lookRun d look (P a, (s, b.bits)))^[i] (init d, []) =
        (lookStep d look (P a))^[b * i] (init d, []) := fun i => by
      rw [iterate_lookRun, hob]
    -- the final arithmetic
    have hfin : ∀ X, X ≤ (8 * K + 24) * ((b + 1) * (W + 1)) →
        X ≤ (4 * (8 * K + 24) * C + 1) * τ (enc a).length + (4 * (8 * K + 24) * C + 1) := by
      intro X hX
      have := speedup_arith (K := 8 * K + 24) (b := b) (r := Nat.sqrt (T a)) (by omega) hW1 hCW
      nlinarith
    have hKW : K * W ≤ (8 * K + 24) * ((b + 1) * (W + 1)) := by
      have h₁ : W ≤ (b + 1) * (W + 1) :=
        (Nat.le_succ W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      exact Nat.mul_le_mul (by omega) h₁
    -- the length of the counter
    have hz : (b.bits.length + 1) ^ 2 ≤ 4 * W := by
      have hbT : b ≤ T a + 1 := by have := Nat.sqrt_le_self (T a); omega
      have h₂ : (encNat b).length ≤ (encNat (T a)).length + 1 :=
        (length_encNat_mono hbT).trans
          (length_encNat_add_le (T a) 1)
      rw [length_encNat_eq_size (T a)] at h₂
      have h₅ : b.bits.length = (encNat b).length := rfl
      have h₃ : (b.bits.length + 1) ^ 2 ≤ ((T a).size + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h₄ : ((T a).size + 2) ^ 2 ≤ 4 * ((T a).size + 1) ^ 2 := by nlinarith
      omega
    refine ⟨b.bits, b, ?_, fun i hi => ?_, ?_, ?_⟩
    · -- the run accepts
      have hJ : T a ≤ b * b := (Nat.lt_succ_sqrt (T a)).le
      change decide ([1] = _) = true
      rw [hiter, lookStep_iterate_eq_stepOut d look hfaith]
      have hsim := congrArg Prod.fst (simulate_desc eS eBit M (ι a) (b * b))
      simp only [simulate] at hsim
      rw [hsim, ((hM a).runFrom_of_le hJ).2, ha]
      rfl
    · -- a checked block
      apply hfin
      rw [hiter]
      dsimp only
      rw [hob]
      set c := (lookStep d look (P a))^[b * i] (init d, [])
      have hR : R (P a, (c, b.bits)) ≤ K * W := Finset.sup_le fun k _ => by
        change lookStepTime d look TL SL (P a, (lookStep d look (P a))^[k] c) ≤ K * W
        rw [← Function.iterate_add_apply]; exact (hcost _).1
      have hB : B (P a, (c, b.bits)) ≤ K * W := Finset.sup_le fun k _ => by
        change (encProd eP (encProd eCfg (encList encUnary))
          (P a, (lookStep d look (P a))^[k] c)).length ≤ K * W
        rw [← Function.iterate_add_apply]; exact (hcost _).2
      have hX : (encProd eCfg (encList encUnary) c).length ≤ K * W := hcfg (b * i)
      have hblk := block_arith (K := K) (b := b) (p := (eP (P a)).length) hW1 (by omega) hX hz
      have hmul : (b + 1) * (R (P a, (c, b.bits)) + B (P a, (c, b.bits)) +
          (b.bits.length + 1) ^ 2) ≤ (b + 1) * (2 * (K * W) + (b.bits.length + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (by omega)
      enc_len at hblk ⊢
    · -- the final test
      apply hfin
      refine le_trans ?_ hKW
      change (encProd eP (encProd eCfg (encList encUnary)) (P a, _)).length ≤ K * W
      rw [hiter]
      exact (hcost _).2
    · -- the certificate
      apply hfin
      rw [length_encProd, encBits_apply]
      have hl := length_encList_le (encProd eCfg (encList encUnary))
        ((List.range b).map fun i => (fun s => lookRun d look (P a, (s, b.bits)))^[i + 1]
          (init d, [])) (b := K * W) fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        rw [hiter]
        exact hcfg _
      rw [List.length_map, List.length_range] at hl
      exact cert_arith hz hl

/-! ### Polynomial bounds -/

/-- `(size n + 1)² ≤ 8 * (n + 1)`. -/
theorem size_succ_sq_le_linear (n : ℕ) : (n.size + 1) ^ 2 ≤ 8 * (n + 1) := by
  have h1 : (n.size + 1) ^ 2 ≤ 4 * 2 ^ n.size := by
    induction n.size with
    | zero => decide
    | succ k ih =>
      rcases k with _ | k
      · decide
      · have := Nat.lt_two_pow_self (n := k + 1)
        have : (k + 1 + 1 + 1) ^ 2 = (k + 1 + 1) ^ 2 + 2 * k + 5 := by ring
        rw [pow_succ 2 (k + 1)]; omega
  have h2 : 2 ^ n.size ≤ 2 * (n + 1) := by
    simpa only [length_encNat_eq_size] using two_pow_length_encNat_le n
  omega

/-- Squaring `a ≤ D * (size n + 1)` yields `a² ≤ 8 * D² * (n + 1)`. -/
theorem sq_le_eight_mul_of_le_mul_size_succ {a D n : ℕ}
    (h : a ≤ D * (n.size + 1)) : a ^ 2 ≤ 8 * D ^ 2 * (n + 1) := by
  calc a ^ 2 ≤ (D * (n.size + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = D ^ 2 * (n.size + 1) ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * (8 * (n + 1)) := Nat.mul_le_mul_left _ (size_succ_sq_le_linear n)
    _ = 8 * D ^ 2 * (n + 1) := by ring

/-- Binary length of `A * (n + 1) ^ d + A` is linear in `n.size + 1`. -/
theorem size_mul_pow_add_le (A d n : ℕ) :
    (A * (n + 1) ^ d + A).size + 1 ≤ (2 * A + d + 2) * (n.size + 1) := by
  have h1 : (n + 1).size ≤ n.size + 1 :=
    Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self n; omega)
  have h2 : ((n + 1) ^ d).size ≤ d * (n + 1).size + 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (Nat.size_le.mpr (by
        rw [pow_mul']; exact Nat.pow_lt_pow_left (Nat.lt_size_self _) hd.ne')).trans
        (Nat.le_succ _)
  have h3 : (A * (n + 1) ^ d + A).size ≤ ((n + 1) ^ d).size + A + A := by
    have ha : A * (n + 1) ^ d + 1 ≤ 2 ^ ((n + 1) ^ d).size * 2 ^ A := by
      rw [mul_comm (2 ^ _)]
      exact Nat.mul_lt_mul'' Nat.lt_two_pow_self (Nat.lt_size_self _)
    have hb := Nat.mul_le_mul ha (show A + 1 ≤ 2 ^ A from Nat.lt_two_pow_self)
    have hc : (A * (n + 1) ^ d + 1) * (A + 1) =
        A * (n + 1) ^ d * A + A * (n + 1) ^ d + A + 1 := by ring
    rw [Nat.size_le, pow_add, pow_add]; omega
  have hd1 := Nat.mul_le_mul_left d h1
  have hA1 := Nat.le_mul_of_pos_right (2 * A + 2) (by omega : 0 < n.size + 1)
  have hr : (2 * A + d + 2) * (n.size + 1) = d * (n.size + 1) + (2 * A + 2) * (n.size + 1) := by
    ring
  omega

/-- **The speedup by a virtual run, with polynomial bounds.** Let `M` compute the bit `g x` from an
input `ι x` of length `O(n ^ a)`, where `n` is the length of `x`, within time `O(n ^ (2 u))` and
work space `O(n ^ v)`, and let a symbol of `ι x` be computable from `x` and its position within time
and space `O(n ^ D)`. Then `{x | g x}` is in `Σ₂TIME(n ^ (u + v + D))`: the square root of the
time, times the space and the cost of a symbol. -/
theorem mem_SigmaTwoTIME_succ_pow_of_virtualRun {k : ℕ} {State : Type} [Finite State]
    {M : MultiTapeTM k Bool State} {ι : List Bool → List Bool} {g : List Bool → Bool}
    {T S : List Bool → ℕ} (hM : ∀ x, M.ComputesInTimeAndSpace (ι x) [g x] (T x) (S x))
    {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ}
    (hlook : ComputableInO look (encProd encBits encNat) eSym TL SL)
    (hlookEq : ∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j)
    {G N Kt Ks a u v D : ℕ} (hD : 0 < D)
    (hL : ∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ D)
    (hN : ∀ x, (ι x).length ≤ N * (x.length + 1) ^ a)
    (hT : ∀ x, T x ≤ Kt * (x.length + 1) ^ (2 * u))
    (hS : ∀ x, S x ≤ Ks * (x.length + 1) ^ v) :
    {x | g x = true} ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ (u + v + D)) := by
  have hsq (K b n m : ℕ) (hm : m ≤ K * (n + 1) ^ b) :
      (m.size + 1) ^ 2 ≤ 8 * (2 * K + b + 2) ^ 2 * (n + 1) :=
    sq_le_eight_mul_of_le_mul_size_succ <|
      (Nat.add_le_add_right (Nat.size_le_size (hm.trans (Nat.le_add_right _ _))) 1).trans
        (size_mul_pow_add_le K b n)
  let DN := 8 * (2 * N + a + 2) ^ 2
  let DT := 8 * (2 * Kt + 2 * u + 2) ^ 2
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (T := T) (S := S)
    hM (ComputableInO.of_eq (f := id) (encMid := encBits) fun _ => rfl)
    hlook hlookEq (L := fun x => G * (x.length + 1) ^ D) hL ?_
  let K := Ks + 1 + G + DN + DT
  refine ⟨(Kt + 1) * K, fun x => ?_⟩
  let n := x.length + 1
  let U := n ^ u
  let W := n ^ (v + D)
  have hflat : 1 ≤ U := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
  have hroot : (T x).sqrt + 1 ≤ (Kt + 1) * U := by
    have ht' : T x ≤ (Kt * U) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm u 2]
      exact (hT x).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero Kt))
    have hsqrt := Nat.sqrt_le_sqrt ht'
    rw [Nat.sqrt_eq'] at hsqrt
    nlinarith
  have hW (d : ℕ) (hd : d ≤ v + D) : n ^ d ≤ W := Nat.pow_le_pow_right (Nat.succ_pos x.length) hd
  have hw1 : n ≤ W := (pow_one n).symm ▸ hW 1 (by omega)
  have hspace := (hS x).trans (Nat.mul_le_mul_left Ks (hW v (by omega)))
  have hlen := (hsq N a x.length (ι x).length (hN x)).trans (Nat.mul_le_mul_left DN hw1)
  have htlen := (hsq Kt (2 * u) x.length (T x) (hT x)).trans (Nat.mul_le_mul_left DT hw1)
  have hlook' := Nat.mul_le_mul_left G (hW D (by omega))
  have hsum : S x + x.length + G * n ^ D + ((ι x).length.size + 1) ^ 2 +
      ((T x).size + 1) ^ 2 ≤ K * W := by
    dsimp [K]
    nlinarith [show x.length ≤ W from (Nat.le_succ x.length).trans hw1]
  simp only [encBits_apply]
  calc
    _ ≤ ((Kt + 1) * U) * (K * W) := Nat.mul_le_mul hroot hsum
    _ = ((Kt + 1) * K) * n ^ (u + v + D) := by
      dsimp [U, W]
      rw [Nat.add_assoc, pow_add]
      ring
    _ ≤ _ := Nat.le_add_right _ _

end Cslib.Complexity
