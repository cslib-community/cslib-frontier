/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AmpMP
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.Internal.OracleSim
import CslibFrontier.Computability.Complexity.Classes.ParityP.Lowness
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The polynomial hierarchy lies in AmpMP

Proposition 4.7 of [Green et al.][GreenKoblerReganSchwentickToran1995] derives this inclusion in
its proof of lowness. Here the inclusion is proved directly, without establishing lowness for
AmpMP or MP. Start with Toda's bounded-error parity predicate, amplify its accuracy uniformly
in the unary parameter, and use Toda's counting test to count its accepting draws modulo a
power of two. As in the BPP half of Proposition 4.2, adding a small power of two puts the
count at or above the carry boundary exactly on yes inputs. The error bound `2 ^ (-(m + 2))` leaves
room below the low zero block even when the error bound is attained on a no input.

## Main results

* `Cslib.Complexity.PH_subset_AmpMP`: containment for every input encoding.

## References

* [F. Green, J. Köbler, K. W. Regan, T. Schwentick, J. Torán,
  *The Power of the Middle Bit of a #P Function*][GreenKoblerReganSchwentickToran1995],
  author-hosted manuscript, §4, Proposition 4.2, p. 10, and Proposition 4.7, pp. 13–14.
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

private def halfTrials (m : ℕ) : ℕ := 6 * (m + 2)

private def drawWidth (enc : α ↪ List Bool) (p : Polynomial ℕ) (a : α × ℕ) : ℕ :=
  2 * halfTrials a.2 * (p.eval (enc a.1).length + 1)

private def trialInput (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (z : ((α × ℕ) × List Bool) × ℕ) : α × List Bool :=
  let ((x, _), w) := z.1
  let n := p.eval (enc x).length
  (x, (BitString.listRow (n + 1) z.2 w).take n)

open Classical in
private noncomputable def amplified (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (B : Set (α × List Bool)) : (α × ℕ) × List Bool → Bool :=
  fun z => decide (halfTrials z.1.2 <
    (List.range (2 * halfTrials z.1.2)).countP fun i => decide (trialInput enc p (z, i) ∈ B))

private theorem mem_ParityP_amplified {p : Polynomial ℕ} {B : Set (α × List Bool)}
    (hB : B ∈ ParityP (encProd enc encBits)) :
    {z | amplified enc p B z = true} ∈ ParityP (encProd (encProd enc encUnary) encBits) := by
  classical
  obtain ⟨red, hred, hiff⟩ := ParitySAT_parityPComplete.2 (encProd enc encBits) B hB
  let input := encProd (encProd enc encUnary) encBits
  let q := red ∘ trialInput enc p
  have hq : ComputableInPolyTime q (encProd input encUnary) encCNF := hred.comp (by
    change ComputableInPolyTime (fun z => trialInput enc p z) _ _
    dsimp only [trialInput, BitString.listRow, input]
    fun_prop)
  let n : (α × ℕ) × List Bool → ℕ := fun z => 2 * halfTrials z.1.2
  have hn : ComputableInPolyTime n input encUnary := by
    dsimp only [n, input, halfTrials]
    fun_prop
  have hSAT : encCNF '' ParitySAT ∈ ParityP encBits :=
    mem_ParityP_image cnfDecoder ParitySAT_parityPComplete.1
  apply PWithOracle_subset_ParityP_of_mem_ParityP hSAT input
  let majority : ((α × ℕ) × List Bool) × List Bool → Bool :=
    fun (((_, m), _), ans) => decide (halfTrials m < ans.count true)
  have hmajority : ComputableInPolyTime majority (encProd input encBits) encBool := by
    dsimp only [majority, input, halfTrials]
    exact ComputableInPolyTime.unary_lt' (by fun_prop)
      (ComputableInPolyTime.bitsCountWithInput (by fun_prop) (by fun_prop))
  refine ⟨fun z => majority (z, truthTableAnswers (q ⁻¹' ParitySAT) n z),
    (computableInPolyTimeWithOracle_truthTableAnswers (B := ParitySAT) hn hq).map_with
      (g := fun z ans => majority (z, ans)) hmajority, fun z => ?_⟩
  have hw : truthTableAnswers (q ⁻¹' ParitySAT) n z =
      (List.range (n z)).map (fun i => decide (trialInput enc p (z, i) ∈ B)) := by
    rw [truthTableAnswers_eq_map_range]
    exact List.map_congr_left fun i _ => by
      simp only [Set.mem_preimage, q, Function.comp_apply, ← hiff]
  simp only [Set.mem_ofPred_eq, hw, amplified, majority, n, List.count_eq_countP, List.countP_map,
    Function.comp_def, beq_true]

private theorem drawWidth_ge (enc : α ↪ List Bool) (p : Polynomial ℕ) (a : α × ℕ) :
    a.2 + 2 ≤ drawWidth enc p a := by
  have h : a.2 + 2 ≤ 2 * halfTrials a.2 := by simp only [halfTrials]; omega
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

open Classical in
private theorem amplified_error {p : Polynomial ℕ} {A : Set α} {B : Set (α × List Bool)}
    (hbase : DecidesWithBoundedError enc p (fun y => decide (y ∈ B)) A) (a : α × ℕ) :
    2 ^ (a.2 + 2) * (univ.filter fun r : Fin (drawWidth enc p a) → Bool =>
      amplified enc p B (a, List.ofFn r) = !(decide (a.1 ∈ A))).card ≤
      2 ^ drawWidth enc p a := by
  classical
  let n := p.eval (enc a.1).length
  let target : Bool := decide (a.1 ∈ A)
  let f (w : List Bool) := decide ((a.1, w) ∈ B)
  have hn : 2 * 2 ^ n ≤
      3 * (univ.filter fun u : Fin n → Bool => f (List.ofFn u) = target).card := by
    by_cases hx : a.1 ∈ A
    · simpa only [f, target, hx, decide_true] using (hbase a.1).1 hx
    · simpa only [f, target, hx, decide_false] using (hbase a.1).2 hx
  have hp := BitString.card_filter_take (Nat.le_succ n) (fun w => f w = target)
  have hgood : 2 * 2 ^ (n + 1) ≤ 3 * (univ.filter fun u : Fin (n + 1) → Bool =>
      f ((List.ofFn u).take n) = target).card := by
    rw [hp, show n + 1 - n = 1 by omega, pow_succ, pow_one]
    omega
  exact BPP.Internal.majorityListRows_error_bound
    (e := a.2 + 2) (R := halfTrials a.2) (M := n + 1)
    (f := fun w => f (w.take n)) (target := target) rfl hgood

private theorem packCount {m R c F : ℕ} {P : Prop} [Decidable P]
    (hR : m + 2 ≤ R) (hc : c ≤ 2 ^ R)
    (herr : (if P then 2 ^ R - c else c) ≤ 2 ^ (R - (m + 2)))
    (hF : (F : ZMod (2 ^ (R + m + 1))) = (c : ZMod (2 ^ (R + m + 1)))) :
    ∃ a b : ℕ, b < 2 ^ (R - m) ∧ F + 2 ^ (R - (m + 2)) =
      a * 2 ^ (R - m + 2 * m + 1) + (if P then 1 else 0) * 2 ^ (R - m + m) + b := by
  let d := 2 ^ (R - (m + 2))
  have hd : 0 < d := Nat.two_pow_pos _
  have hguard : 2 ^ (R - m) = d * 4 := by
    rw [show R - m = R - (m + 2) + 2 by omega, pow_add]
    rfl
  have hdR : d * 4 ≤ 2 ^ R := hguard ▸ Nat.pow_le_pow_right (by decide) (Nat.sub_le R m)
  have htop : 2 ^ R * 2 ≤ 2 ^ (R + m + 1) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : c + d < 2 ^ (R + m + 1) := by omega
  have hrem : (F + d) % 2 ^ (R + m + 1) = c + d := by
    have h := congrArg (fun z : ZMod (2 ^ (R + m + 1)) => (z + (d : ZMod _)).val) hF
    simpa only [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsmall] using h
  have hsplit : F + d = (F + d) / 2 ^ (R + m + 1) * 2 ^ (R + m + 1) + (c + d) := by
    rw [← hrem, Nat.div_add_mod']
  have hi : R - m + m = R := by omega
  have hk : R - m + 2 * m + 1 = R + m + 1 := by omega
  change ∃ a b : ℕ, b < 2 ^ (R - m) ∧ F + d =
    a * 2 ^ (R - m + 2 * m + 1) + (if P then 1 else 0) * 2 ^ (R - m + m) + b
  by_cases hx : P
  · rw [ite_eq_left hx] at herr
    refine ⟨(F + d) / 2 ^ (R + m + 1), c + d - 2 ^ R, by omega, ?_⟩
    rw [hi, hk, ite_eq_left hx, one_mul]
    omega
  · rw [ite_eq_right hx] at herr
    refine ⟨(F + d) / 2 ^ (R + m + 1), c + d, by omega, ?_⟩
    rw [hi, hk, ite_eq_right hx, zero_mul, add_zero]
    exact hsplit

private theorem mem_AmpMP_of_mem_BPOp_ParityP {A : Set α}
    (hA : A ∈ BPOp enc (ParityP (encProd enc encBits))) : A ∈ AmpMP enc := by
  classical
  obtain ⟨p, B, hB, hbase⟩ := mem_BPOp.mp hA
  obtain ⟨q, V, hV, hpar⟩ := mem_ParityP.mp (mem_ParityP_amplified (p := p) hB)
  let input := encProd enc encUnary
  let R := drawWidth enc p
  let K (a : α × ℕ) := R a + a.2 + 1
  let Z (a : α × ℕ) := q.eval (2 * (input a).length + 1 + R a)
  let W : (α × ℕ) × List Bool → Bool := Function.uncurry fun a w =>
    Toda.countingTest (fun r z => V ((a, r), z)) (K a) (R a) (Z a) w
  let width (a : α × ℕ) := K a + (K a + (R a + K a * Z a))
  let F (a : α × ℕ) := acceptCount W a (width a)
  have hW : ComputableInPolyTime W (encProd input encBits) encBool := by
    refine Toda.computableInPolyTime_countingTest (a := Prod.fst)
      (K := K ∘ Prod.fst) (R := R ∘ Prod.fst) (Z := Z ∘ Prod.fst) (w := Prod.snd)
      hV (by fun_prop) ?_ ?_ ?_ (by fun_prop)
    all_goals dsimp only [Function.comp_def, K, R, Z, drawWidth, halfTrials, input]; fun_prop
  have hF : F ∈ SharpP input := mem_SharpP_of_polyTime_length (r := width) hW (by
    dsimp only [width, K, R, Z, drawWidth, halfTrials, input]
    fun_prop)
  let d (a : α × ℕ) := 2 ^ (R a - (a.2 + 2))
  have hd : d ∈ SharpP input := mem_SharpP_of_polyTime (by
    dsimp only [d, R, drawWidth, halfTrials, input]
    fun_prop)
  have hu : ComputableInPolyTime (fun a : α × ℕ => R a - a.2) input encNat := by
    apply ComputableInPolyTime.unary_to_binary.comp
    dsimp only [R, drawWidth, halfTrials, input]
    fun_prop
  refine ⟨F + d, SharpP.add_mem hF hd, fun a => R a - a.2, hu, fun x m _ => ?_⟩
  let a : α × ℕ := (x, m)
  let c := acceptCount (amplified enc p B) a (R a)
  have hR : m + 2 ≤ R a := drawWidth_ge enc p a
  have hc : c ≤ 2 ^ R a := acceptCount_le_two_pow
  have hmod : (F a : ZMod (2 ^ (K a))) = (c : ZMod (2 ^ (K a))) := by
    have h := Toda.cast_card_filter_countingTest (fun r z => V ((a, r), z)) (K a) (R a) (Z a)
    change (F a : ZMod (2 ^ (K a))) = _ at h
    rw [h]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    have hlen : (encProd input encBits (a, List.ofFn r)).length =
        2 * (input a).length + 1 + R a := by
      rw [encProd_apply, List.length_append, length_delimit, encBits_apply, List.length_ofFn]
    have hpar' := hpar (a, List.ofFn r)
    change amplified enc p B (a, List.ofFn r) = true ↔
      Odd (acceptCount V (a, List.ofFn r)
        (q.eval (encProd input encBits (a, List.ofFn r)).length)) at hpar'
    rw [hlen] at hpar'
    exact hpar'.symm
  have herr := amplified_error hbase a
  have hscale : 2 ^ (m + 2) * 2 ^ (R a - (m + 2)) = 2 ^ R a := by
    rw [← pow_add, Nat.add_sub_of_le hR]
  have hbad : (if x ∈ A then 2 ^ R a - c else c) ≤ 2 ^ (R a - (m + 2)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m + 2))
    rw [hscale]
    by_cases hx : x ∈ A
    · have hpart := acceptCount_add_card_filter_eq_false (V := amplified enc p B)
        (a := a) (n := R a)
      change c + _ = 2 ^ R a at hpart
      have heq : 2 ^ R a - c =
          (univ.filter fun r : Fin (R a) → Bool =>
            amplified enc p B (a, List.ofFn r) = false).card := by omega
      rw [ite_eq_left hx, heq]
      simpa only [a, hx, decide_true, Bool.not_true] using herr
    · rw [ite_eq_right hx]
      simpa only [a, hx, decide_false, Bool.not_false, c, acceptCount] using herr
  exact packCount hR hc hbad hmod

/-- **`PH ⊆ AmpMP`**, the containment from the proof of Proposition 4.7 of
[Green et al.][GreenKoblerReganSchwentickToran1995]. This proof uses a direct uniform amplification
of Toda's `BP·ParityP` witness and the carry idea of Proposition 4.2; it does not establish
lowness. -/
theorem PH_subset_AmpMP : PH enc ⊆ AmpMP enc := fun _ h =>
  mem_AmpMP_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP h)

-- A zero-width base draw still gives a valid vote.
private example :
    amplified encBool 0 {z : Bool × List Bool | z.2 = []}
      ((true, 1), List.replicate (drawWidth encBool 0 (true, 1)) true) = true := by
  simp [amplified, trialInput, halfTrials]

-- At the smallest positive padding and admissible width, check the no-side maximum,
-- the exact yes-side carry, and the yes-side maximum with a nonzero high block.
private example (c : ℕ) (hc : c = 7 ∨ c = 8) :
    ∃ a b : ℕ, b < 4 ∧ 32 + c + 1 = a * 32 + 8 + b := by
  rcases hc with rfl | rfl
  · exact packCount (m := 1) (R := 3) (P := True) (F := 39) (c := 7)
      (by decide) (by decide) (by decide) (by decide)
  · exact packCount (m := 1) (R := 3) (P := True) (F := 40) (c := 8)
      (by decide) (by decide) (by decide) (by decide)

private example : ∃ a b : ℕ, b < 4 ∧ 33 + 1 = a * 32 + b := by
  have h := packCount (m := 1) (R := 3) (P := False) (F := 33) (c := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [ite_false, zero_mul] at h
  exact h

end Cslib.Complexity
