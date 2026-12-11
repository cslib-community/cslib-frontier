/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen

/-!
# Derandomizing Merlin–Arthur

Average-case hardness in `E` collapses `MA` to `NP` (Arora and Barak's Exercise 16.4). The
argument derandomizes Arthur's check of a fixed proof
(`MA_subset_NP_of_PromiseBPP_subset_PromiseP`). Pairs of an instance `a` and a candidate proof `w`
form a promise problem: yes when Arthur accepts `(a, w)` on at least two thirds of his random
strings, no when he accepts on at most one third. It is in `PromiseBPP` on pairs, by running
Arthur on `a`, `w` and a prefix of the random string. Promise derandomization
(`PromiseBPP_subset_PromiseP_of_isAverageCaseHard`) gives a deterministic polynomial-time test of
pairs that accepts the yes-pairs and rejects the no-pairs, and that test is an `NP` verifier for
the problem: Merlin's good proof is a yes-pair, and when `a` is not in the problem, every proof is
a no-pair.

## Main results

* `Cslib.Complexity.MA_subset_NP_of_PromiseBPP_subset_PromiseP`: promise derandomization on pairs
  gives `MA ⊆ NP`.
* `Cslib.Complexity.MA_subset_NQuasiP_of_PromiseBPP_subset_PromiseQP`: quasi-polynomial promise
  derandomization on pairs gives `MA ⊆ NQuasiP`.
* `Cslib.Complexity.MA_eq_NP_of_isAverageCaseHard`: Arora and Barak, Exercise 16.4.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Definition 16.7, Theorem 16.10 and Exercise 16.4
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits.Boolean Turing.MultiTapeTM Finset Filter PromiseProblem

variable {α : Type} {enc : α ↪ List Bool}

/-- Arthur's bounded-error check of `(a, w)` forms a promise problem in `PromiseBPP` on pairs. -/
private def arthurPromise (enc : α ↪ List Bool) (p : Polynomial ℕ) (V : α × List Bool → Bool) :
    PromiseProblem (α × List Bool) where
  yes := {z | BoundedErrorAt enc p (fun y => V (y.1, z.2 ++ y.2)) z.1 true}
  no := {z | BoundedErrorAt enc p (fun y => V (y.1, z.2 ++ y.2)) z.1 false}
  disjoint := Set.disjoint_left.2 fun z htrue hfalse => by
    rw [Set.mem_ofPred_eq, boundedErrorAt_true_iff] at htrue
    rw [Set.mem_ofPred_eq, boundedErrorAt_false_iff] at hfalse
    have := Nat.one_le_two_pow (n := p.eval (enc z.1).length)
    omega

private theorem arthurPromise_mem_PromiseBPP (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    arthurPromise enc p V ∈ PromiseBPP (encProd enc encBits) := by
  let V' : (α × List Bool) × List Bool → Bool := fun x =>
    V (x.1.1, x.1.2 ++ x.2.take (p.eval (enc x.1.1).length))
  have hV' : ComputableInPolyTime V' (encProd (encProd enc encBits) encBits) encBool :=
    hV.comp (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.bitsAppend (by fun_prop)
        (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))))
  have htransfer (z : α × List Bool) (b : Bool) :
      BoundedErrorAt (encProd enc encBits) p V' z b ↔
        BoundedErrorAt enc p (fun y => V (y.1, z.2 ++ y.2)) z.1 b := by
    set K := p.eval (encProd enc encBits z).length
    set k := p.eval (enc z.1).length
    have hkK : k ≤ K := Polynomial.monotone_eval p (by enc_len)
    simp only [BoundedErrorAt]
    change 2 * 2 ^ K ≤ 3 * #{r : Fin K → Bool | V (z.1, z.2 ++ (List.ofFn r).take k) = b} ↔
      2 * 2 ^ k ≤ 3 * #{r : Fin k → Bool | V (z.1, z.2 ++ List.ofFn r) = b}
    rw [BitString.card_filter_take hkK fun u => V (z.1, z.2 ++ u) = b,
      ← Nat.sub_add_cancel hkK, pow_add, Nat.add_sub_cancel, mul_left_comm 2, mul_left_comm 3,
      mul_le_mul_iff_right₀ (Nat.two_pow_pos _)]
  exact ⟨p, V', hV', fun z => ⟨(htransfer z true).2, (htransfer z false).2⟩⟩

/-- **Promise derandomization collapses `MA` to `NP`.** If every promise problem on pairs of an
instance and a word that is solved with bounded error in polynomial time is also solved
deterministically in polynomial time, then `MA enc ⊆ NP enc`. The pairs are an instance and a
candidate proof. The yes-pairs are those that Arthur accepts with probability at least two thirds,
and the no-pairs those that he accepts with probability at most one third. -/
theorem MA_subset_NP_of_PromiseBPP_subset_PromiseP
    (h : PromiseBPP (encProd enc encBits) ⊆ PromiseP (encProd enc encBits)) :
    MA enc ⊆ NP enc := by
  rintro A ⟨q, p, V, hV, hMA⟩
  obtain ⟨f, hf, hyes, hno⟩ := mem_PromiseP_iff.1 <| h (arthurPromise_mem_PromiseBPP p hV)
  refine mem_NP.2 ⟨q, f, hf, fun a => ⟨fun ha => ?_, fun ⟨w, hw, hfw⟩ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hMA a).1 ha
    exact ⟨List.ofFn y, List.length_ofFn, hyes (a, List.ofFn y) hy⟩
  · by_contra ha
    exact Bool.false_ne_true <|
      (hno (a, w) (BitString.ofFn_ofList hw ▸ (hMA a).2 ha (BitString.ofList _ w))) ▸ hfw

/-- **Quasi-polynomial promise derandomization collapses `MA` to `NQuasiP`.** If every promise
problem on pairs of an instance and a word in `PromiseBPP` is solved in `PromiseQP`, then
`MA enc ⊆ NQuasiP enc`. -/
theorem MA_subset_NQuasiP_of_PromiseBPP_subset_PromiseQP
    (h : PromiseBPP (encProd enc encBits) ⊆ PromiseQP (encProd enc encBits)) :
    MA enc ⊆ NQuasiP enc := by
  classical
  rintro A ⟨q, p, V, hV, hMA⟩
  obtain ⟨c, B, hB_dt, hBy, hBn⟩ := mem_PromiseQP_iff.1 <| h (arthurPromise_mem_PromiseBPP p hV)
  have hℓ_pt : ComputableInPolyTime (fun x : α => q.eval (enc x).length) enc encUnary := by
    fun_prop
  obtain ⟨Tℓ, _, hTℓ, _, hℓO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  have hBO := computableInO_indicator_of_mem_DTIME hB_dt
  have hset : A = {a | ∃ w : List Bool, w.length = q.eval (enc a).length ∧
      indicator B (a, w) = true} := by
    ext a
    simp only [Set.mem_ofPred_eq, indicator_eq_true_iff]
    refine ⟨fun ha => ?_, fun ⟨w, hw, hBw⟩ => ?_⟩
    · obtain ⟨y, hy⟩ := (hMA a).1 ha
      exact ⟨List.ofFn y, List.length_ofFn, hBy hy⟩
    · by_contra ha
      have hno : (a, w) ∈ (arthurPromise enc p V).no :=
        BitString.ofFn_ofList hw ▸ (hMA a).2 ha (BitString.ofList _ w)
      exact Set.disjoint_left.1 hBn hBw hno
  have hqp : Cslib.QuasipolynomiallyBounded fun n =>
      n + Cℓ * (n + 1) ^ dℓ + 2 ^ (Nat.log 2 (2 * n + 1 + q.eval n) + 1) ^ c := by
    have hpoly1 : Cslib.QuasipolynomiallyBounded fun n => n + Cℓ * (n + 1) ^ dℓ :=
      .of_polynomiallyBounded (by fun_prop)
    have hpoly2 : Cslib.QuasipolynomiallyBounded fun n => 2 * n + 1 + q.eval n :=
      .of_polynomiallyBounded (by fun_prop)
    have hpow : Cslib.QuasipolynomiallyBounded fun m => 2 ^ (Nat.log 2 m + 1) ^ c :=
      .of_le_two_pow_log_succ (c := 1) (k := c) fun m => by simp
    exact hpoly1.add (hpow.comp hpoly2)
  obtain ⟨K, k, hK⟩ := hqp.exists_le_two_pow_log_succ
  refine mem_NQuasiP_iff.2 ⟨k + 1, ?_⟩
  rw [hset]
  refine setOf_exists_mem_NTIME hℓO hBO (C := 2 ^ (K * (Nat.log 2 (2 ^ K) + 1) ^ k) + 1)
    fun a w hw => ?_
  set n := (enc a).length
  have hlen : (encProd enc encBits (a, w)).length = 2 * n + 1 + q.eval n := by
    simp only [length_encProd, encBits_apply, hw, n]
  have hstep : n + Tℓ a + 2 ^ (Nat.log 2 (encProd enc encBits (a, w)).length + 1) ^ c ≤
      2 ^ (K * (Nat.log 2 n + 1) ^ k) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (hCℓ a) n) _).trans (hlen ▸ hK n)
  rcases le_or_gt (2 ^ K) n with hn | hn
  · have hKlog : K ≤ Nat.log 2 n + 1 :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by have := Nat.one_le_two_pow (n := K); omega)).2 hn
        |>.trans (Nat.le_succ _)
    have hexp : K * (Nat.log 2 n + 1) ^ k ≤ (Nat.log 2 n + 1) ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hKlog
    exact (hstep.trans (Nat.pow_le_pow_right Nat.one_lt_two.le hexp)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))
  · have hmono := Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hn.le) 1) k))
    exact (hstep.trans hmono).trans (by omega)

/-- **Average-case hardness in `E` collapses `MA` to `NP`** [Arora and Barak,
Exercise 16.4][AroraBarak07] (web draft 2007-01-08, printed p. 318, PDF p. 334). Let `L` be a
problem on words in `E`, decidable in time `O(2 ^ (k n))` for some `k`, and let `c > 0`. If for all
large `n` the slice of `L` at `n` is average-case hard for size `2 ^ (n / c)`, then
`MA enc = NP enc` for every encoding `enc` of instances.

The draft assumes `f ∈ E` and `ε > 0` with `H_avg(f)(n) ≥ 2 ^ (ε n)` for every `n`
(Definition 16.7: for some natural `S ≥ 2 ^ (ε n)`, every circuit of size at most `S` agrees with
`f` on less than a `1 / 2 + 1 / S` fraction of the inputs). That hypothesis implies the one here
for every natural `c > 1 / ε` (for instance `c > 2 / ε`). The two circuit conventions differ:
the draft's Definition 6.1 counts all nodes (inputs, AND, OR and NOT gates of fan-in at most two,
and output nodes, without constants), while `Cslib.Circuits.Boolean.IsAverageCaseHard` counts the
De Morgan gates (AND, OR, NOT and constants) of a circuit, not its inputs. Translate a De Morgan
circuit with `s` gates on `n ≥ 1` inputs into a source circuit whose only node without outgoing
edges is the output (Definition 6.1 counts every such node as an output): drop the gates the
output does not depend on, replace each constant gate by `x₁ ∧ ¬x₁` or `¬(x₁ ∧ ¬x₁)`, fold every
unused input into one dummy zero (an AND of inputs with a negation) and OR that zero into the
output. The result has `O(n + s + 1)` nodes. With `s = 2 ^ ⌊n / c⌋ ≤ 2 ^ (n / c)` and
`1 / c < ε`, this linear overhead is eventually at most `2 ^ (ε n) ≤ S`. So
every Boolean function `g` of complexity at most `s` agrees with `f` on less than a
`1 / 2 + 1 / S ≤ 1 / 2 + 1 / s` fraction of the inputs, since `s ≤ S`. That is
`IsAverageCaseHard (f.slice n) s` for all large `n`, the hypothesis here. So the theorem holds
under the draft's hypothesis, and also under the weaker one stated: eventual, non-strict
hardness. `MA` has two-sided error `1 / 3` (`Cslib.Complexity.MA`). -/
theorem MA_eq_NP_of_isAverageCaseHard {L : Language Bool} {c : ℕ}
    (hL : (L : Set (List Bool)) ∈ E encBits) (hc : 0 < c)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L.slice n) (2 ^ (n / c)))
    (enc : α ↪ List Bool) : MA enc = NP enc :=
  (MA_subset_NP_of_PromiseBPP_subset_PromiseP
    (PromiseBPP_subset_PromiseP_of_isAverageCaseHard hL hc hard _)).antisymm NP_subset_MA

end Cslib.Complexity
