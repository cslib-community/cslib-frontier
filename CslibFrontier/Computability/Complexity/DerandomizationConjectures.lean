/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CircuitPRG
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Explicit logarithmic-seed pseudorandom generator conjectures

This module formalizes two central open derandomization conjectures on explicit pseudorandom
generators with logarithmic seed length:

* `Cslib.Complexity.LogSeedPRGExists` [Vadhan2012, Chapter 7]: an explicit generator computable in
  time polynomial in the output/circuit-size parameter `m` (given in unary) with seed length
  `c * (⌊log₂ (m + 1)⌋ + 1)` that fools every De Morgan circuit of size at most `m` within
  advantage `< 1 / 6`. Using `Cslib.Complexity.seedDecider` and
  `Cslib.Complexity.exists_complexity_verifierTest_le`, we prove that this conjecture implies full
  derandomization `BPP = P` for every encoding of instances
  (`Cslib.Complexity.LogSeedPRGExists.BPP_eq_P`).
* `Cslib.Complexity.NisanLogSeedROBPPRG` [Nisan1992], [Vadhan2012, Section 8.2.1]: an explicit
  polynomial-time black-box generator with seed length `O(log n)` fooling every standard-order
  read-once branching program (`Cslib.BranchingPrograms.ReadOnceProgram`) of length `n` and width
  `n` within error `1 / 6` (which for `n ≥ 4` implies the weaker width-`4`, `o(log² m)`-seed
  target of [Vadhan2012, Section 8.2.1]). Note that black-box `poly(n)`-time evaluation already
  yields explicit hitting/pseudorandom sets against oblivious read-once branching programs (whereas
  derandomizing `BPL` to `L` via black-box PRGs additionally requires logspace seed evaluation).

## Main definitions

* `Cslib.Complexity.LogSeedPRGExists`: existence of an explicit `O(log m)`-seed PRG fooling
  size-`m` De Morgan circuits [Vadhan2012].
* `Cslib.Complexity.NisanLogSeedROBPPRG`: existence of an explicit `O(log n)`-seed PRG fooling
  length-`n`, width-`n` read-once branching programs within error `1 / 6` [Nisan1992],
  [Vadhan2012, Section 8.2.1].

## Main results

* `Cslib.Complexity.LogSeedPRGExists.BPP_eq_P`: an explicit logarithmic-seed PRG for circuits
  derandomizes `BPP` to `P` for every encoding.
* `Cslib.Complexity.NisanLogSeedROBPPRG.exists_fools_of_card_le`: any witness to
  `NisanLogSeedROBPPRG` has positive seed constant `1 ≤ c` and fools read-once branching programs
  over arbitrary finite state types `S` of width `Fintype.card S ≤ n`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 7 and Section 8.2.1
-/

public section

namespace Cslib.Complexity

open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG
open Turing.MultiTapeTM ComputableInPolyTime Finset

/-- **Explicit logarithmic-seed PRG for Boolean circuits**, as a hypothesis [Vadhan2012]:
a generator `G (m, z)` computable in time polynomial in `m` (passed in unary) that stretches
seeds of length `s(m) = c * (⌊log₂ (m + 1)⌋ + 1)` to `m` bits and fools every De Morgan circuit
with at most `m` gates within advantage `< 1 / 6`. -/
@[expose] def LogSeedPRGExists : Prop :=
  ∃ (c : ℕ) (G : ℕ × List Bool → List Bool),
    ComputableInPolyTime G (encProd encUnary encBits) encBits ∧
    (∀ m z, (G (m, z)).length = m) ∧
    ∀ m ≥ 1, ∀ adv : Adversary (BitString m), IsCircuitTest m adv →
      (wordFamily (fun z => G (m, z)) (fun _ => m) (c * (Nat.log 2 (m + 1) + 1))).advantage adv <
        (1 : ℝ) / 6

/-- **Explicit logarithmic-seed PRG for width-`n` read-once branching programs**, as a hypothesis
[Nisan1992], [Vadhan2012, Section 8.2.1]: a polynomial-time generator `G (n, z)` (with `n` in
unary) using `c * (⌊log₂ (n + 1)⌋ + 1)` seed bits to output `n` bits whose acceptance probability
on every read-once branching program of length `n` and width `n` differs from uniform by at most
`1 / 6`. -/
@[expose] def NisanLogSeedROBPPRG : Prop :=
  ∃ (c : ℕ) (G : ℕ × List Bool → List Bool),
    ComputableInPolyTime G (encProd encUnary encBits) encBits ∧
    (∀ n z, (G (n, z)).length = n) ∧
    ∀ n ≥ 1, ∀ P : ReadOnceProgram n (Fin n) Bool,
      let k := c * (Nat.log 2 (n + 1) + 1)
      |(#{z : BitString k | P.eval (fun i => (G (n, List.ofFn z)).getD i.val false) = true} : ℝ) /
          (2 : ℝ) ^ k -
        (#{r : BitString n | P.eval r = true} : ℝ) / (2 : ℝ) ^ n| ≤ (1 : ℝ) / 6

private theorem two_pow_mul_log_add_one_le (c m : ℕ) :
    2 ^ (c * (Nat.log 2 (m + 1) + 1)) ≤ (2 * (m + 1)) ^ c := by
  rw [Nat.mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m))

private theorem LogSeedPRGExists.BPP_subset_P (hPRG : LogSeedPRGExists)
    {α : Type} (enc : α ↪ List Bool) :
    BPP enc ⊆ P enc := by
  obtain ⟨c, G, hG, hGlen, hGfool⟩ := hPRG
  rintro A ⟨p, V, hV, hA⟩
  obtain ⟨cV, aV, hcomp⟩ := exists_complexity_verifierTest_le (enc := enc) p hV
  let M : α → ℕ := fun x => cV * ((enc x).length + 1) ^ aV + 1
  let seed : α → ℕ := fun x => c * (Nat.log 2 (M x + 1) + 1)
  let gen : α → List Bool → List Bool := fun x z => (G (M x, z)).take (p.eval (enc x).length)
  have hM_poly : ComputableInPolyTime M enc encUnary := by
    let q : Polynomial ℕ := Polynomial.C cV * (Polynomial.X + 1) ^ aV + 1
    have hq : M = fun x => q.eval (enc x).length := by
      funext x
      simp only [M, q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [hq]
    exact (unary_eval q).comp (encoding_length enc)
  have hseed_poly : ComputableInPolyTime seed enc encUnary := by
    have hlog : ComputableInPolyTime (fun x => Nat.log 2 (M x + 1) + 1) enc encUnary := by
      have hraw := (unary_eval (Polynomial.X + 1)).comp
        (unary_log_two.comp ((unary_eval (Polynomial.X + 1)).comp hM_poly))
      have hfn : (fun x => Nat.log 2 (M x + 1) + 1) =
          (fun n => (Polynomial.X + 1).eval n) ∘ Nat.log 2 ∘
            (fun n => (Polynomial.X + 1).eval n) ∘ M := by
        funext x
        simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [hfn]
      exact hraw
    have hmul : seed = fun x => (Polynomial.C c * Polynomial.X).eval (Nat.log 2 (M x + 1) + 1) := by
      funext x
      simp only [seed, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hmul]
    exact (unary_eval (Polynomial.C c * Polynomial.X)).comp hlog
  have hgen_poly : ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2)
      (encProd enc encBits) encBits := by
    have hGcomp : ComputableInPolyTime (fun q : α × List Bool => G (M q.1, q.2))
        (encProd enc encBits) encBits :=
      hG.comp ((hM_poly.comp (fst enc encBits)).prod (snd enc encBits))
    have hpcomp : ComputableInPolyTime (fun q : α × List Bool => p.eval (enc q.1).length)
        (encProd enc encBits) encUnary :=
      (unary_eval p).comp ((encoding_length enc).comp (fst enc encBits))
    exact bitsTake.comp (hGcomp.prod hpcomp)
  have hbudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x := by
    refine ⟨fun n => 2 ^ c * (cV * (n + 1) ^ aV + 2) ^ c, by fun_prop, fun x => ?_⟩
    calc
      2 ^ seed x ≤ (2 * (M x + 1)) ^ c := two_pow_mul_log_add_one_le c (M x)
      _ = 2 ^ c * (cV * ((enc x).length + 1) ^ aV + 2) ^ c := by
        rw [Nat.mul_pow]
  refine mem_P.2 ⟨seedDecider V gen seed,
    computableInPolyTime_seedDecider hV hgen_poly hseed_poly hbudget, fun x => ?_⟩
  have hMx : p.eval (enc x).length ≤ M x := by
    have := (hcomp x).1
    dsimp only [M]
    omega
  have htest_size : complexity interpretation
      (single fun y : BitString (M x) => V (x, (List.ofFn y).take (p.eval (enc x).length))) ≤
      M x :=
    ((hcomp x).2 (M x) hMx).trans (Nat.le_succ _)
  have hadv : (wordFamily (fun z => G (M x, z)) (fun _ => M x) (seed x)).advantage
      (fun y => PMF.pure (V (x, (List.ofFn y).take (p.eval (enc x).length)))) < (1 : ℝ) / 6 :=
    hGfool (M x) (by dsimp only [M]; omega) _ ⟨_, htest_size, rfl⟩
  exact (seedDecider_eq_true_iff_of_advantage_lt
    (hA x).1 (fun hx => boundedErrorAt_false_iff.1 ((hA x).2 hx))
    (fun z => hGlen (M x) z) gen seed (fun _ => rfl) hMx hadv).symm

/-- **An explicit logarithmic-seed PRG for circuits implies `BPP = P`**, for every encoding of
instances. -/
theorem LogSeedPRGExists.BPP_eq_P (hPRG : LogSeedPRGExists) {α : Type} (enc : α ↪ List Bool) :
    BPP enc = P enc :=
  Set.Subset.antisymm (hPRG.BPP_subset_P enc) P_subset_BPP

open Classical in
private noncomputable def embedStates {n : ℕ} {S : Type*} (e : S ↪ Fin n)
    (P : ReadOnceProgram n S Bool) : ReadOnceProgram n (Fin n) Bool where
  start := e P.start
  step i q b := if h : ∃ s, e s = q then e (P.step i h.choose b) else q
  accept q := if h : ∃ s, e s = q then P.accept h.choose else false

private theorem embedStates_eval_eq {n : ℕ} {S : Type*} (e : S ↪ Fin n)
    (P : ReadOnceProgram n S Bool) (x : BitString n) :
    (embedStates e P).eval x = P.eval x := by
  classical
  have hstep (i : Fin n) (s : S) (b : Bool) :
      (embedStates e P).step i (e s) b = e (P.step i s b) := by
    have hex : ∃ s', e s' = e s := ⟨s, rfl⟩
    change (if h : ∃ s', e s' = e s then e (P.step i h.choose b) else e s) = _
    rw [dite_eq_left hex, e.injective hex.choose_spec]
  have hacc (s : S) : (embedStates e P).accept (e s) = P.accept s := by
    have hex : ∃ s', e s' = e s := ⟨s, rfl⟩
    change (if h : ∃ s', e s' = e s then P.accept h.choose else false) = _
    rw [dite_eq_left hex, e.injective hex.choose_spec]
  have hfold : ∀ (m : ℕ) (hm : m ≤ n),
      Fin.foldl m (fun q (i : Fin m) =>
        (embedStates e P).step ⟨i.val, i.isLt.trans_le hm⟩ q
          (x ⟨i.val, i.isLt.trans_le hm⟩)) (e P.start) =
      e (Fin.foldl m (fun s (i : Fin m) =>
        P.step ⟨i.val, i.isLt.trans_le hm⟩ s
          (x ⟨i.val, i.isLt.trans_le hm⟩)) P.start) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm), hstep]
  have hfin : (embedStates e P).finalState x = e (P.finalState x) :=
    hfold n le_rfl
  rw [ReadOnceProgram.eval, hfin, hacc, ReadOnceProgram.eval]

/-- **Representation-independence and nontriviality of `NisanLogSeedROBPPRG`**: any generator
witnessing `NisanLogSeedROBPPRG` has positive seed constant `1 ≤ c` (since width `2` computes single
coordinate dictators, ruling out `0` seed bits) and `1 / 6`-fools length-`n` read-once branching
programs over *every* finite state type `S` of width `Fintype.card S ≤ n`. -/
theorem NisanLogSeedROBPPRG.exists_fools_of_card_le (h : NisanLogSeedROBPPRG) :
    ∃ (c : ℕ) (G : ℕ × List Bool → List Bool),
      1 ≤ c ∧
      ComputableInPolyTime G (encProd encUnary encBits) encBits ∧
      (∀ n z, (G (n, z)).length = n) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (S : Type*) [Fintype S], Fintype.card S ≤ n →
        ∀ P : ReadOnceProgram n S Bool,
          let k := c * (Nat.log 2 (n + 1) + 1)
          |(#{z : BitString k |
              P.eval (fun i => (G (n, List.ofFn z)).getD i.val false) = true} : ℝ) /
              (2 : ℝ) ^ k -
            (#{r : BitString n | P.eval r = true} : ℝ) / (2 : ℝ) ^ n| ≤ (1 : ℝ) / 6 := by
  obtain ⟨c, G, hG, hlen, hfool⟩ := h
  have hc : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    subst hc_eq
    let dict : ReadOnceProgram 2 (Fin 2) Bool :=
      { start := 0
        step := fun i s b => if i.val = 0 then (if b then 1 else 0) else s
        accept := fun s => decide (s = 1) }
    let k0 := 0 * (Nat.log 2 (2 + 1) + 1)
    have hk0 : k0 = 0 := rfl
    have h2 : |(#{z : BitString k0 |
          dict.eval (fun i => (G (2, List.ofFn z)).getD i.val false) = true} : ℝ) /
          (2 : ℝ) ^ k0 -
        (#{r : BitString 2 | dict.eval r = true} : ℝ) / (2 : ℝ) ^ (2 : ℕ)| ≤ (1 : ℝ) / 6 :=
      hfool 2 (by decide) dict
    have hunif : #{r : BitString 2 | dict.eval r = true} = 2 := by decide
    set m := #{z : BitString k0 |
      dict.eval (fun i => (G (2, List.ofFn z)).getD i.val false) = true}
    have hseed_le : m ≤ 1 := by
      calc m ≤ (Finset.univ : Finset (BitString k0)).card := Finset.card_filter_le _ _
        _ = 1 := by simp [BitString, hk0]
    rw [hunif, show (2 : ℝ) ^ k0 = 1 by simp [hk0]] at h2
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with hm | hm <;> rw [hm] at h2 <;> norm_num at h2
  refine ⟨c, G, hc, hG, hlen, fun n hn S _ hcard P => ?_⟩
  let e : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hcard)
  have heq : ∀ x : BitString n, (embedStates e P).eval x = P.eval x := embedStates_eval_eq e P
  simpa only [heq] using hfool n hn (embedStates e P)

end Cslib.Complexity
