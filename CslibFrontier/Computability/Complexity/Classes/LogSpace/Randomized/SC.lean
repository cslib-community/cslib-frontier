/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.StevesClass
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ToeplitzHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.BitString.ToeplitzHash
import CslibFrontier.Probability.PairwiseIndependentHash.Mixing
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BPL ⊆ SC²` ([Nisan1994])

Nisan's simultaneous time-space derandomization ([Nisan1994]; building on [Nisan1992]): every
language in two-sided-error randomized logarithmic space (`Cslib.Complexity.BPL`) — and hence
`Cslib.Complexity.RL` — is decided deterministically by a single multi-tape Turing machine running
simultaneously in polynomial time and `O((log₂ n + 1)²)` work space
(`Cslib.Complexity.BPL_subset_SC_two`).

## Proof overview

On an encoded input `w = enc a` of length `m`, a `BPL` fair-coin machine `M` has a polynomial
compact configuration graph of `N = vertexBound (radix D m) = (m + 2) ^ (D · |Register k|)`
vertices and halts on every branch within `T = polyClock d m ≤ 2 ^ dLvl` steps, where
`dLvl = d * (Nat.log2 m + 2) + 1 = O(log m)`.

1. **Per-level deterministic hash finder**: with even block width `b = 2 * (2 * logN + dLvl + 3) =
   O(log m)`, the Toeplitz hash mixing lemma
   (`Cslib.Probability.IsPairwiseIndependentHash.expect_abs_dens_filter_apply_mem_sub_le`) and
   Cauchy–Schwarz show that for any prefix `hs` of Toeplitz seeds, the expected total `ℓ¹` squaring
   error over all pairs `(u, v) ∈ (Fin N)²` of extending `hs` by a uniform seed `h < 2 ^ (3b - 1)`
   is at most `N² / 2 ^ (b / 2) ≤ 1 / (8 * 2 ^ dLvl)`. Hence some `h < 2 ^ (3b - 1)` achieves the
   exact integer inequality `8 * 2 ^ dLvl * squaringErrNat ≤ 2 ^ (2b)`.
2. **Row `ℓ¹` telescoping**: since both the generated walk matrices `P_ℓ` and exact powers
   `M^{2 ^ ℓ}` are row-stochastic, `‖P_{ℓ+1} - M^{2^{ℓ+1}}‖_{∞} ≤ 2 ‖P_ℓ - M^{2^ℓ}‖_{∞} +
   1 / (8 * 2 ^ dLvl)`, giving `‖P_{dLvl} - M^{2^{dLvl}}‖_{∞} < 1 / 8 < 1 / 6` at the top level.
3. **Simultaneous `poly(m)` time and `O(log² m)` space**: a single flat `Turing.QueryMachine`
   stores the `O(log² m)`-bit list `hs` of `≤ dLvl` seeds alongside `O(log m)`-bit scalar loop
   registers (`NisanScalars`). Every scalar transition runs in `O(log m)` space and hence (by
   configuration counting `ComputableInSpace.exists_inO_two_pow`) in simultaneous `poly(m)` time
   and `O(log m)` space; coin evaluation folds `toeplitzHashNat` over `hs` via
   `ComputableInO.foldl` in `poly(m)` time and `O(log² m)` space; and the multi-pass fold
   (`ComputableTidilyInTimeAndSpace.multiPassFold`) simulates the `poly(m)` rounds of the query
   machine on the read-only input tape in simultaneous `poly(m)` time and `O((log₂ m + 1)²)` space.

## Main results

* `Cslib.Complexity.BPL_subset_SC_two`: `BPL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.RL_subset_SC_two`: `RL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.BPL_subset_SC`: `BPL enc ⊆ SC enc`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [N. Nisan, *RL ⊆ SC*][Nisan1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability Cslib.BitString Finset
open scoped BigOperators

/-! ### 1. Simultaneous time-space bridges (`exists_inO_two_pow`, `computableInOFrom`) -/

section SimultaneousBridges

/-- Configuration counting upgrades any `ComputableInSpace` certificate to a simultaneous
`ComputableInO` certificate with time `((encIn a).length + 2) * 2 ^ (K * S a)` and space `S a`,
retaining the exact same realizing machine. -/
private theorem computableInSpace_exists_inO_two_pow {α β : Type*}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {S : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) :
    ∃ K : ℕ, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 2) * 2 ^ (K * S a)) S := by
  obtain ⟨t, cs, ⟨k, State, hfin, tm, htm⟩, hout⟩ := h
  let := Fintype.ofFinite State
  set B := storageBoundBase Bool State k
  set E := storageBoundExp Bool k
  set K := E * cs
  set C := max (B * 2 ^ K) cs
  refine ⟨K, C, ⟨k, State, hfin, tm, fun a => ?_⟩,
    fun a => (hout a).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have hc := (htm a).of_card
  refine ⟨hc.1, hc.2.1.mono ?_, hc.2.2.mono (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have hsb : storageBound Bool State k (cs * (S a + 1)) ≤ B * 2 ^ (E * (cs * (S a + 1))) :=
    storageBound_le_base_mul_pow _
  have hexp : E * (cs * (S a + 1)) = K + K * S a := by dsimp only [K]; ring
  rw [hexp, pow_add] at hsb
  have hmul : ((encIn a).length + 2) * storageBound Bool State k (cs * (S a + 1)) ≤
      (B * 2 ^ K) * (((encIn a).length + 2) * 2 ^ (K * S a)) := by
    calc ((encIn a).length + 2) * storageBound Bool State k (cs * (S a + 1))
        ≤ ((encIn a).length + 2) * (B * (2 ^ K * 2 ^ (K * S a))) :=
          Nat.mul_le_mul_left _ hsb
      _ = (B * 2 ^ K) * (((encIn a).length + 2) * 2 ^ (K * S a)) := by ring
  exact hmul.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.le_succ _))

private theorem queryMachine_passNext_inO {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) {Tq Sq : σ → ℕ}
    (hquery : ComputableInO M.query encS encNat Tq Sq) :
    ComputableInO (QueryMachine.Simulation.passNext M)
      (encProd (QueryMachine.Simulation.encPass encS) encBool)
      (QueryMachine.Simulation.encPass encS)
      (fun p => Tq p.1.1 + ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2)
      (fun p => Sq p.1.1 + (QueryMachine.Simulation.encPass encS p.1).length) := by
  let encP := QueryMachine.Simulation.encPass encS
  let encIn := encProd encP encBool
  have hq1 : ComputableInO Prod.fst encIn encP (fun p => (encIn p).length)
      (fun p => (encIn p).length) := ComputableInO.fst encP encBool
  have hs := hq1.fst'
  have hrest := hq1.snd'
  have hpos := hrest.fst'
  have hfd := hrest.snd'
  have hb := ComputableInO.snd encP encBool
  have hpos1 := ComputableInO.natSucc.comp hpos
  have hq := hquery.comp hs
  have heq := (ComputableInO.of_linear ComputableInDegree.natEq).comp_linear (hpos.prod hq)
  have hsome := (ComputableInO.of_linear
    (ComputableInDegree.optionSome (enc₁ := encBool) (enc := encOption encBool))).comp_linear hb
  have hopt := heq.ite hsome hfd
  have hall := hs.prod (hpos1.prod hopt)
  refine hall.mono 20 (fun p => ?_) (fun p => ?_)
  · have hlen_in :
        (encIn p).length = 2 * (QueryMachine.Simulation.encPass encS p.1).length + 2 := by
      simp only [encIn, encP, length_encProd, encBool_apply, List.length_singleton]
    have hpos_le : (encNat p.1.2.1).length ≤ (QueryMachine.Simulation.encPass encS p.1).length := by
      simp only [QueryMachine.Simulation.encPass, length_encProd]; omega
    have hsq1 : ((encNat p.1.2.1).length + 1) ^ 2 ≤
        ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hlin : (QueryMachine.Simulation.encPass encS p.1).length + 1 ≤
        ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encNat p.1.2.1).length + 1) ^ 2 +
      ((encIn p).length + ((encIn p).length + Tq p.1.1) +
        if decide (p.1.2.1 = M.query p.1.1) = true then (encIn p).length else (encIn p).length)) ≤ _
    rw [hlen_in]
    split_ifs <;> omega
  · have hlen_in :
        (encIn p).length = 2 * (QueryMachine.Simulation.encPass encS p.1).length + 2 := by
      simp only [encIn, encP, length_encProd, encBool_apply, List.length_singleton]
    have hpos_le : (encNat p.1.2.1).length ≤ (QueryMachine.Simulation.encPass encS p.1).length := by
      simp only [QueryMachine.Simulation.encPass, length_encProd]; omega
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encNat p.1.2.1).length + 1) +
      ((encIn p).length + ((encIn p).length + Sq p.1.1) +
        if decide (p.1.2.1 = M.query p.1.1) = true then (encIn p).length else (encIn p).length)) ≤ _
    rw [hlen_in]
    split_ifs <;> omega

private theorem queryMachine_passEnd_inO {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) {Tn Sn : σ × Option Bool → ℕ} {Th Sh : σ → ℕ}
    (hnext : ComputableInO M.next (QueryMachine.encStateRead encS) encS Tn Sn)
    (hhalted : ComputableInO M.halted encS encBool Th Sh) :
    ComputableInO (QueryMachine.Simulation.passEnd M)
      (QueryMachine.Simulation.encPass encS) (QueryMachine.Simulation.encPass encS)
      (fun q => Th q.1 + (if M.halted q.1 then 0 else Tn (q.1, q.2.2)) +
        (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sh q.1 + (if M.halted q.1 then 0 else Sn (q.1, q.2.2)) +
        (QueryMachine.Simulation.encPass encS q).length) := by
  let encP := QueryMachine.Simulation.encPass encS
  have hs := ComputableInO.fst encS (encProd encNat (encOption encBool))
  have hfd := (ComputableInO.snd encS (encProd encNat (encOption encBool))).snd'
  have hh := hhalted.comp hs
  have hn := hnext.comp (hs.prod hfd)
  have hst := hh.ite hs hn
  have hzero := (ComputableInO.constZero (encIn := encP) (encMid := encNat) 0).prod
    (ComputableInO.constZero (encIn := encP) (encMid := encOption encBool) (none : Option Bool))
  refine (hst.prod hzero).mono 6 (fun q => ?_) (fun q => ?_) <;>
    (dsimp only [Function.comp_apply, encP, QueryMachine.Simulation.encPass]; split_ifs <;> omega)

private theorem queryMachine_passCont_inO {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) {Th Sh : σ → ℕ}
    (hhalted : ComputableInO M.halted encS encBool Th Sh) :
    ComputableInO (QueryMachine.Simulation.passCont M)
      (QueryMachine.Simulation.encPass encS) encBool
      (fun q => Th q.1 + (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sh q.1 + (QueryMachine.Simulation.encPass encS q).length) := by
  have hs := ComputableInO.fst encS (encProd encNat (encOption encBool))
  refine ((hhalted.comp hs).not').mono 2
    (fun _ => by dsimp only [Function.comp_apply, QueryMachine.Simulation.encPass]; omega)
    (fun _ => by dsimp only [Function.comp_apply, QueryMachine.Simulation.encPass]; omega)

private theorem queryMachine_passFinish_inO {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) {Tf Sf : σ → ℕ}
    (hfinish : ComputableInO M.finish encS encBits Tf Sf) :
    ComputableInO (QueryMachine.Simulation.passFinish M)
      (QueryMachine.Simulation.encPass encS) encBits
      (fun q => Tf q.1 + (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sf q.1 + (QueryMachine.Simulation.encPass encS q).length) := by
  have hs := ComputableInO.fst encS (encProd encNat (encOption encBool))
  refine (hfinish.comp hs).mono 2
    (fun _ => by dsimp only [Function.comp_apply, QueryMachine.Simulation.encPass]; omega)
    (fun _ => by dsimp only [Function.comp_apply, QueryMachine.Simulation.encPass]; omega)

/-- Trivial single-bit `InputReader` for feeding an encoded bit string into `multiPassFold`. -/
private def boolInputReader : InputReader Bool Unit :=
  ⟨(), fun _ b => (none, some b)⟩

/-- Unified pass-end time/space bound for `passEnd M` + `passCont M` on pass `i < time`. -/
private theorem queryMachine_passEnd_bound {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) (w : List Bool) (start : σ)
    (fh : σ → ℕ) (fn : σ × Option Bool → ℕ)
    (q p1 : QueryMachine.Simulation.PassState σ) (c0 cPN cC K B Lval i : ℕ)
    (hK : c0 + 8 * (cPN + cC) ≤ K)
    (hst : q = (M.runFrom w start i, w.length, M.read w (M.runFrom w start i)))
    (hp1 : p1 = (M.runFrom w start (i + 1), 0, none))
    (hlq : (QueryMachine.Simulation.encPass encS q).length ≤ 8 * Lval)
    (hlp : (QueryMachine.Simulation.encPass encS p1).length ≤ 8 * Lval)
    (hfh0 : fh (M.runFrom w start i) ≤ B)
    (hfh1 : fh (M.runFrom w start (i + 1)) ≤ B)
    (hfn : fn (M.runFrom w start i, M.read w (M.runFrom w start i)) ≤ B) :
    c0 + cPN * (fh q.1 + (if M.halted q.1 then 0 else fn (q.1, q.2.2)) +
        (QueryMachine.Simulation.encPass encS q).length + 1) +
      cC * (fh p1.1 + (QueryMachine.Simulation.encPass encS p1).length + 1) ≤
      K * (B + Lval + 1) := by
  have hq1 : q.1 = M.runFrom w start i := congrArg Prod.fst hst
  have hq2 : q.2.2 = M.read w (M.runFrom w start i) := congrArg (fun p => p.2.2) hst
  have hp1_1 : p1.1 = M.runFrom w start (i + 1) := congrArg Prod.fst hp1
  rw [hq1, hq2, hp1_1]
  have hPN_bd : cPN * (fh (M.runFrom w start i) +
      (if M.halted (M.runFrom w start i) then 0 else
        fn (M.runFrom w start i, M.read w (M.runFrom w start i))) +
      (QueryMachine.Simulation.encPass encS q).length + 1) ≤
      cPN * (2 * B + 8 * Lval + 1) :=
    Nat.mul_le_mul_left cPN (by split_ifs <;> omega)
  have hC_bd : cC * (fh (M.runFrom w start (i + 1)) +
      (QueryMachine.Simulation.encPass encS p1).length + 1) ≤ cC * (B + 8 * Lval + 1) :=
    Nat.mul_le_mul_left cC (by omega)
  nlinarith

private theorem mul_le_mul_succ_of_le {cm a b c Z : ℕ} (h : a ≤ b * Z) (hbc : b ≤ c) :
    cm * a ≤ (cm * c + 1) * Z :=
  (Nat.mul_le_mul_left cm (h.trans (Nat.mul_le_mul_right Z hbc))).trans
    ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_right Z (Nat.le_succ _)))

/-- Arithmetic upper bound for the `multiPassFold` total time cost. -/
private theorem queryMachine_multiPass_time_bound
    (cm cI cF K_t K_s Ti R L m time Tf lenP : ℕ)
    (htime : 1 ≤ time) (hL : 1 ≤ L) (hlp : lenP ≤ 8 * L) (htf : Tf ≤ R) :
    let Ctot := cm * (cI + 10 * cF + K_t + K_s + 20) + 1
    cm * (cI * (Ti + m + 1) + cF * (Tf + lenP + 1) +
        time * (m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1))) ≤
      Ctot * (Ti + R + time * (m + 1) * (R + L ^ 2 + 1) + 1) := by
  intro Ctot
  have hLsq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero _
  have hlen_m : m ≤ time * (m + 1) * (R + L ^ 2 + 1) :=
    (Nat.le_succ m).trans ((Nat.le_mul_of_pos_left _ htime).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  have hF_bd : cF * (Tf + lenP + 1) ≤ 10 * cF * (R + L ^ 2 + 1) := by
    calc cF * (Tf + lenP + 1) ≤ cF * (10 * (R + L ^ 2 + 1)) := Nat.mul_le_mul_left cF (by omega)
      _ = 10 * cF * (R + L ^ 2 + 1) := by ring
  have hRL_le : R + L ^ 2 + 1 ≤ time * (m + 1) * (R + L ^ 2 + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos htime (Nat.succ_pos _))
  have hinner : m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1) ≤
      (K_t + 10) * ((m + 1) * (R + L ^ 2 + 1)) := by
    have h1 : K_t * (R + L ^ 2 + 1) + 8 * L + 1 ≤ (K_t + 9) * (R + L ^ 2 + 1) := by nlinarith
    have h2 : m ≤ (m + 1) * (R + L ^ 2 + 1) :=
      (Nat.le_succ m).trans (Nat.le_mul_of_pos_right _ (by omega))
    calc _ ≤ (m + 1) * (R + L ^ 2 + 1) + (m + 1) * ((K_t + 9) * (R + L ^ 2 + 1)) :=
          Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
      _ = (K_t + 10) * ((m + 1) * (R + L ^ 2 + 1)) := by ring
  have hpasses : time * (m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1)) ≤
      (K_t + 10) * (time * (m + 1) * (R + L ^ 2 + 1)) :=
    (Nat.mul_le_mul_left _ hinner).trans_eq (by ring)
  set Z := Ti + R + time * (m + 1) * (R + L ^ 2 + 1) + 1
  have hI1 : cI * (Ti + m + 1) ≤ cI * Z := Nat.mul_le_mul_left cI (by omega)
  have hF1 : 10 * cF * (R + L ^ 2 + 1) ≤ 10 * cF * Z := Nat.mul_le_mul_left (10 * cF) (by omega)
  have hP1 : (K_t + 10) * (time * (m + 1) * (R + L ^ 2 + 1)) ≤ (K_t + 10) * Z :=
    Nat.mul_le_mul_left (K_t + 10) (by omega)
  refine mul_le_mul_succ_of_le (b := cI + 10 * cF + K_t + 10) ?_ (by omega)
  calc _ ≤ cI * Z + 10 * cF * Z + (K_t + 10) * Z :=
        Nat.add_le_add (Nat.add_le_add hI1 (hF_bd.trans hF1)) (hpasses.trans hP1)
    _ = (cI + 10 * cF + K_t + 10) * Z := by ring

/-- Arithmetic upper bound for the `multiPassFold` total space cost. -/
private theorem queryMachine_multiPass_space_bound
    (cm cI cF K_t K_s Si Q L Sf lenP : ℕ) (hlp : lenP ≤ 8 * L) (hsf : Sf ≤ Q) :
    let Ctot := cm * (cI + 10 * cF + K_t + K_s + 20) + 1
    cm * (cI * (Si + 1) + cF * (Sf + lenP + 1) + K_s * (Q + L + 1) + 8 * L + 1) ≤
      Ctot * (Si + Q + L + 1) := by
  intro Ctot
  set W := Si + Q + L + 1
  have hF_bd : cF * (Sf + lenP + 1) ≤ 10 * cF * W := by
    calc cF * (Sf + lenP + 1) ≤ cF * (10 * W) := Nat.mul_le_mul_left cF (by omega)
      _ = 10 * cF * W := by ring
  have hI1 : cI * (Si + 1) ≤ cI * W := Nat.mul_le_mul_left cI (by omega)
  have hS1 : K_s * (Q + L + 1) ≤ K_s * W := Nat.mul_le_mul_left K_s (by omega)
  refine mul_le_mul_succ_of_le (b := cI + 10 * cF + K_s + 9) ?_ (by omega)
  have h8 : 8 * L + 1 ≤ 9 * W := by omega
  calc _ ≤ cI * W + 10 * cF * W + K_s * W + 9 * W := by omega
    _ = (cI + 10 * cF + K_s + 9) * W := by ring

/-- Pass-state encoding length bound during a query-machine multi-pass run. -/
private theorem queryMachine_encPass_len_le {σ : Type} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) (w : List Bool) (start : σ) {time L : ℕ}
    (hlog : Nat.log2 w.length + 1 ≤ L)
    (hsize : ∀ t ≤ time, (encS (M.runFrom w start t)).length ≤ L)
    {i j : ℕ} (hi : i ≤ time) (hj : j ≤ w.length) :
    (QueryMachine.Simulation.encPass encS (streamState
      (passState (start, 0, none) (QueryMachine.Simulation.passNext M)
        (QueryMachine.Simulation.passEnd M) w i)
      (QueryMachine.Simulation.passNext M) w j)).length ≤ 8 * L := by
  open QueryMachine.Simulation in
  have hP : passState (start, 0, none) (passNext M) (passEnd M) w i =
      (M.runFrom w start i, 0, none) := passState_eq { M with init := start } w i
  rw [hP, streamState_passNext M _ _ hj]
  refine (length_encPass_le encS _).trans ?_
  have h1 := hsize i hi
  have h2 := (length_encNat_le_log2 hj).trans hlog
  dsimp only at h2 ⊢
  omega

/-- Per-bit `passNext` time and space bounds for `multiPassFold`. -/
private theorem queryMachine_passNext_bounds {σ : Type} {encS : σ ↪ List Bool}
    (q : QueryMachine.Simulation.PassState σ) {Tq Sq : σ → ℕ}
    (cN cE K R Q L : ℕ) (hK : 81 * cN + cE ≤ K) (hL : 1 ≤ L)
    (hlq : (QueryMachine.Simulation.encPass encS q).length ≤ 8 * L)
    (hRq : Tq q.1 ≤ R) (hQq : Sq q.1 ≤ Q) :
    (cN * (Tq q.1 + ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 + 1) + cE ≤
        K * (R + L ^ 2 + 1)) ∧
    (cN * (Sq q.1 + (QueryMachine.Simulation.encPass encS q).length + 1) + 0 ≤
        K * (Q + L + 1)) := by
  constructor
  · have hsq : ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 ≤ 81 * L ^ 2 :=
      (Nat.pow_le_pow_left (show _ ≤ 8 * L + 1 by omega) 2).trans (by nlinarith)
    have h1 := Nat.mul_le_mul_left cN (show Tq q.1 +
      ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 + 1 ≤
        R + 81 * L ^ 2 + 1 by omega)
    nlinarith
  · have h1 := Nat.mul_le_mul_left cN (show Sq q.1 +
      (QueryMachine.Simulation.encPass encS q).length + 1 ≤ Q + 8 * L + 1 by omega)
    nlinarith

/-- Pass-continuation and flattened-output identities for a non-emitting query machine. -/
private theorem queryMachine_pass_output {σ : Type} (M : QueryMachine σ)
    (hemit : ∀ p, M.emit p = []) (w : List Bool) (start : σ) (time : ℕ) (htime_pos : 1 ≤ time)
    (hhalt : M.halted (M.runFrom w start time) = true)
    (hpre : ∀ t < time, M.halted (M.runFrom w start t) = false) :
    (∀ i ≤ time - 1, QueryMachine.Simulation.passCont M
      (passState (start, 0, none) (QueryMachine.Simulation.passNext M)
        (QueryMachine.Simulation.passEnd M) w (i + 1)) = decide (i < time - 1)) ∧
    M.outputFrom w start time =
      ((List.range (time - 1 + 1)).map fun i =>
        streamEmit (QueryMachine.Simulation.passNext M) (fun _ => encBits ([] : List Bool))
          (passState (start, 0, none) (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) w i) w ++
        encBits ([] : List Bool)).flatten ++
      encBits (QueryMachine.Simulation.passFinish M
        (passState (start, 0, none) (QueryMachine.Simulation.passNext M)
          (QueryMachine.Simulation.passEnd M) w (time - 1 + 1))) := by
  open QueryMachine.Simulation in
  have hP (i : ℕ) : passState (start, 0, none) (passNext M) (passEnd M) w i =
      (M.runFrom w start i, 0, none) := passState_eq { M with init := start } w i
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hP, passCont]
    by_cases hlt : i < time - 1
    · simp only [hpre (i + 1) (by omega), Bool.not_false, hlt, decide_true]
    · rw [show i + 1 = time by omega, hhalt]; simp only [Bool.not_true, hlt, decide_false]
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ hemit, Nat.sub_add_cancel htime_pos,
      hP, passFinish]
    simp only [encBits_apply, streamEmit_const_nil, List.nil_append, List.map_const',
      List.flatten_replicate_nil]

/-- Package the `multiPassFold` output certificate into `ComputableInO`. -/
private theorem queryMachine_multiPass_finish {α β σ : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tf Sf : σ → ℕ} (time R Q L : α → ℕ) (cm cI cF K : ℕ)
    (hkey : ComputableInTimeAndSpace f enc encOut
      (fun x => cm * (cI * (Ti x + (enc x).length + 1) +
        cF * (Tf (passState (start x, 0, none) (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) (enc x) (time x - 1 + 1)).1 +
          (QueryMachine.Simulation.encPass encS (passState (start x, 0, none)
            (QueryMachine.Simulation.passNext M) (QueryMachine.Simulation.passEnd M) (enc x)
            (time x - 1 + 1))).length + 1) +
        (time x - 1 + 1) * ((enc x).length + ((enc x).length + 1) *
          (K * (R x + L x ^ 2 + 1) + 8 * L x + 1))))
      (fun x => cm * (cI * (Si x + 1) +
        cF * (Sf (passState (start x, 0, none) (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) (enc x) (time x - 1 + 1)).1 +
          (QueryMachine.Simulation.encPass encS (passState (start x, 0, none)
            (QueryMachine.Simulation.passNext M) (QueryMachine.Simulation.passEnd M) (enc x)
            (time x - 1 + 1))).length + 1) +
        K * (Q x + L x + 1) + 8 * L x + 1)))
    (htime_pos : ∀ a, 1 ≤ time a) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInO f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  have hP (a : α) : passState (start a, 0, none) (passNext M) (passEnd M) (enc a) (time a) =
      (M.runFrom (enc a) (start a) (time a), 0, none) :=
    passState_eq { M with init := start a } (enc a) (time a)
  have hlenP (a : α) :
      (encPass encS (M.runFrom (enc a) (start a) (time a), 0, none)).length ≤ 8 * L a := by
    rw [← hP a]
    simpa only [streamState_zero] using
      queryMachine_encPass_len_le M (enc a) (start a) (hlog a) (hsize a) le_rfl (Nat.zero_le _)
  refine ComputableInO.of_bounds hkey (cm * (cI + 10 * cF + K + K + 20) + 1)
    (fun a => by
      rw [Nat.sub_add_cancel (htime_pos a), hP a]
      exact queryMachine_multiPass_time_bound cm cI cF K K (Ti a) (R a) (L a) (enc a).length
        (time a) _ _ (htime_pos a) ((Nat.le_add_left _ _).trans (hlog a)) (hlenP a) (hTf a))
    (fun a => by
      rw [Nat.sub_add_cancel (htime_pos a), hP a]
      exact queryMachine_multiPass_space_bound cm cI cF K K (Si a) (Q a) (L a) _ _
        (hlenP a) (hSf a))
    (fun a => (hLout a).trans ((by omega : L a ≤ Si a + Q a + L a + 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

/-- Apply `multiPassFold` to already-normalized query-machine callbacks. -/
private theorem queryMachine_multiPass_unpacked {α β σ : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) (hemit : ∀ p, M.emit p = [])
    {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tq Sq Th Sh Tf Sf : σ → ℕ} {Tn Sn : σ × Option Bool → ℕ}
    {cI cE cPE cN cPN cC cF : ℕ}
    (hI : ComputableInTimeAndSpace (fun a => (start a, 0, none)) enc
      (QueryMachine.Simulation.encPass encS) (fun a => cI * (Ti a + (enc a).length + 1))
      (fun a => cI * (Si a + 1)))
    (hE : ComputableInTimeAndSpace (fun _ : QueryMachine.Simulation.PassState σ × Bool => [])
      (encProd (QueryMachine.Simulation.encPass encS) encBool) encBits (fun _ => cE) (fun _ => 0))
    (hPE : ComputableInTimeAndSpace (fun _ : QueryMachine.Simulation.PassState σ => [])
      (QueryMachine.Simulation.encPass encS) encBits (fun _ => cPE) (fun _ => 0))
    (hN : ComputableInTimeAndSpace (QueryMachine.Simulation.passNext M)
      (encProd (QueryMachine.Simulation.encPass encS) encBool)
      (QueryMachine.Simulation.encPass encS)
      (fun p => cN * (Tq p.1.1 + ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2 + 1))
      (fun p => cN * (Sq p.1.1 + (QueryMachine.Simulation.encPass encS p.1).length + 1)))
    (hPN : ComputableInTimeAndSpace (QueryMachine.Simulation.passEnd M)
      (QueryMachine.Simulation.encPass encS) (QueryMachine.Simulation.encPass encS)
      (fun p => cPN * (Th p.1 + (if M.halted p.1 then 0 else Tn (p.1, p.2.2)) +
        (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cPN * (Sh p.1 + (if M.halted p.1 then 0 else Sn (p.1, p.2.2)) +
        (QueryMachine.Simulation.encPass encS p).length + 1)))
    (hC : ComputableInTimeAndSpace (QueryMachine.Simulation.passCont M)
      (QueryMachine.Simulation.encPass encS) encBool
      (fun p => cC * (Th p.1 + (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cC * (Sh p.1 + (QueryMachine.Simulation.encPass encS p).length + 1)))
    (hF : ComputableInTimeAndSpace (QueryMachine.Simulation.passFinish M)
      (QueryMachine.Simulation.encPass encS) encBits
      (fun p => cF * (Tf p.1 + (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cF * (Sf p.1 + (QueryMachine.Simulation.encPass encS p).length + 1)))
    (time R Q L : α → ℕ)
    (htime_pos : ∀ a, 1 ≤ time a)
    (hhalt : ∀ a, M.halted (M.runFrom (enc a) (start a) (time a)) = true)
    (hpre : ∀ a, ∀ t < time a, M.halted (M.runFrom (enc a) (start a) t) = false)
    (hf : ∀ a, encOut (f a) = M.outputFrom (enc a) (start a) (time a))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hR : ∀ a, ∀ t ≤ time a,
      let s := M.runFrom (enc a) (start a) t
      Tq s ≤ R a ∧ Th s ≤ R a ∧ (t < time a → Tn (s, M.read (enc a) s) ≤ R a))
    (hQ : ∀ a, ∀ t ≤ time a,
      let s := M.runFrom (enc a) (start a) t
      Sq s ≤ Q a ∧ Sh s ≤ Q a ∧ (t < time a → Sn (s, M.read (enc a) s) ≤ Q a))
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInO f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  let initial (a : α) : PassState σ := (start a, 0, none)
  have hL1 (a : α) : 1 ≤ L a := (Nat.le_add_left _ _).trans (hlog a)
  have hle (a : α) {i : ℕ} (hi : i ≤ time a - 1) : i ≤ time a := hi.trans (Nat.sub_le _ 1)
  have hlt (a : α) {i : ℕ} (hi : i ≤ time a - 1) : i < time a :=
    Nat.lt_of_le_of_lt hi (Nat.sub_lt (htime_pos a) Nat.one_pos)
  have hP (a : α) (i : ℕ) : passState (initial a) (passNext M) (passEnd M) (enc a) i =
      (M.runFrom (enc a) (start a) i, 0, none) := passState_eq { M with init := start a } (enc a) i
  have hQ1 (a : α) {i j : ℕ} (hj : j ≤ (enc a).length) :
      (streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M)
        (enc a) j).1 = M.runFrom (enc a) (start a) i := by
    rw [hP, streamState_passNext M _ _ hj]
  have hQend (a : α) (i : ℕ) :
      streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M) (enc a)
        (enc a).length = (M.runFrom (enc a) (start a) i, (enc a).length,
          M.read (enc a) (M.runFrom (enc a) (start a) i)) := by
    rw [hP, streamState_passNext M _ _ le_rfl, List.take_length]
    rfl
  have hlenQ (a : α) {i j : ℕ} (hi : i ≤ time a) (hj : j ≤ (enc a).length) :=
    queryMachine_encPass_len_le M (enc a) (start a) (hlog a) (hsize a) hi hj
  have hlenP (a : α) {i : ℕ} (hi : i ≤ time a) :=
    by simpa only [streamState_zero] using hlenQ a hi (Nat.zero_le _)
  let K := 100 * (cN + cPN + cC + cE + cPE + 1)
  have hK : 81 * cN + cE ≤ K ∧ cPE + 8 * (cPN + cC) ≤ K ∧ 0 + 8 * (cPN + cC) ≤ K := by
    dsimp only [K]
    omega
  have hnext_b (a : α) {i j : ℕ} (hi : i ≤ time a - 1) (hj : j < (enc a).length) :=
    queryMachine_passNext_bounds (encS := encS)
      (streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M)
        (enc a) j) cN cE K (R a) (Q a) (L a) hK.1 (hL1 a)
      (hlenQ a (hle a hi) hj.le)
      (hQ1 a hj.le ▸ (hR a i (hle a hi)).1) (hQ1 a hj.le ▸ (hQ a i (hle a hi)).1)
  obtain ⟨cm, hkey⟩ := ComputableInTimeAndSpace.multiPassFold (encA := encBool)
    (encS := encPass encS) (encE := encBits) (encE' := encBits) (encF := encBits)
    (encIn := enc) (encOut := encOut) boolInputReader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun _ _ => by simp [boolInputReader, InputReader.read]) enc (fun _ => by simp)
    (init := initial) (next := passNext M) (emit := fun _ => []) (passEmit := fun _ => [])
    (passEnd := passEnd M) (cont := passCont M) (finish := passFinish M)
    (g := f) (passes := fun a => time a - 1) hI hN hE hPE hPN hC hF
    (fun a => (queryMachine_pass_output M hemit (enc a) (start a) (time a)
      (htime_pos a) (hhalt a) (hpre a)).1)
    (fun a => (hf a).trans (queryMachine_pass_output M hemit (enc a) (start a) (time a)
      (htime_pos a) (hhalt a) (hpre a)).2)
    (tMax := fun a => K * (R a + L a ^ 2 + 1)) (sMax := fun a => K * (Q a + L a + 1))
    (lMax := fun a => 8 * L a)
    (fun a _ hi _ hj => (hnext_b a hi hj).1) (fun a _ hi _ hj => (hnext_b a hi hj).2)
    (fun a i hi => queryMachine_passEnd_bound M (enc a) (start a) Th Tn _ _ cPE cPN cC K
      (R a) (L a ^ 2) i hK.2.1 (hQend a i) (hP a (i + 1))
      ((hlenQ a (hle a hi) le_rfl).trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow two_ne_zero _)))
      ((hlenP a (hlt a hi)).trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow two_ne_zero _)))
      (hR a i (hle a hi)).2.1 (hR a (i + 1) (hlt a hi)).2.1 ((hR a i (hle a hi)).2.2 (hlt a hi)))
    (fun a i hi => queryMachine_passEnd_bound M (enc a) (start a) Sh Sn _ _ 0 cPN cC K
      (Q a) (L a) i hK.2.2 (hQend a i) (hP a (i + 1))
      (hlenQ a (hle a hi) le_rfl) (hlenP a (hlt a hi))
      (hQ a i (hle a hi)).2.1 (hQ a (i + 1) (hlt a hi)).2.1 ((hQ a i (hle a hi)).2.2 (hlt a hi)))
    (fun a _ hi _ hj => hlenQ a (hle a hi) hj)
    (fun a => hlenP a (Nat.sub_add_cancel (htime_pos a)).le)
    (fun a _ _ => by simp only [encBool_apply, List.length_singleton]; have := hL1 a; omega)
  exact queryMachine_multiPass_finish M time R Q L cm cI cF K hkey htime_pos hlog hsize hTf hSf
    hLout

/-- **Simultaneous time-space simulation of a query machine** via `multiPassFold`: when a query
machine with empty step emissions runs `time a ≥ 1` steps on read-only input `enc a`, with state
encodings bounded by `L a ≥ log₂ |enc a| + 1`, per-step time bounded by `R a`, and per-step
workspace bounded by `Q a`, it computes `f` simultaneously in time
`O(Ti a + R a + time a * (|enc a| + 1) * (R a + L a ^ 2 + 1))` and space
`O(Si a + Q a + L a)`. -/
private theorem queryMachine_computableInOFrom {α β σ : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {encS : σ ↪ List Bool}
    (M : QueryMachine σ) (hemit : ∀ p, M.emit p = [])
    {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tq Sq Th Sh Tf Sf : σ → ℕ} {Tn Sn : σ × Option Bool → ℕ}
    (hinit : ComputableInO start enc encS Ti Si)
    (hquery : ComputableInO M.query encS encNat Tq Sq)
    (hnext : ComputableInO M.next (QueryMachine.encStateRead encS) encS Tn Sn)
    (hhalted : ComputableInO M.halted encS encBool Th Sh)
    (hfinish : ComputableInO M.finish encS encBits Tf Sf)
    (time R Q L : α → ℕ)
    (htime_pos : ∀ a, 1 ≤ time a)
    (hhalt : ∀ a, M.halted (M.runFrom (enc a) (start a) (time a)) = true)
    (hpre : ∀ a, ∀ t < time a, M.halted (M.runFrom (enc a) (start a) t) = false)
    (hf : ∀ a, encOut (f a) = M.outputFrom (enc a) (start a) (time a))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hR : ∀ a, ∀ t ≤ time a,
      let s := M.runFrom (enc a) (start a) t
      Tq s ≤ R a ∧ Th s ≤ R a ∧ (t < time a → Tn (s, M.read (enc a) s) ≤ R a))
    (hQ : ∀ a, ∀ t ≤ time a,
      let s := M.runFrom (enc a) (start a) t
      Sq s ≤ Q a ∧ Sh s ≤ Q a ∧ (t < time a → Sn (s, M.read (enc a) s) ≤ Q a))
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInO f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  have hrest : ComputableInO (fun _ : α => ((0, none) : ℕ × Option Bool)) enc
      (encProd encNat (encOption encBool)) (fun a => (enc a).length) (fun _ => 0) :=
    ((ComputableInO.constZero 0).prod (ComputableInO.constZero none)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨_, hI, -⟩ := Internal.NormalForm.inO
    ((hinit.prod hrest).mono 1 (fun _ => by omega) (fun _ => by omega) :
      ComputableInO (fun a => (start a, 0, none)) enc (encPass encS)
        (fun a => Ti a + (enc a).length) Si)
  obtain ⟨_, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd (encPass encS) encBool) (encOut := encBits) ([] : List Bool)
  obtain ⟨_, hPE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPass encS) (encOut := encBits) ([] : List Bool)
  obtain ⟨_, hN, -⟩ := Internal.NormalForm.inO (queryMachine_passNext_inO M hquery)
  obtain ⟨_, hPN, -⟩ := Internal.NormalForm.inO (queryMachine_passEnd_inO M hnext hhalted)
  obtain ⟨_, hC, -⟩ := Internal.NormalForm.inO (queryMachine_passCont_inO M hhalted)
  obtain ⟨_, hF, -⟩ := Internal.NormalForm.inO (queryMachine_passFinish_inO M hfinish)
  exact queryMachine_multiPass_unpacked M hemit
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hI) hE hPE
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hN)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hPN)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hC)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hF)
    time R Q L htime_pos hhalt hpre hf hlog hsize hR hQ hTf hSf hLout

end SimultaneousBridges

/-! ### 2. Combinatorial Nisan (1994) per-level hash-finder and `ℓ¹` telescoping -/

section Combinatorics

/-- Evaluates block `r < 2 ^ hs.length` of Nisan's generator from block `x` using a list `hs` of
packed Toeplitz hash seeds (head `hs[0]` corresponds to MSB `hs.length - 1`). -/
private def blockOfSeeds (b : ℕ) (hs : List ℕ) (x r : ℕ) : ℕ :=
  (hs.foldl (fun p h =>
    (p.1 - 1, if r.testBit (p.1 - 1) then toeplitzHashNat b h 0 p.2 else p.2))
    (hs.length, x)).2

private theorem blockOfSeeds_congr_testBit (b : ℕ) (hs : List ℕ) (x r₁ r₂ : ℕ)
    (hbits : ∀ j < hs.length, r₁.testBit j = r₂.testBit j) :
    blockOfSeeds b hs x r₁ = blockOfSeeds b hs x r₂ := by
  suffices ∀ (l : List ℕ) (k : ℕ) (y : ℕ), l.length ≤ k →
      (∀ j < k, r₁.testBit j = r₂.testBit j) →
      (l.foldl (fun p h =>
        (p.1 - 1, if r₁.testBit (p.1 - 1) then toeplitzHashNat b h 0 p.2 else p.2)) (k, y)).2 =
      (l.foldl (fun p h =>
        (p.1 - 1, if r₂.testBit (p.1 - 1) then toeplitzHashNat b h 0 p.2 else p.2)) (k, y)).2 by
    exact this hs hs.length x le_rfl hbits
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons h l ih =>
    intro k y hlen hk
    simp only [List.foldl_cons]
    rcases k with _ | k
    · simp only [List.length_cons] at hlen; omega
    · rw [Nat.add_sub_cancel, hk k (Nat.lt_succ_self k)]
      exact ih k _ (by simp only [List.length_cons] at hlen; omega)
        (fun j hj => hk j (Nat.lt_succ_of_lt hj))

private theorem blockOfSeeds_cons_lt (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x r = blockOfSeeds b hs x r := by
  unfold blockOfSeeds
  simp only [List.length_cons, List.foldl_cons, Nat.add_sub_cancel,
    Nat.testBit_lt_two_pow hr, Bool.false_eq_true, ↓reduceIte]

private theorem blockOfSeeds_cons_add (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x (2 ^ hs.length + r) =
      blockOfSeeds b hs (toeplitzHashNat b h 0 x) r := by
  have htop : (2 ^ hs.length + r).testBit hs.length = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr, Bool.not_false]
  have hlow (j : ℕ) (hj : j < hs.length) : (2 ^ hs.length + r).testBit j = r.testBit j :=
    Nat.testBit_two_pow_add_gt hj r
  change (List.foldl _ (hs.length + 1, x) (h :: hs)).2 = _
  simp only [List.foldl_cons, Nat.add_sub_cancel, htop, ↓reduceIte]
  exact blockOfSeeds_congr_testBit b hs (toeplitzHashNat b h 0 x) (2 ^ hs.length + r) r hlow

/-- `2 ^ hs.length`-step walk driven by coin `0` of each generated block of `blockOfSeeds`. -/
private def walkOfSeeds {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ) (hs : List ℕ)
    (x : ℕ) (u : Fin N) : Fin N :=
  (List.range (2 ^ hs.length)).foldl (fun q r => step q ((blockOfSeeds b hs x r).testBit 0)) u

private theorem walkOfSeeds_nil {N : ℕ} (step : Fin N → Bool → Fin N) (b x : ℕ) (u : Fin N) :
    walkOfSeeds step b [] x u = step u (x.testBit 0) := by
  simp only [walkOfSeeds, List.length_nil, pow_zero, List.range_one, List.foldl_cons,
    List.foldl_nil, blockOfSeeds]

private theorem walkOfSeeds_cons {N : ℕ} (step : Fin N → Bool → Fin N) (b h : ℕ) (hs : List ℕ)
    (x : ℕ) (u : Fin N) :
    walkOfSeeds step b (h :: hs) x u =
      walkOfSeeds step b hs (toeplitzHashNat b h 0 x) (walkOfSeeds step b hs x u) := by
  unfold walkOfSeeds
  rw [List.length_cons, pow_succ, mul_two, List.range_add, List.foldl_append, List.foldl_map]
  have h1 : ∀ (l : List ℕ) (q : Fin N), (∀ r ∈ l, r < 2 ^ hs.length) →
      l.foldl (fun q r => step q ((blockOfSeeds b (h :: hs) x r).testBit 0)) q =
      l.foldl (fun q r => step q ((blockOfSeeds b hs x r).testBit 0)) q := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro q hl
      simp only [List.foldl_cons]
      rw [blockOfSeeds_cons_lt b h hs x a (hl a (List.mem_cons_self ..))]
      exact ih _ fun r hr => hl r (List.mem_cons_of_mem _ hr)
  have h2 : ∀ (l : List ℕ) (q : Fin N), (∀ r ∈ l, r < 2 ^ hs.length) →
      l.foldl (fun q r => step q ((blockOfSeeds b (h :: hs) x (2 ^ hs.length + r)).testBit 0)) q =
      l.foldl (fun q r =>
        step q ((blockOfSeeds b hs (toeplitzHashNat b h 0 x) r).testBit 0)) q := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro q hl
      simp only [List.foldl_cons]
      rw [blockOfSeeds_cons_add b h hs x a (hl a (List.mem_cons_self ..))]
      exact ih _ fun r hr => hl r (List.mem_cons_of_mem _ hr)
  rw [h1 _ u (fun r hr => List.mem_range.mp hr), h2 _ _ (fun r hr => List.mem_range.mp hr)]

/-- Number of `b`-bit seeds `x < 2 ^ b` whose generated walk moves `u` to `v`. -/
private def transCount {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ) (hs : List ℕ)
    (u v : Fin N) : ℕ :=
  ((List.range (2 ^ b)).filter fun x => decide (walkOfSeeds step b hs x u = v)).length

private theorem transCount_le_two_pow {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ)
    (hs : List ℕ) (u v : Fin N) : transCount step b hs u v ≤ 2 ^ b := by
  unfold transCount
  simpa only [List.length_range] using List.length_filter_le _ (List.range (2 ^ b))

/-- Empirical transition matrix of the generator with seed list `hs`. -/
private noncomputable def transMat {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ) (hs : List ℕ)
    (u v : Fin N) : ℝ :=
  (transCount step b hs u v : ℝ) / (2 : ℝ) ^ b

/-- Exact 1-step Markov transition matrix of `step`. -/
private noncomputable def stepMat {N : ℕ} (step : Fin N → Bool → Fin N) (u v : Fin N) : ℝ :=
  ((if step u false = v then (1 : ℝ) else 0) + (if step u true = v then (1 : ℝ) else 0)) / 2

/-- Exact integer `ℓ¹` squaring discrepancy of extending `hs` by candidate seed `h`. -/
private def squaringErrNat {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ) (hs : List ℕ)
    (h : ℕ) : ℕ :=
  ∑ u : Fin N, ∑ v : Fin N,
    Nat.dist (2 ^ b * transCount step b (h :: hs) u v)
      (∑ w : Fin N, transCount step b hs u w * transCount step b hs w v)

/-- Pack a `BitString b` into a natural `< 2 ^ b`. -/
private def natOfBits {b : ℕ} (x : BitString b) : ℕ :=
  (List.ofFn x).foldr Nat.bit 0

private theorem testBit_natOfBits {b : ℕ} (x : BitString b) (i : Fin b) :
    (natOfBits x).testBit i = x i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [natOfBits, List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [natOfBits, Nat.testBit_bit_succ] using ih (fun k => x k.succ) j

private theorem natOfBits_lt {b : ℕ} (x : BitString b) : natOfBits x < 2 ^ b := by
  simpa only [natOfBits, List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn x)

private def finBitEquiv (b : ℕ) : Fin (2 ^ b) ≃ BitString b where
  toFun n i := n.val.testBit i
  invFun x := ⟨natOfBits x, natOfBits_lt x⟩
  left_inv n := Fin.ext (Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < b
    · exact testBit_natOfBits (fun i : Fin b => n.val.testBit i) ⟨k, hk⟩
    · have h1 : (natOfBits (fun i : Fin b => n.val.testBit i)).testBit k = false :=
        Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      have h2 : n.val.testBit k = false :=
        Nat.testBit_lt_two_pow (n.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      rw [h1, h2])
  right_inv x := funext fun i => testBit_natOfBits x i

private theorem exists_nat_hashSeedOfNat {b : ℕ} (hb : 1 ≤ b)
    (s : (Fin (b + b - 1) → Bool) × BitString b) :
    ∃ h < 2 ^ (3 * b - 1), hashSeedOfNat b h 0 = s := by
  let bits : BitString (3 * b - 1) := fun k =>
    if hk : k.val < b + b - 1 then s.1 ⟨k.val, hk⟩
    else s.2 ⟨k.val - (b + b - 1), by omega⟩
  refine ⟨natOfBits bits, natOfBits_lt bits, Prod.ext (funext fun t => ?_) (funext fun i => ?_)⟩
  · simp only [hashSeedOfNat, zero_add]
    have ht : t.val < 3 * b - 1 := by omega
    rw [show (t : ℕ) = (⟨t.val, ht⟩ : Fin (3 * b - 1)).val from rfl, testBit_natOfBits bits]
    simp only [bits, t.isLt, ↓reduceDIte, Fin.eta]
  · simp only [hashSeedOfNat, zero_add]
    have hi : b + b - 1 + i.val < 3 * b - 1 := by omega
    rw [show b + b - 1 + (i : ℕ) = (⟨b + b - 1 + i.val, hi⟩ : Fin (3 * b - 1)).val from rfl,
      testBit_natOfBits bits]
    have hnot : ¬ b + b - 1 + i.val < b + b - 1 := by omega
    simp only [bits, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem transCount_eq_card_bitString {N : ℕ} (step : Fin N → Bool → Fin N)
    {b : ℕ} (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v =
      (Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).card := by
  have hwalk (n : Fin (2 ^ b)) :
      walkOfSeeds step b hs (natOfBits (finBitEquiv b n)) u = walkOfSeeds step b hs n.val u := by
    have heq : natOfBits (finBitEquiv b n) = n.val :=
      congrArg Fin.val ((finBitEquiv b).left_inv n)
    rw [heq]
  have h1 : transCount step b hs u v =
      (Finset.univ.filter fun n : Fin (2 ^ b) => walkOfSeeds step b hs n.val u = v).card := by
    unfold transCount
    have hmap : (Finset.range (2 ^ b)).filter (fun x => walkOfSeeds step b hs x u = v) =
        (Finset.univ.filter fun n : Fin (2 ^ b) => walkOfSeeds step b hs n.val u = v).map
          Fin.valEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨n, h, heq⟩ => heq ▸ ⟨n.isLt, h⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, ← hmap]
    simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]
  rw [h1]
  refine Finset.card_bij (fun n _ => finBitEquiv b n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    rwa [hwalk n]
  · intro n₁ _ n₂ _ h; exact (finBitEquiv b).injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(finBitEquiv b).symm x, ?_, (finBitEquiv b).apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hwalk, (finBitEquiv b).apply_symm_apply]

private theorem transMat_eq_dens {N : ℕ} (step : Fin N → Bool → Fin N) {b : ℕ} (_hb : 1 ≤ b)
    (hs : List ℕ) (u v : Fin N) :
    transMat step b hs u v =
      ((Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).dens : ℝ) := by
  rw [transMat, transCount_eq_card_bitString step, Finset.dens, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem transMat_nonneg {N : ℕ} (step : Fin N → Bool → Fin N) (b : ℕ) (hs : List ℕ)
    (u v : Fin N) : 0 ≤ transMat step b hs u v := by
  unfold transMat; positivity

private theorem sum_transMat {N : ℕ} (step : Fin N → Bool → Fin N) {b : ℕ} (hb : 1 ≤ b)
    (hs : List ℕ) (u : Fin N) : ∑ v : Fin N, transMat step b hs u v = 1 := by
  simp_rw [transMat_eq_dens step hb]
  rw [← Fintype.expect_const (a := (1 : ℝ)) (ι := BitString b)]
  simp only [← Fintype.expect_boole]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem stepMat_nonneg {N : ℕ} (step : Fin N → Bool → Fin N) (u v : Fin N) :
    0 ≤ stepMat step u v := by
  unfold stepMat; positivity

private theorem sum_stepMat {N : ℕ} (step : Fin N → Bool → Fin N) (u : Fin N) :
    ∑ v : Fin N, stepMat step u v = 1 := by
  simp only [stepMat, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  norm_num

private theorem transMat_nil {N : ℕ} (step : Fin N → Bool → Fin N) {b : ℕ} (hb : 1 ≤ b)
    (u v : Fin N) : transMat step b [] u v = stepMat step u v := by
  rw [transMat_eq_dens step hb, ← Fintype.expect_boole]
  have hwalk (x : BitString b) :
      walkOfSeeds step b [] (natOfBits x) u = step u (x ⟨0, hb⟩) := by
    rw [walkOfSeeds_nil]
    have hbit : (natOfBits x).testBit 0 = x ⟨0, hb⟩ := testBit_natOfBits x ⟨0, hb⟩
    rw [hbit]
  simp_rw [hwalk]
  let e : BitString b ≃ Bool × BitString (b - 1) :=
    { toFun := fun x => (x ⟨0, hb⟩, fun i => x ⟨i.val + 1, by omega⟩)
      invFun := fun p j => if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun x => funext fun j => by
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext hj.symm
        · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, y⟩ => Prod.ext (by simp only [↓reduceDIte])
        (funext fun i => by simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]) }
  rw [Fintype.expect_equiv e
    (fun x : BitString b => if step u (x ⟨0, hb⟩) = v then (1 : ℝ) else 0)
    (fun p : Bool × BitString (b - 1) => if step u p.1 = v then (1 : ℝ) else 0) (fun _ => rfl),
    Fintype.expect_prod_type]
  simp only [Fintype.expect_bool, stepMat]
  have hc (a : ℝ) : (𝔼 _i : BitString (b - 1), a) = a := Fintype.expect_const a
  by_cases hF : step u false = v <;> by_cases hT : step u true = v <;>
    simp only [hF, hT, ↓reduceIte] <;>
    (congr 1; congr 1; exact hc _; exact hc _)

/-- Cast of `Nat.dist` to `ℝ` equals the absolute value of the difference. -/
private theorem nat_cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rw [Nat.dist]
  rcases le_total a b with h | h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub,
      Nat.cast_sub h]
  · have hr : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, abs_of_nonneg (sub_nonneg.mpr hr), Nat.cast_sub h]

/-- Expected row-`ℓ¹` squaring discrepancy over uniform Toeplitz seeds for a fixed row `u`. -/
private theorem expect_squaring_err_row_le {N b : ℕ} (A : Fin N → Fin N → Finset (BitString b))
    (hAsum : ∀ u, ∑ w : Fin N, ((A u w).dens : ℝ) = 1) (u : Fin N) :
    𝔼 s : (Fin (b + b - 1) → Bool) × BitString b,
      ∑ v : Fin N,
        |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
            x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
          ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| ≤
      (N : ℝ) / √(Fintype.card (BitString b)) := by
  have hcs_row (w : Fin N) : ∑ v : Fin N, √((A w v).dens : ℝ) ≤ √(N : ℝ) := by
    have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Fin N => zero_le_one)
      (fun v => (by positivity : (0 : ℝ) ≤ ((A w v).dens : ℝ)))
    simpa only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_fin, hAsum w] using hcs
  have hfilt (s : (Fin (b + b - 1) → Bool) × BitString b) (w v : Fin N) :
      (Finset.univ.filter fun x : BitString b => x ∈ A u w ∧ toeplitzHash s x ∈ A w v) =
        (A u w).filter (fun x => toeplitzHash s x ∈ A w v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc 𝔼 s, ∑ v, |∑ w,
        ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
        ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)|
      ≤ 𝔼 s, ∑ v, ∑ w, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := by
        refine Finset.expect_le_expect fun s _ => Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_sub_distrib]
        simp_rw [hfilt s]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w, ∑ v, 𝔼 s, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := by
        simp only [Finset.expect_sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ w, ∑ v, √(((A u w).dens : ℝ) * ((A w v).dens : ℝ) / Fintype.card (BitString b)) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ =>
          isPairwiseIndependentHash_toeplitzHash_bool.expect_abs_dens_filter_apply_mem_sub_le
            (A u w) (A w v)
    _ = (∑ w, √((A u w).dens : ℝ) * ∑ v, √((A w v).dens : ℝ)) /
          √(Fintype.card (BitString b)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    _ ≤ (∑ w, √((A u w).dens : ℝ) * √(N : ℝ)) / √(Fintype.card (BitString b)) := by
        gcongr with w _; exact hcs_row w
    _ ≤ (√(N : ℝ) * √(N : ℝ)) / √(Fintype.card (BitString b)) := by
        rw [← Finset.sum_mul]; gcongr; exact hcs_row u
    _ = (N : ℝ) / √(Fintype.card (BitString b)) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- On a nonempty finite type, some element attains at most the uniform expectation. -/
private theorem exists_le_expect {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ x : ι, f x ≤ 𝔼 y, f y := by
  by_contra h
  push Not at h
  have hlt : 𝔼 _ : ι, 𝔼 y, f y < 𝔼 x : ι, f x := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    exact div_lt_div_of_pos_right
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => by
        simpa only [Finset.expect_eq_sum_div_card] using h x)
      (Nat.cast_pos.mpr Finset.univ_nonempty.card_pos)
  rw [Fintype.expect_const] at hlt
  exact lt_irrefl _ hlt

/-- `walkOfSeeds` at `(h :: hs)` splits through `toeplitzHash s x` when
`hashSeedOfNat b h 0 = s`. -/
private theorem walkOfSeeds_cons_natOfBits {N b : ℕ} (hb : 1 ≤ b) (step : Fin N → Bool → Fin N)
    (hs : List ℕ) {s : (Fin (b + b - 1) → Bool) × BitString b} {h : ℕ}
    (hh_eq : hashSeedOfNat b h 0 = s) (x : BitString b) (u : Fin N) :
    walkOfSeeds step b (h :: hs) (natOfBits x) u =
      walkOfSeeds step b hs (natOfBits (toeplitzHash s x))
        (walkOfSeeds step b hs (natOfBits x) u) := by
  rw [walkOfSeeds_cons]
  have hlow : ∀ i : Fin b,
      (toeplitzHashNat b h 0 (natOfBits x)).testBit i =
        (natOfBits (toeplitzHash s x)).testBit i := fun i => by
    rw [testBit_toeplitzHashNat, testBit_natOfBits, hh_eq]
    congr 1; funext j; exact testBit_natOfBits x j
  have hlow_blk : ∀ (l : List ℕ) (k y₁ y₂ r : ℕ),
      (∀ i : Fin b, y₁.testBit i = y₂.testBit i) →
      ∀ i : Fin b,
        ((l.foldl (fun p h' =>
          (p.1 - 1, if r.testBit (p.1 - 1) then toeplitzHashNat b h' 0 p.2 else p.2))
          (k, y₁)).2).testBit i =
        ((l.foldl (fun p h' =>
          (p.1 - 1, if r.testBit (p.1 - 1) then toeplitzHashNat b h' 0 p.2 else p.2))
          (k, y₂)).2).testBit i := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hy i; exact hy i
    | cons h' l ih =>
      intro k y₁ y₂ r hy
      simp only [List.foldl_cons]
      split_ifs
      · refine ih (k - 1) _ _ r fun i => ?_
        rw [testBit_toeplitzHashNat, testBit_toeplitzHashNat,
          show (fun j : Fin b => y₁.testBit j) = (fun j : Fin b => y₂.testBit j) from funext hy]
      · exact ih (k - 1) y₁ y₂ r hy
  unfold walkOfSeeds
  suffices ∀ (rs : List ℕ) (q : Fin N),
      rs.foldl (fun q r =>
        step q ((blockOfSeeds b hs (toeplitzHashNat b h 0 (natOfBits x)) r).testBit 0)) q =
      rs.foldl (fun q r =>
        step q ((blockOfSeeds b hs (natOfBits (toeplitzHash s x)) r).testBit 0)) q from this _ _
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro q
    simp only [List.foldl_cons]
    rw [show (blockOfSeeds b hs (toeplitzHashNat b h 0 (natOfBits x)) r).testBit 0 =
        (blockOfSeeds b hs (natOfBits (toeplitzHash s x)) r).testBit 0 from
        hlow_blk hs hs.length _ _ r hlow ⟨0, hb⟩]
    exact ih _

/-- **Per-level deterministic hash existence (Nisan 1994)**: for even block width `b = 2 * half`
(`1 ≤ half`), there exists a packed Toeplitz seed `h < 2 ^ (3 * b - 1)` whose exact total `ℓ¹`
squaring discrepancy over all `(u, v) ∈ (Fin N)²` is at most `N² / 2 ^ half`. -/
private theorem exists_lt_two_pow_squaringErrNat_le {N : ℕ} (step : Fin N → Bool → Fin N)
    {half : ℕ} (hhalf : 1 ≤ half) (hs : List ℕ) :
    ∃ h < 2 ^ (3 * (2 * half) - 1),
      (squaringErrNat step (2 * half) hs h : ℝ) / ((2 : ℝ) ^ (2 * half)) ^ 2 ≤
        (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
  set b := 2 * half
  have hb : 1 ≤ b := by omega
  let A (u v : Fin N) : Finset (BitString b) :=
    Finset.univ.filter fun x => walkOfSeeds step b hs (natOfBits x) u = v
  have hAdens (u v : Fin N) : ((A u v).dens : ℝ) = transMat step b hs u v :=
    (transMat_eq_dens step hb hs u v).symm
  have hAsum (u : Fin N) : ∑ w : Fin N, ((A u w).dens : ℝ) = 1 := by
    simp_rw [hAdens]; exact sum_transMat step hb hs u
  let errOfSeed (s : (Fin (b + b - 1) → Bool) × BitString b) : ℝ :=
    ∑ u : Fin N, ∑ v : Fin N,
      |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
          x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
        ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)|
  have hexp_tot : 𝔼 s : (Fin (b + b - 1) → Bool) × BitString b, errOfSeed s ≤
      (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
    have hsqrt : √(Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ half := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ b = ((2 : ℝ) ^ half) ^ 2 by dsimp only [b]; rw [← pow_mul, mul_comm]]
      exact Real.sqrt_sq (by positivity)
    calc 𝔼 s, errOfSeed s
        = ∑ u : Fin N, 𝔼 s, ∑ v : Fin N,
            |∑ w, ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
              ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _u : Fin N, (N : ℝ) / √(Fintype.card (BitString b)) :=
          Finset.sum_le_sum fun u _ => expect_squaring_err_row_le A hAsum u
      _ = (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsqrt, sq,
            mul_div_assoc]
  obtain ⟨s, hs_le⟩ := exists_le_expect errOfSeed
  obtain ⟨h, hh_lt, hh_eq⟩ := exists_nat_hashSeedOfNat hb s
  refine ⟨h, hh_lt, (le_of_eq ?_).trans (hs_le.trans hexp_tot)⟩
  have hcons_dens (u v : Fin N) :
      transMat step b (h :: hs) u v =
        ∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
          x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) := by
    rw [transMat_eq_dens step hb]
    simp only [← Fintype.expect_boole]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [walkOfSeeds_cons_natOfBits hb step hs hh_eq x u]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ite_and, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  unfold squaringErrNat errOfSeed
  simp only [Nat.cast_sum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [← hcons_dens u v]
  simp_rw [hAdens]
  rw [nat_cast_dist, ← abs_of_pos (pow_pos h2b_pos 2), ← abs_div]
  congr 1
  simp only [transMat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  rw [sub_div, sq]
  congr 1
  · field_simp
  · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w _ => ?_; field_simp

/-- Row-`ℓ¹` telescoping for stochastic matrices: squaring doubles the row-`ℓ¹` error. -/
private theorem rowL1_sq_sub_le {N : ℕ} (A B : Fin N → Fin N → ℝ)
    (hA0 : ∀ u v, 0 ≤ A u v) (hA1 : ∀ u, ∑ v, A u v = 1)
    (hB0 : ∀ u v, 0 ≤ B u v) (hB1 : ∀ u, ∑ v, B u v = 1)
    {δ : ℝ} (hδ : ∀ u, ∑ v, |A u v - B u v| ≤ δ) (u : Fin N) :
    ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v| ≤ 2 * δ := by
  have hsplit (v : Fin N) :
      ∑ w, A u w * A w v - ∑ w, B u w * B w v =
        ∑ w, (A u w - B u w) * A w v + ∑ w, B u w * (A w v - B w v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  calc ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v|
      ≤ ∑ v, (∑ w, |A u w - B u w| * A w v + ∑ w, B u w * |A w v - B w v|) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hsplit v]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hA0 w v)])
        · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hB0 u w)])
    _ = (∑ w, |A u w - B u w| * ∑ v, A w v) + (∑ w, B u w * ∑ v, |A w v - B w v|) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun v w => B u w * _)]
        congr 1
        · exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
        · exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · simp_rw [hA1, mul_one]; exact hδ u
        · calc ∑ w, B u w * ∑ v, |A w v - B w v|
              ≤ ∑ w, B u w * δ := Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_left (hδ w) (hB0 u w)
            _ = δ := by rw [← Finset.sum_mul, hB1 u, one_mul]
    _ = 2 * δ := by ring

/-- Exact `t`-step walk probability matrix `stepMatPow step t u v`. -/
private noncomputable def stepMatPow {N : ℕ} (step : Fin N → Bool → Fin N) :
    ℕ → Fin N → Fin N → ℝ
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v => ∑ w, stepMatPow step t u w * stepMat step w v

private theorem stepMatPow_add {N : ℕ} (step : Fin N → Bool → Fin N) (a b : ℕ) (u v : Fin N) :
    stepMatPow step (a + b) u v = ∑ w, stepMatPow step a u w * stepMatPow step b w v := by
  induction b generalizing v with
  | zero => simp only [Nat.add_zero, stepMatPow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | succ b ih =>
    rw [← Nat.add_assoc, stepMatPow]
    simp_rw [ih, stepMatPow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => mul_assoc ..

private theorem stepMatPow_nonneg {N : ℕ} (step : Fin N → Bool → Fin N) (t : ℕ) (u v : Fin N) :
    0 ≤ stepMatPow step t u v := by
  induction t generalizing v with
  | zero => simp only [stepMatPow]; positivity
  | succ t ih => exact Finset.sum_nonneg fun w _ => mul_nonneg (ih w) (stepMat_nonneg step w v)

private theorem sum_stepMatPow {N : ℕ} (step : Fin N → Bool → Fin N) (t : ℕ) (u : Fin N) :
    ∑ v, stepMatPow step t u v = 1 := by
  induction t with
  | zero => simp only [stepMatPow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ t ih =>
    simp_rw [stepMatPow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stepMat, mul_one]
    exact ih

private theorem stepMatPow_one {N : ℕ} (step : Fin N → Bool → Fin N) (u v : Fin N) :
    stepMatPow step 1 u v = stepMat step u v := by
  simp only [stepMatPow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Inductive `ℓ¹` telescoping across a sequence of good seeds `hs`. -/
private theorem rowL1_transMat_sub_stepMatPow_le {N : ℕ} (step : Fin N → Bool → Fin N)
    {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ hs : List ℕ,
      (∀ (j : ℕ) (hj : j < hs.length),
        (squaringErrNat step b (hs.drop (j + 1)) hs[j] : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε) →
      ∀ u : Fin N, ∑ v : Fin N,
        |transMat step b hs u v - stepMatPow step (2 ^ hs.length) u v| ≤
          ((2 : ℝ) ^ hs.length - 1) * ε
  | [], _, u => by
    simp only [List.length_nil, pow_zero, stepMatPow_one, transMat_nil step hb, sub_self, abs_zero,
      Finset.sum_const_zero, zero_mul, le_refl]
  | h :: hs, hgood, u => by
    have htail : ∀ (j : ℕ) (hj : j < hs.length),
        (squaringErrNat step b (hs.drop (j + 1)) hs[j] : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε := by
      intro j hj
      simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
        hgood (j + 1) (Nat.succ_lt_succ hj)
    have hih := rowL1_transMat_sub_stepMatPow_le step hb hε hs htail
    have hhead : (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε := by
      simpa only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] using
        hgood 0 (Nat.succ_pos _)
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hhead_row : ∑ v : Fin N,
        |transMat step b (h :: hs) u v -
          ∑ w, transMat step b hs u w * transMat step b hs w v| ≤ ε := by
      have hterm (u' v' : Fin N) :
          |transMat step b (h :: hs) u' v' -
            ∑ w, transMat step b hs u' w * transMat step b hs w v'| =
          ((Nat.dist (2 ^ b * transCount step b (h :: hs) u' v')
            (∑ w, transCount step b hs u' w * transCount step b hs w v') : ℕ) : ℝ) /
              ((2 : ℝ) ^ b) ^ 2 := by
        rw [nat_cast_dist, ← abs_of_pos (pow_pos h2b_pos 2), ← abs_div]
        congr 1
        simp only [transMat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
        rw [sub_div, sq]
        congr 1
        · field_simp
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun w _ => ?_
          field_simp
      calc ∑ v, |transMat step b (h :: hs) u v -
              ∑ w, transMat step b hs u w * transMat step b hs w v|
          ≤ ∑ u', ∑ v, |transMat step b (h :: hs) u' v -
              ∑ w, transMat step b hs u' w * transMat step b hs w v| :=
            Finset.single_le_sum
              (f := fun u' => ∑ v, |transMat step b (h :: hs) u' v -
                ∑ w, transMat step b hs u' w * transMat step b hs w v|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        _ = (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 := by
            unfold squaringErrNat; push_cast
            simp_rw [Finset.sum_div, hterm]
        _ ≤ ε := hhead
    have hsq := rowL1_sq_sub_le (transMat step b hs) (stepMatPow step (2 ^ hs.length))
      (transMat_nonneg step b hs) (sum_transMat step hb hs)
      (stepMatPow_nonneg step _) (sum_stepMatPow step _) hih u
    rw [List.length_cons, pow_succ, mul_two]
    calc ∑ v, |transMat step b (h :: hs) u v - stepMatPow step (2 ^ hs.length + 2 ^ hs.length) u v|
        ≤ ∑ v, |transMat step b (h :: hs) u v -
              ∑ w, transMat step b hs u w * transMat step b hs w v| +
          ∑ v, |∑ w, transMat step b hs u w * transMat step b hs w v -
              ∑ w, stepMatPow step (2 ^ hs.length) u w * stepMatPow step (2 ^ hs.length) w v| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [stepMatPow_add]
          exact abs_sub_le _ _ _
      _ ≤ ε + 2 * (((2 : ℝ) ^ hs.length - 1) * ε) := add_le_add hhead_row hsq
      _ = ((2 : ℝ) ^ (hs.length + 1) - 1) * ε := by rw [pow_succ]; ring
      _ = ((2 : ℝ) ^ (2 ^ hs.length + 2 ^ hs.length |> fun _ => hs.length + 1) - 1) * ε := rfl

/-- Inductive counting step for `stepMatPow_eq_card_coins` via splitting the last coin. -/
private theorem card_foldl_succ_eq_sum {N : ℕ} (step : Fin N → Bool → Fin N)
    (t : ℕ) (u v : Fin N) :
    (Finset.univ.filter fun cs : Fin (t + 1) → Bool => (List.ofFn cs).foldl step u = v).card =
      ∑ w : Fin N,
        (Finset.univ.filter fun cs : Fin t → Bool => (List.ofFn cs).foldl step u = w).card *
          ((if step w false = v then 1 else 0) + (if step w true = v then 1 else 0)) := by
  have hstep (cs : Fin t → Bool) (b : Bool) :
      (List.ofFn (Fin.snoc cs b)).foldl step u = step ((List.ofFn cs).foldl step u) b := by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
  have hbij : (Finset.univ.filter fun cs : Fin (t + 1) → Bool =>
      (List.ofFn cs).foldl step u = v).card =
      ((Finset.univ : Finset (Fin t → Bool)).biUnion fun cs =>
        ((Finset.univ : Finset Bool).filter (fun b => step ((List.ofFn cs).foldl step u) b = v)).map
          ⟨fun b => (cs, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
    refine Finset.card_bij (fun cs _ => (Fin.init cs, cs (Fin.last t))) ?_ ?_ ?_
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map] at hcs ⊢
      refine ⟨Fin.init cs, cs (Fin.last t), ?_, rfl⟩
      have := hstep (Fin.init cs) (cs (Fin.last t))
      rw [Fin.snoc_init_self] at this
      rwa [← this]
    · intro a _ b _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, h1, h2]
    · rintro ⟨cs, b⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
        true_and] at hp
      obtain ⟨_, _, hb', rfl, rfl⟩ := hp
      exact ⟨Fin.snoc cs b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep, hb'],
        Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])⟩
  rw [hbij, Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun p hx hy => by
    simp only [Finset.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; exact hxy (Prod.mk.inj h).1.symm)]
  simp_rw [Finset.card_map, Finset.card_filter, Fintype.sum_bool,
    add_comm (if step _ true = v then 1 else 0)]
  have hf (cs : Fin t → Bool) :
      ((if step ((List.ofFn cs).foldl step u) false = v then 1 else 0) +
        (if step ((List.ofFn cs).foldl step u) true = v then 1 else 0)) =
      ∑ w : Fin N, if (List.ofFn cs).foldl step u = w then
        ((if step w false = v then 1 else 0) + (if step w true = v then 1 else 0)) else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.card_filter]

private theorem stepMatPow_eq_card_coins {N : ℕ} (step : Fin N → Bool → Fin N)
    (t : ℕ) (u v : Fin N) :
    stepMatPow step t u v =
      ((Finset.univ.filter fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl step u = v).card : ℝ) / (2 : ℝ) ^ t := by
  induction t generalizing v with
  | zero =>
    simp only [stepMatPow, pow_zero, div_one]
    have hcard : (Finset.univ.filter fun cs : Fin 0 → Bool =>
        (List.ofFn cs).foldl step u = v).card = if u = v then 1 else 0 := by
      simp only [List.ofFn_zero, List.foldl_nil]
      split_ifs with h
      · simp only [h, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          pow_zero]
      · simp only [h, Finset.filter_false, Finset.card_empty]
    rw [hcard]; split_ifs <;> simp
  | succ t ih =>
    rw [stepMatPow]
    simp_rw [ih, stepMat]
    have hsplit : ((Finset.univ.filter fun cs : Fin (t + 1) → Bool =>
        (List.ofFn cs).foldl step u = v).card : ℝ) =
        ∑ w : Fin N,
          ((Finset.univ.filter fun cs : Fin t → Bool => (List.ofFn cs).foldl step u = w).card : ℝ) *
            ((if step w false = v then (1 : ℝ) else 0) +
              (if step w true = v then (1 : ℝ) else 0)) := by
      exact_mod_cast card_foldl_succ_eq_sum step t u v
    rw [hsplit, pow_succ, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end Combinatorics

/-! ### 3. Compact coin successor and acceptance probability equivalence -/

section CoinStep

open MultiTapePTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-- Total 1-step transition on `Fin (vertexBound (radix D w.length))` for input `w`. -/
private noncomputable def compactCoinStep (M : MultiTapePTM k Bool State) (D : ℕ) (w : List Bool)
    (u : Fin (vertexBound (k := k) (radix D w.length))) (bit : Bool) :
    Fin (vertexBound (k := k) (radix D w.length)) :=
  ⟨coinSuccID M (radix D w.length) w.length u.val
      w[queryIndex (k := k) (radix D w.length) u.val]? bit,
    coinSuccID_lt M (radix_pos D w.length) _ _ _ _⟩

private theorem foldl_compactCoinStep_eq_vertexID (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (cs : List Bool) :
    let D := radixExponent State c
    let B := radix D w.length
    let u₀ : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    (cs.foldl (compactCoinStep M D w) u₀).val =
      vertexID B (cs.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  dsimp only
  set D := radixExponent State c
  set B := radix D w.length
  suffices ∀ (l : List Bool) (v : FiniteCfg k Bool State)
      (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v),
      (l.foldl (compactCoinStep M D w)
        ⟨vertexID B v, vertexID_lt (fits_of_runsInSpace c hs hreach)⟩).val =
        vertexID B (l.foldl M.viewCoinStep v) by
    have h0 := this cs (M.toNTM.initView w) .refl
    have hu : (⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩ : Fin (vertexBound (k := k) B)) =
      ⟨vertexID B (M.toNTM.initView w), vertexID_lt (fits_of_runsInSpace c hs .refl)⟩ :=
      Fin.ext (vertexID_init M.toNTM B w).symm
    rw [hu]; exact h0
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons bit l ih =>
    intro v hreach
    have hreach' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
        (M.viewCoinStep v bit) :=
      hreach.tail (M.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    have hfitA := fits_of_runsInSpace c hs hreach
    have hfitB := fits_of_runsInSpace c hs hreach'
    have hinput : v.input = w := input_of_reachable hreach
    have hstep_eq : compactCoinStep M D w
        ⟨vertexID B v, vertexID_lt hfitA⟩ bit =
        ⟨vertexID B (M.viewCoinStep v bit), vertexID_lt hfitB⟩ := by
      apply Fin.ext
      change coinSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? bit = _
      cases hinput
      exact coinSuccID_vertexID M bit hfitA hfitB
    simp only [List.foldl_cons, hstep_eq]
    exact ih (M.viewCoinStep v bit) hreach'

/-- Fiber-sum identity: summing fiber cardinalities over `P v` counts `x` with `P (f x)`. -/
private theorem sum_filter_eq_card_filter_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (P : β → Bool) :
    ∑ v : β, (if P v = true then (Finset.univ.filter fun x : α => f x = v).card else 0) =
      (Finset.univ.filter fun x : α => P (f x) = true).card := by
  simp_rw [Finset.card_filter]
  have hite (v : β) :
      (if P v = true then ∑ x : α, if f x = v then 1 else 0 else 0) =
        ∑ x : α, if f x = v ∧ P v = true then 1 else 0 := by
    split_ifs with hb
    · simp only [hb, and_true]
    · simp [hb]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype State] in
/-- Any coin replay from `initView w` stays reachable under `M.toNTM.ViewStep`. -/
private theorem foldl_viewCoinStep_reachable (M : MultiTapePTM k Bool State) (w l : List Bool) :
    Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
      (l.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  suffices ∀ (l' : List Bool) (v : FiniteCfg k Bool State),
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (l'.foldl M.viewCoinStep v) from
    this l _ .refl
  intro l'
  induction l' with
  | nil => intro _ hv; exact hv
  | cons b' t' iht => intro v hv; exact iht _ (hv.tail (M.viewStep_toNTM_iff.mpr ⟨b', rfl⟩))

private theorem sum_bad_stepMatPow_eq_acceptCoins_div (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (t : ℕ) :
    let D := radixExponent State c
    let B := radix D w.length
    let u₀ : Fin (vertexBound (k := k) B) :=
      ⟨startID M.toNTM B, by
        rw [← vertexID_init M.toNTM B w]
        exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
    ∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          stepMatPow (compactCoinStep M D w) t u₀ v else 0) =
      (M.acceptCoins w t : ℝ) / (2 : ℝ) ^ t := by
  classical
  dsimp only
  set D := radixExponent State c
  set B := radix D w.length
  let u₀ : Fin (vertexBound (k := k) B) :=
    ⟨startID M.toNTM B, by
      rw [← vertexID_init M.toNTM B w]
      exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩
  simp_rw [stepMatPow_eq_card_coins]
  have hsum_nat :
      ∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          (Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card else 0) =
      M.acceptCoins w t := by
    rw [MultiTapePTM.acceptCoins,
      sum_filter_eq_card_filter_comp (fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl (compactCoinStep M D w) u₀)
        (fun v => bad (k := k) (State := State) B w.length v.val)]
    refine congrArg Finset.card (Finset.filter_congr fun cs _ => ?_)
    rw [foldl_compactCoinStep_eq_vertexID M c hs (List.ofFn cs)]
    have hreach := foldl_viewCoinStep_reachable M w (List.ofFn cs)
    have hfit := fits_of_runsInSpace c hs hreach
    have hlen : ((List.ofFn cs).foldl M.viewCoinStep (M.toNTM.initView w)).input.length =
        w.length := congrArg List.length (input_of_reachable hreach)
    have hbad := bad_vertexID hfit
    rw [hlen] at hbad
    rw [hbad]
    exact (MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep (machine := M)
      (input := w) (coins := List.ofFn cs)).symm
  have hcast :
      (∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          ((Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card : ℝ) / (2 : ℝ) ^ t
        else 0)) =
      ((∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          (Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card else 0) : ℕ) : ℝ) /
        (2 : ℝ) ^ t := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hcast, hsum_nat]

end CoinStep

/-! ### 4. Flat `QueryMachine` for Nisan (1994) (`O(log² m)` space, `poly(m)` time) -/

section FlatQueryMachine

/-- Fixed `O(log m)`-bit parameters computed once from the input length `m`. -/
private structure NisanParams where
  m : ℕ
  B : ℕ
  N : ℕ
  u0 : ℕ
  dLvl : ℕ
  twoPowDLvl : ℕ
  b : ℕ
  twoPowB : ℕ
  twoPow2B : ℕ
  twoPow3B1 : ℕ

private enc_structure encNisanParams : NisanParams where
  m : encNat, B : encNat, N : encNat, u0 : encNat, dLvl : encNat, twoPowDLvl : encNat,
  b : encNat, twoPowB : encNat, twoPow2B : encNat, twoPow3B1 : encNat

/-- All `O(log m)`-bit mutable loop scalars (kept separate from the `O(log² m)`-bit seed list
`hs`, so the entire scalar transition runs in `O(log m)` space and hence `poly(m)` time). -/
private structure NisanScalars where
  p : NisanParams
  lvl : ℕ
  twoPowLvl : ℕ
  hCand : ℕ
  q1 : ℕ
  q3 : ℕ
  q2 : ℕ
  totalErr : ℕ
  sumProd : ℕ
  cnt1 : ℕ
  phase : ℕ
  x : ℕ
  accCnt : ℕ
  r : ℕ
  cur : ℕ

private enc_structure encNisanScalars : NisanScalars where
  p : encNisanParams, lvl : encNat, twoPowLvl : encNat, hCand : encNat, q1 : encNat, q3 : encNat,
  q2 : encNat, totalErr : encNat, sumProd : encNat, cnt1 : encNat, phase : encNat, x : encNat,
  accCnt : encNat, r : encNat, cur : encNat

/-- Full state of Nisan's flat `QueryMachine`: the `O(log² m)`-bit list of chosen Toeplitz seeds
`hs` and the `O(log m)`-bit scalar registers `sc`. -/
@[ext]
private structure NisanState where
  hs : List ℕ
  sc : NisanScalars

private enc_structure encNisanState : NisanState where
  hs : (encList encNat), sc : encNisanScalars

private noncomputable def mkNisanParams (k : ℕ) {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d m : ℕ) : NisanParams :=
  let ℓ := Nat.log2 m
  let B := radix D m
  let N := vertexBound (k := k) B
  let u0 := startID M.toNTM B
  let dLvl := d * (ℓ + 2) + 1
  let logN := D * Fintype.card (Register k) * (ℓ + 2)
  let b := 2 * (2 * logN + dLvl + 3)
  ⟨m, B, N, u0, dLvl, 2 ^ dLvl, b, 2 ^ b, 2 ^ (2 * b), 2 ^ (3 * b - 1)⟩

private noncomputable def mkNisanStart (k : ℕ) {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d m : ℕ) : NisanState :=
  ⟨[], ⟨mkNisanParams k M D d m, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Active walk length in `NisanScalars`: `2 * twoPowLvl` in phase `2`, `twoPowLvl` otherwise. -/
private def walkLenOf (sc : NisanScalars) : ℕ :=
  if sc.phase = 2 then sc.twoPowLvl + sc.twoPowLvl else sc.twoPowLvl

/-- Active walk start vertex in `NisanScalars`. -/
private def startVertexOf (sc : NisanScalars) : ℕ :=
  if sc.phase = 0 then sc.q1
  else if sc.phase = 1 then sc.q2
  else if sc.phase = 2 then sc.q1
  else sc.p.u0

/-- Active walk hit predicate on `sc.cur`. -/
private noncomputable def walkHitOf (k : ℕ) {State : Type} [Fintype State]
    (sc : NisanScalars) : Bool :=
  if sc.phase = 0 then decide (sc.cur = sc.q2)
  else if sc.phase = 1 then decide (sc.cur = sc.q3)
  else if sc.phase = 2 then decide (sc.cur = sc.q3)
  else bad (k := k) (State := State) sc.p.B sc.p.m sc.cur

/-- Arguments of the `O(log² m)`-space coin generator `coinBit`. -/
private structure CoinArgs where
  b : ℕ
  lvl : ℕ
  hCand : ℕ
  phase : ℕ
  x : ℕ
  r : ℕ

private enc_structure encCoinArgs : CoinArgs where
  b : encNat, lvl : encNat, hCand : encNat, phase : encNat, x : encNat, r : encNat

/-- Evaluates the coin bit needed by the current walk step `(r, x)` from `hs` and `CoinArgs`. -/
private def coinBit (hs : List ℕ) (a : CoinArgs) : Bool :=
  let y0 := if a.phase = 2 then
      if a.r.testBit a.lvl then toeplitzHashNat a.b a.hCand 0 a.x else a.x
    else a.x
  let blk := (hs.foldl (fun p h =>
    (p.1 - 1, if a.r.testBit (p.1 - 1) then toeplitzHashNat a.b h 0 p.2 else p.2))
    (a.lvl, y0)).2
  blk.testBit 0

private theorem coinBit_eq_blockOfSeeds (hs : List ℕ) (a : CoinArgs) (hlvl : a.lvl = hs.length)
    (hr : a.r < 2 ^ (if a.phase = 2 then hs.length + 1 else hs.length)) :
    coinBit hs a =
      (blockOfSeeds a.b (if a.phase = 2 then a.hCand :: hs else hs) a.x a.r).testBit 0 := by
  unfold coinBit
  by_cases hp : a.phase = 2
  · simp only [hp, ↓reduceIte, hlvl] at hr ⊢
    by_cases hlt : a.r < 2 ^ hs.length
    · rw [Nat.testBit_lt_two_pow hlt, blockOfSeeds_cons_lt _ _ _ _ _ hlt]
      rfl
    · have hr' : a.r - 2 ^ hs.length < 2 ^ hs.length := by
        rw [pow_succ, mul_two] at hr; omega
      have heq : a.r = 2 ^ hs.length + (a.r - 2 ^ hs.length) := by omega
      have htop : a.r.testBit hs.length = true := by
        rw [heq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr', Bool.not_false]
      rw [htop]
      simp only [↓reduceIte]
      have hlow : ∀ j < hs.length, a.r.testBit j = (a.r - 2 ^ hs.length).testBit j := fun j hj => by
        conv_lhs => rw [heq]
        exact Nat.testBit_two_pow_add_gt hj _
      conv_rhs => rw [heq, blockOfSeeds_cons_add _ _ _ _ _ hr']
      exact congrArg (·.testBit 0)
        (blockOfSeeds_congr_testBit a.b hs (toeplitzHashNat a.b a.hCand 0 a.x)
          a.r (a.r - 2 ^ hs.length) hlow)
  · simp only [hp, ↓reduceIte, hlvl]
    rfl

/-- Pure scalar transition `(sc, sym, coin) ↦ (sc', doPrependHCand)` on `O(log m)`-bit scalars. -/
private noncomputable def scalarNext {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (q : NisanScalars × Option Bool × Bool) :
    NisanScalars × Bool :=
  let sc := q.1
  let sym := q.2.1
  let coin := q.2.2
  if 4 ≤ sc.phase then (sc, false)
  else if sc.x < sc.p.twoPowB then
    if sc.r < walkLenOf sc then
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
        sc.cnt1, sc.phase, sc.x, sc.accCnt, sc.r + 1,
        MultiTapePTM.ConfigurationGraph.coinSuccID M sc.p.B sc.p.m sc.cur sym coin⟩, false)
    else
      let newAcc := if walkHitOf k (State := State) sc then sc.accCnt + 1 else sc.accCnt
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
        sc.cnt1, sc.phase, sc.x + 1, newAcc, 0, startVertexOf sc⟩, false)
  else if sc.phase = 0 then
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
      sc.accCnt, 1, 0, 0, 0, sc.q2⟩, false)
  else if sc.phase = 1 then
    let newSum := sc.sumProd + sc.cnt1 * sc.accCnt
    if sc.q2 + 1 < sc.p.N then
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2 + 1, sc.totalErr, newSum,
        sc.cnt1, 0, 0, 0, 0, sc.q1⟩, false)
    else
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, newSum,
        sc.cnt1, 2, 0, 0, 0, sc.q1⟩, false)
  else if sc.phase = 2 then
    let lhs := sc.p.twoPowB * sc.accCnt
    let dist := (lhs - sc.sumProd) + (sc.sumProd - lhs)
    let newErr := sc.totalErr + dist
    if sc.q3 + 1 < sc.p.N then
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3 + 1, 0, newErr, 0, 0,
        0, 0, 0, 0, sc.q1⟩, false)
    else if sc.q1 + 1 < sc.p.N then
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1 + 1, 0, 0, newErr, 0, 0,
        0, 0, 0, 0, sc.q1 + 1⟩, false)
    else if 8 * sc.p.twoPowDLvl * newErr ≤ sc.p.twoPow2B then
      let nextLvl := sc.lvl + 1
      let nextTwoPow := sc.twoPowLvl + sc.twoPowLvl
      if nextLvl < sc.p.dLvl then
        (⟨sc.p, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, true)
      else
        (⟨sc.p, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, sc.p.u0⟩, true)
    else
      (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, false)
  else
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
      sc.cnt1, 4, sc.x, sc.accCnt, sc.r, sc.cur⟩, false)

/-- Flat `QueryMachine` implementing Nisan (1994) on read-only input `w`. -/
private noncomputable def nisanQM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) : QueryMachine NisanState where
  init := ⟨[], ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0⟩⟩
  query s := queryIndex (k := k) s.sc.p.B s.sc.cur
  next p :=
    let s := p.1
    let sym := p.2
    let coin := coinBit s.hs ⟨s.sc.p.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, s.sc.r⟩
    let res := scalarNext M (s.sc, sym, coin)
    ⟨if res.2 then s.sc.hCand :: s.hs else s.hs, res.1⟩
  emit _ := []
  halted s := decide (4 ≤ s.sc.phase)
  finish s := encBool (decide (s.sc.p.twoPowB < s.sc.accCnt + s.sc.accCnt))

/-! ### 5. Exact trajectory, size, and time analysis of `nisanQM` -/

private theorem listSum_range_map_le (f : ℕ → ℕ) (B : ℕ) (hf : ∀ j, f j ≤ B) (n : ℕ) :
    ((List.range n).map f).sum ≤ n * B := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul, le_rfl]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.succ_mul]
    exact Nat.add_le_add ih (hf n)

section Trajectory

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
variable (D d : ℕ) (w : List Bool)

private noncomputable abbrev pOf : NisanParams := mkNisanParams k M D d w.length

/-- Scalar size invariant for every visited state of `nisanQM` on `w`. -/
private def ValidState (s : NisanState) : Prop :=
  s.sc.p = pOf M D d w ∧
  s.sc.lvl = s.hs.length ∧
  s.sc.lvl ≤ (pOf M D d w).dLvl ∧
  s.sc.twoPowLvl = 2 ^ s.sc.lvl ∧
  (∀ h ∈ s.hs, h < (pOf M D d w).twoPow3B1) ∧
  s.sc.hCand ≤ (pOf M D d w).twoPow3B1 ∧
  s.sc.q1 < (pOf M D d w).N ∧
  s.sc.q3 < (pOf M D d w).N ∧
  s.sc.q2 < (pOf M D d w).N ∧
  s.sc.totalErr ≤ (pOf M D d w).N ^ 2 * ((pOf M D d w).N + 1) * (pOf M D d w).twoPow2B ∧
  s.sc.sumProd ≤ (pOf M D d w).N * (pOf M D d w).twoPow2B ∧
  s.sc.cnt1 ≤ (pOf M D d w).twoPowB ∧
  s.sc.phase ≤ 4 ∧
  s.sc.x ≤ (pOf M D d w).twoPowB ∧
  s.sc.accCnt ≤ (pOf M D d w).twoPowB ∧
  s.sc.r ≤ 2 * (pOf M D d w).twoPowDLvl ∧
  s.sc.cur < (pOf M D d w).N

private theorem pOf_pos_facts (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    let P := pOf M (radixExponent State c) d w
    0 < P.B ∧ 0 < P.N ∧ P.u0 < P.N ∧ 1 ≤ P.dLvl ∧ 6 ≤ P.b ∧
    P.twoPowDLvl = 2 ^ P.dLvl ∧ P.twoPowB = 2 ^ P.b ∧
    P.twoPow2B = 2 ^ (2 * P.b) ∧ P.twoPow3B1 = 2 ^ (3 * P.b - 1) := by
  dsimp only [pOf, mkNisanParams]
  have hB : 0 < radix (radixExponent State c) w.length := radix_pos _ _
  have hN : 0 < vertexBound (k := k) (radix (radixExponent State c) w.length) := pow_pos hB _
  have hu0 : startID M.toNTM (radix (radixExponent State c) w.length) <
      vertexBound (k := k) (radix (radixExponent State c) w.length) := by
    rw [← vertexID_init M.toNTM (radix (radixExponent State c) w.length) w]
    exact vertexID_lt (fits_of_runsInSpace c hs_run .refl)
  refine ⟨hB, hN, hu0, by omega, by omega, rfl, rfl, rfl, rfl⟩

/-- Invariant maintained at step `t ≤ walkLenOf s.sc` of a single walk in `nisanQM`. -/
private noncomputable def WalkInv (s : NisanState) (hcur : s.sc.cur < (pOf M D d w).N)
    (t : ℕ) (st : NisanState) : Prop :=
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  st.hs = s.hs ∧ st.sc.p = P ∧ st.sc.lvl = s.sc.lvl ∧ st.sc.twoPowLvl = s.sc.twoPowLvl ∧
  st.sc.hCand = s.sc.hCand ∧ st.sc.q1 = s.sc.q1 ∧ st.sc.q3 = s.sc.q3 ∧ st.sc.q2 = s.sc.q2 ∧
  st.sc.totalErr = s.sc.totalErr ∧ st.sc.sumProd = s.sc.sumProd ∧ st.sc.cnt1 = s.sc.cnt1 ∧
  st.sc.phase = s.sc.phase ∧ st.sc.x = s.sc.x ∧ st.sc.accCnt = s.sc.accCnt ∧
  st.sc.r = t ∧
  st.sc.cur = ((List.range t).foldl
    (fun q r => compactCoinStep M D w q ((blockOfSeeds P.b seeds s.sc.x r).testBit 0))
    ⟨s.sc.cur, hcur⟩).val

/-- One step of `runFrom_walk`, advancing `WalkInv` from `t` to `t + 1`. -/
private theorem runFrom_walk_step (s : NisanState)
    (hlvl : s.sc.lvl = s.hs.length) (h2lvl : s.sc.twoPowLvl = 2 ^ s.sc.lvl)
    (hph : s.sc.phase < 4) (hx : s.sc.x < (pOf M D d w).twoPowB)
    (hcur : s.sc.cur < (pOf M D d w).N) {t : ℕ} (ht : t < walkLenOf s.sc)
    (hinv : WalkInv M D d w s hcur t ((nisanQM M).runFrom w s t)) :
    WalkInv M D d w s hcur (t + 1) ((nisanQM M).runFrom w s (t + 1)) := by
  set P := pOf M D d w
  set seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  set L := walkLenOf s.sc
  have hL_eq : L = 2 ^ seeds.length := by
    dsimp only [L, walkLenOf, seeds]
    split_ifs <;> simp only [List.length_cons, pow_succ, mul_two, ← hlvl, h2lvl]
  obtain ⟨hhs, hpt, hlvlt, h2t, hht, hq1t, hq3t, hq2t, het, hst, hc1t, hpht, hxt, hacct,
    hrt, hcurt⟩ := hinv
  set st := (nisanQM M).runFrom w s t with hst_def
  have hnh : (nisanQM M).halted st = false := by
    simp only [nisanQM, hpht, decide_eq_false_iff_not]; omega
  have hstep_st : (nisanQM M).runFrom w s (t + 1) =
      (nisanQM M).next (st, (nisanQM M).read w st) := by
    rw [QueryMachine.runFrom_succ, ← hst_def, QueryMachine.step, hnh]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hwl : walkLenOf st.sc = L := by dsimp only [walkLenOf, L]; rw [hpht, h2t]
  have hnot4 : ¬ 4 ≤ st.sc.phase := by omega
  have hxlt : st.sc.x < st.sc.p.twoPowB := by rw [hxt, hpt]; exact hx
  have hrlt : st.sc.r < walkLenOf st.sc := by rw [hrt, hwl]; exact ht
  have hcoin : coinBit st.hs
      ⟨st.sc.p.b, st.sc.lvl, st.sc.hCand, st.sc.phase, st.sc.x, st.sc.r⟩ =
      (blockOfSeeds P.b seeds s.sc.x t).testBit 0 := by
    rw [hhs, hpt, hlvlt, hht, hpht, hxt, hrt]
    refine coinBit_eq_blockOfSeeds s.hs ⟨P.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, t⟩ hlvl ?_
    have hlt : t < 2 ^ seeds.length := hL_eq ▸ ht
    dsimp only [seeds] at hlt
    split_ifs at hlt ⊢ <;> simpa only [List.length_cons] using hlt
  rw [hstep_st]
  dsimp only [nisanQM, QueryMachine.read]
  simp only [scalarNext, hnot4, hxlt, hrlt, ↓reduceIte, Bool.false_eq_true]
  refine ⟨hhs, hpt, hlvlt, h2t, hht, hq1t, hq3t, hq2t, het, hst, hc1t, hpht, hxt, hacct,
    by dsimp only; omega, ?_⟩
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hcoin]
  dsimp only [compactCoinStep]
  rw [hpt, hcurt]
  rfl

/-- Run a single walk of length `L = walkLenOf s.sc` (`phase ∈ {0, 1, 2, 3}`, `x < twoPowB`). -/
private theorem runFrom_walk (s : NisanState)
    (hp : s.sc.p = pOf M D d w) (hlvl : s.sc.lvl = s.hs.length)
    (h2lvl : s.sc.twoPowLvl = 2 ^ s.sc.lvl) (hph : s.sc.phase < 4)
    (hx : s.sc.x < (pOf M D d w).twoPowB) (hr0 : s.sc.r = 0)
    (hcur : s.sc.cur < (pOf M D d w).N) :
    (∀ t < walkLenOf s.sc, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) ∧
    (∀ t ≤ walkLenOf s.sc, WalkInv M D d w s hcur t ((nisanQM M).runFrom w s t)) := by
  have hmain : ∀ t ≤ walkLenOf s.sc, WalkInv M D d w s hcur t ((nisanQM M).runFrom w s t) := by
    intro t ht
    induction t with
    | zero =>
      rw [QueryMachine.runFrom_zero]
      exact ⟨rfl, hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hr0, rfl⟩
    | succ t ih =>
      exact runFrom_walk_step M D d w s hlvl h2lvl hph hx hcur ht (ih (Nat.le_of_succ_le ht))
  refine ⟨fun t ht => ?_, hmain⟩
  have hph_t : ((nisanQM M).runFrom w s t).sc.phase = s.sc.phase :=
    (hmain t ht.le).2.2.2.2.2.2.2.2.2.2.2.1
  change decide (4 ≤ ((nisanQM M).runFrom w s t).sc.phase) = false
  rw [hph_t, decide_eq_false_iff_not]
  exact Nat.not_le.mpr hph

/-- Helper: running `nisanQM` from `s` for `a + b` steps preserves `ValidState` and non-halting
when both legs do. -/
private theorem runFrom_valid_append {s s₁ s₂ : NisanState} {t₁ t₂ : ℕ}
    (h1 : (nisanQM M).runFrom w s t₁ = s₁)
    (h1_v : ∀ t ≤ t₁, ValidState M D d w ((nisanQM M).runFrom w s t))
    (h1_nh : ∀ t < t₁, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false)
    (h2 : (nisanQM M).runFrom w s₁ t₂ = s₂)
    (h2_v : ∀ t ≤ t₂, ValidState M D d w ((nisanQM M).runFrom w s₁ t))
    (h2_nh : ∀ t < t₂, (nisanQM M).halted ((nisanQM M).runFrom w s₁ t) = false) :
    (nisanQM M).runFrom w s (t₁ + t₂) = s₂ ∧
    (∀ t ≤ t₁ + t₂, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    (∀ t < t₁ + t₂, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) := by
  refine ⟨by rw [QueryMachine.runFrom_add, h1, h2], fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hlt : t ≤ t₁
    · exact h1_v t hlt
    · rw [show t = t₁ + (t - t₁) by omega, QueryMachine.runFrom_add, h1]
      exact h2_v (t - t₁) (by omega)
  · by_cases hlt : t < t₁
    · exact h1_nh t hlt
    · rw [show t = t₁ + (t - t₁) by omega, QueryMachine.runFrom_add, h1]
      exact h2_nh (t - t₁) (by omega)

/-- Append a single non-halted step to a valid non-halted run of `nisanQM`. -/
private theorem runFrom_valid_snoc {s s₁ s₂ : NisanState} {t₁ : ℕ}
    (h1 : (nisanQM M).runFrom w s t₁ = s₁)
    (h1_v : ∀ t ≤ t₁, ValidState M D d w ((nisanQM M).runFrom w s t))
    (h1_nh : ∀ t < t₁, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false)
    (h1_end_nh : (nisanQM M).halted s₁ = false)
    (hstep : (nisanQM M).runFrom w s₁ 1 = s₂) (h2_v : ValidState M D d w s₂) :
    (nisanQM M).runFrom w s (t₁ + 1) = s₂ ∧
    (∀ t ≤ t₁ + 1, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    (∀ t < t₁ + 1, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) :=
  runFrom_valid_append M D d w h1 h1_v h1_nh hstep
    (fun t ht => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simpa only [QueryMachine.runFrom_zero, ← h1] using h1_v t₁ le_rfl
      · rw [hstep]; exact h2_v)
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa only [QueryMachine.runFrom_zero] using h1_end_nh)

/-- Iterate `n` valid non-halted rounds of fixed duration `stride`. -/
private theorem runFrom_iterate_valid {s : NisanState} (st : ℕ → NisanState) (stride n : ℕ)
    (h0 : st 0 = s) (hv0 : ValidState M D d w s)
    (hstep : ∀ j < n,
      (nisanQM M).runFrom w (st j) stride = st (j + 1) ∧
      (∀ t ≤ stride, ValidState M D d w ((nisanQM M).runFrom w (st j) t)) ∧
      (∀ t < stride, (nisanQM M).halted ((nisanQM M).runFrom w (st j) t) = false)) :
    (nisanQM M).runFrom w s (n * stride) = st n ∧
    (∀ t ≤ n * stride, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    (∀ t < n * stride, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, QueryMachine.runFrom_zero, h0]
    exact ⟨rfl, fun t ht => by obtain rfl := Nat.le_zero.mp ht; exact hv0,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ n ih =>
    obtain ⟨hprev, hprev_v, hprev_nh⟩ := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    obtain ⟨h1, h1_v, h1_nh⟩ := hstep n (Nat.lt_succ_self n)
    have htot := runFrom_valid_append M D d w hprev hprev_v hprev_nh h1 h1_v h1_nh
    rwa [show n * stride + stride = (n + 1) * stride by ring] at htot

/-- Active hit predicate evaluated on a vertex `v : Fin N` for phase `ph ∈ {0, 1, 2, 3}`. -/
private noncomputable def phaseHit (sc : NisanScalars) (v : Fin (pOf M D d w).N) : Bool :=
  if sc.phase = 0 then decide (v.val = sc.q2)
  else if sc.phase = 1 then decide (v.val = sc.q3)
  else if sc.phase = 2 then decide (v.val = sc.q3)
  else bad (k := k) (State := State) (pOf M D d w).B (pOf M D d w).m v.val

/-- Transfer `ValidState` across any intermediate step satisfying `WalkInv`. -/
private theorem validState_of_walkInv {s st : NisanState} {hcur : s.sc.cur < (pOf M D d w).N}
    {t : ℕ} (hvs : ValidState M D d w s) (ht : t ≤ 2 * (pOf M D d w).twoPowDLvl)
    (hinv : WalkInv M D d w s hcur t st) : ValidState M D d w st := by
  obtain ⟨hhs, hpt, hlvlt, h2t, hht, hq1t, hq3t, hq2t, het, hst, hc1t, hpht, hxt, hacct,
    hrt, hcurt⟩ := hinv
  have hcur_lt : st.sc.cur < (pOf M D d w).N := by rw [hcurt]; exact Fin.isLt _
  refine ⟨hpt, by rw [hlvlt, hhs]; exact hvs.2.1, by rw [hlvlt]; exact hvs.2.2.1,
    by rw [h2t, hlvlt]; exact hvs.2.2.2.1, by rw [hhs]; exact hvs.2.2.2.2.1,
    by rw [hht]; exact hvs.2.2.2.2.2.1, by rw [hq1t]; exact hvs.2.2.2.2.2.2.1,
    by rw [hq3t]; exact hvs.2.2.2.2.2.2.2.1, by rw [hq2t]; exact hvs.2.2.2.2.2.2.2.2.1,
    by rw [het]; exact hvs.2.2.2.2.2.2.2.2.2.1, by rw [hst]; exact hvs.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hc1t]; exact hvs.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hpht]; exact hvs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hxt]; exact hvs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hacct]; exact hvs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hrt]; exact ht, hcur_lt⟩

/-- Prefix count of hits over the first `j` seeds in `runFrom_countLoop`. -/
private noncomputable def countLoopPrefix (s : NisanState)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) (j : ℕ) : ℕ :=
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  ((List.range j).filter fun x =>
    phaseHit M D d w s.sc
      (walkOfSeeds (compactCoinStep M D w) P.b seeds x ⟨startVertexOf s.sc, hstart_lt⟩)).length

/-- State of `nisanQM` after processing the first `j` walks in `runFrom_countLoop`. -/
private noncomputable def countLoopState (s : NisanState)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) (j : ℕ) : NisanState :=
  ⟨s.hs,
    { s.sc with
      x := j, accCnt := countLoopPrefix M D d w s hstart_lt j, r := 0, cur := startVertexOf s.sc }⟩

private theorem countLoopState_valid (s : NisanState) (hvs : ValidState M D d w s)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) {m : ℕ} (hm : m ≤ (pOf M D d w).twoPowB) :
    ValidState M D d w (countLoopState M D d w s hstart_lt m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, _, _⟩ := hvs
  have hcnt : countLoopPrefix M D d w s hstart_lt m ≤ m := by
    simpa only [countLoopPrefix, List.length_range] using List.length_filter_le _ (List.range m)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hcnt.trans hm,
    Nat.zero_le _, hstart_lt⟩

/-- Final seed-advance step after finishing the `L`-step walk for seed `j`. -/
private theorem runFrom_countLoop_step (s sEnd : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4) (hstart_lt : startVertexOf s.sc < (pOf M D d w).N)
    {j : ℕ} (hj : j < (pOf M D d w).twoPowB)
    (hEnd : WalkInv M D d w (countLoopState M D d w s hstart_lt j) hstart_lt
      (walkLenOf s.sc) sEnd)
    (hEnd_nh : (nisanQM M).halted sEnd = false) :
    (nisanQM M).runFrom w sEnd 1 = countLoopState M D d w s hstart_lt (j + 1) := by
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  let L := walkLenOf s.sc
  have hL_eq : L = 2 ^ seeds.length := by
    dsimp only [L, walkLenOf, seeds]
    have hlvl := hvs.2.1
    have h2lvl := hvs.2.2.2.1
    split_ifs <;> simp only [List.length_cons, pow_succ, mul_two, ← hlvl, h2lvl]
  rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hEnd_nh]
  simp only [Bool.false_eq_true, ↓reduceIte, nisanQM, QueryMachine.read]
  obtain ⟨hhs, hpt, hlvlt, h2t, hht, hq1t, hq3t, hq2t, het, hst, hc1t, hpht, hxt, hacct,
    hrt, hcurt⟩ := hEnd
  dsimp only [countLoopState] at *
  have hnot4 : ¬ 4 ≤ sEnd.sc.phase := by
    rw [hpht]
    exact Nat.not_le.mpr hph
  have hxlt : sEnd.sc.x < sEnd.sc.p.twoPowB := by
    rw [hxt, hpt]
    exact hj
  have hwl_eq : walkLenOf sEnd.sc = L := by
    dsimp only [walkLenOf, L]
    rw [hpht, h2t]
  have hrnot : ¬ sEnd.sc.r < walkLenOf sEnd.sc := by
    rw [hrt, hwl_eq]
    exact Nat.lt_irrefl L
  have hcur_eq : sEnd.sc.cur = (walkOfSeeds (compactCoinStep M D w) P.b seeds j
      ⟨startVertexOf s.sc, hstart_lt⟩).val := by
    rw [hcurt]
    dsimp only [walkOfSeeds]
    rw [← hL_eq]
    rfl
  have hhit_eq : walkHitOf k (State := State) sEnd.sc = phaseHit M D d w s.sc
      (walkOfSeeds (compactCoinStep M D w) P.b seeds j ⟨startVertexOf s.sc, hstart_lt⟩) := by
    dsimp only [walkHitOf, phaseHit]
    rw [hpht, hq2t, hq3t, hpt, hcur_eq]
    rfl
  have hcnt_succ : countLoopPrefix M D d w s hstart_lt (j + 1) =
      if walkHitOf k (State := State) sEnd.sc then
        countLoopPrefix M D d w s hstart_lt j + 1
      else countLoopPrefix M D d w s hstart_lt j := by
    dsimp only [countLoopPrefix]
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil, hhit_eq]
    cases phaseHit M D d w s.sc
        (walkOfSeeds (compactCoinStep M D w) P.b seeds j ⟨startVertexOf s.sc, hstart_lt⟩) <;>
      simp only [List.length_cons, List.length_nil, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
  have hsv_eq : startVertexOf sEnd.sc = startVertexOf s.sc := by
    dsimp only [startVertexOf]
    rw [hpht, hq1t, hq2t, hpt, ← hvs.1]
  simp only [scalarNext, hnot4, hxlt, hrnot, ↓reduceIte, Bool.false_eq_true]
  refine NisanState.ext hhs ?_
  rw [hcnt_succ, ← hacct, hsv_eq, hxt, hpt, ← hvs.1, hlvlt, h2t, hht, hq1t, hq3t, hq2t,
    het, hst, hc1t, hpht]

/-- One round of `runFrom_countLoop`: walk `L` steps for seed `j` and update `accCnt`. -/
private theorem runFrom_countLoop_round (s : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4) (hstart_lt : startVertexOf s.sc < (pOf M D d w).N)
    {j : ℕ} (hj : j < (pOf M D d w).twoPowB) :
    let stAt := countLoopState M D d w s hstart_lt
    let L := walkLenOf s.sc
    (nisanQM M).runFrom w (stAt j) (L + 1) = stAt (j + 1) ∧
    (∀ t ≤ L + 1, ValidState M D d w ((nisanQM M).runFrom w (stAt j) t)) ∧
    (∀ t < L + 1, (nisanQM M).halted ((nisanQM M).runFrom w (stAt j) t) = false) := by
  dsimp only
  let P := pOf M D d w
  let L := walkLenOf s.sc
  let stAt := countLoopState M D d w s hstart_lt
  have hL_le : L ≤ 2 * P.twoPowDLvl := by
    dsimp only [L, walkLenOf]
    have h2lvl := hvs.2.2.2.1
    have hpow : 2 ^ s.sc.lvl ≤ P.twoPowDLvl := Nat.pow_le_pow_right two_pos hvs.2.2.1
    split_ifs <;> omega
  have hvj := countLoopState_valid M D d w s hvs hstart_lt hj.le
  have hwalk := runFrom_walk M D d w (stAt j) hvj.1 hvj.2.1 hvj.2.2.2.1 hph hj rfl hstart_lt
  have hwalk_v : ∀ t ≤ L, ValidState M D d w ((nisanQM M).runFrom w (stAt j) t) := fun t ht =>
    validState_of_walkInv M D d w hvj (ht.trans hL_le) (hwalk.2 t ht)
  have hEnd := hwalk.2 L le_rfl
  have hEnd_nh : (nisanQM M).halted ((nisanQM M).runFrom w (stAt j) L) = false := by
    have hphE : ((nisanQM M).runFrom w (stAt j) L).sc.phase = s.sc.phase :=
      hEnd.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [nisanQM, stAt] at hphE ⊢
    rw [hphE, decide_eq_false_iff_not]
    omega
  exact runFrom_valid_snoc M D d w rfl hwalk_v hwalk.1 hEnd_nh
    (runFrom_countLoop_step M D d w s _ hvs hph hstart_lt hj hEnd hEnd_nh)
    (countLoopState_valid M D d w s hvs hstart_lt hj)

/-- Counting over all `x < twoPowB` walks of length `L = walkLenOf s.sc` in
`twoPowB * (L + 1)` steps. -/
private theorem runFrom_countLoop (s : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4)
    (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0) (hr0 : s.sc.r = 0)
    (hstart_eq : s.sc.cur = startVertexOf s.sc)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) :
    let P := pOf M D d w
    let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
    let L := walkLenOf s.sc
    let steps := P.twoPowB * (L + 1)
    let cnt := ((List.range P.twoPowB).filter fun x =>
      phaseHit M D d w s.sc
        (walkOfSeeds (compactCoinStep M D w) P.b seeds x ⟨startVertexOf s.sc, hstart_lt⟩)).length
    (nisanQM M).runFrom w s steps =
      ⟨s.hs, { s.sc with x := P.twoPowB, accCnt := cnt, r := 0, cur := startVertexOf s.sc }⟩ ∧
    (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) := by
  have hst0 : countLoopState M D d w s hstart_lt 0 = s := by
    rcases s with ⟨hs, ⟨p, lvl, t2, hC, q1, q3, q2, te, sp, c1, ph, x, ac, r, cur⟩⟩
    dsimp only [countLoopState, countLoopPrefix] at *
    simp only [List.range_zero, List.filter_nil, List.length_nil]
    congr 1; simp only [NisanScalars.mk.injEq, true_and]
    exact ⟨hx0.symm, hacc0.symm, hr0.symm, hstart_eq.symm⟩
  exact runFrom_iterate_valid M D d w (countLoopState M D d w s hstart_lt) (walkLenOf s.sc + 1)
    (pOf M D d w).twoPowB hst0 hvs fun _ hj =>
      runFrom_countLoop_round M D d w s hvs hph hstart_lt hj

/-- Number of steps for checking a single pair `(q1, q3)` at level `lvl`. -/
private def pairStepsOf (N twoPowB twoPowLvl : ℕ) : ℕ :=
  N * (2 * (twoPowB * (twoPowLvl + 1) + 1)) + (twoPowB * (2 * twoPowLvl + 1) + 1)

private theorem pairStepsOf_sub_one (N twoPowB twoPowLvl : ℕ) :
    pairStepsOf N twoPowB twoPowLvl - 1 =
      N * (2 * (twoPowB * (twoPowLvl + 1) + 1)) + twoPowB * (2 * twoPowLvl + 1) := by
  dsimp only [pairStepsOf]
  omega

private theorem one_le_pairStepsOf (N twoPowB twoPowLvl : ℕ) :
    1 ≤ pairStepsOf N twoPowB twoPowLvl := by
  dsimp only [pairStepsOf]
  omega

/-- Single `q2`-summand `P(q1, q2) * P(q2, q3)` for `runFrom_pairCheck_q2Loop`. -/
private noncomputable def pairTerm (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) (j : ℕ) : ℕ :=
  if hj : j < (pOf M D d w).N then
    transCount (compactCoinStep M D w) (pOf M D d w).b hs q1F ⟨j, hj⟩ *
    transCount (compactCoinStep M D w) (pOf M D d w).b hs ⟨j, hj⟩ q3F
  else 0

private theorem pairTerm_le (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) (j : ℕ) :
    pairTerm M D d w hs q1F q3F j ≤ (pOf M D d w).twoPow2B := by
  dsimp only [pairTerm]
  split_ifs with hj
  · have h1 := transCount_le_two_pow (compactCoinStep M D w) (pOf M D d w).b hs q1F ⟨j, hj⟩
    have h2 := transCount_le_two_pow (compactCoinStep M D w) (pOf M D d w).b hs ⟨j, hj⟩ q3F
    have h2b : (pOf M D d w).twoPowB * (pOf M D d w).twoPowB = (pOf M D d w).twoPow2B := by
      dsimp only [pOf, mkNisanParams]; rw [← pow_add, ← two_mul]
    exact (Nat.mul_le_mul h1 h2).trans_eq h2b
  · exact Nat.zero_le _

/-- Prefix sum of `pairTerm` over `0 .. j - 1`. -/
private noncomputable def pairSumPrefix (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N)
    (j : ℕ) : ℕ :=
  ((List.range j).map (pairTerm M D d w hs q1F q3F)).sum

private theorem pairSumPrefix_fin (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) :
    pairSumPrefix M D d w hs q1F q3F (pOf M D d w).N =
      ∑ q2 : Fin (pOf M D d w).N,
        transCount (compactCoinStep M D w) (pOf M D d w).b hs q1F q2 *
        transCount (compactCoinStep M D w) (pOf M D d w).b hs q2 q3F := by
  dsimp only [pairSumPrefix]
  rw [Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem
    (by simp only [List.length_map, List.length_range, List.length_finRange]) fun i hi _ => ?_
  have hiN : i < (pOf M D d w).N := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk,
    pairTerm, hiN, ↓reduceDIte]
  rfl

/-- State after completing `j` iterations of the `q2` loop in `runFrom_pairCheck_q2Loop`. -/
private noncomputable def pairQ2State (s : NisanState) (hvs : ValidState M D d w s)
    (hN_pos : 0 < (pOf M D d w).N) (j : ℕ) : NisanState :=
  let P := pOf M D d w
  let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
  let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
  if hj : j < P.N then
    ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3, j, s.sc.totalErr,
      pairSumPrefix M D d w s.hs q1F q3F j,
      if _ : j = 0 then 0 else transCount (compactCoinStep M D w) P.b s.hs q1F
        ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj⟩,
      0, 0, 0, 0, s.sc.q1⟩⟩
  else
    ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3, P.N - 1,
      s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F P.N,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
      2, 0, 0, 0, s.sc.q1⟩⟩

private theorem pairQ2State_valid (s : NisanState) (hvs : ValidState M D d w s)
    (hN_pos : 0 < (pOf M D d w).N) {j : ℕ} (hj : j ≤ (pOf M D d w).N) :
    ValidState M D d w (pairQ2State M D d w s hvs hN_pos j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, _, _, _, _, _, _, _⟩ := hvs
  have hsum_le (m : ℕ) := listSum_range_map_le _ (pOf M D d w).twoPow2B
    (pairTerm_le M D d w s.hs ⟨s.sc.q1, h7⟩ ⟨s.sc.q3, h8⟩) m
  dsimp only [pairQ2State]
  by_cases hlt : j < (pOf M D d w).N
  · simp only [hlt, ↓reduceDIte]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hlt, h10,
      (hsum_le j).trans (Nat.mul_le_mul_right _ hj), ?_,
      Nat.zero_le 4, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h7⟩
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceDIte]; exact Nat.zero_le _
    · simp only [hj0, ↓reduceDIte]; exact transCount_le_two_pow ..
  · simp only [hlt, ↓reduceDIte]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, Nat.sub_lt hN_pos Nat.one_pos, h10,
      hsum_le (pOf M D d w).N, transCount_le_two_pow .., show 2 ≤ 4 by decide, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, h7⟩

/-- Relate the count-loop filter count to `transCount` for phases 0, 1, and 2. -/
private theorem countLoop_eq_transCount (s : NisanState) (seeds : List ℕ)
    (hseeds : (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs) = seeds)
    (u v : Fin (pOf M D d w).N) (hu : startVertexOf s.sc = u.val)
    (hhit : ∀ x : Fin (pOf M D d w).N, phaseHit M D d w s.sc x = decide (x = v)) :
    ((List.range (pOf M D d w).twoPowB).filter fun x => phaseHit M D d w s.sc
      (walkOfSeeds (compactCoinStep M D w) (pOf M D d w).b
        (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs) x
        ⟨startVertexOf s.sc, hu ▸ u.isLt⟩)).length =
    transCount (compactCoinStep M D w) (pOf M D d w).b seeds u v := by
  have hu' : (⟨startVertexOf s.sc, hu ▸ u.isLt⟩ : Fin (pOf M D d w).N) = u := Fin.ext hu
  simp only [hseeds, hu', hhit]
  rfl

/-- Phase 0 leg of one `q2` iteration: count `P(q1, j)` and transition to phase 1. -/
private theorem runFrom_pairCheck_q2_phase0 (s : NisanState) (hvs : ValidState M D d w s)
    (hN_pos : 0 < (pOf M D d w).N) {j : ℕ} (hj : j < (pOf M D d w).N) :
    let P := pOf M D d w
    let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
    let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
    let s1start : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨j, hj⟩, 1, 0, 0, 0, j⟩⟩
    let leg := P.twoPowB * (s.sc.twoPowLvl + 1) + 1
    (nisanQM M).runFrom w (pairQ2State M D d w s hvs hN_pos j) leg = s1start ∧
    (∀ t ≤ leg, ValidState M D d w ((nisanQM M).runFrom w (pairQ2State M D d w s hvs hN_pos j) t)) ∧
    (∀ t < leg, (nisanQM M).halted ((nisanQM M).runFrom w (pairQ2State M D d w s hvs hN_pos j) t) =
      false) := by
  dsimp only
  have hv0 := pairQ2State_valid M D d w s hvs hN_pos hj.le
  let q1F : Fin (pOf M D d w).N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
  let q3F : Fin (pOf M D d w).N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
  let stj : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
    s.sc.q3, j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j,
    if _ : j = 0 then 0 else transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F
      ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj⟩, 0, 0, 0, 0, s.sc.q1⟩⟩
  have hst_eq : pairQ2State M D d w s hvs hN_pos j = stj := by
    simp only [pairQ2State, hj, ↓reduceDIte, stj]
    rfl
  rw [hst_eq]
  have hvj : ValidState M D d w stj := hst_eq ▸ hv0
  have hc0 := runFrom_countLoop M D d w stj hvj (show 0 < 4 by decide) rfl rfl rfl rfl
    hvs.2.2.2.2.2.2.1
  have hcnt0 := countLoop_eq_transCount M D d w stj s.hs rfl q1F ⟨j, hj⟩ rfl
    (fun x => by simp only [phaseHit, stj, ↓reduceIte, Fin.ext_iff])
  set s0done := (nisanQM M).runFrom w stj ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1))
  have hs0_eq : s0done = ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3,
      j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j,
      if _ : j = 0 then 0 else transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F
        ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj⟩,
      0, (pOf M D d w).twoPowB, transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F
        ⟨j, hj⟩, 0, s.sc.q1⟩⟩ := by
    dsimp only [s0done]
    rw [show s.sc.twoPowLvl = walkLenOf stj.sc from rfl, hc0.1, hcnt0]
    rfl
  have hs0_nh : (nisanQM M).halted s0done = false := by
    rw [hs0_eq]
    simp only [nisanQM, decide_eq_false_iff_not]
    omega
  have hs0_step : (nisanQM M).runFrom w s0done 1 =
      ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3, j, s.sc.totalErr,
        pairSumPrefix M D d w s.hs q1F q3F j,
        transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F ⟨j, hj⟩,
        1, 0, 0, 0, j⟩⟩ := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hs0_nh]
    simp only [Bool.false_eq_true, ↓reduceIte, nisanQM, QueryMachine.read, hs0_eq, scalarNext,
      show ¬ 4 ≤ (0 : ℕ) by decide,
      show ¬ (pOf M D d w).twoPowB < s.sc.p.twoPowB by rw [hvs.1]; exact Nat.lt_irrefl _,
      ↓reduceIte]
  have hvs1 : ValidState M D d w ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j,
      transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F ⟨j, hj⟩, 1, 0, 0, 0, j⟩⟩ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, _, _, _, _, _, _, _⟩ := hvs
    have hsum := listSum_range_map_le _ (pOf M D d w).twoPow2B (pairTerm_le M D d w s.hs q1F q3F) j
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hj, h10, hsum.trans (Nat.mul_le_mul_right _ hj.le),
      transCount_le_two_pow .., show 1 ≤ 4 by decide, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, hj⟩
  exact runFrom_valid_snoc M D d w rfl hc0.2.1 hc0.2.2 hs0_nh hs0_step hvs1

/-- Phase 1 leg of one `q2` iteration: count `P(j, q3)` and advance to `pairQ2State (j + 1)`. -/
private theorem runFrom_pairCheck_q2_phase1 (s : NisanState) (hvs : ValidState M D d w s)
    (hN_pos : 0 < (pOf M D d w).N) {j : ℕ} (hj : j < (pOf M D d w).N) :
    let P := pOf M D d w
    let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
    let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
    let s1start : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨j, hj⟩, 1, 0, 0, 0, j⟩⟩
    let leg := P.twoPowB * (s.sc.twoPowLvl + 1) + 1
    (nisanQM M).runFrom w s1start leg = pairQ2State M D d w s hvs hN_pos (j + 1) ∧
    (∀ t ≤ leg, ValidState M D d w ((nisanQM M).runFrom w s1start t)) ∧
    (∀ t < leg, (nisanQM M).halted ((nisanQM M).runFrom w s1start t) = false) := by
  dsimp only
  let P := pOf M D d w
  let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
  let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
  let c1Val := transCount (compactCoinStep M D w) P.b s.hs q1F ⟨j, hj⟩
  let c2Val := transCount (compactCoinStep M D w) P.b s.hs ⟨j, hj⟩ q3F
  let s1start : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
    s.sc.q3, j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j, c1Val, 1, 0, 0, 0, j⟩⟩
  have hvs1 : ValidState M D d w s1start := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, _, _, _, _, _, _, _⟩ := hvs
    have hsum := listSum_range_map_le _ P.twoPow2B (pairTerm_le M D d w s.hs q1F q3F) j
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hj, h10, hsum.trans (Nat.mul_le_mul_right _ hj.le),
      transCount_le_two_pow .., show 1 ≤ 4 by decide, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, hj⟩
  have hc1 := runFrom_countLoop M D d w s1start hvs1 (show 1 < 4 by decide) rfl rfl rfl rfl hj
  have hcnt1 := countLoop_eq_transCount M D d w s1start s.hs rfl ⟨j, hj⟩ q3F rfl
    (fun x => by
      simp only [phaseHit, s1start, q3F, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Fin.ext_iff])
  set s1done := (nisanQM M).runFrom w s1start (P.twoPowB * (s.sc.twoPowLvl + 1))
  have hs1_eq : s1done = ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3,
      j, s.sc.totalErr, pairSumPrefix M D d w s.hs q1F q3F j, c1Val, 1, P.twoPowB, c2Val,
      0, j⟩⟩ := by
    dsimp only [s1done]
    rw [show s.sc.twoPowLvl = walkLenOf s1start.sc from rfl, hc1.1, hcnt1]
    rfl
  have hs1_nh : (nisanQM M).halted s1done = false := by
    rw [hs1_eq]
    simp only [nisanQM, decide_eq_false_iff_not]
    omega
  have hsum_succ : pairSumPrefix M D d w s.hs q1F q3F (j + 1) =
      pairSumPrefix M D d w s.hs q1F q3F j + c1Val * c2Val := by
    dsimp only [pairSumPrefix]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [pairTerm, hj, ↓reduceDIte, c1Val, c2Val]
    rfl
  have hs1_step : (nisanQM M).runFrom w s1done 1 = pairQ2State M D d w s hvs hN_pos (j + 1) := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hs1_nh]
    simp only [Bool.false_eq_true, ↓reduceIte, nisanQM, QueryMachine.read, hs1_eq, scalarNext,
      show ¬ 4 ≤ (1 : ℕ) by decide,
      show ¬ P.twoPowB < s.sc.p.twoPowB by rw [hvs.1]; exact Nat.lt_irrefl _,
      show (1 : ℕ) ≠ 0 by decide, congrArg NisanParams.N hvs.1, ↓reduceIte]
    by_cases hnext : j + 1 < (pOf M D d w).N
    · simp only [hnext, ↓reduceIte, pairQ2State, ↓reduceDIte, Nat.add_one_ne_zero,
        Nat.add_sub_cancel, ← hsum_succ]
      rfl
    · have hjN : j = (pOf M D d w).N - 1 := by omega
      have hj1N : j + 1 = (pOf M D d w).N := by omega
      simp only [hnext, ↓reduceIte, pairQ2State, ↓reduceDIte, ← hsum_succ]
      refine NisanState.ext rfl ?_
      dsimp only [c1Val]
      simp only [hj1N, NisanScalars.mk.injEq, true_and, and_true]
      exact ⟨hjN, rfl, congrArg (transCount (compactCoinStep M D w) P.b s.hs q1F) (Fin.ext hjN)⟩
  exact runFrom_valid_snoc M D d w rfl hc1.2.1 hc1.2.2 hs1_nh hs1_step
    (pairQ2State_valid M D d w s hvs hN_pos hj)

/-- Stage 1 of `runFrom_pairCheck`: run all `N` values of `q2` (`phase 0` + `phase 1`) for a
fixed `(q1, q3)`, arriving at `phase 2` with `sumProd = ∑ q2, P(q1, q2) * P(q2, q3)`. -/
private theorem runFrom_pairCheck_q2Loop (s : NisanState) (hvs : ValidState M D d w s)
    (hq2_0 : s.sc.q2 = 0) (hsp0 : s.sc.sumProd = 0) (hc1_0 : s.sc.cnt1 = 0)
    (hph0 : s.sc.phase = 0) (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0)
    (hr0 : s.sc.r = 0) (hcur : s.sc.cur = s.sc.q1) (hN_pos : 0 < (pOf M D d w).N) :
    let P := pOf M D d w
    let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
    let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
    let sumP := ∑ q2 : Fin P.N,
      transCount (compactCoinStep M D w) P.b s.hs q1F q2 *
      transCount (compactCoinStep M D w) P.b s.hs q2 q3F
    let steps := P.N * (2 * (P.twoPowB * (s.sc.twoPowLvl + 1) + 1))
    let stN : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, P.N - 1, s.sc.totalErr, sumP,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
      2, 0, 0, 0, s.sc.q1⟩⟩
    (nisanQM M).runFrom w s steps = stN ∧
    (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) := by
  have hst0 : pairQ2State M D d w s hvs hN_pos 0 = s := by
    dsimp only [pairQ2State, pairSumPrefix]
    simp only [hN_pos, ↓reduceDIte, List.range_zero, List.map_nil, List.sum_nil]
    rcases s with ⟨hs, ⟨p, lvl, t2, hC, q1, q3, q2, te, sp, c1, ph, x, ac, r, cur⟩⟩
    congr 1; simp only [NisanScalars.mk.injEq, true_and]
    exact ⟨hq2_0.symm, hsp0.symm, hc1_0.symm, hph0.symm, hx0.symm, hacc0.symm, hr0.symm, hcur.symm⟩
  obtain ⟨h2start, h2start_v, h2start_nh⟩ := runFrom_iterate_valid M D d w
    (pairQ2State M D d w s hvs hN_pos) (2 * ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1) + 1))
    (pOf M D d w).N hst0 hvs fun j hj => by
      have h0 := runFrom_pairCheck_q2_phase0 M D d w s hvs hN_pos hj
      have h1 := runFrom_pairCheck_q2_phase1 M D d w s hvs hN_pos hj
      have hboth := runFrom_valid_append M D d w h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2
      rwa [← two_mul] at hboth
  refine ⟨?_, h2start_v, h2start_nh⟩
  rw [h2start]
  simp only [pairQ2State, Nat.lt_irrefl, ↓reduceDIte, pairSumPrefix_fin]

private theorem phase2_branch_eq {a b : List ℕ} {c : Prop} [Decidable c] {x y : NisanScalars} :
    (⟨if (if c then (x, true) else (y, false)).2 = true then a else b,
      (if c then (x, true) else (y, false)).1⟩ : NisanState) =
    if c then ⟨a, x⟩ else ⟨b, y⟩ := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Evaluate the final phase-2 transition step of `runFrom_pairCheck`. -/
private theorem runFrom_pairCheck_finalStep (s : NisanState) (hvs : ValidState M D d w s)
    (hN_pos : 0 < (pOf M D d w).N) (sumP cntDir : ℕ) :
    let P := pOf M D d w
    let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
    let s2done : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, P.N - 1, s.sc.totalErr, sumP,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
      2, P.twoPowB, cntDir, 0, s.sc.q1⟩⟩
    let newErr := s.sc.totalErr + Nat.dist (P.twoPowB * cntDir) sumP
    (nisanQM M).next (s2done, (nisanQM M).read w s2done) =
      (if s.sc.q3 + 1 < P.N then
        ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3 + 1, 0, newErr, 0,
          0, 0, 0, 0, 0, s.sc.q1⟩⟩
      else if s.sc.q1 + 1 < P.N then
        ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1 + 1, 0, 0, newErr, 0,
          0, 0, 0, 0, 0, s.sc.q1 + 1⟩⟩
      else if 8 * P.twoPowDLvl * newErr ≤ P.twoPow2B then
        let nextLvl := s.sc.lvl + 1
        let nextTwoPow := s.sc.twoPowLvl + s.sc.twoPowLvl
        if nextLvl < P.dLvl then
          ⟨s.sc.hCand :: s.hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
        else
          ⟨s.sc.hCand :: s.hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
      else
        ⟨s.hs, ⟨P, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand + 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0⟩⟩) := by
  dsimp only [nisanQM, QueryMachine.read]
  have hdist_eq (a c : ℕ) : (a - c) + (c - a) = Nat.dist a c := by rw [Nat.dist]
  simp only [scalarNext, show ¬ 4 ≤ (2 : ℕ) by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, congrArg NisanParams.twoPowB hvs.1, congrArg NisanParams.N hvs.1,
    congrArg NisanParams.twoPowDLvl hvs.1, congrArg NisanParams.twoPow2B hvs.1,
    congrArg NisanParams.dLvl hvs.1, congrArg NisanParams.u0 hvs.1, Nat.lt_irrefl, ↓reduceIte,
    hdist_eq]
  by_cases hq3 : s.sc.q3 + 1 < (pOf M D d w).N
  · simp only [hq3, Bool.false_eq_true, ↓reduceIte]
  · simp only [hq3, ↓reduceIte]
    by_cases hq1 : s.sc.q1 + 1 < (pOf M D d w).N
    · simp only [hq1, Bool.false_eq_true, ↓reduceIte]
    · simp only [hq1, ↓reduceIte, hvs.1]
      by_cases hnl : s.sc.lvl + 1 < (pOf M D d w).dLvl <;>
        (simp only [hnl, ↓reduceIte]; exact phase2_branch_eq)

/-- Run all `N` values of `q2` (`phase 0` + `phase 1`) and then `phase 2` for one fixed `(q1, q3)`,
updating `totalErr` by the `(q1, q3)` squaring discrepancy term. -/
private theorem runFrom_pairCheck (s : NisanState) (hvs : ValidState M D d w s)
    (hq2_0 : s.sc.q2 = 0) (hsp0 : s.sc.sumProd = 0) (hc1_0 : s.sc.cnt1 = 0)
    (hph0 : s.sc.phase = 0) (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0)
    (hr0 : s.sc.r = 0) (hcur : s.sc.cur = s.sc.q1) (hN_pos : 0 < (pOf M D d w).N) :
    let P := pOf M D d w
    let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
    let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
    let sumP := ∑ q2 : Fin P.N,
      transCount (compactCoinStep M D w) P.b s.hs q1F q2 *
      transCount (compactCoinStep M D w) P.b s.hs q2 q3F
    let cntDir := transCount (compactCoinStep M D w) P.b (s.sc.hCand :: s.hs) q1F q3F
    let newErr := s.sc.totalErr + Nat.dist (P.twoPowB * cntDir) sumP
    let steps := pairStepsOf P.N P.twoPowB s.sc.twoPowLvl
    let sEnd := (nisanQM M).runFrom w s (steps - 1)
    (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false) ∧
    (∀ t ≤ steps - 1, ValidState M D d w ((nisanQM M).runFrom w s t)) ∧
    sEnd = ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3, P.N - 1,
        s.sc.totalErr, sumP,
        transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
        2, P.twoPowB, cntDir, 0, s.sc.q1⟩⟩ ∧
    (nisanQM M).runFrom w s steps =
      (if s.sc.q3 + 1 < P.N then
        ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3 + 1, 0, newErr, 0,
          0, 0, 0, 0, 0, s.sc.q1⟩⟩
      else if s.sc.q1 + 1 < P.N then
        ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1 + 1, 0, 0, newErr, 0,
          0, 0, 0, 0, 0, s.sc.q1 + 1⟩⟩
      else if 8 * P.twoPowDLvl * newErr ≤ P.twoPow2B then
        let nextLvl := s.sc.lvl + 1
        let nextTwoPow := s.sc.twoPowLvl + s.sc.twoPowLvl
        if nextLvl < P.dLvl then
          ⟨s.sc.hCand :: s.hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
        else
          ⟨s.sc.hCand :: s.hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
      else
        ⟨s.hs, ⟨P, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand + 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0⟩⟩) := by
  dsimp only
  obtain ⟨h2start, h2start_v, h2start_nh⟩ :=
    runFrom_pairCheck_q2Loop M D d w s hvs hq2_0 hsp0 hc1_0 hph0 hx0 hacc0 hr0 hcur hN_pos
  let P := pOf M D d w
  let q1F : Fin P.N := ⟨s.sc.q1, hvs.2.2.2.2.2.2.1⟩
  let q3F : Fin P.N := ⟨s.sc.q3, hvs.2.2.2.2.2.2.2.1⟩
  let L0 := s.sc.twoPowLvl
  let sumP := ∑ q2 : Fin P.N,
    transCount (compactCoinStep M D w) P.b s.hs q1F q2 *
    transCount (compactCoinStep M D w) P.b s.hs q2 q3F
  let stN : NisanState := ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1, s.sc.q3,
    P.N - 1, s.sc.totalErr, sumP,
    transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
    2, 0, 0, 0, s.sc.q1⟩⟩
  have hvsN : ValidState M D d w stN := by
    dsimp only [stN]
    rw [← h2start]
    exact h2start_v _ le_rfl
  have hc2 := runFrom_countLoop M D d w stN hvsN (show 2 < 4 by decide) rfl rfl rfl rfl
    hvs.2.2.2.2.2.2.1
  have hwl2 : walkLenOf stN.sc = 2 * L0 := by
    dsimp only [walkLenOf, L0, stN]
    simp only [↓reduceIte]
    omega
  have hcnt2_eq := countLoop_eq_transCount M D d w stN (s.sc.hCand :: s.hs) rfl q1F q3F rfl
    (fun x => by
      simp only [phaseHit, stN, q3F, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, Fin.ext_iff])
  have hpre_final := runFrom_valid_append M D d w h2start h2start_v h2start_nh
    (by simpa only [hwl2] using hc2.1) (by simpa only [hwl2] using hc2.2.1)
    (by simpa only [hwl2] using hc2.2.2)
  have hsteps_sub := pairStepsOf_sub_one P.N P.twoPowB L0
  set s2done := (nisanQM M).runFrom w s (pairStepsOf P.N P.twoPowB L0 - 1)
  have hs2done_eq : s2done = ⟨s.hs, ⟨s.sc.p, s.sc.lvl, s.sc.twoPowLvl, s.sc.hCand, s.sc.q1,
      s.sc.q3, P.N - 1, s.sc.totalErr, sumP,
      transCount (compactCoinStep M D w) P.b s.hs q1F ⟨P.N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩,
      2, P.twoPowB, transCount (compactCoinStep M D w) P.b (s.sc.hCand :: s.hs) q1F q3F,
      0, s.sc.q1⟩⟩ := by
    dsimp only [s2done]
    rw [hsteps_sub, hpre_final.1, hcnt2_eq]
    rfl
  have hs2_nh : (nisanQM M).halted s2done = false := by
    rw [hs2done_eq]
    simp only [nisanQM, decide_eq_false_iff_not]
    omega
  refine ⟨fun t ht => ?_, fun t ht => hpre_final.2.1 t (hsteps_sub ▸ ht), hs2done_eq, ?_⟩
  · change t < pairStepsOf P.N P.twoPowB L0 at ht
    by_cases hlt : t < pairStepsOf P.N P.twoPowB L0 - 1
    · exact hpre_final.2.2 t (hsteps_sub ▸ hlt)
    · rw [show t = pairStepsOf P.N P.twoPowB L0 - 1 by omega]
      exact hs2_nh
  · rw [← Nat.sub_add_cancel (one_le_pairStepsOf P.N P.twoPowB L0), QueryMachine.runFrom_succ]
    change (nisanQM M).step w s2done = _
    rw [QueryMachine.step, hs2_nh]
    simp only [Bool.false_eq_true, ↓reduceIte, hs2done_eq]
    exact runFrom_pairCheck_finalStep M D d w s hvs hN_pos sumP _

private theorem candStep_next_congr {P : NisanParams} {hs : List ℕ} {hCand q1 q3 e1 e2 : ℕ}
    (he : e1 = e2) :
    (if q3 + 1 < P.N then
      (⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, q1, q3 + 1, 0, e1, 0, 0, 0, 0, 0, 0, q1⟩⟩ :
        NisanState)
    else if q1 + 1 < P.N then
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, q1 + 1, 0, 0, e1, 0, 0, 0, 0, 0, 0, q1 + 1⟩⟩
    else if 8 * P.twoPowDLvl * e1 ≤ P.twoPow2B then
      let nextLvl := hs.length + 1
      let nextTwoPow := 2 ^ hs.length + 2 ^ hs.length
      if nextLvl < P.dLvl then
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
      else
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
    else
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩) =
    (if q3 + 1 < P.N then
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, q1, q3 + 1, 0, e2, 0, 0, 0, 0, 0, 0, q1⟩⟩
    else if q1 + 1 < P.N then
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, q1 + 1, 0, 0, e2, 0, 0, 0, 0, 0, 0, q1 + 1⟩⟩
    else if 8 * P.twoPowDLvl * e2 ≤ P.twoPow2B then
      let nextLvl := hs.length + 1
      let nextTwoPow := 2 ^ hs.length + 2 ^ hs.length
      if nextLvl < P.dLvl then
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
      else
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
    else
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩) := by
  subst he; rfl

/-- Single `(u, v)` discrepancy summand for `runFrom_candCheck`. -/
private noncomputable def candCellErr (hs : List ℕ) (hCand u v : ℕ) : ℕ :=
  let P := pOf M D d w
  if h : u < P.N ∧ v < P.N then
    Nat.dist (P.twoPowB * transCount (compactCoinStep M D w) P.b (hCand :: hs) ⟨u, h.1⟩ ⟨v, h.2⟩)
      (∑ q2 : Fin P.N,
        transCount (compactCoinStep M D w) P.b hs ⟨u, h.1⟩ q2 *
        transCount (compactCoinStep M D w) P.b hs q2 ⟨v, h.2⟩)
  else 0

private theorem candCellErr_le (hs : List ℕ) (hCand u v : ℕ) :
    candCellErr M D d w hs hCand u v ≤ ((pOf M D d w).N + 1) * (pOf M D d w).twoPow2B := by
  let P := pOf M D d w
  dsimp only [candCellErr]
  split_ifs with h
  · have h2b : P.twoPowB * P.twoPowB = P.twoPow2B := by
      dsimp only [P, pOf, mkNisanParams]; rw [← pow_add, ← two_mul]
    have hlhs : P.twoPowB * transCount (compactCoinStep M D w) P.b (hCand :: hs) ⟨u, h.1⟩ ⟨v, h.2⟩ ≤
        P.twoPow2B := (Nat.mul_le_mul_left _ (transCount_le_two_pow ..)).trans_eq h2b
    have hrhs : (∑ q2 : Fin P.N, transCount (compactCoinStep M D w) P.b hs ⟨u, h.1⟩ q2 *
        transCount (compactCoinStep M D w) P.b hs q2 ⟨v, h.2⟩) ≤ P.N * P.twoPow2B := by
      calc _ ≤ ∑ _q2 : Fin P.N, P.twoPow2B := Finset.sum_le_sum fun q2 _ =>
            (Nat.mul_le_mul (transCount_le_two_pow ..) (transCount_le_two_pow ..)).trans_eq h2b
        _ = P.N * P.twoPow2B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdist : ∀ a b, Nat.dist a b ≤ max a b := fun a b => by rw [Nat.dist]; omega
    exact (hdist _ _).trans (max_le (hlhs.trans (by nlinarith)) (hrhs.trans (by nlinarith)))
  · exact Nat.zero_le _

/-- Prefix sum of `candCellErr` over row-major pair indices `0 .. m - 1`. -/
private noncomputable def candErrPrefix (hs : List ℕ) (hCand m : ℕ) : ℕ :=
  ((List.range m).map fun idx => candCellErr M D d w hs hCand (idx / (pOf M D d w).N)
    (idx % (pOf M D d w).N)).sum

private theorem candErrPrefix_full (hs : List ℕ) (hCand : ℕ) (hN_pos : 0 < (pOf M D d w).N) :
    candErrPrefix M D d w hs hCand ((pOf M D d w).N * (pOf M D d w).N) =
      squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs hCand := by
  dsimp only [candErrPrefix, squaringErrNat]
  have h1 : ((List.range ((pOf M D d w).N * (pOf M D d w).N)).map fun idx =>
      candCellErr M D d w hs hCand (idx / (pOf M D d w).N) (idx % (pOf M D d w).N)).sum =
      ∑ idx : Fin ((pOf M D d w).N * (pOf M D d w).N),
        candCellErr M D d w hs hCand (idx.val / (pOf M D d w).N) (idx.val % (pOf M D d w).N) := by
    rw [Fin.sum_univ_def]
    congr 1; refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [h1, Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin (pOf M D d w).N × Fin (pOf M D d w).N =>
      candCellErr M D d w hs hCand p.1.val p.2.val) (fun idx => by
      have hsym : finProdFinEquiv.symm idx =
          (⟨idx.val / (pOf M D d w).N, Nat.div_lt_of_lt_mul idx.isLt⟩,
            ⟨idx.val % (pOf M D d w).N, Nat.mod_lt _ hN_pos⟩) := by
        rw [Equiv.symm_apply_eq, Fin.ext_iff, finProdFinEquiv_apply_val]
        have := Nat.div_add_mod idx.val (pOf M D d w).N
        dsimp only; omega
      rw [hsym]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [candCellErr, u.isLt, v.isLt, and_self, ↓reduceDIte]
  rfl

/-- Target state after checking all `N * N` pairs for candidate `hCand`. -/
private noncomputable def candFinalState (hs : List ℕ) (hCand : ℕ) : NisanState :=
  let P := pOf M D d w
  if 8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs hCand ≤ P.twoPow2B then
    if hs.length + 1 < P.dLvl then
      ⟨hCand :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    else
      ⟨hCand :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 3,
        0, 0, 0, P.u0⟩⟩
  else
    ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- State after checking the first `m ≤ N * N` pairs for candidate `hCand`. -/
private noncomputable def candPairState (hs : List ℕ) (hCand m : ℕ) : NisanState :=
  let P := pOf M D d w
  if m < P.N * P.N then
    ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, m / P.N, m % P.N, 0,
      candErrPrefix M D d w hs hCand m, 0, 0, 0, 0, 0, 0, m / P.N⟩⟩
  else candFinalState M D d w hs hCand

private theorem candPairState_valid (hs : List ℕ) (hCand : ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hhC_lt : hCand < (pOf M D d w).twoPow3B1)
    (hN_pos : 0 < (pOf M D d w).N) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N)
    {m : ℕ} (hm : m ≤ (pOf M D d w).N * (pOf M D d w).N) :
    ValidState M D d w (candPairState M D d w hs hCand m) := by
  let P := pOf M D d w
  have hcons_lt : ∀ h ∈ hCand :: hs, h < P.twoPow3B1 := fun h hh => by
    rcases List.mem_cons.mp hh with rfl | hh'
    · exact hhC_lt
    · exact hhs_lt h hh'
  dsimp only [candPairState]
  split_ifs with hlt
  · have hdiv : m / P.N < P.N := Nat.div_lt_of_lt_mul hlt
    have hmod : m % P.N < P.N := Nat.mod_lt _ hN_pos
    refine ⟨rfl, rfl, hlvl_lt.le, rfl, hhs_lt, hhC_lt.le, hdiv, hmod, hN_pos, ?_,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, hdiv⟩
    have hpref := listSum_range_map_le _ ((P.N + 1) * P.twoPow2B)
      (fun idx => candCellErr_le M D d w hs hCand (idx / P.N) (idx % P.N)) m
    calc candErrPrefix M D d w hs hCand m ≤ m * ((P.N + 1) * P.twoPow2B) := hpref
      _ ≤ (P.N * P.N) * ((P.N + 1) * P.twoPow2B) := Nat.mul_le_mul_right _ hm
      _ = P.N ^ 2 * (P.N + 1) * P.twoPow2B := by ring
  · dsimp only [candFinalState]
    split_ifs
    · exact ⟨rfl, by simp, hlvl_lt, rfl, hcons_lt, Nat.zero_le _, hN_pos, hN_pos, hN_pos,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, hN_pos⟩
    · exact ⟨rfl, by simp, hlvl_lt, rfl, hcons_lt, Nat.zero_le _, hN_pos, hN_pos, hN_pos,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, show 3 ≤ 4 by decide, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, hu0_lt⟩
    · exact ⟨rfl, rfl, hlvl_lt.le, rfl, hhs_lt, hhC_lt, hN_pos, hN_pos, hN_pos, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, hN_pos⟩

/-- Row-major index advance matching `runFrom_pairCheck` to `candPairState`. -/
private theorem candPair_advance (hs : List ℕ) (hCand : ℕ) (hN_pos : 0 < (pOf M D d w).N)
    {m : ℕ} (hmlt : m < (pOf M D d w).N * (pOf M D d w).N) :
    let P := pOf M D d w
    let e := candErrPrefix M D d w hs hCand (m + 1)
    (if m % P.N + 1 < P.N then
      (⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, m / P.N, m % P.N + 1, 0, e, 0, 0, 0, 0, 0, 0,
        m / P.N⟩⟩ : NisanState)
    else if m / P.N + 1 < P.N then
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, m / P.N + 1, 0, 0, e, 0, 0, 0, 0, 0, 0,
        m / P.N + 1⟩⟩
    else if 8 * P.twoPowDLvl * e ≤ P.twoPow2B then
      let nextLvl := hs.length + 1
      let nextTwoPow := 2 ^ hs.length + 2 ^ hs.length
      if nextLvl < P.dLvl then
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
      else
        ⟨hCand :: hs, ⟨P, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
    else
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩) =
    candPairState M D d w hs hCand (m + 1) := by
  dsimp only
  have hdiv : m / (pOf M D d w).N < (pOf M D d w).N := Nat.div_lt_of_lt_mul hmlt
  have hdm := Nat.div_add_mod m (pOf M D d w).N
  by_cases hq3 : m % (pOf M D d w).N + 1 < (pOf M D d w).N
  · have hm1 : m + 1 < (pOf M D d w).N * (pOf M D d w).N := by
      have hmul : (pOf M D d w).N * (m / (pOf M D d w).N) + (pOf M D d w).N ≤
          (pOf M D d w).N * (pOf M D d w).N := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (pOf M D d w).N hdiv
      omega
    have h1 : m + 1 = m % (pOf M D d w).N + 1 + (pOf M D d w).N * (m / (pOf M D d w).N) := by omega
    have hd1 : (m + 1) / (pOf M D d w).N = m / (pOf M D d w).N := by
      rw [h1, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt hq3, Nat.zero_add]
    have hmod1 : (m + 1) % (pOf M D d w).N = m % (pOf M D d w).N + 1 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq3]
    simp only [hq3, ↓reduceIte, candPairState, hm1, hd1, hmod1]
  · have hmod_last : m % (pOf M D d w).N + 1 = (pOf M D d w).N := by
      have := Nat.mod_lt m hN_pos; omega
    by_cases hq1 : m / (pOf M D d w).N + 1 < (pOf M D d w).N
    · have hm1 : m + 1 < (pOf M D d w).N * (pOf M D d w).N := by
        have hmul : (pOf M D d w).N * (m / (pOf M D d w).N + 1) <
            (pOf M D d w).N * (pOf M D d w).N := Nat.mul_lt_mul_of_pos_left hq1 hN_pos
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      have h1 : m + 1 = (pOf M D d w).N * (m / (pOf M D d w).N + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hd1 : (m + 1) / (pOf M D d w).N = m / (pOf M D d w).N + 1 := by
        rw [h1, Nat.mul_div_cancel_left _ hN_pos]
      have hmod1 : (m + 1) % (pOf M D d w).N = 0 := by rw [h1, Nat.mul_mod_right]
      simp only [hq3, hq1, ↓reduceIte, candPairState, hm1, hd1, hmod1]
    · have hm1 : m + 1 = (pOf M D d w).N * (pOf M D d w).N := by
        have hmul : (pOf M D d w).N * (m / (pOf M D d w).N + 1) =
            (pOf M D d w).N * (pOf M D d w).N := congrArg ((pOf M D d w).N * ·) (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      simp only [hq3, hq1, ↓reduceIte, candPairState, hm1, Nat.lt_irrefl,
        candErrPrefix_full M D d w hs hCand hN_pos, candFinalState, pow_succ, mul_two]

/-- Checking all `N * N` pairs `(q1, q3)` for one candidate `hCand` in
`N * N * pairStepsOf P.N P.twoPowB (2 ^ lvl)` steps. -/
private theorem runFrom_candCheck (hs : List ℕ) (hCand : ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hhC_lt : hCand < (pOf M D d w).twoPow3B1)
    (hN_pos : 0 < (pOf M D d w).N) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let P := pOf M D d w
    let s0 : NisanState :=
      ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    let err := squaringErrNat (compactCoinStep M D w) P.b hs hCand
    let steps := P.N * P.N * pairStepsOf P.N P.twoPowB (2 ^ hs.length)
    (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s0 t) = false) ∧
    (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w s0 t)) ∧
    (nisanQM M).runFrom w s0 steps =
      (if 8 * P.twoPowDLvl * err ≤ P.twoPow2B then
        if hs.length + 1 < P.dLvl then
          ⟨hCand :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
        else
          ⟨hCand :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 3,
            0, 0, 0, P.u0⟩⟩
      else
        ⟨hs, ⟨P, hs.length, 2 ^ hs.length, hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩) := by
  dsimp only
  let ps := pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB (2 ^ hs.length)
  let s0 : NisanState := ⟨hs, ⟨pOf M D d w, hs.length, 2 ^ hs.length, hCand,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  have h0 : candPairState M D d w hs hCand 0 = s0 := by
    dsimp only [candPairState, s0, candErrPrefix]
    simp only [Nat.mul_pos hN_pos hN_pos, ↓reduceIte, Nat.zero_div, Nat.zero_mod,
      List.range_zero, List.map_nil, List.sum_nil]
  have hv0 : ValidState M D d w s0 :=
    h0 ▸ candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hN_pos hu0_lt (Nat.zero_le _)
  obtain ⟨hfin, hfin_v, hfin_nh⟩ := runFrom_iterate_valid M D d w
    (candPairState M D d w hs hCand) ps ((pOf M D d w).N * (pOf M D d w).N) h0 hv0 fun m hmlt => by
      let stm : NisanState := ⟨hs, ⟨pOf M D d w, hs.length, 2 ^ hs.length, hCand,
        m / (pOf M D d w).N, m % (pOf M D d w).N, 0, candErrPrefix M D d w hs hCand m,
        0, 0, 0, 0, 0, 0, m / (pOf M D d w).N⟩⟩
      have hstm_eq : candPairState M D d w hs hCand m = stm := by
        simp only [candPairState, hmlt, ↓reduceIte, stm]
      rw [hstm_eq]
      have hvm : ValidState M D d w stm :=
        hstm_eq ▸ candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hN_pos hu0_lt hmlt.le
      have hpc := runFrom_pairCheck M D d w stm hvm rfl rfl rfl rfl rfl rfl rfl rfl hN_pos
      have herr_succ : candErrPrefix M D d w hs hCand (m + 1) =
          candErrPrefix M D d w hs hCand m +
          candCellErr M D d w hs hCand (m / (pOf M D d w).N) (m % (pOf M D d w).N) := by
        dsimp only [candErrPrefix]
        rw [List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      have hnext_eq : (nisanQM M).runFrom w stm ps = candPairState M D d w hs hCand (m + 1) := by
        rw [show ps = pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB stm.sc.twoPowLvl from rfl,
          hpc.2.2.2]
        have hdiv : m / (pOf M D d w).N < (pOf M D d w).N := Nat.div_lt_of_lt_mul hmlt
        have hmod : m % (pOf M D d w).N < (pOf M D d w).N := Nat.mod_lt _ hN_pos
        have hnewErr : candErrPrefix M D d w hs hCand m +
            Nat.dist ((pOf M D d w).twoPowB * transCount (compactCoinStep M D w) (pOf M D d w).b
              (hCand :: hs) ⟨m / (pOf M D d w).N, hdiv⟩ ⟨m % (pOf M D d w).N, hmod⟩)
              (∑ q2 : Fin (pOf M D d w).N,
                transCount (compactCoinStep M D w) (pOf M D d w).b hs
                  ⟨m / (pOf M D d w).N, hdiv⟩ q2 *
                transCount (compactCoinStep M D w) (pOf M D d w).b hs
                  q2 ⟨m % (pOf M D d w).N, hmod⟩) =
            candErrPrefix M D d w hs hCand (m + 1) := by
          rw [herr_succ]; simp only [candCellErr, hdiv, hmod, and_self, ↓reduceDIte]
        exact (candStep_next_congr (P := pOf M D d w) hnewErr).trans
          (candPair_advance M D d w hs hCand hN_pos hmlt)
      refine ⟨hnext_eq, fun t ht => ?_, hpc.1⟩
      by_cases hlt : t ≤ ps - 1
      · exact hpc.2.1 t hlt
      · rw [show t = ps by omega, hnext_eq]
        exact candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hN_pos hu0_lt hmlt
  refine ⟨hfin_nh, hfin_v, ?_⟩
  rw [hfin]
  simp only [candPairState, candFinalState, Nat.lt_irrefl, ↓reduceIte]

/-- Existence of a good Toeplitz hash seed `h < twoPow3B1` at level `hs`. -/
private theorem exists_good_seed_at_level (hs : List ℕ) :
    let P := pOf M D d w
    ∃ h, h < P.twoPow3B1 ∧
      8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs h ≤ P.twoPow2B := by
  set P := pOf M D d w
  let ℓ := Nat.log2 w.length
  let logN := D * Fintype.card (Register k) * (ℓ + 2)
  let half := 2 * logN + P.dLvl + 3
  obtain ⟨h, hh_lt, herr⟩ :=
    exists_lt_two_pow_squaringErrNat_le (compactCoinStep M D w) (by omega : 1 ≤ half) hs
  refine ⟨h, hh_lt, ?_⟩
  have hN_le : P.N ≤ 2 ^ logN := by
    dsimp only [P, pOf, mkNisanParams, logN, ℓ]
    rw [vertexBound_eq_pow]
    have hm2 : w.length + 2 ≤ 2 ^ (Nat.log2 w.length + 2) := by
      have := Nat.lt_log2_self (n := w.length)
      rw [pow_succ]; omega
    calc (w.length + 2) ^ (D * Fintype.card (Register k))
        ≤ (2 ^ (Nat.log2 w.length + 2)) ^ (D * Fintype.card (Register k)) :=
          Nat.pow_le_pow_left hm2 _
      _ = 2 ^ (D * Fintype.card (Register k) * (Nat.log2 w.length + 2)) := by
          rw [← pow_mul, mul_comm]
  have hhalf_ge : (8 : ℝ) * (P.twoPowDLvl : ℝ) * (P.N : ℝ) ^ 2 ≤ (2 : ℝ) ^ half := by
    have h1 : 8 * P.twoPowDLvl * P.N ^ 2 ≤ 2 ^ half := by
      calc 8 * P.twoPowDLvl * P.N ^ 2
          ≤ 8 * 2 ^ P.dLvl * (2 ^ logN) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 2)
        _ = 2 ^ (2 * logN + P.dLvl + 3) := by
            rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, mul_comm logN 2, ← pow_add, ← pow_add]
            exact congrArg (2 ^ ·) (by omega)
        _ = 2 ^ half := rfl
    exact_mod_cast h1
  have h2b_pos : (0 : ℝ) < ((2 : ℝ) ^ P.b) ^ 2 := by positivity
  have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ half := by positivity
  have h8d_pos : (0 : ℝ) < 8 * (P.twoPowDLvl : ℝ) := by
    dsimp only [P, pOf, mkNisanParams]; positivity
  have herr' : (squaringErrNat (compactCoinStep M D w) P.b hs h : ℝ) / ((2 : ℝ) ^ P.b) ^ 2 ≤
      1 / (8 * (P.twoPowDLvl : ℝ)) := by
    refine herr.trans ?_
    rw [div_le_div_iff₀ h2h_pos h8d_pos, one_mul]
    calc (P.N : ℝ) ^ 2 * (8 * (P.twoPowDLvl : ℝ))
        = (8 : ℝ) * (P.twoPowDLvl : ℝ) * (P.N : ℝ) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ half := hhalf_ge
  have hmul : (8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs h : ℝ) ≤
      ((2 : ℝ) ^ P.b) ^ 2 := by
    rw [div_le_div_iff₀ h2b_pos (by dsimp only [P, pOf, mkNisanParams]; positivity)] at herr'
    linarith
  have h22b : ((2 : ℝ) ^ P.b) ^ 2 = (P.twoPow2B : ℝ) := by
    dsimp only [P, pOf, mkNisanParams]; push_cast; rw [← pow_mul, mul_comm]
  rw [h22b] at hmul
  exact_mod_cast hmul

/-- Finding the first good seed `h* < twoPow3B1` for level `hs.length < dLvl`. -/
private theorem runFrom_level (hs : List ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hN_pos : 0 < (pOf M D d w).N) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let P := pOf M D d w
    let s0 : NisanState := ⟨hs, ⟨P, hs.length, 2 ^ hs.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    ∃ (hStar steps : ℕ),
      hStar < P.twoPow3B1 ∧
      8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs hStar ≤ P.twoPow2B ∧
      1 ≤ steps ∧
      steps ≤ P.twoPow3B1 * (P.N * P.N * pairStepsOf P.N P.twoPowB (2 ^ hs.length)) ∧
      (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s0 t) = false) ∧
      (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w s0 t)) ∧
      (nisanQM M).runFrom w s0 steps =
        (if hs.length + 1 < P.dLvl then
          ⟨hStar :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
        else
          ⟨hStar :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 3,
            0, 0, 0, P.u0⟩⟩) := by
  classical
  dsimp only
  let P := pOf M D d w
  have hex := exists_good_seed_at_level M D d w hs
  set hStar := Nat.find hex
  have hStar_spec := Nat.find_spec hex
  let cs := P.N * P.N * pairStepsOf P.N P.twoPowB (2 ^ hs.length)
  have hcs_pos : 1 ≤ cs :=
    Nat.mul_pos (Nat.mul_pos hN_pos hN_pos) (by dsimp only [pairStepsOf]; omega)
  let stH (j : ℕ) : NisanState :=
    ⟨hs, ⟨P, hs.length, 2 ^ hs.length, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  have hv0 : ValidState M D d w (stH 0) :=
    ⟨rfl, rfl, hlvl_lt.le, rfl, hhs_lt, Nat.zero_le _, hN_pos, hN_pos, hN_pos, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, hN_pos⟩
  obtain ⟨hpre, hpre_v, hpre_nh⟩ := runFrom_iterate_valid M D d w stH cs hStar rfl hv0
    fun j hjlt => by
      have hj_lt3 : j < P.twoPow3B1 := hjlt.trans hStar_spec.1
      have hnot_good : ¬ 8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs j ≤
          P.twoPow2B := fun hok => Nat.find_min hex hjlt ⟨hj_lt3, hok⟩
      have hcc := runFrom_candCheck M D d w hs j hlvl_lt hhs_lt hj_lt3 hN_pos hu0_lt
      refine ⟨?_, hcc.2.1, hcc.1⟩
      dsimp only [stH, cs, P] at hnot_good ⊢
      simpa only [hnot_good, ↓reduceIte] using hcc.2.2
  have hlast := runFrom_candCheck M D d w hs hStar hlvl_lt hhs_lt hStar_spec.1 hN_pos hu0_lt
  have hlast_res : (nisanQM M).runFrom w (stH hStar) cs =
      (if hs.length + 1 < P.dLvl then
        ⟨hStar :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
      else
        ⟨hStar :: hs, ⟨P, hs.length + 1, 2 ^ (hs.length + 1), 0, 0, 0, 0, 0, 0, 0, 3,
          0, 0, 0, P.u0⟩⟩) := by
    have hok : 8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs hStar ≤
        P.twoPow2B := hStar_spec.2
    dsimp only [stH, cs, P] at hok ⊢
    simpa only [hok, ↓reduceIte] using hlast.2.2
  have htot := runFrom_valid_append M D d w hpre hpre_v hpre_nh hlast_res hlast.2.1 hlast.1
  refine ⟨hStar, (hStar + 1) * cs, hStar_spec.1, hStar_spec.2,
    Nat.mul_pos (Nat.succ_pos _) hcs_pos, Nat.mul_le_mul_right cs hStar_spec.1, ?_, ?_, ?_⟩
  · simpa only [show hStar * cs + cs = (hStar + 1) * cs by ring] using htot.2.2
  · simpa only [show hStar * cs + cs = (hStar + 1) * cs by ring] using htot.2.1
  · simpa only [show hStar * cs + cs = (hStar + 1) * cs by ring] using htot.1

/-- Inductive execution of all levels `0 .. ℓ` of `nisanQM` from `mkNisanStart`. -/
private theorem runFrom_all_levels (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (ℓ : ℕ)
    (hℓ : ℓ ≤ (pOf M (radixExponent State c) d w).dLvl) :
    let D := radixExponent State c
    let P := pOf M D d w
    let sInit := mkNisanStart k M D d w.length
    ∃ (hs : List ℕ) (steps : ℕ),
      hs.length = ℓ ∧
      (∀ h ∈ hs, h < P.twoPow3B1) ∧
      (∀ (j : ℕ) (hj : j < hs.length),
        8 * P.twoPowDLvl *
          squaringErrNat (compactCoinStep M D w) P.b (hs.drop (j + 1)) hs[j] ≤ P.twoPow2B) ∧
      steps ≤ ℓ * (P.twoPow3B1 * (P.N * P.N * pairStepsOf P.N P.twoPowB P.twoPowDLvl)) ∧
      (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w sInit t) = false) ∧
      (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w sInit t)) ∧
      (nisanQM M).runFrom w sInit steps =
        (if ℓ < P.dLvl then
          ⟨hs, ⟨P, ℓ, 2 ^ ℓ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
        else
          ⟨hs, ⟨P, ℓ, 2 ^ ℓ, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩) := by
  dsimp only
  let D := radixExponent State c
  let P := pOf M D d w
  let sInit := mkNisanStart k M D d w.length
  obtain ⟨_, hN_pos, hu0_lt, hdLvl_pos, _, h2d, _, _, _⟩ := pOf_pos_facts M d w c hs_run
  induction ℓ with
  | zero =>
    refine ⟨[], 0, rfl, (fun _ h => nomatch h), (fun _ hj => absurd hj (Nat.not_lt_zero _)),
      Nat.zero_le _, (fun _ ht => absurd ht (Nat.not_lt_zero _)), fun t ht => ?_, ?_⟩
    · obtain rfl := Nat.le_zero.mp ht
      exact ⟨rfl, rfl, Nat.zero_le _, rfl, (fun _ h => nomatch h), Nat.zero_le _, hN_pos, hN_pos,
        hN_pos, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, hN_pos⟩
    · rw [QueryMachine.runFrom_zero, pow_zero]
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hdLvl_pos, ↓reduceIte]
      rfl
  | succ ℓ ih =>
    obtain ⟨hs, st1, hlen, hlt3, hgood, hst1_le, hst1_nh, hst1_v, hst1_eq⟩ :=
      ih (Nat.le_of_succ_le hℓ)
    have hℓ_lt : ℓ < (pOf M (radixExponent State c) d w).dLvl := hℓ
    simp only [hℓ_lt, ↓reduceIte] at hst1_eq
    obtain ⟨hStar, st2, hhStar_lt, hhStar_good, _, hst2_le, hst2_nh, hst2_v, hst2_eq⟩ :=
      runFrom_level M D d w hs (by rwa [hlen]) hlt3 hN_pos hu0_lt
    have htot := runFrom_valid_append M D d w
      (by simpa only [hlen] using hst1_eq) hst1_v hst1_nh hst2_eq hst2_v hst2_nh
    refine ⟨hStar :: hs, st1 + st2, by simp only [List.length_cons, hlen], fun h hh => ?_,
      fun j hj => ?_, ?_, htot.2.2, htot.2.1, by simpa only [hlen] using htot.1⟩
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact hhStar_lt
      · exact hlt3 h hh'
    · rcases j with _ | j
      · simpa only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] using hhStar_good
      · simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
          hgood j (by simp only [List.length_cons] at hj; omega)
    · have hpow : 2 ^ hs.length ≤ P.twoPowDLvl := by
        rw [h2d]; exact Nat.pow_le_pow_right two_pos (by omega)
      have hmono : pairStepsOf P.N P.twoPowB (2 ^ hs.length) ≤
          pairStepsOf P.N P.twoPowB P.twoPowDLvl := by dsimp only [pairStepsOf]; gcongr
      have h2le := hst2_le.trans
        (Nat.mul_le_mul_left P.twoPow3B1 (Nat.mul_le_mul_left (P.N * P.N) hmono))
      rw [Nat.succ_mul]
      exact Nat.add_le_add hst1_le h2le

/-- Complete end-to-end execution of `nisanQM` from `mkNisanStart` to halting (`phase = 4`). -/
private theorem runFrom_full (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    let D := radixExponent State c
    let P := pOf M D d w
    let sInit := mkNisanStart k M D d w.length
    ∃ (hsFinal : List ℕ) (steps : ℕ),
      hsFinal.length = P.dLvl ∧
      (∀ (j : ℕ) (hj : j < hsFinal.length),
        8 * P.twoPowDLvl *
          squaringErrNat (compactCoinStep M D w) P.b (hsFinal.drop (j + 1)) hsFinal[j] ≤
          P.twoPow2B) ∧
      1 ≤ steps ∧
      steps ≤ P.dLvl * (P.twoPow3B1 * (P.N * P.N * pairStepsOf P.N P.twoPowB P.twoPowDLvl)) +
        (P.twoPowB * (P.twoPowDLvl + 1) + 1) ∧
      (nisanQM M).halted ((nisanQM M).runFrom w sInit steps) = true ∧
      (∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w sInit t) = false) ∧
      (∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w sInit t)) ∧
      ((nisanQM M).runFrom w sInit steps).sc.p = P ∧
      ((nisanQM M).runFrom w sInit steps).sc.accCnt =
        ((List.range P.twoPowB).filter fun x =>
          bad (k := k) (State := State) P.B P.m
            (walkOfSeeds (compactCoinStep M D w) P.b hsFinal x
              ⟨P.u0, (pOf_pos_facts M d w c hs_run).2.2.1⟩).val).length := by
  dsimp only
  let D := radixExponent State c
  let P := pOf M D d w
  obtain ⟨_, hN_pos, hu0_lt, _, _, h2d, _, _, _⟩ := pOf_pos_facts M d w c hs_run
  obtain ⟨hsFinal, stLvl, hlenF, hltF, hgoodF, hstLvl_le, hstLvl_nh, hstLvl_v, hstLvl_eq⟩ :=
    runFrom_all_levels M d w c hs_run P.dLvl le_rfl
  rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)] at hstLvl_eq
  set s3 : NisanState := ⟨hsFinal, ⟨P, P.dLvl, 2 ^ P.dLvl, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, P.u0⟩⟩
  have hvs3 : ValidState M D d w s3 := hstLvl_eq ▸ hstLvl_v stLvl le_rfl
  have hc3 := runFrom_countLoop M D d w s3 hvs3 (show 3 < 4 by omega) rfl rfl rfl rfl hu0_lt
  have hwl3 : walkLenOf s3.sc = P.twoPowDLvl := by
    dsimp only [walkLenOf, s3]; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact h2d.symm
  set s3done := (nisanQM M).runFrom w s3 (P.twoPowB * (P.twoPowDLvl + 1))
  set accFinal := ((List.range P.twoPowB).filter fun x =>
    bad (k := k) (State := State) P.B P.m
      (walkOfSeeds (compactCoinStep M D w) P.b hsFinal x ⟨P.u0, hu0_lt⟩).val).length
  have hcnt3_eq : ((List.range P.twoPowB).filter fun x => phaseHit M D d w s3.sc
      (walkOfSeeds (compactCoinStep M D w) P.b
        (if s3.sc.phase = 2 then s3.sc.hCand :: hsFinal else hsFinal) x
        ⟨startVertexOf s3.sc, hu0_lt⟩)).length = accFinal := by
    dsimp only [accFinal, phaseHit, startVertexOf, s3]
    simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl
  have hs3done_eq : s3done = ⟨hsFinal, ⟨P, P.dLvl, 2 ^ P.dLvl, 0, 0, 0, 0, 0, 0, 0, 3,
      P.twoPowB, accFinal, 0, P.u0⟩⟩ := by
    dsimp only [s3done]; rw [← hwl3, hc3.1, hcnt3_eq]; rfl
  have hs3_nh : (nisanQM M).halted s3done = false := by
    rw [hs3done_eq]; simp only [nisanQM, decide_eq_false_iff_not]; omega
  let sHalt : NisanState := ⟨hsFinal, ⟨P, P.dLvl, 2 ^ P.dLvl, 0, 0, 0, 0, 0, 0, 0, 4,
    P.twoPowB, accFinal, 0, P.u0⟩⟩
  have hs3_step : (nisanQM M).runFrom w s3done 1 = sHalt := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hs3_nh]
    simp only [Bool.false_eq_true, ↓reduceIte, nisanQM, QueryMachine.read, hs3done_eq, scalarNext,
      show ¬ 4 ≤ (3 : ℕ) by decide, Nat.lt_irrefl, show (3 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rfl
  have hvsHalt : ValidState M D d w sHalt := by
    have hacc_le : accFinal ≤ P.twoPowB := by
      simpa only [List.length_range] using List.length_filter_le _ (List.range P.twoPowB)
    exact ⟨rfl, hlenF.symm, le_rfl, rfl, hltF, Nat.zero_le _, hN_pos, hN_pos, hN_pos,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, hacc_le, Nat.zero_le _, hu0_lt⟩
  have hleg3 := runFrom_valid_snoc M D d w (t₁ := P.twoPowB * (P.twoPowDLvl + 1)) rfl
    (by simpa only [hwl3] using hc3.2.1) (by simpa only [hwl3] using hc3.2.2)
    hs3_nh hs3_step hvsHalt
  have htot := runFrom_valid_append M D d w hstLvl_eq hstLvl_v hstLvl_nh
    hleg3.1 hleg3.2.1 hleg3.2.2
  refine ⟨hsFinal, stLvl + (P.twoPowB * (P.twoPowDLvl + 1) + 1), hlenF, hgoodF, by omega,
    Nat.add_le_add_right hstLvl_le _, ?_, htot.2.2, htot.2.1, by rw [htot.1], by rw [htot.1]⟩
  rw [htot.1]; simp only [nisanQM, sHalt, decide_eq_true_eq]; omega

end Trajectory

/-! ### 6. `ComputableInO` certificates for `nisanQM` (`poly(m)` time, `O(log² m)` space) -/

section MachineCertificates

/-- Input encoding for `scalarNext`: `(sc, sym, coin)`. -/
private abbrev encScalarIn : (NisanScalars × Option Bool × Bool) ↪ List Bool :=
  encProd encNisanScalars (encProd (encOption encBool) encBool)

/-- Bundled linear-space field projections on `encScalarIn` shared across `scalarNext` branches. -/
private structure ScalarInBudgets : Prop where
  sc : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1)
    encScalarIn encNisanScalars (fun q => (encScalarIn q).length)
  sym : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.2.1)
    encScalarIn (encOption encBool) (fun q => (encScalarIn q).length)
  coin : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.2.2)
    encScalarIn encBool (fun q => (encScalarIn q).length)
  p : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p)
    encScalarIn encNisanParams (fun q => (encScalarIn q).length)
  m : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.m)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  B : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.B)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  N : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.N)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  u0 : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.u0)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  dLvl : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.dLvl)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  twoPowDLvl : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.twoPowDLvl)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  twoPowB : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.twoPowB)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  twoPow2B : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.p.twoPow2B)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  lvl : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.lvl)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  twoPowLvl : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.twoPowLvl)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  hCand : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.hCand)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  q1 : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.q1)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  q3 : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.q3)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  q2 : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.q2)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  totalErr : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.totalErr)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  sumProd : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.sumProd)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  cnt1 : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.cnt1)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  phase : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.phase)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  x : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.x)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  accCnt : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.accCnt)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  r : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.r)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  cur : ComputableInSpace (fun q : NisanScalars × Option Bool × Bool => q.1.cur)
    encScalarIn encNat (fun q => (encScalarIn q).length)
  zero : ComputableInSpace (fun _ : NisanScalars × Option Bool × Bool => (0 : ℕ))
    encScalarIn encNat (fun q => (encScalarIn q).length)
  bfalse : ComputableInSpace (fun _ : NisanScalars × Option Bool × Bool => false)
    encScalarIn encBool (fun q => (encScalarIn q).length)
  btrue : ComputableInSpace (fun _ : NisanScalars × Option Bool × Bool => true)
    encScalarIn encBool (fun q => (encScalarIn q).length)

attribute [local irreducible] ComputableInSpace in
private theorem scalarInBudgets : ScalarInBudgets := by
  open ComputableInSpace in
  have hsc := fst encNisanScalars (encProd (encOption encBool) encBool)
  have htail := snd encNisanScalars (encProd (encOption encBool) encBool)
  have hp := encNisanScalars_p_budget hsc
  exact ⟨hsc, fst' htail, snd' htail, hp, encNisanParams_m_budget hp, encNisanParams_B_budget hp,
    encNisanParams_N_budget hp, encNisanParams_u0_budget hp, encNisanParams_dLvl_budget hp,
    encNisanParams_twoPowDLvl_budget hp, encNisanParams_twoPowB_budget hp,
    encNisanParams_twoPow2B_budget hp, encNisanScalars_lvl_budget hsc,
    encNisanScalars_twoPowLvl_budget hsc, encNisanScalars_hCand_budget hsc,
    encNisanScalars_q1_budget hsc, encNisanScalars_q3_budget hsc, encNisanScalars_q2_budget hsc,
    encNisanScalars_totalErr_budget hsc, encNisanScalars_sumProd_budget hsc,
    encNisanScalars_cnt1_budget hsc, encNisanScalars_phase_budget hsc,
    encNisanScalars_x_budget hsc, encNisanScalars_accCnt_budget hsc, encNisanScalars_r_budget hsc,
    encNisanScalars_cur_budget hsc, budget_const 0, budget_const false, budget_const true⟩

/-- Active walk / seed-advance branch (`x < twoPowB`) of `scalarNext`. -/
private noncomputable def scalarNextWalk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (q : NisanScalars × Option Bool × Bool) :
    NisanScalars × Bool :=
  let sc := q.1
  if sc.r < walkLenOf sc then
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
      sc.cnt1, sc.phase, sc.x, sc.accCnt, sc.r + 1,
      MultiTapePTM.ConfigurationGraph.coinSuccID M sc.p.B sc.p.m sc.cur q.2.1 q.2.2⟩, false)
  else
    let newAcc := if walkHitOf k (State := State) sc then sc.accCnt + 1 else sc.accCnt
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3, sc.q2, sc.totalErr, sc.sumProd,
      sc.cnt1, sc.phase, sc.x + 1, newAcc, 0, startVertexOf sc⟩, false)

/-- Phase-2 pair/candidate/level transition branch of `scalarNext`. -/
private def scalarNextPhase2 (q : NisanScalars × Option Bool × Bool) : NisanScalars × Bool :=
  let sc := q.1
  let lhs := sc.p.twoPowB * sc.accCnt
  let newErr := sc.totalErr + ((lhs - sc.sumProd) + (sc.sumProd - lhs))
  if sc.q3 + 1 < sc.p.N then
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1, sc.q3 + 1, 0, newErr, 0, 0,
      0, 0, 0, 0, sc.q1⟩, false)
  else if sc.q1 + 1 < sc.p.N then
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand, sc.q1 + 1, 0, 0, newErr, 0, 0,
      0, 0, 0, 0, sc.q1 + 1⟩, false)
  else if 8 * sc.p.twoPowDLvl * newErr ≤ sc.p.twoPow2B then
    let nextLvl := sc.lvl + 1
    let nextTwoPow := sc.twoPowLvl + sc.twoPowLvl
    if nextLvl < sc.p.dLvl then
      (⟨sc.p, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, true)
    else
      (⟨sc.p, nextLvl, nextTwoPow, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, sc.p.u0⟩, true)
  else
    (⟨sc.p, sc.lvl, sc.twoPowLvl, sc.hCand + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, false)

attribute [local irreducible] ComputableInSpace in
/-- Space certificate for `scalarNextWalk`. -/
private theorem scalarNext_walk_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ComputableInSpace (scalarNextWalk M) encScalarIn (encProd encNisanScalars encBool)
      (fun q => (encScalarIn q).length) := by
  open ComputableInSpace in
  have B := scalarInBudgets
  have hwl := budget_ite (budget_natEq B.phase (budget_const 2))
    (budget_natAdd B.twoPowLvl B.twoPowLvl) B.twoPowLvl
  have hsv := budget_ite (budget_natEq B.phase B.zero) B.q1
    (budget_ite (budget_natEq B.phase (budget_const 1)) B.q2
      (budget_ite (budget_natEq B.phase (budget_const 2)) B.q1 B.u0))
  have hhit := budget_ite (budget_natEq B.phase B.zero) (budget_natEq B.cur B.q2)
    (budget_ite (budget_natEq B.phase (budget_const 1)) (budget_natEq B.cur B.q3)
      (budget_ite (budget_natEq B.phase (budget_const 2)) (budget_natEq B.cur B.q3)
        (bad_budget (k := k) (State := State) B.B B.m B.cur)))
  have hnextCur := MultiTapePTM.ConfigurationGraph.coinSuccID_budget M B.B B.m B.cur B.sym B.coin
  have hbr_walk := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3 B.q2 B.totalErr B.sumProd
      B.cnt1 B.phase B.x B.accCnt (budget_natSucc B.r) hnextCur) B.bfalse
  have hbr_xdone := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3 B.q2 B.totalErr B.sumProd
      B.cnt1 B.phase (budget_natSucc B.x) (budget_ite hhit (budget_natSucc B.accCnt) B.accCnt)
      B.zero hsv) B.bfalse
  refine (budget_ite (budget_natLt B.r hwl) hbr_walk hbr_xdone).of_enc_eq fun q =>
    congrArg (encProd encNisanScalars encBool) ?_
  dsimp only [scalarNextWalk, walkLenOf, startVertexOf, walkHitOf]
  simp only [decide_eq_true_eq]
  rfl

attribute [local irreducible] ComputableInSpace in
/-- Space certificate for `scalarNextPhase2`. -/
private theorem scalarNext_phase2_inSpace :
    ComputableInSpace scalarNextPhase2 encScalarIn (encProd encNisanScalars encBool)
      (fun q => (encScalarIn q).length) := by
  open ComputableInSpace in
  have B := scalarInBudgets
  have hlhs := budget_natMul B.twoPowB B.accCnt
  have hdiff := budget_natAdd (budget_natSub hlhs B.sumProd) (budget_natSub B.sumProd hlhs)
  have hnewErr := budget_natAdd B.totalErr hdiff
  have hbr_q3 := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 (budget_natSucc B.q3) B.zero
      hnewErr B.zero B.zero B.zero B.zero B.zero B.zero B.q1) B.bfalse
  have hbr_q1 := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand (budget_natSucc B.q1) B.zero B.zero
      hnewErr B.zero B.zero B.zero B.zero B.zero B.zero (budget_natSucc B.q1)) B.bfalse
  have hgoodTest := budget_finite (encC := encBool) not
    (budget_natLt B.twoPow2B (budget_natMul (budget_natMul (budget_const 8) B.twoPowDLvl) hnewErr))
  have hnextLvl := budget_natSucc B.lvl
  have hnext2 := budget_natAdd B.twoPowLvl B.twoPowLvl
  have hbr_lvl := budget_prod
    (encNisanScalars_mk_budget B.p hnextLvl hnext2 B.zero B.zero B.zero B.zero B.zero B.zero
      B.zero B.zero B.zero B.zero B.zero B.zero) B.btrue
  have hbr_fin := budget_prod
    (encNisanScalars_mk_budget B.p hnextLvl hnext2 B.zero B.zero B.zero B.zero B.zero B.zero
      B.zero (budget_const 3) B.zero B.zero B.zero B.u0) B.btrue
  have hbr_bad := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl (budget_natSucc B.hCand) B.zero B.zero
      B.zero B.zero B.zero B.zero B.zero B.zero B.zero B.zero B.zero) B.bfalse
  have hall := budget_ite (budget_natLt (budget_natSucc B.q3) B.N) hbr_q3
    (budget_ite (budget_natLt (budget_natSucc B.q1) B.N) hbr_q1
      (budget_ite hgoodTest (budget_ite (budget_natLt hnextLvl B.dLvl) hbr_lvl hbr_fin) hbr_bad))
  refine hall.of_enc_eq fun q => congrArg (encProd encNisanScalars encBool) ?_
  dsimp only [scalarNextPhase2]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

attribute [local irreducible] ComputableInSpace in
/-- The entire scalar transition `scalarNext M` runs in linear workspace `O(|encNisanScalars sc|)`
and hence (by `computableInSpace_exists_inO_two_pow`) in simultaneous `2 ^ O(|sc|)` time and
`O(|sc|)` space. -/
private theorem scalarNext_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ComputableInSpace (scalarNext M) encScalarIn (encProd encNisanScalars encBool)
      (fun q => (encScalarIn q).length) := by
  open ComputableInSpace in
  have B := scalarInBudgets
  have hbr_p0 := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3 B.q2 B.totalErr B.sumProd
      B.accCnt (budget_const 1) B.zero B.zero B.zero B.q2) B.bfalse
  have hnewSum := budget_natAdd B.sumProd (budget_natMul B.cnt1 B.accCnt)
  have hbr_p1 := budget_ite (budget_natLt (budget_natSucc B.q2) B.N)
    (budget_prod (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3
      (budget_natSucc B.q2) B.totalErr hnewSum B.cnt1 B.zero B.zero B.zero B.zero B.q1) B.bfalse)
    (budget_prod (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3 B.q2
      B.totalErr hnewSum B.cnt1 (budget_const 2) B.zero B.zero B.zero B.q1) B.bfalse)
  have hbr_p3 := budget_prod
    (encNisanScalars_mk_budget B.p B.lvl B.twoPowLvl B.hCand B.q1 B.q3 B.q2 B.totalErr B.sumProd
      B.cnt1 (budget_const 4) B.x B.accCnt B.r B.cur) B.bfalse
  have hge4 := budget_finite (encC := encBool) not (budget_natLt B.phase (budget_const 4))
  have hall := budget_ite hge4 (budget_prod B.sc B.bfalse)
    (budget_ite (budget_natLt B.x B.twoPowB) (scalarNext_walk_inSpace M)
      (budget_ite (budget_natEq B.phase B.zero) hbr_p0
        (budget_ite (budget_natEq B.phase (budget_const 1)) hbr_p1
          (budget_ite (budget_natEq B.phase (budget_const 2)) scalarNext_phase2_inSpace hbr_p3))))
  refine hall.of_enc_eq fun q => congrArg (encProd encNisanScalars encBool) ?_
  dsimp only [scalarNext, scalarNextWalk, scalarNextPhase2]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

/-- Arguments of one `foldl` step inside `coinBit`: `(b, r, rem, y)`. -/
private structure FoldCoinState where
  b : ℕ
  r : ℕ
  rem : ℕ
  y : ℕ

private enc_structure encFoldCoinState : FoldCoinState where
  b : encNat, r : encNat, rem : encNat, y : encNat

private def foldCoinStep (p : FoldCoinState × ℕ) : FoldCoinState :=
  ⟨p.1.b, p.1.r, p.1.rem - 1,
    if p.1.r.testBit (p.1.rem - 1) then toeplitzHashNat p.1.b p.2 0 p.1.y else p.1.y⟩

private theorem foldCoinStep_inSpace :
    ComputableInSpace foldCoinStep (encProd encFoldCoinState encNat) encFoldCoinState
      (fun p => (encProd encFoldCoinState encNat p).length) := by
  open ComputableInSpace in
  have hs := fst encFoldCoinState encNat
  have hh := snd encFoldCoinState encNat
  have hb := encFoldCoinState_b_budget hs
  have hr := encFoldCoinState_r_budget hs
  have hrem := budget_natPred (encFoldCoinState_rem_budget hs)
  have hy := encFoldCoinState_y_budget hs
  have hbit := budget_comp_lin natTestBit (linear_mul 32) (budget_prod hr hrem)
  have hhash := budget_comp_lin computableInSpace_toeplitzHashNat (.refl _)
    (encToeplitzHashArgs_mk_budget hb hh (budget_const 0) hy)
  exact (encFoldCoinState_mk_budget hb hr hrem (budget_ite hbit hhash hy)).of_enc_eq fun _ => rfl

private theorem coinBit_init_inSpace :
    ComputableInSpace
      (fun a : CoinArgs =>
        (⟨a.b, a.r, a.lvl,
          if a.phase = 2 then
            if a.r.testBit a.lvl then toeplitzHashNat a.b a.hCand 0 a.x else a.x
          else a.x⟩ : FoldCoinState))
      encCoinArgs encFoldCoinState (fun a => (encCoinArgs a).length) := by
  open ComputableInSpace in
  have ha := budget_id (enc := encCoinArgs) (.refl _)
  have hb := encCoinArgs_b_budget ha
  have hlvl := encCoinArgs_lvl_budget ha
  have hhC := encCoinArgs_hCand_budget ha
  have hph := encCoinArgs_phase_budget ha
  have hx := encCoinArgs_x_budget ha
  have hr := encCoinArgs_r_budget ha
  have hbit := budget_comp_lin natTestBit (linear_mul 32) (budget_prod hr hlvl)
  have hhash := budget_comp_lin computableInSpace_toeplitzHashNat (.refl _)
    (encToeplitzHashArgs_mk_budget hb hhC (budget_const 0) hx)
  have hy0 := budget_ite (budget_natEq hph (budget_const 2)) (budget_ite hbit hhash hx) hx
  exact (encFoldCoinState_mk_budget hb hr hlvl hy0).of_enc_eq fun a => by
    simp only [decide_eq_true_eq]

private theorem foldl_foldCoinStep_eq (hs : List ℕ) (s : FoldCoinState) :
    hs.foldl (fun st h => foldCoinStep (st, h)) s =
      let res := hs.foldl (fun p h =>
        (p.1 - 1, if s.r.testBit (p.1 - 1) then toeplitzHashNat s.b h 0 p.2 else p.2))
        (s.rem, s.y)
      ⟨s.b, s.r, res.1, res.2⟩ := by
  induction hs generalizing s with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons, foldCoinStep]
    exact ih _

private def coinBitInit (p : List ℕ × CoinArgs) : FoldCoinState :=
  ⟨p.2.b, p.2.r, p.2.lvl,
    if p.2.phase = 2 then
      if p.2.r.testBit p.2.lvl then toeplitzHashNat p.2.b p.2.hCand 0 p.2.x else p.2.x
    else p.2.x⟩

private theorem foldCoinStep_take_len (p : List ℕ × CoinArgs) (i : ℕ) :
    (encFoldCoinState ((p.1.take i).foldl (fun st h => foldCoinStep (st, h))
      (coinBitInit p))).length ≤ 8 * ((encCoinArgs p.2).length + p.2.b + 1) := by
  have hy_bound : ∀ j,
      let st := (p.1.take j).foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p)
      st.b = p.2.b ∧ st.r = p.2.r ∧ st.rem ≤ p.2.lvl ∧
      (encNat st.y).length ≤ (encNat p.2.x).length + p.2.b := by
    intro j
    induction j with
    | zero =>
      rw [List.take_zero, List.foldl_nil]
      refine ⟨rfl, rfl, le_rfl, ?_⟩
      dsimp only [coinBitInit]
      split_ifs
      · exact (length_encNat_le_of_lt_two_pow (toeplitzHashNat_lt ..)).trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    | succ j ih =>
      by_cases hj : j < p.1.length
      · rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hb, hr, hrem, hy⟩ := ih
        refine ⟨hb, hr, (Nat.sub_le _ 1).trans hrem, ?_⟩
        rw [foldCoinStep]; dsimp only
        split_ifs
        · rw [hb]
          exact (length_encNat_le_of_lt_two_pow (toeplitzHashNat_lt ..)).trans (Nat.le_add_left _ _)
        · exact hy
      · rw [List.take_of_length_le (by omega : p.1.length ≤ j + 1)]
        rw [List.take_of_length_le (by omega : p.1.length ≤ j)] at ih
        exact ih
  obtain ⟨hb, hr, hrem, hy⟩ := hy_bound i
  have hremL := length_encNat_mono hrem
  have hbL := encCoinArgs_b_length_le p.2
  have hrL := encCoinArgs_r_length_le p.2
  have hlvlL := encCoinArgs_lvl_length_le p.2
  have hxL := encCoinArgs_x_length_le p.2
  simp only [encFoldCoinState_apply, encFoldCoinStateFields, length_encProd, hb, hr]
  omega

private theorem mul_add_two_pow_le {a M E : ℕ} (ha : 1 ≤ a) :
    (a * M + 2) * 2 ^ E ≤ a * ((M + 2) * 2 ^ E) := by
  have h : a * M + 2 ≤ a * (M + 2) := by nlinarith
  calc _ ≤ (a * (M + 2)) * 2 ^ E := Nat.mul_le_mul_right _ h
    _ = a * ((M + 2) * 2 ^ E) := by ring

private theorem coinBit_time_bound (p : List ℕ × CoinArgs) (K0 K1 Kb : ℕ) :
    let encP := encProd (encList encNat) encCoinArgs
    let K := 20 * (K0 + K1 + Kb + 1)
    let Mfn := listMax (fun h => (encNat h).length) p.1 + (encCoinArgs p.2).length + p.2.b + 4
    let finSt := p.1.foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p)
    (encP p).length +
      ((encP p).length + ((encCoinArgs p.2).length + 2) * 2 ^ (K0 * (encCoinArgs p.2).length)) +
      (p.1.length + 1) * ((18 * Mfn + 2) * 2 ^ (K * Mfn) +
        8 * ((encCoinArgs p.2).length + p.2.b + 1) + (encList encNat p.1).length) +
      ((encFoldCoinState finSt).length + 2) * 2 ^ (Kb * (encFoldCoinState finSt).length) ≤
      100 * ((p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn)) + 1) := by
  intro encP K Mfn finSt
  have hfin_len : (encFoldCoinState finSt).length ≤ 8 * ((encCoinArgs p.2).length + p.2.b + 1) := by
    simpa only [List.take_length] using foldCoinStep_take_len p p.1.length
  have hM_ge : (encCoinArgs p.2).length + p.2.b + 1 ≤ Mfn := by dsimp only [Mfn]; omega
  have h0_le : ((encCoinArgs p.2).length + 2) * 2 ^ (K0 * (encCoinArgs p.2).length) ≤
      (Mfn + 2) * 2 ^ (K * Mfn) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (by dsimp only [K]; nlinarith))
  have hb_le : ((encFoldCoinState finSt).length + 2) * 2 ^ (Kb * (encFoldCoinState finSt).length) ≤
      (8 * Mfn + 2) * 2 ^ (K * Mfn) := by
    refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos ?_)
    have hKb : Kb * 8 ≤ K := by dsimp only [K]; omega
    calc Kb * _ ≤ Kb * (8 * Mfn) := Nat.mul_le_mul_left Kb (by omega)
      _ = (Kb * 8) * Mfn := (Nat.mul_assoc ..).symm
      _ ≤ K * Mfn := Nat.mul_le_mul_right _ hKb
  have hlen_p1 : (encList encNat p.1).length ≤ (encP p).length := by
    simp only [encP, length_encProd]; omega
  have h8m : 8 * ((encCoinArgs p.2).length + p.2.b + 1) ≤ 8 * ((Mfn + 2) * 2 ^ (K * Mfn)) :=
    Nat.mul_le_mul_left 8 ((by omega : _ ≤ Mfn + 2).trans (Nat.le_mul_of_pos_right _
      Nat.one_le_two_pow))
  have h18m := mul_add_two_pow_le (a := 18) (M := Mfn) (E := K * Mfn) (by decide)
  have h8b := mul_add_two_pow_le (a := 8) (M := Mfn) (E := K * Mfn) (by decide)
  have hprod_le : (Mfn + 2) * 2 ^ (K * Mfn) ≤
      (p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn)) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlen_le : (encP p).length ≤
      (p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn)) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hround_le : (p.1.length + 1) * ((18 * Mfn + 2) * 2 ^ (K * Mfn) +
      8 * ((encCoinArgs p.2).length + p.2.b + 1) + (encList encNat p.1).length) ≤
      27 * ((p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) := by
    calc _ ≤ (p.1.length + 1) * (26 * ((Mfn + 2) * 2 ^ (K * Mfn)) + (encP p).length) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (p.1.length + 1) * (27 * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 27 * ((p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) := by ring
  omega

/-- `coinBit` via `ComputableInO.foldl` over `hs`: time is exponential only in the `O(log m)`
scalar/seed size (hence `poly(m)`), and workspace is linear in
`|encList encNat hs| + |encCoinArgs a|` (hence `O(log² m)`). -/
private theorem coinBit_exists_inO :
    ∃ K : ℕ, ComputableInO (fun p : List ℕ × CoinArgs => coinBit p.1 p.2)
      (encProd (encList encNat) encCoinArgs) encBool
      (fun p =>
        let M := listMax (fun h => (encNat h).length) p.1 + (encCoinArgs p.2).length + p.2.b + 4
        (p.1.length + 1) * ((encProd (encList encNat) encCoinArgs p).length +
          (M + 2) * 2 ^ (K * M)))
      (fun p => (encProd (encList encNat) encCoinArgs p).length + p.2.b) := by
  obtain ⟨K1, hstepO⟩ := computableInSpace_exists_inO_two_pow foldCoinStep_inSpace
  obtain ⟨K0, hinitO⟩ := computableInSpace_exists_inO_two_pow coinBit_init_inSpace
  have hbit_sp : ComputableInSpace (fun s : FoldCoinState => s.y.testBit 0) encFoldCoinState encBool
      (fun s => (encFoldCoinState s).length) :=
    ComputableInSpace.budget_comp_lin (g := fun q : ℕ × ℕ => q.1.testBit q.2)
      ComputableInSpace.natTestBit (ComputableInSpace.linear_mul 32)
      (ComputableInSpace.budget_prod
        (encFoldCoinState_y_budget (ComputableInSpace.budget_id (.refl _)))
        (ComputableInSpace.budget_const 0))
  obtain ⟨Kb, hbitO⟩ := computableInSpace_exists_inO_two_pow hbit_sp
  let encP := encProd (encList encNat) encCoinArgs
  let K := 20 * (K0 + K1 + Kb + 1)
  let Mfn (p : List ℕ × CoinArgs) : ℕ :=
    listMax (fun h => (encNat h).length) p.1 + (encCoinArgs p.2).length + p.2.b + 4
  have hpair_len (p : List ℕ × CoinArgs) (i : ℕ) (hi : i < p.1.length) :
      (encProd encFoldCoinState encNat
        ((p.1.take i).foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p), p.1[i])).length ≤
        18 * Mfn p := by
    have h1 := foldCoinStep_take_len p i
    have h2 : (encNat p.1[i]).length ≤ listMax (fun h => (encNat h).length) p.1 :=
      le_listMax (f := fun h => (encNat h).length) (List.getElem_mem hi)
    simp only [length_encProd, Mfn]; omega
  have hfold := ComputableInO.foldl (encA := encNat) (encL := encList encNat)
    (step := fun st h => foldCoinStep (st, h))
    (ComputableInO.fst (encList encNat) encCoinArgs)
    (hinitO.comp (ComputableInO.snd (encList encNat) encCoinArgs)) hstepO
    (R := fun p => (18 * Mfn p + 2) * 2 ^ (K * Mfn p)) (Q := fun p => 18 * Mfn p)
    (B := fun p => 8 * ((encCoinArgs p.2).length + p.2.b + 1))
    (fun p i hi => by
      have hpl := hpair_len p i hi
      dsimp only [coinBitInit] at hpl
      dsimp only [Function.comp_apply]
      refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos ?_)
      have hK1 : K1 * 18 ≤ K := by dsimp only [K]; omega
      calc K1 * _ ≤ K1 * (18 * Mfn p) := Nat.mul_le_mul_left K1 hpl
        _ = (K1 * 18) * Mfn p := (Nat.mul_assoc ..).symm
        _ ≤ K * Mfn p := Nat.mul_le_mul_right _ hK1)
    (fun p i hi => by dsimp only [Function.comp_apply]; exact hpair_len p i hi)
    (fun p i _ => by dsimp only [Function.comp_apply]; exact foldCoinStep_take_len p i)
  refine ⟨K, ((hbitO.comp hfold).of_enc_eq fun p => ?_).mono 100
    (fun p => coinBit_time_bound p K0 K1 Kb) (fun p => ?_)⟩
  · dsimp only [Function.comp_apply, coinBit]; rw [foldl_foldCoinStep_eq]
  · dsimp only [Function.comp_apply]
    have hfin_len := by simpa only [List.take_length] using foldCoinStep_take_len p p.1.length
    have hmax_le : listMax (fun h => (encNat h).length) p.1 ≤ (encList encNat p.1).length :=
      listMax_le fun h hh => length_le_encList_of_mem encNat hh
    have hlen_p1 : (encList encNat p.1).length ≤ (encP p).length := by
      simp only [encP, length_encProd]; omega
    have hlen_p2 : (encCoinArgs p.2).length ≤ (encP p).length := by
      simp only [encP, length_encProd]; omega
    dsimp only [Mfn, encP, coinBitInit] at hlen_p1 hlen_p2 hfin_len hmax_le ⊢
    omega

private theorem dLvl_le_mul_log2_succ (d n : ℕ) :
    d * (Nat.log2 n + 2) + 1 ≤ (2 * d + 1) * (Nat.log2 n + 1) := by
  calc d * (Nat.log2 n + 2) + 1
      ≤ d * (2 * (Nat.log2 n + 1)) + (Nat.log2 n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left d (by omega)) (Nat.succ_pos _)
    _ = (2 * d + 1) * (Nat.log2 n + 1) := by ring

private theorem b_le_Cb_mul_log2_succ (E_N d n : ℕ) :
    2 * (2 * (E_N * (Nat.log2 n + 2)) + (d * (Nat.log2 n + 2) + 1) + 3) ≤
      (8 * E_N + 4 * d + 10) * (Nat.log2 n + 1) := by
  have h1 : E_N * (Nat.log2 n + 2) ≤ 2 * E_N * (Nat.log2 n + 1) := by
    calc E_N * (Nat.log2 n + 2) ≤ E_N * (2 * (Nat.log2 n + 1)) := Nat.mul_le_mul_left E_N (by omega)
      _ = 2 * E_N * (Nat.log2 n + 1) := by ring
  have h2 := dLvl_le_mul_log2_succ d n
  have hpos : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  calc 2 * (2 * (E_N * (Nat.log2 n + 2)) + (d * (Nat.log2 n + 2) + 1) + 3)
      ≤ 2 * (2 * (2 * E_N * (Nat.log2 n + 1)) + (2 * d + 1) * (Nat.log2 n + 1) +
          4 * (Nat.log2 n + 1)) := by omega
    _ = (8 * E_N + 4 * d + 10) * (Nat.log2 n + 1) := by ring

attribute [local irreducible] ComputableInSpace in
/-- `mkNisanStart` is computable in `O(log₂ |enc a|)` space, and hence in simultaneous
`poly(|enc a|)` time and `O(log₂ |enc a|)` space. -/
private theorem nisanStart_inSpace {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) :
    ComputableInSpace (fun a : α => mkNisanStart k M D d (enc a).length) enc encNisanState
      (fun a => Nat.log2 (enc a).length) := by
  open ComputableInSpace in
  let S (a : α) : ℕ := Nat.log2 (enc a).length
  let dLvlFn (a : α) : ℕ := d * (S a + 2) + 1
  let logNFn (a : α) : ℕ := D * Fintype.card (Register k) * (S a + 2)
  let bFn (a : α) : ℕ := 2 * (2 * logNFn a + dLvlFn a + 3)
  have hm : ComputableInSpace (fun a : α => (enc a).length) enc encNat S :=
    ((ComputableInLogSpace.unaryToBinary ComputableInLogSpace.bitsLength).inSpace_of_length_log
      ⟨1, fun w => by
        simpa only [one_mul, encBits_apply] using length_encNat_le_log2 (le_refl w.length)⟩
    ).of_encIn_eq enc fun a => (encBits_apply (enc a)).symm
  have hℓ : ComputableInSpace S enc encNat S :=
    ((ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryLog2 ComputableInLogSpace.bitsLength)).inSpace_of_length_log
      ⟨1, fun w => by
        simpa only [one_mul, encBits_apply] using
          length_encNat_le_log2 (Nat.log2_le_self w.length)⟩
    ).of_encIn_eq enc fun a => (encBits_apply (enc a)).symm
  have hB := radix_budget D hm
  have hN := vertexBound_budget (k := k) hB
  have hu0 := startID_budget M.toNTM hB
  have hℓ2 := budget_natAdd hℓ (budget_const 2)
  have hdLvl : ComputableInSpace dLvlFn enc encNat S :=
    budget_natAdd (budget_natMul (budget_const d) hℓ2) (budget_const 1)
  have hlogN : ComputableInSpace logNFn enc encNat S :=
    budget_natMul (budget_const (D * Fintype.card (Register k))) hℓ2
  have hb : ComputableInSpace bFn enc encNat S :=
    budget_natMul (budget_const 2)
      (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hlogN) hdLvl) (budget_const 3))
  have h2pow_lin (e : α → ℕ) (he : ComputableInSpace e enc encNat S)
      (C : ℕ) (hC : ∀ a, e a ≤ C * (S a + 1)) :
      ComputableInSpace (fun a => 2 ^ e a) enc encNat S :=
    budget_natPow_variable (budget_const 2) he
      ⟨4 * C + 4, fun a => by
        have h2len : (encNat 2).length = 2 := rfl
        have hlen := length_encNat_le_self (e a)
        have hea := hC a
        dsimp only [S] at hea ⊢; rw [h2len]; nlinarith⟩
  have h2d := h2pow_lin dLvlFn hdLvl (2 * d + 1) fun a => dLvl_le_mul_log2_succ d (enc a).length
  let Cb : ℕ := 8 * (D * Fintype.card (Register k)) + 4 * d + 10
  have hb_le (a : α) : bFn a ≤ Cb * (S a + 1) := b_le_Cb_mul_log2_succ _ d (enc a).length
  have h2b := h2pow_lin bFn hb Cb hb_le
  have h22b := h2pow_lin (fun a => 2 * bFn a) (budget_natMul (budget_const 2) hb) (2 * Cb)
    fun a => by have := hb_le a; nlinarith
  have h23b := h2pow_lin (fun a => 3 * bFn a - 1)
    (budget_natSub (budget_natMul (budget_const 3) hb) (budget_const 1)) (3 * Cb)
    fun a => (Nat.sub_le _ 1).trans (by have := hb_le a; nlinarith)
  have hp :
      ComputableInSpace (fun a => mkNisanParams k M D d (enc a).length) enc encNisanParams S :=
    (encNisanParams_mk_budget hm hB hN hu0 hdLvl h2d hb h2b h22b h23b).of_enc_eq fun _ => rfl
  have h0 : ComputableInSpace (fun _ : α => (0 : ℕ)) enc encNat S := budget_const 0
  have hsc := encNisanScalars_mk_budget hp h0 (budget_const 1) h0 h0 h0 h0 h0 h0 h0 h0 h0 h0 h0 h0
  exact (encNisanState_mk_budget (budget_const ([] : List ℕ)) hsc).of_enc_eq fun _ => rfl

private theorem length_encNisanParams_le (P : NisanParams) :
    (encNisanParams P).length ≤
      2 * ((encNat P.m).length + (encNat P.B).length + (encNat P.N).length + (encNat P.u0).length +
        (encNat P.dLvl).length + (encNat P.twoPowDLvl).length + (encNat P.b).length +
        (encNat P.twoPowB).length + (encNat P.twoPow2B).length +
        (encNat P.twoPow3B1).length) + 10 := by
  simp only [encNisanParams_apply, encNisanParamsFields, length_encProd]
  omega

private theorem length_encNisanScalars_le (sc : NisanScalars) :
    (encNisanScalars sc).length ≤
      2 * ((encNisanParams sc.p).length + (encNat sc.lvl).length + (encNat sc.twoPowLvl).length +
        (encNat sc.hCand).length + (encNat sc.q1).length + (encNat sc.q3).length +
        (encNat sc.q2).length + (encNat sc.totalErr).length + (encNat sc.sumProd).length +
        (encNat sc.cnt1).length + (encNat sc.phase).length + (encNat sc.x).length +
        (encNat sc.accCnt).length + (encNat sc.r).length + (encNat sc.cur).length) + 16 := by
  simp only [encNisanScalars_apply, encNisanScalarsFields, length_encProd]
  omega

private theorem length_encNat_two_pow_le {e C : ℕ} (h : e ≤ C) :
    (encNat (2 ^ e)).length ≤ C + 1 :=
  length_encNat_le_of_lt_two_pow ((Nat.pow_le_pow_right two_pos h).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))

/-- Per-field encoding length bounds for `pOf M D d w`. -/
private theorem validParams_lengths_le {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool)
    (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let ℓ := Nat.log2 w.length
    let P := pOf M D d w
    let E_N := D * Fintype.card (Register k)
    let C_b := 8 * E_N + 4 * d + 10
    let C_d := 2 * d + 1
    let K0 := E_N + D + C_b + C_d + 10
    (encNat P.N).length ≤ E_N * (ℓ + 2) + 1 ∧
    P.dLvl ≤ C_d * (ℓ + 1) ∧
    (encNat P.twoPowDLvl).length ≤ C_d * (ℓ + 1) + 1 ∧
    P.b ≤ C_b * (ℓ + 1) ∧
    (encNat P.twoPowB).length ≤ C_b * (ℓ + 1) + 1 ∧
    (encNat P.twoPow2B).length ≤ 2 * C_b * (ℓ + 1) + 1 ∧
    (encNat P.twoPow3B1).length ≤ 3 * C_b * (ℓ + 1) + 1 ∧
    (encNisanParams P).length ≤ 30 * (K0 * (ℓ + 1)) := by
  dsimp only
  set ℓ := Nat.log2 w.length
  let P := pOf M D d w
  set E_N := D * Fintype.card (Register k)
  set C_b := 8 * E_N + 4 * d + 10
  set C_d := 2 * d + 1
  set K0 := E_N + D + C_b + C_d + 10
  have hm2_le : w.length + 2 ≤ 2 ^ (ℓ + 2) := by
    have : w.length < 2 ^ (ℓ + 1) := Nat.lt_log2_self
    rw [pow_succ]
    omega
  have hm_len : (encNat P.m).length ≤ ℓ + 1 := length_encNat_le_log2 (le_refl w.length)
  have hB_len : (encNat P.B).length ≤ D * (ℓ + 2) + 1 :=
    length_encNat_le_of_lt_two_pow (by
      dsimp only [P, pOf, mkNisanParams, radix]
      calc (w.length + 2) ^ D ≤ (2 ^ (ℓ + 2)) ^ D := Nat.pow_le_pow_left hm2_le D
        _ = 2 ^ (D * (ℓ + 2)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (D * (ℓ + 2) + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hN_len : (encNat P.N).length ≤ E_N * (ℓ + 2) + 1 :=
    length_encNat_le_of_lt_two_pow (by
      dsimp only [P, pOf, mkNisanParams]
      rw [vertexBound_eq_pow]
      calc (w.length + 2) ^ E_N ≤ (2 ^ (ℓ + 2)) ^ E_N := Nat.pow_le_pow_left hm2_le _
        _ = 2 ^ (E_N * (ℓ + 2)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (E_N * (ℓ + 2) + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hu0_len : (encNat P.u0).length ≤ E_N * (ℓ + 2) + 1 :=
    (length_encNat_mono hu0_lt.le).trans hN_len
  have hdLvl_le : P.dLvl ≤ C_d * (ℓ + 1) := dLvl_le_mul_log2_succ d w.length
  have hdLvl_len : (encNat P.dLvl).length ≤ C_d * (ℓ + 1) :=
    (length_encNat_le_self _).trans hdLvl_le
  have h2d_len : (encNat P.twoPowDLvl).length ≤ C_d * (ℓ + 1) + 1 :=
    length_encNat_two_pow_le hdLvl_le
  have hb_le : P.b ≤ C_b * (ℓ + 1) := b_le_Cb_mul_log2_succ E_N d w.length
  have hb_len : (encNat P.b).length ≤ C_b * (ℓ + 1) := (length_encNat_le_self _).trans hb_le
  have h2b_len : (encNat P.twoPowB).length ≤ C_b * (ℓ + 1) + 1 := length_encNat_two_pow_le hb_le
  have h22b_len : (encNat P.twoPow2B).length ≤ 2 * C_b * (ℓ + 1) + 1 :=
    length_encNat_two_pow_le ((Nat.mul_le_mul_left 2 hb_le).trans_eq (Nat.mul_assoc ..).symm)
  have h23b_len : (encNat P.twoPow3B1).length ≤ 3 * C_b * (ℓ + 1) + 1 :=
    length_encNat_two_pow_le
      ((Nat.sub_le _ 1).trans ((Nat.mul_le_mul_left 3 hb_le).trans_eq (Nat.mul_assoc ..).symm))
  refine ⟨hN_len, hdLvl_le, h2d_len, hb_le, h2b_len, h22b_len, h23b_len, ?_⟩
  have hD_le : D * (ℓ + 2) ≤ 2 * (D * (ℓ + 1)) :=
    (Nat.mul_le_mul_left D (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have hEN_le : E_N * (ℓ + 2) ≤ 2 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left E_N (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by dsimp only [K0]; ring
  have hle := length_encNisanParams_le P
  have h2Cb : 2 * C_b * (ℓ + 1) = 2 * (C_b * (ℓ + 1)) := by ring
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  dsimp only [P] at hm_len hB_len hN_len hu0_len hdLvl_len h2d_len
  dsimp only [P] at hb_len h2b_len h22b_len h23b_len hle ⊢
  omega

/-- Shared encoding-length bounds for the five scalar fields appearing in both `encNisanScalars`
and `encCoinArgs`. -/
private theorem validScalars_common_field_lengths {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let ℓ := Nat.log2 w.length
    let E_N := D * Fintype.card (Register k)
    let C_b := 8 * E_N + 4 * d + 10
    let C_d := 2 * d + 1
    (encNat s.sc.lvl).length ≤ C_d * (ℓ + 1) ∧
    (encNat s.sc.hCand).length ≤ 3 * C_b * (ℓ + 1) + 1 ∧
    (encNat s.sc.phase).length ≤ 4 ∧
    (encNat s.sc.x).length ≤ C_b * (ℓ + 1) + 1 ∧
    (encNat s.sc.r).length ≤ C_d * (ℓ + 1) + 3 := by
  dsimp only
  obtain ⟨_, hdLvl_le, h2d_len, _, h2b_len, _, h23b_len, _⟩ :=
    validParams_lengths_le M D d w hu0_lt
  obtain ⟨_, _, hlvl_le, _, _, hhC_le, _, _, _, _, _, _, hph_le, hx_le, _, hr_le, _⟩ := hvs
  refine ⟨(length_encNat_mono hlvl_le).trans ((length_encNat_le_self _).trans hdLvl_le),
    (length_encNat_mono hhC_le).trans h23b_len, (length_encNat_le_self _).trans hph_le,
    (length_encNat_mono hx_le).trans h2b_len, ?_⟩
  have h1 := (length_encNat_mono hr_le).trans (length_encNat_mul_le 2 _)
  have h2len : (encNat 2).length = 2 := rfl
  omega

/-- Encoding length bound on `s.sc` under `ValidState`. -/
private theorem validScalars_enc_length_le {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let ℓ := Nat.log2 w.length
    let E_N := D * Fintype.card (Register k)
    let C_b := 8 * E_N + 4 * d + 10
    let C_d := 2 * d + 1
    let K0 := E_N + D + C_b + C_d + 10
    (encNisanScalars s.sc).length ≤ 2000 * K0 * (ℓ + 1) := by
  dsimp only
  obtain ⟨hN_len, _, h2d_len, _, h2b_len, h22b_len, _, hP_len⟩ :=
    validParams_lengths_le M D d w hu0_lt
  obtain ⟨hlvl_len, hhC_len, hph_len, hx_len, hr_len⟩ :=
    validScalars_common_field_lengths M D d w s hvs hu0_lt
  obtain ⟨hp, _, hlvl_le, h2lvl_eq, _, _, hq1_lt, hq3_lt, hq2_lt,
    herr_le, hsp_le, hc1_le, _, _, hacc_le, _, hcur_lt⟩ := hvs
  set ℓ := Nat.log2 w.length
  set E_N := D * Fintype.card (Register k)
  set C_b := 8 * E_N + 4 * d + 10
  set C_d := 2 * d + 1
  set K0 := E_N + D + C_b + C_d + 10
  have h2lvl_len : (encNat s.sc.twoPowLvl).length ≤ C_d * (ℓ + 1) + 1 :=
    (length_encNat_mono (h2lvl_eq ▸ Nat.pow_le_pow_right two_pos hlvl_le)).trans h2d_len
  have hq1_len := (length_encNat_mono hq1_lt.le).trans hN_len
  have hq3_len := (length_encNat_mono hq3_lt.le).trans hN_len
  have hq2_len := (length_encNat_mono hq2_lt.le).trans hN_len
  have hcur_len := (length_encNat_mono hcur_lt.le).trans hN_len
  have hsp_len : (encNat s.sc.sumProd).length ≤ E_N * (ℓ + 2) + 2 * C_b * (ℓ + 1) + 2 := by
    have h1 := length_encNat_mono hsp_le
    have h2 := length_encNat_mul_le (pOf M D d w).N (pOf M D d w).twoPow2B
    omega
  have herr_len : (encNat s.sc.totalErr).length ≤ 3 * E_N * (ℓ + 2) + 2 * C_b * (ℓ + 1) + 6 := by
    have h1 := length_encNat_mono herr_le
    have h2 := length_encNat_mul_le ((pOf M D d w).N ^ 2 * ((pOf M D d w).N + 1))
      (pOf M D d w).twoPow2B
    have h3 := length_encNat_mul_le ((pOf M D d w).N ^ 2) ((pOf M D d w).N + 1)
    have h4 : (encNat ((pOf M D d w).N ^ 2)).length ≤ 2 * (encNat (pOf M D d w).N).length := by
      rw [sq]
      have := length_encNat_mul_le (pOf M D d w).N (pOf M D d w).N
      omega
    have h5 : (encNat ((pOf M D d w).N + 1)).length ≤ (encNat (pOf M D d w).N).length + 2 := by
      have := length_encNat_add_le_add (pOf M D d w).N 1
      have h1len : (encNat 1).length = 1 := rfl
      omega
    have h3EN : 3 * (E_N * (ℓ + 2)) = 3 * E_N * (ℓ + 2) := by ring
    omega
  have hc1_len := (length_encNat_mono hc1_le).trans h2b_len
  have hacc_len := (length_encNat_mono hacc_le).trans h2b_len
  have hEN_le : E_N * (ℓ + 2) ≤ 2 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left E_N (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have h3EN_le : 3 * E_N * (ℓ + 2) ≤ 6 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left (3 * E_N) (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have h2Cb : 2 * C_b * (ℓ + 1) = 2 * (C_b * (ℓ + 1)) := by ring
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by dsimp only [K0]; ring
  have hP_s : (encNisanParams s.sc.p).length ≤ 30 * (K0 * (ℓ + 1)) := hp ▸ hP_len
  have hsc_le := length_encNisanScalars_le s.sc
  rw [show 2000 * K0 * (ℓ + 1) = 2000 * (K0 * (ℓ + 1)) by ring]
  omega

/-- Encoding length bound on the coin-argument bundle under `ValidState`. -/
private theorem validScalars_coin_length_le {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    let ℓ := Nat.log2 w.length
    let E_N := D * Fintype.card (Register k)
    let C_b := 8 * E_N + 4 * d + 10
    let C_d := 2 * d + 1
    let K0 := E_N + D + C_b + C_d + 10
    listMax (fun h => (encNat h).length) s.hs +
      (encCoinArgs ⟨s.sc.p.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, s.sc.r⟩).length +
      s.sc.p.b + 4 ≤ 2000 * K0 * (ℓ + 1) := by
  dsimp only
  obtain ⟨_, _, _, hb_le, _, _, h23b_len, _⟩ := validParams_lengths_le M D d w hu0_lt
  obtain ⟨hlvl_len, hhC_len, hph_len, hx_len, hr_len⟩ :=
    validScalars_common_field_lengths M D d w s hvs hu0_lt
  set ℓ := Nat.log2 w.length
  set E_N := D * Fintype.card (Register k)
  set C_b := 8 * E_N + 4 * d + 10
  set C_d := 2 * d + 1
  set K0 := E_N + D + C_b + C_d + 10
  have hmax_hs : listMax (fun h => (encNat h).length) s.hs ≤ 3 * C_b * (ℓ + 1) + 1 :=
    listMax_le fun h hh => (length_encNat_mono (hvs.2.2.2.2.1 h hh).le).trans h23b_len
  have hb_len : (encNat (pOf M D d w).b).length ≤ C_b * (ℓ + 1) :=
    (length_encNat_le_self _).trans hb_le
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by dsimp only [K0]; ring
  rw [hvs.1, show 2000 * K0 * (ℓ + 1) = 2000 * (K0 * (ℓ + 1)) by ring]
  simp only [encCoinArgs_apply, encCoinArgsFields, length_encProd]
  omega

/-- Size bounds on `encNisanScalars` and `encNisanState` under `ValidState`. -/
private theorem validState_lengths_le {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) :
    ∃ C_sc C_st : ℕ, ∀ (w : List Bool) (s : NisanState),
      ValidState M D d w s → (pOf M D d w).u0 < (pOf M D d w).N →
      (encNisanScalars s.sc).length ≤ C_sc * (Nat.log2 w.length + 1) ∧
      (encNisanState s).length ≤ C_st * (Nat.log2 w.length + 1) ^ 2 ∧
      (listMax (fun h => (encNat h).length) s.hs +
        (encCoinArgs ⟨s.sc.p.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, s.sc.r⟩).length +
        s.sc.p.b + 4) ≤ C_sc * (Nat.log2 w.length + 1) := by
  let E_N := D * Fintype.card (Register k)
  let C_b := 8 * E_N + 4 * d + 10
  let C_d := 2 * d + 1
  let K0 := E_N + D + C_b + C_d + 10
  refine ⟨2000 * K0, 20000 * (C_d + 1) * K0, fun w s hvs hu0_lt => ?_⟩
  have hsc_len := validScalars_enc_length_le M D d w s hvs hu0_lt
  have hcoin_len := validScalars_coin_length_le M D d w s hvs hu0_lt
  obtain ⟨_, hdLvl_le, _, _, _, _, h23b_len, _⟩ := validParams_lengths_le M D d w hu0_lt
  set ℓ := Nat.log2 w.length
  refine ⟨hsc_len, ?_, hcoin_len⟩
  have hhs_len : (encList encNat s.hs).length ≤ C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) := by
    have h1 := length_encList_le encNat s.hs (b := 3 * C_b * (ℓ + 1) + 1)
      (fun h hh => (length_encNat_mono (hvs.2.2.2.2.1 h hh).le).trans h23b_len)
    have hlen_hs : s.hs.length ≤ C_d * (ℓ + 1) := by
      rw [← hvs.2.1]
      exact hvs.2.2.1.trans hdLvl_le
    calc (encList encNat s.hs).length ≤ s.hs.length * (2 * (3 * C_b * (ℓ + 1) + 1) + 1) := h1
      _ ≤ C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) :=
        Nat.mul_le_mul hlen_hs (le_of_eq (by ring))
  simp only [encNisanState_apply, encNisanStateFields, length_encProd]
  have h1 : ℓ + 1 ≤ (ℓ + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by dsimp only [K0]; ring
  have h2 : C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) ≤ 9 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by
    have h6 : 6 * C_b * (ℓ + 1) + 3 ≤ 9 * (K0 * (ℓ + 1)) := by
      rw [show 6 * C_b * (ℓ + 1) = 6 * (C_b * (ℓ + 1)) by ring]
      omega
    calc C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3)
        ≤ (C_d + 1) * (ℓ + 1) * (9 * (K0 * (ℓ + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) h6
      _ = 9 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by ring
  have h3 : 2000 * K0 * (ℓ + 1) ≤ 2000 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by
    calc 2000 * K0 * (ℓ + 1) ≤ 2000 * K0 * (ℓ + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = 1 * (2000 * K0 * (ℓ + 1) ^ 2) := (one_mul _).symm
      _ ≤ (C_d + 1) * (2000 * K0 * (ℓ + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_pos C_d)
      _ = 2000 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by ring
  have h4 : 1 ≤ (C_d + 1) * K0 * (ℓ + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos C_d) (by dsimp only [K0]; omega))
      (Nat.pow_pos (Nat.succ_pos ℓ))
  have hsc_len' : (encNisanScalars s.sc).length ≤ 2000 * K0 * (ℓ + 1) := hsc_len
  rw [show 20000 * (C_d + 1) * K0 * (ℓ + 1) ^ 2 = 20000 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) by ring]
  omega

private theorem nisanQM_finish_inO {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ComputableInO (nisanQM M).finish encNisanState encBits
      (fun s => ((encNisanState s).length + 1) ^ 2) (fun s => (encNisanState s).length) := by
  have hsc := encNisanState_sc_inO
  have h2b := encNisanParams_twoPowB_inO.comp_linear (encNisanScalars_p_inO.comp_linear hsc)
  have hacc := encNisanScalars_accCnt_inO.comp_linear hsc
  have hadd := ComputableInO.natAdd.comp (hacc.prod hacc)
  have hlt := (ComputableInO.of_linear ComputableInDegree.natLt).comp_linear (h2b.prod hadd)
  refine (hlt.of_enc_eq fun s => by dsimp only [nisanQM, Function.comp_apply]; rfl).mono 24
    (fun s => ?_) (fun s => ?_)
  · have ha : (encNat s.sc.accCnt).length ≤ (encNisanState s).length :=
      (encNisanScalars_accCnt_length_le s.sc).trans (encNisanState_sc_length_le s)
    have hpair : (encProd encNat encNat (s.sc.accCnt, s.sc.accCnt)).length ≤
        3 * (encNisanState s).length + 1 := by simp only [length_encProd]; omega
    have hsq : ((encProd encNat encNat (s.sc.accCnt, s.sc.accCnt)).length + 1) ^ 2 ≤
        16 * ((encNisanState s).length + 1) ^ 2 := by
      calc _ ≤ (4 * ((encNisanState s).length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 16 * ((encNisanState s).length + 1) ^ 2 := by ring
    have hlin : (encNisanState s).length + 1 ≤ ((encNisanState s).length + 1) ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    dsimp only [Function.comp_apply]; omega
  · have ha : (encNat s.sc.accCnt).length ≤ (encNisanState s).length :=
      (encNisanScalars_accCnt_length_le s.sc).trans (encNisanState_sc_length_le s)
    dsimp only [Function.comp_apply]; simp only [length_encProd]; omega

/-- Shared length bounds for intermediate encodings inside `(nisanQM M).next`. -/
private theorem nisanStateRead_aux_lengths_le (p : NisanState × Option Bool) :
    let ca : CoinArgs := ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x, p.1.sc.r⟩
    (QueryMachine.encStateRead encNisanState p).length ≤ 2 * (encNisanState p.1).length + 3 ∧
    (encList encNat p.1.hs).length ≤ (encNisanState p.1).length ∧
    (encNisanScalars p.1.sc).length ≤ (encNisanState p.1).length ∧
    (encProd (encList encNat) encCoinArgs (p.1.hs, ca)).length ≤
      15 * (encNisanState p.1).length + 17 ∧
    (encProd encNisanScalars (encProd (encOption encBool) encBool)
      (p.1.sc, p.2, coinBit p.1.hs ca)).length ≤ 2 * (encNisanScalars p.1.sc).length + 7 ∧
    (encProd encNat (encList encNat) (p.1.sc.hCand, p.1.hs)).length ≤
      3 * (encNisanState p.1).length + 1 := by
  dsimp only
  have hopt : (encOption encBool p.2).length ≤ 2 := by cases p.2 <;> simp
  have hp_len : (QueryMachine.encStateRead encNisanState p).length ≤
      2 * (encNisanState p.1).length + 3 := by
    simp only [QueryMachine.encStateRead, length_encProd]
    omega
  have hhs_le := encNisanState_hs_length_le p.1
  have hsc_le := encNisanState_sc_length_le p.1
  have hca_le : (encCoinArgs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase,
      p.1.sc.x, p.1.sc.r⟩).length ≤ 12 * (encNisanScalars p.1.sc).length + 16 := by
    have h1 := encNisanParams_b_length_le p.1.sc.p |>.trans (encNisanScalars_p_length_le p.1.sc)
    have h2 := encNisanScalars_lvl_length_le p.1.sc
    have h3 := encNisanScalars_hCand_length_le p.1.sc
    have h4 := encNisanScalars_phase_length_le p.1.sc
    have h5 := encNisanScalars_x_length_le p.1.sc
    have h6 := encNisanScalars_r_length_le p.1.sc
    simp only [encCoinArgs_apply, encCoinArgsFields, length_encProd]
    omega
  have hcp_le : (encProd (encList encNat) encCoinArgs (p.1.hs,
      ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x, p.1.sc.r⟩)).length ≤
      15 * (encNisanState p.1).length + 17 := by
    simp only [length_encProd]
    omega
  have hscal_len : (encProd encNisanScalars (encProd (encOption encBool) encBool)
      (p.1.sc, p.2, coinBit p.1.hs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase,
        p.1.sc.x, p.1.sc.r⟩)).length ≤ 2 * (encNisanScalars p.1.sc).length + 7 := by
    simp only [length_encProd, encBool_apply, List.length_singleton]
    omega
  have hcons_le : (encProd encNat (encList encNat) (p.1.sc.hCand, p.1.hs)).length ≤
      3 * (encNisanState p.1).length + 1 := by
    have hh := (encNisanScalars_hCand_length_le p.1.sc).trans hsc_le
    simp only [length_encProd]
    omega
  exact ⟨hp_len, hhs_le, hsc_le, hcp_le, hscal_len, hcons_le⟩

private theorem nisanQM_next_exp_bounds (p : NisanState × Option Bool) {Kc Ks K : ℕ}
    (hKc : Kc ≤ K) (hKs : 2 * Ks ≤ K) :
    let ca : CoinArgs := ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x, p.1.sc.r⟩
    let Mcoin := listMax (fun h => (encNat h).length) p.1.hs + (encCoinArgs ca).length +
      p.1.sc.p.b + 4
    let scalIn := encProd encNisanScalars (encProd (encOption encBool) encBool)
      (p.1.sc, p.2, coinBit p.1.hs ca)
    ((scalIn.length + 2) * 2 ^ (Ks * scalIn.length) ≤
      2 * (((encNisanScalars p.1.sc).length + 8) *
        2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))) ∧
    ((p.1.hs.length + 1) * ((encProd (encList encNat) encCoinArgs (p.1.hs, ca)).length +
        (Mcoin + 2) * 2 ^ (Kc * Mcoin)) ≤
      15 * ((p.1.hs.length + 1) *
        ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin)))) := by
  dsimp only
  obtain ⟨_, _, _, hcp_le, hscal_in_len, _⟩ := nisanStateRead_aux_lengths_le p
  set ca : CoinArgs := ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x, p.1.sc.r⟩
  set Mcoin := listMax (fun h => (encNat h).length) p.1.hs + (encCoinArgs ca).length +
    p.1.sc.p.b + 4
  set scalIn := encProd encNisanScalars (encProd (encOption encBool) encBool)
    (p.1.sc, p.2, coinBit p.1.hs ca)
  constructor
  · have h2 : Ks * scalIn.length ≤ K * ((encNisanScalars p.1.sc).length + 6) := by
      calc _ ≤ Ks * (2 * ((encNisanScalars p.1.sc).length + 6)) :=
            Nat.mul_le_mul_left Ks (by omega)
        _ = (2 * Ks) * ((encNisanScalars p.1.sc).length + 6) := by ring
        _ ≤ K * ((encNisanScalars p.1.sc).length + 6) := Nat.mul_le_mul_right _ hKs
    calc _ ≤ (2 * ((encNisanScalars p.1.sc).length + 8)) *
          2 ^ (K * ((encNisanScalars p.1.sc).length + 6)) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos h2)
      _ = _ := by ring
  · have hpow : (Mcoin + 2) * 2 ^ (Kc * Mcoin) ≤ (Mcoin + 2) * 2 ^ (K * Mcoin) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hKc))
    have h17 : 17 ≤ 3 * ((Mcoin + 2) * 2 ^ (K * Mcoin)) := by
      have : 6 ≤ (Mcoin + 2) * 2 ^ (K * Mcoin) :=
        (by dsimp only [Mcoin]; omega : 6 ≤ Mcoin + 2).trans
          (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
      omega
    calc _ ≤ (p.1.hs.length + 1) *
          (15 * (encNisanState p.1).length + 4 * ((Mcoin + 2) * 2 ^ (K * Mcoin))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (p.1.hs.length + 1) *
          (15 * ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

private theorem nisanQM_next_inO {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ∃ K : ℕ,
      ComputableInO (nisanQM M).next (QueryMachine.encStateRead encNisanState) encNisanState
        (fun p =>
          let Mcoin := listMax (fun h => (encNat h).length) p.1.hs +
            (encCoinArgs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x,
              p.1.sc.r⟩).length + p.1.sc.p.b + 4
          (p.1.hs.length + 1) * ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin)) +
            ((encNisanScalars p.1.sc).length + 8) *
              2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))
        (fun p => (encNisanState p.1).length + p.1.sc.p.b) := by
  obtain ⟨Kc, hcoinO⟩ := coinBit_exists_inO
  obtain ⟨Ks, hscalO⟩ := computableInSpace_exists_inO_two_pow (scalarNext_inSpace M)
  let K := max Kc (2 * Ks + 1)
  let encP := QueryMachine.encStateRead encNisanState
  have hsP : ComputableInO (fun p : NisanState × Option Bool => p.1) encP encNisanState
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ComputableInO.fst encNisanState (encOption encBool)
  have hsymP : ComputableInO (fun p : NisanState × Option Bool => p.2) encP (encOption encBool)
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ComputableInO.snd encNisanState (encOption encBool)
  have hhsP := encNisanState_hs_inO.comp_linear hsP
  have hscP := encNisanState_sc_inO.comp_linear hsP
  have hpP := encNisanScalars_p_inO.comp_linear hscP
  have hcoinArgsP : ComputableInO
      (fun p : NisanState × Option Bool =>
        (⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x, p.1.sc.r⟩ : CoinArgs))
      encP encCoinArgs (fun p => (encP p).length) (fun p => (encP p).length) :=
    (encCoinArgs_mk_inO (encNisanParams_b_inO.comp_linear hpP)
      (encNisanScalars_lvl_inO.comp_linear hscP) (encNisanScalars_hCand_inO.comp_linear hscP)
      (encNisanScalars_phase_inO.comp_linear hscP) (encNisanScalars_x_inO.comp_linear hscP)
      (encNisanScalars_r_inO.comp_linear hscP)).mono 10 (fun _ => by omega) (fun _ => by omega)
  have hresP := hscalO.comp (hscP.prod (hsymP.prod (hcoinO.comp (hhsP.prod hcoinArgsP))))
  have hconsO : ComputableInO (fun q : ℕ × List ℕ => q.1 :: q.2)
      (encProd encNat (encList encNat)) (encList encNat)
      (fun q => (encProd encNat (encList encNat) q).length)
      (fun q => (encProd encNat (encList encNat) q).length) := ComputableInO.of_eq fun _ => rfl
  have hnextRaw := encNisanState_mk_inO
    (hresP.snd'.ite (hconsO.comp_linear ((encNisanScalars_hCand_inO.comp_linear hscP).prod hhsP))
      hhsP) hresP.fst'
  refine ⟨K, hnextRaw.mono 120 (fun p => ?_) (fun p => ?_)⟩
  · dsimp only [Function.comp_apply, encP, encScalarIn]
    obtain ⟨hp_len, _, hsc_le, hcp_le, hscal_in_len, hcons_le⟩ := nisanStateRead_aux_lengths_le p
    obtain ⟨hscal_t, hcoin_t⟩ := nisanQM_next_exp_bounds p (Kc := Kc) (Ks := Ks) (K := K)
      (le_max_left Kc _) ((Nat.le_succ (2 * Ks)).trans (le_max_right Kc _))
    let Mcoin := listMax (fun h => (encNat h).length) p.1.hs +
      (encCoinArgs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x,
        p.1.sc.r⟩).length + p.1.sc.p.b + 4
    have hst_le_rhs : (encNisanState p.1).length ≤ (p.1.hs.length + 1) *
        ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin)) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [Mcoin] at hst_le_rhs
    split_ifs <;> omega
  · dsimp only [Function.comp_apply, encP, encScalarIn]
    obtain ⟨hp_len, _, hsc_le, hcp_le, hscal_in_len, hcons_le⟩ := nisanStateRead_aux_lengths_le p
    split_ifs <;> omega

private theorem nisanQM_components_inO {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ∃ K : ℕ,
      ComputableInO (nisanQM M).query encNisanState encNat
        (fun s => (encNisanState s).length +
          ((encNisanScalars s.sc).length + 2) * 2 ^ (K * (encNisanScalars s.sc).length))
        (fun s => (encNisanState s).length) ∧
      ComputableInO (nisanQM M).next (QueryMachine.encStateRead encNisanState) encNisanState
        (fun p =>
          let Mcoin := listMax (fun h => (encNat h).length) p.1.hs +
            (encCoinArgs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x,
              p.1.sc.r⟩).length + p.1.sc.p.b + 4
          (p.1.hs.length + 1) * ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin)) +
            ((encNisanScalars p.1.sc).length + 8) *
              2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))
        (fun p => (encNisanState p.1).length + p.1.sc.p.b) ∧
      ComputableInO (nisanQM M).halted encNisanState encBool
        (fun s => (encNisanState s).length) (fun s => (encNisanState s).length) ∧
      ComputableInO (nisanQM M).finish encNisanState encBits
        (fun s => ((encNisanState s).length + 1) ^ 2) (fun s => (encNisanState s).length) := by
  have hq_sp : ComputableInSpace (fun sc : NisanScalars => queryIndex (k := k) sc.p.B sc.cur)
      encNisanScalars encNat (fun sc => (encNisanScalars sc).length) :=
    queryIndex_budget (encNisanParams_B_budget (encNisanScalars_p_budget
      (ComputableInSpace.budget_id (.refl _))))
      (encNisanScalars_cur_budget (ComputableInSpace.budget_id (.refl _)))
  obtain ⟨Kq, hqO_sc⟩ := computableInSpace_exists_inO_two_pow hq_sp
  have hqO : ComputableInO (nisanQM M).query encNisanState encNat
      (fun s => (encNisanState s).length +
        ((encNisanScalars s.sc).length + 2) * 2 ^ (Kq * (encNisanScalars s.sc).length))
      (fun s => (encNisanState s).length) :=
    (hqO_sc.comp encNisanState_sc_inO).mono 2 (fun _ => by omega)
      (fun s => by have := encNisanState_sc_length_le s; omega)
  obtain ⟨Kn, hnextO⟩ := nisanQM_next_inO M
  have hhaltO : ComputableInO (nisanQM M).halted encNisanState encBool
      (fun s => (encNisanState s).length) (fun s => (encNisanState s).length) :=
    ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      ((ComputableInO.const 4).prod
        (encNisanScalars_phase_inO.comp_linear encNisanState_sc_inO))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  refine ⟨max Kq Kn,
    hqO.mono_le (fun s => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left ..)))) _)
      (fun _ => le_rfl),
    hnextO.mono_le (fun p => Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right ..)))) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_right _ (le_max_right ..)))))
      (fun _ => le_rfl),
    hhaltO, nisanQM_finish_inO M⟩

end MachineCertificates

end FlatQueryMachine

/-! ### 7. Nisan's Theorem (`BPL ⊆ TISP(poly, log² n) = SC²`) -/

section MainTheorems

/-- `2 ^ (C * (Nat.log2 m + 1))` is bounded by a fixed polynomial in `m + 1`. -/
private theorem two_pow_mul_log2_succ_le_pow (C m : ℕ) :
    2 ^ (C * (Nat.log2 m + 1)) ≤ 2 ^ C * (m + 1) ^ C := by
  rw [mul_comm, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le m) C

/-- Fiber decomposition of a list filter over a finite codomain. -/
private theorem length_filter_comp_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (l : List ℕ) (f : ℕ → V) (P : V → Bool) :
    (l.filter fun x => P (f x)).length =
      ∑ v : V, if P v = true then (l.filter fun x => decide (f x = v)).length else 0 := by
  simp_rw [← List.countP_eq_length_filter]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    have hadd : ∑ v : V, (if P v = true then
        l.countP (fun y => decide (f y = v)) + (if decide (f x = v) = true then 1 else 0)
        else 0) =
        (∑ v : V, if P v = true then l.countP (fun y => decide (f y = v)) else 0) +
        (∑ v : V, if P v = true then (if decide (f x = v) = true then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hsingle : (∑ v : V, if P v = true then (if decide (f x = v) = true then 1 else 0) else 0) =
        if P (f x) = true then 1 else 0 := by
      have hswap (v : V) : (if P v = true then (if decide (f x = v) = true then 1 else 0) else 0) =
          if f x = v then (if P v = true then 1 else 0) else 0 := by
        simp only [decide_eq_true_eq]; split_ifs <;> rfl
      simp only [hswap, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hsingle, ← hadd]

private theorem polyClock_le_two_pow_dLvl (d n : ℕ) :
    polyClock d n ≤ 2 ^ (d * (Nat.log2 n + 2) + 1) := by
  rw [polyClock, pow_succ', mul_comm d, pow_mul]
  refine Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ?_ d)
  have := Nat.lt_log2_self (n := n)
  rw [pow_succ]
  omega

/-- The pseudorandom acceptance fraction at halting is within `1 / 8` of the exact `2 ^ dLvl`-step
acceptance probability of `M`. -/
private theorem nisan_acc_approx_exact {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c_sp d : ℕ) (w : List Bool)
    (hs_run : M.toNTM.RunsInSpace w (c_sp * (Nat.log2 w.length + 1)))
    (hsFinal : List ℕ) (acc : ℕ)
    (hlenF : hsFinal.length = (pOf M (radixExponent State c_sp) d w).dLvl)
    (hgoodF : ∀ (j : ℕ) (hj : j < hsFinal.length),
      let P := pOf M (radixExponent State c_sp) d w
      8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M (radixExponent State c_sp) w) P.b
        (hsFinal.drop (j + 1)) hsFinal[j] ≤ P.twoPow2B)
    (haccEnd : acc = ((List.range (pOf M (radixExponent State c_sp) d w).twoPowB).filter fun x =>
      bad (k := k) (State := State) (pOf M (radixExponent State c_sp) d w).B
        (pOf M (radixExponent State c_sp) d w).m
        (walkOfSeeds (compactCoinStep M (radixExponent State c_sp) w)
          (pOf M (radixExponent State c_sp) d w).b hsFinal x
          ⟨(pOf M (radixExponent State c_sp) d w).u0,
            (pOf_pos_facts M d w c_sp hs_run).2.2.1⟩).val).length) :
    let P := pOf M (radixExponent State c_sp) d w
    |(acc : ℝ) / (2 : ℝ) ^ P.b -
        (M.acceptCoins w (2 ^ P.dLvl) : ℝ) / (2 : ℝ) ^ (2 ^ P.dLvl)| ≤ (1 : ℝ) / 8 := by
  dsimp only
  let D := radixExponent State c_sp
  let P := pOf M D d w
  obtain ⟨_, _, hu0_lt, _, hb6, h2d, h2b, h22b, _⟩ := pOf_pos_facts M d w c_sp hs_run
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ P.b := by positivity
  have hgood_real : ∀ (j : ℕ) (hj : j < hsFinal.length),
      (squaringErrNat (compactCoinStep M D w) P.b (hsFinal.drop (j + 1)) hsFinal[j] : ℝ) /
        ((2 : ℝ) ^ P.b) ^ 2 ≤ 1 / (8 * (2 : ℝ) ^ P.dLvl) := by
    intro j hj
    have hg : (8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b
        (hsFinal.drop (j + 1)) hsFinal[j] : ℝ) ≤ (P.twoPow2B : ℝ) := by exact_mod_cast hgoodF j hj
    rw [h2d, h22b] at hg; push_cast at hg
    rw [show (2 : ℝ) ^ (2 * P.b) = ((2 : ℝ) ^ P.b) ^ 2 by rw [← pow_mul, mul_comm]] at hg
    rw [div_le_div_iff₀ (pow_pos h2b_pos 2) (by positivity)]; linarith
  let Vfin := Fin (vertexBound (k := k) (radix D w.length))
  let u0V : Vfin := ⟨startID M.toNTM (radix D w.length), hu0_lt⟩
  have hb1 : 1 ≤ P.b := (by decide : 1 ≤ 6).trans hb6
  have hL1 := rowL1_transMat_sub_stepMatPow_le (compactCoinStep M D w) hb1
    (by positivity : (0 : ℝ) ≤ 1 / (8 * (2 : ℝ) ^ P.dLvl)) hsFinal hgood_real u0V
  rw [hlenF] at hL1
  have hL1_lt : ∑ v : Vfin,
      |transMat (compactCoinStep M D w) P.b hsFinal u0V v -
        stepMatPow (compactCoinStep M D w) (2 ^ P.dLvl) u0V v| ≤ (1 : ℝ) / 8 := by
    refine hL1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hacc_real : (acc : ℝ) / (2 : ℝ) ^ P.b =
      ∑ v : Vfin, if bad (k := k) (State := State) (radix D w.length) w.length v.val = true then
        transMat (compactCoinStep M D w) P.b hsFinal u0V v else 0 := by
    have hfilt : acc = ((List.range P.twoPowB).filter fun x =>
        bad (k := k) (State := State) (radix D w.length) w.length
          (walkOfSeeds (compactCoinStep M D w) P.b hsFinal x u0V).val).length := haccEnd
    rw [hfilt, length_filter_comp_eq_sum _ (walkOfSeeds (compactCoinStep M D w) P.b hsFinal · u0V)
      (fun v : Vfin => bad (k := k) (State := State) (radix D w.length) w.length v.val)]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · dsimp only [P, D, transMat, transCount]
      rw [h2b]
    · simp
  have hexact := sum_bad_stepMatPow_eq_acceptCoins_div M c_sp hs_run (2 ^ P.dLvl)
  rw [hacc_real, ← hexact, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans hL1_lt)
  split_ifs
  · exact le_rfl
  · rw [sub_self, abs_zero]
    exact abs_nonneg _

/-- Majority threshold decision (`2^b < 2 * acc`) decides `a ∈ A` from the `1/8` approximation
and the `(1/3, 2/3)` `BPL` gap. -/
private theorem nisan_decideFn_iff {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c_sp d : ℕ) (w : List Bool) {P_mem : Prop}
    (ht_clk : M.toNTM.RunsInTime w (polyClock d w.length))
    (hacc : (P_mem → 2 * 2 ^ polyClock d w.length ≤ 3 * M.acceptCoins w (polyClock d w.length)) ∧
      (¬ P_mem → 3 * M.acceptCoins w (polyClock d w.length) ≤ 2 ^ polyClock d w.length))
    (acc : ℕ)
    (hdiff : |(acc : ℝ) / (2 : ℝ) ^ (pOf M (radixExponent State c_sp) d w).b -
        (M.acceptCoins w (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl) : ℝ) /
          (2 : ℝ) ^ (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl)| ≤ (1 : ℝ) / 8) :
    decide ((pOf M (radixExponent State c_sp) d w).twoPowB < acc + acc) = true ↔ P_mem := by
  let P := pOf M (radixExponent State c_sp) d w
  have ht_2d : M.toNTM.RunsInTime w (2 ^ P.dLvl) :=
    ht_clk.mono (polyClock_le_two_pow_dLvl d w.length)
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ P.b := by positivity
  have h2pos_t : (0 : ℝ) < (2 : ℝ) ^ (2 ^ P.dLvl) := by positivity
  have habs := abs_le.mp hdiff
  rw [decide_eq_true_eq, show (pOf M (radixExponent State c_sp) d w).twoPowB = 2 ^ P.b from rfl]
  constructor
  · intro hgt
    by_contra hnot
    have hle_nat := (M.mul_le_two_pow_iff ht_clk ht_2d 1 3).mp
      (by simpa only [one_mul] using hacc.2 hnot)
    have hle_r : (M.acceptCoins w (2 ^ P.dLvl) : ℝ) / (2 : ℝ) ^ (2 ^ P.dLvl) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ h2pos_t (by norm_num)]
      exact_mod_cast (by linarith : M.acceptCoins w (2 ^ P.dLvl) * 3 ≤ 1 * 2 ^ (2 ^ P.dLvl))
    have hgt_r : (1 : ℝ) / 2 < (acc : ℝ) / (2 : ℝ) ^ P.b := by
      rw [div_lt_div_iff₀ (by norm_num) h2b_pos, one_mul]
      have hgt' : ((2 ^ P.b : ℕ) : ℝ) < ((acc * 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hgt'
    linarith
  · intro hmem
    have hge_nat := (M.two_pow_mul_le_iff ht_clk ht_2d 2 3).mp (hacc.1 hmem)
    have hge_r : (2 : ℝ) / 3 ≤ (M.acceptCoins w (2 ^ P.dLvl) : ℝ) / (2 : ℝ) ^ (2 ^ P.dLvl) := by
      rw [div_le_div_iff₀ (by norm_num) h2pos_t]
      exact_mod_cast (by linarith : 2 * 2 ^ (2 ^ P.dLvl) ≤ M.acceptCoins w (2 ^ P.dLvl) * 3)
    have hgt_r : (1 : ℝ) / 2 < (acc : ℝ) / (2 : ℝ) ^ P.b := by linarith
    rw [div_lt_div_iff₀ (by norm_num) h2b_pos] at hgt_r
    have hgt_nat : 2 ^ P.b < 2 * acc := by
      exact_mod_cast (by linarith : (2 : ℝ) ^ P.b < 2 * (acc : ℝ))
    omega

/-- Per-step state-length, space, and time envelopes for `nisanQM` as functions of input length. -/
private def nisanLOf (C_st n : ℕ) : ℕ := (C_st + 1) * (Nat.log2 n + 1) ^ 2
private def nisanQOf (C_st C_b n : ℕ) : ℕ := (C_st + C_b + 1) * (Nat.log2 n + 1) ^ 2
private def nisanROf (Kqm C_sc C_st C_d n : ℕ) : ℕ :=
  (C_d * (Nat.log2 n + 1) + 1) *
    (nisanLOf C_st n + (C_sc * (Nat.log2 n + 1) + 2) * 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1)))) +
  (C_sc * (Nat.log2 n + 1) + 8) * 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1) + 6)) +
  (nisanLOf C_st n + 1) ^ 2

private theorem nisanQM_step_time_le {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM k Bool State} {D d Kqm C_sc C_st : ℕ} {w : List Bool} {st : NisanState}
    (hv : ValidState M D d w st)
    (hsc : (encNisanScalars st.sc).length ≤ C_sc * (Nat.log2 w.length + 1))
    (hst : (encNisanState st).length ≤ C_st * (Nat.log2 w.length + 1) ^ 2)
    (hmc : listMax (fun h => (encNat h).length) st.hs +
      (encCoinArgs ⟨st.sc.p.b, st.sc.lvl, st.sc.hCand, st.sc.phase, st.sc.x, st.sc.r⟩).length +
      st.sc.p.b + 4 ≤ C_sc * (Nat.log2 w.length + 1)) :
    let R := nisanROf Kqm C_sc C_st (2 * d + 1) w.length
    let Mcoin := listMax (fun h => (encNat h).length) st.hs +
      (encCoinArgs ⟨st.sc.p.b, st.sc.lvl, st.sc.hCand, st.sc.phase, st.sc.x, st.sc.r⟩).length +
      st.sc.p.b + 4
    ((encNisanState st).length +
      ((encNisanScalars st.sc).length + 2) * 2 ^ (Kqm * (encNisanScalars st.sc).length) ≤ R) ∧
    ((encNisanState st).length ≤ R) ∧
    ((st.hs.length + 1) * ((encNisanState st).length + (Mcoin + 2) * 2 ^ (Kqm * Mcoin)) +
      ((encNisanScalars st.sc).length + 8) *
        2 ^ (Kqm * ((encNisanScalars st.sc).length + 6)) ≤ R) := by
  dsimp only [nisanROf]
  set ℓ := Nat.log2 w.length
  set C_d := 2 * d + 1
  have hstL : (encNisanState st).length ≤ nisanLOf C_st w.length :=
    hst.trans (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
  have hhs_len : st.hs.length ≤ C_d * (ℓ + 1) :=
    hv.2.1.symm.le.trans (hv.2.2.1.trans (dLvl_le_mul_log2_succ d w.length))
  refine ⟨?_, ?_, ?_⟩
  · have hq1 : ((encNisanScalars st.sc).length + 2) * 2 ^ (Kqm * (encNisanScalars st.sc).length) ≤
        (C_sc * (ℓ + 1) + 2) * 2 ^ (Kqm * (C_sc * (ℓ + 1))) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left Kqm hsc))
    have hq2 := Nat.le_mul_of_pos_left (nisanLOf C_st w.length +
      (C_sc * (ℓ + 1) + 2) * 2 ^ (Kqm * (C_sc * (ℓ + 1)))) (by omega : 0 < C_d * (ℓ + 1) + 1)
    omega
  · have hlin : nisanLOf C_st w.length ≤ (nisanLOf C_st w.length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
    omega
  · have hn2 : (listMax (fun h => (encNat h).length) st.hs +
        (encCoinArgs ⟨st.sc.p.b, st.sc.lvl, st.sc.hCand, st.sc.phase, st.sc.x, st.sc.r⟩).length +
        st.sc.p.b + 4 + 2) * 2 ^ (Kqm * (listMax (fun h => (encNat h).length) st.hs +
        (encCoinArgs ⟨st.sc.p.b, st.sc.lvl, st.sc.hCand, st.sc.phase, st.sc.x, st.sc.r⟩).length +
        st.sc.p.b + 4)) ≤ (C_sc * (ℓ + 1) + 2) * 2 ^ (Kqm * (C_sc * (ℓ + 1))) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left Kqm hmc))
    have hn3 : ((encNisanScalars st.sc).length + 8) *
        2 ^ (Kqm * ((encNisanScalars st.sc).length + 6)) ≤
        (C_sc * (ℓ + 1) + 8) * 2 ^ (Kqm * (C_sc * (ℓ + 1) + 6)) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left Kqm (by omega)))
    have hmul := Nat.mul_le_mul (by omega : st.hs.length + 1 ≤ C_d * (ℓ + 1) + 1)
      (Nat.add_le_add hstL hn2)
    omega

/-- Polynomial upper bounds on the `pOf M D d w` parameter values as functions of `w.length`. -/
private theorem nisan_params_poly_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) :
    let n := w.length
    let P := pOf M D d w
    let E_N := D * Fintype.card (Register k)
    let C_b := 8 * E_N + 4 * d + 10
    let C_d := 2 * d + 1
    P.dLvl ≤ C_d * (n + 1) ∧
    P.twoPowDLvl ≤ 2 ^ C_d * (n + 1) ^ C_d ∧
    P.twoPowB ≤ 2 ^ C_b * (n + 1) ^ C_b ∧
    P.twoPow3B1 ≤ 2 ^ (3 * C_b) * (n + 1) ^ (3 * C_b) ∧
    P.N ≤ 2 ^ (2 * E_N) * (n + 1) ^ (2 * E_N) := by
  dsimp only
  set n := w.length; set ℓ := Nat.log2 n
  let P := pOf M D d w
  let E_N := D * Fintype.card (Register k)
  let C_b := 8 * E_N + 4 * d + 10
  let C_d := 2 * d + 1
  have hℓn : ℓ + 1 ≤ n + 1 := by have := Nat.log2_le_self n; omega
  refine ⟨(dLvl_le_mul_log2_succ d n).trans (Nat.mul_le_mul_left C_d hℓn),
    (Nat.pow_le_pow_right two_pos (dLvl_le_mul_log2_succ d n)).trans
      (two_pow_mul_log2_succ_le_pow C_d n),
    (Nat.pow_le_pow_right two_pos (b_le_Cb_mul_log2_succ E_N d n)).trans
      (two_pow_mul_log2_succ_le_pow C_b n), ?_, ?_⟩
  · have h3b : 3 * P.b - 1 ≤ 3 * C_b * (ℓ + 1) := by
      have hb1 : P.b ≤ C_b * (ℓ + 1) := b_le_Cb_mul_log2_succ E_N d n
      calc 3 * P.b - 1 ≤ 3 * P.b := Nat.sub_le _ 1
        _ ≤ 3 * (C_b * (ℓ + 1)) := Nat.mul_le_mul_left 3 hb1
        _ = 3 * C_b * (ℓ + 1) := by ring
    exact (Nat.pow_le_pow_right two_pos h3b).trans (two_pow_mul_log2_succ_le_pow (3 * C_b) n)
  · dsimp only [P, pOf, mkNisanParams, E_N]; rw [vertexBound_eq_pow]
    have hm2 : n + 2 ≤ 2 ^ (2 * (ℓ + 1)) := by
      have : n < 2 ^ (ℓ + 1) := Nat.lt_log2_self
      exact (by rw [pow_succ]; omega : n + 2 ≤ 2 ^ (ℓ + 2)).trans
        (Nat.pow_le_pow_right two_pos (by omega))
    calc (n + 2) ^ (D * Fintype.card (Register k))
        ≤ (2 ^ (2 * (ℓ + 1))) ^ (D * Fintype.card (Register k)) := Nat.pow_le_pow_left hm2 _
      _ = 2 ^ (2 * (D * Fintype.card (Register k)) * (ℓ + 1)) := by
          rw [← pow_mul]; exact congrArg (2 ^ ·) (by ring)
      _ ≤ 2 ^ (2 * E_N) * (n + 1) ^ (2 * E_N) := two_pow_mul_log2_succ_le_pow (2 * E_N) n

/-- Polynomial bound on the total deterministic simulation time of `nisanQM`. -/
private theorem nisan_total_time_poly {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
    (D d Kinit Kqm C_sc C_st : ℕ) (steps : α → ℕ)
    (hsteps_le : ∀ a,
      let P := pOf M D d (enc a)
      steps a ≤ P.dLvl * (P.twoPow3B1 * (P.N * P.N * pairStepsOf P.N P.twoPowB P.twoPowDLvl)) +
        (P.twoPowB * (P.twoPowDLvl + 1) + 1)) :
    let C_d := 2 * d + 1
    ∃ C_t c_exp : ℕ, ∀ a : α,
      ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length) +
        nisanROf Kqm C_sc C_st C_d (enc a).length +
        steps a * ((enc a).length + 1) *
          (nisanROf Kqm C_sc C_st C_d (enc a).length + nisanLOf C_st (enc a).length ^ 2 + 1) ≤
      C_t * ((enc a).length + 1) ^ c_exp + C_t := by
  dsimp only
  let E_N := D * Fintype.card (Register k)
  let C_b := 8 * E_N + 4 * d + 10
  let C_d := 2 * d + 1
  let boundR (n : ℕ) : ℕ :=
    (C_d * (n + 1) + 1) * ((C_st + 1) * (n + 1) ^ 2 +
      (C_sc * (n + 1) + 2) * (2 ^ (Kqm * C_sc) * (n + 1) ^ (Kqm * C_sc))) +
    (C_sc * (n + 1) + 8) * (2 ^ (Kqm * (C_sc + 6)) * (n + 1) ^ (Kqm * (C_sc + 6))) +
    ((C_st + 1) * (n + 1) ^ 2 + 1) ^ 2
  let boundS (n : ℕ) : ℕ :=
    C_d * (n + 1) * ((2 ^ (3 * C_b) * (n + 1) ^ (3 * C_b)) *
      ((2 ^ (2 * E_N) * (n + 1) ^ (2 * E_N)) * (2 ^ (2 * E_N) * (n + 1) ^ (2 * E_N)) *
        ((2 ^ (2 * E_N) * (n + 1) ^ (2 * E_N)) *
          (2 * ((2 ^ C_b * (n + 1) ^ C_b) * (2 ^ C_d * (n + 1) ^ C_d + 1) + 1)) +
          ((2 ^ C_b * (n + 1) ^ C_b) * (2 * (2 ^ C_d * (n + 1) ^ C_d) + 1) + 1)))) +
      ((2 ^ C_b * (n + 1) ^ C_b) * (2 ^ C_d * (n + 1) ^ C_d + 1) + 1)
  let boundT (n : ℕ) : ℕ :=
    (n + 2) * (2 ^ Kinit * (n + 1) ^ Kinit) + boundR n +
    boundS n * (n + 1) * (boundR n + ((C_st + 1) * (n + 1) ^ 2) ^ 2 + 1)
  have hpb : PolynomiallyBounded boundT := by
    dsimp only [boundT, boundR, boundS]
    fun_prop
  obtain ⟨C_t, c_exp, hCt⟩ := polynomiallyBounded_iff_le.mp hpb
  refine ⟨C_t, c_exp, fun a => ?_⟩
  let n := (enc a).length
  let ℓ := Nat.log2 n
  have hℓn : ℓ + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log2_le_self n) 1
  have hL_le : nisanLOf C_st n ≤ (C_st + 1) * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓn 2)
  have hR_le : nisanROf Kqm C_sc C_st C_d n ≤ boundR n := by
    have h1 : 2 ^ (Kqm * (C_sc * (ℓ + 1))) ≤ 2 ^ (Kqm * C_sc) * (n + 1) ^ (Kqm * C_sc) := by
      rw [← Nat.mul_assoc]
      exact two_pow_mul_log2_succ_le_pow (Kqm * C_sc) n
    have h2_exp : Kqm * (C_sc * (ℓ + 1) + 6) ≤ Kqm * (C_sc + 6) * (ℓ + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left Kqm (by nlinarith)
    have h2 : 2 ^ (Kqm * (C_sc * (ℓ + 1) + 6)) ≤
        2 ^ (Kqm * (C_sc + 6)) * (n + 1) ^ (Kqm * (C_sc + 6)) :=
      (Nat.pow_le_pow_right two_pos h2_exp).trans
        (two_pow_mul_log2_succ_le_pow (Kqm * (C_sc + 6)) n)
    dsimp only [nisanROf, boundR]
    gcongr
  obtain ⟨hP_dLvl, hP_2d, hP_2b, hP_23b, hP_N⟩ := nisan_params_poly_bounds M D d (enc a)
  have hsteps_bd : steps a ≤ boundS n := by
    refine (hsteps_le a).trans ?_
    dsimp only [pairStepsOf, boundS]
    gcongr
  have hinit_bd : (n + 2) * 2 ^ (Kinit * ℓ) ≤ (n + 2) * (2 ^ Kinit * (n + 1) ^ Kinit) :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left Kinit
      (Nat.le_succ ℓ))).trans (two_pow_mul_log2_succ_le_pow Kinit n))
  have hall_le : (n + 2) * 2 ^ (Kinit * ℓ) + nisanROf Kqm C_sc C_st C_d n +
      steps a * (n + 1) * (nisanROf Kqm C_sc C_st C_d n + nisanLOf C_st n ^ 2 + 1) ≤ boundT n := by
    dsimp only [boundT]
    gcongr
  exact hall_le.trans ((hCt n).trans (Nat.le_add_right _ _))

/-- Simultaneous `ComputableInO` certificate for the halting majority decision of `nisanQM M`. -/
private theorem nisanQM_decideFn_inO {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
    (D d Kinit Kqm C_sc C_st : ℕ) (steps : α → ℕ)
    (hstartO : ComputableInO (fun a : α => mkNisanStart k M D d (enc a).length) enc encNisanState
      (fun a => ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length))
      (fun a => Nat.log2 (enc a).length))
    (hqO : ComputableInO (nisanQM M).query encNisanState encNat
      (fun s => (encNisanState s).length +
        ((encNisanScalars s.sc).length + 2) * 2 ^ (Kqm * (encNisanScalars s.sc).length))
      (fun s => (encNisanState s).length))
    (hnextO : ComputableInO (nisanQM M).next (QueryMachine.encStateRead encNisanState)
      encNisanState
      (fun p =>
        let Mcoin := listMax (fun h => (encNat h).length) p.1.hs +
          (encCoinArgs ⟨p.1.sc.p.b, p.1.sc.lvl, p.1.sc.hCand, p.1.sc.phase, p.1.sc.x,
            p.1.sc.r⟩).length + p.1.sc.p.b + 4
        (p.1.hs.length + 1) * ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (Kqm * Mcoin)) +
          ((encNisanScalars p.1.sc).length + 8) *
            2 ^ (Kqm * ((encNisanScalars p.1.sc).length + 6)))
      (fun p => (encNisanState p.1).length + p.1.sc.p.b))
    (hhaltO : ComputableInO (nisanQM M).halted encNisanState encBool
      (fun s => (encNisanState s).length) (fun s => (encNisanState s).length))
    (hfinO : ComputableInO (nisanQM M).finish encNisanState encBits
      (fun s => ((encNisanState s).length + 1) ^ 2) (fun s => (encNisanState s).length))
    (hlen_bd : ∀ (w : List Bool) (s : NisanState),
      ValidState M D d w s → (pOf M D d w).u0 < (pOf M D d w).N →
      (encNisanScalars s.sc).length ≤ C_sc * (Nat.log2 w.length + 1) ∧
      (encNisanState s).length ≤ C_st * (Nat.log2 w.length + 1) ^ 2 ∧
      (listMax (fun h => (encNat h).length) s.hs +
        (encCoinArgs ⟨s.sc.p.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, s.sc.r⟩).length +
        s.sc.p.b + 4) ≤ C_sc * (Nat.log2 w.length + 1))
    (hu0 : ∀ a, (pOf M D d (enc a)).u0 < (pOf M D d (enc a)).N)
    (hsteps_pos : ∀ a, 1 ≤ steps a)
    (hhalt : ∀ a, (nisanQM M).halted
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)) = true)
    (hpre : ∀ a, ∀ t < steps a, (nisanQM M).halted
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t) = false)
    (hvalid : ∀ a, ∀ t ≤ steps a,
      ValidState M D d (enc a)
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t))
    (hpEnd : ∀ a,
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.p =
        pOf M D d (enc a)) :
    ComputableInO
      (fun a : α => decide ((pOf M D d (enc a)).twoPowB <
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt +
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt))
      enc encBool
      (fun a => ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length) +
        nisanROf Kqm C_sc C_st (2 * d + 1) (enc a).length +
        steps a * ((enc a).length + 1) *
          (nisanROf Kqm C_sc C_st (2 * d + 1) (enc a).length +
            nisanLOf C_st (enc a).length ^ 2 + 1))
      (fun a => Nat.log2 (enc a).length +
        nisanQOf C_st (8 * (D * Fintype.card (Register k)) + 4 * d + 10) (enc a).length +
        nisanLOf C_st (enc a).length) := by
  let E_N := D * Fintype.card (Register k)
  let C_b := 8 * E_N + 4 * d + 10
  let C_d := 2 * d + 1
  refine queryMachine_computableInOFrom (nisanQM M) (fun _ => rfl)
    hstartO hqO hnextO hhaltO hfinO steps (fun a => nisanROf Kqm C_sc C_st C_d (enc a).length)
    (fun a => nisanQOf C_st C_b (enc a).length) (fun a => nisanLOf C_st (enc a).length)
    hsteps_pos hhalt hpre (fun a => ?_) (fun a => ?_) (fun a t ht => ?_) (fun a t ht => ?_)
    (fun a t ht => ?_) (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl)]
    change encBool (decide ((pOf M D d (enc a)).twoPowB < _)) =
      encBool (decide (((nisanQM M).runFrom (enc a) _ (steps a)).sc.p.twoPowB < _))
    rw [hpEnd a]
  · exact (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact (hlen_bd (enc a) _ (hvalid a t ht) (hu0 a)).2.1.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
  · obtain ⟨hsc, hst, hmc⟩ := hlen_bd (enc a) _ (hvalid a t ht) (hu0 a)
    have h := nisanQM_step_time_le (Kqm := Kqm) (hvalid a t ht) hsc hst hmc
    exact ⟨h.1, h.2.1, fun _ => h.2.2⟩
  · have hv := hvalid a t ht
    have hstQ := (hlen_bd (enc a) _ hv (hu0 a)).2.1
    have hb_le : ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t).sc.p.b ≤
        C_b * (Nat.log2 (enc a).length + 1) ^ 2 := by
      rw [hv.1]
      exact (b_le_Cb_mul_log2_succ E_N d (enc a).length).trans
        (Nat.mul_le_mul_left C_b (Nat.le_self_pow two_ne_zero _))
    have hQ : nisanQOf C_st C_b (enc a).length = C_st * (Nat.log2 (enc a).length + 1) ^ 2 +
        C_b * (Nat.log2 (enc a).length + 1) ^ 2 + (Nat.log2 (enc a).length + 1) ^ 2 := by
      dsimp only [nisanQOf]
      ring
    refine ⟨by rw [hQ]; omega, by rw [hQ]; omega, fun _ => ?_⟩
    dsimp only
    rw [hQ]
    omega
  · have hst : (encNisanState ((nisanQM M).runFrom (enc a)
        (mkNisanStart k M D d (enc a).length) (steps a))).length ≤ nisanLOf C_st (enc a).length :=
      (hlen_bd (enc a) _ (hvalid a (steps a) le_rfl) (hu0 a)).2.1.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
    have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hst 1) 2
    dsimp only [nisanROf]
    omega
  · have hst := (hlen_bd (enc a) _ (hvalid a (steps a) le_rfl) (hu0 a)).2.1
    dsimp only [nisanQOf]
    nlinarith
  · simp only [encBool_apply, List.length_singleton, nisanLOf]
    have : 1 ≤ (Nat.log2 (enc a).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith

/-- Internal `TISP` form of `BPL_subset_SC_two` ([Nisan1994]). -/
private theorem BPL_subset_TISP_poly_log2_sq {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ BPL enc) :
    ∃ c : ℕ, A ∈ TISP enc (fun n => (n + 1) ^ c) (fun n => (Nat.log2 n + 1) ^ 2) := by
  classical
  obtain ⟨k, State, hfin, M, c_sp, d, hlog, hacc⟩ := exists_polyClock_of_mem_BPL hA
  let := Fintype.ofFinite State
  let D := radixExponent State c_sp
  obtain ⟨Kinit, hstartO⟩ :=
    computableInSpace_exists_inO_two_pow (nisanStart_inSpace (enc := enc) M D d)
  obtain ⟨Kqm, hqO, hnextO, hhaltO, hfinO⟩ := nisanQM_components_inO M
  obtain ⟨C_sc, C_st, hlen_bd⟩ := validState_lengths_le M D d
  have htraj (a : α) := runFrom_full M d (enc a) c_sp (hlog.runsInSpace a)
  choose hsFinal steps hlenF hgoodF hsteps_pos hsteps_le hhalt hpre hvalid hpEnd haccEnd using htraj
  let decideFn (a : α) : Bool :=
    decide ((pOf M D d (enc a)).twoPowB <
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt +
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt)
  have hdec_iff (a : α) : decideFn a = true ↔ a ∈ A :=
    nisan_decideFn_iff M c_sp d (enc a) (hlog.runsInTime a) (hacc a) _
      (nisan_acc_approx_exact M c_sp d (enc a) (hlog.runsInSpace a) (hsFinal a) _
        (hlenF a) (hgoodF a) (haccEnd a))
  let E_N := D * Fintype.card (Register k)
  let C_b := 8 * E_N + 4 * d + 10
  have hO_dec := nisanQM_decideFn_inO M D d Kinit Kqm C_sc C_st steps hstartO hqO hnextO hhaltO
    hfinO hlen_bd (fun a => (pOf_pos_facts M d (enc a) c_sp (hlog.runsInSpace a)).2.2.1)
    hsteps_pos hhalt hpre hvalid hpEnd
  obtain ⟨C_t, c_exp, hCt⟩ := nisan_total_time_poly M D d Kinit Kqm C_sc C_st steps hsteps_le
  have hspace_le (a : α) : Nat.log2 (enc a).length + nisanQOf C_st C_b (enc a).length +
      nisanLOf C_st (enc a).length ≤
      (2 * C_st + C_b + 3) * (Nat.log2 (enc a).length + 1) ^ 2 + (2 * C_st + C_b + 3) := by
    have h1 : Nat.log2 (enc a).length ≤ (Nat.log2 (enc a).length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
    dsimp only [nisanQOf, nisanLOf]
    nlinarith
  have hmem_tisp : {a | decideFn a = true} ∈
      TISP enc (fun n => C_t * (n + 1) ^ c_exp + C_t)
        (fun n => (2 * C_st + C_b + 3) * (Nat.log2 n + 1) ^ 2 + (2 * C_st + C_b + 3)) :=
    setOf_mem_TISP_of_computableInO hO_dec hCt hspace_le
  have hset_eq : {a | decideFn a = true} = A := Set.ext hdec_iff
  rw [hset_eq] at hmem_tisp
  exact ⟨c_exp, TISP_mono_of_le_mul_add (C := max C_t (2 * C_st + C_b + 3))
    (fun n => Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (le_max_left ..))
    (fun n => Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right ..)) (le_max_right ..))
    hmem_tisp⟩

/-- **`BPL ⊆ SC²`** ([Nisan1994]; cf. [AroraBarak09]): every two-sided-error randomized
logarithmic-space language is decided deterministically in simultaneous polynomial time and
`O((log₂ n + 1) ^ 2)` space. -/
theorem BPL_subset_SC_two {α : Type} {enc : α ↪ List Bool} :
    BPL enc ⊆ SCk 2 enc :=
  fun _ hA => mem_SCk.mpr (BPL_subset_TISP_poly_log2_sq hA)

/-- **`RL ⊆ SC²`** ([Nisan1994]): one-sided-error randomized logarithmic space lies in the second
level of Steve's Class. -/
theorem RL_subset_SC_two {α : Type} {enc : α ↪ List Bool} :
    RL enc ⊆ SCk 2 enc :=
  RL_subset_BPL.trans BPL_subset_SC_two

/-- **`BPL ⊆ SC`** ([Nisan1994]): two-sided-error randomized logarithmic space lies in Steve's
Class. -/
theorem BPL_subset_SC {α : Type} {enc : α ↪ List Bool} :
    BPL enc ⊆ SC enc :=
  BPL_subset_SC_two.trans (SCk_subset_SC 2)

end MainTheorems

end Cslib.Complexity

