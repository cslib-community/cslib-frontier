/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Separation
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Polynomial-space complexity cores

This module extends the complexity-core theory of `Immune.Core`, `Immune.PolyTimeCore`, and
`Immune.RecursiveCore` from polynomial time (`P`) to polynomial space (`PSPACE`).

A set `X` is a **polynomial-space complexity core** of `A` (`Cslib.Complexity.IsPolySpaceCore`)
when every multi-tape Turing machine with binary alphabet and finitely many states deciding `A`
uses more than `s |enc x|` work-tape cells on all but finitely many `x ∈ X`, for every
polynomially bounded `s`. For decidable problems, these coincide with the class-level complexity
cores for `PSPACE` (`Cslib.Complexity.isPolySpaceCore_iff_isComplexityCore`):

* From `IsComplexityCore (PSPACE enc) A X` to `IsPolySpaceCore enc A X`: on any input where a
  decider `tm` stays within space `s |enc x|`, configuration counting bounds its halting time by
  `2 ^ poly(|enc x|)` and `Universal.cfgSpace_desc_le` bounds its simulated configuration size by
  `poly(|enc x|)`. Simulating `tm` via `Universal.budgetedUniversal` therefore puts the
  bounded-space halting instances for each answer bit inside a `PSPACE` subset of `A` or `Aᶜ`.
* From `IsPolySpaceCore enc A X` to `IsComplexityCore (PSPACE enc) A X`: for `B ∈ PSPACE enc`
  contained in `A` or `Aᶜ`, deciding `B` first and answering the constant bit on `B` yields a
  decider of `A` running in polynomial space on `B`.

Because `PSPACE enc` is countable (`Cslib.Complexity.countable_PSPACE`), contains all finite sets,
and is closed under union and complement, every problem outside `PSPACE enc` has an infinite proper
`PSPACE`-complexity core (`Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isPolySpaceCore`).
For any decidable problem `A` on bit strings outside `PSPACE`, a delayed diagonalization over
space-budgeted universal simulations constructs an `EXPSPACE` **selector**
`Cslib.Complexity.RecursiveSpaceCore.selected d`
(`Cslib.Complexity.RecursiveSpaceCore.selected_mem_EXPSPACE`), whose intersection
`core d A = A ∩ selected d` yields an infinite **decidable** proper `PSPACE`-complexity core
(`Cslib.Complexity.RecursiveSpaceCore.isDecidable_core`,
`Cslib.Complexity.exists_infinite_isDecidable_isPolySpaceCore`), instantiated unconditionally by
`PSPACE ⊊ EXPSPACE`
(`Cslib.Complexity.exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore`).

## Main definitions

* `Cslib.Complexity.IsPolySpaceCore`: machine-level polynomial-space complexity core.
* `Cslib.Complexity.RecursiveSpaceCore.spaceBudget`,
  `Cslib.Complexity.RecursiveSpaceCore.requirement`,
  `Cslib.Complexity.RecursiveSpaceCore.selected`, `Cslib.Complexity.RecursiveSpaceCore.core`:
  space-budgeted `PSPACE` requirements, the `EXPSPACE` delayed-diagonalization selector, and the
  resulting decidable proper core `A ∩ selected d`.

## Main results

* `Cslib.Complexity.isDecidable_of_mem_PSPACE`, `Cslib.Complexity.countable_PSPACE`,
  `Cslib.Complexity.isDecidable_of_mem_EXPSPACE`: `PSPACE` and `EXPSPACE` problems are decidable,
  and `PSPACE` is countable.
* `Cslib.Complexity.isPolySpaceCore_iff_isComplexityCore`: equivalence of machine-level
  polynomial-space cores and `PSPACE` complexity cores for decidable problems.
* `Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isPolySpaceCore`: a problem lies outside
  `PSPACE` iff it has an infinite proper polynomial-space complexity core.
* `Cslib.Complexity.exists_infinite_isDecidable_isPolySpaceCore`,
  `Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isDecidable_isPolySpaceCore`: decidable
  proper `PSPACE`-complexity cores for decidable bit-string problems outside `PSPACE`.
* `Cslib.Complexity.exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore`,
  `Cslib.Complexity.PolyTimeHard.exists_infinite_isPolySpaceCore_EXPSPACE`: unconditional
  `PSPACE`-complexity cores from `PSPACE ⊊ EXPSPACE`.
* `Cslib.Complexity.PSPACEHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE`,
  `Cslib.Complexity.TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE`: polynomial-time cores
  for `PSPACE`-hard problems (and `TQBF`) assuming `P ≠ PSPACE`.

## References

* [N. Lynch, *On reducibility to complex or sparse sets*][Lynch1975]
* [P. Orponen, U. Schöning, *The density and complexity of polynomial cores for intractable
  sets*][OrponenSchoening1986]
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Complexity

/-! ### Countability and decidability of `PSPACE` and `EXPSPACE` -/

/-- **Problems in `PSPACE` are decidable.** -/
theorem isDecidable_of_mem_PSPACE {α : Type*} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSPACE enc) : IsDecidable A enc :=
  let ⟨t, s, _, hdec⟩ := mem_PSPACE_iff.mp hA
  ⟨t, s, hdec⟩

/-- **There are countably many problems in `PSPACE`.** -/
theorem countable_PSPACE {α : Type*} (enc : α ↪ List Bool) : (PSPACE enc).Countable :=
  (countable_setOf_isDecidable enc).mono fun _ => isDecidable_of_mem_PSPACE

/-- **Problems in `EXPSPACE` are decidable.** -/
theorem isDecidable_of_mem_EXPSPACE {α : Type*} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ EXPSPACE enc) : IsDecidable A enc :=
  let ⟨_, _, _, _, hdec⟩ := mem_EXPSPACE_iff.mp hA
  ⟨_, _, hdec⟩

/-! ### Polynomial-space universal simulation helpers -/

private theorem foldr_max_le_length_encList (x : List ℕ) :
    x.foldr max 0 ≤ (encList encUnary x).length := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    have ha : (encUnary a).length ≤ (encList encUnary (a :: xs)).length := by
      simp only [encList_cons]; enc_len
    have hxs : (encList encUnary xs).length ≤ (encList encUnary (a :: xs)).length := by
      simp only [encList_cons]; enc_len
    simp only [encUnary_apply, List.length_replicate] at ha
    simp only [List.foldr_cons]
    omega

private theorem length_le_length_encList_unary (x : List ℕ) :
    x.length ≤ (encList encUnary x).length := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    have hxs : (encList encUnary xs).length + 1 ≤ (encList encUnary (a :: xs)).length := by
      simp only [encList_cons]; enc_len
    simp only [List.length_cons]
    omega

private theorem budgetSpace_le_linear (i : Desc × List ℕ × ℕ × ℕ) :
    budgetSpace i ≤ 80 * (eInS i).length + 80 := by
  rcases i with ⟨d, x, t, b⟩
  have hB := budgetSpace_le d x b t
  have h1 : descLen d ≤ (eInS (d, x, t, b)).length := by simp only [descLen, eInS]; enc_len
  have h2 : b ≤ (eInS (d, x, t, b)).length := by
    have : (encUnary b).length ≤ (eInS (d, x, t, b)).length := by simp only [eInS]; enc_len
    simpa [encUnary_apply] using this
  have h3 : (encNat t).length ≤ (eInS (d, x, t, b)).length := by simp only [eInS]; enc_len
  have h4 : (encList encUnary x).length ≤ (eInS (d, x, t, b)).length := by simp only [eInS]; enc_len
  have h5 : (encNat (x.length + 1)).length ≤ (encList encUnary x).length + 2 := by
    have := length_encNat_le_self (x.length + 1)
    have := length_le_length_encList_unary x
    omega
  have h6 : x.foldr max 0 ≤ (encList encUnary x).length := foldr_max_le_length_encList x
  omega

/-- The space-budgeted universal simulator is computable within polynomial space in `eInS`. -/
private theorem computableInPolySpace_budgetedUniversal :
    ComputableInPolySpace budgetedUniversal eInS eOut := by
  obtain ⟨c, hts, hl⟩ := computableInO_budgetedUniversal
  exact ComputableInPolySpace.of_inSpace
    ⟨fun n => 80 * n + 80, by fun_prop, budgetSpace_le_linear⟩ ⟨_, c, hts, hl⟩

/-- Soundness of `budgetedUniversal` on the description of a total binary decider `tm`:
if the budgeted simulation halts with single output bit `r`, then `r = indicator A a`. -/
private theorem indicator_eq_of_budgetedUniversal {β : Type} {enc : β ↪ List Bool} {A : Set β}
    {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)
    (htm : ∀ a, tm.Computes (enc a) [indicator A a]) {a : β} {t b : ℕ} {r : Bool}
    (heq : budgetedUniversal (desc eS eBit tm, (enc a).map eBit, t, b) = ([eBit r], true)) :
    indicator A a = r := by
  obtain ⟨j, -, hiter, -⟩ := budgetStep_iterate (desc eS eBit tm) ((enc a).map eBit) b t
  simp only [budgetedUniversal, hiter, Prod.mk.injEq] at heq
  have hsim := simulate_desc eS eBit tm (enc a) j
  have hst : (tm.runFrom (tm.initCfg (enc a)) j).Halted := by
    rw [Cfg.Halted, ← Option.isNone_iff_eq_none]
    have h2 := congrArg Prod.snd hsim
    simp only [simulate, run] at h2 heq
    exact h2.symm.trans heq.2
  have hout : ((stepOut (desc eS eBit tm) ((enc a).map eBit))^[j] (init (desc eS eBit tm), [])).2 =
      [eBit (indicator A a)] := by
    have h1 := congrArg Prod.fst hsim
    simp only [simulate] at h1
    rw [h1, (htm a).output_eq_of_halted hst]
    rfl
  rw [hout] at heq
  exact eBit.injective (List.singleton_injective heq.1)

/-- For a finite binary machine `tm` and space polynomial `c * (n + 1) ^ d`, there is a single
polynomial budget `B(n) = K * (n + 1) ^ (d + 1) + K` such that `2 ^ B(n)` dominates the
configuration-counting halting bound and `B(n)` dominates `cfgSpace` for every step count `T`. -/
private theorem exists_budget_poly_bound {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (c d : ℕ) :
    ∃ K : ℕ, ∀ (w : List Bool) (s : ℕ), s ≤ c * (w.length + 1) ^ d →
      (w.length + 2) * storageBound Bool State k s ≤ 2 ^ (K * (w.length + 1) ^ (d + 1) + K) ∧
      (tm.RunsInSpace w s → ∀ T : ℕ,
        cfgSpace (desc eS eBit tm) (w.map eBit) T ≤ K * (w.length + 1) ^ (d + 1) + K) := by
  let D := descLen (desc eS eBit tm)
  let base := storageBoundBase Bool State k
  let e := storageBoundExp Bool k
  let K := (12 * D + 40) * (c + 3) + base + e * c + 4
  refine ⟨K, fun w s hs => ?_⟩
  have hp1 : w.length + 1 ≤ (w.length + 1) ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) _
  have hpd : (w.length + 1) ^ d ≤ (w.length + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
  have hs' : s ≤ c * (w.length + 1) ^ (d + 1) := hs.trans (Nat.mul_le_mul_left c hpd)
  refine ⟨?_, fun hrs T => ?_⟩
  · have h1 : w.length + 2 ≤ 2 ^ (w.length + 2) := Nat.lt_two_pow_self.le
    have h2 : base ≤ 2 ^ base := Nat.lt_two_pow_self.le
    have hpow : w.length + 2 + base + e * s ≤ K * (w.length + 1) ^ (d + 1) + K := by
      have hes : e * s ≤ e * c * (w.length + 1) ^ (d + 1) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left e hs'
      have hK : e * c + 2 ≤ K := by omega
      have hK2 : base + 2 ≤ K := by omega
      have hmul := Nat.mul_le_mul_right ((w.length + 1) ^ (d + 1)) hK
      have := Nat.one_le_pow (d + 1) (w.length + 1) (Nat.succ_pos _)
      nlinarith
    calc (w.length + 2) * storageBound Bool State k s
        ≤ 2 ^ (w.length + 2) * (base * 2 ^ (e * s)) :=
          Nat.mul_le_mul h1 (storageBound_le_base_mul_pow s)
      _ ≤ 2 ^ (w.length + 2) * (2 ^ base * 2 ^ (e * s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 2 ^ (w.length + 2 + base + e * s) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (K * (w.length + 1) ^ (d + 1) + K) := Nat.pow_le_pow_right (by norm_num) hpow
  · have hcfg := cfgSpace_desc_le eS tm w hrs T
    have hlen : (encNat (w.length + 1)).length ≤ w.length + 1 := length_encNat_le_self _
    have hsum : s + (encNat (w.length + 1)).length + 1 ≤
        (c + 2) * (w.length + 1) ^ (d + 1) + 1 := by
      nlinarith
    have hK : (12 * D + 40) * (c + 2) ≤ K := by dsimp only [K]; nlinarith
    have hK2 : 12 * D + 40 ≤ K := by dsimp only [K]; nlinarith
    calc cfgSpace (desc eS eBit tm) (w.map eBit) T
        ≤ (12 * D + 40) * ((c + 2) * (w.length + 1) ^ (d + 1) + 1) :=
          hcfg.trans (Nat.mul_le_mul_left _ hsum)
      _ = (12 * D + 40) * (c + 2) * (w.length + 1) ^ (d + 1) + (12 * D + 40) := by ring
      _ ≤ K * (w.length + 1) ^ (d + 1) + K :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hK) hK2

/-! ### Machine-level polynomial-space complexity cores -/

section PolySpaceCore

variable {β : Type} {enc : β ↪ List Bool} {A X : Set β}

/-- `X` is a **polynomial-space complexity core** of `A`: for every machine with a binary alphabet
and finitely many states deciding `A`, and every polynomially bounded `s`, the machine stays within
`s (enc x).length` work-tape cells on only finitely many `x ∈ X`. -/
def IsPolySpaceCore (enc : β ↪ List Bool) (A X : Set β) : Prop :=
  ∀ (k : ℕ) (State : Type) [Finite State] (tm : MultiTapeTM k Bool State),
    (∀ a, tm.Computes (enc a) [indicator A a]) → ∀ s : ℕ → ℕ, PolynomiallyBounded s →
      {x ∈ X | tm.RunsInSpace (enc x) (s (enc x).length)}.Finite

theorem isPolySpaceCore_iff : IsPolySpaceCore enc A X ↔
    ∀ (k : ℕ) (State : Type) [Finite State] (tm : MultiTapeTM k Bool State),
      (∀ a, tm.Computes (enc a) [indicator A a]) → ∀ s : ℕ → ℕ, PolynomiallyBounded s →
        {x ∈ X | tm.RunsInSpace (enc x) (s (enc x).length)}.Finite :=
  Iff.rfl

/-- **Complexity cores for `PSPACE` are polynomial-space complexity cores**: the instances on which
a decider stays within a polynomial space bound lie in a same-answer problem in `PSPACE`, by
space-budgeted universal simulation with a configuration-counting clock. -/
theorem IsComplexityCore.isPolySpaceCore (h : IsComplexityCore (PSPACE enc) A X) :
    IsPolySpaceCore enc A X := by
  classical
  intro k State _ tm htm s hs
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨K, hK⟩ := exists_budget_poly_bound eS tm c d
  let bud : β → ℕ := fun a => K * ((enc a).length + 1) ^ (d + 1) + K
  let B : Bool → Set β := fun b =>
    {a | budgetedUniversal (desc eS eBit tm, (enc a).map eBit, 2 ^ bud a, bud a) =
      ([eBit b], true)}
  have hBPS (b : Bool) : B b ∈ PSPACE enc := by
    have he : ComputableInPolyTime (fun a : β => enc a) enc encBits := .of_eq fun _ => rfl
    have hbud : ComputableInPolyTime bud enc encUnary := by unfold bud; fun_prop
    have hpow : ComputableInPolyTime (fun a : β => 2 ^ bud a) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp hbud
    have hin : ComputableInPolyTime
        (fun a : β => (desc eS eBit tm, (enc a).map eBit, 2 ^ bud a, bud a)) enc eInS := by
      unfold eInS
      fun_prop
    have hsim : ComputableInPolySpace
        (fun a : β => budgetedUniversal (desc eS eBit tm, (enc a).map eBit, 2 ^ bud a, bud a))
        enc eOut := computableInPolySpace_budgetedUniversal.comp (.of_polyTime hin)
    have hdec : ComputableInPolyTime (fun p : List ℕ × Bool => decide (p = ([eBit b], true)))
        eOut encBool := by unfold eOut; fun_prop
    exact ⟨_, (ComputableInPolySpace.of_polyTime hdec).comp hsim, fun a => by simp [B]⟩
  have hfin (b : Bool) : (B b ∩ X).Finite :=
    isComplexityCore_iff.mp h _ (hBPS b) <| by
      cases b
      · exact .inr fun a ha => by
          simpa [indicator] using indicator_eq_of_budgetedUniversal eS tm htm ha
      · exact .inl fun a ha => by
          simpa [indicator] using indicator_eq_of_budgetedUniversal eS tm htm ha
  refine ((hfin false).union (hfin true)).subset fun x ⟨hxX, hxs⟩ => ?_
  obtain ⟨u, hu, hout⟩ := htm x
  have hcts : tm.ComputesInTimeAndSpace (enc x) [indicator A x] u (s (enc x).length) :=
    ⟨⟨u, hu, hout⟩, runsInTime_of_halted hu, hxs⟩
  obtain ⟨htime, hcfg⟩ := hK (enc x) (s (enc x).length) (hcd (enc x).length)
  obtain ⟨hhalt, hout'⟩ := hcts.of_card.runFrom_of_le htime
  have hmem : x ∈ B (indicator A x) := by
    have hbu := budgetedUniversal_desc eS eBit tm (enc x) (2 ^ bud x) (bud x) (hcfg hxs _)
    simp only [B, Set.mem_ofPred_eq, bud, hbu, hout', List.map_singleton, List.take_succ_cons,
      List.take_nil, Prod.mk.injEq, true_and, Option.isNone_iff_eq_none]
    exact hhalt
  cases hb : indicator A x
  · exact .inl ⟨hb ▸ hmem, hxX⟩
  · exact .inr ⟨hb ▸ hmem, hxX⟩

/-- A problem in `PSPACE` on which the decidable problem `A` is constant, with value `b`, meets
every polynomial-space complexity core of `A` in a finite set. -/
private theorem IsPolySpaceCore.finite_inter_of_indicator_eq {B : Set β}
    (h : IsPolySpaceCore enc A X) (hA : IsDecidable A enc) (hB : B ∈ PSPACE enc) {b : Bool}
    (hBA : ∀ x ∈ B, indicator A x = b) : (B ∩ X).Finite := by
  obtain ⟨c, Tc, Sc, hcO, hSc, hcB⟩ := mem_PSPACE_iff_computableInO.mp hB
  obtain ⟨tA, sA, hAc⟩ := hA
  have hAO : ComputableInOWithOutput (indicator A) enc encBool tA (fun a => tA a + sA a) :=
    .of_bounds hAc 1 (fun _ => by omega) (fun _ => by omega) fun a =>
      le_trans (hAc.length_le a) (by omega)
  have hite := hcO.ite (ComputableInOWithOutput.const (encMid := encBool) b) hAO
  have heq : (fun x => if c x then b else indicator A x) = indicator A := funext fun x => by
    split_ifs with hx
    · exact (hBA x ((hcB x).mpr hx)).symm
    · rfl
  rw [heq] at hite
  obtain ⟨k, ⟨k', State, _, tm, htm⟩, -⟩ := hite
  obtain ⟨c₁, d₁, hcd⟩ := hSc.exists_le
  have hs : PolynomiallyBounded fun n => k * (c₁ * (n + 1) ^ d₁ + n + 1) := by fun_prop
  refine (h k' State tm (fun a => (htm a).1) _ hs).subset fun x ⟨hxB, hxX⟩ =>
    ⟨hxX, (htm x).2.2.mono ?_⟩
  simp only [(hcB x).mp hxB, ↓reduceIte]
  have := hcd x
  exact Nat.mul_le_mul_left k (by omega)

/-- **Polynomial-space complexity cores of decidable problems are complexity cores for `PSPACE`.**
-/
theorem IsPolySpaceCore.isComplexityCore (h : IsPolySpaceCore enc A X) (hA : IsDecidable A enc) :
    IsComplexityCore (PSPACE enc) A X := by
  classical
  refine isComplexityCore_iff.mpr fun B hB hBA => ?_
  rcases hBA with hBA | hBA
  · exact h.finite_inter_of_indicator_eq hA hB (b := true) fun x hx => by
      simp [indicator, hBA hx]
  · exact h.finite_inter_of_indicator_eq hA hB (b := false) fun x hx => by
      simp [indicator, show x ∉ A from hBA hx]

/-- **For decidable problems, polynomial-space complexity cores are the complexity cores for
`PSPACE`.** -/
theorem isPolySpaceCore_iff_isComplexityCore (hA : IsDecidable A enc) :
    IsPolySpaceCore enc A X ↔ IsComplexityCore (PSPACE enc) A X :=
  ⟨fun h => h.isComplexityCore hA, IsComplexityCore.isPolySpaceCore⟩

/-- A problem in `PSPACE` has only finite polynomial-space complexity cores. -/
theorem IsPolySpaceCore.finite_of_mem_PSPACE (h : IsPolySpaceCore enc A X)
    (hA : A ∈ PSPACE enc) : X.Finite :=
  (h.isComplexityCore (isDecidable_of_mem_PSPACE hA)).finite_of_mem hA (compl_mem_PSPACE hA)

/-- Every polynomial-space complexity core is a polynomial-time complexity core, since `P ⊆ PSPACE`.
-/
theorem IsPolySpaceCore.isPolyTimeCore (h : IsPolySpaceCore enc A X) (hA : IsDecidable A enc) :
    IsPolyTimeCore enc A X :=
  ((h.isComplexityCore hA).mono P_subset_PSPACE).isPolyTimeCore

/-- **Problems outside `PSPACE` have infinite proper cores for `PSPACE`.** -/
theorem exists_infinite_isComplexityCore_PSPACE_subset (hA : A ∉ PSPACE enc) :
    ∃ X ⊆ A, X.Infinite ∧ IsComplexityCore (PSPACE enc) A X :=
  exists_infinite_isComplexityCore_subset (countable_PSPACE enc)
    (fun _ hF => P_subset_PSPACE hF.mem_P) (fun _ hB _ hB' => union_mem_PSPACE hB hB') hA

/-- **A problem is outside `PSPACE` exactly when it has an infinite core for `PSPACE`.** -/
theorem notMem_PSPACE_iff_exists_infinite_isComplexityCore :
    A ∉ PSPACE enc ↔ ∃ X ⊆ A, X.Infinite ∧ IsComplexityCore (PSPACE enc) A X :=
  ⟨exists_infinite_isComplexityCore_PSPACE_subset,
    fun ⟨_, _, hX, h⟩ hA => hX (h.finite_of_mem hA (compl_mem_PSPACE hA))⟩

/-- **A problem is outside `PSPACE` exactly when it has an infinite polynomial-space complexity
core inside it.** -/
theorem notMem_PSPACE_iff_exists_infinite_isPolySpaceCore :
    A ∉ PSPACE enc ↔ ∃ X ⊆ A, X.Infinite ∧ IsPolySpaceCore enc A X := by
  refine ⟨fun hA => ?_, fun ⟨_, _, hX, h⟩ hA => hX (h.finite_of_mem_PSPACE hA)⟩
  obtain ⟨X, hXA, hX, hcore⟩ := exists_infinite_isComplexityCore_PSPACE_subset hA
  exact ⟨X, hXA, hX, hcore.isPolySpaceCore⟩

/-- **`PSPACE`-bi-immunity in terms of machines**: a decidable problem is `PSPACE`-bi-immune
exactly when it and its complement are infinite and every decider uses superpolynomial space
almost everywhere. -/
theorem isBiImmune_PSPACE_iff_isPolySpaceCore_univ (hA : IsDecidable A enc) :
    IsBiImmune (PSPACE enc) A ↔ A.Infinite ∧ Aᶜ.Infinite ∧ IsPolySpaceCore enc A Set.univ := by
  rw [isBiImmune_iff_isComplexityCore_univ, isPolySpaceCore_iff_isComplexityCore hA]

/-- Every machine deciding a `PSPACE`-bi-immune problem uses superpolynomial space almost
everywhere. -/
theorem IsBiImmune.isPolySpaceCore_univ (h : IsBiImmune (PSPACE enc) A) :
    IsPolySpaceCore enc A Set.univ :=
  (isBiImmune_iff_isComplexityCore_univ.mp h).2.2.isPolySpaceCore

end PolySpaceCore

/-! ### Decidable `PSPACE` complexity cores via delayed diagonalization -/

namespace RecursiveSpaceCore

open Ladner
open Cslib.ForMathlib.List (courseOfValues courseOfValues_succ courseOfValues_eq
  length_courseOfValues)

/-- The space budget `(2 * l + 2) ^ e` of requirement `e` on inputs of length `l`. -/
def spaceBudget (e l : ℕ) : ℕ := (2 * l + 2) ^ e

/-- **Space requirement `e`**: the problem of bit strings accepted by the machine with index `e`
within configuration budget `spaceBudget e |w|` and time clock `2 ^ spaceBudget e |w|`. -/
def requirement (e : ℕ) : Set (List Bool) :=
  {w | budgetedUniversal (decodeDesc (undelimit (word e)), w.map eBit,
      2 ^ spaceBudget e w.length, spaceBudget e w.length) = ([eBit true], true)}

/-- Membership in space requirement `e`, known at stage `n`: the budget `spaceBudget e |w|` is at
most `n`, and the space-budgeted universal simulation accepts. -/
def memReq (e n : ℕ) (w : List Bool) : Bool :=
  decide (capPow (2 * w.length + 2) e (n + 1) ≤ n) &&
    decide (budgetedUniversal (decodeDesc (undelimit (word e)), w.map eBit,
      2 ^ capPow (2 * w.length + 2) e (n + 1),
      capPow (2 * w.length + 2) e (n + 1)) = ([eBit true], true))

theorem memReq_iff {e n : ℕ} {w : List Bool} :
    memReq e n w = true ↔ spaceBudget e w.length ≤ n ∧ w ∈ requirement e := by
  simp only [memReq, requirement, Set.mem_ofPred_eq, capPow, spaceBudget, Bool.and_eq_true]
  by_cases hc : (2 * w.length + 2) ^ e ≤ n
  · simp [Nat.min_eq_left (Nat.le_succ_of_le hc), hc]
  · simp [hc]

/-- **Every space requirement is in `PSPACE`.** -/
theorem requirement_mem_PSPACE (e : ℕ) : requirement e ∈ PSPACE encBits := by
  have hbud : ComputableInPolyTime (fun w : List Bool => spaceBudget e w.length)
      encBits encUnary := by unfold spaceBudget; fun_prop
  have hpow : ComputableInPolyTime (fun w : List Bool => 2 ^ spaceBudget e w.length)
      encBits encNat := ComputableInPolyTime.binary_two_pow.comp hbud
  have hin : ComputableInPolyTime
      (fun w : List Bool => (decodeDesc (undelimit (word e)), w.map eBit,
        2 ^ spaceBudget e w.length, spaceBudget e w.length)) encBits eInS := by
    unfold eInS
    fun_prop
  have hsim : ComputableInPolySpace
      (fun w : List Bool => budgetedUniversal (decodeDesc (undelimit (word e)), w.map eBit,
        2 ^ spaceBudget e w.length, spaceBudget e w.length)) encBits eOut :=
    computableInPolySpace_budgetedUniversal.comp (.of_polyTime hin)
  have hdec : ComputableInPolyTime (fun p : List ℕ × Bool => decide (p = ([eBit true], true)))
      eOut encBool := by unfold eOut; fun_prop
  exact ⟨_, (ComputableInPolySpace.of_polyTime hdec).comp hsim, fun w => by simp [requirement]⟩

/-- **Every problem in `PSPACE encBits` is a space requirement**, with arbitrarily large index. -/
theorem exists_requirement_eq {B : Set (List Bool)} (hB : B ∈ PSPACE encBits) (N : ℕ) :
    ∃ e, N ≤ e ∧ requirement e = B := by
  obtain ⟨t, s, hs, hdec⟩ := mem_PSPACE_iff.mp hB
  obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, d, hcd⟩ := hs.exists_le
  obtain ⟨K, hK⟩ := exists_budget_poly_bound eS tm c d
  obtain ⟨e, he, hdesc⟩ := exists_index_ge (desc eS eBit tm) (N + (K + K) + (d + 1))
  refine ⟨e, by omega, Set.ext fun w => ?_⟩
  have hle : K * (w.length + 1) ^ (d + 1) + K ≤ spaceBudget e w.length := by
    have h1 := le_clock (c := K + K) (e := d + 1) (i := e) (by omega) w.length
    have h2 : 1 ≤ (w.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    change _ ≤ clock e w.length
    nlinarith
  obtain ⟨htime, hcfg⟩ := hK w (s w) (hcd w)
  have hts : tm.ComputesInTimeAndSpace w [f w] (t w) (s w) := by
    simpa only [encBits_apply, encBool_apply] using htm w
  have htime' : (w.length + 2) * storageBound Bool State k (s w) ≤ 2 ^ spaceBudget e w.length :=
    htime.trans (Nat.pow_le_pow_right (by norm_num) hle)
  have hcfg' : cfgSpace (desc eS eBit tm) (w.map eBit) (2 ^ spaceBudget e w.length) ≤
      spaceBudget e w.length := (hcfg hts.2.2 _).trans hle
  obtain ⟨hhalt, hout⟩ := hts.of_card.runFrom_of_le htime'
  simp only [requirement, Set.mem_ofPred_eq, hdesc,
    budgetedUniversal_desc eS eBit tm w _ _ hcfg', hout, List.map_singleton,
    List.take_succ_cons, List.take_nil, Option.isNone_iff_eq_none, hhalt, Prod.mk.injEq,
    and_true, List.singleton_inj, eBit.injective.eq_iff, ← hf w]

/-! #### Polynomial-space loop combinators for stages -/

private theorem computableInPolySpace_anyRange {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {N : α → ℕ} {p : α × ℕ → Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hp : ComputableInPolySpace p (encProd encIn encUnary) encBool) :
    ComputableInPolySpace (fun a => (List.range (N a)).any fun i => p (a, i)) encIn encBool := by
  let encS := encProd (encProd encIn encUnary) encBool
  let step : (α × ℕ) × Bool → (α × ℕ) × Bool :=
    fun s => ((s.1.1, s.1.2 + 1), s.2 || p s.1)
  have hstep : ComputableInPolySpace step encS encS := by
    have h1 : ComputableInPolyTime (fun s : (α × ℕ) × Bool => (s.1.1, s.1.2 + 1))
        encS (encProd encIn encUnary) := by fun_prop
    have h2 : ComputableInPolySpace (fun s : (α × ℕ) × Bool => (s.2, p s.1))
        encS (encProd encBool encBool) :=
      (ComputableInPolySpace.of_polyTime (by fun_prop)).prod
        (hp.comp (.of_polyTime (by fun_prop)))
    have hor : ComputableInPolyTime (fun q : Bool × Bool => q.1 || q.2)
        (encProd encBool encBool) encBool := by fun_prop
    exact (ComputableInPolySpace.of_polyTime h1).prod
      ((ComputableInPolySpace.of_polyTime hor).comp h2)
  have hiter_eq (a : α) : ∀ k, step^[k] ((a, 0), false) =
      ((a, k), (List.range k).any fun i => p (a, i)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, List.range_succ, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false]
  have hN_nat : ComputableInPolyTime N encIn encNat :=
    ComputableInDegree.unaryToNat.computableInPolyTime.comp hN
  have hinit : ComputableInPolySpace (fun a : α => ((a, 0), false)) encIn encS :=
    ComputableInPolySpace.of_polyTime (by fun_prop)
  have hB : PolyBounded (fun a => (encIn a).length)
      (fun a => 4 * (encIn a).length + 2 * N a + 10) := by
    have := hN.polyBounded
    growth_poly
  have hloop := ComputableInPolySpace.iterate hN_nat hinit hstep hB fun a k hk => by
    rw [hiter_eq]
    simp only [encS, length_encProd, encUnary_apply, encBool_apply, List.length_replicate,
      List.length_singleton]
    omega
  exact ((ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd _ _)).comp hloop).congr
    fun a => by rw [hiter_eq]

private theorem computableInPolySpace_bitsCourseOfValues {step : List Bool → Bool}
    (hstep : ComputableInPolySpace step encBits encBool) :
    ComputableInPolySpace (courseOfValues step) encUnary encBits := by
  let f : List Bool → List Bool := fun T => T ++ [step T]
  have hf : ComputableInPolySpace f encBits encBits := by
    have happ : ComputableInPolyTime (fun q : List Bool × Bool => q.1 ++ [q.2])
        (encProd encBits encBool) encBits := by fun_prop
    exact (ComputableInPolySpace.of_polyTime happ).comp (ComputableInPolySpace.id'.prod hstep)
  have hiter_eq : ∀ k, f^[k] [] = courseOfValues step k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, courseOfValues_succ]; rfl
  have hB : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n => n) :=
    ⟨id, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hloop := ComputableInPolySpace.iterate
    ComputableInDegree.unaryToNat.computableInPolyTime
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const ([] : List Bool))) hf hB
    fun n k hk => by
      rw [hiter_eq, encBits_apply, length_courseOfValues]
      exact hk
  exact hloop.congr hiter_eq

/-! #### The delayed-diagonalization stages -/

section Stages

variable (d : Desc)

private def decAt (n m : ℕ) (b : Bool) : Bool :=
  decide (runBool d (word m) n = some b)

private def coreCount (T : List Bool) : ℕ :=
  (List.range T.length).countP fun m => T.getD m false && decAt d T.length m true

/-- Requirement `e` is refuted at stage `n`: an earlier word is known at stage `n` to be in
space requirement `e`, and the decider `d` rejects it within `n` steps. -/
def refuted (e n : ℕ) : Bool :=
  (List.range n).any fun m => memReq e n (word m) && decAt d n m false

/-- The decision of stage `T.length`: every space requirement below the count is refuted or not
known to contain the word. -/
def stageBit (T : List Bool) : Bool :=
  !((List.range (coreCount d T)).any fun e =>
    !(refuted d e T.length || !memReq e T.length (word T.length)))

/-- The table of decisions of the first `n` stages. -/
def table (n : ℕ) : List Bool := courseOfValues (stageBit d) n

/-- Stage `n` selects the `n`-th word. -/
def selects (n : ℕ) : Bool := stageBit d (table d n)

/-- The words selected by their stage. -/
def selected : Set (List Bool) := {w | selects d (index w) = true}

/-- **The `PSPACE` core**: the selected words of `A`. -/
def core (A : Set (List Bool)) : Set (List Bool) := A ∩ selected d

private theorem computableInPolyTime_decAt :
    ComputableInPolyTime (fun p : ℕ × ℕ × Bool => decAt d p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBool)) encBool := by
  fun_prop [decAt]

private theorem computableInPolyTime_coreCount :
    ComputableInPolyTime (coreCount d) encBits encUnary := by
  have h := computableInPolyTime_decAt d
  fun_prop [coreCount]

private theorem computableInPolySpace_memReq_comp {α : Type} {encIn : α ↪ List Bool}
    {e n : α → ℕ} {w : α → List Bool}
    (he : ComputableInPolyTime e encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolySpace (fun a => memReq (e a) (n a) (w a)) encIn encBool := by
  let cap : α → ℕ := fun a => capPow (2 * (w a).length + 2) (e a) (n a + 1)
  have hcap : ComputableInPolyTime cap encIn encUnary := by unfold cap; fun_prop
  have hpow : ComputableInPolyTime (fun a => 2 ^ cap a) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hcap
  have hin : ComputableInPolyTime
      (fun a => (decodeDesc (undelimit (word (e a))), (w a).map eBit, 2 ^ cap a, cap a))
      encIn eInS := by
    unfold eInS
    fun_prop
  have hsim : ComputableInPolySpace
      (fun a => budgetedUniversal (decodeDesc (undelimit (word (e a))), (w a).map eBit,
        2 ^ cap a, cap a)) encIn eOut :=
    computableInPolySpace_budgetedUniversal.comp (.of_polyTime hin)
  have hdec : ComputableInPolyTime (fun q : List ℕ × Bool => decide (q = ([eBit true], true)))
      eOut encBool := by unfold eOut; fun_prop
  have hcond : ComputableInPolyTime (fun a => decide (cap a ≤ n a)) encIn encBool := by fun_prop
  have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact ((ComputableInPolySpace.of_polyTime hand).comp
    ((ComputableInPolySpace.of_polyTime hcond).prod
      ((ComputableInPolySpace.of_polyTime hdec).comp hsim))).congr fun _ => rfl

private theorem computableInPolySpace_refuted :
    ComputableInPolySpace (fun p : ℕ × ℕ => refuted d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have hbody : ComputableInPolySpace
      (fun q : (ℕ × ℕ) × ℕ =>
        memReq q.1.1 q.1.2 (word q.2) && decAt d q.1.2 q.2 false)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
    have h1 : ComputableInPolySpace
        (fun q : (ℕ × ℕ) × ℕ => memReq q.1.1 q.1.2 (word q.2))
        (encProd (encProd encUnary encUnary) encUnary) encBool :=
      computableInPolySpace_memReq_comp (by fun_prop) (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => decAt d q.1.2 q.2 false)
        (encProd (encProd encUnary encUnary) encUnary) encBool := by
      fun_prop [decAt]
    have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
        (encProd encBool encBool) encBool := by fun_prop
    exact (ComputableInPolySpace.of_polyTime hand).comp
      (h1.prod (ComputableInPolySpace.of_polyTime h2))
  exact computableInPolySpace_anyRange (N := fun p : ℕ × ℕ => p.2) (by fun_prop) hbody

private theorem computableInPolySpace_stageBit :
    ComputableInPolySpace (stageBit d) encBits encBool := by
  have hcc := computableInPolyTime_coreCount d
  have hbody : ComputableInPolySpace
      (fun q : List Bool × ℕ =>
        !(refuted d q.2 q.1.length || !memReq q.2 q.1.length (word q.1.length)))
      (encProd encBits encUnary) encBool := by
    have hpair : ComputableInPolyTime (fun q : List Bool × ℕ => (q.2, q.1.length))
        (encProd encBits encUnary) (encProd encUnary encUnary) := by polytime
    have h1 : ComputableInPolySpace (fun q : List Bool × ℕ => refuted d q.2 q.1.length)
        (encProd encBits encUnary) encBool :=
      (computableInPolySpace_refuted d).comp (ComputableInPolySpace.of_polyTime hpair)
    have h2 : ComputableInPolySpace
        (fun q : List Bool × ℕ => memReq q.2 q.1.length (word q.1.length))
        (encProd encBits encUnary) encBool :=
      computableInPolySpace_memReq_comp (by polytime) (by polytime) (by polytime)
    have hcomb : ComputableInPolyTime (fun b : Bool × Bool => !(b.1 || !b.2))
        (encProd encBool encBool) encBool := by polytime
    exact (ComputableInPolySpace.of_polyTime hcomb).comp (h1.prod h2)
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := by polytime
  exact (ComputableInPolySpace.of_polyTime hnot).comp (computableInPolySpace_anyRange hcc hbody)

/-- **The stage tables are computable in polynomial space** in their unary length. -/
theorem computableInPolySpace_table : ComputableInPolySpace (table d) encUnary encBits :=
  computableInPolySpace_bitsCourseOfValues (computableInPolySpace_stageBit d)

/-- **The stage decisions are computable in polynomial space** in their unary stage index. -/
theorem computableInPolySpace_selects : ComputableInPolySpace (selects d) encUnary encBool :=
  (computableInPolySpace_stageBit d).comp (computableInPolySpace_table d)

private theorem findIdx_two_pow_eq (y : List Bool) :
    (((List.range (2 * 2 ^ y.length)).find? fun j => decide (word j = y)).elim 0 id) =
      index y := by
  have hy : index y < 2 * 2 ^ y.length := by
    have := index_add_two_le y
    rw [pow_succ] at this
    omega
  have hf : (List.range (2 * 2 ^ y.length)).find? (fun j => decide (word j = y)) =
      some (index y) := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [word_index], List.mem_range.mpr hy, fun j hj => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro rfl
    rw [index_word] at hj
    exact lt_irrefl _ hj
  simp only [hf, Option.elim_some, id_eq]

private theorem setOf_index_mem_EXPSPACE_of_computableInPolySpace {sel : ℕ → Bool}
    (hsel : ComputableInPolySpace sel encUnary encBool) :
    {y : List Bool | sel (index y) = true} ∈ EXPSPACE encBits := by
  let findIdx : List Bool × ℕ → ℕ :=
    fun p => ((List.range (2 * p.2)).find? fun j => decide (word j = p.1)).elim 0 id
  have hfind : ComputableInPolyTime findIdx (encProd encBits encUnary) encUnary := by
    unfold findIdx; fun_prop
  obtain ⟨S, hSpoly, hSspace⟩ := (hsel.comp (.of_polyTime hfind)).exists_inSpace
  obtain ⟨cS, dS, hSle⟩ := hSpoly.exists_le
  have h2pow : ComputableInOWithOutput (fun y : List Bool => 2 ^ y.length) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (ComputableInDegree.two_pow_length encBits).inO_one.of_enc_eq fun _ => rfl
  have hpad : ComputableInOWithOutput (fun y : List Bool => (y, 2 ^ y.length))
      encBits (encProd encBits encUnary)
      (fun y => y.length + (y.length + 2 ^ y.length))
      (fun y => y.length + (y.length + 2 ^ y.length)) :=
    (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl).prod
      (ComputableInOWithOutput.natToUnary.comp h2pow)
  obtain ⟨t1, c1, hc1, -⟩ := hSspace.comp (.of_inO hpad)
  have hbound (y : List Bool) :
      c1 * (y.length + (y.length + 2 ^ y.length) + S (y, 2 ^ y.length) + 1) ≤
        c1 * (cS + 1) * (4 ^ dS + 4) * 2 ^ ((dS + 1) * y.length) := by
    have hlt := Nat.lt_two_pow_self (n := y.length)
    have hpos := Nat.one_le_two_pow (n := y.length)
    have hlen : (encProd encBits encUnary (y, 2 ^ y.length)).length + 1 ≤ 4 * 2 ^ y.length := by
      enc_len
    have hle1 : 2 ^ y.length ≤ 2 ^ ((dS + 1) * y.length) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hle2 : 2 ^ (dS * y.length) ≤ 2 ^ ((dS + 1) * y.length) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hSy : S (y, 2 ^ y.length) ≤ cS * 4 ^ dS * 2 ^ ((dS + 1) * y.length) :=
      calc S (y, 2 ^ y.length)
          ≤ cS * (4 * 2 ^ y.length) ^ dS :=
            (hSle _).trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hlen dS))
        _ = cS * 4 ^ dS * 2 ^ (dS * y.length) := by
            rw [mul_pow, ← pow_mul, mul_comm y.length dS, mul_assoc]
        _ ≤ cS * 4 ^ dS * 2 ^ ((dS + 1) * y.length) := Nat.mul_le_mul_left _ hle2
    have hcoef : cS * 4 ^ dS + 4 ≤ (cS + 1) * (4 ^ dS + 4) := by
      rw [add_mul, mul_add, one_mul, ← add_assoc]
      exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) 4
    have hinner : y.length + (y.length + 2 ^ y.length) + S (y, 2 ^ y.length) + 1 ≤
        (cS + 1) * (4 ^ dS + 4) * 2 ^ ((dS + 1) * y.length) := by nlinarith
    have hmul := Nat.mul_le_mul_left c1 hinner
    linarith [show c1 * ((cS + 1) * (4 ^ dS + 4) * 2 ^ ((dS + 1) * y.length)) =
      c1 * (cS + 1) * (4 ^ dS + 4) * 2 ^ ((dS + 1) * y.length) by ring]
  have hdec : {y : List Bool | sel (findIdx (y, 2 ^ y.length)) = true} ∈
      DSPACE encBits fun n => 2 ^ ((dS + 1) * n) :=
    mem_DSPACE_iff.mpr ⟨c1 * (cS + 1) * (4 ^ dS + 4), 0, t1,
      decidableInTimeAndSpace_iff.mpr ⟨_, hc1.mono (fun _ => le_rfl) fun y => by
        simpa only [encBits_apply, Nat.add_zero] using hbound y, fun _ => Iff.rfl⟩⟩
  have heq : {y : List Bool | sel (index y) = true} =
      {y : List Bool | sel (findIdx (y, 2 ^ y.length)) = true} := by
    ext y; simp only [Set.mem_ofPred_eq, findIdx, findIdx_two_pow_eq]
  rw [heq]
  exact DSPACE_two_pow_subset_EXPSPACE (h := fun n => (dS + 1) * n) (by fun_prop) hdec

/-- **The selected words form a problem in `EXPSPACE`.** -/
theorem selected_mem_EXPSPACE : selected d ∈ EXPSPACE encBits :=
  setOf_index_mem_EXPSPACE_of_computableInPolySpace (computableInPolySpace_selects d)

theorem isDecidable_selected : IsDecidable (selected d) encBits :=
  isDecidable_of_mem_EXPSPACE (selected_mem_EXPSPACE d)

/-- **The `PSPACE` core of a decidable problem is decidable.** -/
theorem isDecidable_core {A : Set (List Bool)} (hA : IsDecidable A encBits) :
    IsDecidable (core d A) encBits :=
  hA.inter (isDecidable_selected d)

theorem core_subset (A : Set (List Bool)) : core d A ⊆ A := Set.inter_subset_left

end Stages

/-! #### Correctness of the delayed diagonalization -/

section Correctness

variable {d : Desc} {A : Set (List Bool)}

private theorem table_eq (n : ℕ) : table d n = (List.range n).map (selects d) :=
  courseOfValues_eq (stageBit d) n

private theorem length_table (n : ℕ) : (table d n).length = n :=
  length_courseOfValues (stageBit d) n

private theorem coreCount_table (n : ℕ) : coreCount d (table d n) =
    ((List.range n).filter fun m => selects d m && decAt d n m true).length := by
  rw [coreCount, length_table, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [table_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hm)]
  rfl

private theorem selects_eq_true_iff {n : ℕ} : selects d n = true ↔
    ∀ e < coreCount d (table d n),
      refuted d e n = true ∨ memReq e n (word n) = false := by
  simp only [selects, stageBit, length_table, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, Bool.not_eq_false, Bool.or_eq_true]

private theorem decAt_sound (hs : ∀ w t b, runBool d w t = some b → b = indicator A w) {n m : ℕ}
    {b : Bool} (h : decAt d n m b = true) : b = indicator A (word m) :=
  hs _ _ _ (decide_eq_true_iff.mp h)

private theorem decAt_complete
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (m : ℕ) :
    ∃ T, ∀ n ≥ T, decAt d n m (indicator A (word m)) = true :=
  let ⟨T, hT⟩ := hc (word m)
  ⟨T, fun n hn => decide_eq_true_iff.mpr (hT n hn)⟩

private theorem not_subset_of_refuted (hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    {e n : ℕ} (h : refuted d e n = true) : ¬ requirement e ⊆ A := by
  intro hsub
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  obtain ⟨hm₁, hm₂⟩ := Bool.and_eq_true_iff.mp hm
  exact indicator_eq_false_iff.mp (decAt_sound hs hm₂).symm (hsub (memReq_iff.mp hm₁).2)

private theorem exists_refuted (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {e : ℕ} (h : ¬ requirement e ⊆ A) : ∃ N, ∀ n ≥ N, refuted d e n = true := by
  obtain ⟨w, hwB, hwA⟩ := Set.not_subset.mp h
  obtain ⟨T, hT⟩ := decAt_complete hc (index w)
  refine ⟨T + index w + 1 + spaceBudget e w.length, fun n hn => List.any_eq_true.mpr
    ⟨index w, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [Bool.and_eq_true, word_index, memReq_iff]
  refine ⟨⟨by omega, hwB⟩, ?_⟩
  simpa only [word_index, indicator_eq_false_iff.mpr hwA] using hT n (by omega)

private theorem coreCount_le (hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    {S : Finset ℕ} (hS : ∀ m, word m ∈ core d A → m ∈ S) (n : ℕ) :
    coreCount d (table d n) ≤ S.card :=
  (coreCount_table n).symm ▸ (List.nodup_range.filter _).length_le_card_of_subset fun m hm => by
    obtain ⟨-, h1, h2⟩ := by simpa only [List.mem_filter, Bool.and_eq_true] using hm
    exact hS m ⟨indicator_eq_true_iff.mp (decAt_sound hs h2).symm, by simpa [selected] using h1⟩

private theorem exists_card_le_coreCount
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (F : Finset ℕ)
    (hF : ∀ m ∈ F, word m ∈ core d A) :
    ∃ N, ∀ n ≥ N, F.card ≤ coreCount d (table d n) := by
  choose T hT using decAt_complete hc
  refine ⟨F.sup fun m => T m + m + 1, fun n hn => (coreCount_table n).symm ▸
    Finset.card_le_length_of_subset fun m hm => ?_⟩
  have hle := (Finset.le_sup (f := fun m => T m + m + 1) hm).trans hn
  obtain ⟨hA, hY⟩ := hF m hm
  rw [List.mem_filter, Bool.and_eq_true, List.mem_range]
  exact ⟨by omega, by simpa [selected] using hY,
    indicator_eq_true_iff.mpr hA ▸ hT m n (by omega)⟩

/-- **The core is a complexity core of `A` for `PSPACE`.** -/
theorem isComplexityCore_core (hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore (PSPACE encBits) A (core d A) := by
  rw [isComplexityCore_iff]
  rintro B hB (hBA | hBA)
  swap
  · exact Set.finite_empty.subset fun w ⟨hwB, hwA, _⟩ => hBA hwB hwA
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨e, -, rfl⟩ := exists_requirement_eq hB 0
  have hcore : {m | word m ∈ core d A}.Infinite := fun hfin' =>
    (hinf.mono Set.inter_subset_right) ((hfin'.image word).subset fun w hw =>
      ⟨index w, by simpa using hw, word_index w⟩)
  obtain ⟨F, hFsub, hFcard⟩ := hcore.exists_subset_card_eq (e + 1)
  obtain ⟨N, hN⟩ := exists_card_le_coreCount hc F fun m hm => hFsub hm
  have hbud : PolynomiallyBounded (spaceBudget e) := by unfold spaceBudget; fun_prop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hbud.eventually_lt_two_pow
  refine hinf (((List.finite_length_lt Bool L).union
    ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwB, hwA, hwY⟩ => ?_)
  by_contra hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_lt, not_exists,
    not_and] at hw
  have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
  have he : e < coreCount d (table d (index w)) := by
    have := hN (index w) hNi; omega
  rcases (selects_eq_true_iff.mp hwY) e he with href | hmem
  · exact not_subset_of_refuted hs href hBA
  · have hlt := hL w.length hw.1
    have hidx' := word_index w ▸ two_pow_length_word_le (index w)
    rw [word_index, Bool.eq_false_iff, Ne, memReq_iff] at hmem
    exact hmem ⟨by omega, hwB⟩

/-- **The `PSPACE` core is infinite when `A ∉ PSPACE`.** -/
theorem infinite_core (hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ PSPACE encBits) : (core d A).Infinite := by
  classical
  intro hfin
  set S := (hfin.preimage word_injective.injOn).toFinset
  have hS : ∀ m, word m ∈ core d A → m ∈ S := fun m hm => by simpa [S] using hm
  choose! R hR using fun e (h : ¬ requirement e ⊆ A) => exists_refuted hc h
  let N := (Finset.range S.card).sup R
  let U := ((Finset.range S.card).filter fun e => requirement e ⊆ A).sup requirement
  have hUPS : U ∈ PSPACE encBits :=
    Finset.sup_mem (PSPACE encBits) (P_subset_PSPACE empty_mem_P)
      (fun _ hx _ hy => union_mem_PSPACE hx hy) _ _ fun e _ => requirement_mem_PSPACE e
  have hUA : U ⊆ A := Finset.sup_le fun e he => (Finset.mem_filter.mp he).2
  have hfin' : (A \ U).Finite :=
    (hfin.union ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwA, hwU⟩ => by
      by_contra hw
      simp only [core, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, not_or,
        not_and, not_exists] at hw
      have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
      obtain ⟨e, he, hnref, hmem⟩ : ∃ e < coreCount d (table d (index w)),
          ¬ refuted d e (index w) = true ∧ memReq e (index w) w = true := by
        simpa [selected, selects_eq_true_iff, word_index] using hw.1 hwA
      have heS : e < S.card := he.trans_le (coreCount_le hs hS _)
      by_cases hsub : requirement e ⊆ A
      · exact hwU (Finset.le_sup (f := requirement)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heS, hsub⟩) (memReq_iff.mp hmem).2)
      · exact hnref (hR e hsub (index w)
          ((Finset.le_sup (f := R) (Finset.mem_range.mpr heS)).trans hNi))
  exact hA (Set.union_sdiff_cancel hUA ▸ union_mem_PSPACE hUPS (P_subset_PSPACE hfin'.mem_P))

end Correctness

end RecursiveSpaceCore

/-! ### Top-level `PSPACE` complexity-core theorems and instantiations -/

/-- **Decidable problems outside `PSPACE` have infinite decidable proper polynomial-space
complexity cores.** -/
theorem exists_infinite_isDecidable_isPolySpaceCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hA : A ∉ PSPACE encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolySpaceCore encBits A X := by
  obtain ⟨d, hs, hc⟩ := (isDecidable_iff_isComputable_indicator.mp hdec).exists_runBool
  exact ⟨RecursiveSpaceCore.core d A, RecursiveSpaceCore.core_subset d A,
    RecursiveSpaceCore.infinite_core hs hc hA, RecursiveSpaceCore.isDecidable_core d hdec,
    (RecursiveSpaceCore.isComplexityCore_core hs hc).isPolySpaceCore⟩

/-- **A decidable problem is outside `PSPACE` exactly when it has an infinite decidable
polynomial-space complexity core inside it.** -/
theorem notMem_PSPACE_iff_exists_infinite_isDecidable_isPolySpaceCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) :
    A ∉ PSPACE encBits ↔
      ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolySpaceCore encBits A X :=
  ⟨exists_infinite_isDecidable_isPolySpaceCore hdec,
    fun ⟨_, _, hX, _, h⟩ hA => hX (h.finite_of_mem_PSPACE hA)⟩

/-- **Unconditional existence of a decidable problem in `EXPSPACE \ PSPACE` with an infinite
decidable proper `PSPACE`-complexity core**, from the space hierarchy separation
`PSPACE ⊊ EXPSPACE`. -/
theorem exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore :
    ∃ A ∈ EXPSPACE encBits, ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧
      IsPolySpaceCore encBits A X := by
  obtain ⟨A, hA, hnotPS⟩ := Set.exists_of_ssubset PSPACE_ssubset_EXPSPACE
  obtain ⟨X, hXA, hinf, hdec, hcore⟩ :=
    exists_infinite_isDecidable_isPolySpaceCore (isDecidable_of_mem_EXPSPACE hA) hnotPS
  exact ⟨A, hA, X, hXA, hinf, hdec, hcore⟩

/-- **Problems hard for `EXPSPACE` have infinite proper polynomial-space complexity cores**, since
`PSPACE ⊊ EXPSPACE` and `PSPACE` is closed under polynomial-time reductions. -/
theorem PolyTimeHard.exists_infinite_isPolySpaceCore_EXPSPACE {β : Type} {enc : β ↪ List Bool}
    {A : Set β} (h : PolyTimeHard @EXPSPACE enc A) :
    ∃ X ⊆ A, X.Infinite ∧ IsPolySpaceCore enc A X :=
  notMem_PSPACE_iff_exists_infinite_isPolySpaceCore.mp fun hA =>
    let ⟨_, hB, hBPS⟩ := Set.exists_of_ssubset PSPACE_ssubset_EXPSPACE
    hBPS ((h encBits _ hB).mem_PSPACE hA)

/-- **Under `P ≠ PSPACE`, every `PSPACE`-hard problem has an infinite proper polynomial-time
complexity core.** -/
theorem PSPACEHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE {β : Type} {enc : β ↪ List Bool}
    {A : Set β} (h : PSPACEHard enc A) (hne : P encBits ≠ PSPACE encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsPolyTimeCore enc A X :=
  notMem_P_iff_exists_infinite_isPolyTimeCore.mp fun hA =>
    hne (P_subset_PSPACE.antisymm fun B hB => (h encBits B hB).mem_P hA)

/-- **Under `P ≠ PSPACE`, `TQBF` has an infinite proper polynomial-time complexity core.** -/
theorem TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE (hne : P encBits ≠ PSPACE encBits) :
    ∃ X ⊆ TQBF, X.Infinite ∧ IsPolyTimeCore encQBF TQBF X :=
  TQBF_pspaceHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne

end Cslib.Complexity
