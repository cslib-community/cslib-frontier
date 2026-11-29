/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Translation of Bounded-Error Probabilistic Time Collapses

Proves native translational padding for bounded-error probabilistic time (`BPTIME`): if
`BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`
for every polynomial-time binary-computable padding function `G : ℕ → ℕ` with `n < G n`, whenever
`f₁` is monotone and `n ≤ f₁ n`, `n ≤ f₂ n`.

A word `x` of length `m` is padded to length `G m` by prefixing `G m - m - 1` copies of `true`
followed by a single `false` delimiter. A deterministic linear-time transducer strips this prefix
and checks `G |x| ≤ |y|`, losing only constant time factors when composed with a multi-tape
probabilistic Turing machine.

## Main results

* `Cslib.Complexity.BPTIME_comp_subset_of_subset`: a bounded-error probabilistic time
  inclusion transfers along any polynomial-time binary-computable padding function `G` with
  `n < G n`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing Turing.MultiTapeTM
open scoped ENNReal

private def bpPad (L : ℕ) (x : List Bool) : List Bool :=
  List.replicate (L - x.length - 1) true ++ false :: x

private def bpUnpad (y : List Bool) : List Bool :=
  (y.dropWhile (· = true)).tail

private theorem bpUnpad_bpPad (L : ℕ) (x : List Bool) : bpUnpad (bpPad L x) = x := by
  suffices ∀ k, bpUnpad (List.replicate k true ++ false :: x) = x from this _
  intro k
  induction k with
  | zero => rfl
  | succ k _ => simp [bpUnpad, List.replicate_succ]

private theorem length_bpPad {L : ℕ} {x : List Bool} (h : x.length < L) :
    (bpPad L x).length = L := by
  simp only [bpPad, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem length_bpUnpad_le (y : List Bool) : (bpUnpad y).length ≤ y.length := by
  simp only [bpUnpad, List.length_tail]
  have := (List.dropWhile_suffix (· = true) (l := y)).length_le
  omega

private def bpUnpadT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (!b, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem run_bpUnpadT_true (y : List Bool) : bpUnpadT.run true y = y := by
  induction y with
  | nil => rfl
  | cons b y ih => exact congrArg (b :: ·) ih

private theorem run_bpUnpadT (y : List Bool) : bpUnpadT.run false y = bpUnpad y := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    cases b
    · exact run_bpUnpadT_true y
    · simpa [bpUnpad, bpUnpadT, Transducer.run_cons] using ih

private theorem computableInO_bpUnpad :
    ComputableInO bpUnpad encBits encBits (fun y => y.length) fun y => y.length := by
  refine ComputableInO.of_bounds
    (bpUnpadT.computableInTimeAndSpace fun y => (run_bpUnpadT y).symm) 12
    (fun y => by simp only [encBits_apply]; omega) (fun _ => Nat.zero_le _) fun y => ?_
  have := length_bpUnpad_le y
  simp only [encBits_apply]
  omega

private theorem computableInO_bpPad {G : ℕ → ℕ} (hG : ComputableInPolyTime G encNat encNat)
    (hlt : ∀ n, n < G n) :
    ComputableInO (fun x => bpPad (G x.length) x) encBits encBits (fun x => G x.length)
      fun x => G x.length := by
  have hgap : ComputableInPolyTime (fun n => G n - n - 1) encNat encNat :=
    .binary_sub' (.binary_sub' hG .id') (.const 1)
  have hu := ComputableInO.natToUnary.comp (hgap.nat_inO.comp ComputableInO.lengthNat)
  have hcons : ComputableInO (fun x : List Bool => false :: x) encBits encBits
      (fun x => x.length + x.length) fun x => x.length + x.length :=
    (ComputableInO.const (encMid := encBits) [false]).append
      (ComputableInO.of_eq (f := fun x : List Bool => x) (encMid := encBits) fun _ => rfl)
      fun _ => rfl
  have h := hu.append hcons (g := fun x => bpPad (G x.length) x) (encOut := encBits) fun _ => rfl
  refine h.mono 4 (fun x => ?_) fun x => ?_
  all_goals
    have := hlt x.length
    simp only [Function.comp_apply]
    omega

private theorem eval_runClosedConfigFrom_ofDeterministic {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (fuel : ℕ) (input : List Bool) :
    ProbComp.eval ((MultiTapePTM.ofDeterministic (Oracle := Empty) tm).runClosedConfigFrom
      fuel ((MultiTapePTM.ofDeterministic (Oracle := Empty) tm).initialConfig input)) =
      PMF.pure { (MultiTapePTM.ofDeterministic (Oracle := Empty) tm).initialConfig input with
        tapes := tm.runFrom (tm.initCfg input) fuel } := by
  have h := MultiTapePTM.run_interpret_runConfigFrom_ofDeterministic (Oracle := Empty)
    tm (ProbComp.uniform Bool) Empty.elim
    (fun q (s : Unit) => (fun a => (a, s)) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool)
    (fun s => by
      rw [OracleComp.run_interpret_stateless]
      exact congrArg (PMF.map (fun bit => (bit, s))) (ProbComp.eval_uniform Bool))
    fuel ((MultiTapePTM.ofDeterministic (Oracle := Empty) tm).initialConfig input) ()
  rw [OracleComp.run_interpret_stateless] at h
  have hfst := congrArg (PMF.map Prod.fst) h
  rw [PMF.monad_map_eq_map, PMF.map_comp, PMF.pure_map] at hfst
  change PMF.map id _ = _ at hfst
  rw [PMF.map_id, ← OracleComp.evalWith_eq_interpret] at hfst
  exact hfst

private theorem preimage_mem_BPTIME {f : List Bool → List Bool} {T S t₁ t₂ : ℕ → ℕ}
    {A : Set (List Bool)} (hA : A ∈ BPTIME encBits t₁)
    (hf : ComputableInO f encBits encBits (fun x => T x.length) (fun x => S x.length))
    {C : ℕ} (hbound : ∀ x : List Bool, T x.length + t₁ (f x).length ≤ C * t₂ x.length + C) :
    f ⁻¹' A ∈ BPTIME encBits t₂ := by
  obtain ⟨c₁, c₂, k₂, State₂, hfin₂, m₂, hm₂⟩ := hA
  obtain ⟨c_f, k₁, State₁, hfin₁, tm₁, htm₁⟩ := hf.computableInBigO
  let m₁ : MultiTapePTM k₁ Bool State₁ := MultiTapePTM.ofDeterministic tm₁
  let m := m₂.comp m₁ true
  have h1 (x : List Bool) :
      let t_f := c_f * (T x.length + 1)
      (∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t_f (m₁.initialConfig x))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (m₁.runClosed t_f x) = PMF.pure (f x) := by
    obtain ⟨hhalt, hout⟩ := (htm₁ x).runFrom_of_le le_rfl
    simp only [encBits_apply] at hhalt hout
    constructor
    · intro final hfinal
      rw [eval_runClosedConfigFrom_ofDeterministic, PMF.support_pure,
        Set.mem_singleton_iff] at hfinal
      subst hfinal
      exact hhalt
    · rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout]
  refine ⟨(2 * c_f + c₁) * C + 1, (2 * c_f + c₁) * C + 2 * c_f + c₂ + 4, _, _, inferInstance, m,
    fun x => ?_⟩
  set t_f := c_f * (T x.length + 1)
  set t_s := c₁ * t₁ (f x).length + c₂
  have h1_halt :
      ∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t_f (m₁.initialConfig x))).support,
        final.tapes.state = none := (h1 x).1
  have h1_out : ProbComp.eval (m₁.runClosed t_f x) = PMF.pure (f x) := (h1 x).2
  have h2_halt : ∀ word ∈ (ProbComp.eval (m₁.runClosed t_f x)).support,
      ∀ final ∈ (ProbComp.eval (m₂.runClosedConfigFrom t_s (m₂.initialConfig word))).support,
        final.tapes.state = none := by
    intro word hword
    rw [h1_out, PMF.support_pure, Set.mem_singleton_iff] at hword
    subst hword
    exact (hm₂ (f x)).1
  have hcomb_halt := MultiTapePTM.comp_halted m₁ m₂ true x t_f t_s h1_halt h2_halt
  have hcomb_eval := MultiTapePTM.eval_comp m₁ m₂ true x t_f t_s h1_halt h2_halt
  rw [h1_out, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind] at hcomb_eval
  have htime_le : t_f + (t_f + 4 + t_s) ≤
      ((2 * c_f + c₁) * C + 1) * t₂ x.length + ((2 * c_f + c₁) * C + 2 * c_f + c₂ + 4) := by
    have hb := hbound x
    have hmul : (2 * c_f + c₁) * (T x.length + t₁ (f x).length) ≤
        (2 * c_f + c₁) * (C * t₂ x.length + C) := Nat.mul_le_mul_left _ hb
    have hexp : t_f + (t_f + 4 + t_s) = 2 * c_f * T x.length + c₁ * t₁ (f x).length +
        2 * c_f + c₂ + 4 := by
      dsimp only [t_f, t_s]; ring
    have hexp2 : (2 * c_f + c₁) * (C * t₂ x.length + C) =
        (2 * c_f + c₁) * C * t₂ x.length + (2 * c_f + c₁) * C := by ring
    have hsub : 2 * c_f * T x.length + c₁ * t₁ (f x).length ≤
        (2 * c_f + c₁) * (T x.length + t₁ (f x).length) := by nlinarith
    nlinarith
  simp only [encBits_apply]
  rw [m.eval_runClosedConfigFrom_eq_of_halted _ htime_le hcomb_halt,
    m.eval_runClosed_eq_of_halted _ htime_le hcomb_halt, hcomb_eval]
  refine ⟨hcomb_halt, ?_⟩
  have hind : MultiTapeTM.indicator (f ⁻¹' A) x = MultiTapeTM.indicator A (f x) := rfl
  rw [hind]
  exact (hm₂ (f x)).2

/-- **Translational padding for `BPTIME`**: if `BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then the
collapse transfers along every polynomial-time binary-computable padding function `G` with
`n < G n`: `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`. -/
theorem BPTIME_comp_subset_of_subset {G f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁)
    (hf₁n : ∀ n, n ≤ f₁ n) (hf₂n : ∀ n, n ≤ f₂ n)
    (hG : ComputableInPolyTime G encNat encNat) (hlt : ∀ n, n < G n)
    (h : BPTIME encBits f₁ ⊆ BPTIME encBits f₂) :
    BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G) := by
  intro A hA
  by_cases huniv : A = Set.univ
  · subst huniv
    obtain ⟨c_t, k_t, Q_t, hfin_t, tm_t, htm_t⟩ :=
      (ComputableInO.const (encIn := encBits) (encMid := encBits) [true]).computableInBigO
    let tmTrue : MultiTapePTM k_t Bool Q_t := MultiTapePTM.ofDeterministic (Oracle := Empty) tm_t
    refine ⟨c_t, c_t, k_t, Q_t, hfin_t, tmTrue, fun x => ?_⟩
    have hle_t : c_t * ((encBits x).length + 1) ≤ c_t * (f₂ ∘ G) (encBits x).length + c_t := by
      have h1 : x.length ≤ f₂ (G x.length) := (hlt x.length).le.trans (hf₂n (G x.length))
      simp only [encBits_apply, Function.comp_apply]
      nlinarith
    obtain ⟨hhalt, hout_det⟩ := (htm_t x).runFrom_of_le hle_t
    refine ⟨fun final hfinal => ?_, ?_⟩
    · rw [eval_runClosedConfigFrom_ofDeterministic, PMF.support_pure,
        Set.mem_singleton_iff] at hfinal
      subst hfinal
      exact hhalt
    · simp only [MultiTapeTM.indicator, Set.mem_univ, ↓reduceIte]
      rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout_det]
      change 2 / 3 ≤ PMF.pure [true] [true]
      rw [PMF.pure_apply_self]
      exact ENNReal.div_le_of_le_mul (by norm_num)
  · have hex_not : ∃ x₀ : List Bool, x₀ ∉ A := by
      by_contra hall
      push Not at hall
      exact huniv (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨x₀, hx₀⟩ := hex_not
    classical
    let guard (y : List Bool) : Bool := decide (G (bpUnpad y).length ≤ y.length)
    let prep (y : List Bool) : List Bool := if guard y then bpUnpad y else x₀
    have hguard : ComputableInO guard encBits encBool (fun y => y.length) fun y => y.length := by
      have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (G p.1 ≤ p.2))
          (encPair encNat encNat) encBool :=
        ComputableInPolyTime.binary_le.comp
          ((hG.comp (.fst encNat encNat)).prod (.snd encNat encNat))
      have hlens := (ComputableInO.lengthNat.comp computableInO_bpUnpad).prod
        ComputableInO.lengthNat
      refine (hle.natPair_inO.comp hlens).mono 5 (fun y => ?_) fun y => ?_
      all_goals
        have := length_bpUnpad_le y
        simp only [Function.comp_apply]
        omega
    have hprep : ComputableInO prep encBits encBits (fun y => y.length + x₀.length)
        (fun y => y.length + x₀.length) := by
      have hite := hguard.ite computableInO_bpUnpad (ComputableInO.const (encMid := encBits) x₀)
      refine hite.mono 4 (fun y => ?_) fun y => ?_
      all_goals
        simp only [encBits_apply]
        split_ifs <;> omega
    let B : Set (List Bool) := prep ⁻¹' A
    have hB_mem : B ∈ BPTIME encBits f₁ := by
      refine preimage_mem_BPTIME (f := prep) (T := fun n => n + x₀.length)
        (S := fun n => n + x₀.length) (t₁ := f₁ ∘ G) (t₂ := f₁)
        (C := 2 + x₀.length + f₁ (G x₀.length)) hA hprep fun y => ?_
      simp only [Function.comp_apply, prep]
      have hy := hf₁n y.length
      split_ifs with hg
      · have hmono := hf₁ (of_decide_eq_true hg)
        nlinarith
      · nlinarith
    have hB_f₂ : B ∈ BPTIME encBits f₂ := h hB_mem
    have hpre : A = (fun x => bpPad (G x.length) x) ⁻¹' B := by
      ext x
      simp only [Set.mem_preimage, B, prep, guard, bpUnpad_bpPad, length_bpPad (hlt x.length),
        le_refl, decide_true, ↓reduceIte]
    rw [hpre]
    exact preimage_mem_BPTIME (f := fun x => bpPad (G x.length) x)
      (T := fun n => G n) (S := fun n => G n) (t₁ := f₂) (t₂ := f₂ ∘ G) (C := 2) hB_f₂
      (computableInO_bpPad hG hlt) fun x => by
        have h1 := hf₂n (G x.length)
        simp only [Function.comp_apply, length_bpPad (hlt x.length)]
        omega

end Cslib.Complexity
