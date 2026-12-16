/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Parameters
public import CslibFrontier.GameTheory.Network.IMM.Ville
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation on the prefix chosen by IMM

We control exceptional prefixes on the original tape before evaluating the stopping
rule. In particular no conditional distribution of a reused prefix is taken to be
a fresh product distribution. The proof of the approximation part of
[TangShiXiao2015], Theorem 4, p. 1545 uses the finite greedy factor to keep the
multiplicative confidence adjustment of Algorithm 3 for every positive ℓ.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Finset Real MeasureTheory Cslib.Algorithms.Lean.Submodular

variable {V : Type*} [DecidableEq V] {N k : ℕ} {xs : List V}

/-- Hit probability of a single RR draw, i.e. influence divided by the graph order. -/
@[expose] noncomputable def hit (μ : PMF (Finset V)) (S : Finset V) : ℝ :=
  (μ.toOuterMeasure {R | (S ∩ R).Nonempty}).toReal

variable [Fintype V]

private theorem card_select (hxs : xs.toFinset = univ) (hkn : k ≤ Fintype.card V)
    (ω : Fin N → Finset V) : (select xs k ω).card = k :=
  (submodularGreedy_rrCoverage_spec ω hxs hkn).1

theorem card_seeds (P : Schedule) (hxs : xs.toFinset = univ) (hkn : k ≤ Fintype.card V)
    (ω : Fin N → Finset V) : (P.seeds xs k ω).card = k :=
  card_select hxs hkn _

theorem probe_pos (P : Schedule) {i : ℕ} (hi : 0 < i) : 0 < P.probe i := by
  rw [Schedule.probe, ite_eq_right hi.ne']
  exact Nat.succ_pos _

private theorem probe_hits {P : Schedule} {ω : Fin N → Finset V} {q : ℝ}
    (hd : 0 < P.d) (hq : 1 / (Fintype.card V : ℝ) ≤ q)
    (h : q < P.lower xs k ω) (ht : P.probe (P.stop xs k ω) ≤ N) :
    let i := P.stop xs k ω
    let t := P.probe i
    let samples := Fin.take t ht ω
    let u := max q (1 / (2 : ℝ) ^ rounds (Fintype.card V))
    0 < rounds (Fintype.card V) ∧
      (1 + P.d) * max (t * u) P.pilot ≤ rrCoverage samples (select xs k samples) := by
  intro i t samples u
  have pass : (0 < i ∧ 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i) ∧
      q < P.estimate xs k ω i := by
    simp only [Schedule.lower] at h
    split at h
    · exact ⟨by assumption, h⟩
    · exact (h.not_ge hq).elim
  obtain ⟨⟨hi, hp⟩, hq'⟩ := pass
  have hj := P.stop_le xs k ω
  have ht0 : 0 < t := probe_pos P hi
  have hb : P.pilot ≤ t * (1 / (2 : ℝ) ^ i) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    simp only [t, Schedule.probe, ite_eq_right hi.ne', Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hu : u ≤ P.estimate xs k ω i :=
    max_le hq'.le ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)).trans hp)
  have hm := max_le (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg t))
    (hb.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t)))
  refine ⟨hi.trans_le hj, (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_⟩
  rw [← mul_assoc, Schedule.estimate, dite_eq_left ht]
  exact mul_div_cancel₀ _ (by positivity : (1 + P.d) * (t : ℝ) ≠ 0)

variable [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {μ : PMF (Finset V)}

omit [DecidableEq V] [MeasurableSingletonClass (Finset V)] in
private theorem any_competitor {E : Finset V → Set (Fin N → Finset V)}
    {a : ℝ} (hkn : k ≤ Fintype.card V)
    (h : ∀ S, S.card = k →
      (Measure.pi (fun _ : Fin N => μ.toMeasure)).real (E S) ≤
        exp (-(log (4 * (Fintype.card V).choose k) + a))) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ S, S.card = k ∧ ω ∈ E S} ≤ exp (-a) / 4 := by
  classical
  let F := (univ : Finset V).powersetCard k
  have mem (S : Finset V) : S ∈ F ↔ S.card = k := by simp [F]
  have hF : F.card = (Fintype.card V).choose k := by simp [F]
  have hc : 0 < (Fintype.card V).choose k := Nat.choose_pos hkn
  refine (measureReal_mono (μ := Measure.pi (fun _ : Fin N => μ.toMeasure))
    (s₂ := ⋃ S ∈ F, E S) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum fun S hS => h S ((mem S).mp hS)).trans ?_))
  · rintro ω ⟨S, hS, hω⟩
    exact Set.mem_iUnion₂.mpr ⟨S, (mem S).mpr hS, hω⟩
  · rw [sum_const, nsmul_eq_mul, hF, neg_add, exp_add, exp_neg, exp_log (by positivity)]
    exact le_of_eq (by field_simp)

-- A bound on the *first* passing test, without conditioning on earlier failures.
private theorem measure_overestimate {P : Schedule} {a q : ℝ}
    (hxs : xs.toFinset = univ) (hn : 2 ≤ Fintype.card V) (hk : 0 < k)
    (hkn : k < Fintype.card V) (ha : 0 ≤ a)
    (hq : 1 / (Fintype.card V : ℝ) ≤ q) (hq' : q ≤ 1)
    (hp : ∀ S : Finset V, S.card = k → hit μ S ≤ q)
    (hd : 0 < P.d) (hd' : P.d ≤ 3) (hb : 0 ≤ P.pilot)
    (hprobe : P.pilot = probeScale
      (log (((Fintype.card V).choose k : ℝ) * logb 2 (Fintype.card V)) + a) P.d)
    (hN : P.horizon (Fintype.card V) ≤ N) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | q < P.lower xs k ω} ≤ exp (-a) / 4 := by
  let n := Fintype.card V
  let h := logb 2 n
  let L : ℝ := n.choose k
  let u := max q (1 / (2 : ℝ) ^ rounds n)
  have hu : 0 < u := lt_max_of_lt_right (by positivity)
  have hu' : u ≤ 1 := max_le hq' (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) |>.trans (by norm_num))
  let E := fun (S : Finset V) => {ω : Fin N → Finset V | ∃ (t : ℕ) (ht : t ≤ N),
    log (4 * L) + a ≤ log (1 + P.d) * rrCoverage (Fin.take t ht ω) S -
      t * log (1 + u * (exp (log (1 + P.d)) - 1))}
  have hexp : exp (log (1 + P.d)) - 1 = P.d := by rw [exp_log (by positivity), add_sub_cancel_left]
  have hE := any_competitor (μ := μ) (E := E) (a := a) hkn.le fun S hS =>
    measure_rrCoverage_ville μ S hu.le hu' (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((hp S hS).trans (le_max_left _ _))) (hexp.ge.trans' hd.le))
  refine le_trans (measureReal_mono ?_) hE
  intro ω hω
  have ht := ((P.probe_mono hb (P.stop_le xs k ω)).trans (le_max_left _ _)).trans hN
  obtain ⟨hj, hc⟩ := probe_hits hd hq hω ht
  obtain ⟨hh, h8, h3, h4⟩ := probe_lower hn hk hkn (h := h) rfl hj
  have h8' : log 8 ≤ log (L * h) + a := h8.trans (le_add_of_nonneg_right ha)
  rw [hprobe] at hc
  refine ⟨_, card_select hxs hkn.le (Fin.take _ ht ω), _, ht, ?_⟩
  rw [hexp]
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hh
  rw [show log (4 * L) + a = log (L * h) + a + log (4 / h) by
    rw [log_mul (by norm_num) hL.ne', log_mul hL.ne' hh0.ne', log_div (by norm_num) hh0.ne']
    ring]
  exact probe_exponent hh hu hu' hd hd' ((log_pos (by norm_num)).trans_le h8')
    (fun H => ⟨(h3 H).trans (le_max_right _ _), h8'⟩)
    (fun H => ⟨(h4 H).trans (le_max_right _ _), h8'⟩) (Nat.cast_nonneg _) hc

-- A fixed optimum and every suboptimal candidate are compared at all eligible times.
private theorem measure_bad_prefix {a ε q A B : ℝ} {O : Finset V}
    (hxs : xs.toFinset = univ) (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    (hO : O.card = k) (hp : hit μ O = q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : 0 < ε) (hr : ε < 1 - exp (-1))
    (hA : A = log 2 + a) (hB : B = log (2 * (Fintype.card V).choose k) + a)
    (hA0 : 0 < A) (hAB : A ≤ B)
    (hL : (k : ℝ) * log (1 / (1 - exp (-1) - ε)) ≤ B) :
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | ∃ (t : ℕ) (ht : t ≤ N), finalScale A B ε ≤ t * q ∧
        hit μ (select xs k (Fin.take t ht ω)) < (1 - exp (-1) - ε) * q} ≤
      exp (-a) / 2 + exp (-a) / 4 := by
  obtain ⟨η, he₁, he₂, hlo, hy, hhi⟩ := final_exponents hk hA0 hAB he hr hL
  let r := 1 - exp (-1) - ε
  let g := 1 - (1 - 1 / (k : ℝ)) ^ k
  let Y := g * (1 - η)
  have hr0 : 0 < r := sub_pos.mpr hr
  have hY : 0 < Y := hr0.trans hy
  have hg : 0 ≤ g := (pos_of_mul_pos_left hY (sub_nonneg.mpr he₂.le)).le
  have hrq : r * q ≤ 1 := (mul_le_of_le_one_left hq (show r ≤ 1 by
    dsimp only [r]; linarith [exp_pos (-1)])).trans hq'
  let E := fun (S : Finset V) => {ω : Fin N → Finset V | hit μ S < r * q ∧
    ∃ (t : ℕ) (ht : t ≤ N), finalScale A B ε ≤ t * q ∧
      Y * (t * q) ≤ rrCoverage (Fin.take t ht ω) S}
  have hu := any_competitor (E := E) (a := a) (μ := μ) hkn
  have hL' : 0 < ((Fintype.card V).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hlog : log (4 * (Fintype.card V).choose k) + a = B + log 2 := by
    rw [hB, log_mul (by norm_num : (4 : ℝ) ≠ 0) hL'.ne',
      log_mul (by norm_num : (2 : ℝ) ≠ 0) hL'.ne',
      show log 4 = log 2 + log 2 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
    ring
  have hU := hu (by
    intro S _
    rw [hlog]
    by_cases hS : hit μ S < r * q
    · refine le_trans (measureReal_mono ?_) (measure_high (μ := μ) (S := S) hS.le hq hr0 hrq hy)
      rintro ω ⟨_, t, ht, hT, hω⟩
      exact ⟨t, ht, hhi.trans (mul_le_mul_of_nonneg_right hT
        (by change 0 ≤ (Y-r)^2/(2*Y); positivity)), hω⟩
    · have hempty : E S = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hS h.1
      rw [hempty, measureReal_empty]
      exact (exp_pos _).le)
  have hlow := measure_low (μ := μ) (S := O) (N := N) (a := A) hp he₁.le
  rw [show exp (-A) = exp (-a) / 2 by
    rw [hA, add_comm, neg_add, exp_add, exp_neg (log 2), exp_log (by norm_num), div_eq_mul_inv]]
    at hlow
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hlow hU))
  rintro ω ⟨t, ht, hT, hbad⟩
  let samples := Fin.take t ht ω
  rcases le_total (rrCoverage samples O) ((1 - η) * (t * q)) with h | h
  · exact .inl ⟨t, ht, hlo.trans (mul_le_mul_of_nonneg_right hT (by positivity)), h⟩
  · refine .inr ⟨_, card_select hxs hkn samples, hbad, t, ht, hT, ?_⟩
    change g * (1 - η) * _ ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hg).trans
      (one_sub_pow_mul_le_greedy_rrCoverage samples hk (hxs ▸ subset_univ O) hO.le)

-- In the only nontrivial case k < r n. This pays for the extra log 2 in
-- the union bound, even if the optimum is almost the entire graph.
private theorem entropy_le {n k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hkn : k ≤ n) (h : (k : ℝ) < r * n) :
    (k : ℝ) * log (1 / r) ≤ log (2 * n.choose k) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hratio : 1 / r ≤ (n : ℝ) / k := by
    rw [div_le_div_iff₀ hr hk0, one_mul, mul_comm]
    exact h.le
  rw [← log_pow]
  exact log_le_log (by positivity) ((pow_le_pow_left₀ (by positivity) hratio _).trans
    ((Cslib.div_pow_le_choose hkn).trans (le_mul_of_one_le_left
      (Nat.cast_nonneg _) (by norm_num))))

variable [Nonempty V]

omit [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)] in
private theorem enough_samples {P : Schedule} {q : ℝ} {ω : Fin N → Finset V}
    (hb : 0 ≤ P.pilot) (hf : 0 ≤ P.target) (hN : P.horizon (Fintype.card V) ≤ N)
    (hl : P.lower xs k ω ≤ q) :
    P.target ≤ (min (P.length xs k ω) N : ℕ) * q := by
  rw [min_eq_left ((P.length_le xs k ω hb hf).trans hN)]
  have hl0 : 0 < P.lower xs k ω := lt_of_lt_of_le (by positivity) (P.lower_ge xs k ω)
  have hdiv : P.target / P.lower xs k ω ≤ P.length xs k ω := by
    refine le_trans (Nat.lt_floor_add_one _).le ?_
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact Nat.cast_le.mpr (le_max_right _ _)
  exact ((div_le_iff₀ hl0).mp hdiv).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

/-- Failure probability relative to a best size-`k` comparator. The bound applies to
the actual tape-dependent sample count including all the records used for the tests.
Only the lower bound on influence and the RR hit identity are model dependent. -/
theorem measure_failure {O : Finset V} {ε ℓ : ℝ}
    (hxs : xs.toFinset = univ) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 < ℓ)
    (hO : O.card = k) (hmax : ∀ S : Finset V, S.card = k → hit μ S ≤ hit μ O)
    (hcard : ∀ S : Finset V, S.card = k → (k : ℝ) ≤ Fintype.card V * hit μ S) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    P.horizon n ≤ N →
    (Measure.pi (fun _ : Fin N => μ.toMeasure)).real
      {ω | hit μ (P.seeds xs k ω) < (1 - exp (-1) - ε) * hit μ O} ≤
      exp (-(ℓ * log (2 * n))) := by
  intro n P hN
  let r := 1 - exp (-1) - ε
  let q := hit μ O
  let a := ℓ * log (2 * n)
  let L : ℝ := n.choose k
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hq1 : q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [exp_pos (-1)]
  have hq : 1 / (n : ℝ) ≤ q := (div_le_iff₀' hn0).mpr
    ((show (1 : ℝ) ≤ k by exact_mod_cast hk).trans (hcard O hO))
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  by_cases h : (k : ℝ) < r * n
  · have hr : 0 < r := pos_of_mul_pos_left (hk0.trans h) hn0.le
    have hlt : k < n := by
      exact_mod_cast h.trans_le (mul_le_of_le_one_left hn0.le hr1)
    have hL : 1 ≤ L := by unfold L; exact_mod_cast Nat.choose_pos hkn
    have ha : 0 ≤ a := mul_nonneg hl.le (log_nonneg (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))
    have hA := add_pos_of_pos_of_nonneg (log_pos (by norm_num : (1 : ℝ) < 2)) ha
    have hAB := add_le_add_left (log_le_log (by norm_num : (0 : ℝ) < 2)
      (le_mul_of_one_le_right (by norm_num) hL)) a
    have hB := (entropy_le hk hr hkn h).trans (le_add_of_nonneg_right ha)
    obtain ⟨hd, hd', hb, hf⟩ := schedule_nonneg hn hkn he he' hl
    have h₁ := measure_overestimate (P := P) hxs hn hk hlt ha hq hq1 hmax hd
      (hd'.trans (by norm_num)) hb rfl hN
    have h₂ := measure_bad_prefix (N := N) (μ := μ) (q := q) (a := a)
      hxs hk hkn hO rfl hq0 hq1 he (sub_pos.mp hr) rfl rfl hA hAB hB
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans (le_of_eq (by change _ = exp (-a); ring))))
    intro ω hω
    rcases lt_or_ge q (P.lower xs k ω) with hbad | hgood
    · exact .inl hbad
    · exact .inr ⟨_, min_le_right _ _, enough_samples hb hf hN hgood, hω⟩
  · have hempty : {ω : Fin N → Finset V | hit μ (P.seeds xs k ω) < r * q} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      apply h
      have hgood := (hcard _ (card_seeds P hxs hkn ω)).trans_lt
        (mul_lt_mul_of_pos_left (show hit μ (P.seeds xs k ω) < r * q from hω) hn0)
      have hr : 0 < r := pos_of_mul_pos_left
        (pos_of_mul_pos_right (hk0.trans hgood) hn0.le) hq0
      rw [mul_comm r (n : ℝ)]
      exact hgood.trans_le (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hq1) hn0.le)
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le

end Cslib.GameTheory.Network.IMM
