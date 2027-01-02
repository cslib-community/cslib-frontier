/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.CommonSubcube.Allocation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The batch sizes, the powers and the candidates (Sections 3.2 and 3.3)

Fix `n` bits, `m` gates and `k` free bits with `k ≥ log² (32 m)` and `n ≥ 10⁵ m k`
(`CommonSubcube.Parameters`), and put `L = log (32 m)`. Each gate is offered the dials
`j = 0, …, J - 1`, whose batch sizes `r j = 2 ^ j ⌈n / (16 m)⌉` double up to `n`, and whose powers
`u j = ⌈600 k √(r j / n) + 160 L⌉` grow as the square roots of the batch sizes. Both the powers
and the shares of the margin form geometric series: the total degree is at most `0.023 n`
(equation (3.3), `CommonSubcube.Parameters.total_degree`), and the exceptions of Lemma 3.3(b) have
total probability less than one (`CommonSubcube.Parameters.exceptions`).

Beyond the largest dial that it buys, all of a gate's dials are off, so at the input of
`CommonSubcube.MostProfitable.exists_input` it has few unsold heavy bits at every level. It
strikes out the heaviest, about twice as many as it has bought
. Since few bits are sold, half of all bits survive as
*candidates*, and they take small shares of every margin, singly and in total
(`CommonSubcube.exists_candidates`). As in the Lean accompanying the paper, the input is chosen
before the candidates, and heavy bits are counted instead of ranked.

This follows Sections 3.2 and 3.3 of the note on threshold circuits for parity
[AnthropicCryptoNotes2026ParityThreshold], with the same constants.

## Main definitions

* `Cslib.Circuits.Boolean.CommonSubcube.Parameters`: the numbers of bits, gates and free bits.
* `Cslib.Circuits.Boolean.CommonSubcube.SmallShares`: the candidates take small shares.

## Main results

* `Cslib.Circuits.Boolean.CommonSubcube.Parameters.total_degree`: equation (3.3).
* `Cslib.Circuits.Boolean.CommonSubcube.exists_candidates`: at some input, half of the bits take
  small shares of every gate's margin.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Sections 3.2 and 3.3, equations (3.2) and
  (3.3)][AnthropicCryptoNotes2026ParityThreshold]
-/

public section

namespace Cslib.Circuits.Boolean.CommonSubcube

open Finset Real

private theorem le_logb_two_iff {x : ℝ} {k : ℕ} (hx : 0 < x) : (k : ℝ) ≤ logb 2 x ↔ 2 ^ k ≤ x := by
  rw [le_logb_iff_rpow_le one_lt_two hx, rpow_natCast]

private theorem logb_two_le_iff {x : ℝ} {k : ℕ} (hx : 0 < x) : logb 2 x ≤ k ↔ x ≤ 2 ^ k := by
  rw [logb_le_iff_le_rpow one_lt_two hx, rpow_natCast]

/-- The numbers of bits, gates and free bits, under the hypotheses of Theorem 1.2. -/
structure Parameters where
  /-- The number of bits. -/
  n : ℕ
  /-- The number of gates. -/
  m : ℕ
  /-- The number of free bits. -/
  k : ℕ
  m_pos : 0 < m
  k_large : logb 2 (32 * m) ^ 2 ≤ k
  n_large : 10 ^ 5 * m * k ≤ n

namespace Parameters

variable (P : Parameters) {j : ℕ}

/-- `L = log (32 m)`. -/
noncomputable def L : ℝ := logb 2 (32 * P.m)

/-- The batch size of each gate's dial number `j`. -/
noncomputable def r (j : ℕ) : ℕ := 2 ^ j * ⌈(P.n / (16 * P.m) : ℝ)⌉₊

/-- The power of each gate's dial number `j`. -/
noncomputable def u (j : ℕ) : ℕ := ⌈600 * P.k * √(P.r j / P.n) + 160 * P.L⌉₊

private theorem one_le_m : (1 : ℝ) ≤ P.m := Nat.one_le_cast.2 P.m_pos

theorem five_le_L : 5 ≤ P.L := by
  rw [L]
  exact_mod_cast (le_logb_two_iff (k := 5) (x := 32 * P.m) (by linarith [P.one_le_m])).2
    (by linarith [P.one_le_m])

/-- There are fewer than `2 ^ L` gates. -/
theorem m_lt_two_rpow_L : (P.m : ℝ) < 2 ^ P.L := by
  rw [L, rpow_logb two_pos one_lt_two.ne' (by linarith [P.one_le_m])]
  linarith [P.one_le_m]

private theorem L_le_k : P.L ≤ P.k := by
  have h : P.L ^ 2 ≤ P.k := P.k_large
  nlinarith [P.five_le_L]

theorem one_le_k : (1 : ℝ) ≤ P.k := by linarith [P.five_le_L, P.L_le_k]

private theorem mk_le : (10 ^ 5 * P.m * P.k : ℝ) ≤ P.n := by exact_mod_cast P.n_large

private theorem m_le : (10 ^ 5 * P.m : ℝ) ≤ P.n := by nlinarith [P.mk_le, P.one_le_k, P.one_le_m]

theorem k_le : (10 ^ 5 * P.k : ℝ) ≤ P.n := by nlinarith [P.mk_le, P.one_le_k, P.one_le_m]

private theorem n_pos : (0 : ℝ) < P.n := by linarith [P.m_le, P.one_le_m]

/-! ### Batch sizes -/

private theorem r_succ (j : ℕ) : P.r (j + 1) = 2 * P.r j := by rw [r, r]; ring

private theorem r_eq (j : ℕ) : P.r j = 2 ^ j * P.r 0 := by simp [r]

private theorem le_r_zero : (P.n : ℝ) ≤ P.r 0 * (16 * P.m) := by
  rw [← div_le_iff₀ (by linarith [P.one_le_m]), r, pow_zero, one_mul]
  exact Nat.le_ceil _

private theorem r_zero_le : (P.m * P.r 0 : ℝ) ≤ P.n / 16 + P.m := by
  have m : (0 : ℝ) < P.m := Nat.cast_pos.2 P.m_pos
  rw [r, pow_zero, one_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le m.le).trans_eq
    (by field_simp)

private theorem r_pos (j : ℕ) : 0 < P.r j :=
  Nat.mul_pos (Nat.two_pow_pos j) (Nat.ceil_pos.2 (div_pos P.n_pos (by linarith [P.one_le_m])))

private theorem exists_lt_r : ∃ j, P.n < P.r j :=
  ⟨P.n, P.r_eq P.n ▸ Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (P.r_pos 0))⟩

open Classical in
/-- The number of dials of each gate: it has those whose batch size is at most `n`. -/
noncomputable def J : ℕ := Nat.find P.exists_lt_r

private theorem lt_r_J : P.n < P.r P.J := by classical exact Nat.find_spec P.exists_lt_r

private theorem r_le (hj : j < P.J) : (P.r j : ℝ) ≤ P.n := by
  classical exact Nat.cast_le.2 (not_lt.1 (Nat.find_min P.exists_lt_r hj))

private theorem J_pos : 0 < P.J := Nat.pos_of_ne_zero fun h => by
  have : (P.n : ℝ) < P.r 0 := Nat.cast_lt.2 (h ▸ P.lt_r_J)
  nlinarith [P.r_zero_le, P.m_le, P.n_pos, le_mul_of_one_le_left (P.r 0).cast_nonneg P.one_le_m]

private theorem J_le_L : P.J ≤ P.L := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 P.J_pos
  have last := (P.r_le (j := j) (by omega)).trans P.le_r_zero
  rw [P.r_eq j, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at last
  rw [L, le_logb_two_iff (by linarith [P.one_le_m]), hj, pow_succ]
  nlinarith [le_of_mul_le_mul_left (by linarith : (P.r 0 : ℝ) * 2 ^ j ≤ P.r 0 * (16 * P.m))
    (Nat.cast_pos.2 (P.r_pos 0))]

/-- **Equation (3.2)**: `∑_{j < J} √(r j / n) ≤ 7 / 2`. -/
theorem geometric : ∑ j ∈ range P.J, √(P.r j / P.n) ≤ 7 / 2 := by
  have sums (N : ℕ) : ∑ j ∈ range (N + 1), √(P.r j / P.n) ≤ 7 / 2 * √(P.r N / P.n) := by
    induction N with
    | zero => rw [sum_range_one]; linarith [sqrt_nonneg (P.r 0 / P.n)]
    | succ N ih =>
      have ratio : 7 / 5 * √(P.r N / P.n) ≤ √(P.r (N + 1) / P.n) := by
        rw [r_succ, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) (sqrt_nonneg _)
      rw [sum_range_succ]
      linarith
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one.2 P.J_pos
  have last : √(P.r N / P.n) ≤ 1 := sqrt_le_one.2 ((div_le_one P.n_pos).2 (P.r_le (by omega)))
  rw [hN]
  linarith [sums N]

/-! ### Powers -/

private theorem le_u (j : ℕ) : 600 * P.k * √(P.r j / P.n) + 160 * P.L ≤ P.u j := Nat.le_ceil _

private theorem L_le_u (j : ℕ) : 160 * P.L ≤ P.u j :=
  (le_add_of_nonneg_left (by positivity)).trans (P.le_u j)

private theorem u_pos (j : ℕ) : (0 : ℝ) < P.u j := by linarith [P.L_le_u j, P.five_le_L]

private theorem seven_le_u (j : ℕ) : 7 ≤ P.u j := by
  exact_mod_cast (by linarith [P.L_le_u j, P.five_le_L] : (7 : ℝ) ≤ P.u j)

/-- **Equation (3.3)**: the total degree is a small fraction of `n`. -/
theorem total_degree : P.m * ∑ j ∈ range P.J, (P.u j : ℝ) ≤ 23 / 1000 * P.n := by
  have L := P.five_le_L
  have perGate : ∑ j ∈ range P.J, (P.u j : ℝ) ≤ (2261 * P.k : ℝ) := calc
    _ ≤ (∑ j ∈ range P.J, (600 * P.k * √(P.r j / P.n) + (160 * P.L + 1)) : ℝ) :=
        sum_le_sum fun j _ =>
          (Nat.ceil_lt_add_one (add_nonneg (by positivity) (by linarith))).le.trans_eq
            (add_assoc _ _ _)
    _ = 600 * P.k * ∑ j ∈ range P.J, √(P.r j / P.n) + P.J * (160 * P.L + 1) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 600 * P.k * (7 / 2) + P.L * (160 * P.L + 1) := by
        gcongr
        · exact P.geometric
        · exact P.J_le_L
    _ ≤ 2261 * P.k := by
        have h : P.L ^ 2 ≤ P.k := P.k_large
        nlinarith [P.L_le_k]
  nlinarith [mul_le_mul_of_nonneg_left perGate P.m.cast_nonneg, P.mk_le, P.n_pos]

/-- The exceptions in Lemma 3.3(b) have total probability less than one. -/
theorem exceptions : P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j < 1 := by
  have m : (0 : ℝ) < P.m := Nat.cast_pos.2 P.m_pos
  have each (j) : (2 / 5 : ℝ) ^ P.u j ≤ ((32 * P.m : ℝ) ^ 2)⁻¹ :=
    calc (2 / 5 : ℝ) ^ P.u j ≤ 2⁻¹ ^ P.u j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [inv_pow]
        refine inv_anti₀ (by positivity) ((logb_two_le_iff (by positivity)).1 ?_)
        rw [logb_pow, ← L]
        push_cast
        nlinarith [P.L_le_u j, P.five_le_L]
  have dials : (P.J : ℝ) ≤ 32 * P.m := by
    refine P.J_le_L.trans ((logb_two_le_iff (k := 32 * P.m) (by positivity)).2 ?_ |>.trans ?_)
    · exact_mod_cast (Nat.lt_two_pow_self (n := 32 * P.m)).le
    · push_cast; exact le_rfl
  calc P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j ≤
        P.m * (32 * P.m * ((32 * P.m : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => each j).trans ?_) m.le
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right dials (by positivity)
    _ = 1 / 32 := by field_simp
    _ < 1 := by norm_num

/-- The second term of the power keeps each share of the margin small. -/
private theorem each_share (j : ℕ) : 40 / (P.u j : ℝ) ≤ 1 / (4 * P.L) := by
  rw [div_le_div_iff₀ (P.u_pos j) (by linarith [P.five_le_L])]
  linarith [P.L_le_u j]

/-- The first term keeps their sum small. -/
private theorem total_share : ∑ j ∈ range P.J, P.r j * (40 / P.u j : ℝ) ≤ P.n / (4 * P.k) := by
  have n := P.n_pos
  have k : (0 : ℝ) < P.k := by linarith [P.one_le_k]
  have each (j) : P.r j * (40 / P.u j : ℝ) ≤ P.n / (15 * P.k) * √(P.r j / P.n) := by
    rw [← mul_div_assoc, div_le_iff₀ (P.u_pos j)]
    calc (P.r j * 40 : ℝ) = 40 * P.n * √(P.r j / P.n) ^ 2 := by
          rw [sq_sqrt (by positivity)]; field_simp
      _ = P.n / (15 * P.k) * √(P.r j / P.n) * (600 * P.k * √(P.r j / P.n)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [P.le_u j, P.five_le_L]) (by positivity)
  calc _ ≤ P.n / (15 * P.k) * ∑ j ∈ range P.J, √(P.r j / P.n) := by
        rw [mul_sum]; exact sum_le_sum fun j _ => each j
    _ ≤ P.n / (15 * P.k) * (15 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith [P.geometric]) (by positivity)
    _ = _ := by field_simp

end Parameters

/-! ### Striking out the heaviest bits -/

variable {ι γ : Type*} [DecidableEq ι]

/-- Let the numbers `r j` double, and for each `j ≥ j₀` let at most `r j` of the values `y i`
reach `θ j`. Strike out the `r j₀` largest values. The rest fall into groups of `r j` values below
`θ j`. -/
private theorem strike_out_largest (y : ι → ℝ) {r : ℕ → ℕ} {θ : ℕ → ℝ}
    (double : ∀ j, r (j + 1) = 2 * r j)
    (hθ : ∀ j, 0 ≤ θ j) {j₀ N : ℕ} (le : j₀ ≤ N) (U : Finset ι) (hU : #U ≤ r N)
    (few : ∀ j, j₀ ≤ j → j < N → #{i ∈ U | θ j ≤ y i} ≤ r j) :
    ∃ T ⊆ U, #T ≤ r j₀ ∧ (∀ i ∈ U \ T, ∃ j, y i ≤ θ j) ∧
      ∑ i ∈ U \ T, y i ≤ ∑ j ∈ range N, r j * θ j := by
  induction N, le using Nat.le_induction generalizing U with
  | base =>
    refine ⟨U, subset_rfl, hU, by simp, ?_⟩
    rw [Finset.sdiff_self, sum_empty]
    exact sum_nonneg fun j _ => mul_nonneg (r j).cast_nonneg (hθ j)
  | succ N le ih =>
    obtain ⟨V, large, hVU, card⟩ := exists_subsuperset_card_eq (filter_subset (θ N ≤ y ·) U)
      (le_min (few N le N.lt_succ_self) (card_filter_le _ _)) (min_le_right (r N) #U)
    have small (i) (hi : i ∈ U \ V) : y i ≤ θ N :=
      le_of_not_ge fun h => (mem_sdiff.1 hi).2 (large (mem_filter.2 ⟨(mem_sdiff.1 hi).1, h⟩))
    have size : #(U \ V) ≤ r N := by
      have := card_sdiff_add_card_eq_card hVU; have := double N; omega
    have group : ∑ i ∈ U \ V, y i ≤ r N * θ N := (sum_le_sum small).trans <| by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 size) (hθ N)
    obtain ⟨T, hTV, hT, each, total⟩ := ih V (by omega) fun j h h' =>
      (card_le_card (filter_subset_filter _ hVU)).trans (few j h (by omega))
    refine ⟨T, hTV.trans hVU, hT, fun i hi => ?_, ?_⟩
    · by_cases hV : i ∈ V
      exacts [each i (mem_sdiff.2 ⟨hV, (mem_sdiff.1 hi).2⟩),
        ⟨N, small i (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, hV⟩)⟩]
    · rw [sum_range_succ]
      linarith [sum_sdiff (f := y) hTV, sum_sdiff (f := y) hVU, sum_sdiff (f := y) (hTV.trans hVU)]

variable [Fintype ι] (P : Parameters) (G : γ → StrictGate ι)

/-- There is a dial `(g, j)` for each gate `g` and each `j < J`. -/
private noncomputable def offers (p : γ × Fin P.J) : Offer ι where
  gate := G p.1
  size := P.r p.2
  power := P.u p.2
  size_pos := P.r_pos _
  seven_le_power := P.seven_le_u _

/-- At the input `x`, the bits of `C` take small shares of a gate's margin, both singly (at most
`1 / (4 L)`) and in total (at most `n / (4 k)`). -/
structure SmallShares (gate : StrictGate ι) (x : ι → Bool) (C : Finset ι) : Prop where
  each : ∀ i ∈ C, gate.share x i ≤ 1 / (4 * P.L)
  total : ∑ i ∈ C, gate.share x i ≤ P.n / (4 * P.k)

variable {P G} {A : γ × Fin P.J → Finset ι}

omit [DecidableEq ι] in
private theorem SmallShares.mono {gate : StrictGate ι} {x : ι → Bool} {C C' : Finset ι}
    (h : SmallShares P gate x C) (sub : C' ⊆ C) : SmallShares P gate x C' :=
  ⟨fun i hi => h.each i (sub hi),
    (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => gate.share_nonneg x i).trans h.total⟩

omit [DecidableEq ι] in
/-- The dial just after the largest that a gate has on needs either the smallest batch, or twice a
batch that it has bought. -/
private theorem IsAllocation.exists_declined (hA : IsAllocation (offers P G) A) (g : γ) :
    ∃ j₀ ≤ P.J, (∀ j : Fin P.J, j₀ ≤ j → A (g, j) = ∅) ∧
      P.r j₀ ≤ P.r 0 + 2 * ∑ j, #(A (g, j)) := by
  classical
  by_cases bought : {j | (A (g, j)).Nonempty}.Nonempty
  · obtain ⟨j, isOn, largest⟩ := Set.exists_max_image _ Fin.val (Set.toFinite _) bought
    refine ⟨j + 1, j.isLt, fun j' h => not_nonempty_iff_eq_empty.1 fun h' =>
      absurd (largest j' h') (by omega), ?_⟩
    have size : #(A (g, j)) = P.r j := hA.card_eq _ isOn
    have : #(A (g, j)) ≤ ∑ j, #(A (g, j)) :=
      single_le_sum (f := fun j => #(A (g, j))) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [P.r_succ]
    omega
  · exact ⟨0, Nat.zero_le _, fun j _ => not_nonempty_iff_eq_empty.1 fun h => bought ⟨j, h⟩,
      Nat.le_add_right _ _⟩

variable [Fintype γ]

private theorem sum_offers (hm : Fintype.card γ = P.m) (F : ℕ → ℝ) :
    ∑ p : γ × Fin P.J, F p.2 = P.m * ∑ j ∈ range P.J, F j := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, hm, nsmul_eq_mul, sum_range]

/-- At some input, each gate can strike out a few unsold bits so that the others take small
shares. -/
private theorem MostProfitable.exists_struck (hA : MostProfitable (offers P G) A)
    (hn : Fintype.card ι = P.n) (hm : Fintype.card γ = P.m) :
    ∃ x, ∀ g, ∃ T, #T ≤ P.r 0 + 2 * ∑ j, #(A (g, j)) ∧
      SmallShares P (G g) x ((sold A)ᶜ \ T) := by
  obtain ⟨x, fewHeavy⟩ :=
    hA.exists_input ((sum_offers hm fun j => (2 / 5) ^ P.u j).trans_lt P.exceptions)
  refine ⟨x, fun g => ?_⟩
  obtain ⟨j₀, le, off, size⟩ := hA.toIsAllocation.exists_declined g
  obtain ⟨T, -, hT, each, total⟩ := strike_out_largest ((G g).share x) (θ := fun j => 40 / P.u j)
    P.r_succ (fun j => by positivity) le (sold A)ᶜ
    (((card_le_univ _).trans hn.le).trans P.lt_r_J.le)
    fun j h hj => (fewHeavy (g, ⟨j, hj⟩) (off _ h)).le
  exact ⟨T, hT.trans size, fun i hi => (each i hi).elim fun j h => h.trans (P.each_share j),
    total.trans P.total_share⟩

omit [DecidableEq ι] in
variable (P G) in
/-- **The candidates**: at some input, half of the bits take small shares of every gate's
margin. -/
theorem exists_candidates (hn : Fintype.card ι = P.n) (hm : Fintype.card γ = P.m) :
    ∃ (x : ι → Bool) (C : Finset ι), (P.n : ℝ) / 2 ≤ #C ∧ ∀ g, SmallShares P (G g) x C := by
  classical
  have : Nonempty γ := Fintype.card_pos_iff.1 (hm ▸ P.m_pos)
  have : Nonempty (Fin P.J) := ⟨⟨0, P.J_pos⟩⟩
  obtain ⟨A, hA⟩ := exists_mostProfitable (offers P G)
  obtain ⟨x, hx⟩ := hA.exists_struck hn hm
  choose T hT small using hx
  refine ⟨x, (sold A ∪ univ.biUnion T)ᶜ, ?_, fun g => (small g).mono fun i => by
    simp +contextual⟩
  have fewSold : (#(sold A) : ℝ) ≤ 6 * (P.m * ∑ j ∈ range P.J, (P.u j : ℝ)) :=
    hA.card_sold_le.trans_eq (by rw [Nat.cast_sum, ← sum_offers hm]; rfl)
  have purchases : #(sold A) = ∑ g, ∑ j, #(A (g, j)) :=
    hA.toIsAllocation.card_sold.trans (Fintype.sum_prod_type _)
  have struck : #(univ.biUnion T) ≤ P.m * P.r 0 + 2 * #(sold A) :=
    card_biUnion_le.trans ((sum_le_sum fun g _ => hT g).trans_eq <| by
      rw [sum_add_distrib, ← mul_sum, ← purchases, sum_const, card_univ, hm, smul_eq_mul])
  have count : P.n ≤ #(sold A ∪ univ.biUnion T)ᶜ + P.m * P.r 0 + 3 * #(sold A) := by
    have := card_union_le (sold A) (univ.biUnion T)
    rw [card_compl]
    omega
  rify at count
  linarith [P.total_degree, P.r_zero_le, P.m_le, P.n_pos]

end Cslib.Circuits.Boolean.CommonSubcube
