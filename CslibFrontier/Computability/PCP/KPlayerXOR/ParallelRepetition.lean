/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
public import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# Parallel Repetition for `k`-Player XOR Games over `𝔽_p`

This module completes the proof of the exponential parallel repetition theorem for `k`-player XOR
games over prime fields `𝔽_p` ([Braverman and Minzer, §1.2 Theorem 1.3][BravermanMinzer2026],
`arXiv:2610.30455` / ECCC TR26-285), assembling `Basic.lean`, `CommutingEmbedding.lean`, and
`Gluing.lean`:

1. **Full commuting-embedding / ordered-contradiction equivalence
   ([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]):**
   `GeneralizedXORGame.isEmpty_commutingEmbedding_of_orderedContradiction` and
   `GeneralizedXORGame.no_commutingEmbedding_iff_exists_orderedContradiction` complete the converse
   direction to `exists_orderedContradiction_of_no_commutingEmbedding`.
2. **Support-restricted tensor-bias decay
   ([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]):**
   combining `Gluing.exists_tensorBias_decay_of_orderedContradiction` with
   `Basic.norm_tensorBias_le_of_support` yields exponential decay of `‖Φ.tensorBias a F‖` in the
   number of nonzero coordinates of `a : Fin n → ZMod p`.
3. **Fourier averaging to exponential parallel-repetition decay
   ([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]):**
   `GeneralizedXORGame.powValue_le_of_tensorBias_decay` averages the Fourier expansion
   `Basic.powWinProb_eq_sum_tensorBias` to deduce
   `Φ.powValue n ≤ ((1 + (p - 1) * ρ) / p) ^ n`, establishing
   `GeneralizedXORGame.exists_powValue_le_pow_of_orderedContradiction`.
4. **Main parallel repetition theorem
   ([Braverman and Minzer, §1.2 Theorem 1.3 and Abstract][BravermanMinzer2026]):**
   combining the BLR-trick monotonicity `powValue_le_powValue_blr` (Claim 4.2),
   `no_commutingEmbedding_blr_of_value_lt_one` (Lemma 1.7), and the `0`-player exact identity
   `powValue_eq_value_pow_of_isEmpty` proves unconditional exponential decay
   `val(Ψ^{⊗n}) ≤ (1 - ε)^n`, the `2^{-c n}` bound, and
   `Tendsto (fun n => Ψ.powValue n) atTop (nhds 0)` for every `GeneralizedXORGame` and
   `KPlayerXORGame` over `𝔽_p` with `val(Ψ) < 1`, together with a direct bridge corollary for
   binary `TwoProverGame.xorGame`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_iff_exists_orderedContradiction`:
  exact equivalence between having no commuting embedding and admitting an ordered contradiction
  ([BravermanMinzer2026, §2.2 Lemma 2.3]).
* `Cslib.PCP.GeneralizedXORGame.exists_tensorBias_le_pow_of_orderedContradiction`:
  exponential decay of `tensorBias` in the number of nonzero character coordinates
  ([BravermanMinzer2026, §3.3 Lemma 3.5]).
* `Cslib.PCP.GeneralizedXORGame.powValue_le_of_tensorBias_decay` and
  `Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_orderedContradiction`:
  Fourier summation to exponential `powValue` decay ([BravermanMinzer2026, §4 Claim 4.1]).
* `Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_value_lt_one`:
  exponential parallel repetition for all finite generalized XOR games over `𝔽_p`.
* `Cslib.PCP.KPlayerXORGame.exists_powValue_le_pow_of_value_lt_one`:
  **Braverman–Minzer Theorem 1.3** — if a `k`-player XOR game `Ψ` over `𝔽_p` has `Ψ.value < 1`,
  then there exists `ε ∈ (0, 1]` such that `Ψ.powValue n ≤ (1 - ε) ^ n` for all `n : ℕ`.
* `Cslib.PCP.KPlayerXORGame.exists_powValue_le_two_rpow_neg_of_value_lt_one` and
  `Cslib.PCP.KPlayerXORGame.tendsto_powValue_zero_of_value_lt_one`:
  `2^{-c n}` decay rate and asymptotic vanishing of `Ψ.powValue n`.
* `Cslib.PCP.KPlayerXORGame.exists_pow_value_le_pow_of_xorGame_value_lt_one`:
  exponential parallel repetition corollary for `TwoProverGame.xorGame`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset Filter Real
open Cslib.Probability.PMF (pi pi_apply)

namespace GeneralizedXORGame

/-! ### Basic bounds on `powValue` -/

/-- The `n`-fold parallel repetition value of a generalized XOR game is nonnegative. -/
theorem powValue_nonneg {p : ℕ} [NeZero p] {P : Type*} [Fintype P] {Q : P → Type*}
    [∀ i, Finite (Q i)] (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    0 ≤ Φ.powValue n :=
  (Φ.powWinProb_nonneg n fun _ _ _ => 0).trans (Φ.powWinProb_le_powValue n fun _ _ _ => 0)

/-- The `n`-fold parallel repetition value of a generalized XOR game is at most `1`. -/
theorem powValue_le_one {p : ℕ} [NeZero p] {P : Type*} [Fintype P] {Q : P → Type*}
    [∀ i, Finite (Q i)] (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n ≤ 1 := by
  have : Nonempty (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun _ _ _ => 0⟩
  rw [powValue_eq]
  exact ciSup_le (Φ.powWinProb_le_one n)

/-! ### Converse of Lemma 2.3: ordered contradictions obstruct commuting embeddings -/

/-- Inverse eigenvalue identity for a commuting embedding: the product of inverse player operators
on a supported challenge `(e, t)` acts on `E.state` as `ω^{-t}`. -/
theorem _root_.Cslib.PCP.CommutingEmbedding.eigen_inv {p : ℕ} [NeZero p] {P : Type*} [Fintype P]
    {Q : P → Type*} {Φ : GeneralizedXORGame p P Q} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : CommutingEmbedding Φ V) {q : (∀ i : P, Q i) × ZMod p} (hq : q ∈ Φ.dist.support) :
    (Finset.univ.noncommProd (fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right)) E.state =
      ZMod.stdAddChar (-q.snd) • E.state := by
  let Ppos := Finset.univ.noncommProd (fun i : P => E.op i (q.fst i))
    (fun i _ j _ hij => E.commute i j hij _ _)
  have hmul1 : Ppos * Finset.univ.noncommProd (fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right) = 1 := by
    have hm := Finset.noncommProd_mul_distrib (s := Finset.univ)
      (f := fun i : P => E.op i (q.fst i)) (g := fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => E.commute i j hij _ _)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left)
    exact hm.symm.trans <| (Finset.noncommProd_congr rfl (fun i _ => mul_inv_cancel _) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  apply Ppos.injective
  rw [← mul_apply_eq_comp, hmul1, one_apply_eq_self, map_smul, E.eigen q hq, smul_smul,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

section OrderedContradictionObstructs

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {P : Type*} [Fintype P] {Q : P → Type*}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An ordered contradiction rules out any commuting embedding over any complex vector space
([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]). -/
theorem isEmpty_commutingEmbedding_of_orderedContradiction
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    IsEmpty (CommutingEmbedding Φ V) := by
  refine ⟨fun E => ?_⟩
  let opS (i : P) (r : Fin N) : V ≃ₗ[ℂ] V :=
    cond (R.sign r) (E.op i ((R.challenge r).fst i)) (E.op i ((R.challenge r).fst i))⁻¹
  have hcomm {i j : P} (hij : i ≠ j) (r s : Fin N) : Commute (opS i r) (opS j s) := by
    have h := E.commute i j hij ((R.challenge r).fst i) ((R.challenge s).fst j)
    dsimp only [opS]
    cases R.sign r <;> cases R.sign s
    · exact h.inv_left.inv_right
    · exact h.inv_left
    · exact h.inv_right
    · exact h
  have hcomm_list {i j : P} (hij : i ≠ j) (l₁ l₂ : List (Fin N)) :
      Commute (l₁.map (opS i)).prod (l₂.map (opS j)).prod :=
    Commute.list_prod_left _ _ fun _ ha => Commute.list_prod_right _ _ fun _ hb => by
      rcases List.mem_map.mp ha with ⟨r, -, rfl⟩
      rcases List.mem_map.mp hb with ⟨s, -, rfl⟩
      exact hcomm hij r s
  let sT (r : Fin N) : ZMod p := if R.sign r then (R.challenge r).snd else -(R.challenge r).snd
  let M (r : Fin N) : V ≃ₗ[ℂ] V :=
    Finset.univ.noncommProd (fun i : P => opS i r) (fun _ _ _ _ hij => hcomm hij r r)
  have hM_eigen (r : Fin N) : M r E.state = ZMod.stdAddChar (sT r) • E.state := by
    cases hsr : R.sign r
    · simpa only [M, opS, sT, hsr, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] using
        E.eigen_inv (R.mem_support r)
    · simpa only [M, opS, sT, hsr, Bool.cond_true, ↓reduceIte] using E.eigen _ (R.mem_support r)
  let prodL (l : List (Fin N)) : V ≃ₗ[ℂ] V :=
    Finset.univ.noncommProd (fun i : P => (l.map (opS i)).prod)
      (fun _ _ _ _ hij => hcomm_list hij l l)
  have hprod (l : List (Fin N)) :
      prodL l E.state = ZMod.stdAddChar (l.map sT).sum • E.state := by
    induction l with
    | nil =>
      simp only [prodL, List.map_nil, List.prod_nil, List.sum_nil, AddChar.map_zero_eq_one,
        one_smul]
      rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ => rfl), one_pow, one_apply_eq_self]
    | cons r l ih =>
      have hsplit : prodL (r :: l) = M r * prodL l :=
        (Finset.noncommProd_congr rfl (fun _ _ => rfl) _).trans <|
          Finset.noncommProd_mul_distrib (f := fun i => opS i r)
            (g := fun i => (l.map (opS i)).prod) (fun _ _ _ _ hij => hcomm hij r r)
            (fun _ _ _ _ hij => hcomm_list hij l l)
            (fun _ _ _ _ hij => by simpa using hcomm_list hij l [r])
      rw [hsplit, mul_apply_eq_comp, ih, map_smul, hM_eigen r, smul_smul, ← AddChar.map_add_eq_mul,
        add_comm, List.map_cons, List.sum_cons]
  have hplayer_one (i : P) : ((List.finRange N).map (opS i)).prod = 1 := by
    simpa only [FreeGroup.lift_mk, List.ofFn_eq_map, List.map_map, Function.comp_def, map_one] using
      congrArg (FreeGroup.lift (E.op i)) (R.word_eq_one i)
  have hall_one : prodL (List.finRange N) = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ => hplayer_one i) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  have heq := hprod (List.finRange N)
  rw [hall_one, one_apply_eq_self, ← List.ofFn_eq_map, List.sum_ofFn] at heq
  have hsub : (ZMod.stdAddChar (∑ r : Fin N, sT r) - 1) • E.state = 0 := by
    rw [sub_smul, one_smul, ← heq, sub_self]
  exact R.target_ne_zero (ZMod.injective_stdAddChar <| (sub_eq_zero.mp <|
    (smul_eq_zero.mp hsub).resolve_right E.state_ne_zero).trans (AddChar.map_zero_eq_one _).symm)

end OrderedContradictionObstructs

/-- Exact characterization of games without commuting embeddings
([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]): a generalized XOR game `Φ` over
`𝔽_p` has no commuting embedding over any complex vector space if and only if `Φ` admits a
finite-length ordered contradiction. -/
theorem no_commutingEmbedding_iff_exists_orderedContradiction.{u, v} {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v} (Φ : GeneralizedXORGame p P Q) :
    (∀ (V : Type (max u v)) [AddCommGroup V] [Module ℂ V],
      IsEmpty (CommutingEmbedding Φ V)) ↔
    ∃ N : ℕ, Nonempty (OrderedContradiction Φ N) :=
  ⟨Φ.exists_orderedContradiction_of_no_commutingEmbedding,
    fun ⟨_, ⟨R⟩⟩ _ _ _ => Φ.isEmpty_commutingEmbedding_of_orderedContradiction R⟩

/-! ### Support-restricted tensor-bias decay (Lemma 3.5) and Fourier averaging (Claim 4.1) -/

/-- Support-restricted tensor-bias decay from an ordered contradiction
([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]): if `Φ` has an ordered contradiction
of length `N`, then there exists `ρ ∈ [0, 1)` such that for every `n : ℕ`, character vector
`a : Fin n → ZMod p`, and `1`-bounded `F`,
`‖Φ.tensorBias a F‖ ≤ ρ ^ |{r : Fin n | a r ≠ 0}|`. -/
theorem exists_tensorBias_decay_support_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (a : Fin n → ZMod p) (F : ∀ i : P, (Fin n → Q i) → ℂ),
        (∀ i x, ‖F i x‖ ≤ 1) →
        ‖Φ.tensorBias a F‖ ≤ ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card := by
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_of_orderedContradiction Φ R
  refine ⟨ρ, hρ_nn, hρ_lt, fun n a F hF => ?_⟩
  refine Φ.norm_tensorBias_le_of_support a F hF fun G hG => ?_
  have hcard : Fintype.card {r : Fin n // a r ≠ 0} =
      (Finset.univ.filter fun r : Fin n => a r ≠ 0).card := Fintype.card_subtype _
  rw [← hcard]
  exact hdecay {r : Fin n // a r ≠ 0} (fun r => a r.val) (fun r => r.property) G hG

/-- Tensorized Cauchy–Schwarz decay with explicit support-size threshold `d`
([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]): if `Φ` has an ordered contradiction
of length `N`, then there exists `ε ∈ (0, 1]` such that `‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d`
whenever `a : Fin n → ZMod p` has at least `d` nonzero coordinates and `F` is `1`-bounded. -/
theorem exists_tensorBias_le_pow_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (n d : ℕ) (a : Fin n → ZMod p),
        d ≤ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card →
        ∀ (F : ∀ i : P, (Fin n → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d := by
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_support_of_orderedContradiction Φ R
  refine ⟨1 - ρ, sub_pos.mpr hρ_lt, sub_le_self 1 hρ_nn, fun n d a hd F hF => ?_⟩
  rw [sub_sub_cancel]
  exact (hdecay n a F hF).trans (pow_le_pow_of_le_one hρ_nn hρ_lt.le hd)

private theorem sum_pow_card_ne_zero {p : ℕ} [NeZero p] (n : ℕ) (ρ : ℝ) :
    (∑ a : Fin n → ZMod p, ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card) =
      (1 + ((p : ℝ) - 1) * ρ) ^ n := by
  have hterm (a : Fin n → ZMod p) :
      ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card =
        ∏ r : Fin n, if a r = 0 then (1 : ℝ) else ρ := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : ZMod p) => if c = 0 then (1 : ℝ) else ρ)]
  have hsingle : (∑ c : ZMod p, if c = 0 then (1 : ℝ) else ρ) = 1 + ((p : ℝ) - 1) * ρ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      Finset.filter_eq', ite_eq_left (Finset.mem_univ (0 : ZMod p)), Finset.card_singleton,
      Nat.cast_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, Nat.cast_sub (NeZero.one_le), Nat.cast_one]
  simp_rw [hsingle]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Fourier averaging bound** ([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]):
if every `n`-fold character tensor bias of `Φ` decays as `ρ ^ |supp(a)|`, then
`Φ.powValue n ≤ ((1 + (p - 1) * ρ) / p) ^ n`. -/
theorem powValue_le_of_tensorBias_decay {p : ℕ} [NeZero p]
    {P : Type*} [Fintype P] [DecidableEq P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) {ρ : ℝ} (n : ℕ)
    (hbias : ∀ (a : Fin n → ZMod p) (F : ∀ i : P, (Fin n → Q i) → ℂ),
      (∀ i x, ‖F i x‖ ≤ 1) →
      ‖Φ.tensorBias a F‖ ≤ ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card) :
    Φ.powValue n ≤ ((1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)) ^ n := by
  have : Nonempty (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun _ _ _ => 0⟩
  rw [powValue_eq]
  refine ciSup_le fun f => ?_
  have hF (a : Fin n → ZMod p) (i : P) (x : Fin n → Q i) :
      ‖∏ r : Fin n, ZMod.stdAddChar (a r * f i x r)‖ ≤ 1 := by
    rw [norm_prod]
    exact (Finset.prod_eq_one fun r _ => AddChar.norm_apply _ _).le
  have hnorm_win : Φ.powWinProb n f =
      ((p : ℝ) ^ n)⁻¹ *
        ‖∑ a : Fin n → ZMod p,
          Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ := by
    have h := congrArg norm (Φ.powWinProb_eq_sum_tensorBias n f)
    have hpn : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (Φ.powWinProb_nonneg n f), norm_mul, norm_inv,
      norm_pow, Complex.norm_natCast] at h
    exact h
  have hinv_nn : 0 ≤ ((p : ℝ) ^ n)⁻¹ := by positivity
  calc Φ.powWinProb n f
      = ((p : ℝ) ^ n)⁻¹ *
          ‖∑ a : Fin n → ZMod p,
            Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ :=
        hnorm_win
    _ ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ a : Fin n → ZMod p,
            ‖Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv_nn
    _ ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ a : Fin n → ZMod p, ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => hbias a _ (hF a)) hinv_nn
    _ = ((p : ℝ) ^ n)⁻¹ * (1 + ((p : ℝ) - 1) * ρ) ^ n := by rw [sum_pow_card_ne_zero n ρ]
    _ = ((1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)) ^ n := by rw [div_pow, div_eq_inv_mul]

/-- Any nonempty-player generalized XOR game over `𝔽_p` admitting an ordered contradiction has
exponentially decaying parallel repetition value
([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]). -/
theorem exists_powValue_le_pow_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] [Nonempty P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Φ.powValue n ≤ (1 - ε) ^ n := by
  classical
  have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_support_of_orderedContradiction Φ R
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let ρ' : ℝ := (1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)
  have hρ'_nn : 0 ≤ ρ' := by
    have : 0 ≤ 1 + ((p : ℝ) - 1) * ρ := by nlinarith
    exact div_nonneg this hp_pos.le
  have hρ'_lt : ρ' < 1 := by
    rw [div_lt_one hp_pos]
    nlinarith
  refine ⟨1 - ρ', sub_pos.mpr hρ'_lt, sub_le_self 1 hρ'_nn, fun n => ?_⟩
  rw [sub_sub_cancel]
  exact Φ.powValue_le_of_tensorBias_decay n (hdecay n)

/-! ### `0`-player exact repetition identity and full parallel repetition theorem -/

/-- For a `0`-player generalized XOR game (`IsEmpty P`), strategies have no effect and the `n`-fold
parallel repetition value equals `Φ.value ^ n` exactly. -/
theorem powValue_eq_value_pow_of_isEmpty {p : ℕ} [NeZero p]
    {P : Type*} [Fintype P] [IsEmpty P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n = Φ.value ^ n := by
  classical
  have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
  have hwin (f : ∀ i : P, Q i → ZMod p) :
      Φ.winProb f = ∑ q : (∀ i : P, Q i) × ZMod p,
        if (0 : ZMod p) = q.snd then (Φ.dist q).toReal else 0 := by
    rw [winProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Set.mem_ofPred_eq, Fintype.sum_empty]
  have hval : Φ.value = ∑ q : (∀ i : P, Q i) × ZMod p,
      if (0 : ZMod p) = q.snd then (Φ.dist q).toReal else 0 := by
    have : Nonempty (∀ i : P, Q i → ZMod p) := ⟨fun i => isEmptyElim i⟩
    rw [value_eq]
    simp_rw [hwin]
    exact ciSup_const
  have hpow (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
      Φ.powWinProb n f = Φ.value ^ n := by
    have hrhs : (∑ q : Fin n → (∀ i : P, Q i) × ZMod p,
        ∏ r : Fin n, if (0 : ZMod p) = (q r).snd then (Φ.dist (q r)).toReal else 0) =
        Φ.value ^ n := by
      rw [hval, ← Fintype.prod_sum (fun (_ : Fin n) (q : (∀ i : P, Q i) × ZMod p) =>
          if (0 : ZMod p) = q.snd then (Φ.dist q).toReal else 0),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [powWinProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← hrhs]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Set.mem_ofPred_eq, Fintype.sum_empty, pi_apply, ENNReal.toReal_prod]
    by_cases hall : ∀ r : Fin n, (0 : ZMod p) = (q r).snd
    · rw [ite_eq_left hall]
      exact Finset.prod_congr rfl fun r _ => (ite_eq_left (hall r)).symm
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨r, hr⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm
  have : Nonempty (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun i => isEmptyElim i⟩
  rw [powValue_eq]
  simp_rw [hpow]
  exact ciSup_const

/-- **Exponential parallel repetition for generalized XOR games over `𝔽_p`**
([Braverman and Minzer, §1.2 Theorem 1.3 and §4][BravermanMinzer2026]): for any finite player set
`P` (including `P` empty), finite question alphabets `Q`, and prime modulus `p`, if `Φ.value < 1`
then there exists `ε ∈ (0, 1]` depending only on `Φ` such that `Φ.powValue n ≤ (1 - ε) ^ n` for
all `n : ℕ`. -/
theorem exists_powValue_le_pow_of_value_lt_one.{u, v} {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Φ.powValue n ≤ (1 - ε) ^ n := by
  classical
  have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
  rcases isEmpty_or_nonempty P with hEmp | hNe
  · refine ⟨1 - Φ.value, sub_pos.mpr hval, sub_le_self 1 Φ.value_nonneg, fun n => ?_⟩
    rw [sub_sub_cancel, Φ.powValue_eq_value_pow_of_isEmpty n]
  · have : Nonempty (P ⊕ P) := ⟨Sum.inl (Classical.arbitrary P)⟩
    obtain ⟨N, ⟨R⟩⟩ := Φ.blr.exists_orderedContradiction_of_no_commutingEmbedding fun _ _ _ =>
      Φ.no_commutingEmbedding_blr_of_value_lt_one hval
    obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.blr.exists_powValue_le_pow_of_orderedContradiction R
    exact ⟨ε, hε_pos, hε_le, fun n => (Φ.powValue_le_powValue_blr n).trans (hdecay n)⟩

/-- Base-`2` exponential decay form of parallel repetition for generalized XOR games over `𝔽_p`
([Braverman and Minzer, Abstract and §1.2 Theorem 1.3][BravermanMinzer2026]): if `Φ.value < 1`,
then there exists `c > 0` such that `Φ.powValue n ≤ 2 ^ (-c * n)` for all `n : ℕ`. -/
theorem exists_powValue_le_two_rpow_neg_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Φ.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.exists_powValue_le_pow_of_value_lt_one hval
  let ρ : ℝ := max (1 - ε) (1 / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ_lt : ρ < 1 := max_lt (by linarith) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  let c : ℝ := -(Real.log ρ) / Real.log 2
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hlogρ_neg) hlog2_pos
  refine ⟨c, hc_pos, fun n => ?_⟩
  have hstep1 : Φ.powValue n ≤ ρ ^ n :=
    (hdecay n).trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) n)
  have hpow_eq : ρ ^ n = (2 : ℝ) ^ (-c * (n : ℝ)) := by
    rw [← Real.rpow_natCast ρ n, Real.rpow_def_of_pos hρ_pos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [c]
    field_simp [hlog2_pos.ne']
  exact hpow_eq ▸ hstep1

/-- Asymptotic vanishing of `Φ.powValue n` as `n → ∞` whenever `Φ.value < 1`. -/
theorem tendsto_powValue_zero_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    Tendsto (fun n => Φ.powValue n) atTop (nhds 0) := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.exists_powValue_le_pow_of_value_lt_one hval
  exact squeeze_zero Φ.powValue_nonneg hdecay
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))

end GeneralizedXORGame

/-! ### Top-level parallel repetition theorems for `k`-player XOR games over `𝔽_p` -/

namespace KPlayerXORGame

/-- The `n`-fold parallel repetition winning probability of any strategy is nonnegative. -/
theorem powWinProb_nonneg {p k : ℕ} {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) (f : ∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) :
    0 ≤ Ψ.powWinProb n f := by
  rw [powWinProb_eq]
  exact ENNReal.toReal_nonneg

/-- The `n`-fold parallel repetition value of a `k`-player XOR game is nonnegative. -/
theorem powValue_nonneg {p k : ℕ} {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) :
    0 ≤ Ψ.powValue n :=
  (Ψ.powWinProb_nonneg n fun _ _ _ => 0).trans (Ψ.powWinProb_le_powValue n fun _ _ _ => 0)

/-- The `n`-fold parallel repetition value of a `k`-player XOR game is at most `1`. -/
theorem powValue_le_one {p k : ℕ} {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) :
    Ψ.powValue n ≤ 1 := by
  have : Nonempty (∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun _ _ _ => 0⟩
  rw [powValue_eq]
  exact ciSup_le fun f => by
    rw [powWinProb_eq]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- **Parallel repetition for `k`-player XOR games over `𝔽_p`**
([Braverman and Minzer, §1.2 Theorem 1.3][BravermanMinzer2026]): if a `k`-player XOR game `Ψ` over
a prime field `𝔽_p` with finite question alphabets satisfies `Ψ.value < 1`, then there exists
`ε ∈ (0, 1]` depending only on `Ψ` such that `Ψ.powValue n ≤ (1 - ε) ^ n` for all `n : ℕ`. -/
theorem exists_powValue_le_pow_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Ψ.powValue n ≤ (1 - ε) ^ n := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    Ψ.toGeneralized.exists_powValue_le_pow_of_value_lt_one (by rwa [Ψ.value_toGeneralized])
  exact ⟨ε, hε_pos, hε_le, fun n => by simpa only [Ψ.powValue_toGeneralized n] using hdecay n⟩

/-- **Base-`2` exponential parallel repetition for `k`-player XOR games over `𝔽_p`**
([Braverman and Minzer, Abstract and §1.2 Theorem 1.3][BravermanMinzer2026]): if `Ψ.value < 1`,
then there exists `c > 0` depending only on `Ψ` such that `Ψ.powValue n ≤ 2 ^ (-c * n)` for all
`n : ℕ`. -/
theorem exists_powValue_le_two_rpow_neg_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Ψ.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c, hc_pos, hdecay⟩ :=
    Ψ.toGeneralized.exists_powValue_le_two_rpow_neg_of_value_lt_one
      (by rwa [Ψ.value_toGeneralized])
  exact ⟨c, hc_pos, fun n => by simpa only [Ψ.powValue_toGeneralized n] using hdecay n⟩

/-- Asymptotic vanishing of `Ψ.powValue n` as `n → ∞` for any `k`-player XOR game `Ψ` over `𝔽_p`
with `Ψ.value < 1`. -/
theorem tendsto_powValue_zero_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    Tendsto (fun n => Ψ.powValue n) atTop (nhds 0) := by
  have h := Ψ.toGeneralized.tendsto_powValue_zero_of_value_lt_one (by rwa [Ψ.value_toGeneralized])
  simpa only [Ψ.powValue_toGeneralized] using h

/-- Compatibility corollary for binary two-prover XOR games (`TwoProverGame.xorGame`): if
`(TwoProverGame.xorGame μ t).value < 1`, then `((TwoProverGame.xorGame μ t).pow n).value` decays
exponentially as `(1 - ε) ^ n`. -/
theorem exists_pow_value_le_pow_of_xorGame_value_lt_one.{u} {X Y : Type u} [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (t : X → Y → Bool) (hval : (TwoProverGame.xorGame μ t).value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, ((TwoProverGame.xorGame μ t).pow n).value ≤ (1 - ε) ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    (ofTwoProverXORGame μ t).exists_powValue_le_pow_of_value_lt_one
      (by rwa [value_ofTwoProverXORGame μ t])
  exact ⟨ε, hε_pos, hε_le, fun n => by
    simpa only [powValue_ofTwoProverXORGame μ t n] using hdecay n⟩

end KPlayerXORGame

end Cslib.PCP
