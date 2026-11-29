/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
public import CslibFrontier.Foundations.Data.BitString.Isolation
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Complexity.FineGrained.PPZ
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Unique
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Satisfiability Coding and Quantitative PPSZ Bounds for Depth-3 Circuits

This module formalizes the Satisfiability Coding Lemma of Paturi, Pudlák, and Zane and
quantitative forcing-rate and distance-isolated coding bounds for the PPSZ algorithm of Paturi,
Pudlák, Saks, and Zane, strictly under standard Lean axioms.

## References

- R. Paturi, P. Pudlák, and F. Zane, *Satisfiability Coding Lemma*, FOCS 1997 / Chicago J. Theor.
  Comput. Sci. 1999 (Lemma 2, Corollary 3): formalized here with clause width `≤ k` as
  `card_jIsolated_cnf_le` (`≤ 2^{n - j/k}`) and `sigma3k_parity_lower_bound` (`2^{n/k - 1}`).
- R. Paturi, P. Pudlák, M. E. Saks, and F. Zane, *An Improved Exponential-time Algorithm for
  k-SAT*, JACM 52(3), 2005 (§3–§4): formalized here with quantitative forcing-rate bound
  `π² / (6 k) - 6 / (d k) ≤ q̄_k(d)` and distance-`Δ` coding bound
  `2^{(1 - π² / (6 k) + 12 / (Δ k)) n}`.

## Main definitions

- `Cslib.BooleanFunction.Sigma3KCircuit`: depth-$3$ $\mathrm{OR}$-of-$k$-$\mathrm{CNF}$
  circuits.
- `Cslib.BooleanFunction.IsJIsolated`: $j$-isolation of a Boolean assignment inside a set.
- `Cslib.BooleanFunction.IsDistIsolated`: Hamming distance-$\Delta$ isolation inside a set.

## Main results

- `Cslib.BooleanFunction.card_jIsolated_cnf_le`: Paturi–Pudlák–Zane Satisfiability Coding
  Lemma.
- `Cslib.BooleanFunction.sigma3k_topFanIn_ge_of_jIsolated`: $\Sigma_3^k$ lower bound from
  $j$-isolated accepting inputs.
- `Cslib.BooleanFunction.sigma3k_parity_lower_bound`: $2^{n / k - 1}$ $\Sigma_3^k$ lower
  bound
  for parity.
- `Cslib.BooleanFunction.pi_sq_div_six_mul_le_mu_div`,
  `Cslib.BooleanFunction.mu_div_sub_qbar_le`, and
  `Cslib.BooleanFunction.pi_sq_sub_le_qbar`: quantitative bounds
  $\pi^2 / (6 k) \le \mu_k / (k - 1)$, $\mu_k / (k - 1) - \bar{q}_k(d) \le 6 / (d k)$, and
  $\pi^2 / (6 k) - 6 / (d k) \le \bar{q}_k(d)$ for all $k \ge 2$ and $d \ge 1$.
- `Cslib.BooleanFunction.card_distIsolated_cnf_le`: Paturi–Pudlák–Saks–Zane
  distance-isolated
  coding bound $|T| \le 2^{(1 - \pi^2 / (6 k) + 12 / (\Delta k)) n}$.
- `Cslib.BooleanFunction.sigma3k_code_lower_bound`: $\Sigma_3^k$ lower bound for
  characteristic
  functions of error-correcting codes.

-/

public section

namespace Cslib.BooleanFunction

open Finset Cslib Cslib.Logic.PL Cslib.Complexity

/-! ### $\Sigma_3^k$ circuits and isolation predicates -/

/-- A $\Sigma_3^k$ circuit on $n$ Boolean variables: a top $\mathrm{OR}$ gate over a list of
$k$-CNF formulas (each clause has length at most $k$). -/
@[ext]
structure Sigma3KCircuit (n k : ℕ) where
  /-- The list of $k$-CNFs feeding into the top $\mathrm{OR}$ gate. -/
  cnfs : List (CNF (Fin n))
  /-- Every clause in every constituent CNF has width at most $k$. -/
  width_le : ∀ φ ∈ cnfs, ∀ c ∈ φ, c.length ≤ k

/-- Evaluate a $\Sigma_3^k$ circuit on an input assignment. -/
@[expose]
def Sigma3KCircuit.eval {n k : ℕ} (C : Sigma3KCircuit n k) (x : Fin n → Bool) : Bool :=
  C.cnfs.any fun φ ↦ φ.eval x

/-- The top fan-in (number of constituent $k$-CNFs) of a $\Sigma_3^k$ circuit. -/
@[expose]
def Sigma3KCircuit.topFanIn {n k : ℕ} (C : Sigma3KCircuit n k) : ℕ :=
  C.cnfs.length

/-- The total clause-plus-CNF gate count of a $\Sigma_3^k$ circuit (counting the top $\mathrm{OR}$,
each constituent CNF $\mathrm{AND}$, and every clause). -/
@[expose]
def Sigma3KCircuit.gateCount {n k : ℕ} (C : Sigma3KCircuit n k) : ℕ :=
  1 + C.cnfs.length + (C.cnfs.map List.length).sum

/-- `C.eval x = true` iff some constituent CNF evaluates to `true`. -/
theorem Sigma3KCircuit.eval_eq_true_iff {n k : ℕ} (C : Sigma3KCircuit n k) (x : Fin n → Bool) :
    C.eval x = true ↔ ∃ φ ∈ C.cnfs, φ.eval x = true := by
  simp [Sigma3KCircuit.eval]

/-- Evaluation of a single-CNF $\Sigma_3^k$ circuit. -/
@[simp]
theorem Sigma3KCircuit.eval_singleton {n k : ℕ} (φ : CNF (Fin n))
    (hwidth : ∀ ψ ∈ [φ], ∀ c ∈ ψ, c.length ≤ k) (x : Fin n → Bool) :
    (Sigma3KCircuit.mk [φ] hwidth).eval x = φ.eval x := by
  simp [Sigma3KCircuit.eval]

/-- Top fan-in of a single-CNF $\Sigma_3^k$ circuit is `1`. -/
@[simp]
theorem Sigma3KCircuit.topFanIn_singleton {n k : ℕ} (φ : CNF (Fin n))
    (hwidth : ∀ ψ ∈ [φ], ∀ c ∈ ψ, c.length ≤ k) :
    (Sigma3KCircuit.mk [φ] hwidth).topFanIn = 1 :=
  rfl

/-- The top fan-in of a $\Sigma_3^k$ circuit is at most its total gate count. -/
theorem Sigma3KCircuit.topFanIn_le_gateCount {n k : ℕ} (C : Sigma3KCircuit n k) :
    C.topFanIn ≤ C.gateCount := by
  dsimp [Sigma3KCircuit.topFanIn, Sigma3KCircuit.gateCount]
  omega

/-- An assignment `σ` is `$j$-isolated` in a finite set `S` if at least `j` single-bit flips of
`σ` leave `S`, i.e., `j ≤ Cslib.BitString.isolation S σ`. -/
@[expose]
def IsJIsolated {n : ℕ} (S : Finset (Fin n → Bool)) (j : ℕ) (σ : Fin n → Bool) : Prop :=
  j ≤ Cslib.BitString.isolation S σ

/-- Characterization of `IsJIsolated` in terms of `Cslib.BitString.isolation`. -/
theorem isJIsolated_iff {n : ℕ} {S : Finset (Fin n → Bool)} {j : ℕ} {σ : Fin n → Bool} :
    IsJIsolated S j σ ↔ j ≤ Cslib.BitString.isolation S σ :=
  Iff.rfl

instance instDecidableIsJIsolated {n : ℕ} (S : Finset (Fin n → Bool)) (j : ℕ)
    (σ : Fin n → Bool) : Decidable (IsJIsolated S j σ) :=
  inferInstanceAs (Decidable (j ≤ Cslib.BitString.isolation S σ))

/-- An assignment `σ` is `$\Delta$-distance-isolated` in `S` if every other element of `S` has
Hamming distance at least `Δ` from `σ`. -/
@[expose]
def IsDistIsolated {n : ℕ} (S : Finset (Fin n → Bool)) (Δ : ℕ) (σ : Fin n → Bool) : Prop :=
  ∀ τ ∈ S, τ ≠ σ → Δ ≤ hammingDist σ τ

instance instDecidableIsDistIsolated {n : ℕ} (S : Finset (Fin n → Bool)) (Δ : ℕ)
    (σ : Fin n → Bool) : Decidable (IsDistIsolated S Δ σ) :=
  inferInstanceAs (Decidable (∀ τ ∈ S, τ ≠ σ → Δ ≤ hammingDist σ τ))

/-! ### Helper: summing PMF probabilities over injective images -/

private lemma sum_pmf_toReal_le_one {α β : Type*} [Finite β] (p : PMF β)
    (T : Finset α) (g : α → β) (hg : Function.Injective g) :
    ∑ a ∈ T, (p (g a)).toReal ≤ 1 := by
  classical
  have _ : Fintype β := Fintype.ofFinite β
  have htsum : ∑' b : β, p b = 1 := p.tsum_coe
  have hfin : ∑ b : β, p b = 1 := by simpa [tsum_fintype] using htsum
  have hle : ∑ a ∈ T, p (g a) ≤ 1 := by
    calc
      ∑ a ∈ T, p (g a) = ∑ b ∈ T.image g, p b := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
      _ ≤ ∑ b ∈ (Finset.univ : Finset β), p b :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ bot_le)
      _ = 1 := hfin
  have hne : ∀ a ∈ T, p (g a) ≠ ⊤ := fun a _ ↦ p.apply_ne_top (g a)
  rw [← ENNReal.toReal_sum hne]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-! ### Satisfiability Coding Lemma for $j$-Isolated Assignments -/

/-- **Satisfiability Coding Lemma**: an $n$-variate $k$-CNF
($k \ge 1$) has at most $2^{n - j / k}$ satisfying assignments that are $j$-isolated inside its
satisfying set.
-/
theorem card_jIsolated_cnf_le {n k j : ℕ} (hk : 1 ≤ k) (φ : CNF (Fin n))
    (hlen : ∀ c ∈ φ, c.length ≤ k) :
    let sat := Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true
    (#(sat.filter fun σ ↦ IsJIsolated sat j σ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) := by
  intro sat
  set T := sat.filter fun σ ↦ IsJIsolated sat j σ
  have hprob : ∀ σ ∈ T,
      (2 : ℝ) ^ (-((n : ℝ) - (j : ℝ) / (k : ℝ))) ≤
        ((PPZ.round φ) fun x ↦ some (σ x)).toReal := by
    intro σ hσ
    have hsat : φ.eval σ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    have hiso : j ≤ #{i : Fin n | Function.update σ i (!σ i) ∉ sat} :=
      (Finset.mem_filter.mp hσ).2
    set I := Finset.univ.filter fun i : Fin n ↦ Function.update σ i (!σ i) ∉ sat
    have hI : ∀ i ∈ I, φ.eval (Function.update σ i (!σ i)) ≠ true := by
      intro i hi
      have hnot : Function.update σ i (!σ i) ∉ sat := (Finset.mem_filter.mp hi).2
      simpa [sat] using hnot
    have hppz := PPZ.round_apply_ge hk hsat hI hlen
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hjI : (j : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hiso
    have hexp : -((n : ℝ) - (j : ℝ) / (k : ℝ)) ≤ -((n : ℝ) - (I.card : ℝ) / (k : ℝ)) := by
      have hdiv : (j : ℝ) / (k : ℝ) ≤ (I.card : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hjI (le_of_lt hkpos)
      linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hppz
  have hsum :
      (#T : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - (j : ℝ) / (k : ℝ))) ≤ 1 := by
    calc
      (#T : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - (j : ℝ) / (k : ℝ)))
          = ∑ _σ ∈ T, (2 : ℝ) ^ (-((n : ℝ) - (j : ℝ) / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ T, ((PPZ.round φ) fun x ↦ some (σ x)).toReal :=
            Finset.sum_le_sum hprob
      _ ≤ 1 := by
            refine sum_pmf_toReal_le_one (PPZ.round φ) T (fun σ x ↦ some (σ x)) ?_
            intro σ₁ σ₂ h
            funext x
            exact Option.some.inj (congrFun h x)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hpos)
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
    Real.rpow_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Lower bound on the top fan-in of a $\Sigma_3^k$ circuit computing a Boolean function with `S`
accepting inputs that are $j$-isolated. -/
theorem sigma3k_topFanIn_ge_of_jIsolated {n k j : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (C : Sigma3KCircuit n k) (hC : ∀ x, C.eval x = f x) :
    let acc := Finset.univ.filter fun σ : Fin n → Bool ↦ f σ = true
    (#(acc.filter fun σ ↦ IsJIsolated acc j σ) : ℝ) /
        (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) ≤ (C.topFanIn : ℝ) := by
  intro acc
  set T := acc.filter fun σ ↦ IsJIsolated acc j σ
  have hcov : T ⊆ C.cnfs.toFinset.biUnion fun φ ↦
      (Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
        fun σ ↦ IsJIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) j σ := by
    intro σ hσ
    have hf : f σ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    have hiso : IsJIsolated acc j σ := (Finset.mem_filter.mp hσ).2
    have hCe : C.eval σ = true := by rw [hC σ, hf]
    rcases (C.eval_eq_true_iff σ).mp hCe with ⟨φ, hφC, hφσ⟩
    refine Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφC, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hφσ⟩, ?_⟩
    refine le_trans hiso (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, acc] at hi ⊢
    intro hφflip
    apply hi
    rw [← hC, C.eval_eq_true_iff]
    exact ⟨φ, hφC, hφflip⟩
  have hcard : (#T : ℝ) ≤ (C.topFanIn : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) := by
    have h1 : #T ≤ ∑ φ ∈ C.cnfs.toFinset,
        #((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsJIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) j σ) :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have h2 : (#T : ℝ) ≤ ∑ φ ∈ C.cnfs.toFinset,
        (#((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsJIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) j σ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ φ ∈ C.cnfs.toFinset,
        (#((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsJIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) j σ) : ℝ) ≤
        ∑ _φ ∈ C.cnfs.toFinset, (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun φ hφ ↦ ?_
      exact card_jIsolated_cnf_le hk φ (C.width_le φ (List.mem_toFinset.mp hφ))
    have h4 : (C.cnfs.toFinset.card : ℝ) ≤ (C.topFanIn : ℝ) := by
      exact_mod_cast List.toFinset_card_le C.cnfs
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    calc
      (#T : ℝ) ≤ ∑ _φ ∈ C.cnfs.toFinset, (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) :=
        le_trans h2 h3
      _ = (C.cnfs.toFinset.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.topFanIn : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 hpos
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr hcard

/-- Flipping any coordinate flips `parity n`. -/
private lemma parity_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity n (Function.update x i (!x i)) = !parity n x := by
  have h1 : parity n x = parityOn Finset.univ x := rfl
  have h2 : parity n (Function.update x i (!x i)) =
      parityOn Finset.univ (Function.update x i (!x i)) := rfl
  rw [h1, h2]
  have hsplit : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  rw [hsplit, parityOn_insert (Finset.notMem_erase i _),
    parityOn_insert (Finset.notMem_erase i _)]
  have hcong : parityOn (Finset.univ.erase i) (Function.update x i (!x i)) =
      parityOn (Finset.univ.erase i) x := by
    refine parityOn_congr fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ x
  rw [hcong, Function.update_self]
  cases x i <;> cases parityOn (Finset.univ.erase i) x <;> rfl

/-- For `n ≥ 1`, exactly `2 ^ (n - 1)` inputs have `parity n x = true`. -/
theorem card_parity_true {n : ℕ} (hn : 1 ≤ n) :
    #(Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = true) = 2 ^ (n - 1) := by
  let i0 : Fin n := ⟨0, hn⟩
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i0 (!x i0)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    funext j
    by_cases hj : j = i0
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hbij :
      #(Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = true) =
        #(Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = false) := by
    refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parity_update_not, hx]; rfl
    · intro x₁ _ x₂ _ h
      have := congrArg flip h
      simpa [hflip_inv] using this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [parity_update_not, hy]; rfl
  have hsum :
      #(Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = true) +
        #(Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = false) = 2 ^ n := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = true)
        (Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = false) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = true) ∪
          (Finset.univ.filter fun x : Fin n → Bool ↦ parity n x = false) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases parity n x <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

/-- **Paturi–Pudlák–Zane lower bound for parity**: any $\Sigma_3^k$ circuit ($k \ge 1$) computing
the $n$-bit parity function ($n \ge 1$) has top fan-in at least $2^{n / k - 1}$. -/
theorem sigma3k_parity_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (C : Sigma3KCircuit n k) (hC : ∀ x, C.eval x = parity n x) :
    (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - 1) ≤ (C.topFanIn : ℝ) := by
  have hbase := sigma3k_topFanIn_ge_of_jIsolated (j := n) hk (parity n) C hC
  have hall :
      ((Finset.univ.filter fun σ : Fin n → Bool ↦ parity n σ = true).filter
        fun σ ↦ IsJIsolated (Finset.univ.filter fun τ ↦ parity n τ = true) n σ) =
      Finset.univ.filter fun σ : Fin n → Bool ↦ parity n σ = true := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hσ
    change n ≤ #{i : Fin n | Function.update σ i (!σ i) ∉
      Finset.univ.filter fun τ ↦ parity n τ = true}
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ Function.update σ i (!σ i) ∉
        Finset.univ.filter fun τ ↦ parity n τ = true) = Finset.univ := by
      ext i
      simp [parity_update_not, hσ]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  dsimp only at hbase
  rw [hall, card_parity_true hn] at hbase
  have hnat : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [hnat] at hbase
  have hdiv :
      (2 : ℝ) ^ ((n : ℝ) - 1) / (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - 1) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hdiv] at hbase
  exact hbase

/-! ### Quantitative Distance-Isolated Coding Bounds -/

/-- Lower bound $\pi^2 / (6 k) \le \mu_k / (k - 1)$ for all $k \ge 2$. -/
theorem pi_sq_div_six_mul_le_mu_div {k : ℕ} (hk : 2 ≤ k) :
    Real.pi ^ 2 / (6 * (k : ℝ)) ≤ PPSZ.mu k / ((k : ℝ) - 1) := by
  rw [PPSZ.mu_div_eq_tsum hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hk)
  have hzeta_shift :
      HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h0
    exact h0
  have hscaled :
      HasSum (fun j : ℕ ↦ (1 : ℝ) / ((k : ℝ) * ((j : ℝ) + 1) ^ 2))
        (Real.pi ^ 2 / (6 * (k : ℝ))) := by
    have hmul := hzeta_shift.mul_left ((k : ℝ)⁻¹)
    have hfun : (fun j : ℕ ↦ (k : ℝ)⁻¹ * (1 / ((j : ℝ) + 1) ^ 2)) =
        fun j : ℕ ↦ 1 / ((k : ℝ) * ((j : ℝ) + 1) ^ 2) := by
      ext j; rw [← div_eq_inv_mul, div_div, mul_comm]
    have hval : (k : ℝ)⁻¹ * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / (6 * (k : ℝ)) := by
      rw [← div_eq_inv_mul, div_div, mul_comm]
    rw [hfun, hval] at hmul
    exact hmul
  have hsum_rhs : Summable (fun j : ℕ ↦
      1 / (((j : ℝ) + 1) * (((k : ℝ) - 1) * ((j : ℝ) + 1) + 1))) := by
    have h1 := (PPSZ.summable_mu hk).mul_left (((k : ℝ) - 1)⁻¹)
    have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    refine h1.congr fun j ↦ ?_
    field_simp [hk1]
  rw [← hscaled.tsum_eq]
  refine hscaled.summable.tsum_le_tsum (fun j ↦ ?_) hsum_rhs
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hdenom_pos : (0 : ℝ) < ((j : ℝ) + 1) * (((k : ℝ) - 1) * ((j : ℝ) + 1) + 1) := by
    have : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  have hdenom_le :
      ((j : ℝ) + 1) * (((k : ℝ) - 1) * ((j : ℝ) + 1) + 1) ≤ (k : ℝ) * ((j : ℝ) + 1) ^ 2 := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  exact one_div_le_one_div_of_le hdenom_pos hdenom_le

/-- Elementary AM-GM sum-of-powers inequality: $m^2 a^{m - 1} \le (\sum_{j < m} a^j)^2$ for
all $a \ge 0$ and $m \ge 1$. -/
private lemma sq_mul_pow_le_geom_sum_sq (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (m : ℝ) ^ 2 * a ^ (m - 1) ≤ (∑ j ∈ Finset.range m, a ^ j) ^ 2 := by
  have hpair : ∀ p q : ℕ, p + q = 2 * (m - 1) → 2 * a ^ (m - 1) ≤ a ^ p + a ^ q := by
    intro p q hpq
    rcases le_total p q with hle | hle
    · set r := m - 1 - p
      have hq : q = p + r * 2 := by omega
      have hmid : m - 1 = p + r := by omega
      have hid : a ^ p + a ^ q - 2 * a ^ (m - 1) = a ^ p * (1 - a ^ r) ^ 2 := by
        rw [hq, hmid, pow_add, pow_mul, pow_add]
        ring
      have hnn : 0 ≤ a ^ p * (1 - a ^ r) ^ 2 := by positivity
      linarith
    · set r := m - 1 - q
      have hp : p = q + r * 2 := by omega
      have hmid : m - 1 = q + r := by omega
      have hid : a ^ p + a ^ q - 2 * a ^ (m - 1) = a ^ q * (1 - a ^ r) ^ 2 := by
        rw [hp, hmid, pow_add, pow_mul, pow_add]
        ring
      have hnn : 0 ≤ a ^ q * (1 - a ^ r) ^ 2 := by positivity
      linarith
  have hrev : ∑ j ∈ Finset.range m, a ^ j = ∑ j ∈ Finset.range m, a ^ (m - 1 - j) := by
    rw [← Finset.sum_range_reflect (fun j ↦ a ^ j) m]
  have hsq :
      (∑ j ∈ Finset.range m, a ^ j) ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a ^ (i + (m - 1 - j)) := by
    rw [sq]
    conv_rhs =>
      arg 2; ext i; arg 2; ext j; rw [pow_add]
    rw [← Finset.sum_mul_sum, ← hrev]
  have hsq_swap :
      (∑ j ∈ Finset.range m, a ^ j) ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a ^ (j + (m - 1 - i)) := by
    rw [hsq, Finset.sum_comm]
  have h2 :
      2 * ((m : ℝ) ^ 2 * a ^ (m - 1)) ≤ 2 * (∑ j ∈ Finset.range m, a ^ j) ^ 2 := by
    calc
      2 * ((m : ℝ) ^ 2 * a ^ (m - 1))
          = ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (2 * a ^ (m - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (a ^ (i + (m - 1 - j)) + a ^ (j + (m - 1 - i))) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have hj' : j < m := Finset.mem_range.mp hj
          exact hpair _ _ (by omega)
      _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a ^ (i + (m - 1 - j))) +
            (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a ^ (j + (m - 1 - i))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ j ∈ Finset.range m, a ^ j) ^ 2 := by
          rw [← hsq, ← hsq_swap]; ring
  linarith

/-- Elementary polynomial inequality: $\sum_{j < m} (1 - a^j) \le (m - 1)(1 - a) \sum_{j < m} a^j$
for $a \in [0, 1]$ and $m \ge 1$. -/
private lemma sum_one_sub_pow_le (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ j ∈ Finset.range m, (1 - a ^ j) ≤
      ((m : ℝ) - 1) * (1 - a) * ∑ j ∈ Finset.range m, a ^ j := by
  have hterm : ∀ j ∈ Finset.range m,
      1 - a ^ j ≤ (1 - a) * ∑ i ∈ Finset.range m, a ^ i := by
    intro j hj
    have hgeom : 1 - a ^ j = (1 - a) * ∑ i ∈ Finset.range j, a ^ i := by
      have h := geom_sum_mul_neg a j
      linarith
    rw [hgeom]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_of_lt (Finset.mem_range.mp hj))) (fun _ _ _ ↦ by positivity)
  have hzero : 1 - a ^ 0 = 0 := by simp
  have hsplit : ∑ j ∈ Finset.range m, (1 - a ^ j) =
      ∑ j ∈ (Finset.range m).erase 0, (1 - a ^ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm), hzero, zero_add]
  rw [hsplit]
  calc
    ∑ j ∈ (Finset.range m).erase 0, (1 - a ^ j)
        ≤ ∑ _j ∈ (Finset.range m).erase 0, ((1 - a) * ∑ i ∈ Finset.range m, a ^ i) :=
          Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_of_mem_erase hj)
    _ = (((Finset.range m).erase 0).card : ℝ) * ((1 - a) * ∑ i ∈ Finset.range m, a ^ i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((m : ℝ) - 1) * (1 - a) * ∑ i ∈ Finset.range m, a ^ i := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range,
            Nat.cast_sub hm, Nat.cast_one]
          ring

/-- Pointwise convergence bound on $[r_c, 1]$ for `PPSZ.Q`:
$1 - Q_k(d, r) \le ((k - 1)(1 - r))^d$. -/
private lemma one_sub_Q_le {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr0 : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ r) (hr1 : r ≤ 1) (d : ℕ) :
    1 - PPSZ.Q k d r ≤ (((k : ℝ) - 1) * (1 - r)) ^ d := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hr_nonneg : 0 ≤ r := by
    have : (0 : ℝ) ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := div_nonneg (by linarith) (le_of_lt hm_pos)
    linarith
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_nonneg, hr1⟩
  induction d with
  | zero =>
    rw [PPSZ.Q_zero, sub_zero, pow_zero]
  | succ d ih =>
    rw [PPSZ.Q_succ]
    set q := PPSZ.Q k d r
    have hq0 : 0 ≤ q := PPSZ.Q_nonneg hr_mem
    have hq1 : q ≤ 1 := PPSZ.Q_le_one hr_mem
    have hrew : r + (1 - r) * q = 1 + (-(1 - r) * (1 - q)) := by ring
    have hbern : 1 + ((k - 1 : ℕ) : ℝ) * (-(1 - r) * (1 - q)) ≤
        (1 + (-(1 - r) * (1 - q))) ^ (k - 1) := by
      refine one_add_mul_le_pow ?_ (k - 1)
      have h1 : (1 - r) * (1 - q) ≤ 1 := by nlinarith
      linarith
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkcast] at hbern
    have hstep : 1 - (r + (1 - r) * q) ^ (k - 1) ≤ ((k : ℝ) - 1) * (1 - r) * (1 - q) := by
      rw [hrew]; linarith
    calc
      1 - (r + (1 - r) * q) ^ (k - 1) ≤ ((k : ℝ) - 1) * (1 - r) * (1 - q) := hstep
      _ ≤ ((k : ℝ) - 1) * (1 - r) * (((k : ℝ) - 1) * (1 - r)) ^ d :=
        mul_le_mul_of_nonneg_left ih (by nlinarith)
      _ = (((k : ℝ) - 1) * (1 - r)) ^ (d + 1) := by rw [pow_succ']

/-- Pointwise convergence bound on $[0, r_c)$ for `PPSZ.R k r - PPSZ.Q k d r`. -/
private lemma R_sub_Q_le_exp {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < ((k : ℝ) - 2) / ((k : ℝ) - 1)) (d : ℕ) :
    PPSZ.R k r - PPSZ.Q k d r ≤
      Real.exp (-(((d : ℝ) * ((k : ℝ) - 1) / 2) *
        (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmcast : (m : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hr1 : r ≤ 1 := by
    have : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hR_lt : PPSZ.R k r < 1 := PPSZ.R_lt_one hk hr0 hr
  have hR_nonneg : 0 ≤ PPSZ.R k r := (PPSZ.R_mem_Icc hr_mem).1
  set a : ℝ := r + (1 - r) * PPSZ.R k r
  have ha_pow : a ^ m = PPSZ.R k r := PPSZ.R_eq hr_mem
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith
  have ha1 : a < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ a ^ m := one_le_pow₀ h
    linarith
  set S : ℝ := ∑ j ∈ Finset.range m, a ^ j
  have hS_pos : 0 < S := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm1
    have hle : a ^ 0 ≤ S := Finset.single_le_sum (f := fun j ↦ a ^ j)
      (fun j _ ↦ by positivity) h0
    simpa using lt_of_lt_of_le zero_lt_one hle
  have h1rS : (1 - r) * S = 1 := by
    have hgeom : (1 - a) * S = 1 - a ^ m := by
      have h := geom_sum_mul_neg a m
      linarith
    have hrel : (1 - r) * (1 - a ^ m) = 1 - a := by
      rw [ha_pow]; dsimp [a]; ring
    have h1a : 0 < 1 - a := by linarith
    nlinarith
  set lam : ℝ := (m : ℝ) * a ^ (m - 1) * (1 - r)
  have hlam_nonneg : 0 ≤ lam := by dsimp [lam]; positivity
  -- Step 1: R - Q k d r ≤ lam ^ d by induction on d
  have hRQ_lam : ∀ t : ℕ, PPSZ.R k r - PPSZ.Q k t r ≤ lam ^ t := by
    intro t
    induction t with
    | zero =>
      rw [PPSZ.Q_zero, sub_zero, pow_zero]
      exact le_of_lt hR_lt
    | succ t ih =>
      rw [PPSZ.Q_succ]
      set b : ℝ := r + (1 - r) * PPSZ.Q k t r
      have hQt_le_R : PPSZ.Q k t r ≤ PPSZ.R k r := by
        have hbdd : BddAbove (Set.range fun j ↦ PPSZ.Q k j r) :=
          ⟨1, by rintro _ ⟨j, rfl⟩; exact PPSZ.Q_le_one hr_mem⟩
        exact le_ciSup hbdd t
      have hb0 : 0 ≤ b := by
        have := PPSZ.Q_nonneg (k := k) (d := t) hr_mem
        dsimp [b]; nlinarith
      have hba : b ≤ a := by dsimp [a, b]; nlinarith
      have hdiff : a ^ m - b ^ m =
          (a - b) * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
        have h := geom_sum₂_mul a b m
        linarith
      have hsum_le : ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) ≤ (m : ℝ) * a ^ (m - 1) := by
        calc
          ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)
              ≤ ∑ _j ∈ Finset.range m, a ^ (m - 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj' : j < m := Finset.mem_range.mp hj
                calc
                  a ^ j * b ^ (m - 1 - j) ≤ a ^ j * a ^ (m - 1 - j) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba _) (by positivity)
                  _ = a ^ (j + (m - 1 - j)) := (pow_add a j (m - 1 - j)).symm
                  _ = a ^ (m - 1) := by congr 1; omega
          _ = (m : ℝ) * a ^ (m - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hab : a - b = (1 - r) * (PPSZ.R k r - PPSZ.Q k t r) := by dsimp [a, b]; ring
      have hab_nn : 0 ≤ a - b := by linarith
      calc
        PPSZ.R k r - b ^ m = a ^ m - b ^ m := by rw [ha_pow]
        _ = (a - b) * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := hdiff
        _ ≤ (a - b) * ((m : ℝ) * a ^ (m - 1)) := mul_le_mul_of_nonneg_left hsum_le hab_nn
        _ = lam * (PPSZ.R k r - PPSZ.Q k t r) := by rw [hab]; dsimp [lam]; ring
        _ ≤ lam * lam ^ t := mul_le_mul_of_nonneg_left ih hlam_nonneg
        _ = lam ^ (t + 1) := by rw [pow_succ']
  -- Step 2: lam ^ 2 ≤ a ^ (m - 1)
  have hlam_sq : lam ^ 2 ≤ a ^ (m - 1) := by
    have h1 := sq_mul_pow_le_geom_sum_sq m hm1 ha0
    have hlamS : lam * S = (m : ℝ) * a ^ (m - 1) := by
      dsimp [lam]; calc
        (m : ℝ) * a ^ (m - 1) * (1 - r) * S = (m : ℝ) * a ^ (m - 1) * ((1 - r) * S) := by ring
        _ = (m : ℝ) * a ^ (m - 1) := by rw [h1rS, mul_one]
    have hmul : (lam * S) ^ 2 ≤ a ^ (m - 1) * S ^ 2 := by
      rw [hlamS, mul_pow]
      calc
        (m : ℝ) ^ 2 * (a ^ (m - 1)) ^ 2 = ((m : ℝ) ^ 2 * a ^ (m - 1)) * a ^ (m - 1) := by ring
        _ ≤ S ^ 2 * a ^ (m - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = a ^ (m - 1) * S ^ 2 := mul_comm _ _
    rw [mul_pow] at hmul
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hS_pos)
  -- Step 3: m * (r_c - r) ≤ (m - 1) * (1 - a)
  have hrc_bound : (m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r) ≤ ((m : ℝ) - 1) * (1 - a) := by
    have h1 := sum_one_sub_pow_le m hm1 ha0 (le_of_lt ha1)
    have hLHS : ∑ j ∈ Finset.range m, (1 - a ^ j) = (m : ℝ) - S := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hLHS] at h1
    have hrc_eq : (m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r) = (m : ℝ) * (1 - r) - 1 := by
      rw [← hmcast]
      have hkm : (k : ℝ) - 2 = (m : ℝ) - 1 := by linarith
      rw [hkm]
      field_simp [ne_of_gt hm_pos]
      ring
    rw [hrc_eq]
    have hmul : ((m : ℝ) * (1 - r) - 1) * S = (m : ℝ) - S := by
      calc
        ((m : ℝ) * (1 - r) - 1) * S = (m : ℝ) * ((1 - r) * S) - S := by ring
        _ = (m : ℝ) - S := by rw [h1rS, mul_one]
    have hle : ((m : ℝ) * (1 - r) - 1) * S ≤ (((m : ℝ) - 1) * (1 - a)) * S := by
      rw [hmul]; exact h1
    exact le_of_mul_le_mul_right hle hS_pos
  -- Step 4: lam ^ 2 ≤ exp (-(m * (r_c - r)))
  have hlam_sq_exp :
      lam ^ 2 ≤ Real.exp (-((m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
    have ha_exp : a ≤ Real.exp (-(1 - a)) := by
      have h := Real.add_one_le_exp (a - 1)
      have heq : a - 1 = -(1 - a) := by ring
      rw [heq] at h
      linarith
    have hpow_exp : a ^ (m - 1) ≤ Real.exp (-(((m : ℝ) - 1) * (1 - a))) := by
      calc
        a ^ (m - 1) ≤ (Real.exp (-(1 - a))) ^ (m - 1) := pow_le_pow_left₀ ha0 ha_exp _
        _ = Real.exp (((m - 1 : ℕ) : ℝ) * (-(1 - a))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-(((m : ℝ) - 1) * (1 - a))) := by
            congr 1
            rw [Nat.cast_sub hm1, Nat.cast_one]
            ring
    exact le_trans hlam_sq (le_trans hpow_exp (Real.exp_le_exp.mpr (by linarith)))
  -- Step 5: raise to d and take square root
  have hpow_sq :
      (lam ^ d) ^ 2 ≤
        (Real.exp (-(((d : ℝ) * ((k : ℝ) - 1) / 2) *
          (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))) ^ 2 := by
    calc
      (lam ^ d) ^ 2 = (lam ^ 2) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]
      _ ≤ (Real.exp (-((m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))) ^ d :=
            pow_le_pow_left₀ (sq_nonneg lam) hlam_sq_exp d
      _ = Real.exp ((d : ℝ) * (-((m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))) :=
            (Real.exp_natCast_mul _ _).symm
      _ = (Real.exp (-(((d : ℝ) * ((k : ℝ) - 1) / 2) *
            (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))) ^ 2 := by
            rw [← Real.exp_natCast_mul, hmcast]
            congr 1; push_cast; ring
  have hlam_d_exp :
      lam ^ d ≤ Real.exp (-(((d : ℝ) * ((k : ℝ) - 1) / 2) *
        (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
    nlinarith [pow_nonneg hlam_nonneg d,
      Real.exp_pos (-(((d : ℝ) * ((k : ℝ) - 1) / 2) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))]
  exact le_trans (hRQ_lam d) hlam_d_exp

/-- Exact value of `PPSZ.Q 2 d r`. -/
private lemma Q_two (d : ℕ) (r : ℝ) : PPSZ.Q 2 d r = 1 - (1 - r) ^ d := by
  induction d with
  | zero => simp [PPSZ.Q_zero]
  | succ d ih =>
    rw [PPSZ.Q_succ, ih]
    simp only [Nat.reduceSub, pow_one]
    ring

/-- Exact value `PPSZ.mu 2 / (2 - 1) = 1`. -/
private lemma mu_two_div : PPSZ.mu 2 / ((2 : ℝ) - 1) = 1 := by
  have hint := PPSZ.integral_R (le_refl 2)
  norm_num at hint
  rw [show PPSZ.mu 2 / ((2 : ℝ) - 1) = PPSZ.mu 2 by ring, ← hint]
  have hR2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, r ≠ 0 → PPSZ.R 2 r = 1 := by
    intro r hr hr0
    have hlim := PPSZ.tendsto_Q (k := 2) hr
    have hlim2 : Filter.Tendsto (fun d ↦ 1 - (1 - r) ^ d) Filter.atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hr.2]) ?_
      have : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      linarith
    have heq : (fun d ↦ PPSZ.Q 2 d r) = (fun d ↦ 1 - (1 - r) ^ d) := funext fun d ↦ Q_two d r
    rw [heq] at hlim
    rw [sub_zero] at hlim2
    exact tendsto_nhds_unique hlim hlim2
  have hcongr : ∫ r in (0 : ℝ)..1, PPSZ.R 2 r = ∫ _r in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r ∂MeasureTheory.volume, r ≠ (0 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with r hr0 hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    exact hR2 r ⟨le_of_lt hr.1, hr.2⟩ hr0
  rw [hcongr]
  simp

/-- Quantitative convergence rate for the PPSZ forcing probability:
$\mu_k / (k - 1) - \bar{q}_k(d) \le 6 / (d k)$ for all $k \ge 2$ and $d \ge 1$. -/
theorem mu_div_sub_qbar_le {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    PPSZ.mu k / ((k : ℝ) - 1) - PPSZ.qbar k d ≤ 6 / ((d : ℝ) * (k : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hk)
  by_cases hk2 : k = 2
  · subst hk2
    have hqbar2 : PPSZ.qbar 2 d = 1 - 1 / ((d : ℝ) + 1) := by
      change ∫ r in (0 : ℝ)..1, PPSZ.Q 2 d r = 1 - 1 / ((d : ℝ) + 1)
      have hfun : (fun r ↦ PPSZ.Q 2 d r) = fun r ↦ 1 - (1 - r) ^ d := funext (Q_two d)
      have hint_pow : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ d) MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const hint_pow]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hpow_int : ∫ r in (0 : ℝ)..1, (1 - r) ^ d = 1 / ((d : ℝ) + 1) := by
        have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ (d + 1) / ((d : ℝ) + 1))) ((1 - r) ^ d) r := by
          intro r _
          have h0 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) r := (hasDerivAt_id r).const_sub 1
          have h1 := ((h0.pow (d + 1)).div_const ((d : ℝ) + 1)).neg
          convert h1 using 1
          push_cast; field_simp [ne_of_gt hd1_pos]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pow]
        simp [zero_pow (Nat.succ_ne_zero d)]
      rw [hpow_int]
    have hmu2 : PPSZ.mu 2 = 1 := by
      have h := mu_two_div
      norm_num at h
      exact h
    calc
      PPSZ.mu 2 / (((2 : ℕ) : ℝ) - 1) - PPSZ.qbar 2 d
          = 1 / ((d : ℝ) + 1) := by norm_num only; rw [hmu2, hqbar2]; ring
      _ ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd_pos (by linarith)
      _ ≤ 6 / ((d : ℝ) * ((2 : ℕ) : ℝ)) := by
          norm_num only
          rw [div_le_div_iff₀ hd_pos (by positivity)]
          linarith
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    set rc : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
    have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hrc0 : 0 ≤ rc := div_nonneg (by linarith) (le_of_lt hm_pos)
    have hrc1 : rc ≤ 1 := by
      dsimp [rc]; rw [div_le_one hm_pos]; linarith
    have hint_R : IntervalIntegrable (PPSZ.R k) MeasureTheory.volume 0 1 :=
      (PPSZ.continuousOn_R hk3).intervalIntegrable_of_Icc zero_le_one
    have hint_Q : IntervalIntegrable (PPSZ.Q k d) MeasureTheory.volume 0 1 :=
      (PPSZ.continuous_Q k d).intervalIntegrable 0 1
    have hsub_int : IntervalIntegrable (fun r ↦ PPSZ.R k r - PPSZ.Q k d r)
        MeasureTheory.volume 0 1 := hint_R.sub hint_Q
    have h0rc_sub : Set.uIcc (0 : ℝ) rc ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hrc0, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (le_refl 0) hrc1
    have hrc1_sub : Set.uIcc rc (1 : ℝ) ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hrc1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hrc0 (le_refl 1)
    have hint_0rc : IntervalIntegrable (fun r ↦ PPSZ.R k r - PPSZ.Q k d r)
        MeasureTheory.volume 0 rc := hsub_int.mono_set h0rc_sub
    have hint_rc1 : IntervalIntegrable (fun r ↦ PPSZ.R k r - PPSZ.Q k d r)
        MeasureTheory.volume rc 1 := hsub_int.mono_set hrc1_sub
    have hdiff_eq :
        PPSZ.mu k / ((k : ℝ) - 1) - PPSZ.qbar k d =
          (∫ r in (0 : ℝ)..rc, (PPSZ.R k r - PPSZ.Q k d r)) +
            (∫ r in rc..1, (PPSZ.R k r - PPSZ.Q k d r)) := by
      rw [← PPSZ.integral_R hk]
      change (∫ r in (0 : ℝ)..1, PPSZ.R k r) - (∫ r in (0 : ℝ)..1, PPSZ.Q k d r) = _
      rw [← intervalIntegral.integral_sub hint_R hint_Q]
      exact (intervalIntegral.integral_add_adjacent_intervals hint_0rc hint_rc1).symm
    -- Part A: integral on [0, rc]
    set c : ℝ := (d : ℝ) * ((k : ℝ) - 1) / 2
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hpartA : ∫ r in (0 : ℝ)..rc, (PPSZ.R k r - PPSZ.Q k d r) ≤
        2 / ((d : ℝ) * ((k : ℝ) - 1)) := by
      have hint_rhs : IntervalIntegrable (fun r ↦ Real.exp (-(c * (rc - r))))
          MeasureTheory.volume 0 rc := by
        refine Continuous.intervalIntegrable ?_ 0 rc
        fun_prop
      have hle : ∫ r in (0 : ℝ)..rc, (PPSZ.R k r - PPSZ.Q k d r) ≤
          ∫ r in (0 : ℝ)..rc, Real.exp (-(c * (rc - r))) := by
        refine intervalIntegral.integral_mono_ae_restrict hrc0 hint_0rc hint_rhs ?_
        have hne : ∀ᵐ r ∂MeasureTheory.volume, r ≠ rc := by
          rw [MeasureTheory.ae_iff]; simp
        filter_upwards [MeasureTheory.ae_restrict_of_ae hne,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with r hrne hrIcc
        have hrlt : r < rc := lt_of_le_of_ne hrIcc.2 hrne
        exact R_sub_Q_le_exp hk3 hrIcc.1 hrlt d
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) rc,
          HasDerivAt (fun x ↦ c⁻¹ * Real.exp (-(c * (rc - x)))) (Real.exp (-(c * (rc - r)))) r := by
        intro r _
        have h1 : HasDerivAt (fun x : ℝ ↦ -(c * (rc - x))) c r := by
          have h0 : HasDerivAt (fun x : ℝ ↦ c * x - c * rc) c r := by
            simpa using ((hasDerivAt_id r).const_mul c).sub_const (c * rc)
          convert h0 using 1; ext x; ring
        have h2 : HasDerivAt (fun x ↦ Real.exp (-(c * (rc - x))))
            (Real.exp (-(c * (rc - r))) * c) r := h1.exp
        have h3 := h2.const_mul c⁻¹
        convert h3 using 1
        field_simp [ne_of_gt hc_pos]
      have heval : ∫ r in (0 : ℝ)..rc, Real.exp (-(c * (rc - r))) =
          c⁻¹ * (1 - Real.exp (-(c * rc))) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
        simp [sub_self, Real.exp_zero, mul_sub]
      have hbound : c⁻¹ * (1 - Real.exp (-(c * rc))) ≤ 2 / ((d : ℝ) * ((k : ℝ) - 1)) := by
        have hexp_pos : 0 < Real.exp (-(c * rc)) := Real.exp_pos _
        have h1 : c⁻¹ * (1 - Real.exp (-(c * rc))) ≤ c⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hc_pos))
        have h2 : c⁻¹ * 1 = 2 / ((d : ℝ) * ((k : ℝ) - 1)) := by
          dsimp [c]; field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]
        linarith
      exact le_trans hle (by rw [heval]; exact hbound)
    -- Part B: integral on [rc, 1]
    have hpartB : ∫ r in rc..1, (PPSZ.R k r - PPSZ.Q k d r) ≤ 1 / ((d : ℝ) * ((k : ℝ) - 1)) := by
      have hint_rhs : IntervalIntegrable (fun r ↦ (((k : ℝ) - 1) * (1 - r)) ^ d)
          MeasureTheory.volume rc 1 := by
        refine Continuous.intervalIntegrable ?_ rc 1
        fun_prop
      have hle : ∫ r in rc..1, (PPSZ.R k r - PPSZ.Q k d r) ≤
          ∫ r in rc..1, (((k : ℝ) - 1) * (1 - r)) ^ d := by
        refine intervalIntegral.integral_mono_on hrc1 hint_rc1 hint_rhs fun r hr ↦ ?_
        rw [PPSZ.R_eq_one hk3 hr.1 hr.2]
        exact one_sub_Q_le hk3 hr.1 hr.2 d
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      have hderiv : ∀ r ∈ Set.uIcc rc 1,
          HasDerivAt (fun x ↦ -((((k : ℝ) - 1) * (1 - x)) ^ (d + 1) /
              (((k : ℝ) - 1) * ((d : ℝ) + 1))))
            ((((k : ℝ) - 1) * (1 - r)) ^ d) r := by
        intro r _
        have h1 : HasDerivAt (fun x : ℝ ↦ ((k : ℝ) - 1) * (1 - x)) (-((k : ℝ) - 1)) r := by
          have h0 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) r := (hasDerivAt_id r).const_sub 1
          simpa using h0.const_mul ((k : ℝ) - 1)
        have h2 := h1.pow (d + 1)
        have h3 := (h2.div_const (((k : ℝ) - 1) * ((d : ℝ) + 1))).neg
        convert h3 using 1
        push_cast
        field_simp [ne_of_gt hm_pos, ne_of_gt hd1_pos]
      have heval : ∫ r in rc..1, (((k : ℝ) - 1) * (1 - r)) ^ d =
          1 / (((k : ℝ) - 1) * ((d : ℝ) + 1)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
        have hrc_val : ((k : ℝ) - 1) * (1 - rc) = 1 := by
          dsimp [rc]; field_simp [ne_of_gt hm_pos]; ring
        rw [sub_self, mul_zero, zero_pow (Nat.succ_ne_zero d), zero_div, neg_zero, zero_sub,
          neg_neg, hrc_val, one_pow]
      have hbound : 1 / (((k : ℝ) - 1) * ((d : ℝ) + 1)) ≤ 1 / ((d : ℝ) * ((k : ℝ) - 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      exact le_trans hle (by rw [heval]; exact hbound)
    have hsum : PPSZ.mu k / ((k : ℝ) - 1) - PPSZ.qbar k d ≤
        3 / ((d : ℝ) * ((k : ℝ) - 1)) := by
      have : 2 / ((d : ℝ) * ((k : ℝ) - 1)) + 1 / ((d : ℝ) * ((k : ℝ) - 1)) =
          3 / ((d : ℝ) * ((k : ℝ) - 1)) := by ring
      rw [hdiff_eq]; linarith
    have hk_half : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
    calc
      PPSZ.mu k / ((k : ℝ) - 1) - PPSZ.qbar k d ≤ 3 / ((d : ℝ) * ((k : ℝ) - 1)) := hsum
      _ ≤ 6 / ((d : ℝ) * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

/-- Combined quantitative lower bound on `PPSZ.qbar k d`. -/
theorem pi_sq_sub_le_qbar {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    Real.pi ^ 2 / (6 * (k : ℝ)) - 6 / ((d : ℝ) * (k : ℝ)) ≤ PPSZ.qbar k d := by
  linarith [pi_sq_div_six_mul_le_mu_div hk, mu_div_sub_qbar_le hk hd]

/-- **Paturi–Pudlák–Saks–Zane Distance-Isolated Coding Lemma**: for $k \ge 2$ and
$\Delta \ge 1$, the number of satisfying assignments of an $n$-variate $k$-CNF at pairwise Hamming
distance at least $\Delta$ from all other satisfying assignments is at most
$2^{(1 - \pi^2 / (6 k) + 12 / (\Delta k)) n}$. -/
theorem card_distIsolated_cnf_le {n k Δ : ℕ} (hk : 2 ≤ k) (hΔ : 1 ≤ Δ) (φ : CNF (Fin n))
    (hlen : ∀ c ∈ φ, c.length ≤ k) :
    let sat := Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true
    (#(sat.filter fun σ ↦ IsDistIsolated sat Δ σ) : ℝ) ≤
      (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) := by
  intro sat
  set T := sat.filter fun σ ↦ IsDistIsolated sat Δ σ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hk)
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    simp only [Nat.cast_one]
    have hcard : (#T : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      have h1 : #T ≤ 2 ^ n := by
        calc
          #T ≤ #(Finset.univ : Finset (Fin n → Bool)) := Finset.card_le_univ T
          _ = 2 ^ n := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h1R : (#T : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h1
      simpa [Real.rpow_natCast] using h1R
    have hpi : Real.pi ^ 2 / 6 < 12 := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      nlinarith
    have hexp :
        (n : ℝ) ≤ (1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / (1 * (k : ℝ))) * (n : ℝ) := by
      have hcoeff : (1 : ℝ) ≤ 1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / (1 * (k : ℝ)) := by
        have hpos : 0 < (12 - Real.pi ^ 2 / 6) / (k : ℝ) := div_pos (by linarith) hk_pos
        have heq : 1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / (1 * (k : ℝ)) =
            1 + (12 - Real.pi ^ 2 / 6) / (k : ℝ) := by field_simp [ne_of_gt hk_pos]; ring
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_trans hcard (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  · have hΔ2 : 2 ≤ Δ := by omega
    set h : ℕ := Δ - 1
    have hh1 : 1 ≤ h := by omega
    set w : ℕ := ∑ i ∈ Finset.range h, (k - 1) ^ i
    have hprob : ∀ σ ∈ T,
        (2 : ℝ) ^ (-((1 - PPSZ.qbar k h) * (n : ℝ))) ≤
          ((PPSZ.round φ w) fun x ↦ some (σ x)).toReal := by
      intro σ hσ
      have hsat : φ.eval σ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have hdist : IsDistIsolated sat Δ σ := (Finset.mem_filter.mp hσ).2
      have hiso : PPSZ.IsIsolated φ σ h := by
        intro D hDne hDle hflip
        have hmem : BitString.flipOn D σ ∈ sat :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip⟩
        have hne : BitString.flipOn D σ ≠ σ := by
          rcases hDne with ⟨i, hi⟩
          intro heq
          have hval := congrFun heq i
          simp [BitString.flipOn, hi] at hval
        have hhd_ge := hdist _ hmem hne
        have hhd_eq : hammingDist σ (BitString.flipOn D σ) = D.card := by
          rw [hammingDist]
          congr 1
          ext i
          by_cases hi : i ∈ D <;> simp [BitString.flipOn, hi]
        omega
      exact PPSZ.round_success_of_isolated hsat hiso hlen (le_refl w)
    have hsum : (#T : ℝ) * (2 : ℝ) ^ (-((1 - PPSZ.qbar k h) * (n : ℝ))) ≤ 1 := by
      calc
        (#T : ℝ) * (2 : ℝ) ^ (-((1 - PPSZ.qbar k h) * (n : ℝ)))
            = ∑ _σ ∈ T, (2 : ℝ) ^ (-((1 - PPSZ.qbar k h) * (n : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ T, ((PPSZ.round φ w) fun x ↦ some (σ x)).toReal :=
              Finset.sum_le_sum hprob
        _ ≤ 1 := by
              refine sum_pmf_toReal_le_one (PPSZ.round φ w) T (fun σ x ↦ some (σ x)) ?_
              intro σ₁ σ₂ h_eq
              funext x
              exact Option.some.inj (congrFun h_eq x)
    have hT_le : (#T : ℝ) ≤ (2 : ℝ) ^ ((1 - PPSZ.qbar k h) * (n : ℝ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - PPSZ.qbar k h) * (n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hpos)
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, mul_one, one_mul] at hmul
      exact hmul
    have hqbound := pi_sq_sub_le_qbar hk hh1
    have hΔ_half : (Δ : ℝ) ≤ 2 * (h : ℝ) := by
      have : Δ ≤ 2 * h := by omega
      exact_mod_cast this
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have h612 : 6 / ((h : ℝ) * (k : ℝ)) ≤ 12 / ((Δ : ℝ) * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp :
        (1 - PPSZ.qbar k h) * (n : ℝ) ≤
          (1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_trans hT_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-- **PPSZ lower bound for error-correcting codes**: if $f$ is the characteristic function of a
code of minimum distance $\Delta \ge 1$ accepting $S$ inputs, then any $\Sigma_3^k$ circuit
($k \ge 2$) computing $f$ has top fan-in at least
$S / 2^{(1 - \pi^2 / (6 k) + 12 / (\Delta k)) n}$. -/
theorem sigma3k_code_lower_bound {n k Δ : ℕ} (hk : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (f : (Fin n → Bool) → Bool)
    (hcode : ∀ x y, f x = true → f y = true → x ≠ y → Δ ≤ hammingDist x y)
    (C : Sigma3KCircuit n k) (hC : ∀ x, C.eval x = f x) :
    (#(Finset.univ.filter fun σ : Fin n → Bool ↦ f σ = true) : ℝ) /
        (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) ≤
      (C.topFanIn : ℝ) := by
  set acc := Finset.univ.filter fun σ : Fin n → Bool ↦ f σ = true
  have hcov : acc ⊆ C.cnfs.toFinset.biUnion fun φ ↦
      (Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
        fun σ ↦ IsDistIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) Δ σ := by
    intro σ hσ
    have hf : f σ = true := (Finset.mem_filter.mp hσ).2
    have hCe : C.eval σ = true := by rw [hC σ, hf]
    rcases (C.eval_eq_true_iff σ).mp hCe with ⟨φ, hφC, hφσ⟩
    refine Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφC, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hφσ⟩, ?_⟩
    intro τ hτ hne
    have hφτ : φ.eval τ = true := (Finset.mem_filter.mp hτ).2
    have hfτ : f τ = true := by
      rw [← hC τ, C.eval_eq_true_iff]
      exact ⟨φ, hφC, hφτ⟩
    exact hcode σ τ hf hfτ hne.symm
  have hcard :
      (#acc : ℝ) ≤ (C.topFanIn : ℝ) *
        (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) := by
    have h1 : #acc ≤ ∑ φ ∈ C.cnfs.toFinset,
        #((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsDistIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) Δ σ) :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have h2 : (#acc : ℝ) ≤ ∑ φ ∈ C.cnfs.toFinset,
        (#((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsDistIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) Δ σ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ φ ∈ C.cnfs.toFinset,
        (#((Finset.univ.filter fun σ : Fin n → Bool ↦ φ.eval σ = true).filter
          fun σ ↦ IsDistIsolated (Finset.univ.filter fun τ ↦ φ.eval τ = true) Δ σ) : ℝ) ≤
        ∑ _φ ∈ C.cnfs.toFinset,
          (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) := by
      refine Finset.sum_le_sum fun φ hφ ↦ ?_
      exact card_distIsolated_cnf_le hk hΔ φ (C.width_le φ (List.mem_toFinset.mp hφ))
    have h4 : (C.cnfs.toFinset.card : ℝ) ≤ (C.topFanIn : ℝ) := by
      exact_mod_cast List.toFinset_card_le C.cnfs
    have hpos : (0 : ℝ) ≤
        (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    calc
      (#acc : ℝ) ≤ ∑ _φ ∈ C.cnfs.toFinset,
          (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) :=
        le_trans h2 h3
      _ = (C.cnfs.toFinset.card : ℝ) *
          (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.topFanIn : ℝ) *
          (2 : ℝ) ^ ((1 - Real.pi ^ 2 / (6 * (k : ℝ)) + 12 / ((Δ : ℝ) * (k : ℝ))) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 hpos
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr hcard

end Cslib.BooleanFunction

end
