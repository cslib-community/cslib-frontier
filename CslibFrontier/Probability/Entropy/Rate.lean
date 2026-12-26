/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product.Split
public import Mathlib.Analysis.Subadditive
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Pi
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The entropy rate of a stationary source

A stationary source over a finite alphabet is presented by the laws of its finite blocks: the law
of the first `n` letters is `S.block n`. Dropping the last letter of a block of length `n + 1`
gives the law of length `n` (consistency), and so does dropping the first letter (stationarity).
Every window of `n` consecutive letters then has the law `S.block n`, which is stationarity of
the process `X₁, X₂, …` in the sense of [Cover and Thomas, §4.1, (4.1)][CoverThomas2006]. The
alphabet is finite, so every block entropy is finite; Cover and Thomas allow any discrete
alphabet.

The entropy of the next letter given the past, `H(Xₙ₊₁ | X₁ … Xₙ)`, decreases in `n`, and both it
and `H(X₁ … Xₙ) / n` converge to the same limit, the entropy rate
[Cover and Thomas, Theorems 4.2.1 and 4.2.2, p. 75][CoverThomas2006]. Cover and Thomas obtain the
limit of `H(X₁ … Xₙ) / n` from that of the conditional entropies by Cesàro averaging. Here the
block entropies are subadditive, so Fekete's lemma gives the limit of `H(X₁ … Xₙ) / n` directly,
and Cesàro averaging of the chain rule then identifies it with the limit of the conditional
entropies.

## Main definitions

* `Cslib.Probability.StationarySource`: consistent, shift-invariant laws of finite blocks.
* `Cslib.Probability.StationarySource.entropyRate`: `lim H(X₁ … Xₙ) / n`, in bits per letter.
* `Cslib.Probability.StationarySource.nextLetterEntropy`: `H(Xₙ₊₁ | X₁ … Xₙ)`.
* `Cslib.Probability.StationarySource.iid`: independent letters with a common law.

## Main results

* `Cslib.Probability.StationarySource.map_window`: every window has the law of the first block.
* `Cslib.Probability.StationarySource.entropy_block_add_le`: block entropy is subadditive.
* `Cslib.Probability.StationarySource.tendsto_entropy_block_div`: `H(X₁ … Xₙ) / n` converges to
  the entropy rate.
* `Cslib.Probability.StationarySource.nextLetterEntropy_antitone` and
  `.tendsto_nextLetterEntropy`: the conditional entropy of the next letter decreases to the
  entropy rate.
* `Cslib.Probability.StationarySource.entropyRate_le_logb_card`: at most `log₂ |α|`.
* `Cslib.Probability.StationarySource.entropyRate_iid`: an i.i.d. source has the entropy of one
  letter.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §4.2, pp. 74–76.
-/

public section

open Filter Topology Cslib.Probability.PMF

namespace Cslib.Probability

/-- A stationary source over the alphabet `α`, given by the laws of its finite blocks. Dropping
the last letter (consistency) or the first letter (stationarity) of a block of length `n + 1`
gives the law of the blocks of length `n`. -/
@[ext] structure StationarySource (α : Type*) where
  /-- The law of the first `n` letters. -/
  block : (n : ℕ) → PMF (Fin n → α)
  /-- Consistency: forgetting the last letter gives the law of the shorter block. -/
  map_init (n : ℕ) : (block (n + 1)).map Fin.init = block n
  /-- Stationarity: forgetting the first letter gives the law of the shorter block. -/
  map_tail (n : ℕ) : (block (n + 1)).map Fin.tail = block n

namespace StationarySource

variable {α : Type*} (S : StationarySource α)

/-- Every window of `n` consecutive letters, at positions `k, …, k + n - 1` of a block of length
`N`, has the law of the first `n` letters. -/
theorem map_window {k n N : ℕ} (h : k + n ≤ N) :
    (S.block N).map (fun x => x ∘ Fin.castLE h ∘ Fin.natAdd k) = S.block n := by
  induction N generalizing k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ n = 0 := by omega
    rw [show (fun x : Fin 0 → α => x ∘ Fin.castLE h ∘ Fin.natAdd 0) = id from
      funext fun _ => funext fun i => i.elim0, PMF.map_id]
  | succ N ih =>
    by_cases hN : k + n ≤ N
    · rw [show (fun x : Fin (N + 1) → α => x ∘ Fin.castLE h ∘ Fin.natAdd k) =
          (fun x => x ∘ Fin.castLE hN ∘ Fin.natAdd k) ∘ Fin.init from rfl, ← PMF.map_comp,
        S.map_init, ih hN]
    · cases k with
      | zero =>
        obtain rfl : n = N + 1 := by omega
        rw [show (fun x : Fin (N + 1) → α => x ∘ Fin.castLE h ∘ Fin.natAdd 0) = id from
          funext fun x => funext fun i =>
          congrArg x (Fin.ext (Nat.zero_add _)), PMF.map_id]
      | succ k =>
        have hk : k + n ≤ N := by omega
        rw [show (fun x : Fin (N + 1) → α => x ∘ Fin.castLE h ∘ Fin.natAdd (k + 1)) =
            (fun x => x ∘ Fin.castLE hk ∘ Fin.natAdd k) ∘ Fin.tail from
          funext fun x => funext fun i => congrArg x (Fin.ext (by
            simp only [Function.comp_apply, Fin.val_castLE, Fin.val_natAdd, Fin.val_succ]; omega)),
          ← PMF.map_comp, S.map_tail, ih hk]

variable [Finite α]

/-- The empty block carries no entropy. -/
@[simp] theorem entropy_block_zero : entropy (S.block 0) = 0 :=
  entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ => funext fun i => i.elim0

/-- **Subadditivity of block entropy**: `H(X₁ … Xₘ₊ₙ) ≤ H(X₁ … Xₘ) + H(X₁ … Xₙ)`. -/
theorem entropy_block_add_le (m n : ℕ) :
    entropy (S.block (m + n)) ≤ entropy (S.block m) + entropy (S.block n) := by
  let split : (Fin (m + n) → α) → (Fin m → α) × (Fin n → α) :=
    fun x => (x ∘ Fin.castLE (by omega) ∘ Fin.natAdd 0, x ∘ Fin.castLE le_rfl ∘ Fin.natAdd m)
  have hinj : Function.Injective split := by
    intro x y hxy
    funext j
    by_cases hj : (j : ℕ) < m
    · simpa [split, Fin.natAdd, Fin.castLE] using congrFun (congrArg Prod.fst hxy) ⟨j, hj⟩
    · have e : (⟨m + (j - m), by omega⟩ : Fin (m + n)) = j := Fin.ext (by simp only; omega)
      have := congrFun (congrArg Prod.snd hxy) ⟨j - m, by omega⟩
      simp only [split, Function.comp_apply, Fin.natAdd, Fin.castLE] at this
      rwa [e] at this
  rw [← entropy_map_of_injective _ hinj]
  refine (entropy_le_entropy_map_fst_add_entropy_map_snd _).trans_eq ?_
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg₂ (· + ·) (congrArg entropy (S.map_window (by omega : 0 + m ≤ m + n)))
    (congrArg entropy (S.map_window (le_refl (m + n))))

private theorem bddBelow_entropy_block_div :
    BddBelow (Set.range fun n => entropy (S.block n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (entropy_nonneg _) n.cast_nonneg⟩

/-- The entropy rate `lim H(X₁ … Xₙ) / n` of a stationary source, in bits per letter. -/
noncomputable def entropyRate : ℝ :=
  Subadditive.lim (u := fun n => entropy (S.block n)) S.entropy_block_add_le

/-- **Existence of the entropy rate**: the limit (4.10), p. 74, of [CoverThomas2006],
Theorem 4.2.1, p. 75. The proof uses Fekete's lemma instead of the source's Cesàro argument. -/
theorem tendsto_entropy_block_div :
    Tendsto (fun n => entropy (S.block n) / n) atTop (𝓝 S.entropyRate) :=
  Subadditive.tendsto_lim (u := fun n => entropy (S.block n)) S.entropy_block_add_le
    S.bddBelow_entropy_block_div

/-- Every block bounds the entropy rate from above. -/
theorem entropyRate_le_entropy_block_div {n : ℕ} (hn : n ≠ 0) :
    S.entropyRate ≤ entropy (S.block n) / n :=
  Subadditive.lim_le_div (u := fun n => entropy (S.block n)) S.entropy_block_add_le
    S.bddBelow_entropy_block_div hn

/-- The entropy rate is nonnegative. -/
theorem entropyRate_nonneg : 0 ≤ S.entropyRate :=
  ge_of_tendsto' S.tendsto_entropy_block_div fun n => div_nonneg (entropy_nonneg _) n.cast_nonneg

/-- The entropy rate is at most `log₂ |α|`, the rate of uniform independent letters. Cover and
Thomas do not state this bound in §4.2; it follows from the first block and the bound
`H(X) ≤ log |𝒳|` ([CoverThomas2006], Theorem 2.6.4). -/
theorem entropyRate_le_logb_card [Fintype α] :
    S.entropyRate ≤ Real.logb 2 (Fintype.card α) := by
  refine (S.entropyRate_le_entropy_block_div one_ne_zero).trans ?_
  rw [Nat.cast_one, div_one]
  exact (entropy_le_log_card _).trans_eq (by simp)

/-- The conditional entropy `H(Xₙ₊₁ | X₁ … Xₙ)` of the next letter given the past. -/
noncomputable def nextLetterEntropy (n : ℕ) : ℝ :=
  conditionalEntropy ((S.block (n + 1)).map fun x => (Fin.init x, x (Fin.last n)))

/-- **Chain rule**: `H(Xₙ₊₁ | X₁ … Xₙ) = H(X₁ … Xₙ₊₁) - H(X₁ … Xₙ)`, one step of
[CoverThomas2006], (4.22), p. 76. -/
theorem nextLetterEntropy_eq (n : ℕ) :
    S.nextLetterEntropy n = entropy (S.block (n + 1)) - entropy (S.block n) := by
  have hinj : Function.Injective fun x : Fin (n + 1) → α => (Fin.init x, x (Fin.last n)) :=
    fun x y h => by
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y]
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
  rw [nextLetterEntropy, conditionalEntropy, entropy_map_of_injective _ hinj, PMF.map_comp]
  exact congrArg (_ - ·) (congrArg entropy (S.map_init n))

/-- The conditional entropy of the next letter is nonnegative. -/
theorem nextLetterEntropy_nonneg (n : ℕ) : 0 ≤ S.nextLetterEntropy n :=
  conditionalEntropy_nonneg _

/-- Conditioning on a longer past can only lower the entropy of the next letter
([CoverThomas2006], Theorem 4.2.2, p. 75, (4.16)–(4.17)). -/
theorem nextLetterEntropy_antitone : Antitone S.nextLetterEntropy := by
  refine antitone_nat_of_succ_le fun n => (conditionalEntropy_map_fst_ge _ Fin.tail).trans_eq ?_
  rw [nextLetterEntropy, PMF.map_comp]
  have : (fun pair : (Fin (n + 1) → α) × α => (Fin.tail pair.1, pair.2)) ∘
      (fun x : Fin (n + 1 + 1) → α => (Fin.init x, x (Fin.last (n + 1)))) =
      (fun y : Fin (n + 1) → α => (Fin.init y, y (Fin.last n))) ∘
        (fun x => x ∘ Fin.castLE (by omega) ∘ Fin.natAdd 1) := by
    funext x
    refine Prod.ext (funext fun i => congrArg x (Fin.ext ?_)) (congrArg x (Fin.ext ?_)) <;>
      simp only [Function.comp_apply, Fin.val_castLE, Fin.val_natAdd, Fin.val_castSucc,
        Fin.val_succ, Fin.val_last] <;> omega
  rw [this, ← PMF.map_comp, S.map_window]

/-- **The conditional entropy of the next letter converges to the entropy rate**
([CoverThomas2006], Theorem 4.2.1, p. 75, (4.15)): the limit (4.14) exists and equals the limit
(4.10). The proof Cesàro-averages the chain rule, as in the source's (4.22)–(4.23). -/
theorem tendsto_nextLetterEntropy :
    Tendsto S.nextLetterEntropy atTop (𝓝 S.entropyRate) := by
  have hlim := tendsto_atTop_ciInf S.nextLetterEntropy_antitone
    ⟨0, by rintro _ ⟨n, rfl⟩; exact S.nextLetterEntropy_nonneg n⟩
  have hces := hlim.cesaro
  have heq : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, S.nextLetterEntropy i) =
      fun n => entropy (S.block n) / n := by
    funext n
    simp only [nextLetterEntropy_eq, Finset.sum_range_sub (fun k => entropy (S.block k)),
      entropy_block_zero, sub_zero, inv_mul_eq_div]
  rw [heq] at hces
  rwa [tendsto_nhds_unique hces S.tendsto_entropy_block_div] at hlim

/-- The entropy of the next letter given any finite past bounds the entropy rate from above. -/
theorem entropyRate_le_nextLetterEntropy (n : ℕ) : S.entropyRate ≤ S.nextLetterEntropy n :=
  S.nextLetterEntropy_antitone.le_of_tendsto S.tendsto_nextLetterEntropy n

/-! ### Independent letters -/

/-- The source emitting independent letters with common law `p`. -/
@[expose] noncomputable def iid (p : PMF α) : StationarySource α where
  block n := PMF.pi fun _ : Fin n => p
  map_init n := PMF.pi_map_comp_injective (fun _ : Fin (n + 1) => p) (Fin.castSucc_injective n)
  map_tail n := PMF.pi_map_comp_injective (fun _ : Fin (n + 1) => p) (Fin.succ_injective n)

@[simp] theorem iid_block (p : PMF α) (n : ℕ) : (iid p).block n = PMF.pi fun _ : Fin n => p := rfl

/-- An i.i.d. source has the entropy of a single letter as its entropy rate
([CoverThomas2006], §4.2, Example 2, (4.11), p. 74). -/
theorem entropyRate_iid (p : PMF α) : (iid p).entropyRate = entropy p := by
  have h : ∀ n, (iid p).nextLetterEntropy n = entropy p := fun n => by
    simp only [nextLetterEntropy_eq, iid_block, entropy_pi, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    ring
  refine tendsto_nhds_unique (iid p).tendsto_nextLetterEntropy ?_
  rw [show (iid p).nextLetterEntropy = fun _ => entropy p from funext h]
  exact tendsto_const_nhds

end StationarySource

end Cslib.Probability
