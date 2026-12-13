/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.GapHamming.LowerBound
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.MultiPass
import CslibFrontier.Computability.Streaming.GapHammingLowerBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast

/-!
# Multi-Pass Streaming Space Lower Bounds via Interactive Gap-Hamming Distance

This module isolates the bridge between interactive Gap-Hamming Distance
(`CslibFrontier.Computability.Communication.GapHamming.LowerBound`) and multi-pass streaming
algorithms (`CslibFrontier.Computability.Streaming.MultiPass`,
`CslibFrontier.Computability.Streaming.Frequency`), keeping `Streaming.*` out of the public import
cone of pure communication-complexity clients.

Bridging `Cslib.Streaming.MultiPass.toProtocol` and `Cslib.Streaming.graphStream` directly to
`GapHammingRel` via `Cslib.Streaming.freqMoment_graphStream_sep` yields
`PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment` and the unconditional
`Ω(ε⁻² / p)` space lower bounds for `p`-pass randomized streaming algorithms `(1 ± ε)`-approximating
all frequency moments `F_k` (`k ≠ 1`) and distinct elements `F₀` [Woodruff2004].

## Main results

* `Cslib.Communication.PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment`: canonical
  bridge from `Cslib.Streaming.MultiPass.Randomized` to interactive `GapHammingRel`.
* `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_freqMoment_one_third`: multi-pass streaming
  `Ω(ε⁻² / p)` space lower bound for all frequency moments `F_k` (`k ≠ 1`).
* `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_distinctElements_one_third`: multi-pass streaming
  `Ω(ε⁻² / p)` space lower bound for distinct elements `F₀`.

## References

* [A. Chakrabarti and O. Regev, *An Optimal Lower Bound on the Communication Complexity of
  Gap-Hamming-Distance*][ChakrabartiRegev2012]
* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
* [D. P. Woodruff, *Optimal Space Lower Bounds for All Frequency Moments*][Woodruff2004]
-/

public section

namespace Cslib.Communication

open BitString Probability Real
open scoped ENNReal

/-- **Multi-pass streaming `GHD_N → F_k` reduction** [Woodruff2004]: for any `p ≥ 1`, `k ≠ 1`,
`0 ≤ ε < 1`, and `3 * ε * N < 2 * (1 - ε) * g`, any `p`-pass randomized streaming algorithm
`μ : Streaming.MultiPass.Randomized σ (Fin N × Bool) ℝ` that `(1 ± ε)`-approximates `F_k` with
error at most `δ` on streams of length at most `2 * N` and uses at most `b` bits of memory yields a
public-coin protocol for `GapHammingRel N g` of cost at most `(2 * p - 1) * b + 1`. -/
theorem PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment {σ : Type*} {N p b k : ℕ}
    {ε g δ : ℝ} (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hgap : 3 * ε * N < 2 * (1 - ε) * g)
    (μ : Streaming.MultiPass.Randomized σ (Fin N × Bool) ℝ)
    (hμ : μ.Solves p δ
      (fun s ans => |ans - Streaming.freqMoment k s| ≤ ε * Streaming.freqMoment k s)
      (2 * N))
    (hspace : μ.SpaceLE p (2 * N) b) :
    PublicCoin.ecomplexity δ (GapHammingRel N g) Set.univ Set.univ ≤
      (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) := by
  classical
  let accept : ℝ → Bool := fun ans =>
    if k = 0 then decide (ans ≤ (3 / 2 : ℝ) * N) else decide (((2 ^ k + 2 : ℝ) / 2) * N ≤ ans)
  let toProto : Streaming.MultiPass σ (Fin N × Bool) ℝ →
      Protocol (BitString N) (BitString N) Bool := fun A =>
    if hA : A.SpaceLE p (2 * N) b then
      A.toProtocol p (2 * N) b hA.choose Streaming.graphStream Streaming.graphStream accept
    else Protocol.output false
  have hsol : PublicCoin.Solves (μ.map toProto) δ (GapHammingRel N g) Set.univ Set.univ := by
    intro u _ v _
    have hlen : (Streaming.graphStream u ++ Streaming.graphStream v).length ≤ 2 * N := by
      simp only [List.length_append, Streaming.length_graphStream]
      omega
    unfold PublicCoin.errorProb PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_).trans
      (hμ (Streaming.graphStream u ++ Streaming.graphStream v) hlen)
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ μ.support
    · by_cases hmem : A ∈ toProto ⁻¹' {q | ¬GapHammingRel N g u v (q.run u v)}
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
        intro hgood
        have hsp := hspace A hA
        have hrun : (toProto A).run u v =
            accept (A.run p (Streaming.graphStream u ++ Streaming.graphStream v)) := by
          simp only [toProto, dite_eq_left hsp]
          exact A.run_toProtocol hp hsp.choose_spec Streaming.graphStream Streaming.graphStream
            accept hlen
        have hsep : GapHammingRel N g u v
            (accept (A.run p (Streaming.graphStream u ++ Streaming.graphStream v))) := by
          have h := Streaming.freqMoment_graphStream_sep hk hε0 hε1 hgap u v _ hgood
          by_cases hk0 : k = 0 <;> simpa only [accept, GapHammingRel, hk0, ↓reduceIte] using h
        exact hmem (hrun ▸ hsep)
      · rw [Set.indicator_of_notMem hmem]
        exact bot_le
    · have h0 : μ A = 0 := by rwa [PMF.mem_support_iff, not_not] at hA
      simp only [Set.indicator, h0, ite_self, le_refl]
  exact (PublicCoin.ecomplexity_le_depth hsol).trans
    (PMF.maxCost_map_le_of_le Protocol.depth toProto μ fun A hA => by
      have hsp := hspace A hA
      simp only [toProto, dite_eq_left hsp]
      exact Nat.cast_le.mpr (A.depth_toProtocol_le hp (2 * N) b hsp.choose
        Streaming.graphStream Streaming.graphStream accept))

end Cslib.Communication

namespace Cslib.Streaming.MultiPass

open Communication

/-- Pull back a multi-pass streaming algorithm over `α'` along an item map `e : α → α'`. -/
private def comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α') :
    MultiPass σ α β where
  init := A.init
  update q a := A.update q (e a)
  output := A.output
  endPass := A.endPass

private theorem stateFrom_comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α')
    (q : σ) (s : List α) : (comapItems A e).stateFrom q s = A.stateFrom q (s.map e) := by
  induction s generalizing q with
  | nil => rfl
  | cons a t ih => exact ih _

private theorem passes_comapItems {σ α α' β : Type*} (A : MultiPass σ α' β) (e : α → α')
    (s : List α) (k : ℕ) : (comapItems A e).passes s k = A.passes (s.map e) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [passes_succ, passes_succ, ih, pass, pass, stateFrom_comapItems]
      rfl

private theorem spaceLE_comapItems {σ α α' β : Type*} {A : MultiPass σ α' β} {p m b : ℕ}
    (h : A.SpaceLE p m b) (e : α → α') : (comapItems A e).SpaceLE p m b := by
  obtain ⟨enc, henc⟩ := h
  refine ⟨enc, henc.mono ?_⟩
  rintro q ⟨s, hs, k, hk, t, ht, rfl⟩
  refine ⟨s.map e, by simpa using hs, k, hk, t.map e, ht.map e, ?_⟩
  rw [← passes_comapItems, ← stateFrom_comapItems]

private theorem le_of_approx_freqMoment_fin_one_third {σ : Type*} {M N p b k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 ≤ ε) (hNM : 2 * N ≤ M) (hNε : 9 * ε ^ 2 * N < 1)
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE p M b) :
    N ≤ 32400000000000 * ((2 * p - 1) * b + 1) + 28750002500 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · omega
  obtain ⟨hε1, hsep⟩ := gap_sep_of_nine_mul_sq_lt_one hNpos hε0 hNε
  let e := pairBoolEmbedding hNM
  let μ' : Randomized σ (Fin N × Bool) ℝ := μ.map fun A => comapItems A e
  have hμ' : Randomized.Solves μ' p (1 / 3)
      (fun s ans => |ans - (freqMoment k s : ℝ)| ≤ ε * (freqMoment k s : ℝ)) (2 * N) := by
    intro s hs
    unfold Randomized.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun A : MultiPass σ (Fin M) ℝ => comapItems A e) ⁻¹'
        {A | ¬|A.run p s - (freqMoment k s : ℝ)| ≤ ε * (freqMoment k s : ℝ)} =
        {A | ¬|A.run p (s.map e) - (freqMoment k (s.map e) : ℝ)| ≤
          ε * (freqMoment k (s.map e) : ℝ)} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, MultiPass.run, passes_comapItems,
        freqMoment_map e.injective]
      rfl
    rw [hpre]
    exact hμ (s.map e) (by simpa [List.length_map] using hs.trans hNM)
  have hspace' : Randomized.SpaceLE μ' p (2 * N) b := fun A hA => by
    obtain ⟨A₀, hA₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
    exact spaceLE_comapItems ((hspace A₀ hA₀).mono le_rfl hNM) e
  have hcomm := PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment hp hk hε0 hε1
    hsep μ' hμ' hspace'
  have hN_le_comm : (N : ℕ∞) ≤
      ((32400000000000 * ((2 * p - 1) * b + 1) + 28750002500 : ℕ) : ℕ∞) := by
    refine (PublicCoin.le_mul_ecomplexity_gapHamming_add N).trans ?_
    exact_mod_cast add_le_add_left (mul_le_mul_right hcomm (32400000000000 : ℕ∞))
      (28750002500 : ℕ∞)
  exact Nat.cast_le.mp hN_le_comm

/-- **Multi-pass streaming `Ω(ε⁻² / p)` space lower bound for all frequency moments `F_k`
(`k ≠ 1`)** [ChakrabartiRegev2012][Sherstov2012][Woodruff2004]: over any universe `Fin M` of size
`M ≥ 1 / (5 ε²)` (`0 < ε`), any `p`-pass (`p ≥ 1`) randomized streaming algorithm
`(1 ± ε)`-approximating `F_k` (`k ≠ 1`) with error at most `1 / 3` on streams of length at most
`M` and using at most `b` bits of memory satisfies
`1 / (10 ε²) ≤ 32400000000000 * ((2 * p - 1) * b + 1) + 28750002501`. -/
theorem inv_sq_le_of_approx_freqMoment_one_third {σ : Type*} {M p b k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - freqMoment k s| ≤ ε * freqMoment k s) M)
    (hspace : μ.SpaceLE p M b) :
    1 / (10 * ε ^ 2) ≤
      32400000000000 * (((2 * p - 1) * b + 1 : ℕ) : ℝ) + 28750002501 := by
  have h := inv_sq_le_of_floor_bound hε0 hM fun N h2NM hNε =>
    le_of_approx_freqMoment_fin_one_third hp hk hε0.le h2NM hNε μ hμ hspace
  cast_linarith [h]

/-- **Multi-pass streaming `Ω(ε⁻² / p)` space lower bound for distinct elements (`F₀`)**
[ChakrabartiRegev2012][Sherstov2012][Woodruff2004]: stated directly for `s.toFinset.card`. -/
theorem inv_sq_le_of_approx_distinctElements_one_third {σ : Type*} {M p b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hε0 : 0 < ε) (hM : 1 / (5 * ε ^ 2) ≤ (M : ℝ))
    (μ : Randomized σ (Fin M) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s ans => |ans - s.toFinset.card| ≤ ε * s.toFinset.card) M)
    (hspace : μ.SpaceLE p M b) :
    1 / (10 * ε ^ 2) ≤
      32400000000000 * (((2 * p - 1) * b + 1 : ℕ) : ℝ) + 28750002501 :=
  inv_sq_le_of_approx_freqMoment_one_third (k := 0) hp (by decide) hε0 hM μ
    (by simpa only [freqMoment_zero] using hμ) hspace

end Cslib.Streaming.MultiPass
