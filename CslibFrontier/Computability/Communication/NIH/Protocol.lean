/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
public import CslibFrontier.Computability.Streaming.MultiPass
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiparty Number-in-Hand Communication Protocols and Multi-Pass Streaming Simulation

This module instantiates `Cslib.Communication.ViewProtocol` for multiparty number-in-hand (NIH)
communication protocols via the observation map `NIH.view i x := x i`, where player `i` observes
only their own coordinate `x i`. Protocol trees, execution (`ViewProtocol.run NIH.view`), leaves
(`ViewProtocol.leaf NIH.view`), public-coin protocols (`ViewProtocol.PublicCoin`), Yao averaging,
and majority amplification are inherited directly from `Cslib.Communication.ViewProtocol`.

This module provides the `leafSide`-form rectangle discrepancy method (`NIH.discrepancy_method`)
and the reduction from `K`-part `p`-pass streaming algorithms to `K`-player NIH protocols
(`NIH.fullStream`, `NIH.toNIHProtocol`, `NIH.depth_toNIHProtocol_le`, `NIH.run_toNIHProtocol`,
`NIH.ecomplexity_le_of_multiPass_spaceLE`).

## Main definitions

* `Cslib.Communication.NIH.view`: the number-in-hand observation map `view i x = x i`.
* `Cslib.Communication.NIH.fullStream`, `Cslib.Communication.NIH.toNIHProtocol`: `K`-player NIH
  simulation of `p` passes of a `b`-bit streaming algorithm over a `K`-part concatenated stream.

## Main results

* `Cslib.Communication.NIH.discrepancy_method`: the distributional distinguishing advantage of a
  deterministic NIH protocol is at most half the total `L¹` discrepancy across its leaf rectangles.
* `Cslib.Communication.NIH.depth_toNIHProtocol_le`,
  `Cslib.Communication.NIH.run_toNIHProtocol`: a `p`-pass `b`-bit streaming algorithm over a
  `K`-part stream is simulated exactly by a `K`-player NIH protocol of depth at most
  `(p * K - 1) * b + 1`.
* `Cslib.Communication.NIH.ecomplexity_le_of_multiPass_spaceLE`: `K`-player `p`-pass public-coin
  streaming-to-NIH complexity bound
  [BarYossefJayramKumarSivakumar2004, Section 3, proof of Theorem 3.1, pp. 708–709].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach to
  data stream and communication complexity*, Section 3, proof of Theorem 3.1,
  pp. 708–709][BarYossefJayramKumarSivakumar2004]
-/

public section

namespace Cslib.Communication.NIH

open Finset Probability
open scoped BigOperators

universe u v

/-- The number-in-hand observation map: player `i` sees only their own private input `x i`. -/
@[expose] def view {ι : Type u} {X : ι → Type v} (i : ι) (x : ∀ j, X j) : X i :=
  x i

@[simp] theorem view_apply {ι : Type u} {X : ι → Type v} (i : ι) (x : ∀ j, X j) :
    view i x = x i :=
  rfl

/-- **Rectangle discrepancy bound** for any deterministic NIH protocol: its distinguishing
advantage between `D₁` and `D₀` is at most half the total `L¹` discrepancy across its leaf
rectangles. -/
theorem discrepancy_method {ι : Type u} [DecidableEq ι] {X : ι → Type v}
    (D₁ D₀ : PMF (∀ i, X i)) (prot : ViewProtocol X Bool) :
    ViewProtocol.detAdv view D₁ D₀ prot ≤
      (1 / 2 : ℝ) * ∑ ℓ : Fin prot.leafCount,
        |(D₁.toOuterMeasure {x | ∀ i, x i ∈ prot.leafSide ℓ i}).toReal -
          (D₀.toOuterMeasure {x | ∀ i, x i ∈ prot.leafSide ℓ i}).toReal| := by
  have h := ViewProtocol.discrepancy_method view D₁ D₀ prot
  have hset (ℓ : Fin prot.leafCount) :
      {x | prot.leaf view x = ℓ} = {x | ∀ i, x i ∈ prot.leafSide ℓ i} :=
    Set.ext fun _ => prot.leaf_eq_iff
  simpa only [hset] using h

/-! ### Multi-Player Multi-Pass Streaming Simulation -/

/-- Concatenation of `K` player stream chunks `part i (x i)`. -/
@[expose] def fullStream {K : ℕ} {X : Fin K → Type*} {α : Type*}
    (part : ∀ i : Fin K, X i → List α) (x : ∀ i, X i) : List α :=
  (List.finRange K).flatMap fun i => part i (x i)

private theorem prefix_flatMap_take {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.take m).flatMap f <+: l.flatMap f :=
  ⟨(l.drop m).flatMap f, by rw [← List.flatMap_append, List.take_append_drop]⟩

private noncomputable def simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    ℕ → ℕ → σ → ViewProtocol X Bool
  | 0, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      .speak i
        (fun xi => dec (A.output (A.endPass (A.stateFrom q (part i xi)))))
        (.output false) (.output true)
  | rem + 1, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      ViewProtocol.sendBits i b
        (fun xi =>
          let q' := A.stateFrom q (part i xi)
          enc (if t % K + 1 = K then A.endPass q' else q'))
        (fun w => simTurns A p M b enc hK part dec rem (t + 1) (A.decode p M b enc w))

/-- `K`-player NIH protocol simulating `p` passes of a `b`-bit streaming algorithm `A` over
`fullStream part x` and applying decision function `dec` to the output. -/
noncomputable def toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    ViewProtocol X Bool :=
  simTurns A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem depth_simTurns_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    (rem t : ℕ) (q : σ) :
    (simTurns A p M b enc hK part dec rem t q).depth ≤ rem * b + 1 := by
  induction rem generalizing t q with
  | zero => simp [simTurns]
  | succ rem ih =>
    simp only [simTurns]
    exact (ViewProtocol.depth_sendBits_le fun w => ih (t + 1) _).trans
      (le_of_eq (by ring))

/-- The `K`-player simulation of `p` passes of a `b`-bit streaming algorithm has depth at most
`(p * K - 1) * b + 1`. -/
theorem depth_toNIHProtocol_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    (toNIHProtocol A p M b enc hK part dec).depth ≤ (p * K - 1) * b + 1 :=
  depth_simTurns_le A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem run_simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} {enc : σ → Cslib.BitString b}
    (henc : Set.InjOn enc (A.reachable p M)) (hK : 0 < K)
    (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M)
    (rem t : ℕ) (ht : t + rem + 1 = p * K) :
    (simTurns A p M b enc hK part dec rem t
      (A.stateFrom (A.passes (fullStream part x) (t / K))
        (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))).run view x =
      dec (A.run p (fullStream part x)) := by
  set s := fullStream part x
  induction rem generalizing t with
  | zero =>
    have ht_eq : t + 1 = p * K := by omega
    have hmod : t % K + 1 = K := by
      have h1 : (t + 1) % K = 0 := by rw [ht_eq, Nat.mul_mod_left]
      have h2 : t % K < K := Nat.mod_lt t hK
      have h3 : (t % K + 1) % K = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      by_contra hne
      have hlt : t % K + 1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt] at h3
      omega
    have hdiv : t / K + 1 = p := by
      have h1 := Nat.div_add_mod t K
      have h2 : K * (t / K + 1) = K * p := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hK h2
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K)) s := by
      rw [← A.stateFrom_append]
      congr 1
      have htake : ((List.finRange K).take (t % K)).flatMap (fun j => part j (x j)) ++
            part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩) =
          ((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j) := by
        rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
        simp
      rw [htake, hmod, List.take_of_length_le (by simp)]
      rfl
    simp only [simTurns, ViewProtocol.run_speak, ViewProtocol.run_output, view_apply]
    rw [hstep, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ,
      hdiv, ← Cslib.Streaming.MultiPass.run]
    cases dec (A.run p s) <;> rfl
  | succ rem ih =>
    simp only [simTurns, ViewProtocol.run_sendBits, view_apply]
    have ht_lt : t < p * K := by omega
    have hdiv_lt : t / K < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j)) := by
      rw [← A.stateFrom_append]
      congr 1
      rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
      simp
    rw [hstep]
    by_cases hmod : t % K + 1 = K
    · rw [ite_eq_left_iff.mpr fun h => absurd hmod h]
      have htake_full :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) = s := by
        rw [hmod, List.take_of_length_le (by simp)]; rfl
      rw [htake_full, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ]
      have hdiv_succ : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_div_right _ hK]
      have hmod_succ : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_mod_right]
      have hdiv_next_lt : t / K + 1 < p := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 < p * K := by omega
        nlinarith
      rw [A.decode_enc henc (A.passes_mem_reachable hm hdiv_next_lt)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_succ, hmod_succ] at hrec
      simpa using hrec
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmod]
      have hmod_lt : t % K + 1 < K := by have := Nat.mod_lt t hK; omega
      have hdiv_same : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hmod_same : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      have hpref :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) <+: s :=
        prefix_flatMap_take (fun j => part j (x j)) (List.finRange K) (t % K + 1)
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hdiv_lt hpref)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_same, hmod_same] at hrec
      exact hrec

/-- Exact correctness of `toNIHProtocol`: whenever `enc` is injective on `A.reachable p M` and
`fullStream part x` has length at most `M`, the `K`-player simulation outputs
`dec (A.run p (fullStream part x))`. -/
theorem run_toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} (hp : 0 < p)
    {enc : σ → Cslib.BitString b} (henc : Set.InjOn enc (A.reachable p M))
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M) :
    (toNIHProtocol A p M b enc hK part dec).run view x = dec (A.run p (fullStream part x)) := by
  have h1 : 0 + (p * K - 1) + 1 = p * K := by
    have : 1 ≤ p * K := Nat.mul_pos hp hK
    omega
  have h := run_simTurns A henc hK part dec hm (p * K - 1) 0 h1
  simpa [toNIHProtocol] using h

/-- **Multiparty `p`-pass streaming space bounds NIH communication (public coins)**
[BarYossefJayramKumarSivakumar2004, Section 3, proof of Theorem 3.1, pp. 708–709]: if `μ` is a
randomized `p`-pass (`p ≥ 1`) streaming algorithm with at most `b` bits of memory on streams of
length at most `M` that decides `f x` with error at most `ε` on promise domain `D` from its output
on `fullStream part x` (which has length at most `M` on `D`), then `f` has a `K`-player public-coin
NIH protocol on `D` of error at most `ε` and depth at most `(p * K - 1) * b + 1`. -/
theorem ecomplexity_le_of_multiPass_spaceLE {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (μ : Cslib.Streaming.MultiPass.Randomized σ α β) (hK : 0 < K) {p M b : ℕ} (hp : 0 < p)
    (hμ : μ.SpaceLE p M b) (part : ∀ i : Fin K, X i → List α) (D : Set (∀ i, X i))
    (hm : ∀ x ∈ D, (fullStream part x).length ≤ M) (dec : β → Bool)
    (f : (∀ i, X i) → Bool) {ε : ℝ}
    (hf : ∀ x ∈ D, μ.errorProb p (fun _ y => dec y = f x) (fullStream part x) ≤ ε) :
    ViewProtocol.PublicCoin.ecomplexity view ε (fun x z => f x = z) D ≤ (p * K - 1) * b + 1 := by
  classical
  let P : Cslib.Streaming.MultiPass σ α β → ViewProtocol X Bool := fun A =>
    if h : A.SpaceLE p M b then toNIHProtocol A p M b h.choose hK part dec
    else .output false
  have hsol : ViewProtocol.PublicCoin.Solves view (μ.map P) ε (fun x z => f x = z) D :=
    ViewProtocol.PublicCoin.solves_iff.mpr fun x hx => by
      rw [ViewProtocol.PublicCoin.errorProb_eq, Probability.PMF.errorProb,
        PMF.toOuterMeasure_map_apply]
      refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ fun A ⟨hA, hsupp⟩ => ?_)).trans (hf x hx)
      have hs := hμ A hsupp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, dite_eq_left hs] at hA ⊢
      rwa [run_toNIHProtocol A hp hs.choose_spec hK part dec (hm x hx), eq_comm] at hA
  have hdepth : ViewProtocol.PublicCoin.depth (μ.map P) ≤ ((p * K - 1) * b + 1 : ℕ) :=
    ViewProtocol.PublicCoin.depth_le_iff.mpr fun q hq => by
      obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      simp only [P, dite_eq_left (hμ A hA)]
      exact_mod_cast depth_toNIHProtocol_le A p M b _ hK part dec
  exact (ViewProtocol.PublicCoin.ecomplexity_le_depth hsol).trans hdepth

end Cslib.Communication.NIH
