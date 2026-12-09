/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.MultiPartyProtocol
public import CslibFrontier.Computability.Streaming.MultiPass
import CslibFrontier.Probability.PMF.Event

/-!
# Multiparty number-in-hand simulation of multi-pass streaming algorithms

This module extends the two-party `p`-pass streaming-to-communication simulation in
`CslibFrontier.Computability.Streaming.MultiPass` to arbitrary `t ≥ 1` players in the multiparty
number-in-hand (NIH) model (`Cslib.Communication.NIH.Protocol`), following the multiparty
simulation of Bar-Yossef, Jayram, Kumar and Sivakumar
[BarYossefJayramKumarSivakumar2004, Section 3, proof of Theorem 3.1, pp. 708–709].

For `t ≥ 1` players holding private stream segments `seg j (x j)` whose concatenation
`concatSeg seg x` has length at most `m` on a promise domain `D`, any deterministic `p`-pass
(`p ≥ 1`) streaming algorithm with `b` bits of memory is simulated by a `t`-party NIH protocol
(`MultiPass.toNIHProtocol`) of depth at most `(p * t - 1) * b + 1`: each of the first `p - 1`
passes communicates `t` state encodings of `b` bits around the ring of players, and the final pass
communicates `t - 1` state encodings plus `1` output bit announced by player `t - 1`. Mapping a
randomized `p`-pass algorithm `μ : MultiPass.Randomized σ α β` transfers its error and space bound
directly to `NIH.PublicCoin.ecomplexity` (`MultiPass.Randomized.nihEcomplexity_le_of_spaceLE`).

## Main definitions

* `Cslib.Streaming.concatSeg`: concatenation of `t` players' stream segments.
* `Cslib.Streaming.MultiPass.toNIHProtocol`: `t`-player NIH simulation of `p` passes of a
  deterministic multi-pass streaming algorithm.

## Main results

* `Cslib.Streaming.MultiPass.depth_toNIHProtocol_le`,
  `Cslib.Streaming.MultiPass.run_toNIHProtocol`: depth `(p * t - 1) * b + 1` and exactness of
  the `t`-player `p`-pass NIH simulation.
* `Cslib.Streaming.MultiPass.Randomized.nihEcomplexity_le_of_spaceLE`: `t`-player `p`-pass
  public-coin streaming-to-NIH complexity bound
  [BarYossefJayramKumarSivakumar2004, Section 3, proof of Theorem 3.1, pp. 708–709].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar, *An information statistics approach to
  data stream and communication complexity*, Section 3, proof of Theorem 3.1,
  pp. 708–709][BarYossefJayramKumarSivakumar2004]
-/

public section

namespace Cslib.Streaming

open Cslib.Communication

variable {σ α β : Type*} {t : ℕ} {X : Fin t → Type*}

/-- Concatenate the `t` players' stream segments `seg 0 (x 0) ++ ... ++ seg (t - 1) (x (t - 1))`.
-/
@[expose] def concatSeg (seg : ∀ j : Fin t, X j → List α) (x : ∀ j : Fin t, X j) : List α :=
  (List.finRange t).flatMap fun j => seg j (x j)

private theorem take_finRange_succ {t k : ℕ} (hk : k < t) :
    (List.finRange t).take (k + 1) = (List.finRange t).take k ++ [⟨k, hk⟩] := by
  have hlt : k < (List.finRange t).length := by
    rw [List.length_finRange]; omega
  rw [List.take_succ_eq_append_getElem hlt]
  simp [List.getElem_finRange]

private theorem stateFrom_flatMap_take_succ (A : MultiPass σ α β)
    (seg : ∀ j : Fin t, X j → List α) (x : ∀ j : Fin t, X j) (q : σ) {k : ℕ} (hk : k < t) :
    A.stateFrom (A.stateFrom q (((List.finRange t).take k).flatMap fun j => seg j (x j)))
      (seg ⟨k, hk⟩ (x ⟨k, hk⟩)) =
    A.stateFrom q (((List.finRange t).take (k + 1)).flatMap fun j => seg j (x j)) := by
  rw [take_finRange_succ hk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, A.stateFrom_append]

private theorem flatMap_take_prefix_concatSeg (seg : ∀ j : Fin t, X j → List α)
    (x : ∀ j : Fin t, X j) (k : ℕ) :
    (((List.finRange t).take k).flatMap fun j => seg j (x j)) <+: concatSeg seg x := by
  unfold concatSeg
  refine ⟨((List.finRange t).drop k).flatMap fun j => seg j (x j), ?_⟩
  rw [← List.flatMap_append, List.take_append_drop]

namespace MultiPass

variable (A : MultiPass σ α β)

/-- Simulate the remaining `r` players (`t - r, ..., t - 1`) of a single non-final pass starting
from known state `q`, passing each player's `b`-bit encoded state to the next player and invoking
`cont` on the post-`endPass` state after player `t - 1`. -/
private noncomputable def simFullPass (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (cont : σ → NIH.Protocol X Bool) :
    (r : ℕ) → r ≤ t → σ → NIH.Protocol X Bool
  | 0, _, q => cont (A.endPass q)
  | r + 1, hr, q =>
    let j : Fin t := ⟨t - (r + 1), by omega⟩
    NIH.Protocol.sendBits j b (fun v => enc (A.stateFrom q (seg j v))) fun w =>
      simFullPass p m b enc seg cont r (by omega) (A.decode p m b enc w)

/-- Simulate the final pass over `t ≥ 1` players: players `0, ..., t - 2` send their `b`-bit
encoded state in sequence, and player `t - 1` finishes the pass and announces `d` of the output. -/
private noncomputable def simLastPass (ht : 0 < t) (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) :
    (r : ℕ) → r < t → σ → NIH.Protocol X Bool
  | 0, _, q =>
    let last : Fin t := ⟨t - 1, by omega⟩
    NIH.Protocol.speak last
      (fun v => d (A.output (A.endPass (A.stateFrom q (seg last v)))))
      (NIH.Protocol.output false) (NIH.Protocol.output true)
  | r + 1, hr, q =>
    let j : Fin t := ⟨t - 1 - (r + 1), by omega⟩
    NIH.Protocol.sendBits j b (fun v => enc (A.stateFrom q (seg j v))) fun w =>
      simLastPass ht p m b enc seg d r (by omega) (A.decode p m b enc w)

/-- Simulate the remaining `n + 1` passes of `A` over `concatSeg seg x`, starting from state `q`. -/
private noncomputable def simNIHFrom (ht : 0 < t) (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) :
    ℕ → σ → NIH.Protocol X Bool
  | 0, q => A.simLastPass ht p m b enc seg d (t - 1) (by omega) q
  | n + 1, q =>
    A.simFullPass p m b enc seg (fun q' => simNIHFrom ht p m b enc seg d n q') t le_rfl q

/-- The `t`-player NIH protocol simulating `p` passes (`p ≥ 1`, `t ≥ 1`) of `A` on
`concatSeg seg x`, exchanging `b`-bit state encodings between consecutive players and having the
last player announce `d` of the final output. -/
noncomputable def toNIHProtocol (ht : 0 < t) (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) : NIH.Protocol X Bool :=
  A.simNIHFrom ht p m b enc seg d (p - 1) A.init

private theorem depth_simFullPass_le (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (cont : σ → NIH.Protocol X Bool) {D : ℕ}
    (hcont : ∀ q, (cont q).depth ≤ D) :
    ∀ (r : ℕ) (hr : r ≤ t) (q : σ),
      (A.simFullPass p m b enc seg cont r hr q).depth ≤ r * b + D
  | 0, _, q => by simpa [simFullPass] using hcont (A.endPass q)
  | r + 1, hr, q => by
    unfold simFullPass
    refine (NIH.Protocol.depth_sendBits_le fun w =>
      depth_simFullPass_le p m b enc seg cont hcont r (by omega) _).trans ?_
    rw [Nat.succ_mul]
    omega

private theorem depth_simLastPass_le (ht : 0 < t) (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) :
    ∀ (r : ℕ) (hr : r < t) (q : σ),
      (A.simLastPass ht p m b enc seg d r hr q).depth ≤ r * b + 1
  | 0, _, q => by simp [simLastPass]
  | r + 1, hr, q => by
    unfold simLastPass
    refine (NIH.Protocol.depth_sendBits_le fun w =>
      depth_simLastPass_le ht p m b enc seg d r (by omega) _).trans ?_
    rw [Nat.succ_mul]
    omega

private theorem depth_simNIHFrom_le (ht : 0 < t) (p m b : ℕ) (enc : σ → BitString b)
    (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) :
    ∀ (n : ℕ) (q : σ),
      (A.simNIHFrom ht p m b enc seg d n q).depth ≤ ((n + 1) * t - 1) * b + 1
  | 0, q => by
    simpa [simNIHFrom] using A.depth_simLastPass_le ht p m b enc seg d (t - 1) (by omega) q
  | n + 1, q => by
    unfold simNIHFrom
    refine (A.depth_simFullPass_le p m b enc seg _
      (fun q' => depth_simNIHFrom_le ht p m b enc seg d n q') t le_rfl q).trans ?_
    have hmul : t * b + (((n + 1) * t - 1) * b + 1) = ((n + 1 + 1) * t - 1) * b + 1 := by
      have hge : 1 ≤ (n + 1) * t := Nat.mul_pos (Nat.succ_pos n) ht
      have hsub : t + ((n + 1) * t - 1) = (n + 1 + 1) * t - 1 := by
        rw [Nat.succ_mul (n + 1) t]
        omega
      calc t * b + (((n + 1) * t - 1) * b + 1)
          = (t + ((n + 1) * t - 1)) * b + 1 := by ring
        _ = ((n + 1 + 1) * t - 1) * b + 1 := by rw [hsub]
    omega

/-- The `t`-player `p`-pass NIH simulation uses at most `(p * t - 1) * b + 1` bits of
communication. -/
theorem depth_toNIHProtocol_le (ht : 0 < t) {p : ℕ} (hp : 0 < p) (m b : ℕ)
    (enc : σ → BitString b) (seg : ∀ j : Fin t, X j → List α) (d : β → Bool) :
    (A.toNIHProtocol ht p m b enc seg d).depth ≤ (p * t - 1) * b + 1 := by
  have h := A.depth_simNIHFrom_le ht p m b enc seg d (p - 1) A.init
  rwa [show p - 1 + 1 = p by omega] at h

private theorem run_simFullPass {p m b : ℕ} {enc : σ → BitString b}
    (henc : Set.InjOn enc (A.reachable p m)) (seg : ∀ j : Fin t, X j → List α)
    (cont : σ → NIH.Protocol X Bool) {x : ∀ j : Fin t, X j}
    (hm : (concatSeg seg x).length ≤ m) {k : ℕ} (hk : k < p) :
    ∀ (r : ℕ) (hr : r ≤ t),
      (A.simFullPass p m b enc seg cont r hr
        (A.stateFrom (A.passes (concatSeg seg x) k)
          (((List.finRange t).take (t - r)).flatMap fun j => seg j (x j)))).run x =
        (cont (A.passes (concatSeg seg x) (k + 1))).run x
  | 0, _ => by
    simp only [simFullPass, Nat.sub_zero, List.take_of_length_le (by rw [List.length_finRange])]
    rw [A.passes_succ, MultiPass.pass]
    rfl
  | r + 1, hr => by
    unfold simFullPass
    rw [NIH.Protocol.run_sendBits]
    have hlt : t - (r + 1) < t := by omega
    have hstep := stateFrom_flatMap_take_succ A seg x (A.passes (concatSeg seg x) k) hlt
    have hidx : t - (r + 1) + 1 = t - r := by omega
    rw [hstep, hidx]
    have hreach : A.stateFrom (A.passes (concatSeg seg x) k)
        (((List.finRange t).take (t - r)).flatMap fun j => seg j (x j)) ∈ A.reachable p m :=
      A.stateFrom_mem_reachable hm hk (flatMap_take_prefix_concatSeg seg x (t - r))
    rw [A.decode_enc henc hreach]
    exact run_simFullPass henc seg cont hm hk r (by omega)

private theorem run_simLastPass (ht : 0 < t) {p m b : ℕ} {enc : σ → BitString b}
    (henc : Set.InjOn enc (A.reachable p m)) (seg : ∀ j : Fin t, X j → List α)
    (d : β → Bool) {x : ∀ j : Fin t, X j} (hm : (concatSeg seg x).length ≤ m)
    {k : ℕ} (hk : k < p) :
    ∀ (r : ℕ) (hr : r < t),
      (A.simLastPass ht p m b enc seg d r hr
        (A.stateFrom (A.passes (concatSeg seg x) k)
          (((List.finRange t).take (t - 1 - r)).flatMap fun j => seg j (x j)))).run x =
        d (A.output (A.passes (concatSeg seg x) (k + 1)))
  | 0, _ => by
    unfold simLastPass
    rw [NIH.Protocol.run_speak]
    have hlt : t - 1 < t := by omega
    have hstep := stateFrom_flatMap_take_succ A seg x (A.passes (concatSeg seg x) k) hlt
    have hsub0 : t - 1 - 0 = t - 1 := Nat.sub_zero _
    have hfull : t - 1 + 1 = t := by omega
    rw [hsub0, hstep, hfull, List.take_of_length_le (by rw [List.length_finRange])]
    have hpass : A.endPass (A.stateFrom (A.passes (concatSeg seg x) k) (concatSeg seg x)) =
        A.passes (concatSeg seg x) (k + 1) := by
      rw [A.passes_succ, MultiPass.pass]
    rw [show ((List.finRange t).flatMap fun j => seg j (x j)) = concatSeg seg x from rfl, hpass]
    cases d (A.output (A.passes (concatSeg seg x) (k + 1))) <;> rfl
  | r + 1, hr => by
    unfold simLastPass
    rw [NIH.Protocol.run_sendBits]
    have hlt : t - 1 - (r + 1) < t := by omega
    have hstep := stateFrom_flatMap_take_succ A seg x (A.passes (concatSeg seg x) k) hlt
    have hidx : t - 1 - (r + 1) + 1 = t - 1 - r := by omega
    rw [hstep, hidx]
    have hreach : A.stateFrom (A.passes (concatSeg seg x) k)
        (((List.finRange t).take (t - 1 - r)).flatMap fun j => seg j (x j)) ∈ A.reachable p m :=
      A.stateFrom_mem_reachable hm hk (flatMap_take_prefix_concatSeg seg x (t - 1 - r))
    rw [A.decode_enc henc hreach]
    exact run_simLastPass ht henc seg d hm hk r (by omega)

private theorem run_simNIHFrom (ht : 0 < t) {p m b : ℕ} {enc : σ → BitString b}
    (henc : Set.InjOn enc (A.reachable p m)) (seg : ∀ j : Fin t, X j → List α)
    (d : β → Bool) {x : ∀ j : Fin t, X j} (hm : (concatSeg seg x).length ≤ m) :
    ∀ (n k : ℕ), k + n + 1 ≤ p →
      (A.simNIHFrom ht p m b enc seg d n (A.passes (concatSeg seg x) k)).run x =
        d (A.output (A.passes (concatSeg seg x) (k + n + 1)))
  | 0, k, hnk => by
    unfold simNIHFrom
    have h0 := A.run_simLastPass ht henc seg d hm (by omega : k < p) (t - 1) (by omega)
    have hzero : t - 1 - (t - 1) = 0 := Nat.sub_self _
    rw [hzero, List.take_zero, List.flatMap_nil, Algorithm.stateFrom_nil] at h0
    simpa only [Nat.add_zero] using h0
  | n + 1, k, hnk => by
    unfold simNIHFrom
    have hpass := A.run_simFullPass henc seg
      (fun q' => A.simNIHFrom ht p m b enc seg d n q') hm (by omega : k < p) t le_rfl
    have hzero : t - t = 0 := Nat.sub_self t
    rw [hzero, List.take_zero, List.flatMap_nil, Algorithm.stateFrom_nil] at hpass
    rw [hpass, run_simNIHFrom ht henc seg d hm n (k + 1) (by omega)]
    congr 3
    omega

/-- When `enc` is injective on `A.reachable p m` and `(concatSeg seg x).length ≤ m`, the `t`-player
`p`-pass NIH simulation answers `d (A.run p (concatSeg seg x))`. -/
theorem run_toNIHProtocol (ht : 0 < t) {p m b : ℕ} (hp : 0 < p) {enc : σ → BitString b}
    (henc : Set.InjOn enc (A.reachable p m)) (seg : ∀ j : Fin t, X j → List α) (d : β → Bool)
    {x : ∀ j : Fin t, X j} (hm : (concatSeg seg x).length ≤ m) :
    (A.toNIHProtocol ht p m b enc seg d).run x = d (A.run p (concatSeg seg x)) := by
  have h := A.run_simNIHFrom ht henc seg d hm (p - 1) 0 (by omega)
  rw [passes_zero, show 0 + (p - 1) + 1 = p by omega] at h
  exact h

/-- **Multiparty `p`-pass streaming space bounds NIH communication (public coins)**
[BarYossefJayramKumarSivakumar2004, Section 3, proof of Theorem 3.1, pp. 708–709]: if `μ` is a
randomized `p`-pass (`p ≥ 1`) streaming algorithm with at most `b` bits of memory on streams of
length at most `m` that decides `f x` with error at most `ε` on promise domain `D` from its output
on `concatSeg seg x` (which has length at most `m` on `D`), then `f` has a `t`-player public-coin
NIH protocol on `D` of error at most `ε` and depth at most `(p * t - 1) * b + 1`. -/
theorem Randomized.nihEcomplexity_le_of_spaceLE (μ : Randomized σ α β) (ht : 0 < t)
    {p m b : ℕ} (hp : 0 < p) (hμ : μ.SpaceLE p m b)
    (seg : ∀ j : Fin t, X j → List α) (D : Set (∀ j : Fin t, X j))
    (hm : ∀ x ∈ D, (concatSeg seg x).length ≤ m) (d : β → Bool)
    (f : (∀ j : Fin t, X j) → Bool) {ε : ℝ}
    (hf : ∀ x ∈ D, μ.errorProb p (fun _ y => d y = f x) (concatSeg seg x) ≤ ε) :
    NIH.PublicCoin.ecomplexity ε (fun x z => f x = z) D ≤ (p * t - 1) * b + 1 := by
  classical
  let P : MultiPass σ α β → NIH.Protocol X Bool := fun A =>
    if h : A.SpaceLE p m b then A.toNIHProtocol ht p m b h.choose seg d
    else NIH.Protocol.output false
  have hdepth : NIH.PublicCoin.depth (μ.map P) ≤ ((p * t - 1) * b + 1 : ℕ) :=
    NIH.PublicCoin.depth_map_le μ P fun A hA => by
      simp only [P, dite_eq_left (hμ A hA)]
      exact A.depth_toNIHProtocol_le ht hp m b _ seg d
  have hsolves : NIH.PublicCoin.Solves (μ.map P) ε (fun x z => f x = z) D := by
    intro x hx
    unfold NIH.PublicCoin.errorProb Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun A ⟨hA, hsupp⟩ => ?_)).trans (hf x hx)
    have hs := hμ A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, dite_eq_left hs] at hA ⊢
    rwa [A.run_toNIHProtocol ht hp hs.choose_spec seg d (hm x hx), eq_comm] at hA
  exact (NIH.PublicCoin.ecomplexity_le_depth hsolves).trans hdepth

end MultiPass

end Cslib.Streaming
