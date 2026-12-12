/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.DCF
public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder
public import Cslib.Probability.PMF

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.SuppCases

/-!
# Succinct function secret sharing for `L_∞` balls from distributed interval functions

A two-party function secret sharing scheme for the payload function of a `d`-dimensional `L_∞`
ball on unsigned `w`-bit coordinates, built from one distributed interval function (DIF) key pair
per coordinate (`Cslib.Crypto.Protocols.MPC.DCF.difGen`). Such succinct ball encodings are the
building block of the structure-aware PSI protocols of Garimella–Rosulek–Singh
[GarimellaRosulekSingh2022]; the construction and analysis below are original to this library,
after that paper, and do not formalize a numbered statement of it.

Coordinate `r` uses the clamped interval `[max 0 (x r - δ), min (2 ^ w - 1) (x r + δ)]`, whose
endpoints `Cslib.BitString.highBits` produces, so interval membership is exactly
`|y r - x r| ≤ δ`, with no modular wraparound. Party 0 additionally holds fresh uniform offsets
`u`, and coordinate `r` carries the DIF payload `Pi.single 0 v r - u r`. The reconstruction
`∑ r, (Eval₀ r + Eval₁ r + u r)` is therefore `v` at every point of the ball, while outside the
ball it contains the fresh offset `u r` of some missed coordinate, so it is exactly uniform.

## Main definitions

* `Cslib.Crypto.Protocols.StructureAwarePSI.bitsPoint`: the integer lattice point of a tuple of
  `w`-bit coordinates, read most significant bit first.
* `Cslib.Crypto.Protocols.StructureAwarePSI.BallDIFKey`: per-coordinate DIF keys and additive
  offsets.
* `Cslib.Crypto.Protocols.StructureAwarePSI.ballDIFGen`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.ballDIFEval`: key generation and evaluation.
* `Cslib.Crypto.Protocols.StructureAwarePSI.encodeBallDIFKey`: fixed-width wire encoding over
  `ZMod (2 ^ m)`.

## Main results

* `intervalFn_highBits`: the clamped interval around `c` is exactly `{y | |y - c| ≤ δ}`.
* `ballDIFEval_add_of_mem_ballLinf`: inside the ball the two evaluations sum to the payload.
* `map_ballDIFEval_add_of_not_mem_ballLinf`: outside the ball the sum is exactly uniform.
* `length_encodeBallDIFKey`: a key has `d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m)`
  bits, independent of the radius `δ`.

## Scope

Correctness and outside-ball uniformity hold for every abelian group `G`, every function
`prg : List Bool → List Bool` and every converter pair. Computational key privacy (from
`Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable`) and efficiency certificates are
not proved here.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
-/

public section

namespace Cslib.Crypto.Protocols.StructureAwarePSI

open Cslib Cslib.BitString Cslib.Crypto.Protocols.MPC.DCF Cslib.Probability

variable {G : Type} [AddCommGroup G]

/-- The integer lattice point `r ↦ binaryValue (x r)` of a tuple of `w`-bit coordinates, each read
most significant bit first. -/
@[expose] def bitsPoint {d w : ℕ} (x : Fin d → BitString w) : Fin d → ℤ :=
  fun r ↦ binaryValue (List.ofFn (x r))

/-- **Exact clamped intervals.** The interval `[highBits w (c - δ), highBits w (c + δ)]`, whose
endpoints clamp `c - δ` at `0` (truncated subtraction) and `c + δ` at `2 ^ w - 1`, contains exactly
the `y` with `|y - c| ≤ δ`: there is no modular wraparound. -/
theorem intervalFn_highBits {w : ℕ} (δ : ℕ) (c y : BitString w) (β : G) :
    intervalFn (highBits w (binaryValue (List.ofFn c) - δ))
        (highBits w (binaryValue (List.ofFn c) + δ)) β y =
      if ((binaryValue (List.ofFn y) : ℤ) - binaryValue (List.ofFn c)).natAbs ≤ δ then β
      else 0 := by
  have hc := binaryValue_lt_two_pow (List.ofFn c)
  have hy := binaryValue_lt_two_pow (List.ofFn y)
  rw [List.length_ofFn] at hc hy
  simp only [intervalFn, binaryValue_ofFn_highBits]
  exact if_congr (by omega) rfl rfl

/-- A key of the succinct `L_∞`-ball scheme: one DIF key and one additive offset per coordinate.
Party 1's offsets are `0`. -/
structure BallDIFKey (lam d w : ℕ) (G : Type*) where
  /-- Per-coordinate DIF keys. -/
  coordKeys : Fin d → DIFKey lam w G
  /-- Per-coordinate additive offsets. -/
  offsets : Fin d → G

/-- `d` independent DIF key pairs for the intervals `[a r, b r]` with payloads `β r`. -/
private noncomputable def difGenTuple (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) :
    {d : ℕ} → (Fin d → BitString w) → (Fin d → BitString w) → (Fin d → G) →
      ProbComp ((Fin d → DIFKey lam w G) × (Fin d → DIFKey lam w G))
  | 0, _, _, _ => pure (Fin.elim0, Fin.elim0)
  | _ + 1, a, b, β => do
    let k ← difGen prg lam m w conv convLeaf (a 0) (b 0) (β 0)
    let ks ← difGenTuple prg lam m w conv convLeaf (Fin.tail a) (Fin.tail b) (Fin.tail β)
    pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)

private theorem difEval_add_of_mem_support_difGenTuple (prg : List Bool → List Bool)
    (lam m w : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) :
    ∀ {d : ℕ} {a b : Fin d → BitString w} {β : Fin d → G} {ks : _ × _},
      ks ∈ (ProbComp.eval (difGenTuple prg lam m w conv convLeaf a b β)).support →
      ∀ r y, difEval prg conv convLeaf (ks.1 r) y + difEval prg conv convLeaf (ks.2 r) y =
        intervalFn (a r) (b r) (β r) y
  | 0, _, _, _, _, _, r, _ => r.elim0
  | _ + 1, a, b, β, _, h, r, y => by
    supp_cases h [difGenTuple] with ⟨k, hk, ks, hks, rfl⟩
    refine Fin.cases ?_ (fun r ↦ ?_) r
    · simpa using difEval_add_eq_intervalFn prg lam m w conv convLeaf _ _ _ hk y
    · simpa [Fin.tail] using
        difEval_add_of_mem_support_difGenTuple prg lam m w conv convLeaf hks r y

/-- **Key generation.** Samples uniform offsets `u`, then runs `difGen` on each clamped interval
`[highBits w (x r - δ), highBits w (x r + δ)]` with payload `Pi.single 0 v r - u r`. Party 0 keeps
the offsets `u`; Party 1's offsets are `0`. -/
noncomputable def ballDIFGen [Fintype G] (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    (x : Fin d → BitString w) (δ : ℕ) (v : G) :
    ProbComp (BallDIFKey lam d w G × BallDIFKey lam d w G) := do
  let u ← ProbComp.uniform (Fin d → G)
  let ks ← difGenTuple prg lam m w conv convLeaf
    (fun r ↦ highBits w (binaryValue (List.ofFn (x r)) - δ))
    (fun r ↦ highBits w (binaryValue (List.ofFn (x r)) + δ)) (Pi.single 0 v - u)
  pure (⟨ks.1, u⟩, ⟨ks.2, 0⟩)

/-- **Evaluation.** The sum over coordinates of the DIF evaluation plus the key's offset. -/
@[expose] def ballDIFEval (prg : List Bool → List Bool) {lam m d w : ℕ} (conv : BitString m → G)
    (convLeaf : BitString lam → G) (key : BallDIFKey lam d w G) (y : Fin d → BitString w) : G :=
  ∑ r, (difEval prg conv convLeaf (key.coordKeys r) (y r) + key.offsets r)

/-- On every generated key pair, coordinate `r` contributes the payload share if `y r` is within
`δ` of `x r` and Party 0's offset otherwise. -/
private theorem ballDIFEval_add_of_mem_support [Fintype G] (prg : List Bool → List Bool)
    (lam m w : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} {v : G} {K : BallDIFKey lam d w G × BallDIFKey lam d w G}
    (hK : K ∈ (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).support)
    (y : Fin d → BitString w) :
    ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y =
      ∑ r, if (bitsPoint y r - bitsPoint x r).natAbs ≤ δ then Pi.single 0 v r
        else K.1.offsets r := by
  supp_cases hK [ballDIFGen] with ⟨u, ks, hks, rfl⟩
  simp only [ballDIFEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := difEval_add_of_mem_support_difGenTuple prg lam m w conv convLeaf hks r (y r)
  rw [intervalFn_highBits] at h
  rw [Pi.zero_apply, add_zero, add_right_comm, h, bitsPoint, bitsPoint]
  split_ifs <;> simp

/-- **Correctness inside the ball.** For every generated key pair and every `y` in the `L_∞` ball
of radius `δ` around `x`, the two evaluations sum to the payload `v`. -/
theorem ballDIFEval_add_of_mem_ballLinf [Fintype G] (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} {v : G} {K : BallDIFKey lam d w G × BallDIFKey lam d w G}
    (hK : K ∈ (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).support)
    {y : Fin d → BitString w} (hy : bitsPoint y ∈ ballLinf δ (bitsPoint x)) :
    ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y = v := by
  have hclose := distLinf_le_iff.mp (mem_ballLinf_iff.mp hy)
  rw [ballDIFEval_add_of_mem_support prg lam m w conv convLeaf hK]
  simp [hclose, Finset.sum_pi_single']

/-- **Exact uniformity outside the ball.** At every `y` outside the `L_∞` ball of radius `δ`
around `x`, the sum of the two evaluations of a generated key pair is uniform on `G`, whatever the
payload `v`. -/
theorem map_ballDIFEval_add_of_not_mem_ballLinf [Fintype G] (prg : List Bool → List Bool)
    (lam m w : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} (v : G) {y : Fin d → BitString w}
    (hy : bitsPoint y ∉ ballLinf δ (bitsPoint x)) :
    (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
        (fun K ↦ ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y) =
      PMF.uniformOfFintype G := by
  classical
  let close : Fin d → Prop := fun r ↦ (bitsPoint y r - bitsPoint x r).natAbs ≤ δ
  let S := Finset.univ.filter fun r ↦ ¬ close r
  let C := ∑ r ∈ Finset.univ.filter close, Pi.single (0 : Fin d) v r
  obtain ⟨r, hr⟩ := not_forall.mp fun h ↦ hy (mem_ballLinf_iff.mpr (distLinf_le_iff.mpr h))
  have hoff : (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
      (fun K ↦ K.1.offsets) = PMF.uniformOfFintype (Fin d → G) := by
    simp only [ballDIFGen, pmf_norm, ProbComp.eval_uniform, PMF.bind_const, PMF.bind_pure]
  calc _ = ((ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
          (fun K ↦ K.1.offsets)).map (fun u ↦ C + ∑ r ∈ S, u r) := by
        rw [PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun K hK ↦ ?_
        rw [ballDIFEval_add_of_mem_support prg lam m w conv convLeaf hK, Finset.sum_ite]
        rfl
    _ = _ := by
        rw [hoff, show (fun u : Fin d → G ↦ C + ∑ r ∈ S, u r) = (C + ·) ∘ (∑ r ∈ S, · r) from rfl,
          ← PMF.map_comp,
          PMF.uniformOfFintype_map_sum S ⟨r, by simpa [S, close] using hr⟩,
          PMF.uniformOfFintype_map_add_left]

/-- Fixed-width wire encoding of a `ZMod (2 ^ m)` ball key: for each coordinate `r` in order, the
encoded DIF key `encodeDIFKey m (key.coordKeys r)` followed by the `m` low bits of
`key.offsets r`. -/
@[expose] def encodeBallDIFKey {lam d w : ℕ} (m : ℕ) (key : BallDIFKey lam d w (ZMod (2 ^ m))) :
    List Bool :=
  (List.ofFn fun r ↦ encodeDIFKey m (key.coordKeys r) ++ lowBits m (key.offsets r).val).flatten

/-- **Succinct keys.** A ball key has exactly
`d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m)` bits: linear in `d * w * (lam + m)` and
independent of the radius `δ`, whereas the ball has `(2 * δ + 1) ^ d` points. -/
@[simp] theorem length_encodeBallDIFKey {lam d w : ℕ} (m : ℕ)
    (key : BallDIFKey lam d w (ZMod (2 ^ m))) :
    (encodeBallDIFKey m key).length = d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m) := by
  simp [encodeBallDIFKey, List.sum_ofFn]

/- Non-vacuity at a clamping boundary: around `x = (3, 1)` with `w = 2` and `δ = 1`, the point
`(3, 0)` is inside the ball (its first coordinate needs the clamp at `2 ^ w - 1 = 3`), while
`(0, 1)` is outside (it would be inside under wraparound, since `3 + 1 ≡ 0 [MOD 4]`). -/
private example (prg : List Bool → List Bool) (conv : BitString 2 → ZMod 4)
    (convLeaf : BitString 2 → ZMod 4) (v : ZMod 4) :
    let x : Fin 2 → BitString 2 := ![highBits 2 3, highBits 2 1]
    (∃ K ∈ (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).support,
      ballDIFEval prg conv convLeaf K.1 ![highBits 2 3, highBits 2 0] +
        ballDIFEval prg conv convLeaf K.2 ![highBits 2 3, highBits 2 0] = v) ∧
    (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).map
        (fun K ↦ ballDIFEval prg conv convLeaf K.1 ![highBits 2 0, highBits 2 1] +
          ballDIFEval prg conv convLeaf K.2 ![highBits 2 0, highBits 2 1]) =
      PMF.uniformOfFintype (ZMod 4) := by
  intro x
  obtain ⟨K, hK⟩ := (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).support_nonempty
  refine ⟨⟨K, hK, ballDIFEval_add_of_mem_ballLinf prg 2 2 2 conv convLeaf hK ?_⟩,
    map_ballDIFEval_add_of_not_mem_ballLinf prg 2 2 2 conv convLeaf v ?_⟩
  all_goals
    simp only [mem_ballLinf_iff, distLinf_le_iff, Fin.forall_fin_two, bitsPoint, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, binaryValue_ofFn_highBits]
    norm_num

end Cslib.Crypto.Protocols.StructureAwarePSI
