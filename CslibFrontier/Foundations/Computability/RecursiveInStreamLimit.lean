/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInStream

/-!
# The limit operator on Baire space is not computable relative to any oracle

The limit operator `Nat.RecursiveIn.limStream` is the partial map on Baire space that reads an
input `z : ℕ → ℕ` as a double sequence `s ↦ z (Nat.pair n s)` for each `n` and returns the
sequence of eventual values. It is defined exactly when every row is eventually constant. It is
the type-2 analogue of the jump: the limit of a sequence of approximations is not a continuous
operation, and by the continuity theorem of `RecursiveInStream` no oracle computes it.

*Source mapping.* The operator is the limit map of Baire space of [BrattkaGherardiPauly2018],
Section 6 (p. 16), which reads its input as a tupled sequence of points of Baire space; here the
point at stage `s` is `n ↦ z (Nat.pair n s)`, and the domain is restricted to sequences that are
eventually constant in each coordinate, which is convergence in Baire space. Its Theorem 6.7
(p. 18) shows that this map is strongly Weihrauch equivalent to the jump. The discontinuity of the
limit map is standard; no locator is claimed for it, and the proof here is a direct application of
the continuity theorem.

## Main definitions

* `Nat.RecursiveIn.limStream`: the limit operator, as a partial map on Baire space.

## Main results

* `Nat.RecursiveIn.mem_limStream`: `y` is the limit of `z` when every row of `z` is eventually
  `y n`.
* `Nat.RecursiveIn.limStream_const`: the limit is defined on, and computes the expected value at,
  the sequences that do not depend on the stage.
* `Nat.RecursiveIn.not_continuous_get_limStream`: the limit operator is not continuous on its
  domain.
* `Nat.RecursiveIn.not_streamComputableIn_limStream`: for no total oracle `p` is `limStream`
  computable relative to `p`.

## Implementation notes

The witness for discontinuity is the sequence `z_k` whose row `0` is `0` before stage `k` and `1`
from stage `k` on, and all of whose other rows are `0`. It converges in Baire space to the zero
input, whose limit is `0`, while the limit of each `z_k` has entry `0` equal to `1`.
-/

public section

open PiNat Filter

namespace Nat.RecursiveIn

/-- The *limit operator* on Baire space, as a partial map. An input `z : ℕ → ℕ` is read as the
double sequence `s ↦ z (Nat.pair n s)` for each `n`. The input is in the domain when, for every
`n`, this sequence is eventually constant, and the value at `n` is its eventual value. -/
noncomputable def limStream : (ℕ → ℕ) →. (ℕ → ℕ) := fun z =>
  ⟨∀ n, ∃ v, ∀ᶠ s in atTop, z (Nat.pair n s) = v, fun h n => (h n).choose⟩

/-- `y` is the limit of `z` exactly when every row `s ↦ z (Nat.pair n s)` is eventually `y n`. -/
theorem mem_limStream {z y : ℕ → ℕ} :
    y ∈ limStream z ↔ ∀ n, ∀ᶠ s in atTop, z (Nat.pair n s) = y n := by
  refine ⟨fun ⟨h, hy⟩ n => ?_, fun h => ⟨fun n => ⟨y n, h n⟩, funext fun n => ?_⟩⟩
  · rw [← hy]
    exact (h n).choose_spec
  · have hc : ∃ v, ∀ᶠ s in atTop, z (Nat.pair n s) = v := ⟨y n, h n⟩
    obtain ⟨s, hs, hs'⟩ := (hc.choose_spec.and (h n)).exists
    exact hs.symm.trans hs'

/-- The limit is defined on, and computes the expected value at, the sequences that do not depend
on the stage: the limit of `fun m => y m.unpair.1` is `y`. -/
theorem limStream_const (y : ℕ → ℕ) : y ∈ limStream fun m => y m.unpair.1 :=
  mem_limStream.2 fun n => Eventually.of_forall fun s => by simp only [Nat.unpair_pair]

/-- The sequence whose row `0` is `0` before stage `k` and `1` from stage `k` on, and whose other
rows are `0`. -/
private def stepSeq (k m : ℕ) : ℕ := if m.unpair.1 = 0 ∧ k ≤ m.unpair.2 then 1 else 0

private theorem stepSeq_mem_cylinder (k : ℕ) : stepSeq k ∈ cylinder (fun _ => 0) k := by
  refine mem_cylinder_iff.2 fun i hi => ?_
  have : ¬ k ≤ i.unpair.2 := fun h => absurd (h.trans (Nat.unpair_right_le i)) (by omega)
  simp only [stepSeq, this, and_false, ite_false]

private theorem stepSeq_mem_limStream (k : ℕ) :
    (fun n => if n = 0 then 1 else 0) ∈ limStream (stepSeq k) := by
  refine mem_limStream.2 fun n => ?_
  rw [eventually_atTop]
  exact ⟨k, fun s hs => by by_cases hn : n = 0 <;> simp [stepSeq, hn, hs]⟩

/-- **The limit operator is discontinuous.** Restricted to its domain, `limStream` is not
continuous: the inputs `stepSeq k` converge to the zero input, which has limit `0`, while their
limits have entry `0` equal to `1`. -/
theorem not_continuous_get_limStream :
    ¬ Continuous fun x : limStream.Dom => (limStream x).get x.property := by
  intro h
  have h0 : (fun _ => 0 : ℕ → ℕ) ∈ limStream fun _ => 0 :=
    mem_limStream.2 fun n => Eventually.of_forall fun s => rfl
  obtain ⟨k, hk⟩ := Code.continuous_get_iff_forall_exists_cylinder.1 h _ _ h0 0
  exact one_ne_zero (hk _ (stepSeq_mem_cylinder k) _ (stepSeq_mem_limStream k))

/-- **The limit operator is not computable relative to any oracle.** For every total oracle `p`,
the limit operator `limStream` is not computable relative to `p`: computable maps are continuous
on their domain, and `limStream` is not. This is the type-2 analogue of the jump: the limit is
not computable, however much oracle information is supplied. -/
theorem not_streamComputableIn_limStream (p : ℕ → ℕ) :
    ¬ StreamComputableIn (p : ℕ →. ℕ) limStream :=
  fun h => not_continuous_get_limStream h.continuous_get

end Nat.RecursiveIn
