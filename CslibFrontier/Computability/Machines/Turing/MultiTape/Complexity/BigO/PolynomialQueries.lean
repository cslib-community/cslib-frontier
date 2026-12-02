/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.GenericRAM.Native.Certificate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomially many queries with a common running-time factor

A polynomial-time procedure produces a list of queries. The answer procedure may take
superpolynomial time, but its time on each query is a common factor `T x` times a polynomial in
the encoded query, and its workspace is polynomial. Computing all answers costs only a
polynomial factor beyond `T x` and still uses polynomial space, including the full answer list.

The native list-mapping machine also gives a bound in terms of the actual query count, maximum
callback time, peak workspace and encoded answer length. The polynomial for preparing the queries
is independent of the callback.

## Main results

* `Turing.MultiTapeTM.ComputableInO.exists_map_queries_bound`: separate callback time,
  workspace and answer sizes on polynomial-time prepared queries.
* `Turing.MultiTapeTM.ComputableInO.polynomial_queries`: polynomially many queries preserve a
  common running-time factor and polynomial workspace.
* `Turing.MultiTapeTM.ComputableInO.polynomial_postprocessing`: polynomial postprocessing has
  the same preservation property when the producer uses polynomial space.
-/

public section

namespace Turing.MultiTapeTM.ComputableInO

open Cslib.GenericRAM

variable {α β γ : Type} {ei : α ↪ List Bool} {eq : β ↪ List Bool} {eo : γ ↪ List Bool}

/-- A computation within time `T x * U x` and space `V x`, for `U` and `V` polynomial in the
length `n` of the encoded input, runs within time `O(T x * (n + 1) ^ d)` and space
`O((n + 1) ^ d)` for some `d`. -/
private theorem exists_of_common_factor {f : α → γ} {Tm Sm T U V : α → ℕ}
    (h : ComputableInO f ei eo Tm Sm) (htime : ∀ x, Tm x ≤ T x * U x)
    (hspace : ∀ x, Sm x ≤ V x) (hU : PolyBounded (fun x => (ei x).length) U)
    (hV : PolyBounded (fun x => (ei x).length) V) :
    ∃ d : ℕ, ComputableInO f ei eo (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  obtain ⟨k, d, hk⟩ := (hU.add hV).exists_le
  refine ⟨d, h.mono k (fun x => ?_) (fun x => ?_)⟩
  · calc Tm x ≤ T x * U x := htime x
      _ ≤ T x * (k * ((ei x).length + 1) ^ d) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (hk x))
      _ = k * (T x * ((ei x).length + 1) ^ d) := by ring
      _ ≤ k * (T x * ((ei x).length + 1) ^ d + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · exact (hspace x).trans (((Nat.le_add_left _ _).trans (hk x)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- Map a native callback over polynomial-time prepared queries. The preparation polynomial is
fixed before the callback, its time and space bounds, and its encoded answer size. Only queries
that the preparer actually produces incur these costs. -/
theorem exists_map_queries_bound {queries : α → List β}
    (hq : ComputableInPolyTime queries ei (encList eq)) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ∀ (answer : β → γ) (T S : β → ℕ), ComputableInO answer eq eo T S →
      ∀ R Q L : α → ℕ,
      (∀ x, ∀ q ∈ queries x, T q ≤ R x) →
      (∀ x, ∀ q ∈ queries x, S q ≤ Q x) →
      (∀ x, ∀ q ∈ queries x, (eo (answer q)).length ≤ L x) →
      ComputableInO (fun x => (queries x).map answer) ei (encList eo)
        (fun x => P (ei x).length + ((queries x).length + 1) *
          (R x + (queries x).length * (L x + 1)))
        (fun x => P (ei x).length + Q x + (queries x).length * (L x + 1)) := by
  let prep := NativeCertificate.ofPolyTime hq
  have hprep := NativeCertificate.ofPolyTime_isPolynomial hq
  let size := fun x => (ei x).length
  let bytes := fun x => (encList eq (queries x)).length
  let overhead := fun x => 2 * size x + prep.time x + prep.space x +
    (bytes x + 1) * (3 * size x + 2 * bytes x + 1)
  have hbytes : PolyBounded size bytes := hq.polyBounded_length
  obtain ⟨c, d, hover⟩ := (show PolyBounded size overhead by
    dsimp only [overhead]; growth_poly).exists_le
  refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, ?_⟩
  intro answer T S ha R Q L ht hs hl
  have hid := ComputableInO.of_eq (f := id) (encIn := ei) (encMid := ei) (fun _ => rfl)
  have hmap := (ha.comp (ComputableInO.snd ei eq)).mapWith hid prep.computes
  have hmax {V : β → ℕ} {M : α → ℕ} (h : ∀ x, ∀ q ∈ queries x, V q ≤ M x) (x : α) :
      listMax (fun q => (encPair ei eq (x, q)).length + V q) (queries x) ≤
        2 * size x + bytes x + 1 + M x := by
    apply listMax_le
    intro q hq
    have := length_le_encList_of_mem eq hq
    have := h x q hq
    simp only [length_encPair, size, bytes]
    omega
  have hout (x : α) : (encList eo ((queries x).map answer)).length ≤
      (queries x).length * (2 * L x + 1) := by
    simpa only [List.length_map] using length_encList_le eo ((queries x).map answer)
      (b := L x) (List.forall_mem_map.mpr (hl x))
  apply hmap.mono 2 <;> intro x
  · have hbody := Nat.add_le_add (hout x) (hmax ht x)
    have hcost := Nat.mul_le_mul_left ((queries x).length + 1) hbody
    have hprepCost := Nat.mul_le_mul_right (3 * size x + 2 * bytes x + 1)
      (Nat.add_le_add_right (length_le_length_encList eq (queries x)) 1)
    have := hover x
    dsimp only [overhead, size, bytes, Function.comp_apply, id_eq] at *
    nlinarith
  · have hroom := Nat.le_mul_of_pos_left (3 * size x + 2 * bytes x + 1)
      (Nat.zero_lt_succ (bytes x))
    have := hover x
    have := hmax hs x
    have := hout x
    dsimp only [overhead, size, bytes, Function.comp_apply, id_eq] at *
    nlinarith

/-- Compute a polynomial-size list of answers while preserving the common running-time factor.
The constants `e`, `b`, and the resulting `d` are fixed before the input `x`. -/
theorem polynomial_queries {answer : α × β → γ} {queries : α → List β}
    {T : α → ℕ} {e b : ℕ}
    (ha : ComputableInO answer (encPair ei eq) eo
      (fun p => T p.1 * ((encPair ei eq p).length + 1) ^ e)
      (fun p => ((encPair ei eq p).length + 1) ^ b))
    (hq : ComputableInPolyTime queries ei (encList eq)) (hT : ∀ x, 1 ≤ T x) :
    ∃ d : ℕ, ComputableInO (fun x => (queries x).map fun q => answer (x, q))
      ei (encList eo) (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  let cq := NativeCertificate.ofPolyTime hq
  have hcq := NativeCertificate.ofPolyTime_isPolynomial hq
  let L := fun x => (ei x).length
  let Q := fun x => (encList eq (queries x)).length
  let B := fun x => 2 * L x + Q x + 2
  let O := fun x => (encList eo ((queries x).map fun q => answer (x, q))).length
  have hquery (x : α) (q : β) (h : q ∈ queries x) :
      (encPair ei eq (x, q)).length + 1 ≤ B x := by
    have := length_le_encList_of_mem eq h
    simp only [length_encPair]
    dsimp [B, L, Q]
    omega
  obtain ⟨c, hc⟩ := ha.length_le
  have hO : PolyBounded L O := by
    refine (by growth_poly : PolyBounded L
        fun x => Q x * (2 * (c * (B x ^ b + 1)) + 1)).mono fun x => ?_
    have hlen := length_encList_le eo ((queries x).map fun q => answer (x, q))
      (b := c * (B x ^ b + 1)) fun a ha => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hc (x, q)).trans (Nat.mul_le_mul_left c (Nat.add_le_add_right
          (Nat.pow_le_pow_left (hquery x q hq) b) 1))
    rw [List.length_map] at hlen
    exact hlen.trans (Nat.mul_le_mul_right _ (length_le_length_encList eq (queries x)))
  let U := fun x => L x + L x + cq.time x +
    (Q x + 1) * (L x + Q x + O x + B x ^ e)
  let V := fun x => L x + L x + cq.space x + L x + Q x + O x + B x ^ b
  have hmap := ha.mapWith
    (ComputableInO.of_eq (encIn := ei) (encMid := ei) fun _ => rfl) cq.computes
  refine exists_of_common_factor hmap (U := U) (V := V) (fun x => ?_) (fun x => ?_)
    (by growth_poly) (by growth_poly)
  · have hmax : listMax (fun q => T x * ((encPair ei eq (x, q)).length + 1) ^ e)
        (queries x) ≤ T x * B x ^ e :=
      listMax_le fun q hq => Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (hquery x q hq) e)
    have hlen : (queries x).length ≤ Q x := length_le_length_encList eq (queries x)
    have hfirst : L x + L x + cq.time x ≤ T x * (L x + L x + cq.time x) :=
      Nat.le_mul_of_pos_left _ (hT x)
    have hbody : L x + Q x + O x + T x * B x ^ e ≤
        T x * (L x + Q x + O x + B x ^ e) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (hT x)) _
    calc _ ≤ L x + L x + cq.time x +
          (Q x + 1) * (L x + Q x + O x + T x * B x ^ e) := by
            gcongr
      _ ≤ T x * (L x + L x + cq.time x) +
          (Q x + 1) * (T x * (L x + Q x + O x + B x ^ e)) :=
            Nat.add_le_add hfirst (Nat.mul_le_mul_left _ hbody)
      _ = T x * U x := by dsimp [U]; ring
  · have hmax : listMax (fun q => ((encPair ei eq (x, q)).length + 1) ^ b)
        (queries x) ≤ B x ^ b :=
      listMax_le fun q hq => Nat.pow_le_pow_left (hquery x q hq) b
    dsimp only [V, L, Q, O]
    omega

/-- Polynomial postprocessing of a polynomial-space result preserves the common time factor.
The producer itself need not run in polynomial time. -/
theorem polynomial_postprocessing {f : α → β} {g : β → γ} {T : α → ℕ} {e b : ℕ}
    (hf : ComputableInO f ei eq (fun x => T x * ((ei x).length + 1) ^ e)
      (fun x => ((ei x).length + 1) ^ b))
    (hg : ComputableInPolyTime g eq eo) (hT : ∀ x, 1 ≤ T x) :
    ∃ d : ℕ, ComputableInO (g ∘ f) ei eo (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  let cg := NativeCertificate.ofPolyTime hg
  have hcg := NativeCertificate.ofPolyTime_isPolynomial hg
  let L := fun x => (ei x).length
  have hlen : PolyBounded L (fun x => (eq (f x)).length) := by
    obtain ⟨c, hc⟩ := hf.length_le
    exact (by growth_poly : PolyBounded L fun x => c * ((L x + 1) ^ b + 1)).mono hc
  refine exists_of_common_factor (cg.computes.comp hf)
    (U := fun x => (L x + 1) ^ e + cg.time (f x)) (fun x => ?_) (fun _ => le_rfl)
    (by growth_poly) (by growth_poly)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (hT x)) _

end Turing.MultiTapeTM.ComputableInO
