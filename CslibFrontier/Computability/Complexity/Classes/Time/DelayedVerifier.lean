/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Y. R. Pei, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Time.DelayedPadding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Verifying delayed padding of NEXP languages

The native replay theorem describes certificates of every sufficiently large length.
We check that lower bound before using a replay. The replay string is the entire outer
certificate. The inner NP machine guesses the payload and checks the marker and guard.

## Main results

* `delayedPadding_mem_NSUBEXP_of_mem_NEXP` handles any polynomial-time slow guard on
  unary length pairs. Constructing the hard-slice recognizer remains open in #26405.

## References

* Y. R. Pei, *NSUBEXP ⊄ nonuniform NC¹ in Lean*, `PeaBrane/nsubexp-nc1-lean`,
  revision `bf0c051b9846a73c44347ded245cbba829d8864d`, `Delay.build_verifier` and
  `Delay.absorb`. Here we use nondeterministic branch choices instead of time-bounded
  acceptance on a tree encoding.
-/

public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM
open Ladner (capPow)

-- An overflowing exponential cannot pass the length test with a positive coefficient.
private theorem replay_threshold (c e l : ℕ) :
    c * capPow 2 e (l + 1) + c ≤ l ↔ c * 2 ^ e + c ≤ l := by
  unfold capPow
  rcases le_or_gt (2 ^ e) l with h | h
  · rw [min_eq_left (Nat.le_succ_of_le h)]
  rw [min_eq_right (show l + 1 ≤ 2 ^ e from h)]
  by_cases hc : c = 0
  · simp [hc]
  have h₁ := Nat.le_mul_of_pos_left (l + 1) (Nat.pos_of_ne_zero hc)
  have h₂ := Nat.le_mul_of_pos_left (2 ^ e) (Nat.pos_of_ne_zero hc)
  omega

private theorem replay_bound (c n q : ℕ) : c * q + c ≤ (n + q + 2) ^ (c + 1) := by
  have hc : c ≤ (n + q + 2) ^ c :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  rw [← Nat.mul_succ, pow_succ]
  exact Nat.mul_le_mul hc (by omega)

private def checkReplay (G : ℕ × ℕ → Bool) (V : List Bool × List Bool → Bool) (a c : ℕ)
    (p : (List Bool × List Bool) × List Bool) : Bool :=
  let z := p.1.1
  let w := p.1.2
  let x := p.2
  ((decide (z = x ++ [true] ++ List.replicate (z.length - (x.length + 1)) false) &&
    G (z.length, x.length)) &&
    decide (c * capPow 2 (x.length ^ a) (w.length + 1) + c ≤ w.length)) && V (x, w)

private theorem checkReplay_iff (G : ℕ × ℕ → Bool) (V : List Bool × List Bool → Bool)
    (a c : ℕ) (z w x : List Bool) :
    checkReplay G V a c ((z, w), x) = true ↔
      ((z = x ++ [true] ++ List.replicate (z.length - (x.length + 1)) false ∧
        G (z.length, x.length) = true) ∧ c * 2 ^ (x.length ^ a) + c ≤ w.length) ∧
        V (x, w) = true := by
  simp only [checkReplay, Bool.and_eq_true, decide_eq_true_eq, replay_threshold]

/-- A polynomial-time guard on unary length pairs that eventually bounds every fixed
power of the payload length turns any NEXP language into a single NSUBEXP language. -/
theorem delayedPadding_mem_NSUBEXP_of_mem_NEXP {H : Set (List Bool)} (hH : H ∈ NEXP encBits)
    {G : ℕ × ℕ → Bool} (hG : ComputableInPolyTime G (encProd encUnary encUnary) encBool)
    (slow : ∀ i : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, G (n, m) = true → m ^ i ≤ n) :
    delayedPadding H (fun n m => G (n, m) = true) ∈ NSUBEXP encBits := by
  obtain ⟨a, ha⟩ := mem_NEXP_iff.mp hH
  obtain ⟨V, c, htime, spec⟩ := exists_verifier_of_mem_NTIME ha
  simp only [encBits_apply] at spec
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    htime.computableInPolyTime (by growth_poly) (by growth_poly)
  let B := {p : List Bool × List Bool | ∃ x, checkReplay G V a c (p, x) = true}
  have hB : B ∈ NP (encProd encBits encBits) := by
    refine mem_NP_of_check (p := Polynomial.X) Decoder.bits (check := checkReplay G V a c)
      ?_ (fun _ x hx => ⟨x, hx⟩) ?_
    · unfold checkReplay
      polytime
    · rintro ⟨z, w⟩ ⟨x, hx⟩
      refine ⟨x, hx, ?_⟩
      rw [Polynomial.eval_X]
      refine le_trans ?_ (length_le_encProd_left encBits encBits (z, w))
      obtain ⟨⟨⟨he, _⟩, _⟩, _⟩ := (checkReplay_iff G V a c z w x).mp hx
      have hl := congrArg List.length he
      simp only [List.length_append, List.length_replicate] at hl
      simp only [encBits_apply]
      omega
  refine delayedPadding_mem_NSUBEXP_of_NP slow hB ?_ a (c + 1) ?_
  · rintro z w ⟨x, hx⟩
    obtain ⟨⟨⟨he, hg⟩, hl⟩, hv⟩ := (checkReplay_iff G V a c z w x).mp hx
    exact ⟨x, (spec x w.length hl).mpr ⟨w, rfl, hv⟩, _, he, hg⟩
  · intro z x hx k he hg
    obtain ⟨w, hw, hv⟩ := (spec x (c * 2 ^ (x.length ^ a) + c) le_rfl).mp hx
    refine ⟨w, ⟨x, (checkReplay_iff G V a c z w x).mpr ⟨⟨⟨?_, hg⟩, hw.ge⟩, hv⟩⟩,
      hw.le.trans (replay_bound c z.length _)⟩
    have hl : z.length = x.length + 1 + k := by simp [he]
    rw [hl, Nat.add_sub_cancel_left]
    exact he

end Cslib.Complexity
