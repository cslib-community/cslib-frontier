/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Polynomial-time iterated logarithm `Nat.logStar`

Computes `Nat.logStar` on binary natural numbers with unary output (`encNat → encUnary`) in
polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime.binary_logStar`). One base-two ceiling
logarithm step (`binary_clog_two`) brings the binary input down to a unary counter, after which a
linear-state unary loop iterates `Nat.clog 2` until reaching `≤ 1`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_logStar`: `Nat.logStar` is computable in
  polynomial time from binary (`encNat`) to unary (`encUnary`).
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- `Nat.logStar` is computable in polynomial time on binary naturals (`encNat → encUnary`). -/
@[fun_prop]
theorem binary_logStar : ComputableInPolyTime Nat.logStar encNat encUnary := by
  let step (st : ℕ × ℕ) : ℕ × ℕ := if st.1 ≤ 1 then st else (Nat.clog 2 st.1, st.2 + 1)
  have hstep : ComputableInPolyTime step (encProd encUnary encUnary)
      (encProd encUnary encUnary) := by
    unfold step; fun_prop
  obtain ⟨hiter, hspec⟩ := iterate_spec (encIn := encUnary) (encState := encProd encUnary encUnary)
    (count := id) (init := fun m => (m, 0)) (step := step) id' (by fun_prop) hstep
    (fun m i st => st.1 ≤ m ∧ st.2 ≤ i ∧ (st.1 ≤ 1 ∨ st.1 + i ≤ m) ∧
      Nat.logStar st.1 + st.2 = Nat.logStar m)
    (fun _ => by simp)
    (fun m i st _ h => by
      dsimp only [step]
      split_ifs with h1
      · exact ⟨h.1, by omega, Or.inl h1, h.2.2.2⟩
      · have hdrop : Nat.clog 2 st.1 < st.1 := by
          have hpow := Nat.lt_two_pow_self (n := st.1 - 1)
          have hle : Nat.clog 2 st.1 ≤ st.1 - 1 := Nat.clog_le_of_le_pow (by omega)
          omega
        have hprog : st.1 + i ≤ m := h.2.2.1.resolve_left h1
        have hls := Nat.logStar_of_two_le (by omega : 2 ≤ st.1)
        dsimp only
        exact ⟨by omega, by omega, Or.inr (by omega), by omega⟩)
    (size := fun m => 3 * m + 1) (polyBounded (by fun_prop))
    (fun m i st hi h => by
      simp only [length_encProd, encUnary_apply, List.length_replicate, id_eq] at hi ⊢
      omega)
  have hlogStar_u : ComputableInPolyTime Nat.logStar encUnary encUnary := by
    have heq (m : ℕ) : (step^[m] (m, 0)).2 = Nat.logStar m := by
      have h := hspec m
      simp only [id_eq] at h
      have hsmall : (step^[m] (m, 0)).1 ≤ 1 := by
        rcases h.2.2.1 with h1 | h2 <;> omega
      have hls0 := Nat.logStar_of_le_one hsmall
      omega
    simpa only [Function.comp_def, id_eq, heq] using hiter.snd'
  have hbody : ComputableInPolyTime
      (fun n : ℕ => if n ≤ 1 then 0 else Nat.logStar (Nat.clog 2 n) + 1) encNat encUnary := by
    fun_prop
  exact hbody.of_enc_eq fun n => by
    by_cases h : n ≤ 1
    · simp only [h, ↓reduceIte, Nat.logStar_of_le_one h]
    · simp only [h, ↓reduceIte, Nat.logStar_of_two_le (by omega : 2 ≤ n)]

end Turing.MultiTapeTM.ComputableInPolyTime
