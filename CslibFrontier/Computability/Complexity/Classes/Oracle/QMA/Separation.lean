/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Aaronson–Kuperberg Stage Diagonalization (`QMA^U ⊄ QCMA^U`)

Diagonalizes across the countable family of all polynomial-time uniform unitary-oracle verifier
families (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) to construct an explicit reflection
oracle `U : UnitaryOracle` (`Cslib.Quantum.IsReflectionOracle U`) whose unary marked-state language
`unitaryMarkedLanguage U` lies in `QMAWithUnitaryOracle U encBits` (by
`Cslib.Complexity.unitaryMarkedLanguage_mem_QMAWithUnitaryOracle`) but outside
`QCMAWithUnitaryOracle U encBits` [Aaronson and Kuperberg][AaronsonKuperberg2007].

## Proof outline

We apply `Cslib.Complexity.exists_forall_of_blocks` over the countable family of uniform
unitary-oracle verifier families `UniformUnitaryOracleVerifierFamily`. Given a protected arity
bound `m`, the stage for `V` selects an arity `n > m` large enough that
`288 * T ^ 2 * (w + 1) < 2 ^ n`, where `T = (V.description n).instructions.queryCountAt n` and
`w = (V.description n).witnessLength` (guaranteed to exist by the polynomial resource bound
`UniformUnitaryOracleVerifierFamily.exists_poly_bound` and
`Cslib.PolynomiallyBounded.eventually_lt_two_pow`).

Starting from the current partial oracle `U₀` (which is `1` at every arity `> m`, and in
particular at `n`):

* If some classical witness `y : Fin w → Bool` causes `V` to accept `1^n` with probability
  `> 1 / 3` under `U₀`, we leave arity `n` as `1`, defeating soundness of `V` on
  `1^n ∉ unitaryMarkedLanguage U`.
* Otherwise every classical witness accepts with probability `≤ 1 / 3` under `U₀`. By
  `Cslib.Quantum.exists_phaseState_forall_witness_acceptProb_close` at `ε = 1 / 3`, there exists a
  Boolean phase state `phaseState f` whose planted reflection shifts the acceptance probability
  by strictly less than `1 / 3` on every classical witness `y` (so every classical witness accepts
  with probability `< 2 / 3`), defeating completeness on `1^n ∈ unitaryMarkedLanguage U`.

Because the new freeze bound `max n maxQueryArity` exceeds the maximum query arity of `V` on `1^n`,
no subsequent stage ever alters any arity queried by this stage. Assembling the reflection-gate
blocks via `Cslib.Complexity.exists_forall_of_blocks` preserves `IsReflectionOracle U` and defeats
every `QCMA^U` verifier simultaneously.

## Scientific scope

This establishes the unconditional **quantum (unitary) oracle** separation
`∃ U : UnitaryOracle, QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. Whether `QMA` and `QCMA` can be
separated relative to a standard **classical** Boolean language oracle remains an open problem.

## Main results

* `Cslib.Complexity.exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle`:
  existence of a reflection oracle `U` with
  `unitaryMarkedLanguage U ∉ QCMAWithUnitaryOracle U encBits`.
* `Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle`:
  `∃ U : UnitaryOracle, QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits`
  [Aaronson and Kuperberg][AaronsonKuperberg2007].

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
-/

public section

namespace Cslib.Complexity

open Finset Filter Quantum Turing.MultiTapeTM

/-! ### Stage length existence from polynomial resource bounds -/

private theorem exists_stageLen (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ n : ℕ, B < n ∧
      288 * (((V.description n).instructions.queryCountAt n : ℝ) ^ 2) *
        (((V.description n).witnessLength : ℝ) + 1) < (2 : ℝ) ^ n := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let g : ℕ → ℕ := fun n => 288 * (c * (n + 1) ^ d) ^ 2 * (c * (n + 1) ^ d + 1)
  have hg : Cslib.PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  have hev := hg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max (B + 1) N, by omega, ?_⟩
  set n := max (B + 1) N
  have hlt_nat : g n < 2 ^ n := hN n (le_max_right _ _)
  have hbound := hpoly n
  have hT : (V.description n).instructions.queryCountAt n ≤ c * (n + 1) ^ d :=
    (UnitaryOracleCircuit.queryCountAt_le_length n _).trans (by omega)
  have hm : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
  have hnat :
      288 * (V.description n).instructions.queryCountAt n ^ 2 *
          ((V.description n).witnessLength + 1) < 2 ^ n := by
    refine lt_of_le_of_lt ?_ hlt_nat
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 288 (Nat.pow_le_pow_left hT 2))
      (Nat.add_le_add_right hm 1)
  exact_mod_cast hnat

/-! ### Stage-by-stage diagonalization construction -/

/-- **Existence of a reflection oracle defeating every `QCMA^U` verifier**: there exists a
reflection oracle `U : UnitaryOracle` such that
`unitaryMarkedLanguage U ∉ QCMAWithUnitaryOracle U encBits`. -/
theorem exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle :
    ∃ U : UnitaryOracle,
      IsReflectionOracle U ∧ unitaryMarkedLanguage U ∉ QCMAWithUnitaryOracle U encBits := by
  classical
  let ReflBlock (r : ℕ) : Type :=
    { G : Gate r // G = 1 ∨ ∃ ψ : Qubits r, ∃ hψ : ‖ψ‖ = 1, G = reflectGate ψ hψ }
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := UniformUnitaryOracleVerifierFamily)
    (Block := ReflBlock) (fun _ => ⟨1, .inl rfl⟩)
    (fun V c => ∃ x : List Bool,
      ¬((x ∈ unitaryMarkedLanguage (fun r => (c r).val) →
            ∃ y, 2 / 3 ≤ V.acceptProb (fun r => (c r).val) x (ket y)) ∧
        (x ∉ unitaryMarkedLanguage (fun r => (c r).val) →
            ∀ y, V.acceptProb (fun r => (c r).val) x (ket y) ≤ 1 / 3)))
    fun V b m hbm => by
      obtain ⟨n, hmn, hparam⟩ := exists_stageLen V m
      let U₀ : UnitaryOracle := fun r => (b r).val
      have hUn : U₀ n = 1 := congrArg Subtype.val (hbm n hmn)
      set x : List Bool := List.replicate n true
      have hxlen : x.length = n := List.length_replicate
      set m' : ℕ := max n (V.description n).instructions.maxQueryArity
      by_cases hsound : ∃ y, (1 / 3 : ℝ) < V.acceptProb U₀ x (ket y)
      · obtain ⟨y, hy⟩ := hsound
        refine ⟨m', b, fun r hr => hbm r (by omega), fun _ _ => rfl,
          fun c hc => ⟨x, fun ⟨_, hno⟩ => ?_⟩⟩
        have hnotmem : x ∉ unitaryMarkedLanguage (fun r => (c r).val) := fun ⟨n', _, hxeq, hne⟩ =>
          have hnn : n' = n := by simpa [x] using (congrArg List.length hxeq).symm
          hne (hnn ▸ (congrArg Subtype.val (hc n (le_max_left _ _))).trans hUn)
        have hacc : V.acceptProb (fun r => (c r).val) x (ket y) = V.acceptProb U₀ x (ket y) :=
          V.acceptProb_congr_of_oracle_eq x (ket y) fun r hr =>
            congrArg Subtype.val (hc r ((hxlen ▸ hr).trans (le_max_right _ _)))
        linarith [hno hnotmem y]
      · push Not at hsound
        obtain ⟨f, hf⟩ := exists_phaseState_forall_witness_acceptProb_close hUn
          (V.description x.length).instructions (V.wellFormed x.length).instructions
          (fun y => V.initialState x (ket y))
          (fun y => by rw [LinearIsometry.norm_map, norm_ket])
          (by norm_num : (0 : ℝ) < 1 / 3) (hxlen.symm ▸ by linarith)
        let blk : ReflBlock n :=
          ⟨reflectGate (phaseState f) (norm_phaseState f), .inr ⟨_, _, rfl⟩⟩
        refine ⟨m', Function.update b n blk,
          fun r hr => (Function.update_of_ne (by omega) _ _).trans (hbm r (by omega)),
          fun r hr => Function.update_of_ne (by omega) _ _,
          fun c hc => ⟨x, fun ⟨hyes, _⟩ => ?_⟩⟩
        obtain ⟨y, hy⟩ := hyes ⟨n, by omega, rfl, by
          dsimp only
          rw [hc n (le_max_left _ _), Function.update_self]
          exact reflectGate_ne_one _ _⟩
        have hacc : V.acceptProb (fun r => (c r).val) x (ket y) =
            V.acceptProb (plantReflection U₀ n (phaseState f) (norm_phaseState f)) x (ket y) :=
          V.acceptProb_congr_of_oracle_eq x (ket y) fun r hr => by
            rw [congrArg Subtype.val (hc r ((hxlen ▸ hr).trans (le_max_right _ _)))]
            by_cases hrn : r = n
            · subst hrn
              simp [blk, Function.update_self]
            · rw [Function.update_of_ne hrn, plantReflection_ne _ _ _ hrn]
        have hclose :
            V.acceptProb (plantReflection U₀ n (phaseState f) (norm_phaseState f)) x (ket y) -
              V.acceptProb U₀ x (ket y) < 1 / 3 := (abs_lt.mp (hf y)).2
        linarith [hsound y]
  exact ⟨fun r => (b r).val, fun r => (b r).property,
    fun ⟨V, hV⟩ => (hb V).elim fun x hx => hx (hV x)⟩

/-- **Aaronson–Kuperberg Unconditional Quantum-Oracle Separation (`QCMA^U ⊂ QMA^U`)**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a unitary oracle `U`
relative to which `QCMAWithUnitaryOracle U encBits` is strictly contained in
`QMAWithUnitaryOracle U encBits`. -/
theorem exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle :
    ∃ U : UnitaryOracle,
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits := by
  obtain ⟨U, hU, hnot⟩ :=
    exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle
  exact ⟨U, QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U encBits,
    fun hsub => hnot (hsub (unitaryMarkedLanguage_mem_QMAWithUnitaryOracle hU))⟩

end Cslib.Complexity
