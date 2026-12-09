/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration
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

Let `enum : ℕ → UniformUnitaryOracleVerifierFamily` enumerate all uniform unitary-oracle verifier
families. Stage `k` selects an arity `n_k` strictly above all previously chosen arities and
maximum query arities of stages `< k`, and large enough that
`288 * T_k ^ 2 * (m_k + 1) < 2 ^ n_k`, where
`T_k = ((enum k).description n_k).instructions.queryCountAt n_k` and
`m_k = ((enum k).description n_k).witnessLength` (guaranteed to exist by the polynomial
resource bound `UniformUnitaryOracleVerifierFamily.exists_poly_bound` and
`Cslib.PolynomiallyBounded.eventually_lt_two_pow`).

Starting from the stage-`k` partial oracle `U_k` (which is `1` at every arity `> bound_k`, and in
particular at `n_k`):

* If some classical witness `y : Fin m_k → Bool` causes `enum k` to accept `1^{n_k}` with
  probability `> 1 / 3` under `U_k`, we leave arity `n_k` as `1`, defeating soundness of `enum k`
  on `1^{n_k} ∉ unitaryMarkedLanguage U`.
* Otherwise every classical witness accepts with probability `≤ 1 / 3` under `U_k`. By
  `Cslib.Quantum.exists_phaseState_forall_witness_acceptProb_close` at `ε = 1 / 3`, there exists a
  Boolean phase state `phaseState f_k` whose planted reflection shifts the acceptance probability
  by strictly less than `1 / 3` on every classical witness `y` (so every classical witness accepts
  with probability `< 2 / 3`), defeating completeness on `1^{n_k} ∈ unitaryMarkedLanguage U`.

Because `bound_k` exceeds the maximum query arity of stage `k`, no subsequent stage ever alters any
arity queried by stage `k`. Passing to the limit oracle `U r := (stageState (r + 1)).oracle r`
preserves `IsReflectionOracle U` and defeats every `QCMA^U` verifier simultaneously.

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
    refine ⟨3 * d + 1, ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (288 * (c + 1) ^ 3 * 2 ^ (3 * d + 1)))] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnC : 288 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) ≤ n := (le_max_right _ _).trans hn
    have hadd : n + 1 ≤ 2 * n := by omega
    have hpow : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by
      calc (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left hadd d
        _ = 2 ^ d * n ^ d := mul_pow 2 n d
    have h1 : c * (n + 1) ^ d ≤ (c + 1) * 2 ^ d * n ^ d := by
      calc c * (n + 1) ^ d ≤ (c + 1) * (2 ^ d * n ^ d) :=
            Nat.mul_le_mul (Nat.le_succ c) hpow
        _ = (c + 1) * 2 ^ d * n ^ d := (mul_assoc _ _ _).symm
    have h2 : c * (n + 1) ^ d + 1 ≤ (c + 1) * 2 ^ (d + 1) * n ^ d := by
      have hpos : 1 ≤ (c + 1) * 2 ^ d * n ^ d :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) (Nat.two_pow_pos d))
          (Nat.pow_pos (by omega))
      calc c * (n + 1) ^ d + 1
          ≤ (c + 1) * 2 ^ d * n ^ d + (c + 1) * 2 ^ d * n ^ d := Nat.add_le_add h1 hpos
        _ = (c + 1) * 2 ^ (d + 1) * n ^ d := by ring
    have hmul :
        g n ≤ 288 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by
      dsimp only [g]
      calc
        288 * (c * (n + 1) ^ d) ^ 2 * (c * (n + 1) ^ d + 1)
          ≤ 288 * ((c + 1) * 2 ^ d * n ^ d) ^ 2 * ((c + 1) * 2 ^ (d + 1) * n ^ d) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 288 (Nat.pow_le_pow_left h1 2)) h2
        _ = 288 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by ring
    exact hmul.trans (by
      calc 288 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d)
          ≤ n * n ^ (3 * d) := Nat.mul_le_mul_right _ hnC
        _ = n ^ (3 * d + 1) := by rw [pow_succ, mul_comm])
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

private structure DiagState where
  oracle : UnitaryOracle
  bound : ℕ
  isRefl : IsReflectionOracle oracle
  trivAbove : ∀ r, bound < r → oracle r = 1

private theorem exists_diagPhase (V : UniformUnitaryOracleVerifierFamily) (st : DiagState) :
    let n := Classical.choose (exists_stageLen V st.bound)
    let x := List.replicate n true
    ∃ f : (Fin n → Bool) → Bool,
      ∀ y : Fin (V.description x.length).witnessLength → Bool,
        |V.acceptProb (plantReflection st.oracle n (phaseState f) (norm_phaseState f)) x (ket y) -
          V.acceptProb st.oracle x (ket y)| < 1 / 3 := by
  intro n x
  have hnspec := Classical.choose_spec (exists_stageLen V st.bound)
  have hUn : st.oracle n = 1 := st.trivAbove n hnspec.1
  have hxlen : x.length = n := List.length_replicate
  have hparam' :
      32 * (((V.description x.length).instructions.queryCountAt n : ℝ) ^ 2) *
        (((V.description x.length).witnessLength : ℝ) + 1) < (1 / 3 : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    rw [hxlen]; linarith [hnspec.2]
  simpa only [UniformUnitaryOracleVerifierFamily.acceptProb,
    UniformUnitaryOracleVerifierFamily.run] using
    exists_phaseState_forall_witness_acceptProb_close hUn
      (V.description x.length).instructions (V.wellFormed x.length).instructions
      (fun y => V.initialState x (ket y))
      (fun y => by rw [LinearIsometry.norm_map, norm_ket])
      (by norm_num : (0 : ℝ) < 1 / 3) hparam'

private noncomputable def diagStep (V : UniformUnitaryOracleVerifierFamily)
    (st : DiagState) : ℕ × DiagState :=
  open Classical in
  let n : ℕ := Classical.choose (exists_stageLen V st.bound)
  let hB : st.bound < n := (Classical.choose_spec (exists_stageLen V st.bound)).1
  let x : List Bool := List.replicate n true
  let nextBound : ℕ := max n ((V.description n).instructions.maxQueryArity)
  (n,
    if _hsound : ∃ y : Fin (V.description x.length).witnessLength → Bool,
        (1 / 3 : ℝ) < V.acceptProb st.oracle x (ket y) then
      { oracle := st.oracle
        bound := nextBound
        isRefl := st.isRefl
        trivAbove := fun r hr =>
          st.trivAbove r (lt_of_lt_of_le hB ((le_max_left n _).trans hr.le)) }
    else
      let f := Classical.choose (exists_diagPhase V st)
      let U' := plantReflection st.oracle n (phaseState f) (norm_phaseState f)
      { oracle := U'
        bound := nextBound
        isRefl := fun k => by
          by_cases hkn : k = n
          · subst hkn
            exact Or.inr ⟨phaseState f, norm_phaseState f, plantReflection_self ..⟩
          · rw [show U' k = st.oracle k from plantReflection_ne st.oracle _ _ hkn]
            exact st.isRefl k
        trivAbove := fun r hr => by
          have hrn : r ≠ n := by
            have := (le_max_left n ((V.description n).instructions.maxQueryArity)).trans_lt hr
            omega
          rw [show U' r = st.oracle r from plantReflection_ne st.oracle _ _ hrn]
          exact st.trivAbove r (lt_of_lt_of_le hB ((le_max_left n _).trans hr.le)) })

private noncomputable def diagSeq (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    ℕ → DiagState
  | 0 =>
    { oracle := fun _ => 1
      bound := 0
      isRefl := fun _ => Or.inl rfl
      trivAbove := fun _ _ => rfl }
  | k + 1 => (diagStep (enum k) (diagSeq enum k)).2

private noncomputable def diagStageLen (enum : ℕ → UniformUnitaryOracleVerifierFamily) (k : ℕ) :
    ℕ :=
  (diagStep (enum k) (diagSeq enum k)).1

private theorem diagStep_spec (V : UniformUnitaryOracleVerifierFamily) (st : DiagState) :
    let res := diagStep V st
    let n := res.1
    let st' := res.2
    st.bound < n ∧
    n ≤ st'.bound ∧
    (V.description n).instructions.maxQueryArity ≤ st'.bound ∧
    (∀ r ≤ st.bound, st'.oracle r = st.oracle r) ∧
    ((st'.oracle n = 1 ∧
        ∃ y : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
          (1 / 3 : ℝ) < V.acceptProb st'.oracle (List.replicate n true) (ket y)) ∨
     (st'.oracle n ≠ 1 ∧
        ∀ y : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
          V.acceptProb st'.oracle (List.replicate n true) (ket y) < 2 / 3)) := by
  classical
  unfold diagStep
  dsimp only
  set n : ℕ := Classical.choose (exists_stageLen V st.bound)
  have hB : st.bound < n := (Classical.choose_spec (exists_stageLen V st.bound)).1
  split_ifs with hsound
  · refine ⟨hB, le_max_left n _, le_max_right n _, fun _ _ => rfl,
      Or.inl ⟨st.trivAbove n hB, hsound⟩⟩
  · push Not at hsound
    have hf := Classical.choose_spec (exists_diagPhase V st)
    refine ⟨hB, le_max_left n _, le_max_right n _, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro r hr
      exact plantReflection_ne st.oracle _ _ (by omega)
    · dsimp only
      rw [plantReflection_self]
      exact reflectGate_ne_one _ _
    · intro y
      have hclose := (abs_lt.mp (hf y)).2
      have hbase := hsound y
      linarith

private theorem diagSeq_bound_strictMono (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    StrictMono (fun k => (diagSeq enum k).bound) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hsp := diagStep_spec (enum k) (diagSeq enum k)
  exact lt_of_lt_of_le hsp.1 hsp.2.1

private theorem le_diagSeq_bound (enum : ℕ → UniformUnitaryOracleVerifierFamily) (k : ℕ) :
    k ≤ (diagSeq enum k).bound := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (diagSeq enum k).bound < (diagSeq enum (k + 1)).bound :=
      diagSeq_bound_strictMono enum (Nat.lt_succ_self k)
    omega

private theorem diagSeq_oracle_stable (enum : ℕ → UniformUnitaryOracleVerifierFamily)
    {k j r : ℕ} (hkj : k ≤ j) (hr : r ≤ (diagSeq enum k).bound) :
    (diagSeq enum j).oracle r = (diagSeq enum k).oracle r := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hbound_le : (diagSeq enum k).bound ≤ (diagSeq enum m).bound :=
      (diagSeq_bound_strictMono enum).monotone hkm
    have hstep := (diagStep_spec (enum m) (diagSeq enum m)).2.2.2.1 r (hr.trans hbound_le)
    exact hstep.trans ih

/-- **Existence of a reflection oracle defeating every `QCMA^U` verifier**: there exists a
reflection oracle `U : UnitaryOracle` such that
`unitaryMarkedLanguage U ∉ QCMAWithUnitaryOracle U encBits`. -/
theorem exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle :
    ∃ U : UnitaryOracle,
      IsReflectionOracle U ∧ unitaryMarkedLanguage U ∉ QCMAWithUnitaryOracle U encBits := by
  have : Nonempty UniformUnitaryOracleVerifierFamily := ⟨markedStateVerifier⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat UniformUnitaryOracleVerifierFamily
  let U : UnitaryOracle := fun r => (diagSeq enum (r + 1)).oracle r
  have hU_eq (k r : ℕ) (hr : r ≤ (diagSeq enum k).bound) :
      U r = (diagSeq enum k).oracle r := by
    by_cases hk : k ≤ r + 1
    · exact diagSeq_oracle_stable enum hk hr
    · have hrk : r + 1 ≤ k := by omega
      have hrb : r ≤ (diagSeq enum (r + 1)).bound := by
        have := le_diagSeq_bound enum (r + 1); omega
      exact (diagSeq_oracle_stable enum hrk hrb).symm
  have hU_refl : IsReflectionOracle U := fun r => (diagSeq enum (r + 1)).isRefl r
  refine ⟨U, hU_refl, ?_⟩
  rintro ⟨V, hV⟩
  obtain ⟨k, rfl⟩ := henum V
  have hsp := diagStep_spec (enum k) (diagSeq enum k)
  set n := diagStageLen enum k
  have hn_pos : 1 ≤ n := by
    have hlt : (diagSeq enum k).bound < n := hsp.1
    omega
  have hn_le_bound : n ≤ (diagSeq enum (k + 1)).bound := hsp.2.1
  have hmax_le_bound :
      ((enum k).description n).instructions.maxQueryArity ≤ (diagSeq enum (k + 1)).bound :=
    hsp.2.2.1
  have hUn : U n = (diagSeq enum (k + 1)).oracle n := hU_eq (k + 1) n hn_le_bound
  set x : List Bool := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  have hacc_eq (y : Fin ((enum k).description x.length).witnessLength → Bool) :
      (enum k).acceptProb U x (ket y) =
        (enum k).acceptProb (diagSeq enum (k + 1)).oracle x (ket y) := by
    refine (enum k).acceptProb_congr_of_oracle_eq x (ket y) fun r hr => ?_
    rw [hxlen] at hr
    exact hU_eq (k + 1) r (hr.trans hmax_le_bound)
  rcases hsp.2.2.2.2 with ⟨h1, ⟨y, hy⟩⟩ | ⟨hne1, hall⟩
  · -- Soundness defeated: `x ∉ unitaryMarkedLanguage U`, yet `y` accepts with prob `> 1 / 3`.
    have hnotmem : x ∉ unitaryMarkedLanguage U := by
      rintro ⟨n', _, hxeq, hne'⟩
      have hlen_eq : n = n' := by
        have := congrArg List.length hxeq
        simp only [x, List.length_replicate] at this
        exact this
      subst hlen_eq
      exact hne' (hUn.trans h1)
    have hsound := (hV x).2 hnotmem y
    change (enum k).acceptProb U x (ket y) ≤ 1 / 3 at hsound
    rw [hacc_eq y] at hsound
    have hy' : (1 / 3 : ℝ) < (enum k).acceptProb (diagSeq enum (k + 1)).oracle x (ket y) := hy
    linarith
  · -- Completeness defeated: `x ∈ unitaryMarkedLanguage U`, yet every `y` accepts with `< 2 / 3`.
    have hmem : x ∈ unitaryMarkedLanguage U :=
      ⟨n, hn_pos, rfl, by rw [hUn]; exact hne1⟩
    obtain ⟨y, hy⟩ := (hV x).1 hmem
    change 2 / 3 ≤ (enum k).acceptProb U x (ket y) at hy
    rw [hacc_eq y] at hy
    have hy' : (enum k).acceptProb (diagSeq enum (k + 1)).oracle x (ket y) < 2 / 3 := hall y
    linarith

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
