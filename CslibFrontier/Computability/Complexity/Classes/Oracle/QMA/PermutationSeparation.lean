/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Forward-Only In-Place Permutation Oracle Separation (`ForwardQCMA^D ⊂ ForwardQMA^D`)

Diagonalizes across the countable family of all polynomial-time uniform unitary-oracle verifier
families (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) to construct a preimage-structured
distributional in-place permutation oracle `D : DistPermOracle` whose unary subset-preimage
language `permPreimageLanguage D` lies in `ForwardQMAWithDistPermOracle D encBits` (by
`Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle`) but outside
`ForwardQCMAWithDistPermOracle D encBits` [Fefferman and Kimmel][FeffermanKimmel2018].

## Proof outline

Let `enum : ℕ → UniformUnitaryOracleVerifierFamily` enumerate all uniform unitary-oracle verifier
families. Stage `k` examines `V = enum k`:

* If `V` is not forward-only (`¬V.IsForwardOnly`), stage `k` skips `V` while advancing the
  protected arity bound.
* Otherwise, stage `k` selects an even arity `n = 2 * t + 2 > max bound_k 5` large enough that
  `4 * m_n ≤ 2 ^ (n - n / 2)` and `648 * T_n < √(2 ^ (n / 2 - 1))`, where
  `m_n = (V.description n).witnessLength` and
  `T_n = (V.description n).instructions.queryCountAt n` (guaranteed by
  `UniformUnitaryOracleVerifierFamily.exists_poly_bound` and
  `Cslib.PolynomiallyBounded.eventually_lt_two_pow`).
  * If `n ≤ maxQueryArity`, applying `Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma`
    over the finite base-oracle ensemble `D_k.SampleOther B n` yields a nonempty YES or NO
    permutation finset `S` at arity `n` that defeats `V` on `1^n` via
    `UniformUnitaryOracleVerifierFamily.expectedAcceptProb_plant_eq_avg`.
  * If `maxQueryArity < n`, planting at arity `n` leaves `V.expectedAcceptProb` invariant
    (`expectedAcceptProb_plant_of_gt`), so leaving `{bitFlip0 n}` (NO) when some classical witness
    accepts with probability `> 1 / 3` or planting a bucketed YES finset otherwise defeats `V`.

Passing to the limit distributional oracle `D r := (diagSeq enum (r + 1)).oracle.perms r`
preserves `IsPreimageDistOracle D` and defeats every forward-only `QCMA^D` verifier
simultaneously.

## Scientific scope and honest model boundary

This establishes the unconditional **forward-only distributional in-place permutation oracle**
separation `∃ D : DistPermOracle, ForwardQCMAWithDistPermOracle D encBits ⊂
ForwardQMAWithDistPermOracle D encBits` [Fefferman and Kimmel][FeffermanKimmel2018]
(proved via our self-contained bucketed half-zero / prefix-target quadratic-potential lower bound
in `SubsetVerification.lean`).
Every sampled realization of `D` is a pure `0`–`1` permutation gate `Gate.ofPerm σ`
(`IsPermutationOracle`), strictly eliminating the complex reflection phases of Aaronson–Kuperberg
(`Separation.lean`). Two open strengthenings remain explicitly outside this proof:

1. **Derandomization**: strengthening `DistPermOracle` to a single deterministic in-place
   permutation oracle `U` with `IsPermutationOracle U` (left open in [Fefferman and
   Kimmel][FeffermanKimmel2018]).
2. **Bidirectional / classical bit oracles**: allowing inverse queries `P_σ⁻¹` makes `(P_σ, P_σ⁻¹)`
   equivalent to a classical XOR oracle, and separating `QCMA^{U_A} ⊂ QMA^{U_A}` relative to a
   standard classical language oracle `languageUnitaryOracle A` (`OpenClassicalOracleQMAvsQCMA`)
   remains open. We record `openClassicalOracleQMAvsQCMA_implies_permOracle`, showing that any
   resolution of `OpenClassicalOracleQMAvsQCMA` immediately yields a deterministic bidirectional
   permutation-oracle separation.

## Main results

* `Cslib.Complexity.exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle`: existence of
  a preimage-structured distributional in-place permutation oracle `D` with
  `permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits`.
* `Cslib.Complexity.exists_distPermOracle_forwardQCMA_ssubset_forwardQMA`:
  `∃ D : DistPermOracle, ForwardQCMAWithDistPermOracle D encBits ⊂
  ForwardQMAWithDistPermOracle D encBits` [Fefferman and Kimmel][FeffermanKimmel2018].
* `Cslib.Complexity.openClassicalOracleQMAvsQCMA_implies_permOracle`: any classical language oracle
  separation implies a deterministic bidirectional `IsPermutationOracle` separation.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
-/

public section

namespace Cslib.Complexity

open Finset Filter Quantum Turing.MultiTapeTM

/-! ### Stage length existence from polynomial resource bounds -/

private theorem exists_permStageLen (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 6 ≤ n ∧
      4 * (V.description n).witnessLength ≤ 2 ^ (n - n / 2) ∧
      648 * ((V.description n).instructions.queryCountAt n : ℝ) <
        Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let g : ℕ → ℕ := fun t => (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2
  have hg : Cslib.PolynomiallyBounded g := by
    refine ⟨2 * d + 1, ?_⟩
    let C : ℕ := (4 + 648 ^ 2) * (c * 5 ^ d + 1) ^ 2
    filter_upwards [eventually_ge_atTop (max 2 C)] with t ht
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    have htC : C ≤ t := (le_max_right _ _).trans ht
    have hadd : 2 * t + 3 ≤ 5 * t := by omega
    have hpow : (2 * t + 3) ^ d ≤ 5 ^ d * t ^ d := by
      calc (2 * t + 3) ^ d ≤ (5 * t) ^ d := Nat.pow_le_pow_left hadd d
        _ = 5 ^ d * t ^ d := mul_pow 5 t d
    have htd_pos : 1 ≤ t ^ d := Nat.pow_pos (by omega)
    have hbase : c * (2 * t + 3) ^ d + 1 ≤ (c * 5 ^ d + 1) * t ^ d := by
      calc c * (2 * t + 3) ^ d + 1
          ≤ c * (5 ^ d * t ^ d) + 1 * t ^ d :=
            Nat.add_le_add (Nat.mul_le_mul_left c hpow) (by omega)
        _ = (c * 5 ^ d + 1) * t ^ d := by ring
    have hmul : g t ≤ C * t ^ (2 * d) := by
      dsimp only [g, C]
      calc (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2
          ≤ (4 + 648 ^ 2) * ((c * 5 ^ d + 1) * t ^ d) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
        _ = (4 + 648 ^ 2) * (c * 5 ^ d + 1) ^ 2 * t ^ (2 * d) := by
            rw [mul_pow, ← pow_mul, mul_comm d 2]; ring
    calc g t ≤ C * t ^ (2 * d) := hmul
      _ ≤ t * t ^ (2 * d) := Nat.mul_le_mul_right _ htC
      _ = t ^ (2 * d + 1) := by rw [pow_succ, mul_comm]
  have hev := hg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let t := max (B + 3) K
  let n := 2 * t + 2
  have hlt_nat : g t < 2 ^ t := hK t (le_max_right _ _)
  have hbound := hpoly n
  have hT : (V.description n).instructions.queryCountAt n ≤ c * (2 * t + 3) ^ d := by
    have h1 := (UnitaryOracleCircuit.queryCountAt_le_length n _).trans (by omega :
      (V.description n).instructions.length ≤ c * (n + 1) ^ d)
    simpa only [n] using h1
  have hm : (V.description n).witnessLength ≤ c * (2 * t + 3) ^ d := by
    have h1 : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    simpa only [n] using h1
  have hdiv : n / 2 = t + 1 := by omega
  have hsub1 : n / 2 - 1 = t := by omega
  have hsub2 : n - n / 2 = t + 1 := by omega
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · rw [hsub2]
    have h1 : 4 * (V.description n).witnessLength ≤ g t := by
      dsimp only [g]
      have hpos : 1 ≤ c * (2 * t + 3) ^ d + 1 := by omega
      have hle1 : (V.description n).witnessLength ≤ (c * (2 * t + 3) ^ d + 1) ^ 2 := by
        calc (V.description n).witnessLength
            ≤ c * (2 * t + 3) ^ d + 1 := by omega
          _ = (c * (2 * t + 3) ^ d + 1) * 1 := (mul_one _).symm
          _ ≤ (c * (2 * t + 3) ^ d + 1) * (c * (2 * t + 3) ^ d + 1) :=
              Nat.mul_le_mul_left _ hpos
          _ = (c * (2 * t + 3) ^ d + 1) ^ 2 := (sq _).symm
      calc 4 * (V.description n).witnessLength
          ≤ 4 * (c * (2 * t + 3) ^ d + 1) ^ 2 := Nat.mul_le_mul_left 4 hle1
        _ ≤ (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
    have hpow_le : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [hsub1]
    have hsq_nat : (648 * (V.description n).instructions.queryCountAt n) ^ 2 < 2 ^ t := by
      refine lt_of_le_of_lt ?_ hlt_nat
      dsimp only [g]
      calc (648 * (V.description n).instructions.queryCountAt n) ^ 2
          = 648 ^ 2 * (V.description n).instructions.queryCountAt n ^ 2 := mul_pow _ _ 2
        _ ≤ 648 ^ 2 * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
    have hsq_real : (648 * ((V.description n).instructions.queryCountAt n : ℝ)) ^ 2 <
        (2 : ℝ) ^ t := by
      exact_mod_cast hsq_nat
    have hsqrt_sq : (Real.sqrt ((2 : ℝ) ^ t)) ^ 2 = (2 : ℝ) ^ t := Real.sq_sqrt (by positivity)
    have hnn1 : 0 ≤ 648 * ((V.description n).instructions.queryCountAt n : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ t) := Real.sqrt_nonneg _
    nlinarith

/-! ### Stage-by-stage diagonalization over distributional permutation oracles -/

private structure PermDiagState where
  oracle : DistPermOracle
  bound : ℕ
  isPre : IsPreimageDistOracle oracle

private theorem exists_defeating_finset (V : UniformUnitaryOracleVerifierFamily)
    (hfwd : V.IsForwardOnly) (st : PermDiagState) :
    let n := Classical.choose (exists_permStageLen V st.bound)
    let x := List.replicate n true
    ∃ (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty),
      ((IsYesDistPermAt (st.oracle.plant n S hS) n ∧
          ∀ y : Fin (V.description x.length).witnessLength → Bool,
            V.expectedAcceptProb (st.oracle.plant n S hS) x (ket y) < 2 / 3) ∨
        (IsNoDistPermAt (st.oracle.plant n S hS) n ∧
          ∃ y : Fin (V.description x.length).witnessLength → Bool,
            1 / 3 < V.expectedAcceptProb (st.oracle.plant n S hS) x (ket y))) := by
  classical
  intro n x
  obtain ⟨_, hn6, hm_le, hT_lt⟩ := Classical.choose_spec (exists_permStageLen V st.bound)
  have hxlen : x.length = n := List.length_replicate
  by_cases hBn : n ≤ (V.description x.length).instructions.maxQueryArity
  · set B := (V.description x.length).instructions.maxQueryArity
    have hwf := V.wellFormed x.length
    have hfwd_at : UnitaryOracleCircuit.IsForwardOnlyAt n (V.description x.length).instructions :=
      fun q hq _ => hfwd x.length q hq
    have hm' : 4 * (V.description x.length).witnessLength ≤ 2 ^ (n - n / 2) := by
      rw [hxlen]; exact hm_le
    have hT' : 648 * ((V.description x.length).instructions.queryCountAt n : ℝ) <
        Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
      rw [hxlen]; exact hT_lt
    obtain ⟨S, hS, hcase⟩ := exists_yesSpec_or_noSpec_defeats_forward_qcma hn6
      (st.oracle.realizeOther B n) (V.description x.length).instructions hwf.instructions
      hfwd_at (fun y => V.initialState x (ket y))
      (fun y => by rw [LinearIsometry.norm_map, norm_ket]) hm' hT'
    refine ⟨S, hS, ?_⟩
    have hprob (y : Fin (V.description x.length).witnessLength → Bool) :
        V.expectedAcceptProb (st.oracle.plant n S hS) x (ket y) =
          (Fintype.card (st.oracle.SampleOther B n) : ℝ)⁻¹ *
            ∑ so : st.oracle.SampleOther B n, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit (V.description x.length).width
                  (plantPerm (st.oracle.realizeOther B n so) n σ)
                  (V.description x.length).instructions).eval (V.initialState x (ket y)))
                (accepting (V.description x.length).width) := by
      simpa only [UniformUnitaryOracleVerifierFamily.acceptProb,
        UniformUnitaryOracleVerifierFamily.run] using
        V.expectedAcceptProb_plant_eq_avg st.oracle x hBn S hS (ket y)
    rcases hcase with ⟨hYes, hfailY⟩ | ⟨hNo, y, hfailN⟩
    · left
      refine ⟨?_, fun y => by rw [hprob y]; exact hfailY y⟩
      unfold IsYesDistPermAt
      rw [st.oracle.plant_perms_self n S hS]
      exact hYes
    · right
      refine ⟨?_, y, by rw [hprob y]; exact hfailN⟩
      unfold IsNoDistPermAt
      rw [st.oracle.plant_perms_self n S hS]
      exact hNo
  · push Not at hBn
    by_cases hsound : ∃ y : Fin (V.description x.length).witnessLength → Bool,
        1 / 3 < V.expectedAcceptProb st.oracle x (ket y)
    · refine ⟨{bitFlip0 n}, Finset.singleton_nonempty _, Or.inr ⟨?_, ?_⟩⟩
      · unfold IsNoDistPermAt
        rw [st.oracle.plant_perms_self]
        intro σ hσ
        rw [Finset.mem_singleton.mp hσ]
        exact isNoPreimagePerm_bitFlip0 (by omega)
      · obtain ⟨y, hy⟩ := hsound
        refine ⟨y, ?_⟩
        rwa [V.expectedAcceptProb_plant_of_gt st.oracle x hBn]
    · push Not at hsound
      let S := specPermFinset hn6 (fun _ => (false, fun _ => false))
      have hS := specPermFinset_nonempty hn6 (fun _ => (false, fun _ => false))
      refine ⟨S, hS, Or.inl ⟨?_, fun y => ?_⟩⟩
      · unfold IsYesDistPermAt
        rw [st.oracle.plant_perms_self]
        exact specPermFinset_isYes hn6 fun _ => rfl
      · rw [V.expectedAcceptProb_plant_of_gt st.oracle x hBn]
        linarith [hsound y]

private noncomputable def permDiagStep (V : UniformUnitaryOracleVerifierFamily)
    (st : PermDiagState) : ℕ × PermDiagState :=
  open Classical in
  if hfwd : V.IsForwardOnly then
    let n : ℕ := Classical.choose (exists_permStageLen V st.bound)
    let S : Finset (Equiv.Perm (Fin n → Bool)) :=
      Classical.choose (exists_defeating_finset V hfwd st)
    let hS : S.Nonempty :=
      Classical.choose (Classical.choose_spec (exists_defeating_finset V hfwd st))
    let hdef := Classical.choose_spec (Classical.choose_spec (exists_defeating_finset V hfwd st))
    let nextBound : ℕ := max n (V.description n).instructions.maxQueryArity
    (n,
      { oracle := st.oracle.plant n S hS
        bound := nextBound
        isPre := fun k hk => by
          by_cases hkn : k = n
          · subst hkn
            rcases hdef with ⟨hY, _⟩ | ⟨hN, _⟩
            · exact Or.inl hY
            · exact Or.inr hN
          · have hpeq := st.oracle.plant_perms_ne (n := n) S hS hkn
            rcases st.isPre k hk with hY | hN
            · left; unfold IsYesDistPermAt at hY ⊢; rwa [hpeq]
            · right; unfold IsNoDistPermAt at hN ⊢; rwa [hpeq] })
  else
    (st.bound + 1, { oracle := st.oracle, bound := st.bound + 1, isPre := st.isPre })

private noncomputable def permDiagSeq (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    ℕ → PermDiagState
  | 0 =>
    { oracle := DistPermOracle.singleton bitFlip0
      bound := 0
      isPre := fun k hk => Or.inr fun σ hσ => by
        have h : σ = bitFlip0 k := Finset.mem_singleton.mp hσ
        exact h ▸ isNoPreimagePerm_bitFlip0 (by omega) }
  | k + 1 => (permDiagStep (enum k) (permDiagSeq enum k)).2

private noncomputable def permDiagStageLen (enum : ℕ → UniformUnitaryOracleVerifierFamily)
    (k : ℕ) : ℕ :=
  (permDiagStep (enum k) (permDiagSeq enum k)).1

private theorem permDiagStep_bound_gt (V : UniformUnitaryOracleVerifierFamily)
    (st : PermDiagState) : st.bound < (permDiagStep V st).2.bound := by
  classical
  unfold permDiagStep
  split_ifs with hfwd
  · have hB := (Classical.choose_spec (exists_permStageLen V st.bound)).1
    exact lt_of_lt_of_le hB (le_max_left _ _)
  · exact Nat.lt_succ_self st.bound

private theorem permDiagStep_preserves (V : UniformUnitaryOracleVerifierFamily)
    (st : PermDiagState) {r : ℕ} (hr : r ≤ st.bound) :
    (permDiagStep V st).2.oracle.perms r = st.oracle.perms r := by
  classical
  unfold permDiagStep
  split_ifs with hfwd
  · have hB := (Classical.choose_spec (exists_permStageLen V st.bound)).1
    exact st.oracle.plant_perms_ne _
      (Classical.choose (Classical.choose_spec (exists_defeating_finset V hfwd st))) (by omega)
  · rfl

private theorem permDiagStep_fwd_spec (V : UniformUnitaryOracleVerifierFamily)
    (hfwd : V.IsForwardOnly) (st : PermDiagState) :
    let res := permDiagStep V st
    let n := res.1
    let st' := res.2
    let x := List.replicate n true
    st.bound < n ∧ 6 ≤ n ∧ n ≤ st'.bound ∧
    (V.description x.length).instructions.maxQueryArity ≤ st'.bound ∧
    ((IsYesDistPermAt st'.oracle n ∧
        ∀ y : Fin (V.description x.length).witnessLength → Bool,
          V.expectedAcceptProb st'.oracle x (ket y) < 2 / 3) ∨
      (IsNoDistPermAt st'.oracle n ∧
        ∃ y : Fin (V.description x.length).witnessLength → Bool,
          1 / 3 < V.expectedAcceptProb st'.oracle x (ket y))) := by
  classical
  unfold permDiagStep
  rw [dite_eq_left hfwd]
  dsimp only
  set n := Classical.choose (exists_permStageLen V st.bound)
  obtain ⟨hB, hn6, _, _⟩ := Classical.choose_spec (exists_permStageLen V st.bound)
  have hdef := Classical.choose_spec (Classical.choose_spec (exists_defeating_finset V hfwd st))
  refine ⟨hB, hn6, le_max_left _ _, ?_, hdef⟩
  rw [List.length_replicate]
  exact le_max_right _ _

private theorem permDiagSeq_bound_strictMono (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    StrictMono (fun k => (permDiagSeq enum k).bound) :=
  strictMono_nat_of_lt_succ fun k => permDiagStep_bound_gt (enum k) (permDiagSeq enum k)

private theorem le_permDiagSeq_bound (enum : ℕ → UniformUnitaryOracleVerifierFamily) (k : ℕ) :
    k ≤ (permDiagSeq enum k).bound := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (permDiagSeq enum k).bound < (permDiagSeq enum (k + 1)).bound :=
      permDiagSeq_bound_strictMono enum (Nat.lt_succ_self k)
    omega

private theorem permDiagSeq_perms_stable (enum : ℕ → UniformUnitaryOracleVerifierFamily)
    {k j r : ℕ} (hkj : k ≤ j) (hr : r ≤ (permDiagSeq enum k).bound) :
    (permDiagSeq enum j).oracle.perms r = (permDiagSeq enum k).oracle.perms r := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hbound_le : (permDiagSeq enum k).bound ≤ (permDiagSeq enum m).bound :=
      (permDiagSeq_bound_strictMono enum).monotone hkm
    have hstep := permDiagStep_preserves (enum m) (permDiagSeq enum m) (hr.trans hbound_le)
    exact hstep.trans ih

/-! ### Main separation theorems -/

/-- **Existence of a preimage-structured distributional in-place permutation oracle defeating every
forward-only `QCMA` verifier**: there exists `D : DistPermOracle` with `IsPreimageDistOracle D`
such that `permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle :
    ∃ D : DistPermOracle,
      IsPreimageDistOracle D ∧
        permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits := by
  have : Nonempty UniformUnitaryOracleVerifierFamily := ⟨subsetPreimageVerifier⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat UniformUnitaryOracleVerifierFamily
  let D : DistPermOracle :=
    { perms := fun r => (permDiagSeq enum (r + 1)).oracle.perms r
      nonempty := fun r => (permDiagSeq enum (r + 1)).oracle.nonempty r }
  have hD_eq (k r : ℕ) (hr : r ≤ (permDiagSeq enum k).bound) :
      D.perms r = (permDiagSeq enum k).oracle.perms r := by
    by_cases hk : k ≤ r + 1
    · exact permDiagSeq_perms_stable enum hk hr
    · have hrk : r + 1 ≤ k := by omega
      have hrb : r ≤ (permDiagSeq enum (r + 1)).bound := by
        have := le_permDiagSeq_bound enum (r + 1); omega
      exact (permDiagSeq_perms_stable enum hrk hrb).symm
  have hD_pre : IsPreimageDistOracle D := fun r hr => by
    rcases (permDiagSeq enum (r + 1)).isPre r hr with hY | hN
    · exact Or.inl hY
    · exact Or.inr hN
  refine ⟨D, hD_pre, ?_⟩
  rintro ⟨V, hfwd, hV⟩
  obtain ⟨k, rfl⟩ := henum V
  obtain ⟨_, hn6, hn_le, hmax_le, hdef⟩ :=
    permDiagStep_fwd_spec (enum k) hfwd (permDiagSeq enum k)
  set n := permDiagStageLen enum k
  set x := List.replicate n true
  have hprob_eq (y : Fin ((enum k).description x.length).witnessLength → Bool) :
      (enum k).expectedAcceptProb D x (ket y) =
        (enum k).expectedAcceptProb (permDiagSeq enum (k + 1)).oracle x (ket y) :=
    (enum k).expectedAcceptProb_congr x (ket y) fun r hr =>
      hD_eq (k + 1) r (hr.trans hmax_le)
  have hDn : D.perms n = (permDiagSeq enum (k + 1)).oracle.perms n := hD_eq (k + 1) n hn_le
  have hmem_iff : x ∈ permPreimageLanguage D ↔ IsYesDistPermAt D n := by
    constructor
    · rintro ⟨m, _, hxm, hmY⟩
      have hmn : m = n := by
        have := congrArg List.length hxm
        simpa [x] using this.symm
      exact hmn ▸ hmY
    · intro hY
      exact ⟨n, hn6, rfl, hY⟩
  rcases hdef with ⟨hY, hfailY⟩ | ⟨hN, y, hfailN⟩
  · have hx_in : x ∈ permPreimageLanguage D := by
      rw [hmem_iff]
      unfold IsYesDistPermAt at hY ⊢
      rwa [hDn]
    obtain ⟨y, hy⟩ := (hV x).1 hx_in
    have hy' : 2 / 3 ≤ (enum k).expectedAcceptProb D x (ket y) := hy
    rw [hprob_eq y] at hy'
    exact not_lt_of_ge hy' (hfailY y)
  · have hx_not : x ∉ permPreimageLanguage D := by
      rw [hmem_iff]
      intro hYD
      have hND : IsNoDistPermAt D n := by
        unfold IsNoDistPermAt at hN ⊢
        rwa [hDn]
      exact not_isYesDistPermAt_and_isNoDistPermAt hYD hND
    have hle : (enum k).expectedAcceptProb D x (ket y) ≤ 1 / 3 := (hV x).2 hx_not y
    rw [hprob_eq y] at hle
    exact not_lt_of_ge hle hfailN

/-- **Forward-only distributional in-place permutation oracle separation of `QMA` and `QCMA`**:
there exists a distributional in-place permutation oracle `D : DistPermOracle` (every sampled
realization of which is a pure `0`–`1` permutation gate `Gate.ofPerm σ`) such that
`ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem exists_distPermOracle_forwardQCMA_ssubset_forwardQMA :
    ∃ D : DistPermOracle,
      ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits := by
  obtain ⟨D, hD_pre, hnot⟩ := exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle
  refine ⟨D, ForwardQCMAWithDistPermOracle_subset_ForwardQMAWithDistPermOracle D encBits, ?_⟩
  intro hsub
  exact hnot (hsub (permPreimageLanguage_mem_ForwardQMAWithDistPermOracle hD_pre))

/-- **Bridge to the open classical-oracle problem**: any resolution of
`OpenClassicalOracleQMAvsQCMA` (separating `QCMA^{U_A} ⊂ QMA^{U_A}` relative to a standard
classical language oracle `A`) immediately yields a deterministic bidirectional permutation-oracle
separation `∃ U, IsPermutationOracle U ∧ QCMAWithUnitaryOracle U encBits ⊂
QMAWithUnitaryOracle U encBits`. -/
theorem openClassicalOracleQMAvsQCMA_implies_permOracle :
    OpenClassicalOracleQMAvsQCMA →
      ∃ U : UnitaryOracle,
        IsPermutationOracle U ∧
          QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits := by
  rintro ⟨A, hsep⟩
  exact ⟨languageUnitaryOracle A, isPermutationOracle_languageUnitaryOracle A, hsep⟩

end Cslib.Complexity
