/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Constructible.TwoPow
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Separations of linear exponential time

For problems on bit words, `P ⊊ E ⊊ EXP`. The first inclusion is strict because the diagonal
problem `Cslib.Complexity.diagonal`, which is not in `P`, is decided within time `O(2 ^ (4 * n))`.
The second is strict by the time hierarchy theorem. The clocked diagonal with the
time-constructible clock `2 ^ (n + 1) ^ 2` (`Cslib.Complexity.timeDiagonal`) is decided within time
`O((n + 1) ^ 5 * (2 ^ (n + 1) ^ 2 + 1) ^ 3)`, which is within `2 ^ n ^ 3` for `n ≥ 5`. The clock
eventually exceeds every `c * 2 ^ (k * n) + c`, so this problem is in no class
`DTIME (2 ^ (k * n))`.

**Book's theorem** [Book][Book1974]: `E` is not closed under polynomial-time many-one reductions.
Bounded halting with a binary time bound is in `E` and hard for `EXP`
(`Cslib.Complexity.BoundedHalting.polyTimeComplete_E`,
`Cslib.Complexity.BoundedHalting.polyTimeHard_EXP`). Closure would therefore put all of `EXP` in
`E`. Consequently `E` differs from every class closed under these reductions
(`Cslib.Complexity.E_ne_of_polyTimeReducible_mem`), in particular `NP`, `PSPACE` and `P`; for `P`
this also follows from `Cslib.Complexity.P_ssubset_E`. These separations say nothing about the
inclusions between `E` and `NP` or `PSPACE`, which are open.

## Main results

* `Cslib.Complexity.P_ssubset_E`: polynomial time is strictly within linear exponential time.
* `Cslib.Complexity.E_ssubset_EXP`: linear exponential time is strictly within exponential time.
* `Cslib.Complexity.exists_polyTimeReducible_mem_E_notMem_E`: `E` is not closed under
  polynomial-time many-one reductions.
* `Cslib.Complexity.E_ne_of_polyTimeReducible_mem`: `E` differs from every class closed under
  these reductions.
* `Cslib.Complexity.E_ne_NP`, `Cslib.Complexity.E_ne_PSPACE`: `E` is neither `NP` nor `PSPACE`.
* `Cslib.Complexity.NEXP_not_subset_coNP`: `NEXP` is not contained in `coNP` on bit words.
* `Cslib.Complexity.NE_ssubset_NEXP`, `Cslib.Complexity.NEXP_not_subset_NE`: `NE` is strictly
  contained in `NEXP` on bit words.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 3.1][AroraBarak09]
* [R. V. Book, *Comparing complexity classes*][Book1974]
-/

open Turing Turing.MultiTapeTM Filter

public section

namespace Cslib.Complexity

/-- `2 ^ (n + 1) ^ 2` is time-constructible. -/
private theorem timeConstructible_two_pow_succ_sq :
    TimeConstructible fun n => 2 ^ (n + 1) ^ 2 := by
  simpa only [Nat.div_one] using timeConstructible_succ_sq.two_pow_div one_pos

/-- **Polynomial time is strictly within linear exponential time**, for problems on bit words: the
diagonal problem is decided within time `O(2 ^ (4 * n))` and is not in `P`. -/
theorem P_ssubset_E : P encBits ⊂ E encBits :=
  (Set.ssubset_iff_of_subset P_subset_E).mpr ⟨_, mem_E_iff.mpr ⟨4,
    setOf_mem_DTIME_of_computableInO computableInO_diagonal fun _ => le_rfl⟩, diagonal_notMem_P⟩

/-- **Linear exponential time is strictly within exponential time**, for problems on bit words:
the clocked diagonal with clock `2 ^ (n + 1) ^ 2` is in `DTIME (2 ^ n ^ 3)` and in no class
`DTIME (2 ^ (k * n))` [Arora and Barak, Theorem 3.1][AroraBarak09]. -/
theorem E_ssubset_EXP : E encBits ⊂ EXP encBits := by
  refine (Set.ssubset_iff_of_subset E_subset_EXP).mpr ⟨_, mem_EXP_iff.mpr ⟨3,
    DTIME_mono_of_eventually_le ?_
      (setOf_timeDiagonal_mem_DTIME timeConstructible_two_pow_succ_sq)⟩, fun h => ?_⟩
  · -- the running time of the clocked diagonal is within `2 ^ n ^ 3` from `n = 5` on
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow (f := fun n => (n + 1) ^ 5)
      (by fun_prop), eventually_ge_atTop 5] with n hn h5
    have h₁ : 2 ^ (n + 1) ^ 2 + 1 ≤ 2 ^ ((n + 1) ^ 2 + 1) := by grind
    calc (n + 1) ^ 5 * (2 ^ (n + 1) ^ 2 + 1) ^ 3
        ≤ 2 ^ n * (2 ^ ((n + 1) ^ 2 + 1)) ^ 3 :=
          Nat.mul_le_mul hn.le (Nat.pow_le_pow_left h₁ 3)
      _ = 2 ^ (n + 3 * ((n + 1) ^ 2 + 1)) := by rw [← pow_mul, ← pow_add, mul_comm]
      _ ≤ 2 ^ n ^ 3 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · -- the clock eventually exceeds every `c * 2 ^ (k * n) + c`
    obtain ⟨k, hk⟩ := mem_E_iff.mp h
    refine setOf_timeDiagonal_notMem_DTIME (fun c => ?_) hk
    filter_upwards [eventually_ge_atTop (k + c + 1)] with n hn
    have hc : c + c ≤ 2 ^ (c + 1) := by grind [c.lt_two_pow_self]
    calc c * 2 ^ (k * n) + c ≤ (c + c) * 2 ^ (k * n) := by
          have := Nat.one_le_two_pow (n := k * n)
          nlinarith
      _ ≤ 2 ^ (c + 1) * 2 ^ (k * n) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (c + 1 + k * n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (n + 1) ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **`E` is not closed under polynomial-time many-one reductions** [Book][Book1974]: a problem in
`EXP` but not in `E` reduces to bounded halting, which is in `E`. -/
theorem exists_polyTimeReducible_mem_E_notMem_E :
    ∃ A B : Set (List Bool), PolyTimeReducible encBits encBits A B ∧ B ∈ E encBits ∧
      A ∉ E encBits :=
  let ⟨A, hA, hAE⟩ := Set.exists_of_ssubset E_ssubset_EXP
  ⟨A, _, BoundedHalting.polyTimeHard_EXP encBits A hA, BoundedHalting.mem_E, hAE⟩

/-- **`E` differs from every class closed under polynomial-time many-one reductions**
[Book][Book1974]. -/
theorem E_ne_of_polyTimeReducible_mem {C : Set (Set (List Bool))}
    (hC : ∀ ⦃A B : Set (List Bool)⦄, PolyTimeReducible encBits encBits A B → B ∈ C → A ∈ C) :
    E encBits ≠ C := by
  rintro rfl
  obtain ⟨A, B, hAB, hB, hA⟩ := exists_polyTimeReducible_mem_E_notMem_E
  exact hA (hC hAB hB)

/-- **Linear exponential time is not `NP`** [Book][Book1974]. Whether either class contains the
other is open. -/
theorem E_ne_NP : E encBits ≠ NP encBits :=
  E_ne_of_polyTimeReducible_mem fun _ _ h hB => h.mem_NP hB

/-- **Linear exponential time is not `PSPACE`** [Book][Book1974]. Whether either class contains
the other is open. -/
theorem E_ne_PSPACE : E encBits ≠ PSPACE encBits :=
  E_ne_of_polyTimeReducible_mem fun _ _ h hB => h.mem_PSPACE hB

/-! ### Nondeterministic exponential separations: `NEXP ⊄ coNP` and `NE ⊊ NEXP` -/

/-- **`NEXP` is not contained in `coNP`**, for problems on bit words: if `NEXP ⊆ coNP`, then
`NP ⊆ NEXP ⊆ coNP`, so `coNP ⊆ NP` by taking complements, giving `NEXP ⊆ NP` and contradicting
`Cslib.Complexity.not_NEXP_subset_NP`. -/
theorem NEXP_not_subset_coNP : ¬ (NEXP encBits ⊆ coNP encBits) := by
  intro hsub
  have hNP_coNP : NP encBits ⊆ coNP encBits := NP_subset_NEXP.trans hsub
  have hcoNP_NP : coNP encBits ⊆ NP encBits := fun A hA =>
    compl_compl A ▸ hNP_coNP hA
  exact not_NEXP_subset_NP (hsub.trans hcoNP_NP)

private abbrev encNEUniv : ((Universal.Desc × ℕ) × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd (encProd Universal.eDesc encUnary) encUnary) encBits

private def neUnivDecoder : Decoder encNEUniv :=
  Decoder.pair (Decoder.pair (Decoder.pair Universal.descDecoder .unary) .unary) .bits

private def neUnivInstance (z : List Bool) : NEXPBoundedAcceptanceInstance :=
  match neUnivDecoder.decode z with
  | (((m, C), k), w) => ⟨m, w, 2 ^ (k * w.length + w.length + C)⟩

private def neUniv : Set (List Bool) :=
  neUnivInstance ⁻¹' NEXPBoundedAcceptance

private theorem neUniv_mem_NEXP : neUniv ∈ NEXP encBits := by
  have hq : ComputableInPolyTime neUnivDecoder.decode encBits encNEUniv :=
    neUnivDecoder.computableInPolyTime
  have hm : ComputableInPolyTime (fun z => (neUnivDecoder.decode z).1.1.1)
      encBits Universal.eDesc := by
    polytime
  have hw : ComputableInPolyTime (fun z => (neUnivDecoder.decode z).2) encBits encBits := by
    polytime
  have hexp : ComputableInPolyTime (fun z => (neUnivDecoder.decode z).1.2 *
      (neUnivDecoder.decode z).2.length + (neUnivDecoder.decode z).2.length +
        (neUnivDecoder.decode z).1.1.2) encBits encUnary := by
    polytime
  have hg : ComputableInPolyTime neUnivInstance encBits encNEXPBoundedAcceptanceInstance :=
    encNEXPBoundedAcceptanceInstance_mk_polyTime hm hw
      (ComputableInPolyTime.binary_two_pow.comp hexp)
  obtain ⟨cP, dP, hlen⟩ := hg.polyBounded_length.exists_le
  have hcert : ComputableInPolyTime (fun z => 2 * (neUnivInstance z).steps + 1) encBits encNat := by
    have := encNEXPBoundedAcceptanceInstance_steps_polyTime hg
    fun_prop
  obtain ⟨dC, _, hcert_deg⟩ := hcert.exists_degree
  have hℓ := ComputableInOWithOutput.comp ComputableInOWithOutput.natToUnary hcert_deg.inO
  have hVp : ComputableInPolyTime
      (fun q : List Bool × List Bool => NEXPBoundedAcceptance.verifier (neUnivInstance q.1, q.2))
      (encProd encBits encBits) encBool :=
    NEXPBoundedAcceptance.computableInPolyTime_verifier.comp ((hg.comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨dV, _, hV_deg⟩ := hVp.exists_degree
  let k := dC + dV + 1
  let Q : ℕ → ℕ := fun n => n + cP * (n + 1) ^ dP
  have hset : neUniv =
      {z | ∃ w : List Bool, w.length = 2 * (neUnivInstance z).steps + 1 ∧
        NEXPBoundedAcceptance.verifier (neUnivInstance z, w) = true} :=
    Set.ext fun z => NEXPBoundedAcceptance.mem_iff_exists_verifier (neUnivInstance z)
  have hNT : neUniv ∈ NTIME encBits (fun n => 2 ^ (k * Q n)) := by
    rw [hset]
    refine setOf_exists_mem_NTIME (t := fun n => 2 ^ (k * Q n)) hℓ hV_deg.inO (C := 5 + 4 ^ dV)
      fun z w hw => ?_
    set n := z.length
    have hQn : n ≤ Q n := Nat.le_add_right _ _
    have hQm : (encNEXPBoundedAcceptanceInstance (neUnivInstance z)).length ≤ Q n :=
      (hlen z).trans (Nat.le_add_left _ _)
    have hsteps : (neUnivInstance z).steps < 2 ^ Q n :=
      (NEXPBoundedAcceptance.steps_lt_two_pow_length (neUnivInstance z)).trans_le
        (Nat.pow_le_pow_right two_pos hQm)
    have hn1 : n < 2 ^ Q n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hQn)
    have hk1 : 2 ^ Q n ≤ 2 ^ (k * Q n) :=
      Nat.pow_le_pow_right two_pos (by dsimp only [k]; nlinarith)
    have hdC : (n + 1) ^ dC ≤ 2 ^ (k * Q n) :=
      calc (n + 1) ^ dC
        _ ≤ (2 ^ Q n) ^ dC := Nat.pow_le_pow_left hn1 dC
        _ = 2 ^ (Q n * dC) := (Nat.pow_mul 2 (Q n) dC).symm
        _ ≤ 2 ^ (k * Q n) := Nat.pow_le_pow_right two_pos (by dsimp only [k]; nlinarith)
    have hpair_le : (encProd encBits encBits (z, w)).length + 1 ≤ 4 * 2 ^ Q n := by
      dsimp only [Function.comp_apply] at hw
      simp only [length_encProd, encBits_apply, hw]
      omega
    have hdV : ((encProd encBits encBits (z, w)).length + 1) ^ dV ≤ 4 ^ dV * 2 ^ (k * Q n) :=
      calc ((encProd encBits encBits (z, w)).length + 1) ^ dV
        _ ≤ (4 * 2 ^ Q n) ^ dV := Nat.pow_le_pow_left hpair_le dV
        _ = 4 ^ dV * (2 ^ Q n) ^ dV := Nat.mul_pow 4 (2 ^ Q n) dV
        _ = 4 ^ dV * 2 ^ (Q n * dV) := by rw [← Nat.pow_mul]
        _ ≤ 4 ^ dV * 2 ^ (k * Q n) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by dsimp only [k]; nlinarith))
    change n + ((n + 1) ^ dC + (2 * (neUnivInstance z).steps + 1)) +
      ((encProd encBits encBits (z, w)).length + 1) ^ dV ≤
      (5 + 4 ^ dV) * 2 ^ (k * Q n) + (5 + 4 ^ dV)
    calc n + ((n + 1) ^ dC + (2 * (neUnivInstance z).steps + 1)) +
        ((encProd encBits encBits (z, w)).length + 1) ^ dV
      _ ≤ 2 ^ (k * Q n) + (2 ^ (k * Q n) + 2 * 2 ^ (k * Q n)) + 4 ^ dV * 2 ^ (k * Q n) :=
        Nat.add_le_add (by omega) hdV
      _ = (4 + 4 ^ dV) * 2 ^ (k * Q n) := by ring
      _ ≤ (5 + 4 ^ dV) * 2 ^ (k * Q n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (5 + 4 ^ dV) * 2 ^ (k * Q n) + (5 + 4 ^ dV) := Nat.le_add_right _ _
  exact NTIME_two_pow_subset_NEXP (h := fun n => k * Q n) (by fun_prop) hNT

private theorem preimage_append_mem_NTIME_two_pow {U : Set (List Bool)} {K : ℕ} (pre : List Bool)
    (hU : U ∈ NTIME encBits fun n => 2 ^ (K * n)) :
    (fun x : List Bool => pre ++ x) ⁻¹' U ∈ NTIME encBits fun n => 2 ^ ((2 * K + 1) * n) := by
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hU
  let E₀ : ℕ := K * pre.length + c + 2
  have hL (x : List Bool) : c * 2 ^ (K * (pre ++ x).length) + c ≤ 2 ^ (K * x.length + E₀) := by
    have h2c : 2 * c ≤ 2 ^ (c + 1) := by
      have := Nat.lt_two_pow_self (n := c)
      rw [pow_succ']
      omega
    have hpow1 : 1 ≤ 2 ^ (K * (pre ++ x).length) := Nat.one_le_two_pow
    calc c * 2 ^ (K * (pre ++ x).length) + c
        ≤ 2 * c * 2 ^ (K * (pre ++ x).length) := by nlinarith
      _ ≤ 2 ^ (c + 1) * 2 ^ (K * (pre ++ x).length) := Nat.mul_le_mul_right _ h2c
      _ = 2 ^ (c + 1 + K * (pre.length + x.length)) := by rw [← pow_add, List.length_append]
      _ ≤ 2 ^ (K * x.length + E₀) := Nat.pow_le_pow_right two_pos (by dsimp only [E₀]; nlinarith)
  have hset : (fun x : List Bool => pre ++ x) ⁻¹' U =
      {x : List Bool | ∃ w : List Bool, w.length = 2 ^ (K * x.length + E₀) ∧
        V (pre ++ x, w) = true} :=
    Set.ext fun x => hc (pre ++ x) (2 ^ (K * x.length + E₀)) (hL x)
  obtain ⟨Cℓ, hℓ⟩ := (by polytime : ComputableInPolyTime
    (fun x : List Bool => K * x.length + E₀) encBits encUnary).exists_computableInO_unary_two_pow
  have hmap :=
    (ComputableInOWithOutput.bitsAppend'
      (ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBits) pre)
      (ComputableInOWithOutput.fst encBits encBits)).prod
      (ComputableInOWithOutput.snd encBits encBits)
  have hV' := hV.comp hmap
  rw [hset]
  refine setOf_exists_mem_NTIME hℓ hV'
    (C := Cℓ + 4 ^ E₀ + 10 * 2 ^ E₀ + 4 * pre.length + 14) fun x w hw => ?_
  set n := x.length with hn
  set M := 2 ^ ((2 * K + 1) * n) with hM
  have h1M : 1 ≤ M := Nat.one_le_two_pow
  have h2n : 2 ^ n ≤ M := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hnM : n ≤ M := Nat.lt_two_pow_self.le.trans h2n
  have hKn : 2 ^ (K * n) ≤ M := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h4Kn : 4 ^ (K * n + E₀) ≤ 4 ^ E₀ * M := by
    calc 4 ^ (K * n + E₀)
        = 4 ^ E₀ * (2 ^ 2) ^ (K * n) := by rw [pow_add, mul_comm]; rfl
      _ = 4 ^ E₀ * 2 ^ (2 * (K * n)) := by rw [← pow_mul]
      _ ≤ 4 ^ E₀ * M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by nlinarith))
  have h2Kn : 2 ^ (K * n + E₀) ≤ 2 ^ E₀ * M := by
    rw [pow_add, mul_comm (2 ^ (K * n))]
    exact Nat.mul_le_mul_left _ hKn
  have hpreM : pre.length ≤ pre.length * M := Nat.le_mul_of_pos_right _ h1M
  have hCℓ : Cℓ * 2 ^ n ≤ Cℓ * M := Nat.mul_le_mul_left Cℓ h2n
  dsimp only [Function.comp_apply, encBits_apply] at hw ⊢
  simp only [length_encProd, encBits_apply, List.length_append, hw, ← hn, ← hM]
  calc n + (Cℓ * 2 ^ n + 4 ^ (K * n + E₀)) +
        (2 * n + 1 + 2 ^ (K * n + E₀) + (2 * n + 1 + 2 ^ (K * n + E₀)) +
          (2 * n + 1 + 2 ^ (K * n + E₀)) +
          (2 * (pre.length + n) + 1 + 2 ^ (K * n + E₀)))
      ≤ M + (Cℓ * M + 4 ^ E₀ * M) +
        (2 * M + M + 2 ^ E₀ * M + (2 * M + M + 2 ^ E₀ * M) +
          (2 * M + M + 2 ^ E₀ * M) + (2 * (pre.length * M + M) + M + 2 ^ E₀ * M)) := by omega
    _ = (Cℓ + 4 ^ E₀ + 4 * 2 ^ E₀ + 2 * pre.length + 13) * M := by ring
    _ ≤ (Cℓ + 4 ^ E₀ + 10 * 2 ^ E₀ + 4 * pre.length + 14) * M +
        (Cℓ + 4 ^ E₀ + 10 * 2 ^ E₀ + 4 * pre.length + 14) :=
        (Nat.mul_le_mul_right M (by omega)).trans (Nat.le_add_right _ _)

/-- **`NEXP` is not contained in `NE`**, for problems on bit words: if `NEXP ⊆ NE`, then the
universal `NEXP` language `neUniv` lies in `NTIME (2 ^ (K * n))` for one fixed `K`, pulling every
language in `NE` — including `expLazyDiagonal (2 * K + 1)` — down to
`NTIME (2 ^ ((2 * K + 1) * n))`, contradicting `Cslib.Complexity.expLazyDiagonal_notMem_NTIME`. -/
theorem NEXP_not_subset_NE : ¬ (NEXP encBits ⊆ NE encBits) := by
  intro hsub
  obtain ⟨K, hK⟩ := mem_NE_iff.mp (hsub neUniv_mem_NEXP)
  obtain ⟨m, C, hm⟩ := NEXPBoundedAcceptance.exists_instance_of_mem_NTIME
    (p := fun n => (8 * (2 * K + 1) + 16) * n) (expLazyDiagonal_mem_NTIME (2 * K + 1))
  let pre : List Bool := encNEUniv (((m, C), 8 * (2 * K + 1) + 16), [])
  have heq : expLazyDiagonal (2 * K + 1) = (fun x : List Bool => pre ++ x) ⁻¹' neUniv := by
    ext x
    have hpre : pre ++ x = encNEUniv (((m, C), 8 * (2 * K + 1) + 16), x) := by
      simp only [pre, encNEUniv, encProd_apply, encBits_apply, List.append_nil]
    rw [Set.mem_preimage, hpre, neUniv, Set.mem_preimage, neUnivInstance, neUnivDecoder.decode_enc]
    exact hm x
  exact expLazyDiagonal_notMem_NTIME (2 * K + 1)
    (heq ▸ preimage_append_mem_NTIME_two_pow pre hK)

/-- **Nondeterministic linear exponential time is strictly within nondeterministic exponential
time**, for problems on bit words (`NE ⊊ NEXP`). -/
theorem NE_ssubset_NEXP : NE encBits ⊂ NEXP encBits :=
  NE_subset_NEXP.ssubset_of_ne fun h => NEXP_not_subset_NE h.symm.subset

end Cslib.Complexity
