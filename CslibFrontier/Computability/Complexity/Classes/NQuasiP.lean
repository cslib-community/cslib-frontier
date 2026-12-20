/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicTime
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Nondeterministic quasi-polynomial time

`Cslib.Complexity.NQuasiP enc` is the union of the classes
`Cslib.Complexity.NTIME enc (2 ^ (Nat.log 2 n + 1) ^ k)` over `k`: the problems decided by a
nondeterministic machine in time `2 ^ O((log n) ^ k)` for some `k`, on instances whose encoding
under `enc` has length `n` [MurrayWilliams2018]. It contains `NP`.

## Main definitions

* `Cslib.Complexity.NQuasiP`: nondeterministic quasi-polynomial time.

## Main results

* `Cslib.Complexity.NTIME_subset_NQuasiP`: each of the defining classes is within `NQuasiP`.
* `Cslib.Complexity.NP_subset_NQuasiP`, `Cslib.Complexity.P_subset_NQuasiP`: `P ⊆ NP ⊆ NQuasiP`.
* `Cslib.Complexity.NQuasiP_subset_NE`: `NQuasiP ⊆ NE`.
* `Cslib.Complexity.NP_ssubset_NQuasiP`, `Cslib.Complexity.NQuasiP_not_subset_NP`:
  `NP ⊊ NQuasiP` and `NQuasiP ⊄ NP` on bit strings.
* `Cslib.Complexity.NQuasiP_ssubset_NE`, `Cslib.Complexity.NE_not_subset_NQuasiP`:
  `NQuasiP ⊊ NE` and `NE ⊄ NQuasiP` on bit strings.
* `Cslib.Complexity.pow_succ_le_mul_two_pow_log`: a polynomial is within quasi-polynomial time.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

public section

namespace Cslib.Complexity

open Filter

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α}

/-- The problems decidable by a nondeterministic machine within time `O(2 ^ (log₂ n + 1) ^ k)`
for some `k`, on instances whose encoding under `enc` has length `n`
[MurrayWilliams2018]. Murray and Williams write it NQP; `Cslib.Complexity.NQP` is the quantum
class. -/
def NQuasiP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, NTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ k

/-- A problem is in `NQuasiP` when it is in `NTIME (2 ^ (log₂ n + 1) ^ k)` for some `k`. -/
theorem mem_NQuasiP_iff : A ∈ NQuasiP enc ↔ ∃ k, A ∈ NTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ k :=
  Set.mem_iUnion

/-- Each class `NTIME (2 ^ (log₂ n + 1) ^ k)` is within `NQuasiP`. -/
theorem NTIME_subset_NQuasiP (k : ℕ) :
    (NTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ k) ⊆ NQuasiP enc :=
  Set.subset_iUnion (fun k => NTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ k) k

/-- A linear term in `L` is within `L ^ (d + 1)` up to the additive constant `d`. -/
private theorem mul_le_add_pow_succ (d : ℕ) {L : ℕ} (hL : 1 ≤ L) : d * L ≤ d + L ^ (d + 1) := by
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · simp
  · calc d * L ≤ 2 ^ d * L := Nat.mul_le_mul_right L Nat.lt_two_pow_self.le
      _ ≤ L ^ d * L := Nat.mul_le_mul_right L (Nat.pow_le_pow_left hL2 d)
      _ = L ^ (d + 1) := (pow_succ L d).symm
      _ ≤ d + L ^ (d + 1) := Nat.le_add_left _ _

/-- **A polynomial is within quasi-polynomial time.** For every `n`,
`(n + 1) ^ d ≤ 2 ^ d * 2 ^ ((log₂ n + 1) ^ (d + 1))`. -/
theorem pow_succ_le_mul_two_pow_log (d n : ℕ) :
    (n + 1) ^ d ≤ 2 ^ d * 2 ^ (Nat.log 2 n + 1) ^ (d + 1) := by
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  calc (n + 1) ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ (d * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (d + (Nat.log 2 n + 1) ^ (d + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (mul_le_add_pow_succ d (Nat.le_add_left 1 _))
    _ = _ := pow_add _ _ _

/-- **Nondeterministic polynomial time is within nondeterministic quasi-polynomial time.** -/
theorem NP_subset_NQuasiP {α : Type} {enc : α ↪ List Bool} : NP enc ⊆ NQuasiP enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.mp hA
  mem_NQuasiP_iff.mpr ⟨k + 1, NTIME_mono_of_le_mul_add (C := 2 ^ k) (fun n =>
    ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans (pow_succ_le_mul_two_pow_log k n)).trans
      (Nat.le_add_right _ _)) hk⟩

/-- **Polynomial time is within nondeterministic quasi-polynomial time.** -/
theorem P_subset_NQuasiP {α : Type} {enc : α ↪ List Bool} : P enc ⊆ NQuasiP enc :=
  P_subset_NP.trans NP_subset_NQuasiP

/-! ### Inclusion in `NE` and separations from `NE` and `NP` -/

private theorem NQuasiP_subset_NTIME_two_pow :
    NQuasiP enc ⊆ NTIME enc fun n => 2 ^ (1 * n) := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NQuasiP_iff.mp hA
  refine NTIME_mono_of_eventually_le ?_ hk
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually
      (Nat.eventually_mul_add_one_pow_le_pow 1 k one_lt_two),
    eventually_ge_atTop 1] with n hn h1
  rw [one_mul] at hn ⊢
  exact Nat.pow_le_pow_right two_pos (hn.trans (Nat.pow_log_le_self 2 (by omega)))

/-- **`NQuasiP ⊆ NE`**: every quasi-polynomial exponent `(log₂ n + 1) ^ k` is eventually linear,
so nondeterministic quasi-polynomial time is contained in `NE`. -/
theorem NQuasiP_subset_NE : NQuasiP enc ⊆ NE enc := fun _ hA =>
  mem_NE_iff.mpr ⟨1, NQuasiP_subset_NTIME_two_pow hA⟩

/-- **`NE ⊄ NQuasiP`**: nondeterministic linear exponential time is not contained in
nondeterministic quasi-polynomial time on bit strings, since `NQuasiP ⊆ NTIME (2 ^ (1 * n))` while
`expLazyDiagonal 1 ∈ NE \ NTIME (2 ^ (1 * n))`. -/
theorem NE_not_subset_NQuasiP :
    ¬ (NE Turing.MultiTapeTM.encBits ⊆ NQuasiP Turing.MultiTapeTM.encBits) := by
  intro hsub
  obtain ⟨H, hH_NE, hH_not⟩ := exists_mem_NE_notMem_NTIME_two_pow 1
  exact hH_not (NQuasiP_subset_NTIME_two_pow (hsub hH_NE))

/-- **`NQuasiP ⊊ NE`**: nondeterministic quasi-polynomial time is strictly contained in
nondeterministic linear exponential time on bit strings. -/
theorem NQuasiP_ssubset_NE : NQuasiP Turing.MultiTapeTM.encBits ⊂ NE Turing.MultiTapeTM.encBits :=
  NQuasiP_subset_NE.ssubset_of_ne fun h => NE_not_subset_NQuasiP h.symm.subset

section NPSeparation

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

private abbrev encQPUniv : Desc × List Bool ↪ List Bool :=
  encProd eDesc encBits

private def qpUnivDecoder : Decoder encQPUniv :=
  Decoder.pair descDecoder .bits

private def qpUnivExp (z : List Bool) : ℕ :=
  (Nat.size (min (qpUnivDecoder.decode z).2.length z.length) + 1) ^ 2

private def qpUnivInstance (z : List Bool) : NEXPBoundedAcceptanceInstance :=
  ⟨(qpUnivDecoder.decode z).1, (qpUnivDecoder.decode z).2, 2 ^ qpUnivExp z⟩

private def qpUniv : Set (List Bool) :=
  qpUnivInstance ⁻¹' NEXPBoundedAcceptance

private theorem qpUniv_mem_NQuasiP : qpUniv ∈ NQuasiP encBits := by
  have hdec : ComputableInPolyTime qpUnivDecoder.decode encBits encQPUniv :=
    qpUnivDecoder.computableInPolyTime
  have hm : ComputableInPolyTime (fun z => (qpUnivDecoder.decode z).1) encBits eDesc := by
    polytime
  have hw : ComputableInPolyTime (fun z => (qpUnivDecoder.decode z).2) encBits encBits := by
    polytime
  have hmin : ComputableInPolyTime
      (fun z : List Bool => min (qpUnivDecoder.decode z).2.length z.length) encBits encUnary := by
    have h1 : ComputableInPolyTime (fun z : List Bool => (qpUnivDecoder.decode z).2.length)
        encBits encUnary := by polytime
    have h2 : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary := by polytime
    exact (ComputableInPolyTime.unary_min.comp (h1.prod h2))
  have hsz : ComputableInPolyTime
      (fun z : List Bool => Nat.size (min (qpUnivDecoder.decode z).2.length z.length))
      encBits encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hmin)
  have hexp : ComputableInPolyTime qpUnivExp encBits encUnary := by
    unfold qpUnivExp
    polytime
  have hg : ComputableInPolyTime qpUnivInstance encBits encNEXPBoundedAcceptanceInstance :=
    encNEXPBoundedAcceptanceInstance_mk_polyTime hm hw
      (ComputableInPolyTime.binary_two_pow.comp hexp)
  have hcert : ComputableInPolyTime (fun z => 2 * (qpUnivInstance z).steps + 1) encBits encNat := by
    have := encNEXPBoundedAcceptanceInstance_steps_polyTime hg
    fun_prop
  obtain ⟨dC, _, hcert_deg⟩ := hcert.exists_degree
  have hℓ := ComputableInOWithOutput.comp ComputableInOWithOutput.natToUnary hcert_deg.inO
  have hVp : ComputableInPolyTime
      (fun q : List Bool × List Bool => NEXPBoundedAcceptance.verifier (qpUnivInstance q.1, q.2))
      (encProd encBits encBits) encBool :=
    NEXPBoundedAcceptance.computableInPolyTime_verifier.comp ((hg.comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨dV, _, hV_deg⟩ := hVp.exists_degree
  have hset : qpUniv =
      {z | ∃ w : List Bool, w.length = 2 * (qpUnivInstance z).steps + 1 ∧
        NEXPBoundedAcceptance.verifier (qpUnivInstance z, w) = true} :=
    Set.ext fun z => NEXPBoundedAcceptance.mem_iff_exists_verifier (qpUnivInstance z)
  refine mem_NQuasiP_iff.mpr ⟨3, ?_⟩
  rw [hset]
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := 2 ^ (dC + 4 * dV + 5))
    (C₀ := 5 + 7 ^ dV) hℓ hV_deg.inO fun z w hz hw => ?_
  set n := z.length
  set L := Nat.log 2 n + 1
  have hL_ge : dC + 4 * dV + 5 ≤ L :=
    (Nat.le_log_of_pow_le one_lt_two hz).trans (Nat.le_succ _)
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLsq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  have hsz_le : Nat.size (min (qpUnivDecoder.decode z).2.length n) ≤ L :=
    (Nat.size_le_size (Nat.min_le_right _ _)).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self one_lt_two n))
  have hexp_le : qpUnivExp z ≤ 4 * L ^ 2 := by
    change (Nat.size (min (qpUnivDecoder.decode z).2.length n) + 1) ^ 2 ≤ 4 * L ^ 2
    calc (Nat.size (min (qpUnivDecoder.decode z).2.length n) + 1) ^ 2
        ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * L ^ 2 := by ring
  have hsteps_le : (qpUnivInstance z).steps ≤ 2 ^ (4 * L ^ 2) :=
    Nat.pow_le_pow_right two_pos hexp_le
  have h4L : 4 * L ^ 2 ≤ L ^ 3 := by
    have : 4 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
    simpa only [pow_succ'] using this
  have hsteps3 : (qpUnivInstance z).steps ≤ 2 ^ L ^ 3 :=
    hsteps_le.trans (Nat.pow_le_pow_right two_pos h4L)
  have hn1 : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have hn3 : n ≤ 2 ^ L ^ 3 :=
    (Nat.le_succ n).trans (hn1.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
  have hdC : (n + 1) ^ dC ≤ 2 ^ L ^ 3 := by
    have hmul : dC * L ≤ L ^ 3 := by
      have h1 : dC * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
      have h2 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
      nlinarith
    calc (n + 1) ^ dC ≤ (2 ^ L) ^ dC := Nat.pow_le_pow_left hn1 dC
      _ = 2 ^ (dC * L) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ L ^ 3 := Nat.pow_le_pow_right two_pos hmul
  have hpair_le : (encProd encBits encBits (z, w)).length + 1 ≤ 7 * 2 ^ (4 * L ^ 2) := by
    have h1 : 1 ≤ 2 ^ (4 * L ^ 2) := Nat.one_le_two_pow
    have hn4 : n ≤ 2 ^ (4 * L ^ 2) :=
      (Nat.le_succ n).trans (hn1.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
    dsimp only [Function.comp_apply] at hw
    simp only [length_encProd, encBits_apply, hw]
    omega
  have hdV : ((encProd encBits encBits (z, w)).length + 1) ^ dV ≤ 7 ^ dV * 2 ^ L ^ 3 := by
    have hmul : 4 * L ^ 2 * dV ≤ L ^ 3 := by
      have : 4 * dV * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ']
      linarith
    calc ((encProd encBits encBits (z, w)).length + 1) ^ dV
        ≤ (7 * 2 ^ (4 * L ^ 2)) ^ dV := Nat.pow_le_pow_left hpair_le dV
      _ = 7 ^ dV * 2 ^ (4 * L ^ 2 * dV) := by rw [mul_pow, ← pow_mul]
      _ ≤ 7 ^ dV * 2 ^ L ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hmul)
  change n + ((n + 1) ^ dC + (2 * (qpUnivInstance z).steps + 1)) +
      ((encProd encBits encBits (z, w)).length + 1) ^ dV ≤
    (5 + 7 ^ dV) * 2 ^ L ^ 3 + (5 + 7 ^ dV)
  have h1p : 1 ≤ 2 ^ L ^ 3 := Nat.one_le_two_pow
  calc n + ((n + 1) ^ dC + (2 * (qpUnivInstance z).steps + 1)) +
        ((encProd encBits encBits (z, w)).length + 1) ^ dV
      ≤ 2 ^ L ^ 3 + (2 ^ L ^ 3 + (2 * 2 ^ L ^ 3 + 2 ^ L ^ 3)) + 7 ^ dV * 2 ^ L ^ 3 := by omega
    _ = (5 + 7 ^ dV) * 2 ^ L ^ 3 := by ring
    _ ≤ (5 + 7 ^ dV) * 2 ^ L ^ 3 + (5 + 7 ^ dV) := Nat.le_add_right _ _

private theorem exists_qpUniv_embed_of_mem_NTIME_pow {A : Set (List Bool)} {D : ℕ}
    (hA : A ∈ NTIME encBits fun n => (n + 1) ^ D) :
    ∃ (m : Desc) (M₀ : ℕ), 1 ≤ M₀ ∧ ∀ x : List Bool, M₀ ≤ x.length →
      (x ∈ A ↔ encQPUniv (m, x) ∈ qpUniv) := by
  obtain ⟨c₁, c₂, k, State, hfinite, ntm, hdec⟩ := hA
  have := Fintype.ofFinite State
  obtain ⟨cV, ⟨kV, StateV, hfinV, tm, htm⟩, -⟩ :=
    MultiTapePTM.computableInO_decide_runClosedCoins ntm.choiceTable
  have := Fintype.ofFinite StateV
  let eSV : StateV ↪ ℕ := (Fintype.equivFin StateV).toEmbedding.trans Fin.valEmbedding
  let M := Nat.card (Turing.Action k Bool State)
  let C := (cV + 1) * (M * (c₁ + c₂) + 4)
  let M₀ := max 1 (2 ^ (C + D + 2))
  refine ⟨desc eSV eBit tm, M₀, le_max_left _ _, fun x hx => ?_⟩
  have hdec_eq : qpUnivDecoder.decode (encQPUniv (desc eSV eBit tm, x)) = (desc eSV eBit tm, x) :=
    qpUnivDecoder.decode_enc _
  have hx_le : x.length ≤ (encQPUniv (desc eSV eBit tm, x)).length := by
    simp only [encQPUniv, length_encProd, encBits_apply]
    omega
  have hinst : qpUnivInstance (encQPUniv (desc eSV eBit tm, x)) =
      ⟨desc eSV eBit tm, x, 2 ^ ((Nat.size x.length + 1) ^ 2)⟩ := by
    simp only [qpUnivInstance, qpUnivExp, hdec_eq, Nat.min_eq_left hx_le]
  set T := 2 ^ ((Nat.size x.length + 1) ^ 2) with hT
  have hT_ge : C * (x.length + 1) ^ (D + 1) ≤ T := by
    have hlog : C + D + 2 ≤ Nat.log 2 x.length :=
      Nat.le_log_of_pow_le one_lt_two ((le_max_right _ _).trans hx)
    have hsz_ge : C + D + 2 ≤ Nat.size x.length :=
      hlog.trans (Nat.le_of_lt (Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega))))
    have hx_sz : x.length + 1 ≤ 2 ^ Nat.size x.length := Nat.lt_size_self x.length
    have hexp : C + (D + 1) * Nat.size x.length ≤ (Nat.size x.length + 1) ^ 2 := by
      nlinarith
    calc C * (x.length + 1) ^ (D + 1)
        ≤ 2 ^ C * (2 ^ Nat.size x.length) ^ (D + 1) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hx_sz (D + 1))
      _ = 2 ^ (C + (D + 1) * Nat.size x.length) := by
          rw [← pow_mul, ← pow_add, mul_comm (D + 1)]
      _ ≤ T := Nat.pow_le_pow_right two_pos hexp
  rw [qpUniv, Set.mem_preimage, hinst, NEXPBoundedAcceptance.mem_iff]
  let tV (q : List Bool × List Bool) : ℕ := cV * ((encProd encBits encBits q).length + 1)
  constructor
  · intro ha
    obtain ⟨c, hc_len, hc_acc⟩ :=
      (hdec.mem_iff_exists_checkChoices (a := x)
        (L := M * (c₁ * (x.length + 1) ^ D + c₂)) le_rfl).mp ha
    have hP1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hP_le : (x.length + 1) ^ D ≤ (x.length + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D)
    have hx_le_P : x.length + 1 ≤ (x.length + 1) ^ (D + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero D) _
    have hinner :
        2 * x.length + 1 + c.length + 1 ≤ (M * (c₁ + c₂) + 4) * (x.length + 1) ^ (D + 1) := by
      have h1 : c₁ * (x.length + 1) ^ D + c₂ ≤ (c₁ + c₂) * (x.length + 1) ^ (D + 1) := by
        nlinarith
      have h2 : M * (c₁ * (x.length + 1) ^ D + c₂) ≤ M * (c₁ + c₂) * (x.length + 1) ^ (D + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left M h1
      rw [hc_len]
      nlinarith
    have hc_le : c.length ≤ T := by
      have h1 : c.length ≤ (M * (c₁ + c₂) + 4) * (x.length + 1) ^ (D + 1) := by omega
      have h2 : (M * (c₁ + c₂) + 4) * (x.length + 1) ^ (D + 1) ≤ C * (x.length + 1) ^ (D + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos cV))
      exact h1.trans (h2.trans hT_ge)
    have htV_le : tV (x, c) ≤ T := by
      have hlen : (encProd encBits encBits (x, c)).length + 1 ≤
          (M * (c₁ + c₂) + 4) * (x.length + 1) ^ (D + 1) := by enc_len
      have h1 : tV (x, c) ≤ C * (x.length + 1) ^ (D + 1) := by
        dsimp only [tV, C]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.le_succ cV) hlen
      exact h1.trans hT_ge
    obtain ⟨hhalt, hout⟩ := (htm (x, c)).runFrom_of_le htV_le
    exact ⟨c, hc_le, (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSV tm x T c).mpr
      ⟨hhalt, hout.trans (congrArg List.singleton hc_acc)⟩⟩
  · rintro ⟨c, -, hacc⟩
    obtain ⟨hhalt, hout⟩ := (NEXPBoundedAcceptanceInstance.accepts_desc_iff _ _ _ _ _).mp hacc
    have hrun_eq := tm.runFrom_eq_of_halt _ (Nat.le_max_left T (tV (x, c))) hhalt
    obtain ⟨-, hout'⟩ := (htm (x, c)).runFrom_of_le (Nat.le_max_right T _)
    have hout_eq : [true] = [ntm.checkChoices encBits (x, c)] :=
      hout.symm.trans ((congrArg Cfg.output hrun_eq).symm.trans hout')
    exact (hdec x).2.mpr (ntm.accepts_of_runClosedCoins_choiceTable
      (of_decide_eq_true (List.singleton_injective hout_eq).symm))

/-- **`NQuasiP ⊄ NP`**: nondeterministic quasi-polynomial time is not contained in `NP` on bit
strings. If `NQuasiP ⊆ NP`, then the universal quasi-polynomial language `qpUniv` has a single
polynomial-time verifier of fixed degree `E`, pulling `lazyDiagonal E` down into
`NTIME ((n + 1) ^ E)` and contradicting `Cslib.Complexity.lazyDiagonal_notMem_NTIME`. -/
theorem NQuasiP_not_subset_NP : ¬ (NQuasiP encBits ⊆ NP encBits) := by
  classical
  intro hsub
  obtain ⟨p, V, hV, hVer⟩ := mem_NP.mp (hsub qpUniv_mem_NQuasiP)
  obtain ⟨dV, _, hV_deg⟩ := hV.exists_degree
  obtain ⟨Cp, dp, hCp⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval p)).exists_le
  obtain ⟨dP, _, hP_deg⟩ := (ComputableInPolyTime.unary_eval p).exists_degree
  let E : ℕ := dP + (dV + 2) * (dp + 1) + 2
  obtain ⟨m, M₀, hM₀, hembed⟩ := exists_qpUniv_embed_of_mem_NTIME_pow (lazyDiagonal_mem_NTIME E)
  let pre : List Bool := encQPUniv (m, [])
  have hpre_eq (x : List Bool) : pre ++ x = encQPUniv (m, x) := by
    simp only [pre, encQPUniv, encProd_apply, encBits_apply, List.append_nil]
  let S : Set (List Bool) := {x | x.length < M₀ ∧ x ∈ lazyDiagonal E}
  have hSfin : S.Finite := (List.finite_length_lt Bool M₀).subset fun _ hx => hx.1
  let lst : List (List Bool) := hSfin.toFinset.toList
  have hlst (x : List Bool) : lst.contains x = true ↔ x.length < M₀ ∧ x ∈ lazyDiagonal E := by
    rw [List.contains_iff_mem, Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  let ℓ (x : List Bool) : ℕ := p.eval (pre.length + x.length)
  let guard (q : List Bool × List Bool) : Bool := (q.1.drop (M₀ - 1)).isEmpty
  have hguard_iff (q : List Bool × List Bool) : guard q = true ↔ q.1.length < M₀ := by
    simp only [guard, List.isEmpty_iff, List.drop_eq_nil_iff]
    omega
  let V' (q : List Bool × List Bool) : Bool :=
    if guard q then lst.contains q.1 else V (pre ++ q.1, q.2)
  have hset : lazyDiagonal E = {x | ∃ w : List Bool, w.length = ℓ x ∧ V' (x, w) = true} := by
    ext x
    by_cases hx : M₀ ≤ x.length
    · have hg : guard (x, []) = false := by
        rw [Bool.eq_false_iff]
        intro h
        have hlt : x.length < M₀ := (hguard_iff (x, [])).mp h
        omega
      have hguard_false (w : List Bool) : guard (x, w) = false := hg
      have hV' (w : List Bool) : V' (x, w) = V (pre ++ x, w) := by
        dsimp only [V']
        rw [hguard_false w]
        rfl
      simp only [Set.mem_ofPred_eq, hV']
      rw [hembed x hx, ← hpre_eq x, hVer (pre ++ x)]
      simp only [ℓ, encBits_apply, List.length_append]
    · have hg (w : List Bool) : guard (x, w) = true :=
        (hguard_iff (x, w)).mpr (by dsimp only; omega)
      have hV' (w : List Bool) : V' (x, w) = lst.contains x := by
        dsimp only [V']
        rw [hg w]
        rfl
      simp only [Set.mem_ofPred_eq, hV', hlst]
      exact ⟨fun h => ⟨List.replicate (ℓ x) false, List.length_replicate, by omega, h⟩,
        fun ⟨_, _, _, h⟩ => h⟩
  have hadd : ComputableInOWithOutput (fun x : List Bool => pre.length + x.length)
      encBits encUnary (fun x => x.length + x.length) (fun x => x.length + x.length) :=
    (ComputableInOWithOutput.bitsLengthUnary'
      (ComputableInOWithOutput.bitsAppend'
        (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBits) pre)
        (ComputableInOWithOutput.of_eq (f := fun x : List Bool => x) fun _ => rfl))).of_enc_eq
      fun x => congrArg encUnary List.length_append.symm
  have hℓ : ComputableInOWithOutput ℓ encBits encUnary _ _ := hP_deg.inO.comp hadd
  have hguard_O : ComputableInOWithOutput guard (encProd encBits encBits) encBool _ _ :=
    (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear
      (ComputableInOWithOutput.bitsDrop' (ComputableInOWithOutput.fst encBits encBits)
        (ComputableInOWithOutput.const (encIn := encProd encBits encBits)
          (encMid := encUnary) (M₀ - 1)))
  have hlst_pt : ComputableInPolyTime (fun q : List Bool × List Bool => lst.contains q.1)
      (encProd encBits encBits) encBool :=
    ComputableInPolyTime.contains (.const lst) (.fst encBits encBits)
  obtain ⟨_, _, hlst_deg⟩ := hlst_pt.exists_degree
  have hlst_O := hlst_deg.inO
  have hmap :=
    (ComputableInOWithOutput.bitsAppend'
      (ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBits) pre)
      (ComputableInOWithOutput.fst encBits encBits)).prod
      (ComputableInOWithOutput.snd encBits encBits)
  have hV_else := hV_deg.inO.comp hmap
  have hV'_O := hguard_O.ite hlst_O hV_else
  have hmem : lazyDiagonal E ∈ NTIME encBits fun n => (n + 1) ^ E := by
    rw [hset]
    let K₁ := (pre.length + 1) ^ dP
    let K₂ := Cp * (pre.length + 1) ^ dp
    let K₃ := 2 * pre.length + K₂ + 4
    refine setOf_exists_mem_NTIME_of_eventually (M₀ := M₀)
      (C₀ := 20 + K₁ + 10 * K₂ + K₃ ^ dV) hℓ hV'_O fun x w hx hw => ?_
    set n := x.length with hn
    set M := (n + 1) ^ E with hM
    have hguard_f : guard (x, w) = false := by
      rw [Bool.eq_false_iff]
      intro h
      have hlt : x.length < M₀ := (hguard_iff (x, w)).mp h
      simp only [encBits_apply] at hx
      omega
    have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpowE (a : ℕ) (ha : a ≤ E) : (n + 1) ^ a ≤ M :=
      Nat.pow_le_pow_right (Nat.succ_pos n) ha
    have hnE : n + 1 ≤ M := Nat.le_self_pow (by omega) _
    have hpre_n : pre.length + n + 1 ≤ (pre.length + 1) * (n + 1) := by nlinarith
    have hℓ_bound : (pre.length + n + 1) ^ dP ≤ K₁ * M := by
      calc (pre.length + n + 1) ^ dP
          ≤ ((pre.length + 1) * (n + 1)) ^ dP := Nat.pow_le_pow_left hpre_n dP
        _ = K₁ * (n + 1) ^ dP := mul_pow _ _ _
        _ ≤ K₁ * M := Nat.mul_le_mul_left _ (hpowE dP (by dsimp only [E]; omega))
    have hw_bound : w.length ≤ K₂ * (n + 1) ^ dp := by
      rw [hw]
      calc p.eval (pre.length + n)
          ≤ Cp * (pre.length + n + 1) ^ dp := hCp _
        _ ≤ Cp * ((pre.length + 1) * (n + 1)) ^ dp :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpre_n dp)
        _ = K₂ * (n + 1) ^ dp := by rw [mul_pow, mul_assoc]
    have hdp_E : (n + 1) ^ dp ≤ M := hpowE dp (by dsimp only [E]; nlinarith)
    have hw_E : w.length ≤ K₂ * M := hw_bound.trans (Nat.mul_le_mul_left _ hdp_E)
    have hpair_pre :
        (encProd encBits encBits (pre ++ x, w)).length + 1 ≤ K₃ * (n + 1) ^ (dp + 1) := by
      have h1 : 1 ≤ (n + 1) ^ (dp + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hn1 : n + 1 ≤ (n + 1) ^ (dp + 1) := Nat.le_self_pow (Nat.succ_ne_zero dp) _
      have hdp1 : (n + 1) ^ dp ≤ (n + 1) ^ (dp + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ dp)
      have hw1 : w.length ≤ K₂ * (n + 1) ^ (dp + 1) :=
        hw_bound.trans (Nat.mul_le_mul_left _ hdp1)
      simp only [length_encProd, encBits_apply, List.length_append, ← hn]
      dsimp only [K₃]
      nlinarith
    have hVdV :
        ((encProd encBits encBits (pre ++ x, w)).length + 1) ^ dV ≤ K₃ ^ dV * M := by
      calc ((encProd encBits encBits (pre ++ x, w)).length + 1) ^ dV
          ≤ (K₃ * (n + 1) ^ (dp + 1)) ^ dV := Nat.pow_le_pow_left hpair_pre dV
        _ = K₃ ^ dV * (n + 1) ^ ((dp + 1) * dV) := by rw [mul_pow, ← pow_mul]
        _ ≤ K₃ ^ dV * M :=
            Nat.mul_le_mul_left _ (hpowE _ (by dsimp only [E]; nlinarith))
    have hsum : (20 + K₁ + 10 * K₂ + K₃ ^ dV) * M =
        20 * M + K₁ * M + 10 * (K₂ * M) + K₃ ^ dV * M := by ring
    dsimp only [Function.comp_apply, encBits_apply]
    rw [hguard_f]
    simp only [Bool.false_eq_true, ↓reduceIte, encUnary_apply, List.length_replicate,
      length_encProd, encBits_apply, ← hn, ← hM] at hVdV ⊢
    rw [hsum]
    clear_value n M
    omega
  exact lazyDiagonal_notMem_NTIME E hmem

/-- **`NP ⊊ NQuasiP`**: nondeterministic polynomial time is strictly contained in
nondeterministic quasi-polynomial time on bit strings. -/
theorem NP_ssubset_NQuasiP : NP encBits ⊂ NQuasiP encBits :=
  NP_subset_NQuasiP.ssubset_of_ne fun h => NQuasiP_not_subset_NP h.symm.subset

end NPSeparation

end Cslib.Complexity
