/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Isolation
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Program

import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.S2P.Cai
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Cai's theorem: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and fixed-polynomial circuit lower bounds

Jin-Yi Cai ([Cai][Cai2007]) proved that every problem in symmetric alternation
`S₂P` (`Cslib.Complexity.S2P`) is decidable in zero-error probabilistic polynomial time with an `NP`
oracle (`S₂P ⊆ ZPP^NP`), building on `Cslib.Complexity.ZPPWithOracle` from
`CslibFrontier/Computability/Complexity/Classes/Oracle/ZPPNP.lean`. Combined with
Russell–Sundaram `MA ⊆ S₂P` (`Cslib.Complexity.MA_subset_S2P`) and the Cai–Sengupta
fixed-polynomial circuit lower bound in `S₂P` (`Cslib.Complexity.exists_mem_S2P_notMem_SIZE`), this
yields unconditional `ZPP^NP` circuit lower bounds (`∀ k, ZPP^NP ⊄ SIZE(O(n ^ k))`).

## Algorithm and proof overview

The core construction is split across three submodules re-exported by this file:
* `CslibFrontier/Computability/Complexity/Classes/S2P/ZPPNP/Oracle.lean`: parameterized `NP^O`
  oracle language `caiOracle V_raw` and bit-by-bit prefix witness extraction
  `extractBitsProgram`.
* `CslibFrontier/Computability/Complexity/Classes/S2P/ZPPNP/Program.lean`: deterministic
  `WordQueryComp` algorithm `caiProgram`, coin-length polynomial `caiCoinPoly`, round-state
  evolution `caiStateAt`, and zero-error soundness `caiStateAt_soundness`.
* `CslibFrontier/Computability/Complexity/Classes/S2P/ZPPNP/Isolation.lean`: pairwise-independent
  isolation combinatorics, surviving witness sets `survivingY`, halving invariant `goodAt`, and
  the single-round failure reduction `round_step_fail_implies`.

This umbrella module establishes the `ZPP^NP` closure/collapse properties, completes the global
union bound across all `m + 1` rounds (`caiDecidesWithZeroError`), and derives the main complexity
inclusions and circuit lower bounds.

## Main definitions

* `Cslib.Complexity.ZPPNP`: `⋃ O ∈ NP encBits, ZPPWithOracle O enc`.

## Main results

* `Cslib.Complexity.compl_mem_ZPPNP_iff`: complement closure of `ZPP^NP`.
* `Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two`: `ZPP^NP ⊆ Σ₂P ∩ Π₂P`.
* `Cslib.Complexity.PolyTimeReducible.ZPPWithOracle_subset`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPNP`,
  `Cslib.Complexity.ZPPNP_eq_ZPPWithOracle_image_SAT`: oracle monotonicity, many-one reduction
  closure, and `SAT` collapse `ZPP^NP = ZPP^(encCNF '' SAT)`.
* `Cslib.Complexity.exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`:
  relativized **Cai's theorem** (`S₂^O ⊆ ⋃ O' ∈ NP^O, ZPP^{O'}`) in verifier form [Cai2007].
* `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT`,
  `Cslib.Complexity.S2P_subset_ZPPNP`: **Cai's theorem** `S₂P ⊆ ZPP^SAT = ZPP^NP` [Cai2007].
* `Cslib.Complexity.MA_subset_ZPPNP`, `Cslib.Complexity.BPP_subset_ZPPNP`:
  `BPP ⊆ MA ⊆ ZPP^NP`.
* `Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE`:
  unconditional fixed-polynomial Boolean circuit lower bounds in `ZPP^NP`.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Probability Turing.MultiTapeTM BitString

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### `ZPP^NP` structure, collapse, and closure properties -/

/-- The complexity class `ZPP^NP` of problems decided by zero-error probabilistic polynomial-time
machines with access to an `NP` oracle on bit strings. -/
@[expose] def ZPPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPPWithOracle O enc

/-- Membership characterization for `ZPP^NP`. -/
theorem mem_ZPPNP : A ∈ ZPPNP enc ↔ ∃ O ∈ NP encBits, A ∈ ZPPWithOracle O enc := by
  simp only [ZPPNP, Set.mem_iUnion, exists_prop]

/-- `ZPP^NP` is closed under complement. -/
private theorem compl_mem_ZPPNP (hA : A ∈ ZPPNP enc) : Aᶜ ∈ ZPPNP enc := by
  obtain ⟨O, hO, hAO⟩ := mem_ZPPNP.mp hA
  exact mem_ZPPNP.mpr ⟨O, hO, compl_mem_ZPPWithOracle hAO⟩

/-- `ZPP^NP` is closed under complement. -/
theorem compl_mem_ZPPNP_iff : Aᶜ ∈ ZPPNP enc ↔ A ∈ ZPPNP enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_ZPPNP h, compl_mem_ZPPNP⟩

/-- `ZPP^NP ⊆ Σ₂P ∩ Π₂P`. -/
theorem ZPPNP_subset_SigmaP_two_inter_PiP_two (enc : α ↪ List Bool) :
    ZPPNP enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  Set.iUnion₂_subset fun _ hO => ZPPWithOracle_subset_SigmaP_two_inter_PiP_two hO enc

/-- Polynomial-time many-one oracle reduction lifts `ZPP^O₁ ⊆ ZPP^O₂`. -/
theorem PolyTimeReducible.ZPPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    ZPPWithOracle O₁ enc ⊆ ZPPWithOracle O₂ enc := fun _ ⟨p, V, hV, hdec⟩ =>
  ⟨p, V, hV.of_polyTimeReducible hO, hdec⟩

/-- By Cook–Levin, `ZPP^NP` collapses to `ZPP` with the single oracle `encCNF '' SAT`. -/
theorem ZPPNP_eq_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    ZPPNP enc = ZPPWithOracle (encCNF '' SAT) enc := by
  apply Set.Subset.antisymm
  · intro B hB
    obtain ⟨O, hO, hBO⟩ := mem_ZPPNP.mp hB
    obtain ⟨f, hf, hfO⟩ := CookLevin.SAT_npHard encBits O hO
    have henc : ComputableInPolyTime (fun w => encCNF (f w)) encBits encBits := hf.encoding_comp
    have hred : PolyTimeReducible encBits encBits O (encCNF '' SAT) :=
      ⟨fun w => encCNF (f w), henc, fun w => by
        rw [hfO w]
        exact ⟨fun h => ⟨f w, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩⟩
    exact hred.ZPPWithOracle_subset enc hBO
  · exact Set.subset_biUnion_of_mem (u := fun O => ZPPWithOracle O enc) image_SAT_mem_NP

/-- `ZPP ⊆ ZPP^NP`. -/
theorem ZPP_subset_ZPPNP (enc : α ↪ List Bool) : ZPP enc ⊆ ZPPNP enc :=
  (ZPP_subset_ZPPWithOracle (encCNF '' SAT) enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `P ⊆ ZPP^NP`. -/
theorem P_subset_ZPPNP (enc : α ↪ List Bool) : P enc ⊆ ZPPNP enc :=
  ((P_subset_PWithOracle (encCNF '' SAT) enc).trans
    (PWithOracle_subset_ZPPWithOracle (encCNF '' SAT) enc)).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `ZPP^O` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPWithOracle {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPWithOracle O encB) :
    A ∈ ZPPWithOracle O encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, V, hV, hdec⟩ := hB
  obtain ⟨P₁, hP₁⟩ := hf.exists_polynomial_eval_length_le p
  let coinLen (a : α) : ℕ := p.eval (encB (f a)).length
  let prepare (x : α × List Bool) : β × List Bool := (f x.1, x.2.take (coinLen x.1))
  have hprep : ComputableInPolyTime prepare (encProd encA encBits) (encProd encB encBits) := by
    realize_ppt [prepare, coinLen]
  refine ⟨P₁, fun x => V (prepare x), hV.preprocess hprep, fun a => ?_⟩
  constructor
  · intro r b hb
    have hlen : coinLen a ≤ P₁.eval (encA a).length := hP₁ a
    obtain ⟨u, hu⟩ : ∃ u : Fin (coinLen a) → Bool,
        List.ofFn u = (List.ofFn r).take (coinLen a) := by
      refine ⟨fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩, List.ext_getElem ?_ ?_⟩
      · simp only [List.length_ofFn, List.length_take]
        omega
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, List.getElem_take]
    have hb' : V (f a, List.ofFn u) = some b := by
      simpa only [prepare, hu] using hb
    exact ((hdec (f a)).1 u b hb').trans (hiff a).symm
  · have hlen : coinLen a ≤ P₁.eval (encA a).length := hP₁ a
    have htake : acceptCount (fun x => (V (prepare x)).isSome) a (P₁.eval (encA a).length) =
        2 ^ (P₁.eval (encA a).length - coinLen a) *
          acceptCount (fun x => (V x).isSome) (f a) (coinLen a) := by
      simpa only [acceptCount, prepare] using
        BitString.card_filter_take hlen (fun w => (V (f a, w)).isSome = true)
    rw [htake]
    calc 2 ^ P₁.eval (encA a).length
        = 2 ^ (P₁.eval (encA a).length - coinLen a + coinLen a) := by
          rw [Nat.sub_add_cancel hlen]
      _ = 2 ^ (P₁.eval (encA a).length - coinLen a) * 2 ^ coinLen a := pow_add _ _ _
      _ ≤ 2 ^ (P₁.eval (encA a).length - coinLen a) *
            (2 * acceptCount (fun x => (V x).isSome) (f a) (coinLen a)) :=
          Nat.mul_le_mul_left _ (hdec (f a)).2
      _ = 2 * (2 ^ (P₁.eval (encA a).length - coinLen a) *
            acceptCount (fun x => (V x).isSome) (f a) (coinLen a)) := by ring

/-- `ZPP^NP` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPNP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPNP encB) :
    A ∈ ZPPNP encA := by
  obtain ⟨O, hO, hBO⟩ := Cslib.Complexity.mem_ZPPNP.mp hB
  exact Cslib.Complexity.mem_ZPPNP.mpr ⟨O, hO, hred.mem_ZPPWithOracle hBO⟩

/-! ### Global probabilistic completeness and zero-error verification of `caiProgram` -/

section CaiCompleteness

open Classical in
private theorem round_fail_sum_v_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) (hd : d = m - t)
    (u : BitString (t * (k * stride)))
    (hgu : goodAt enc p q V_raw a t (List.ofFn u)) :
    let Y := survivingY V_raw a enc m (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ
    let badZ := (univ : Finset (BitString mZ)).filter fun z =>
      2 ^ m < 2 ^ (t + 1) *
        (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card
    let badW : Finset (BitString (k * stride)) := univ.filter fun w =>
      ∃ z ∈ badZ, blockBadForZ enc V_raw a m mZ k stride d Y z w
    #{wv : BitString (k * stride + d * (k * stride)) |
        goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
          ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} ≤
      badW.card * 2 ^ (d * (k * stride)) := by
  intro Y badZ badW
  have hsplit2_eq :
      #{wv : BitString (k * stride + d * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} =
        ∑ w : BitString (k * stride), #{v : BitString (d * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn u ++ (List.ofFn w ++ List.ofFn v)) ∧
            ¬ goodAt enc p q V_raw a (t + 1)
                (List.ofFn u ++ (List.ofFn w ++ List.ofFn v))} := by
    rw [← BitString.card_filter_ofFn_add (k * stride) (d * (k * stride))
      (fun w_l v_l => goodAt enc p q V_raw a t (List.ofFn u ++ (w_l ++ v_l)) ∧
        ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ (w_l ++ v_l)))]
    refine congrArg Finset.card (Finset.filter_congr fun wv _ => ?_)
    simp only [List.take_append_drop]
  rw [hsplit2_eq]
  calc _ ≤ ∑ w : BitString (k * stride), if w ∈ badW then 2 ^ (d * (k * stride)) else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact (Finset.card_le_univ _).trans_eq BitString.card
        · refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun v _ ⟨_, hnf⟩ => ?_))
          obtain ⟨z, hz1, hz2⟩ := (round_step_fail_implies a hm hmZ hk hstride hd u w v Y rfl
            hgu hnf).2
          exact hw (mem_filter.mpr ⟨mem_univ _, z, mem_filter.mpr ⟨mem_univ _, hz1⟩, hz2⟩)
    _ = badW.card * 2 ^ (d * (k * stride)) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

open Classical in
private theorem round_fail_badW_bound {enc : α ↪ List Bool}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (htd : t + d = m) (hstride : stride = (m + 1) * m + (m + 1))
    {Y : Finset (BitString m)} (hYcard : 2 ^ t * Y.card ≤ 2 ^ m) :
    let badZ := (univ : Finset (BitString mZ)).filter fun z =>
      2 ^ m < 2 ^ (t + 1) *
        (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card
    let badW : Finset (BitString (k * stride)) := univ.filter fun w =>
      ∃ z ∈ badZ, blockBadForZ enc V_raw a m mZ k stride d Y z w
    16 ^ k * badW.card ≤ 2 ^ mZ * 15 ^ k * 2 ^ (k * stride) := by
  intro badZ badW
  let perZ (z : BitString mZ) : Finset (BitString (k * stride)) :=
    univ.filter fun w => blockBadForZ enc V_raw a m mZ k stride d Y z w
  have hcovZ : badW ⊆ badZ.biUnion perZ := fun w hw => by
    obtain ⟨z, hz, hbw⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, hbw⟩⟩
  calc 16 ^ k * badW.card
      ≤ 16 ^ k * ∑ z ∈ badZ, (perZ z).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hcovZ).trans Finset.card_biUnion_le)
    _ = ∑ z ∈ badZ, 16 ^ k * (perZ z).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _z ∈ badZ, 15 ^ k * 2 ^ (k * stride) :=
        Finset.sum_le_sum fun z hz =>
          card_filter_blockBadForZ_le a htd hstride hYcard (mem_filter.mp hz).2
    _ = badZ.card * (15 ^ k * 2 ^ (k * stride)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ mZ * (15 ^ k * 2 ^ (k * stride)) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq BitString.card)
    _ = 2 ^ mZ * 15 ^ k * 2 ^ (k * stride) := by ring

open Classical in
/-- Fixed-prefix single-round failure bound: conditioning on the coins `u` of the first `t` rounds,
at most `2 ^ mZ * (15 / 16) ^ k` of the remaining suffixes fail in round `t + 1`. -/
private theorem card_filter_round_fail_of_prefix_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1))
    (hd : d = m - t) (htd : t + d = m) (u : BitString (t * (k * stride))) :
    16 ^ k * #{wv : BitString (k * stride + d * (k * stride)) |
        goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
          ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} ≤
      2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) := by
  have hlenU : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length +
        (p.eval (enc a).length + 1))) = (List.ofFn u).length := by
    simp only [List.length_ofFn, ← hm, ← hmZ, ← hk, ← hstride]
  have hgoodU_eq (wv : BitString (k * stride + d * (k * stride))) :
      goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ↔
        goodAt enc p q V_raw a t (List.ofFn u) := by
    have hst := caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn wv) hlenU.le
    simp only [goodAt, hst]
  by_cases hgu : goodAt enc p q V_raw a t (List.ofFn u)
  · have hgu' : (caiStateAt enc p q V_raw a t (List.ofFn u)).result.isSome = true ∨
        2 ^ t * (survivingY V_raw a enc m
          (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ).card ≤ 2 ^ m := by
      dsimp only [goodAt] at hgu
      rwa [← hm] at hgu
    rcases hgu' with hres | hYcard
    · have hzero : ∀ wv : BitString (k * stride + d * (k * stride)),
          ¬ (goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)) := fun wv ⟨_, hnwv⟩ =>
        hnwv (Or.inl (by
          have hst := caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn wv)
            hlenU.le
          rw [caiStateAt_succ, hst]
          dsimp only [caiRoundStepProgram]
          rw [ite_eq_left hres, OracleComp.interpret_pure]
          exact hres))
      rw [Finset.filter_eq_empty_iff.mpr fun wv _ => hzero wv, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have hsumV := round_fail_sum_v_le a hm hmZ hk hstride hd u hgu
      have hbadW := round_fail_badW_bound (enc := enc) (V_raw := V_raw) (mZ := mZ) (k := k)
        a htd hstride hYcard
      calc 16 ^ k * _ ≤ 16 ^ k * (_ * 2 ^ (d * (k * stride))) := Nat.mul_le_mul_left _ hsumV
        _ = (16 ^ k * _) * 2 ^ (d * (k * stride)) := by ring
        _ ≤ (2 ^ mZ * 15 ^ k * 2 ^ (k * stride)) * 2 ^ (d * (k * stride)) :=
            Nat.mul_le_mul_right _ hbadW
        _ = 2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) := by
            rw [pow_add, mul_assoc]
  · rw [Finset.filter_eq_empty_iff.mpr fun wv _ ⟨hgw, _⟩ => hgu ((hgoodU_eq wv).mp hgw),
      Finset.card_empty, mul_zero]
    exact Nat.zero_le _

private theorem card_filter_ofFn_congr {n m : ℕ} (h : n = m) (P : List Bool → Prop)
    [DecidablePred fun r : BitString n => P (List.ofFn r)]
    [DecidablePred fun r : BitString m => P (List.ofFn r)] :
    #{r : BitString n | P (List.ofFn r)} = #{r : BitString m | P (List.ofFn r)} := by
  let eCast := finCongr h
  refine Finset.card_equiv (Equiv.piCongrLeft' (fun _ => Bool) eCast) fun r => ?_
  have hlist : List.ofFn (Equiv.piCongrLeft' (fun _ => Bool) eCast r) = List.ofFn r := by
    refine List.ext_getElem (by simp only [List.length_ofFn, h]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, Equiv.piCongrLeft'_apply, eCast]
    rfl
  simp only [mem_filter, mem_univ, true_and, hlist]

open Classical in
/-- Single-round failure bound across all total coin strings `r`: in any round `t ≤ m`, at most a
`2 ^ mZ * (15 / 16) ^ k` fraction of coin strings transition from `goodAt t` to `¬ goodAt (t + 1)`.
-/
private theorem card_filter_round_fail_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) (htm : t ≤ m) :
    16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
        goodAt enc p q V_raw a t (List.ofFn r) ∧ ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} ≤
      2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
  let d := m - t
  have htd : t + d = m := Nat.add_sub_of_le htm
  have hsplitLen : (m + 1) * (k * stride) =
      t * (k * stride) + (k * stride + d * (k * stride)) := by
    rw [show m + 1 = t + (1 + d) from by omega, add_mul, one_add_mul]
  have hcast :
      #{r : BitString ((m + 1) * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} =
        #{r : BitString (t * (k * stride) + (k * stride + d * (k * stride))) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} := by
    convert card_filter_ofFn_congr hsplitLen fun cs =>
      goodAt enc p q V_raw a t cs ∧ ¬ goodAt enc p q V_raw a (t + 1) cs
  have hfilter_eq :
      #{r : BitString (t * (k * stride) + (k * stride + d * (k * stride))) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} =
        ∑ u : BitString (t * (k * stride)),
          #{wv : BitString (k * stride + d * (k * stride)) |
            goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
              ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} := by
    rw [← BitString.card_filter_ofFn_add (t * (k * stride)) (k * stride + d * (k * stride))
      (fun u wv => goodAt enc p q V_raw a t (u ++ wv) ∧ ¬ goodAt enc p q V_raw a (t + 1) (u ++ wv))]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    simp only [List.take_append_drop]
  rw [hcast, hfilter_eq, Finset.mul_sum]
  calc ∑ u : BitString (t * (k * stride)),
        16 ^ k * #{wv : BitString (k * stride + d * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)}
      ≤ ∑ _u : BitString (t * (k * stride)),
          2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) :=
        Finset.sum_le_sum fun u _ =>
          card_filter_round_fail_of_prefix_le a hm hmZ hk hstride rfl htd u
    _ = 2 ^ (t * (k * stride)) * (2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride))) := by
        rw [Finset.sum_const, smul_eq_mul, card_univ, BitString.card]
    _ = 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
        rw [hsplitLen, pow_add]
        ring

open Classical in
private theorem card_filter_not_goodAt_le_aux {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {m mZ k stride : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) :
    16 * #{r : BitString ((m + 1) * (k * stride)) |
      ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} ≤
      2 ^ ((m + 1) * (k * stride)) := by
  have hgood0 : ∀ coins : List Bool, goodAt enc p q V_raw a 0 coins := fun _ => Or.inr (by
    simp only [pow_zero, one_mul, caiStateAt_zero, survivingY, List.all_nil, filter_true,
      card_univ, BitString.card, le_refl])
  have hcover : (univ.filter fun r : BitString ((m + 1) * (k * stride)) =>
        ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)) ⊆
      (Finset.range (m + 1)).biUnion fun t =>
        univ.filter fun r : BitString ((m + 1) * (k * stride)) =>
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    by_contra hnone
    have hall : ∀ t ≤ m + 1, goodAt enc p q V_raw a t (List.ofFn r) := fun t ht => by
      induction t with
      | zero => exact hgood0 _
      | succ t ih =>
        by_contra hnt
        exact hnone (mem_biUnion.mpr ⟨t, mem_range.mpr (Nat.lt_of_succ_le ht),
          mem_filter.mpr ⟨mem_univ _, ih (Nat.le_of_succ_le ht), hnt⟩⟩)
    exact hr (hall (m + 1) le_rfl)
  have hsumAll :
      16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
          ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} ≤
        (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
    calc 16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
            ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)}
        ≤ 16 ^ k * ∑ t ∈ Finset.range (m + 1),
            #{r : BitString ((m + 1) * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn r) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
      _ = ∑ t ∈ Finset.range (m + 1),
            16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn r) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ Finset.range (m + 1),
            2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) :=
          Finset.sum_le_sum fun t ht =>
            card_filter_round_fail_le a hm hmZ hk hstride (Nat.lt_succ_iff.mp (mem_range.mp ht))
      _ = (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
          ring
  have hmul16 :
      16 ^ k * (16 * #{r : BitString ((m + 1) * (k * stride)) |
          ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)}) ≤
        16 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
    calc 16 ^ k * (16 * _) = 16 * (16 ^ k * _) := by ring
      _ ≤ 16 * ((m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride))) :=
          Nat.mul_le_mul_left _ hsumAll
      _ = (16 * (m + 1) * 2 ^ mZ * 15 ^ k) * 2 ^ ((m + 1) * (k * stride)) := by ring
      _ ≤ 16 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
          rw [hk]
          exact Nat.mul_le_mul_right _ (cai_union_arith m mZ)
  exact Nat.le_of_mul_le_mul_left hmul16 (pow_pos (by decide) _)

private theorem card_filter_not_goodAt_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) :
    letI : DecidablePred (fun r : BitString ((caiCoinPoly p q).eval (enc a).length) =>
      ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) (List.ofFn r)) :=
      Classical.decPred _
    16 * #{r : BitString ((caiCoinPoly p q).eval (enc a).length) |
      ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) (List.ofFn r)} ≤
      2 ^ (caiCoinPoly p q).eval (enc a).length := by
  classical
  have heval := caiCoinPoly_eval p q (enc a).length
  have hcast := card_filter_ofFn_congr heval fun cs =>
    ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) cs
  have haux := card_filter_not_goodAt_le_aux (enc := enc) (p := p) (q := q)
    (V_raw := V_raw) a rfl rfl rfl rfl
  refine (Nat.mul_le_mul_left 16 ?_).trans (haux.trans_eq (congrArg (2 ^ ·) heval.symm))
  convert hcast.le

private noncomputable def caiFn (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (x : α × List Bool) : Option Bool :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw)) (caiProgram enc p q x)

private theorem caiFn_eq (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    caiFn enc p q V_raw (a, coins) =
      let finalSt := caiStateAt enc p q V_raw a (p.eval (enc a).length + 1) coins
      if finalSt.result.isSome then finalSt.result
      else
        let hasY := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (queryBit (encCaiOracleQuery (caiQueryY (caiRoundInputOf enc p q (a, coins))
            finalSt.sideZ)))
        if !hasY then some false else none := by
  change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (caiProgram enc p q (a, coins))).run = _
  dsimp only [caiProgram, caiStateAt]
  simp only [OracleComp.interpret_bind, Id.run_bind]
  have hlenY : (caiRoundInputOf enc p q (a, coins)).lenY = p.eval (enc a).length := rfl
  rw [hlenY]
  by_cases hres : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (OracleComp.iterate (p.eval (enc a).length + 1)
        (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins)))
        ⟨0, none, []⟩)).run.result.isSome
  · simp only [ite_eq_left hres, OracleComp.interpret_pure, Id.run_pure]
    dsimp only [Id.run] at hres ⊢
    rw [ite_eq_left hres]
  · simp only [ite_eq_right hres, OracleComp.interpret_map, Id.run_map]
    dsimp only [Id.run] at hres ⊢
    rw [ite_eq_right hres]

private theorem caiFn_isSome_of_goodAt {p q : Polynomial ℕ} {V_raw : List Bool × List Bool → Bool}
    {a : α} {coins : List Bool}
    (hr : goodAt enc p q V_raw a (p.eval (enc a).length + 1) coins) :
    (caiFn enc p q V_raw (a, coins)).isSome = true := by
  classical
  set m := p.eval (enc a).length with hm_def
  rw [caiFn_eq, ← hm_def]
  dsimp only
  rcases hr with hres | hYcard
  · simp only [hres, ↓reduceIte]
  · by_cases hres : (caiStateAt enc p q V_raw a (m + 1) coins).result.isSome
    · simp only [hres, ↓reduceIte]
    · simp only [hres, Bool.false_eq_true, ↓reduceIte]
      rw [interpret_queryBit_encCaiOracleQuery]
      have hYzero : (survivingY V_raw a enc m
          (caiStateAt enc p q V_raw a (m + 1) coins).sideZ).card = 0 := by
        rw [pow_add, pow_one, mul_assoc] at hYcard
        have hpos : 0 < 2 ^ m := pow_pos (by decide) _
        have : 2 * (survivingY V_raw a enc m
            (caiStateAt enc p q V_raw a (m + 1) coins).sideZ).card ≤ 1 := by nlinarith
        omega
      have hnoQ : ¬ caiQueryY (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a (m + 1) coins).sideZ ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
        simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryY, caiRoundInputOf,
          Bool.false_eq_true, ↓reduceIte, not_exists, not_and]
        intro y hyLen _ _ hyAll
        let yVec : BitString m := BitString.ofList m y
        have hyVec : List.ofFn yVec = y := BitString.ofFn_ofList hyLen
        have hyMem : yVec ∈ survivingY V_raw a enc m
            (caiStateAt enc p q V_raw a (m + 1) coins).sideZ := by
          simp only [survivingY, mem_filter, mem_univ, true_and, List.all_eq_true, hyVec]
          exact hyAll
        have hpos := Finset.card_pos.mpr ⟨yVec, hyMem⟩
        omega
      simp only [hnoQ, decide_false, Bool.not_false, ↓reduceIte, Option.isSome_some]

private theorem caiDecidesWithZeroError {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) :
    DecidesWithZeroError enc (caiCoinPoly p q) (caiFn enc p q V_raw) A := by
  classical
  intro a
  set m := p.eval (enc a).length with hm_def
  set totalCoins := (caiCoinPoly p q).eval (enc a).length
  constructor
  · intro r b hb
    rw [caiFn_eq, ← hm_def] at hb
    dsimp only at hb
    have hsound := caiStateAt_soundness hagree hS a (List.ofFn r) (m + 1)
    by_cases hres : (caiStateAt enc p q V_raw a (m + 1) (List.ofFn r)).result.isSome
    · simp only [hres, ↓reduceIte] at hb
      cases b
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun ha => (hsound.2.2.2 hb ha).elim⟩
      · exact ⟨fun _ => hsound.2.2.1 hb, fun _ => rfl⟩
    · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hb
      rw [interpret_queryBit_encCaiOracleQuery] at hb
      by_cases hY : caiQueryY (caiRoundInputOf enc p q (a, List.ofFn r))
          (caiStateAt enc p q V_raw a (m + 1) (List.ofFn r)).sideZ ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'}
      · simp only [hY, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
        exact nomatch hb
      · simp only [hY, decide_false, Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨fun h => absurd h Bool.false_ne_true, fun ha =>
          (hY (caiQueryY_holds_of_mem hagree hS ha (List.ofFn r) hsound.2.1)).elim⟩
  · have hfail_le : #{r : BitString totalCoins |
          (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤
        #{r : BitString totalCoins | ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} :=
      Finset.card_le_card fun r hr => by
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact fun hg => hr (caiFn_isSome_of_goodAt hg)
    have hfail16 : 16 * #{r : BitString totalCoins |
        (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤ 2 ^ totalCoins := by
      refine (Nat.mul_le_mul_left 16 hfail_le).trans ?_
      dsimp only [m, totalCoins]
      convert @card_filter_not_goodAt_le _ enc p q V_raw a
    have hsum : acceptCount (fun x => (caiFn enc p q V_raw x).isSome) a totalCoins +
        #{r : BitString totalCoins | (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} =
        2 ^ totalCoins := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (BitString totalCoins)))
        fun r => (caiFn enc p q V_raw (a, List.ofFn r)).isSome = true
      simp only [← ne_eq] at hc
      convert hc using 2
      · rw [acceptCount]
      · rw [Finset.card_univ, BitString.card]
    omega

end CaiCompleteness

/-! ### Main results: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and `ZPP^NP ⊄ SIZE(O(n ^ k))` -/

/-- **Relativized Cai's theorem (verifier form):** every problem `A` with an `O`-oracle `S₂`
verifier `(p, q, V)` is decided in zero-error probabilistic polynomial time with some oracle
`O' ∈ NP^O`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
    {O : Set (List Bool)} {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encProd enc encBits) encBool)
    (hS : IsS2PVerifier enc p q V A) :
    ∃ O' ∈ NPWithOracle O encBits, A ∈ ZPPWithOracle O' enc := by
  obtain ⟨g, hg, hagree⟩ := hV.exists_bool_extension
  let V_raw : List Bool × List Bool → Bool := fun x => g (encProd encBits encBits x)
  have hagree' : ∀ a w, V_raw (enc a, w) = V (a, w) := fun a w => by
    simpa only [V_raw, encProd_apply, encBits_apply] using hagree (a, w)
  exact ⟨caiOracle V_raw, caiOracle_mem_NPWithOracle hg,
    ⟨caiCoinPoly p q, caiFn enc p q V_raw,
      ⟨caiProgram enc p q, isOraclePPTOn_caiProgram enc p q, fun _ => rfl⟩,
      caiDecidesWithZeroError hagree' hS⟩⟩

/-- **Cai's theorem (`S₂P ⊆ ZPP^(encCNF '' SAT)`):** every problem in `S₂P` is decided in
zero-error probabilistic polynomial time with the canonical `NP`-complete oracle
`encCNF '' SAT`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    S2P enc ⊆ ZPPWithOracle (encCNF '' SAT) enc := by
  intro B ⟨p, q, V, hV, hS⟩
  obtain ⟨O', hO', hBO'⟩ :=
    exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
      (hV.computableInPolyTimeWithOracle ∅) hS
  rw [NPWithOracle_eq_NP empty_mem_P] at hO'
  exact (ZPPNP_eq_ZPPWithOracle_image_SAT enc).subset (mem_ZPPNP.mpr ⟨O', hO', hBO'⟩)

/-- **Cai's theorem (`S₂P ⊆ ZPP^NP`):** every problem in symmetric alternation is decided in
zero-error probabilistic polynomial time with an `NP` oracle ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPNP (enc : α ↪ List Bool) : S2P enc ⊆ ZPPNP enc :=
  (S2P_subset_ZPPWithOracle_image_SAT enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- **`MA ⊆ ZPP^NP`**, combining Russell–Sundaram (`MA ⊆ S₂P`) with Cai's theorem
([Cai][Cai2007]). -/
theorem MA_subset_ZPPNP (enc : α ↪ List Bool) : MA enc ⊆ ZPPNP enc :=
  (MA_subset_S2P (enc := enc)).trans (S2P_subset_ZPPNP enc)

/-- **`BPP ⊆ ZPP^NP`** (via `Oracle/ZPPNP`'s Zachos–Heller theorem `BPP ⊆ ZPP^(encCNF '' SAT)`). -/
theorem BPP_subset_ZPPNP (enc : α ↪ List Bool) : BPP enc ⊆ ZPPNP enc :=
  (BPP_subset_ZPPWithOracle_image_SAT enc).trans (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- **Unconditional fixed-polynomial Boolean circuit lower bound in `ZPP^NP`:** for every
`k : ℕ`, `ZPP^NP ⊄ SIZE(O(n ^ k))` ([Cai][Cai2007]). -/
theorem exists_mem_ZPPNP_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ZPPNP encBits ∧
      ∀ c, L ∉ Cslib.Circuits.Boolean.SIZE fun n => c * (n + 1) ^ k := by
  obtain ⟨L, hLS2P, hLnot⟩ := exists_mem_S2P_notMem_SIZE k
  exact ⟨L, S2P_subset_ZPPNP encBits hLS2P, hLnot⟩

end Cslib.Complexity
