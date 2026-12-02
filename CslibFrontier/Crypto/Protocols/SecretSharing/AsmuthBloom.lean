/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Mignotte and Asmuth–Bloom CRT Threshold Secret Sharing

This module formalizes Chinese Remainder Theorem (CRT) `(t, n)` threshold secret sharing over `ℕ`
and `ZMod`:

1. **Ordered Coprime Moduli Bounds:**
   - Given monotone positive moduli `m : Fin n → ℕ`, `botProd m k hk` (product of the `k`
     smallest moduli) lower-bounds `∏ i ∈ T, m i` for every coalition `T` with `k ≤ T.card`
     (`botProd_le_prod`), while `topProd m k hk` (product of the `k` largest moduli) upper-bounds
     `∏ i ∈ U, m i` for every coalition `U` with `U.card ≤ k` (`prod_le_topProd`).

2. **Mignotte `(t, n)` Threshold Secret Sharing (Mignotte, 1982/1983):**
   - `MignotteParams n` packages pairwise coprime strictly increasing moduli `m_0 < ⋯ < m_{n-1}`
     with `topProd (t - 1) < botProd t`.
   - `mignotteReconstruct` uses `Nat.chineseRemainderOfFinset` to recover any secret `s < botProd`
     uniquely from any coalition `T` of size at least `threshold`
     (`mignotteReconstruct_mignotteShare`).

3. **Asmuth–Bloom `(t, n)` Threshold Secret Sharing:**
   - `AsmuthBloomParams n` adds a secret modulus `p` coprime to every `m_i` satisfying
     `p * topProd (t - 1) < botProd t`, with lift range `liftBound := botProd / p`.
   - Sharing a secret `s : ZMod p` samples `α : Fin liftBound`, sets `y = s.val + α.val * p`, and
     hands party `i` the residue `(y : ZMod (m_i))` (`asmuthBloomShare`).
   - Every coalition `T` with `threshold ≤ T.card` reconstructs `s` deterministically
     (`asmuthBloomReconstruct_asmuthBloomShare`), and share addition reconstructs `(s₁ + s₂)`
     whenever the lifted sum stays below `∏ i ∈ T, m_i` (`asmuthBloomReconstruct_add_of_lt`,
     `asmuthBloomReconstruct_add`).
   - For any coalition `U`, the statistical distance between `asmuthBloomShareDist params U s₁` and
     `asmuthBloomShareDist params U s₂` (where `M_U = ∏ i ∈ U, m_i` and `A = params.liftBound`)
     is at most `min (A % M_U) (M_U - A % M_U) / A` (`asmuthBloom_dist_le_min`), implying `= 0`
     when `M_U ∣ A` (`asmuthBloomShareDist_eq_of_dvd`) and `≤ (params.topProd / 2) / A` for every
     unauthorized coalition `U.card < threshold` (`asmuthBloom_dist_le_topProd_div_two_of_lt`).

## Scope

This module formalizes Mignotte and Asmuth–Bloom CRT threshold secret sharing over `ℕ` and
`ZMod`: deterministic authorized reconstruction (`mignotteReconstruct_mignotteShare`,
`asmuthBloomReconstruct_asmuthBloomShare`), bounded-lift additive homomorphism
(`asmuthBloomReconstruct_add`), and exact statistical-distance bounds for Asmuth–Bloom share
distributions (`asmuthBloom_dist_le_min`, `asmuthBloomShareDist_eq_of_dvd`,
`asmuthBloom_dist_le_topProd_div_two_of_lt`). Mignotte (1983) and Asmuth–Bloom (1983) are cited
only as historical/textbook context without inspected primary-source PDF theorem locators (no
`register_result` entries are claimed). Asmuth–Bloom randomness is fixed uniformly to
`Fin (params.botProd / params.secretMod)` (independent of `s`), and unauthorized ambiguity for
Mignotte is witnessed only concretely in `CslibFrontierTests.Crypto.AsmuthBloom` rather than
proved as a general theorem.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.botProd`,
  `Cslib.Crypto.Protocols.SecretSharing.topProd`: extremal `k`-modulus products.
* `Cslib.Crypto.Protocols.SecretSharing.MignotteParams`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteShare`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteReconstruct`: Mignotte CRT threshold scheme.
* `Cslib.Crypto.Protocols.SecretSharing.AsmuthBloomParams`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomLift`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShare`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct`: Asmuth–Bloom CRT scheme.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.mignotteReconstruct_mignotteShare`: exact CRT reconstruction
  in Mignotte's scheme from any `T` with `params.threshold ≤ T.card`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct_asmuthBloomShare`: exact CRT
  reconstruction in Asmuth–Bloom's scheme from any `T` with `params.threshold ≤ T.card`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstruct_add`: additive homomorphism modulo
  `params.secretMod` when the sum of lifted secrets stays below `params.botProd`.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_min`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_topProd_div_two_of_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareDist_eq_of_dvd`: statistical privacy bounds
  for Asmuth–Bloom secret sharing.

## References

* M. Mignotte, *How to Share a Secret*, Cryptography (Burg Feuerstein 1982), Springer LNCS 149,
  pp. 371–375, 1983.
* C. Asmuth and J. Bloom, *A modular approach to key safeguarding*, IEEE Transactions on
  Information Theory, 29(2), pp. 208–210, 1983.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Finset
open Cslib.Probability
open scoped Function Cslib.Probability.PMF

section OrderedModuli

private theorem strictMono_fin_le {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f)
    (j : Fin k) : j.val ≤ (f j).val := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have hprev := ih hj'
    have hlt : f ⟨j, hj'⟩ < f ⟨j + 1, hj⟩ := hf (Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private theorem strictMono_fin_upper_aux {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    ∀ d j (hj : j < k), k - 1 - j = d → (f ⟨j, hj⟩).val + d ≤ n - 1
  | 0, j, hj, hd => by
    have h0 : (f ⟨j, hj⟩).val < n := (f ⟨j, hj⟩).isLt
    omega
  | d + 1, j, hj, hd => by
    have hj1 : j + 1 < k := by omega
    have hstep := strictMono_fin_upper_aux f hf d (j + 1) hj1 (by omega)
    have hlt : (f ⟨j, hj⟩).val < (f ⟨j + 1, hj1⟩).val := hf (Nat.lt_succ_self j)
    omega

private theorem strictMono_fin_upper_le {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f)
    (j : Fin k) : (f j).val + (k - 1 - j.val) ≤ n - 1 :=
  strictMono_fin_upper_aux f hf (k - 1 - j.val) j.val j.isLt rfl

/-- Product of the `k` smallest moduli `m 0 * ⋯ * m (k - 1)`. -/
@[expose] def botProd {n : ℕ} (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) : ℕ :=
  ∏ j : Fin k, m ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Product of the `k` largest moduli `m (n - 1) * ⋯ * m (n - k)`. -/
@[expose] def topProd {n : ℕ} (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) : ℕ :=
  ∏ j : Fin k, m ⟨n - 1 - j.val, by omega⟩

theorem topProd_pos {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) (k : ℕ) (hk : k ≤ n) :
    0 < topProd m k hk :=
  Finset.prod_pos fun _ _ => hm _

private theorem prod_orderEmb {n : ℕ} (m : Fin n → ℕ) (S : Finset (Fin n)) :
    ∏ i ∈ S, m i = ∏ j : Fin S.card, m (S.orderEmbOfFin rfl j) := by
  rw [← Finset.prod_image (f := m) (s := Finset.univ)
    fun a _ b _ h => (S.orderEmbOfFin rfl).injective h, Finset.image_orderEmbOfFin_univ]

/-- For monotone positive moduli `m`, `botProd m k hk` is at most the product of `m` over any
subset `T` of size at least `k`. -/
theorem botProd_le_prod {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : Monotone m)
    {k : ℕ} (hk : k ≤ n) {T : Finset (Fin n)} (hT : k ≤ T.card) :
    botProd m k hk ≤ ∏ i ∈ T, m i := by
  let e : Fin T.card ↪o Fin n := T.orderEmbOfFin rfl
  rw [prod_orderEmb m T, botProd]
  let inc : Fin k → Fin T.card := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hT⟩
  have hinc : Function.Injective inc := fun a b h => by
    apply Fin.ext
    simpa [inc] using congrArg Fin.val h
  have hle1 :
      ∏ j : Fin k, m ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ≤
        ∏ j : Fin k, m (e (inc j)) := by
    gcongr with j
    refine hmMono ?_
    change j.val ≤ (e (inc j)).val
    have hcomp := strictMono_fin_le (fun t : Fin T.card => e t) e.strictMono (inc j)
    simpa [inc] using hcomp
  let g : Fin T.card → ℕ := fun t => m (e t)
  have hle2 : ∏ j : Fin k, g (inc j) ≤ ∏ t : Fin T.card, g t := by
    rw [← Finset.prod_image (f := g) (fun a _ b _ h => hinc h)]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun t _ _ => Nat.succ_le_of_lt (hmPos _)
  exact le_trans hle1 hle2

/-- For monotone positive moduli `m`, the product of `m` over any subset `U` of size at most `k` is
at most `topProd m k hk`. -/
theorem prod_le_topProd {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : Monotone m)
    {k : ℕ} (hk : k ≤ n) {U : Finset (Fin n)} (hU : U.card ≤ k) :
    ∏ i ∈ U, m i ≤ topProd m k hk := by
  let e : Fin U.card ↪o Fin n := U.orderEmbOfFin rfl
  rw [prod_orderEmb m U, topProd]
  let revEmb : Fin U.card → Fin k := fun j => ⟨U.card - 1 - j.val, by omega⟩
  have hrevInj : Function.Injective revEmb := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [revEmb] at hv
    omega
  let g : Fin k → ℕ := fun j => m ⟨n - 1 - j.val, by omega⟩
  have hle1 :
      ∏ j : Fin U.card, m (e j) ≤ ∏ j : Fin U.card, g (revEmb j) := by
    gcongr with j
    refine hmMono ?_
    change (e j).val ≤ n - 1 - (U.card - 1 - j.val)
    have hup := strictMono_fin_upper_le (fun t : Fin U.card => e t) e.strictMono j
    omega
  have hle2 : ∏ j : Fin U.card, g (revEmb j) ≤ ∏ j : Fin k, g j := by
    rw [← Finset.prod_image (f := g) (fun a _ b _ h => hrevInj h)]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun j _ _ => Nat.succ_le_of_lt (hmPos _)
  exact le_trans hle1 hle2

end OrderedModuli

section Mignotte

/-- Parameters for Mignotte `(t, n)` CRT threshold secret sharing (Mignotte, 1982/1983). -/
structure MignotteParams (n : ℕ) where
  /-- Threshold `t` of shares required to reconstruct the secret (`1 ≤ t ≤ n`). -/
  threshold : ℕ
  /-- Non-triviality condition `1 ≤ threshold`. -/
  one_le_threshold : 1 ≤ threshold
  /-- Availability condition `threshold ≤ n`. -/
  threshold_le : threshold ≤ n
  /-- Strictly increasing pairwise coprime positive moduli `m 0 < ⋯ < m (n - 1)`. -/
  modulus : Fin n → ℕ
  /-- All moduli are positive. -/
  modulus_pos : ∀ i, 0 < modulus i
  /-- Moduli are strictly increasing. -/
  modulus_strictMono : StrictMono modulus
  /-- Moduli are pairwise coprime. -/
  modulus_coprime : Pairwise (Nat.Coprime on modulus)
  /-- Mignotte threshold gap: product of `t - 1` largest moduli is strictly below product of `t`
  smallest moduli. -/
  mignotte_gap :
    topProd modulus (threshold - 1) (le_trans (Nat.sub_le _ 1) threshold_le) <
      botProd modulus threshold threshold_le

namespace MignotteParams

instance {n : ℕ} (params : MignotteParams n) (i : Fin n) : NeZero (params.modulus i) :=
  ⟨(params.modulus_pos i).ne'⟩

/-- Minimum product of `params.threshold` moduli. -/
@[expose] def botProd {n : ℕ} (params : MignotteParams n) : ℕ :=
  SecretSharing.botProd params.modulus params.threshold params.threshold_le

/-- Maximum product of `params.threshold - 1` moduli. -/
@[expose] def topProd {n : ℕ} (params : MignotteParams n) : ℕ :=
  SecretSharing.topProd params.modulus (params.threshold - 1)
    (le_trans (Nat.sub_le _ 1) params.threshold_le)

end MignotteParams

/-- Mignotte share of secret `s : ℕ` given to party `i`. -/
@[expose] def mignotteShare {n : ℕ} (params : MignotteParams n) (s : ℕ) (i : Fin n) :
    ZMod (params.modulus i) :=
  (s : ZMod (params.modulus i))

private def liftSharesToNat {n : ℕ} (m : Fin n → ℕ) (T : Finset (Fin n))
    (σ : (i : T) → ZMod (m i.val)) (i : Fin n) : ℕ :=
  open scoped Classical in
  if h : i ∈ T then (σ ⟨i, h⟩).val else 0

private theorem chineseRemainderOfFinset_unique {n : ℕ} {m : Fin n → ℕ}
    (hmCop : Pairwise (Nat.Coprime on m)) (T : Finset (Fin n))
    (hmPos : ∀ i, 0 < m i) (s : ℕ) (σ : (i : T) → ZMod (m i.val))
    (hs : s < ∏ i ∈ T, m i) (hmod : ∀ i : T, s ≡ (σ i).val [MOD m i.val]) :
    (Nat.chineseRemainderOfFinset (liftSharesToNat m T σ) m T
      (fun i _ => (hmPos i).ne') (hmCop.set_pairwise _)).val = s := by
  classical
  let crt := Nat.chineseRemainderOfFinset (liftSharesToNat m T σ) m T
    (fun i _ => (hmPos i).ne') (hmCop.set_pairwise _)
  have hltCrt : crt.val < ∏ i ∈ T, m i :=
    Nat.chineseRemainderOfFinset_lt_prod (liftSharesToNat m T σ) m
      (fun i _ => (hmPos i).ne') (hmCop.set_pairwise _)
  have hmodEq : s ≡ crt.val [MOD ∏ i ∈ T, m i] := by
    obtain ⟨l, hlNodup, hlMem⟩ := T.exists_list_nodup_eq
    have hlCop : l.Pairwise (Nat.Coprime on m) :=
      hlNodup.pairwise_of_forall_ne fun _ _ _ _ hne => hmCop hne
    have hprod : (l.map m).prod = ∏ i ∈ T, m i := by
      rw [← hlMem, ← List.prod_toFinset m hlNodup]
    have hsub : ∀ i ∈ l, s ≡ crt.val [MOD m i] := by
      intro i hi
      have hiT : i ∈ T := by simpa [← hlMem] using hi
      have hs' := hmod ⟨i, hiT⟩
      have hcrt' := crt.prop i hiT
      simp only [liftSharesToNat, hiT, dite_true] at hcrt'
      exact hs'.trans hcrt'.symm
    have hlMod := (Nat.modEq_list_map_prod_iff hlCop).mpr hsub
    rw [hprod] at hlMod
    exact hlMod
  exact (hmodEq.eq_of_lt_of_lt hs hltCrt).symm

/-- Reconstruct a secret from coalition `T`'s Mignotte shares via CRT. -/
noncomputable def mignotteReconstruct {n : ℕ} (params : MignotteParams n)
    (T : Finset (Fin n)) (σ : (i : T) → ZMod (params.modulus i.val)) : ℕ :=
  (Nat.chineseRemainderOfFinset (liftSharesToNat params.modulus T σ) params.modulus T
    (fun i _ => (params.modulus_pos i).ne') (params.modulus_coprime.set_pairwise _)).val

private theorem mignotteReconstruct_eq_of_lt {n : ℕ} (params : MignotteParams n)
    (T : Finset (Fin n)) (s : ℕ) (hs : s < ∏ i ∈ T, params.modulus i) :
    mignotteReconstruct params T (fun i => mignotteShare params s i.val) = s := by
  refine chineseRemainderOfFinset_unique params.modulus_coprime T params.modulus_pos s
    (fun i => mignotteShare params s i.val) hs fun i => ?_
  simp [mignotteShare, ZMod.val_natCast, Nat.ModEq]

/-- **Mignotte CRT Reconstruction**: any authorized coalition `T` (`params.threshold ≤ T.card`)
uniquely reconstructs any secret `s < params.botProd`. -/
theorem mignotteReconstruct_mignotteShare {n : ℕ} (params : MignotteParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s : ℕ) (hs : s < params.botProd) :
    mignotteReconstruct params T (fun i => mignotteShare params s i.val) = s := by
  have hprod : params.botProd ≤ ∏ i ∈ T, params.modulus i :=
    botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone params.threshold_le hT
  exact mignotteReconstruct_eq_of_lt params T s (lt_of_lt_of_le hs hprod)

end Mignotte

section AsmuthBloom

/-- Parameters for Asmuth–Bloom `(t, n)` CRT threshold secret sharing over `ZMod secretMod`. -/
structure AsmuthBloomParams (n : ℕ) where
  /-- Threshold `t` of shares required to reconstruct the secret (`1 ≤ t ≤ n`). -/
  threshold : ℕ
  /-- Non-triviality condition `1 ≤ threshold`. -/
  one_le_threshold : 1 ≤ threshold
  /-- Availability condition `threshold ≤ n`. -/
  threshold_le : threshold ≤ n
  /-- Secret modulus `p` (`0 < p`). -/
  secretMod : ℕ
  /-- Secret modulus is positive. -/
  secretMod_pos : 0 < secretMod
  /-- Strictly increasing pairwise coprime positive party moduli `m 0 < ⋯ < m (n - 1)`. -/
  modulus : Fin n → ℕ
  /-- All party moduli are positive. -/
  modulus_pos : ∀ i, 0 < modulus i
  /-- Party moduli are strictly increasing. -/
  modulus_strictMono : StrictMono modulus
  /-- Party moduli are pairwise coprime. -/
  modulus_coprime : Pairwise (Nat.Coprime on modulus)
  /-- Secret modulus `p` is coprime to every party modulus `m i`. -/
  secretMod_coprime : ∀ i, Nat.Coprime secretMod (modulus i)
  /-- Asmuth–Bloom gap condition: `p * ∏_{top (t - 1)} m_i < ∏_{bot t} m_i`. -/
  asmuth_bloom_cond :
    secretMod * topProd modulus (threshold - 1) (le_trans (Nat.sub_le _ 1) threshold_le) <
      botProd modulus threshold threshold_le

namespace AsmuthBloomParams

instance {n : ℕ} (params : AsmuthBloomParams n) : NeZero params.secretMod :=
  ⟨params.secretMod_pos.ne'⟩

instance {n : ℕ} (params : AsmuthBloomParams n) (i : Fin n) : NeZero (params.modulus i) :=
  ⟨(params.modulus_pos i).ne'⟩

/-- Minimum product of `params.threshold` party moduli. -/
@[expose] def botProd {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  SecretSharing.botProd params.modulus params.threshold params.threshold_le

/-- Maximum product of `params.threshold - 1` party moduli. -/
@[expose] def topProd {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  SecretSharing.topProd params.modulus (params.threshold - 1)
    (le_trans (Nat.sub_le _ 1) params.threshold_le)

/-- Random multiplier range `A := ⌊botProd / secretMod⌋` ensuring `s.val + α * p < botProd` for
every secret `s : ZMod secretMod` and `α < liftBound`. -/
@[expose] def liftBound {n : ℕ} (params : AsmuthBloomParams n) : ℕ :=
  params.botProd / params.secretMod

theorem topProd_pos {n : ℕ} (params : AsmuthBloomParams n) : 0 < params.topProd :=
  SecretSharing.topProd_pos params.modulus_pos _ _

theorem topProd_le_liftBound {n : ℕ} (params : AsmuthBloomParams n) :
    params.topProd ≤ params.liftBound := by
  have hlt := params.asmuth_bloom_cond
  dsimp [liftBound, botProd, topProd]
  rw [Nat.le_div_iff_mul_le params.secretMod_pos]
  rw [mul_comm]
  exact Nat.le_of_lt hlt

theorem liftBound_pos {n : ℕ} (params : AsmuthBloomParams n) : 0 < params.liftBound :=
  lt_of_lt_of_le params.topProd_pos params.topProd_le_liftBound

instance {n : ℕ} (params : AsmuthBloomParams n) : NeZero params.liftBound :=
  ⟨params.liftBound_pos.ne'⟩

end AsmuthBloomParams

/-- Randomized integer lift `y = s.val + α.val * secretMod` used in Asmuth–Bloom sharing. -/
@[expose] def asmuthBloomLift {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) : ℕ :=
  s.val + α.val * params.secretMod

theorem asmuthBloomLift_lt_botProd {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    asmuthBloomLift params s α < params.botProd := by
  have hs : s.val < params.secretMod := ZMod.val_lt s
  have hα : α.val + 1 ≤ params.liftBound := Nat.succ_le_of_lt α.isLt
  have hmul : params.liftBound * params.secretMod ≤ params.botProd :=
    Nat.div_mul_le_self params.botProd params.secretMod
  have hstep : asmuthBloomLift params s α < (α.val + 1) * params.secretMod := by
    rw [asmuthBloomLift, Nat.add_one_mul, add_comm (α.val * params.secretMod)]
    exact Nat.add_lt_add_right hs _
  exact lt_of_lt_of_le hstep (le_trans (Nat.mul_le_mul_right _ hα) hmul)

@[simp] theorem asmuthBloomLift_cast_secretMod {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    ((asmuthBloomLift params s α : ℕ) : ZMod params.secretMod) = s := by
  simp [asmuthBloomLift]

/-- Asmuth–Bloom share held by party `i`. -/
@[expose] def asmuthBloomShare {n : ℕ} (params : AsmuthBloomParams n)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) (i : Fin n) :
    ZMod (params.modulus i) :=
  ((asmuthBloomLift params s α : ℕ) : ZMod (params.modulus i))

/-- Distribution of shares observed by coalition `U` when sharing `s : ZMod params.secretMod` with
uniform randomness `α : Fin params.liftBound`. -/
noncomputable def asmuthBloomShareDist {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (s : ZMod params.secretMod) :
    PMF ((i : U) → ZMod (params.modulus i.val)) :=
  (PMF.uniformOfFintype (Fin params.liftBound)).map
    (fun α i => asmuthBloomShare params s α i.val)

/-- Reconstruct a secret modulo `params.secretMod` from coalition `T`'s Asmuth–Bloom shares via
CRT. -/
noncomputable def asmuthBloomReconstruct {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (σ : (i : T) → ZMod (params.modulus i.val)) :
    ZMod params.secretMod :=
  ((Nat.chineseRemainderOfFinset (liftSharesToNat params.modulus T σ) params.modulus T
    (fun i _ => (params.modulus_pos i).ne')
    (params.modulus_coprime.set_pairwise _)).val : ZMod params.secretMod)

private theorem asmuthBloomReconstruct_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (y : ℕ) (hy : y < ∏ i ∈ T, params.modulus i) :
    asmuthBloomReconstruct params T (fun i => (y : ZMod (params.modulus i.val))) =
      (y : ZMod params.secretMod) := by
  have hcrt := chineseRemainderOfFinset_unique params.modulus_coprime T params.modulus_pos y
    (fun i => (y : ZMod (params.modulus i.val))) hy fun i => by
      simp [ZMod.val_natCast, Nat.ModEq]
  rw [asmuthBloomReconstruct, hcrt]

/-- **Asmuth–Bloom CRT Reconstruction**: any authorized coalition `T` (`params.threshold ≤ T.card`)
deterministically reconstructs `s`. -/
theorem asmuthBloomReconstruct_asmuthBloomShare {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s : ZMod params.secretMod) (α : Fin params.liftBound) :
    asmuthBloomReconstruct params T (fun i => asmuthBloomShare params s α i.val) = s := by
  have hprod : params.botProd ≤ ∏ i ∈ T, params.modulus i :=
    botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone params.threshold_le hT
  have hlt := lt_of_lt_of_le (asmuthBloomLift_lt_botProd params s α) hprod
  simpa [asmuthBloomShare] using
    (asmuthBloomReconstruct_of_lt params T (asmuthBloomLift params s α) hlt).trans
      (asmuthBloomLift_cast_secretMod params s α)

/-- **Additive Homomorphism** when the sum of lifted secrets stays below
`∏ i ∈ T, params.modulus i`. -/
theorem asmuthBloomReconstruct_add_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (s₁ s₂ : ZMod params.secretMod) (α₁ α₂ : Fin params.liftBound)
    (hlt : asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂ <
      ∏ i ∈ T, params.modulus i) :
    asmuthBloomReconstruct params T
        (fun i => asmuthBloomShare params s₁ α₁ i.val + asmuthBloomShare params s₂ α₂ i.val) =
      s₁ + s₂ := by
  have hcongr :
      (fun i : T => asmuthBloomShare params s₁ α₁ i.val + asmuthBloomShare params s₂ α₂ i.val) =
        fun i : T => ((asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂ : ℕ) :
          ZMod (params.modulus i.val)) := by
    ext i
    simp [asmuthBloomShare, Nat.cast_add]
  rw [hcongr, asmuthBloomReconstruct_of_lt params T _ hlt, Nat.cast_add,
    asmuthBloomLift_cast_secretMod, asmuthBloomLift_cast_secretMod]

/-- **Additive Homomorphism** over any authorized coalition `T` when the lifted sum stays below
`params.botProd`. -/
theorem asmuthBloomReconstruct_add {n : ℕ} (params : AsmuthBloomParams n)
    (T : Finset (Fin n)) (hT : params.threshold ≤ T.card)
    (s₁ s₂ : ZMod params.secretMod) (α₁ α₂ : Fin params.liftBound)
    (hlt : asmuthBloomLift params s₁ α₁ + asmuthBloomLift params s₂ α₂ < params.botProd) :
    asmuthBloomReconstruct params T
        (fun i => asmuthBloomShare params s₁ α₁ i.val + asmuthBloomShare params s₂ α₂ i.val) =
      s₁ + s₂ :=
  asmuthBloomReconstruct_add_of_lt params T s₁ s₂ α₁ α₂
    (lt_of_lt_of_le hlt (botProd_le_prod params.modulus_pos params.modulus_strictMono.monotone
      params.threshold_le hT))

/-! ### Statistical privacy bounds for Asmuth–Bloom -/

private def residueEquiv (M p : ℕ) (hcop : Nat.Coprime p M) (s : ℕ) : Equiv.Perm (ZMod M) :=
  let u := ZMod.unitOfCoprime p hcop
  { toFun := fun z => (s : ZMod M) + z * (u : ZMod M)
    invFun := fun z => (z - (s : ZMod M)) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)
    left_inv := fun z => by simp [mul_assoc]
    right_inv := fun z => by simp [mul_assoc] }

private theorem residueEquiv_natCast (M p : ℕ) (hcop : Nat.Coprime p M) (s α : ℕ) :
    residueEquiv M p hcop s (α : ZMod M) = ((s + α * p : ℕ) : ZMod M) := by
  simp [residueEquiv, ZMod.coe_unitOfCoprime]

private theorem toReal_map_natCast_apply (A M : ℕ) [NeZero A] [NeZero M] (r : ZMod M) :
    (((PMF.uniformOfFintype (Fin A)).map (fun α : Fin A => (α.val : ZMod M))) r).toReal =
      ((A / M + if r.val < A % M then 1 else 0 : ℕ) : ℝ) / (A : ℝ) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  have hcard :
      Nat.card {α : Fin A // (α.val : ZMod M) = r} =
        ((Finset.range A).filter fun k => k ≡ r.val [MOD M]).card := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun α _ => α.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hα ⊢
      refine ⟨α.isLt, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
      simpa only [ZMod.natCast_zmod_val] using hα
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k, hk.left⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ZMod.natCast_zmod_val r]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk.right
  rw [hcard, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := A) (NeZero.pos M) r.val, Nat.mod_eq_of_lt (ZMod.val_lt r)]

private theorem dist_map_perm_natCast_le_min {A M : ℕ} [NeZero A] [NeZero M]
    (e₁ e₂ : Equiv.Perm (ZMod M)) :
    let ν := (PMF.uniformOfFintype (Fin A)).map (fun α : Fin A => (α.val : ZMod M))
    dist (ν.map e₁) (ν.map e₂) ≤ ((min (A % M) (M - A % M) : ℕ) : ℝ) / (A : ℝ) := by
  classical
  intro ν
  let T (e : Equiv.Perm (ZMod M)) : Finset (ZMod M) :=
    Finset.univ.filter fun z => (e.symm z).val < A % M
  have hcard (e : Equiv.Perm (ZMod M)) : (T e).card = A % M := by
    have hsub : (T e).card = (Finset.univ.filter fun r : ZMod M => r.val < A % M).card :=
      Finset.card_equiv e.symm fun z => by simp [T]
    rw [hsub, ← Finset.card_range (A % M)]
    refine Finset.card_bij (fun r _ => r.val) ?_ (fun _ _ _ _ h => ZMod.val_injective M h) ?_
    · intro r hr
      simpa using hr
    · intro k hk
      rw [Finset.mem_range] at hk
      have hkM : k < M := lt_trans hk (Nat.mod_lt A (NeZero.pos M))
      refine ⟨(k : ZMod M), ?_, ZMod.val_natCast_of_lt hkM⟩
      simpa [ZMod.val_natCast_of_lt hkM] using hk
  have hval (e : Equiv.Perm (ZMod M)) (z : ZMod M) :
      ((ν.map e) z).toReal = ((A / M : ℕ) : ℝ) / (A : ℝ) +
        (if z ∈ T e then (1 : ℝ) else 0) / (A : ℝ) := by
    rw [Cslib.Probability.PMF.map_equiv_apply, toReal_map_natCast_apply]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, add_div]
    congr 2
    split_ifs <;> norm_num
  have hfilter :
      Finset.univ.filter (fun z => ((ν.map e₂) z).toReal < ((ν.map e₁) z).toReal) =
        T e₁ \ T e₂ := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast NeZero.pos A
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hval]
    by_cases hz₁ : z ∈ T e₁ <;> by_cases hz₂ : z ∈ T e₂ <;> simp [hz₁, hz₂, hApos]
  rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt, hfilter]
  have hsum :
      ∑ z ∈ T e₁ \ T e₂, (((ν.map e₁) z).toReal - ((ν.map e₂) z).toReal) =
        ((T e₁ \ T e₂).card : ℝ) / (A : ℝ) := by
    trans ∑ _z ∈ T e₁ \ T e₂, (1 : ℝ) / (A : ℝ)
    · refine Finset.sum_congr rfl fun z hz => ?_
      rcases Finset.mem_sdiff.mp hz with ⟨hz₁, hz₂⟩
      rw [hval, hval]
      simp [hz₁, hz₂]
    · simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum]
  have hle1 : (T e₁ \ T e₂).card ≤ A % M :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard e₁)
  have hle2 : (T e₁ \ T e₂).card ≤ M - A % M := by
    have hsub : T e₁ \ T e₂ ⊆ (T e₂)ᶜ := fun z hz =>
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).right
    calc (T e₁ \ T e₂).card ≤ (T e₂)ᶜ.card := Finset.card_le_card hsub
      _ = M - A % M := by rw [Finset.card_compl, ZMod.card, hcard e₂]
  gcongr
  exact le_min hle1 hle2

/-- **Statistical Privacy Bound (Exact Remainder Form)** for Asmuth–Bloom secret sharing: for any
coalition `U`, letting `M_U = ∏ i ∈ U, params.modulus i` and `A = params.liftBound`, the
statistical distance between the share distributions of any two secrets `s₁, s₂` is at most
`min (A % M_U) (M_U - A % M_U) / A`. -/
theorem asmuthBloom_dist_le_min {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (s₁ s₂ : ZMod params.secretMod) :
    let M_U := ∏ i ∈ U, params.modulus i
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((min (params.liftBound % M_U) (M_U - params.liftBound % M_U) : ℕ) : ℝ) /
        (params.liftBound : ℝ) := by
  intro M_U
  have hMpos : 0 < M_U := Finset.prod_pos fun i _ => params.modulus_pos i
  have : NeZero M_U := ⟨hMpos.ne'⟩
  have hcop : Nat.Coprime params.secretMod M_U :=
    Nat.coprime_prod_right_iff.mpr fun i _ => params.secretMod_coprime i
  let post : ZMod M_U → ((i : U) → ZMod (params.modulus i.val)) :=
    fun z i => ZMod.cast z
  let ν := (PMF.uniformOfFintype (Fin params.liftBound)).map
    (fun α : Fin params.liftBound => (α.val : ZMod M_U))
  have hfactor (s : ZMod params.secretMod) :
      asmuthBloomShareDist params U s =
        (ν.map (residueEquiv M_U params.secretMod hcop s.val)).map post := by
    rw [asmuthBloomShareDist, PMF.map_comp, PMF.map_comp]
    congr 1
    funext α
    ext i
    simp only [Function.comp_apply, post, residueEquiv_natCast, asmuthBloomShare, asmuthBloomLift]
    exact (ZMod.cast_natCast (Finset.dvd_prod_of_mem _ i.property) _).symm
  rw [hfactor s₁, hfactor s₂]
  exact (Cslib.Probability.PMF.dist_map_le _ _ post).trans
    (dist_map_perm_natCast_le_min
      (residueEquiv M_U params.secretMod hcop s₁.val)
      (residueEquiv M_U params.secretMod hcop s₂.val))

/-- When `M_U` divides `params.liftBound`, coalition `U`'s share distribution is completely
independent of the secret. -/
theorem asmuthBloomShareDist_eq_of_dvd {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (hdvd : (∏ i ∈ U, params.modulus i) ∣ params.liftBound)
    (s₁ s₂ : ZMod params.secretMod) :
    asmuthBloomShareDist params U s₁ = asmuthBloomShareDist params U s₂ := by
  have hmod : params.liftBound % (∏ i ∈ U, params.modulus i) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hle := asmuthBloom_dist_le_min params U s₁ s₂
  dsimp only at hle
  rw [hmod] at hle
  simp only [Nat.zero_min, Nat.cast_zero, zero_div] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- **Unauthorized-Coalition Statistical Privacy**: for any unauthorized coalition `U` with
`U.card < params.threshold`, the statistical distance on `U` is at most
`(params.topProd / 2) / params.liftBound`. -/
theorem asmuthBloom_dist_le_topProd_div_two_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (hU : U.card < params.threshold)
    (s₁ s₂ : ZMod params.secretMod) :
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((params.topProd / 2 : ℕ) : ℝ) / (params.liftBound : ℝ) := by
  let M_U := ∏ i ∈ U, params.modulus i
  have hU' : U.card ≤ params.threshold - 1 := Nat.le_pred_of_lt hU
  have hMU_le_top : M_U ≤ params.topProd :=
    prod_le_topProd params.modulus_pos params.modulus_strictMono.monotone _ hU'
  have hmin_le :
      min (params.liftBound % M_U) (M_U - params.liftBound % M_U) ≤ M_U / 2 := by
    omega
  have hmin_top :
      min (params.liftBound % M_U) (M_U - params.liftBound % M_U) ≤ params.topProd / 2 :=
    le_trans hmin_le (Nat.div_le_div_right hMU_le_top)
  refine (asmuthBloom_dist_le_min params U s₁ s₂).trans ?_
  gcongr

end AsmuthBloom

end Cslib.Crypto.Protocols.SecretSharing
