/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Mignotte and Asmuth–Bloom CRT Threshold Secret Sharing

This module formalizes Chinese Remainder Theorem (CRT) `(t, n)` threshold secret sharing over `ℕ`
and `ZMod`:

1. **Ordered Coprime Moduli Bounds:**
   - Given strictly increasing positive moduli `m : Fin n → ℕ`, `botProd m k hk` (product of the
     `k` smallest moduli) lower-bounds `∏ i ∈ T, m i` for every coalition `T` with `k ≤ T.card`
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
     is at most `min (A % M_U) (M_U - A % M_U) / A` (`asmuthBloom_dist_le_min`), implying
     `≤ (A % M_U) / A`, `≤ (M_U / 2) / A`, `≤ 1 / A` when `A % M_U ≤ 1`, `= 0` when `M_U ∣ A`, and
     `≤ 1 / 2` for every unauthorized coalition `U.card < threshold`
     (`asmuthBloom_dist_le_half_of_lt`).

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
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_mod`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_half_of_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_dist_le_inv_of_mod_le_one`,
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

theorem botProd_pos {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) (k : ℕ) (hk : k ≤ n) :
    0 < botProd m k hk :=
  Finset.prod_pos fun _ _ => hm _

theorem topProd_pos {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) (k : ℕ) (hk : k ≤ n) :
    0 < topProd m k hk :=
  Finset.prod_pos fun _ _ => hm _

private theorem prod_orderEmb {n : ℕ} (m : Fin n → ℕ) (S : Finset (Fin n)) :
    ∏ i ∈ S, m i = ∏ j : Fin S.card, m (S.orderEmbOfFin rfl j) := by
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have himg : Finset.univ.image e = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl j
    · intro hx
      have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact hmem
  rw [← Finset.prod_image (f := m) (s := Finset.univ) (fun a _ b _ h => e.injective h)]
  exact congrArg (Finset.prod · m) himg.symm

/-- For strictly increasing positive moduli `m`, `botProd m k hk` is at most the product of `m`
over any subset `T` of size at least `k`. -/
theorem botProd_le_prod {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : StrictMono m)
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
    refine hmMono.monotone ?_
    change j.val ≤ (e (inc j)).val
    have hcomp := strictMono_fin_le (fun t : Fin T.card => e t) e.strictMono (inc j)
    simpa [inc] using hcomp
  let g : Fin T.card → ℕ := fun t => m (e t)
  have hle2 : ∏ j : Fin k, g (inc j) ≤ ∏ t : Fin T.card, g t := by
    rw [← Finset.prod_image (f := g) (fun a _ b _ h => hinc h)]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun t _ _ => Nat.succ_le_of_lt (hmPos _)
  exact le_trans hle1 hle2

/-- For strictly increasing positive moduli `m`, the product of `m` over any subset `U` of size at
most `k` is at most `topProd m k hk`. -/
theorem prod_le_topProd {n : ℕ} {m : Fin n → ℕ} (hmPos : ∀ i, 0 < m i) (hmMono : StrictMono m)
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
    refine hmMono.monotone ?_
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

/-- For any coalition `T` whose modulus product exceeds `s`, `mignotteReconstruct` recovers `s`. -/
theorem mignotteReconstruct_eq_of_lt {n : ℕ} (params : MignotteParams n)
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
    botProd_le_prod params.modulus_pos params.modulus_strictMono params.threshold_le hT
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

/-- Reconstructing any residue representation of an integer `y < ∏ i ∈ T, params.modulus i` returns
`(y : ZMod params.secretMod)`. -/
theorem asmuthBloomReconstruct_of_lt {n : ℕ} (params : AsmuthBloomParams n)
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
    botProd_le_prod params.modulus_pos params.modulus_strictMono params.threshold_le hT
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
    (lt_of_lt_of_le hlt
      (botProd_le_prod params.modulus_pos params.modulus_strictMono params.threshold_le hT))

/-! ### Statistical privacy bounds for Asmuth–Bloom -/

private def residueMap (M p s : ℕ) (α : ℕ) : ZMod M :=
  ((s + α * p : ℕ) : ZMod M)

private theorem residueMap_bijective {M p : ℕ} [NeZero M] (hcop : Nat.Coprime p M) (s : ℕ) :
    Function.Bijective (fun j : Fin M => residueMap M p s j.val) := by
  cases M with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ M =>
    let u := ZMod.unitOfCoprime p hcop
    let mulU : Equiv.Perm (ZMod (M + 1)) :=
      { toFun := fun x => x * (u : ZMod (M + 1))
        invFun := fun x => x * ((u⁻¹ : (ZMod (M + 1))ˣ) : ZMod (M + 1))
        left_inv := fun x => by simp [mul_assoc]
        right_inv := fun x => by simp [mul_assoc] }
    have hdecomp :
        (fun j : Fin (M + 1) => residueMap (M + 1) p s j.val) =
          (Equiv.addLeft (s : ZMod (M + 1))) ∘ mulU ∘ ZMod.finEquiv (M + 1) := by
      ext j
      simp only [Function.comp_apply, Equiv.coe_addLeft, Equiv.coe_fn_mk, residueMap, mulU, u,
        ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_mul]
      exact congrArg (fun x : ZMod (M + 1) => (s : ZMod (M + 1)) + x * (p : ZMod (M + 1)))
        (ZMod.natCast_zmod_val (ZMod.finEquiv (M + 1) j))
    rw [hdecomp]
    exact (Equiv.addLeft _).bijective.comp
      (mulU.bijective.comp (ZMod.finEquiv (M + 1)).bijective)

private theorem residueMap_add_mul {M p s k j : ℕ} :
    residueMap M p s (k * M + j) = residueMap M p s j := by
  simp only [residueMap, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  ring

private theorem residueMap_tail_inj {A M p : ℕ} [NeZero M] (hcop : Nat.Coprime p M) (s : ℕ) :
    Function.Injective (fun t : Fin (A % M) => residueMap M p s ((A / M) * M + t.val)) := by
  intro t₁ t₂ h
  have h' : residueMap M p s t₁.val = residueMap M p s t₂.val := by
    simpa [residueMap_add_mul] using h
  have hr : A % M < M := Nat.mod_lt A (NeZero.pos M)
  have hfin := (residueMap_bijective hcop s).injective
    (a₁ := ⟨t₁.val, lt_trans t₁.isLt hr⟩) (a₂ := ⟨t₂.val, lt_trans t₂.isLt hr⟩) h'
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

private theorem filter_card_residueMap_eq {A M p : ℕ} [NeZero M]
    (hcop : Nat.Coprime p M) (s : ℕ) (z : ZMod M) :
    let q := A / M
    let r := A % M
    let tailSet : Finset (ZMod M) :=
      Finset.univ.image (fun t : Fin r => residueMap M p s (q * M + t.val))
    #{α : Fin A | residueMap M p s α.val = z} = q + (if z ∈ tailSet then 1 else 0) := by
  classical
  intro q r tailSet
  have hA : q * M + r = A := Nat.div_add_mod' A M
  let e : Fin (q * M) ⊕ Fin r ≃ Fin A :=
    finSumFinEquiv.trans (finCongr hA)
  have hcard :
      #{α : Fin A | residueMap M p s α.val = z} =
        #{p0 : Fin (q * M) ⊕ Fin r | residueMap M p s (e p0).val = z} :=
    (Finset.card_equiv e fun p0 => by simp).symm
  rw [hcard, Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  have hleft :
      #{x : Fin (q * M) | residueMap M p s (e (Sum.inl x)).val = z} = q := by
    have hval : ∀ x : Fin (q * M), (e (Sum.inl x)).val = x.val := fun x => by
      simp [e]
    simp_rw [hval]
    have hprod :
        #{x : Fin (q * M) | residueMap M p s x.val = z} =
          #{kj : Fin q × Fin M | residueMap M p s (finProdFinEquiv kj).val = z} :=
      (Finset.card_equiv finProdFinEquiv fun kj => by simp).symm
    rw [hprod]
    have heq :
        (Finset.univ.filter fun kj : Fin q × Fin M =>
          residueMap M p s (finProdFinEquiv kj).val = z) =
          Finset.univ.image (fun k : Fin q =>
            (k, (Equiv.ofBijective _ (residueMap_bijective hcop s)).symm z)) := by
      ext ⟨k, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      have hres :
          residueMap M p s (finProdFinEquiv (k, j)).val = residueMap M p s j.val := by
        change residueMap M p s (j.val + M * k.val) = residueMap M p s j.val
        rw [add_comm, mul_comm M k.val]
        exact residueMap_add_mul
      rw [hres]
      constructor
      · intro h
        refine ⟨k, rfl, ?_⟩
        apply (Equiv.ofBijective _ (residueMap_bijective hcop s)).injective
        simpa using h.symm
      · rintro ⟨k', rfl, rfl⟩
        exact (Equiv.ofBijective _ (residueMap_bijective hcop s)).apply_symm_apply z
    rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).left), Finset.card_univ,
      Fintype.card_fin]
  have hright :
      #{t : Fin r | residueMap M p s (e (Sum.inr t)).val = z} =
        if z ∈ tailSet then 1 else 0 := by
    have hval : ∀ t : Fin r, (e (Sum.inr t)).val = q * M + t.val := fun t => by
      simp [e]
    simp_rw [hval]
    have hinj : Function.Injective (fun t : Fin r => residueMap M p s (q * M + t.val)) :=
      residueMap_tail_inj hcop s
    by_cases hz : z ∈ tailSet
    · simp only [hz, ite_true]
      rcases Finset.mem_image.mp hz with ⟨t₀, _, ht₀⟩
      rw [Finset.card_eq_one]
      refine ⟨t₀, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact hinj (h.trans ht₀.symm)
      · rintro rfl
        exact ht₀
    · simp only [hz, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ h
      exact hz (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, h⟩)
  rw [hleft, hright]

private theorem dist_residueDist_le_min {A M p : ℕ} [NeZero A] [NeZero M]
    (hcop : Nat.Coprime p M) (s₁ s₂ : ℕ) :
    dist ((PMF.uniformOfFintype (Fin A)).map (fun α : Fin A => residueMap M p s₁ α.val))
        ((PMF.uniformOfFintype (Fin A)).map (fun α : Fin A => residueMap M p s₂ α.val)) ≤
      ((min (A % M) (M - A % M) : ℕ) : ℝ) / (A : ℝ) := by
  classical
  let q := A / M
  let r := A % M
  let T₁ : Finset (ZMod M) :=
    Finset.univ.image (fun t : Fin r => residueMap M p s₁ (q * M + t.val))
  let T₂ : Finset (ZMod M) :=
    Finset.univ.image (fun t : Fin r => residueMap M p s₂ (q * M + t.val))
  have hinj (s : ℕ) :
      Function.Injective (fun t : Fin r => residueMap M p s (q * M + t.val)) :=
    residueMap_tail_inj hcop s
  have hcard₁ : T₁.card = r := by
    dsimp [T₁]
    rw [Finset.card_image_of_injective _ (hinj s₁), Finset.card_univ, Fintype.card_fin]
  have hcard₂ : T₂.card = r := by
    dsimp [T₂]
    rw [Finset.card_image_of_injective _ (hinj s₂), Finset.card_univ, Fintype.card_fin]
  have hp_toReal (s : ℕ) (T : Finset (ZMod M))
      (hT : T = Finset.univ.image (fun t : Fin r => residueMap M p s (q * M + t.val)))
      (z : ZMod M) :
      (((PMF.uniformOfFintype (Fin A)).map
          (fun α : Fin A => residueMap M p s α.val) z).toReal) =
        ((q : ℝ) + (if z ∈ T then (1 : ℝ) else 0)) / (A : ℝ) := by
    rw [Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply, dens_eq_card_div_card]
    have hcnt := filter_card_residueMap_eq (A := A) (M := M) (p := p) hcop s z
    dsimp only at hcnt
    rw [← hT] at hcnt
    have hcnt' :
        #{α : Fin A | residueMap M p s α.val = z} = q + (if z ∈ T then 1 else 0) := by
      simpa [Finset.mem_univ, true_and] using hcnt
    simp only [Fintype.card_fin]
    rw [hcnt']
    push_cast
    split_ifs <;> ring
  have hdiff (z : ZMod M) :
      |(((PMF.uniformOfFintype (Fin A)).map
          (fun α : Fin A => residueMap M p s₁ α.val) z).toReal) -
        (((PMF.uniformOfFintype (Fin A)).map
          (fun α : Fin A => residueMap M p s₂ α.val) z).toReal)| =
        (if z ∈ symmDiff T₁ T₂ then (1 : ℝ) else 0) / (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast NeZero.pos A
    rw [hp_toReal s₁ T₁ rfl z, hp_toReal s₂ T₂ rfl z]
    by_cases hz₁ : z ∈ T₁ <;> by_cases hz₂ : z ∈ T₂
    · simp [Finset.mem_symmDiff, hz₁, hz₂]
    · have hmem : z ∈ symmDiff T₁ T₂ := Finset.mem_symmDiff.mpr (Or.inl ⟨hz₁, hz₂⟩)
      simp only [hmem, hz₁, hz₂, ite_true, ite_false, add_zero]
      rw [← sub_div, add_sub_cancel_left, abs_div, abs_one, abs_of_pos hApos]
    · have hmem : z ∈ symmDiff T₁ T₂ := Finset.mem_symmDiff.mpr (Or.inr ⟨hz₂, hz₁⟩)
      simp only [hmem, hz₁, hz₂, ite_true, ite_false, add_zero]
      rw [← sub_div, sub_add_cancel_left, neg_div, abs_neg, abs_div, abs_one, abs_of_pos hApos]
    · simp [Finset.mem_symmDiff, hz₁, hz₂]
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [hdiff]
  rw [← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one, div_div]
  have hsymm_le₁ : (symmDiff T₁ T₂).card ≤ 2 * r := by
    have hsub : symmDiff T₁ T₂ = (T₁ \ T₂) ∪ (T₂ \ T₁) := rfl
    rw [hsub]
    calc ((T₁ \ T₂) ∪ (T₂ \ T₁)).card
        ≤ (T₁ \ T₂).card + (T₂ \ T₁).card := Finset.card_union_le _ _
      _ ≤ T₁.card + T₂.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * r := by rw [hcard₁, hcard₂]; omega
  have hsymm_eq : symmDiff T₁ T₂ = symmDiff T₁ᶜ T₂ᶜ := by
    ext z
    simp only [Finset.mem_symmDiff, Finset.mem_compl]
    tauto
  have hsymm_le₂ : (symmDiff T₁ T₂).card ≤ 2 * (M - r) := by
    rw [hsymm_eq]
    have hsub : symmDiff T₁ᶜ T₂ᶜ = (T₁ᶜ \ T₂ᶜ) ∪ (T₂ᶜ \ T₁ᶜ) := rfl
    rw [hsub]
    have hc1 : T₁ᶜ.card = M - r := by
      rw [Finset.card_compl, ZMod.card, hcard₁]
    have hc2 : T₂ᶜ.card = M - r := by
      rw [Finset.card_compl, ZMod.card, hcard₂]
    calc ((T₁ᶜ \ T₂ᶜ) ∪ (T₂ᶜ \ T₁ᶜ)).card
        ≤ (T₁ᶜ \ T₂ᶜ).card + (T₂ᶜ \ T₁ᶜ).card := Finset.card_union_le _ _
      _ ≤ T₁ᶜ.card + T₂ᶜ.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * (M - r) := by rw [hc1, hc2]; omega
  have hsymm_min : ((symmDiff T₁ T₂).card : ℝ) ≤ 2 * ((min r (M - r) : ℕ) : ℝ) := by
    have hnat : (symmDiff T₁ T₂).card ≤ 2 * min r (M - r) := by
      have hm := le_min hsymm_le₁ hsymm_le₂
      omega
    exact_mod_cast hnat
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast NeZero.pos A
  rw [div_le_div_iff₀ (by positivity) hApos]
  nlinarith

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
  have hfactor (s : ZMod params.secretMod) :
      asmuthBloomShareDist params U s =
        ((PMF.uniformOfFintype (Fin params.liftBound)).map
          (fun α : Fin params.liftBound => residueMap M_U params.secretMod s.val α.val)).map
          post := by
    rw [asmuthBloomShareDist, PMF.map_comp]
    congr 1
    funext α
    ext i
    simp only [Function.comp_apply, post, residueMap, asmuthBloomShare, asmuthBloomLift]
    exact (ZMod.cast_natCast (Finset.dvd_prod_of_mem _ i.property) _).symm
  rw [hfactor s₁, hfactor s₂]
  exact (Cslib.Probability.PMF.dist_map_le _ _ post).trans
    (dist_residueDist_le_min hcop s₁.val s₂.val)

/-- Statistical distance bound in terms of `params.liftBound % M_U`. -/
theorem asmuthBloom_dist_le_mod {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (s₁ s₂ : ZMod params.secretMod) :
    let M_U := ∏ i ∈ U, params.modulus i
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((params.liftBound % M_U : ℕ) : ℝ) / (params.liftBound : ℝ) := by
  intro M_U
  refine (asmuthBloom_dist_le_min params U s₁ s₂).trans ?_
  gcongr
  exact min_le_left _ _

/-- When `M_U` divides `params.liftBound`, coalition `U`'s share distribution is completely
independent of the secret. -/
theorem asmuthBloomShareDist_eq_of_dvd {n : ℕ} (params : AsmuthBloomParams n) (U : Finset (Fin n))
    (hdvd : (∏ i ∈ U, params.modulus i) ∣ params.liftBound)
    (s₁ s₂ : ZMod params.secretMod) :
    asmuthBloomShareDist params U s₁ = asmuthBloomShareDist params U s₂ := by
  have hmod : params.liftBound % (∏ i ∈ U, params.modulus i) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hle := asmuthBloom_dist_le_mod params U s₁ s₂
  dsimp only at hle
  rw [hmod] at hle
  simp only [Nat.cast_zero, zero_div] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- When `(params.liftBound % M_U) ≤ 1`, the statistical distance between any two secrets on `U` is
at most `1 / params.liftBound`. -/
theorem asmuthBloom_dist_le_inv_of_mod_le_one {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n))
    (hmod : params.liftBound % (∏ i ∈ U, params.modulus i) ≤ 1)
    (s₁ s₂ : ZMod params.secretMod) :
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      1 / (params.liftBound : ℝ) := by
  refine (asmuthBloom_dist_le_mod params U s₁ s₂).trans ?_
  gcongr
  exact_mod_cast hmod

/-- **Unauthorized-Coalition Statistical Privacy**: for any unauthorized coalition `U` with
`U.card < params.threshold`, the statistical distance on `U` is at most
`(params.topProd / 2) / params.liftBound` and in particular at most `1 / 2`. -/
theorem asmuthBloom_dist_le_half_of_lt {n : ℕ} (params : AsmuthBloomParams n)
    (U : Finset (Fin n)) (hU : U.card < params.threshold)
    (s₁ s₂ : ZMod params.secretMod) :
    dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
      ((params.topProd / 2 : ℕ) : ℝ) / (params.liftBound : ℝ) ∧
      dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤ 1 / 2 := by
  let M_U := ∏ i ∈ U, params.modulus i
  have hU' : U.card ≤ params.threshold - 1 := Nat.le_pred_of_lt hU
  have hMU_le_top : M_U ≤ params.topProd :=
    prod_le_topProd params.modulus_pos params.modulus_strictMono _ hU'
  have hmin_le :
      min (params.liftBound % M_U) (M_U - params.liftBound % M_U) ≤ M_U / 2 := by
    have hlt := params.liftBound % M_U
    omega
  have hmin_top :
      min (params.liftBound % M_U) (M_U - params.liftBound % M_U) ≤ params.topProd / 2 :=
    le_trans hmin_le (Nat.div_le_div_right hMU_le_top)
  have hd₁ :
      dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤
        ((params.topProd / 2 : ℕ) : ℝ) / (params.liftBound : ℝ) := by
    refine (asmuthBloom_dist_le_min params U s₁ s₂).trans ?_
    gcongr
  have htop_le_A : params.topProd ≤ params.liftBound := params.topProd_le_liftBound
  have hApos : (0 : ℝ) < (params.liftBound : ℝ) := by
    exact_mod_cast params.liftBound_pos
  have h2top : 2 * (params.topProd / 2) ≤ params.liftBound := by
    omega
  have hd₂ :
      dist (asmuthBloomShareDist params U s₁) (asmuthBloomShareDist params U s₂) ≤ 1 / 2 := by
    refine hd₁.trans ?_
    rw [div_le_div_iff₀ hApos (by positivity)]
    exact_mod_cast (by omega : (params.topProd / 2) * 2 ≤ 1 * params.liftBound)
  exact ⟨hd₁, hd₂⟩

end AsmuthBloom

end Cslib.Crypto.Protocols.SecretSharing
