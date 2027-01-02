/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Internal Nonce-Slice Patching and Memoized-Table Helpers for Salted EdDSA

Local helper module (not re-exported by the `SaltedEdDSA` umbrella) providing slice patching on
the `H_nonce` branch of `EddsaDomain` and the lazy-to-eager memoized table oracle equivalence.
Kept self-contained so `SaltedEdDSA` does not depend on `SaltedFDH.Defs` or `SaltedFDH.Planting`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-- Patch the `H_nonce(a, skSeed, -)` slice of `H` with `f : M -> F`, leaving all other
coordinates untouched. -/
@[expose] public def patchNonceSlice {Salt Seed G M F : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (skSeed : Seed) (H : EddsaDomain Salt Seed G M → F) (f : M → F) :
    EddsaDomain Salt Seed G M → F
  | .inl (a', seed', m) => if a' = a ∧ seed' = skSeed then f m else H (.inl (a', seed', m))
  | .inr x => H (.inr x)

/-- Seeds `seed : Seed` for which `O.fixed` constrains at least one `H_nonce(a, seed, m)` entry. -/
public noncomputable def fixedNonceSeeds {Salt Seed G M F : Type} {P : ℕ} [Fintype Seed]
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) (a : Salt) : Finset Seed :=
  open scoped Classical in
  Finset.univ.filter fun seed => ∃ m : M, Sum.inl (a, seed, m) ∈ O.fixed

/-- Summing `(fixedNonceSeeds O a).card` over all salts gives at most the number of fixed
`H_nonce` coordinates in `O.fixed`. -/
public theorem card_fixedNonceSeeds_sum_le {Salt Seed G M F : Type} {P : ℕ}
    [Fintype Salt] [Fintype Seed]
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) :
    ∑ a : Salt, (fixedNonceSeeds O a).card ≤ (O.fixed.filter fun d => d.isLeft = true).card := by
  classical
  let bad := Finset.univ.filter fun p : Salt × Seed => ∃ m : M, Sum.inl (p.1, p.2, m) ∈ O.fixed
  have hsum : ∑ a : Salt, (fixedNonceSeeds O a).card = bad.card := by
    have h1 : bad.card = ∑ a : Salt, (Finset.univ.filter fun s : Seed => (a, s) ∈ bad).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simpa [Finset.mem_sigma] using hp
      · intro ⟨a₁, s₁⟩ _ ⟨a₂, s₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        exact Prod.ext h.1 (eq_of_heq h.2)
      · intro ⟨a, s⟩ h
        exact ⟨(a, s), by simpa [Finset.mem_sigma] using h, rfl⟩
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ext s
    simp [fixedNonceSeeds, bad]
  rw [hsum]
  let pick : bad → O.fixed.filter (fun d => d.isLeft = true) := fun ⟨p, hp⟩ =>
    let hm := (Finset.mem_filter.mp hp).2
    ⟨Sum.inl (p.1, p.2, Classical.choose hm),
      Finset.mem_filter.mpr ⟨Classical.choose_spec hm, rfl⟩⟩
  have hinj : Function.Injective pick := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    have hv := congrArg Subtype.val h
    simp only [pick, Sum.inl.injEq, Prod.mk.injEq] at hv
    exact Subtype.ext (Prod.ext hv.1 hv.2.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hinj

private theorem sum_compl_pi_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (p : D → PMF R) (S : Finset D) (H₀ : D → R) :
    ∑ H : D → R, (if ∀ d ∈ Sᶜ, H d = H₀ d then Probability.PMF.pi p H else 0) =
      ∏ d ∈ Sᶜ, p d (H₀ d) := by
  let w (d : D) (r : R) : ℝ≥0∞ := if d ∈ Sᶜ then (if r = H₀ d then p d r else 0) else p d r
  have hterm (H : D → R) :
      (if ∀ d ∈ Sᶜ, H d = H₀ d then Probability.PMF.pi p H else 0) = ∏ d, w d (H d) := by
    by_cases hH : ∀ d ∈ Sᶜ, H d = H₀ d
    · rw [ite_eq_left hH, Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun d _ => ?_
      by_cases hd : d ∈ Sᶜ
      · dsimp only [w]
        rw [ite_eq_left hd, ite_eq_left (hH d hd)]
      · dsimp only [w]
        rw [ite_eq_right hd]
    · push Not at hH
      obtain ⟨d, hd, hne⟩ := hH
      rw [ite_eq_right (fun h => hne (h d hd))]
      refine (Finset.prod_eq_zero (Finset.mem_univ d) ?_).symm
      dsimp only [w]
      rw [ite_eq_left hd, ite_eq_right hne]
  calc ∑ H : D → R, (if ∀ d ∈ Sᶜ, H d = H₀ d then Probability.PMF.pi p H else 0)
      = ∏ d, ∑ r : R, w d r :=
        (Finset.sum_congr rfl fun H _ => hterm H).trans (Fintype.prod_sum w).symm
    _ = (∏ d ∈ Sᶜ, ∑ r : R, w d r) * ∏ d ∈ Sᶜᶜ, ∑ r : R, w d r :=
        (Finset.prod_mul_prod_compl Sᶜ _).symm
    _ = (∏ d ∈ Sᶜ, p d (H₀ d)) * 1 := by
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun d hd => ?_)
          (Finset.prod_eq_one fun d hd => ?_)
        · simp only [w, hd, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · have hts := (p d).tsum_coe
          rw [tsum_fintype] at hts
          exact (Finset.sum_congr rfl fun r _ => by
            dsimp only [w]
            rw [ite_eq_right (Finset.mem_compl.mp hd)]).trans hts
    _ = ∏ d ∈ Sᶜ, p d (H₀ d) := mul_one _

/-- When `skSeed` is not in `fixedNonceSeeds O a`, resampling the `(a, skSeed)`-nonce slice
uniformly via `patchNonceSlice` preserves `O.toPMF`. -/
public theorem toPMF_eq_bind_patchNonceSlice {Salt Seed G M F : Type} {P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype F] [Nonempty F]
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (a : Salt) (skSeed : Seed) (hfree : skSeed ∉ fixedNonceSeeds O a) :
    O.toPMF = O.toPMF.bind fun H =>
      (uniformOracle M F).map fun f => patchNonceSlice a skSeed H f := by
  classical
  let emb : M ↪ EddsaDomain Salt Seed G M :=
    ⟨fun m => .inl (a, skSeed, m), fun _ _ h => by simpa using h⟩
  let S : Finset (EddsaDomain Salt Seed G M) := Finset.univ.map emb
  let p : EddsaDomain Salt Seed G M → PMF F := fun d =>
    if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype F
  have hS_free : ∀ d ∈ S, d ∉ O.fixed := fun d hd hm => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hd
    exact hfree (by
      simp only [fixedNonceSeeds, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, hm⟩)
  have hmem_S : ∀ d, d ∈ S ↔ match d with
      | .inl (a', s', _) => a' = a ∧ s' = skSeed | .inr _ => False
    | .inr _ => by simp [S, emb]
    | .inl ⟨a', s', m⟩ => ⟨fun h => by
        obtain ⟨_, -, h'⟩ := Finset.mem_map.mp h
        injection h' with hp
        exact ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj (Prod.mk.inj hp).2).1.symm⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ Finset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩
  have hpatch_iff (H H₀ : EddsaDomain Salt Seed G M → F) (f : M → F) :
      H₀ = patchNonceSlice a skSeed H f ↔
        (∀ d ∈ Sᶜ, H d = H₀ d) ∧ f = fun m => H₀ (.inl (a, skSeed, m)) := by
    refine ⟨fun heq => ⟨fun d hd => ?_, funext fun m => by
        simpa [patchNonceSlice] using (congrFun heq (.inl (a, skSeed, m))).symm⟩,
      fun ⟨hH, hf⟩ => funext fun d => ?_⟩
    · cases d with
      | inr x => simpa [patchNonceSlice] using (congrFun heq (.inr x)).symm
      | inl t =>
        have hm : ¬ (t.1 = a ∧ t.2.1 = skSeed) := by simpa [hmem_S] using hd
        simpa [patchNonceSlice, hm] using (congrFun heq (.inl t)).symm
    · cases d with
      | inr x => simpa [patchNonceSlice] using (hH (.inr x) (by simp [hmem_S])).symm
      | inl t =>
        rcases t with ⟨a', s', m⟩
        by_cases hm : a' = a ∧ s' = skSeed
        · simp [patchNonceSlice, hf, hm.1, hm.2]
        · simpa [patchNonceSlice, hm] using (hH (.inl (a', s', m)) (by simp [hmem_S, hm])).symm
  ext H₀
  rw [PMF.bind_apply, tsum_fintype, show O.toPMF H₀ =
      (∏ d ∈ Sᶜ, p d (H₀ d)) * (Fintype.card F : ℝ≥0∞)⁻¹ ^ Fintype.card M by
    rw [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply, ← Finset.prod_mul_prod_compl S,
      show ∏ d ∈ S, p d (H₀ d) = ∏ _d ∈ S, (Fintype.card F : ℝ≥0∞)⁻¹ from
        Finset.prod_congr rfl fun d hd => by simp [p, hS_free d hd, PMF.uniformOfFintype_apply],
      Finset.prod_const, show S.card = Fintype.card M by simp [S], mul_comm],
    ← sum_compl_pi_eq p S H₀, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [PMF.map_apply, tsum_fintype]
  by_cases hH : ∀ d ∈ Sᶜ, H d = H₀ d
  · rw [ite_eq_left hH, Finset.sum_eq_single (fun m => H₀ (.inl (a, skSeed, m)))]
    · rw [ite_eq_left ((hpatch_iff H H₀ _).mpr ⟨hH, rfl⟩), BitFixingOracle.toPMF_eq_pi,
        Probability.PMF.pi_apply, uniformOracle, PMF.uniformOfFintype_apply,
        Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
    · exact fun f _ hf => ite_eq_right fun heq => hf ((hpatch_iff H H₀ f).mp heq).2
    · simp
  · rw [ite_eq_right hH, zero_mul]
    exact (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ =>
      ite_eq_right fun heq => hH ((hpatch_iff H H₀ f).mp heq).1)).symm

/-- Domain `Finset M` of an association-list nonce table. -/
@[expose] public def tblDom {M F : Type} [DecidableEq M] (tbl : List (M × F)) : Finset M :=
  (tbl.map Prod.fst).toFinset

/-- `List.find?` returns `none` iff the key is absent from `tblDom tbl`. -/
public theorem find?_eq_none_iff_not_mem {M F : Type} [DecidableEq M]
    (tbl : List (M × F)) (m : M) :
    tbl.find? (fun p => decide (p.1 = m)) = none ↔ m ∉ tblDom tbl := by
  simp only [List.find?_eq_none, decide_eq_true_eq, tblDom, List.mem_toFinset, List.mem_map]
  exact ⟨fun h ⟨⟨k, v⟩, hkv, hk⟩ => h (k, v) hkv hk,
    fun h ⟨k, v⟩ hkv hk => h ⟨(k, v), hkv, hk⟩⟩

/-- Bit-fixing oracle on `M -> F` constraining exactly the entries recorded in `tbl`. -/
@[expose] public noncomputable def tblFixedOracle {M F : Type}
    [Fintype M] [DecidableEq M] [Nonempty F]
    (tbl : List (M × F)) : BitFixingOracle M F (Fintype.card M) :=
  ⟨tblDom tbl, Finset.card_le_univ _, fun k =>
    match tbl.find? fun p => decide (p.1 = k) with
    | some (_, r) => r
    | none => Classical.arbitrary F⟩

/-- Conditioning `tblFixedOracle tbl` on an unseen key `m notin tblDom tbl` samples `r` uniformly
and prepends `(m, r)` to `tbl`. -/
public theorem tblFixedOracle_split {M F : Type} [Fintype M] [DecidableEq M]
    [Fintype F] [Nonempty F] (tbl : List (M × F)) {m : M} (hnotdom : m ∉ tblDom tbl) :
    (tblFixedOracle tbl).toPMF =
      (PMF.uniformOfFintype F).bind fun r => (tblFixedOracle ((m, r) :: tbl)).toPMF := by
  classical
  let p : M → PMF F := fun d =>
    if d ∈ (tblFixedOracle tbl).fixed then PMF.pure ((tblFixedOracle tbl).vals d)
    else PMF.uniformOfFintype F
  have h2 : ∀ r, (tblFixedOracle ((m, r) :: tbl)).toPMF =
      Probability.PMF.pi (Function.update p m (PMF.pure r)) := fun r => by
    rw [BitFixingOracle.toPMF_eq_pi]
    congr 1
    funext d
    by_cases hdm : d = m
    · subst hdm
      simp [tblFixedOracle, tblDom]
    · have hne : m ≠ d := fun h => hdm h.symm
      simp [tblFixedOracle, tblDom, p, hdm, List.find?_cons, decide_eq_false hne]
  ext f
  simp_rw [h2, BitFixingOracle.toPMF_eq_pi, PMF.bind_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, Probability.PMF.pi_apply]
  rw [Finset.sum_eq_single (f m)]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hm : p m (f m) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
      simp [p, tblFixedOracle, hnotdom, PMF.uniformOfFintype_apply]
    simp only [Function.update_self, PMF.pure_apply, ↓reduceIte, one_mul]
    change p m (f m) * (∏ x ∈ Finset.univ.erase m, p x (f x)) = _
    rw [hm]
    refine congrArg ((Fintype.card F : ℝ≥0∞)⁻¹ * ·) (Finset.prod_congr rfl fun d hd => ?_)
    have hne : d ≠ m := Finset.ne_of_mem_erase hd
    rw [Function.update_of_ne hne]
  · intro r _ hr
    have h0 : (∏ d, Function.update p m (PMF.pure r) d (f d)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by
        simp [Function.update_self, PMF.pure_apply, hr.symm])
    simp [h0]
  · simp

/-- Shared denominator-drop helper: `|O.fixed.filter p| / (|A| * |B|) <= P / |A|`. -/
public theorem card_filter_div_prod_le {D R A B : Type} {P : ℕ}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (O : BitFixingOracle D R P) (pred : D → Bool) :
    ((O.fixed.filter fun d => pred d = true).card : ℝ) /
        ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ≤
      (P : ℝ) / (Fintype.card A : ℝ) := by
  have hcard : (O.fixed.filter fun d => pred d = true).card ≤ P :=
    (Finset.card_filter_le _ _).trans O.card_le
  have hB : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  calc ((O.fixed.filter fun d => pred d = true).card : ℝ) /
          ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))
      ≤ (P : ℝ) / ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ ≤ (P : ℝ) / ((Fintype.card A : ℝ) * 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = (P : ℝ) / (Fintype.card A : ℝ) := by rw [mul_one]

/-- Total-variation bound for two `Bool x alpha` distributions agreeing outside `bad`. -/
public theorem abs_sub_track_le {α : Type} [Finite α]
    (μ ν : PMF (Bool × α)) (bad : α → Prop)
    (hagree : ∀ out : Bool × α, ¬ bad out.2 → μ out = ν out) :
    |((μ.map Prod.fst) true).toReal - ((ν.map Prod.fst) true).toReal| ≤
      ((μ.map Prod.snd).toOuterMeasure {s | bad s}).toReal := by
  classical
  let : Fintype α := Fintype.ofFinite α
  have hfst (ρ : PMF (Bool × α)) : ((ρ.map Prod.fst) true).toReal =
      (∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), (ρ (true, s)).toReal) +
      (∑ s ∈ Finset.univ.filter bad, (ρ (true, s)).toReal) := by
    rw [PMF.map_apply, tsum_fintype]
    have hgoal : (∑ b : Bool × α, @ite ℝ≥0∞ (true = b.1) (Classical.propDecidable _) (ρ b) 0) =
        ∑ s : α, ρ (true, s) := by
      have hc : (∑ b : Bool × α, @ite ℝ≥0∞ (true = b.1) (Classical.propDecidable _) (ρ b) 0) =
          ∑ b : Bool × α, if true = b.1 then ρ b else 0 :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      rw [hc, Fintype.sum_prod_type]
      simp
    rw [hgoal, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ bad, add_comm]
  have hpair (ρ : PMF (Bool × α)) (s : α) : ((ρ.map Prod.snd) s).toReal =
      (ρ (true, s)).toReal + (ρ (false, s)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hbad_meas : ∑ s ∈ Finset.univ.filter bad, ((μ.map Prod.snd) s).toReal =
      ((μ.map Prod.snd).toOuterMeasure {s | bad s}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ => by
      by_cases h : bad s
      · simpa [Set.indicator, h] using PMF.apply_ne_top (μ.map Prod.snd) s
      · simp [Set.indicator, h])]
    simp only [Set.indicator, Set.mem_ofPred_eq, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
      ← Finset.sum_filter]
  have htot (ρ : PMF (Bool × α)) :
      (∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), ((ρ.map Prod.snd) s).toReal) +
      (∑ s ∈ Finset.univ.filter bad, ((ρ.map Prod.snd) s).toReal) = 1 := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    exact Probability.PMF.sum_toReal (ρ.map Prod.snd)
  have hcommon : ∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), (μ (true, s)).toReal =
      ∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), (ν (true, s)).toReal :=
    Finset.sum_congr rfl fun s hs => by rw [hagree (true, s) (Finset.mem_filter.mp hs).2]
  have hcm : ∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), ((μ.map Prod.snd) s).toReal =
      ∑ s ∈ Finset.univ.filter (fun s => ¬ bad s), ((ν.map Prod.snd) s).toReal :=
    Finset.sum_congr rfl fun s hs => by
      rw [hpair, hpair, hagree (true, s) (Finset.mem_filter.mp hs).2,
        hagree (false, s) (Finset.mem_filter.mp hs).2]
  have hbad_eq : ∑ s ∈ Finset.univ.filter bad, ((ν.map Prod.snd) s).toReal =
      ∑ s ∈ Finset.univ.filter bad, ((μ.map Prod.snd) s).toReal := by
    linarith [htot μ, htot ν]
  have hle (ρ : PMF (Bool × α)) : ∑ s ∈ Finset.univ.filter bad, (ρ (true, s)).toReal ≤
      ∑ s ∈ Finset.univ.filter bad, ((ρ.map Prod.snd) s).toReal :=
    Finset.sum_le_sum fun s _ => by
      rw [hpair]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have h0 (ρ : PMF (Bool × α)) : 0 ≤ ∑ s ∈ Finset.univ.filter bad, (ρ (true, s)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [hfst μ, hfst ν, hcommon, ← hbad_meas, abs_le]
  exact ⟨by linarith [hle ν, hbad_eq, h0 μ], by linarith [hle μ, h0 ν]⟩

/-! ### Generic Unified Loops -/

/-- Generic deterministic-nonce loop unifying `EUF-CMA`, `SUF-CMA`, and nonce distinguishing. -/
@[expose] public def genericDetLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      (EddsaDomain Salt Seed G M → F) → ProbComp Bool
  | rem, log, st, H => do
    let pk := sk • g
    let resp ← (B ⟨a, pk, st⟩).run fun d => pure (H d)
    match onSign resp with
    | none => return finish log resp H
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r := H (.inl (a, skSeed, m))
        let R := r • g
        let c := H (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericDetLoop g a sk skSeed B onSign finish rem' ((m, sig) :: log) (some (st', sig)) H

/-- Generic eager-table randomized-nonce loop using `f : M -> F`. -/
@[expose] public def genericEagerLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      (EddsaDomain Salt Seed G M → F) → ProbComp Bool
  | rem, log, st, H => do
    let pk := sk • g
    let resp ← (B ⟨a, pk, st⟩).run fun d => pure (H d)
    match onSign resp with
    | none => return finish log resp H
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r := f m
        let R := r • g
        let c := H (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericEagerLoop g a sk f B onSign finish rem' ((m, sig) :: log) (some (st', sig)) H

/-- Generic lazy memoized randomized-nonce loop using `lookupOrSampleNonce`. -/
@[expose] public noncomputable def genericRandLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ℕ → List (M × F) → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      (EddsaDomain Salt Seed G M → F) → ProbComp Bool
  | rem, tbl, log, st, H => do
    let pk := sk • g
    let resp ← (B ⟨a, pk, st⟩).run fun d => pure (H d)
    match onSign resp with
    | none => return finish log resp H
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let (r, tbl') ← lookupOrSampleNonce tbl m
        let R := r • g
        let c := H (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericRandLoop g a sk B onSign finish rem' tbl' ((m, sig) :: log) (some (st', sig)) H

/-- Equivalence between eager uniform-table nonces and lazy memoized nonce sampling. -/
public theorem eval_genericEager_eq_rand {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [Fintype M] [DecidableEq M]
    (g : G) (a : Salt) (sk : F) (H : EddsaDomain Salt Seed G M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool)
    (rem : ℕ) (tbl : List (M × F))
    (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)) :
    (tblFixedOracle tbl).toPMF.bind (fun f =>
      ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem log st H)) =
    ProbComp.eval (genericRandLoop g a sk B onSign finish rem tbl log st H) := by
  classical
  induction rem generalizing tbl log st with
  | zero =>
    unfold genericEagerLoop genericRandLoop
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases onSign resp <;> simp [PMF.bind_const]
  | succ rem' ih =>
    unfold genericEagerLoop genericRandLoop
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases onSign resp with
    | none => simp [PMF.bind_const]
    | some pair =>
      rcases pair with ⟨m, st'⟩
      simp only [lookupOrSampleNonce]
      match hfind : tbl.find? (fun p => decide (p.1 = m)) with
      | some (k, r) =>
        have hk : k = m := by simpa using List.find?_some hfind
        have hdom : m ∈ tblDom tbl := by
          rw [← hk]
          exact List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨(k, r), List.mem_of_find?_eq_some hfind, rfl⟩)
        have hc : (tblFixedOracle tbl).toPMF.bind (fun f =>
            ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem'
              ((m, ⟨f m • g, f m + H (.inr (a, f m • g, sk • g, m)) * sk⟩) :: log)
              (some (st', ⟨f m • g, f m + H (.inr (a, f m • g, sk • g, m)) * sk⟩)) H)) =
          (tblFixedOracle tbl).toPMF.bind (fun f =>
            ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem'
              ((m, ⟨r • g, r + H (.inr (a, r • g, sk • g, m)) * sk⟩) :: log)
              (some (st', ⟨r • g, r + H (.inr (a, r • g, sk • g, m)) * sk⟩)) H)) :=
          Probability.PMF.bind_congr_on_support _ _ _ fun f hf => by
            have hfr : f m = r := by
              simpa [tblFixedOracle, hk, hfind] using
                (BitFixingOracle.mem_support_toPMF_iff (tblFixedOracle tbl) f).mp hf m hdom
            rw [hfr]
        simpa [hfind, ProbComp.eval_pure, PMF.pure_bind] using hc.trans (ih tbl _ _)
      | none =>
        rw [tblFixedOracle_split tbl ((find?_eq_none_iff_not_mem tbl m).mp hfind), PMF.bind_bind]
        simp only [hfind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
        have hc : (tblFixedOracle ((m, r) :: tbl)).toPMF.bind (fun f =>
            ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem'
              ((m, ⟨f m • g, f m + H (.inr (a, f m • g, sk • g, m)) * sk⟩) :: log)
              (some (st', ⟨f m • g, f m + H (.inr (a, f m • g, sk • g, m)) * sk⟩)) H)) =
          (tblFixedOracle ((m, r) :: tbl)).toPMF.bind (fun f =>
            ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem'
              ((m, ⟨r • g, r + H (.inr (a, r • g, sk • g, m)) * sk⟩) :: log)
              (some (st', ⟨r • g, r + H (.inr (a, r • g, sk • g, m)) * sk⟩)) H)) :=
          Probability.PMF.bind_congr_on_support _ _ _ fun f hf => by
            have hfr : f m = r := by
              simpa [tblFixedOracle] using
                (BitFixingOracle.mem_support_toPMF_iff (tblFixedOracle ((m, r) :: tbl)) f).mp
                  hf m (by simp [tblFixedOracle, tblDom])
            rw [hfr]
        exact hc.trans (ih ((m, r) :: tbl) _ _)

/-- Split a product measure on a sum domain `A + B` into independent marginals. -/
public theorem pi_sum_eq_bind {A B F : Type} [Fintype A] [Fintype B] [Finite F]
    (pA : A → PMF F) (pB : B → PMF F) :
    Probability.PMF.pi (Sum.elim pA pB) =
      (Probability.PMF.pi pA).bind fun hA =>
        (Probability.PMF.pi pB).map fun hB => Sum.elim hA hB := by
  classical
  let : Fintype F := Fintype.ofFinite F
  ext H
  rw [Probability.PMF.pi_apply, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single (fun t => H (.inl t))]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun t => H (.inr t))]
    · have heq : Sum.elim (fun t => H (.inl t)) (fun t => H (.inr t)) = H := by
        funext d
        cases d <;> rfl
      simp only [heq, ↓reduceIte, Probability.PMF.pi_apply, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr]
    · intro hB _ hne
      have hne' : H ≠ Sum.elim (fun t => H (.inl t)) hB := fun h =>
        hne (funext fun t => (congrFun h (.inr t)).symm)
      simp [hne']
    · simp
  · intro hA _ hne
    have h0 : ((Probability.PMF.pi pB).map fun hB => Sum.elim hA hB) H = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun hB _ => ?_
      have hne' : H ≠ Sum.elim hA hB := fun h =>
        hne (funext fun t => (congrFun h (.inl t)).symm)
      simp [hne']
    rw [h0, mul_zero]
  · simp

end Cslib.Crypto.AIROM.SaltedEdDSA
