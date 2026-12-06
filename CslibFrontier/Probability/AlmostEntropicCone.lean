/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.NonShannon
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closed Convex Cone Structure and Non-Polyhedrality of the Almost-Entropic Cone

This module builds directly on `CslibFrontier/Probability/NonShannon.lean` in namespace
`Cslib.Probability.PMF` to establish two structural theorems about the entropic region
`EntropicRegion n` ($\Gamma^*_n$) and the almost-entropic cone `AlmostEntropicCone n`
($\overline{\Gamma^*_n}$) for finite-alphabet random variables:

1. **Closed convex cone structure** (Zhang & Yeung 1997, Theorem 1, recalled in
   `ZhangYeung1998`, p. 1442, and `MatusCsirmaz2016`, `arXiv:1310.5957v1`, §1, p. 1):
   - `EntropicRegion n` contains `0` and is closed under vector addition (independent product of
     tuples) and `ℕ`-scalar multiplication (`zero_mem_entropicRegion`, `entropicRegion_add_mem`,
     `entropicRegion_nsmul_mem`).
   - `AlmostEntropicCone n` is closed under vector addition and nonnegative real scalar
     multiplication (`almostEntropicCone_add_mem`, `almostEntropicCone_smul_mem`), and is
     therefore a closed convex cone (`convex_almostEntropicCone`).

2. **Non-polyhedrality for all `n ≥ 4`** (Matúš 2007, recalled in `DoughertyFreilingZeger2011`,
   `arXiv:1104.3602v1`, §IX, p. 20, and `MatusCsirmaz2016`, `arXiv:1310.5957v1`, §1, p. 2):
   - `exists_polymatroid_not_almostEntropic_of_finset`: for every `n ≥ 4` and every finite family
     of linear information inequalities `w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ` valid on
     `AlmostEntropicCone n`, there exists a Shannon polymatroid `h` (`IsPolymatroid h`)
     satisfying `0 ≤ w i h` for every `i` yet `h ∉ AlmostEntropicCone n`.
   - `almostEntropicCone_not_polyhedral` and `entropicRegion_not_polyhedral`: for every `n ≥ 4`,
     neither `AlmostEntropicCone n` nor `EntropicRegion n` equals a finite intersection of closed
     affine half-spaces `{h | ∀ i : Fin m, c i ≤ w i h}`.

### Proof Architecture for Non-Polyhedrality

The proof pairs `matusFirst_ineq_almostEntropic` (from `CslibFrontier/Probability/NonShannon.lean`)
with the 1-parameter family of 4-variable binary distributions $(X, Y, X \wedge Y, X \vee Y)$ for
i.i.d. $\mathrm{Bernoulli}(p)$ bits $X, Y$ ($p \in (0, 1/2)$). Writing $e_1$ and $e_2$ for the
entropic vectors of $(X, Y, \bot, (X, Y))$ and $(X, Y, \bot, X \oplus Y)$ on uniform bits and
setting $h_0 := e_1 + e_2 \in \Gamma^*_4$, we have $h_0 + v = \text{vamos4Vec}$ where
$$h_p = (h_2(p) - 2p(1-p))\, e_1 + 2p(1-p)\, e_2 + p^2 \log_2(1/p)\, v + o(p^2 \log_2(1/p))$$
as $p \to 0^+$. Any linear functional $L$ nonnegative on $\Gamma^*_4$ with $L(h_0) = 0$ vanishes
on both $e_1$ and $e_2$, hence satisfies $L(v) = \lim_{p \to 0^+} L(h_p)/(p^2 \log_2(1/p)) \ge 0$.
Meanwhile, for every $t \in (0, 1]$, $g_t := (1 - t)\, h_0 + t\, \text{vamos4Vec}$ is a Shannon
polymatroid with `matusFirstExpr s g_t = 1 - (s + 1) t < 0` for $s > 1/t$, so
$g_t \notin \overline{\Gamma^*_4}$. Choosing $t > 0$ small enough yields a polymatroid $g_t$
satisfying any given finite family of valid linear inequalities yet lying outside
$\overline{\Gamma^*_4}$; lifting coordinates via `Fin.castLE hn` extends the result to all
$n \ge 4$.

## References

- [ZhangYeung1997] Z. Zhang and R. W. Yeung, *A non-Shannon-type conditional inequality of
  information quantities*, IEEE Trans. Inform. Theory 43(6):1982–1986, 1997 (paywalled; consulted
  via `ZhangYeung1998`, p. 1442, and `MatusCsirmaz2016`, `arXiv:1310.5957v1`, §1, p. 1).
- [ZhangYeung1998] Z. Zhang and R. W. Yeung, *On characterization of entropy function via
  information inequalities*, IEEE Trans. Inform. Theory 44(4):1440–1452, 1998.
- [Matus2007] F. Matúš, *Infinitely many information inequalities*, IEEE ISIT 2007, pp. 41–44
  (paywalled; consulted via `DoughertyFreilingZeger2011`, §IX, p. 20, and `MatusCsirmaz2016`,
  §1, p. 2).
- [DoughertyFreilingZeger2011] R. Dougherty, C. Freiling, and K. Zeger, *Non-Shannon information
  inequalities in four random variables*, `arXiv:1104.3602v1`, 2011.
- [MatusCsirmaz2016] F. Matúš and L. Csirmaz, *Entropy region and convolution*, IEEE Trans.
  Inform. Theory 62(11):6007–6018, 2016 (`arXiv:1310.5957v1`).
-/

namespace Cslib.Probability.PMF

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 1: Closed Convex Cone Structure of `AlmostEntropicCone n` -/

private theorem entVec_empty {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : entVec P ∅ = 0 :=
  (entVec_isPolymatroid P).empty_eq

/-- The zero vector belongs to `EntropicRegion n`, witnessed by a constant `PUnit`-valued tuple. -/
theorem zero_mem_entropicRegion (n : ℕ) : (0 : Finset (Fin n) → ℝ) ∈ EntropicRegion n := by
  refine ⟨fun _ => PUnit, inferInstance, PMF.pure (fun _ => PUnit.unit), ?_⟩
  funext S
  unfold entVec
  exact entropy_eq_zero_of_subsingleton_support _ fun x _ y _ => by
    funext ⟨i, _⟩
    exact Subsingleton.elim _ _

/-- `EntropicRegion n` is closed under addition, via the independent product of two tuples. -/
theorem entropicRegion_add_mem {n : ℕ} {h₁ h₂ : Finset (Fin n) → ℝ}
    (hh₁ : h₁ ∈ EntropicRegion n) (hh₂ : h₂ ∈ EntropicRegion n) :
    h₁ + h₂ ∈ EntropicRegion n := by
  rcases hh₁ with ⟨α₁, hfin₁, P₁, rfl⟩
  rcases hh₂ with ⟨α₂, hfin₂, P₂, rfl⟩
  let Q : PMF (∀ i, α₁ i × α₂ i) :=
    (P₁.bind fun x => P₂.map (x, ·)).map fun p i => (p.1 i, p.2 i)
  refine ⟨fun i => α₁ i × α₂ i, inferInstance, Q, ?_⟩
  funext S
  let e : (∀ i : ↥S, α₁ i × α₂ i) → (∀ i : ↥S, α₁ i) × (∀ i : ↥S, α₂ i) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have he : Function.Injective e := fun z₁ z₂ h => funext fun i =>
    Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
  have hlaw : (Q.map S.restrict).map e =
      (P₁.map S.restrict).bind fun a => (P₂.map S.restrict).map (a, ·) := by
    simp only [Q, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rfl
  change entVec Q S = entVec P₁ S + entVec P₂ S
  unfold entVec
  rw [← entropy_map_of_injective _ he, hlaw, entropy_prod]

/-- `EntropicRegion n` is closed under `ℕ`-scalar multiplication. -/
theorem entropicRegion_nsmul_mem {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) : ∀ k : ℕ, (k : ℝ) • h ∈ EntropicRegion n
  | 0 => by
      simpa only [Nat.cast_zero, zero_smul] using zero_mem_entropicRegion n
  | k + 1 => by
      have hsum : ((k + 1 : ℕ) : ℝ) • h = (k : ℝ) • h + h := by
        push_cast
        rw [add_smul, one_smul]
      rw [hsum]
      exact entropicRegion_add_mem (entropicRegion_nsmul_mem hh k) hh

/-- The zero vector belongs to `AlmostEntropicCone n`. -/
theorem almostEntropicCone_zero_mem (n : ℕ) :
    (0 : Finset (Fin n) → ℝ) ∈ AlmostEntropicCone n :=
  subset_closure (zero_mem_entropicRegion n)

/-- `AlmostEntropicCone n` is closed under addition. -/
theorem almostEntropicCone_add_mem {n : ℕ} {h₁ h₂ : Finset (Fin n) → ℝ}
    (hh₁ : h₁ ∈ AlmostEntropicCone n) (hh₂ : h₂ ∈ AlmostEntropicCone n) :
    h₁ + h₂ ∈ AlmostEntropicCone n := by
  have hpair : (h₁, h₂) ∈ closure (EntropicRegion n ×ˢ EntropicRegion n) := by
    rw [closure_prod_eq]
    exact ⟨hh₁, hh₂⟩
  have hmem := image_closure_subset_closure_image
    (f := fun p : (Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ) => p.1 + p.2)
    continuous_add ⟨(h₁, h₂), hpair, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  exact entropicRegion_add_mem ha hb

/-- Binary entropy in bits, `h₂(p) = (-p log p - (1 - p) log(1 - p)) / log 2`. -/
private noncomputable def binEnt (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- Bernoulli `PMF` on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
private noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private theorem entropy_bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropy (bernoulliPMF p hp0 hp1) = binEnt p := by
  simp only [entropy_eq_sum, bernoulliPMF, PMF.ofFintype_apply, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    binEnt]

private theorem entVec_bernoulliMask {n : ℕ} {β : Fin n → Type} [∀ i, Finite (β i)]
    (Q : PMF (∀ i, β i)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let Y : PMF (∀ i, Option (β i)) :=
      (bernoulliPMF p hp0 hp1).bind fun b =>
        if b then Q.map (fun x i => some (x i)) else PMF.pure (fun _ => none)
    ∀ S : Finset (Fin n),
      entVec Y S = if S.Nonempty then binEnt p + p * entVec Q S else 0 := by
  intro Y S
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := hS
    let e : (∀ i : ↥S, Option (β i)) → Bool × (∀ i : ↥S, Option (β i)) :=
      fun z => ((z ⟨i₀, hi₀⟩).isSome, z)
    have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
    let kernel : Bool → PMF (∀ i : ↥S, Option (β i)) := fun b =>
      if b then (Q.map S.restrict).map (fun x i => some (x i)) else PMF.pure (fun _ => none)
    have hlaw : (Y.map S.restrict).map e =
        (bernoulliPMF p hp0 hp1).bind fun b => (kernel b).map (b, ·) := by
      simp only [Y, PMF.map_comp, PMF.map_bind]
      congr 1
      funext b
      cases b
      · ext y
        simp only [kernel, Bool.false_eq_true, ↓reduceIte, PMF.map_apply, PMF.pure_apply,
          Function.comp_def, e, Finset.restrict]
        rw [tsum_eq_single (fun _ => none) (fun _ h => by simp [h]),
          tsum_eq_single (fun _ => none) (fun _ h => by simp [h])]
        simp only [↓reduceIte, Option.isSome_none]
        rfl
      · simp only [kernel, ↓reduceIte, PMF.map_comp]
        rfl
    have htrue : entropy (kernel true) = entVec Q S := by
      simp only [kernel, ↓reduceIte, entVec]
      exact entropy_map_of_injective _ fun x₁ x₂ h => funext fun i => Option.some.inj (congrFun h i)
    have hfalse : entropy (kernel false) = 0 := by
      simp only [kernel, Bool.false_eq_true, ↓reduceIte, entropy_pure]
    change entropy (Y.map S.restrict) = binEnt p + p * entVec Q S
    rw [← entropy_map_of_injective _ he, hlaw, entropy_bind_pair, entropy_bernoulliPMF,
      Fintype.sum_bool, htrue, hfalse, mul_zero, add_zero]
    simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte, ENNReal.toReal_ofReal hp0]
  · simp only [hS, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact entVec_empty Y

private theorem tendsto_binEnt_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k => binEnt (u k)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k => Real.negMulLog (u k)) atTop (nhds (Real.negMulLog 0)) :=
    Real.continuous_negMulLog.continuousAt.tendsto.comp hu
  have h2 : Tendsto (fun k => Real.negMulLog (1 - u k)) atTop (nhds (Real.negMulLog (1 - 0))) :=
    Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_const_nhds.sub hu)
  have hsum := (h1.add h2).div_const (Real.log 2)
  simpa only [binEnt, Real.negMulLog_zero, sub_zero, Real.negMulLog_one, add_zero, zero_div]
    using hsum

private theorem entropicRegion_smul_mem_closure {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) {c : ℝ} (hc : 0 ≤ c) :
    c • h ∈ AlmostEntropicCone n := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_smul] using almostEntropicCone_zero_mem n
  · let m : ℕ → ℕ := fun k => k + Nat.ceil c + 1
    let p : ℕ → ℝ := fun k => c / (m k : ℝ)
    have hm_pos : ∀ k, (0 : ℝ) < m k := fun k => by positivity
    have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg hc (hm_pos k).le
    have hp1 : ∀ k, p k ≤ 1 := fun k => by
      have hceil : c ≤ Nat.ceil c := Nat.le_ceil c
      have hcm : c ≤ m k := by
        dsimp [m]
        cast_linarith
      exact (div_le_one (hm_pos k)).mpr hcm
    have hseq : ∀ k, ∃ g ∈ EntropicRegion n,
        ∀ S : Finset (Fin n), g S = if S.Nonempty then binEnt (p k) + c * h S else 0 := by
      intro k
      obtain ⟨β, hfin, Q, hQ⟩ := entropicRegion_nsmul_mem hh (m k)
      let Y : PMF (∀ i, Option (β i)) :=
        (bernoulliPMF (p k) (hp0 k) (hp1 k)).bind fun b =>
          if b then Q.map (fun x i => some (x i)) else PMF.pure (fun _ => none)
      refine ⟨entVec Y, ⟨fun i => Option (β i), inferInstance, Y, rfl⟩, fun S => ?_⟩
      rw [entVec_bernoulliMask Q (hp0 k) (hp1 k) S, hQ]
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hcancel : p k * ((m k : ℝ) * h S) = c * h S := by
          dsimp [p]
          field_simp [(hm_pos k).ne']
        rw [hcancel]
      · simp only [hS, ↓reduceIte]
    choose g hg_mem hg_eq using hseq
    have hp_zero : Tendsto p atTop (nhds 0) := by
      have hm_top : Tendsto (fun k : ℕ => (m k : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
        dsimp [m]
        cast_linarith
      simpa only [p] using tendsto_const_nhds.div_atTop hm_top
    have hlim : Tendsto g atTop (nhds (c • h)) := by
      rw [tendsto_pi_nhds]
      intro S
      simp only [hg_eq _ S, Pi.smul_apply, smul_eq_mul]
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceIte]
        simpa only [zero_add] using (tendsto_binEnt_zero hp_zero).add tendsto_const_nhds
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        rcases hh with ⟨α, _, P, rfl⟩
        simp only [hS, ↓reduceIte]
        rw [hS0, entVec_empty, mul_zero]
        exact tendsto_const_nhds
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hg_mem)

/-- `AlmostEntropicCone n` is closed under multiplication by nonnegative real scalars
(Zhang & Yeung 1997, Theorem 1; recalled in `ZhangYeung1998`, p. 1442, and
`MatusCsirmaz2016`, `arXiv:1310.5957v1`, §1, p. 1). -/
theorem almostEntropicCone_smul_mem {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ AlmostEntropicCone n) :
    c • h ∈ AlmostEntropicCone n := by
  have hclosed : IsClosed {v : Finset (Fin n) → ℝ | c • v ∈ AlmostEntropicCone n} :=
    isClosed_closure.preimage (continuous_const_smul c)
  exact closure_minimal (fun v hv => entropicRegion_smul_mem_closure hv hc) hclosed hh

/-- `AlmostEntropicCone n` is a convex cone (Zhang & Yeung 1997, Theorem 1; recalled in
`ZhangYeung1998`, p. 1442, and `MatusCsirmaz2016`, `arXiv:1310.5957v1`, §1, p. 1). -/
theorem convex_almostEntropicCone (n : ℕ) : Convex ℝ (AlmostEntropicCone n) :=
  fun _ hx _ hy _ _ ha hb _ =>
    almostEntropicCone_add_mem (almostEntropicCone_smul_mem ha hx)
      (almostEntropicCone_smul_mem hb hy)

/-! ### Section 2: Lifted 4-Variable Entropic Witnesses and Non-Polyhedrality for `n ≥ 4` -/

private def restrict4 {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n) ∈ S

private def lift4Vec {n : ℕ} (hn : 4 ≤ n) (h : Finset (Fin 4) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => h (restrict4 hn S)

private def padAlphabet {n : ℕ} (α : Fin 4 → Type) (i : Fin n) : Type :=
  if hi : i.val < 4 then α ⟨i.val, hi⟩ else PUnit

private instance instFinitePadAlphabet {n : ℕ} (α : Fin 4 → Type) [∀ i, Finite (α i)]
    (i : Fin n) : Finite (padAlphabet α i) := by
  unfold padAlphabet
  split_ifs <;> infer_instance

private theorem lift4Vec_mem_entropicRegion {n : ℕ} (hn : 4 ≤ n) {h : Finset (Fin 4) → ℝ}
    (hh : h ∈ EntropicRegion 4) : lift4Vec hn h ∈ EntropicRegion n := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  let embed : (∀ i : Fin 4, α i) → (∀ i : Fin n, padAlphabet α i) := fun x i =>
    if hi : i.val < 4 then cast (by simp [padAlphabet, hi]) (x ⟨i.val, hi⟩)
    else cast (by simp [padAlphabet, hi]) PUnit.unit
  let Q : PMF (∀ i : Fin n, padAlphabet α i) := P.map embed
  refine ⟨padAlphabet α, inferInstance, Q, ?_⟩
  funext S
  let S₄ : Finset (Fin 4) := restrict4 hn S
  let e : (∀ j : ↥S₄, α j) → (∀ i : ↥S, padAlphabet α i.val) := fun y ⟨i, hi⟩ =>
    if hlt : i.val < 4 then
      cast (by simp [padAlphabet, hlt])
        (y ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    else cast (by simp [padAlphabet, hlt]) PUnit.unit
  have he : Function.Injective e := fun y₁ y₂ heq => funext fun ⟨j, hj⟩ => by
    have hi : (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin n) ∈ S := (Finset.mem_filter.mp hj).2
    have hval := congrFun heq ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, hi⟩
    simp only [e, j.isLt, ↓reduceDIte] at hval
    exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hval).trans (cast_heq _ _)))
  have hlaw : Q.map S.restrict = (P.map S₄.restrict).map e := by
    simp only [Q, PMF.map_comp]
    rfl
  change entVec Q S = entVec P S₄
  unfold entVec
  rw [hlaw, entropy_map_of_injective _ he]

private def e1Nat4 (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ ∨ S = {2} then 0
  else if S = {0} ∨ S = {1} ∨ S = {0, 2} ∨ S = {1, 2} then 1
  else 2

private def e2Nat4 (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ ∨ S = {2} then 0
  else if S = {0} ∨ S = {1} ∨ S = {3} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {2, 3} then 1
  else 2

private def e1Vec4 (S : Finset (Fin 4)) : ℝ := (e1Nat4 S : ℝ)

private def e2Vec4 (S : Finset (Fin 4)) : ℝ := (e2Nat4 S : ℝ)

private def h0Vec4 : Finset (Fin 4) → ℝ := e1Vec4 + e2Vec4

private def vVec4 : Finset (Fin 4) → ℝ := vamos4Vec - h0Vec4

private theorem uniform_pair_entropy_of_inj {β : Type} [Finite β] {f : Bool × Bool → β}
    (hf : Function.Injective f) :
    entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = 2 := by
  rw [entropy_map_of_injective _ hf, entropy_uniform]
  have h4 : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private theorem uniform_pair_entropy_of_bool_balanced {β : Type} [Finite β]
    {f : Bool × Bool → β} {g : Bool → β} (hg : Function.Injective g)
    {b : Bool × Bool → Bool} (hfg : ∀ xy, f xy = g (b xy))
    (hcard : (Finset.univ.filter fun xy : Bool × Bool => b xy = true).card = 2) :
    entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = 1 := by
  have hmap : (PMF.uniformOfFintype (Bool × Bool)).map b = PMF.uniformOfFintype Bool := by
    ext t
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    have hcount : ∀ t : Bool, (Finset.univ.filter fun xy : Bool × Bool => t = b xy).card = 2 := by
      intro t
      cases t
      · have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Bool × Bool))) (p := fun xy => b xy = true)
        simp only [Bool.not_eq_true, Finset.card_univ] at htot
        have h4 : Fintype.card (Bool × Bool) = 4 := by decide
        have heq : (Finset.univ.filter fun xy : Bool × Bool => false = b xy) =
            (Finset.univ.filter fun xy : Bool × Bool => b xy = false) := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact eq_comm
        rw [heq]
        omega
      · simpa only [eq_comm (a := true)] using hcard
    have hsum :
        (∑ xy : Bool × Bool, if t = b xy then ((Fintype.card (Bool × Bool) : ℝ≥0∞))⁻¹ else 0) =
        ((Finset.univ.filter fun xy : Bool × Bool => t = b xy).card : ℝ≥0∞) *
          ((Fintype.card (Bool × Bool) : ℝ≥0∞))⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hcount t]
    have h4 : (Fintype.card (Bool × Bool) : ℝ≥0∞) = 4 := by norm_num
    have h2 : (Fintype.card Bool : ℝ≥0∞) = 2 := by norm_num
    rw [h4, h2, Nat.cast_ofNat]
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  have hcomp : (PMF.uniformOfFintype (Bool × Bool)).map f =
      ((PMF.uniformOfFintype (Bool × Bool)).map b).map g := by
    rw [PMF.map_comp]
    congr 1
    funext xy
    exact hfg xy
  rw [hcomp, hmap, entropy_map_of_injective _ hg, entropy_uniform]
  have h2 : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [h2, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

private theorem uniform_tuple_entropy_one {α : Type} [Finite α] (enc : Bool × Bool → Fin 4 → α)
    (c0 : α) (hconst : ∀ xy, enc xy 2 = c0) {S : Finset (Fin 4)} (k : Fin 4)
    (hk : k ∈ S) (hsub : ∀ i ∈ S, i = k ∨ i = 2) (b : Bool × Bool → Bool) {d : Bool → α}
    (hd : Function.Injective d) (hbk : ∀ xy, enc xy k = d (b xy))
    (hcard : (Finset.univ.filter fun xy : Bool × Bool => b xy = true).card = 2) :
    entropy ((PMF.uniformOfFintype (Bool × Bool)).map (S.restrict ∘ enc)) = 1 := by
  exact uniform_pair_entropy_of_bool_balanced
    (g := fun t ⟨i, _⟩ => if i = k then d t else c0)
    (fun t₁ t₂ h => hd (by simpa using congrFun h ⟨k, hk⟩)) (b := b)
    (fun xy => funext fun ⟨i, hi⟩ => by
      rcases hsub i hi with rfl | rfl
      · simp [hbk]
      · have hk2 : (2 : Fin 4) ≠ k := by
          rintro rfl
          have hbe : ∀ xy, b xy = b (false, false) := fun xy =>
            hd ((hbk xy).symm.trans ((hconst xy).trans ((hconst (false, false)).symm.trans
              (hbk (false, false)))))
          cases h0 : b (false, false)
          · simp [hbe, h0] at hcard
          · have h4 : (Finset.univ.filter fun xy : Bool × Bool => b xy = true).card = 4 := by
              simp [hbe, h0]
            omega
        simp [hk2, hconst]) hcard

private theorem uniform_const_entropy_zero {α : Type} [Finite α]
    (enc : Bool × Bool → Fin 4 → α) (c : α) (hc : ∀ xy, enc xy 2 = c)
    {S : Finset (Fin 4)} (hS : S = ∅ ∨ S = {2}) :
    entropy ((PMF.uniformOfFintype (Bool × Bool)).map (S.restrict ∘ enc)) = 0 :=
  entropy_eq_zero_of_subsingleton_support _ fun x hx y hy => by
    rw [PMF.support_map] at hx hy
    rcases hx with ⟨xy₁, _, rfl⟩
    rcases hy with ⟨xy₂, _, rfl⟩
    funext ⟨i, hi⟩
    rcases hS with rfl | rfl
    · exact (Finset.notMem_empty _ hi).elim
    · have hi2 : i = 2 := Finset.mem_singleton.mp hi
      subst hi2
      exact (hc xy₁).trans (hc xy₂).symm

private theorem e1Vec4_mem_entropicRegion : e1Vec4 ∈ EntropicRegion 4 := by
  let enc : Bool × Bool → Fin 4 → Bool × Bool :=
    fun xy => ![(xy.1, false), (xy.2, false), (false, false), xy]
  let P : PMF (Fin 4 → Bool × Bool) := (PMF.uniformOfFintype (Bool × Bool)).map enc
  refine ⟨fun _ => Bool × Bool, inferInstance, P, ?_⟩
  funext S
  change entropy (((PMF.uniformOfFintype (Bool × Bool)).map enc).map S.restrict) = e1Vec4 S
  rw [PMF.map_comp]
  by_cases h0 : S = ∅ ∨ S = {2}
  · simp only [e1Vec4, e1Nat4, h0, ↓reduceIte, Nat.cast_zero]
    exact uniform_const_entropy_zero enc (false, false) (fun _ => rfl) h0
  · by_cases h1 : S = {0} ∨ S = {1} ∨ S = {0, 2} ∨ S = {1, 2}
    · simp only [e1Vec4, e1Nat4, h0, h1, ↓reduceIte, Nat.cast_one]
      have hd : Function.Injective fun b : Bool => (b, false) := fun _ _ h => congrArg Prod.fst h
      rcases h1 with rfl | rfl | rfl | rfl <;>
        first
        | exact uniform_tuple_entropy_one enc (false, false) (fun _ => rfl) 0 (by simp) (by decide)
            Prod.fst hd (fun _ => rfl) (by decide)
        | exact uniform_tuple_entropy_one enc (false, false) (fun _ => rfl) 1 (by simp) (by decide)
            Prod.snd hd (fun _ => rfl) (by decide)
    · simp only [e1Vec4, e1Nat4, h0, h1, ↓reduceIte, Nat.cast_ofNat]
      refine uniform_pair_entropy_of_inj fun xy₁ xy₂ heq => ?_
      have hcases : (3 : Fin 4) ∈ S ∨ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := by
        clear * - h0 h1
        revert S
        decide
      rcases hcases with h3 | ⟨h0m, h1m⟩
      · exact congrFun heq ⟨3, h3⟩
      · have h0eq : (xy₁.1, false) = (xy₂.1, false) := congrFun heq ⟨0, h0m⟩
        have h1eq : (xy₁.2, false) = (xy₂.2, false) := congrFun heq ⟨1, h1m⟩
        exact Prod.ext (Prod.mk.inj h0eq).1 (Prod.mk.inj h1eq).1

private theorem e2Vec4_mem_entropicRegion : e2Vec4 ∈ EntropicRegion 4 := by
  let enc : Bool × Bool → Fin 4 → Bool := fun xy => ![xy.1, xy.2, false, xor xy.1 xy.2]
  let P : PMF (Fin 4 → Bool) := (PMF.uniformOfFintype (Bool × Bool)).map enc
  refine ⟨fun _ => Bool, inferInstance, P, ?_⟩
  funext S
  change entropy (((PMF.uniformOfFintype (Bool × Bool)).map enc).map S.restrict) = e2Vec4 S
  rw [PMF.map_comp]
  by_cases h0 : S = ∅ ∨ S = {2}
  · simp only [e2Vec4, e2Nat4, h0, ↓reduceIte, Nat.cast_zero]
    exact uniform_const_entropy_zero enc false (fun _ => rfl) h0
  · by_cases h1 : S = {0} ∨ S = {1} ∨ S = {3} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {2, 3}
    · simp only [e2Vec4, e2Nat4, h0, h1, ↓reduceIte, Nat.cast_one]
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact uniform_tuple_entropy_one enc false (fun _ => rfl) 0 (by simp) (by decide)
            Prod.fst Function.injective_id (fun _ => rfl) (by decide)
        | exact uniform_tuple_entropy_one enc false (fun _ => rfl) 1 (by simp) (by decide)
            Prod.snd Function.injective_id (fun _ => rfl) (by decide)
        | exact uniform_tuple_entropy_one enc false (fun _ => rfl) 3 (by simp) (by decide)
            (fun xy => xor xy.1 xy.2) Function.injective_id (fun _ => rfl) (by decide)
    · simp only [e2Vec4, e2Nat4, h0, h1, ↓reduceIte, Nat.cast_ofNat]
      refine uniform_pair_entropy_of_inj ?_
      have hcard : 2 ≤ (S.erase 2).card := by
        clear * - h0 h1
        revert S
        decide
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase 2).card)
      intro xy₁ xy₂ heq
      have h1' := congrFun heq ⟨i, Finset.mem_of_mem_erase hi⟩
      have h2' := congrFun heq ⟨j, Finset.mem_of_mem_erase hj⟩
      have hi2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
      have hj2 : j ≠ 2 := (Finset.mem_erase.mp hj).1
      rcases xy₁ with ⟨a₁, b₁⟩
      rcases xy₂ with ⟨a₂, b₂⟩
      fin_cases i <;> fin_cases j <;> simp [enc] at hi2 hj2 hij h1' h2' ⊢ <;>
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all

private theorem h0Vec4_mem_entropicRegion : h0Vec4 ∈ EntropicRegion 4 :=
  entropicRegion_add_mem e1Vec4_mem_entropicRegion e2Vec4_mem_entropicRegion

private def vamos4Nat (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ then 0 else if S.card = 1 then 2
  else if S.card = 2 then (if S = {0, 1} then 4 else 3) else 4

private theorem vamos4Vec_eq_nat (S : Finset (Fin 4)) : vamos4Vec S = (vamos4Nat S : ℝ) := by
  unfold vamos4Vec vamos4Nat
  split_ifs <;> norm_num

private theorem matusFirstExpr_convex_combo {n : ℕ} (hn : 4 ≤ n) (s : ℕ) (t : ℝ) :
    let h0 := lift4Vec hn h0Vec4
    let g := (1 - t) • h0 + t • vamosVec hn
    let e := Fin.castLE hn
    matusFirstExpr s g {e 0} {e 1} {e 2} {e 3} = 1 - ((s : ℝ) + 1) * t := by
  intro h0 g e
  have hval : ∀ T : Finset (Fin 4), g (T.map ⟨e, Fin.castLE_injective hn⟩) =
      (1 - t) * h0Vec4 T + t * vamos4Vec T := by
    intro T
    have hpre : restrict4 hn (T.map ⟨e, Fin.castLE_injective hn⟩) = T := by
      ext j
      simp only [restrict4, e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
    change (1 - t) * h0Vec4 (restrict4 hn _) + t * vamos4Vec (restrict4 hn _) = _
    rw [hpre]
  have hu : ∀ T₁ T₂ : Finset (Fin 4),
      T₁.map ⟨e, Fin.castLE_injective hn⟩ ∪ T₂.map ⟨e, Fin.castLE_injective hn⟩ =
        (T₁ ∪ T₂).map ⟨e, Fin.castLE_injective hn⟩ := fun T₁ T₂ => (Finset.map_union _ _).symm
  have hs : ∀ i : Fin 4, ({e i} : Finset (Fin n)) = ({i} : Finset (Fin 4)).map
      ⟨e, Fin.castLE_injective hn⟩ := fun i => by simp
  have h0_eval : ∀ T : Finset (Fin 4), h0Vec4 T = (e1Nat4 T : ℝ) + (e2Nat4 T : ℝ) := fun _ => rfl
  unfold matusFirstExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  simp only [hs, hu, hval, h0_eval, vamos4Vec_eq_nat]
  have hv_vals :
      vamos4Nat {0} = 2 ∧ vamos4Nat {1} = 2 ∧ vamos4Nat {2} = 2 ∧ vamos4Nat {3} = 2 ∧
      vamos4Nat ({0} ∪ {1}) = 4 ∧ vamos4Nat ({0} ∪ {2}) = 3 ∧ vamos4Nat ({0} ∪ {3}) = 3 ∧
      vamos4Nat ({1} ∪ {2}) = 3 ∧ vamos4Nat ({1} ∪ {3}) = 3 ∧ vamos4Nat ({2} ∪ {3}) = 3 ∧
      vamos4Nat ({2} ∪ {3} ∪ {0}) = 4 ∧ vamos4Nat ({2} ∪ {3} ∪ {1}) = 4 ∧
      vamos4Nat ({0} ∪ {2} ∪ {3}) = 4 ∧ vamos4Nat ({0} ∪ {3} ∪ {2}) = 4 ∧
      vamos4Nat ({2} ∪ {0}) = 3 ∧ vamos4Nat ({3} ∪ {0}) = 3 ∧ vamos4Nat ({2} ∪ {1}) = 3 ∧
      vamos4Nat ({3} ∪ {1}) = 3 ∧ vamos4Nat ({3} ∪ {2}) = 3 := by decide
  have he1_vals :
      e1Nat4 {0} = 1 ∧ e1Nat4 {1} = 1 ∧ e1Nat4 {2} = 0 ∧ e1Nat4 {3} = 2 ∧
      e1Nat4 ({0} ∪ {1}) = 2 ∧ e1Nat4 ({0} ∪ {2}) = 1 ∧ e1Nat4 ({0} ∪ {3}) = 2 ∧
      e1Nat4 ({1} ∪ {2}) = 1 ∧ e1Nat4 ({1} ∪ {3}) = 2 ∧ e1Nat4 ({2} ∪ {3}) = 2 ∧
      e1Nat4 ({2} ∪ {3} ∪ {0}) = 2 ∧ e1Nat4 ({2} ∪ {3} ∪ {1}) = 2 ∧
      e1Nat4 ({0} ∪ {2} ∪ {3}) = 2 ∧ e1Nat4 ({0} ∪ {3} ∪ {2}) = 2 ∧
      e1Nat4 ({2} ∪ {0}) = 1 ∧ e1Nat4 ({3} ∪ {0}) = 2 ∧ e1Nat4 ({2} ∪ {1}) = 1 ∧
      e1Nat4 ({3} ∪ {1}) = 2 ∧ e1Nat4 ({3} ∪ {2}) = 2 := by decide
  have he2_vals :
      e2Nat4 {0} = 1 ∧ e2Nat4 {1} = 1 ∧ e2Nat4 {2} = 0 ∧ e2Nat4 {3} = 1 ∧
      e2Nat4 ({0} ∪ {1}) = 2 ∧ e2Nat4 ({0} ∪ {2}) = 1 ∧ e2Nat4 ({0} ∪ {3}) = 2 ∧
      e2Nat4 ({1} ∪ {2}) = 1 ∧ e2Nat4 ({1} ∪ {3}) = 2 ∧ e2Nat4 ({2} ∪ {3}) = 1 ∧
      e2Nat4 ({2} ∪ {3} ∪ {0}) = 2 ∧ e2Nat4 ({2} ∪ {3} ∪ {1}) = 2 ∧
      e2Nat4 ({0} ∪ {2} ∪ {3}) = 2 ∧ e2Nat4 ({0} ∪ {3} ∪ {2}) = 2 ∧
      e2Nat4 ({2} ∪ {0}) = 1 ∧ e2Nat4 ({3} ∪ {0}) = 2 ∧ e2Nat4 ({2} ∪ {1}) = 1 ∧
      e2Nat4 ({3} ∪ {1}) = 2 ∧ e2Nat4 ({3} ∪ {2}) = 1 := by decide
  simp only [hv_vals, he1_vals, he2_vals]
  norm_num
  ring

private theorem convex_combo_not_mem_almostEntropic {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    (1 - t) • lift4Vec hn h0Vec4 + t • vamosVec hn ∉ AlmostEntropicCone n := by
  intro hmem
  let s : ℕ := Nat.floor (1 / t) + 1
  have hs : 1 / t < (s : ℝ) := by
    dsimp [s]
    push_cast
    exact Nat.lt_floor_add_one (1 / t)
  have hst : 1 < (s : ℝ) * t := (div_lt_iff₀ ht).mp hs
  have hge := matusFirst_ineq_almostEntropic s hmem
    {Fin.castLE hn 0} {Fin.castLE hn 1} {Fin.castLE hn 2} {Fin.castLE hn 3}
  rw [matusFirstExpr_convex_combo hn s t] at hge
  linarith

private theorem isPolymatroid_lift4Vec {n : ℕ} (hn : 4 ≤ n) {h : Finset (Fin 4) → ℝ}
    (hh : IsPolymatroid h) : IsPolymatroid (lift4Vec hn h) where
  empty_eq := by
    have h0 : restrict4 hn (∅ : Finset (Fin n)) = ∅ := by ext j; simp [restrict4]
    change h (restrict4 hn ∅) = 0
    rw [h0]
    exact hh.empty_eq
  mono := fun {S T} hST => hh.mono fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hST (Finset.mem_filter.mp hj).2⟩
  submod := fun S T => by
    have hu : restrict4 hn (S ∪ T) = restrict4 hn S ∪ restrict4 hn T := by
      ext j; simp [restrict4]
    have hi : restrict4 hn (S ∩ T) = restrict4 hn S ∩ restrict4 hn T := by
      ext j; simp [restrict4]
    change h (restrict4 hn (S ∪ T)) + h (restrict4 hn (S ∩ T)) ≤
      h (restrict4 hn S) + h (restrict4 hn T)
    rw [hu, hi]
    exact hh.submod _ _

/-! ### Section 3: Exact Entropies and Asymptotics of `(X, Y, X ∧ Y, X ∨ Y)` -/

private noncomputable def bernPairPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Bool × Bool) :=
  (bernoulliPMF p hp0 hp1).bind fun x => (bernoulliPMF p hp0 hp1).map (x, ·)

private def pairWeight (p : ℝ) (xy : Bool × Bool) : ℝ :=
  (if xy.1 then p else 1 - p) * (if xy.2 then p else 1 - p)

private theorem pairWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (xy : Bool × Bool) :
    0 ≤ pairWeight p xy := by
  rcases xy with ⟨x, y⟩
  cases x <;> cases y <;> simp only [pairWeight, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

private theorem bernPairPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (xy : Bool × Bool) :
    bernPairPMF p hp0 hp1 xy = ENNReal.ofReal (pairWeight p xy) := by
  rcases xy with ⟨x, y⟩
  simp only [bernPairPMF, pairWeight, PMF.bind_apply, PMF.map_apply, bernoulliPMF,
    PMF.ofFintype_apply, tsum_fintype, Fintype.sum_bool, Prod.mk.injEq]
  cases x <;> cases y <;> simp [ENNReal.ofReal_mul, hp0, sub_nonneg.mpr hp1]

private def andOrTuple (xy : Bool × Bool) : Fin 4 → Bool :=
  ![xy.1, xy.2, xy.1 && xy.2, xy.1 || xy.2]

private noncomputable def bernAndOrPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 4 → Bool) :=
  (bernPairPMF p hp0 hp1).map andOrTuple

private theorem entropy_bernPair_map_bool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {β : Type} [Finite β] {f : Bool × Bool → β} {g : Bool → β} (hg : Function.Injective g)
    {b : Bool × Bool → Bool} (hfg : ∀ xy, f xy = g (b xy)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (htrue : (∑ xy : Bool × Bool, if b xy = true then pairWeight p xy else 0) = q) :
    entropy ((bernPairPMF p hp0 hp1).map f) = binEnt q := by
  have hcomp : (bernPairPMF p hp0 hp1).map f = ((bernPairPMF p hp0 hp1).map b).map g := by
    rw [PMF.map_comp]
    congr 1
    funext xy
    exact hfg xy
  have hsum_all : (∑ xy : Bool × Bool, pairWeight p xy) = 1 := by
    simp only [pairWeight, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  have hmap : (bernPairPMF p hp0 hp1).map b = bernoulliPMF q hq0 hq1 := by
    ext t
    simp only [PMF.map_apply, bernPairPMF_apply, bernoulliPMF, PMF.ofFintype_apply, tsum_fintype]
    have hterm : ∀ xy : Bool × Bool,
        (if t = b xy then ENNReal.ofReal (pairWeight p xy) else 0) =
        ENNReal.ofReal (if t = b xy then pairWeight p xy else 0) := fun xy => by
      by_cases h : t = b xy <;> simp [h]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xy _ => by
      by_cases h : t = b xy
      · simp [h, pairWeight_nonneg hp0 hp1]
      · simp [h])]
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      have hpart : (∑ xy : Bool × Bool, if b xy = true then pairWeight p xy else 0) +
          (∑ xy : Bool × Bool, if false = b xy then pairWeight p xy else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hsum_all]
        refine Finset.sum_congr rfl fun xy _ => ?_
        cases b xy <;> simp
      linarith
    · simp only [↓reduceIte]
      congr 1
      simpa only [eq_comm (a := true)] using htrue
  rw [hcomp, hmap, entropy_map_of_injective _ hg, entropy_bernoulliPMF]

private theorem entropy_bernPair_map_fin3 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {β : Type} [Finite β] {f : Bool × Bool → β} {g : Fin 3 → β} (hg : Function.Injective g)
    {c : Bool × Bool → Fin 3} (hfg : ∀ xy, f xy = g (c xy))
    (w0 w1 w2 : ℝ)
    (h0 : (∑ xy : Bool × Bool, if c xy = 0 then pairWeight p xy else 0) = w0)
    (h1 : (∑ xy : Bool × Bool, if c xy = 1 then pairWeight p xy else 0) = w1)
    (h2 : (∑ xy : Bool × Bool, if c xy = 2 then pairWeight p xy else 0) = w2) :
    entropy ((bernPairPMF p hp0 hp1).map f) =
      (Real.negMulLog w0 + Real.negMulLog w1 + Real.negMulLog w2) / Real.log 2 := by
  have hcomp : (bernPairPMF p hp0 hp1).map f = ((bernPairPMF p hp0 hp1).map c).map g := by
    rw [PMF.map_comp]
    congr 1
    funext xy
    exact hfg xy
  have happly : ∀ k : Fin 3,
      ((bernPairPMF p hp0 hp1).map c k).toReal =
        ∑ xy : Bool × Bool, if c xy = k then pairWeight p xy else 0 := by
    intro k
    simp only [PMF.map_apply, bernPairPMF_apply, tsum_fintype]
    have hterm : ∀ xy : Bool × Bool,
        (if k = c xy then ENNReal.ofReal (pairWeight p xy) else 0) =
        ENNReal.ofReal (if c xy = k then pairWeight p xy else 0) := fun xy => by
      by_cases hck : c xy = k
      · simp [hck]
      · simp [Ne.symm hck, hck]
    simp_rw [hterm]
    have hnn : ∀ xy : Bool × Bool, 0 ≤ if c xy = k then pairWeight p xy else 0 := fun xy => by
      by_cases hck : c xy = k
      · simp [hck, pairWeight_nonneg hp0 hp1]
      · simp [hck]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xy _ => hnn xy),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun xy _ => hnn xy)]
  rw [hcomp, entropy_map_of_injective _ hg, entropy_eq_sum, Fin.sum_univ_three,
    happly 0, happly 1, happly 2, h0, h1, h2]

private def bernAndOrTag (S : Finset (Fin 4)) : Fin 8 :=
  if S = ∅ then 0
  else if S = {0} ∨ S = {1} then 1
  else if S = {2} then 2
  else if S = {3} then 3
  else if S = {0, 2} ∨ S = {1, 2} then 4
  else if S = {0, 3} ∨ S = {1, 3} then 5
  else if S = {2, 3} then 6
  else 7

private noncomputable def bernAndOrEnt (p : ℝ) (S : Finset (Fin 4)) : ℝ :=
  match bernAndOrTag S with
  | 0 => 0
  | 1 => binEnt p
  | 2 => binEnt (p ^ 2)
  | 3 => binEnt (2 * p - p ^ 2)
  | 4 => (1 + p) * binEnt p
  | 5 => (2 - p) * binEnt p
  | 6 => 2 * binEnt p - 2 * p * (1 - p)
  | 7 => 2 * binEnt p

private theorem entVec_bernAndOr_singletons {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Fin 4)} (hS : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3}) :
    entVec (bernAndOrPMF p hp0 hp1) S = bernAndOrEnt p S := by
  have hcomp : entVec (bernAndOrPMF p hp0 hp1) S =
      entropy ((bernPairPMF p hp0 hp1).map (S.restrict ∘ andOrTuple)) := by
    unfold entVec bernAndOrPMF
    rw [PMF.map_comp]
  rw [hcomp]
  have hsingle : ∀ (k : Fin 4) (b : Bool × Bool → Bool) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      (∀ xy, andOrTuple xy k = b xy) →
      (∑ xy : Bool × Bool, if b xy = true then pairWeight p xy else 0) = q →
      entropy ((bernPairPMF p hp0 hp1).map (({k} : Finset (Fin 4)).restrict ∘ andOrTuple)) =
        binEnt q := by
    intro k b q hq0 hq1 hbk hq
    exact entropy_bernPair_map_bool hp0 hp1
      (g := fun t _ => t) (fun _ _ h => congrFun h ⟨k, Finset.mem_singleton_self k⟩)
      (b := b) (fun xy => funext fun ⟨i, hi⟩ => by
        have hik : i = k := Finset.mem_singleton.mp hi
        subst hik
        exact hbk xy) hq0 hq1 hq
  rcases hS with rfl | rfl | rfl | rfl
  · rw [show bernAndOrEnt p {0} = binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {0} = 1 by decide]]
    exact hsingle 0 Prod.fst p hp0 hp1 (fun _ => rfl) (by
      simp only [pairWeight, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]; ring)
  · rw [show bernAndOrEnt p {1} = binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {1} = 1 by decide]]
    exact hsingle 1 Prod.snd p hp0 hp1 (fun _ => rfl) (by
      simp only [pairWeight, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]; ring)
  · rw [show bernAndOrEnt p {2} = binEnt (p ^ 2) by
      unfold bernAndOrEnt; rw [show bernAndOrTag {2} = 2 by decide]]
    exact hsingle 2 (fun xy => xy.1 && xy.2) (p ^ 2) (sq_nonneg p) (by nlinarith) (fun _ => rfl)
      (by simp only [pairWeight, Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_and,
        Bool.false_and, ↓reduceIte, Bool.false_eq_true]; ring)
  · rw [show bernAndOrEnt p {3} = binEnt (2 * p - p ^ 2) by
      unfold bernAndOrEnt; rw [show bernAndOrTag {3} = 3 by decide]]
    exact hsingle 3 (fun xy => xy.1 || xy.2) (2 * p - p ^ 2) (by nlinarith) (by nlinarith)
      (fun _ => rfl) (by simp only [pairWeight, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true]; ring)

private theorem entropy_bernPair_pair_fin3 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : Fin 4) (hab : a ≠ b) (c : Bool × Bool → Fin 3) (g0 g1 : Fin 3 → Bool)
    (hfg : ∀ xy, andOrTuple xy a = g0 (c xy) ∧ andOrTuple xy b = g1 (c xy))
    (hg : Function.Injective fun k => (g0 k, g1 k)) (w0 w1 w2 : ℝ)
    (h0 : (∑ xy : Bool × Bool, if c xy = 0 then pairWeight p xy else 0) = w0)
    (h1 : (∑ xy : Bool × Bool, if c xy = 1 then pairWeight p xy else 0) = w1)
    (h2 : (∑ xy : Bool × Bool, if c xy = 2 then pairWeight p xy else 0) = w2) :
    entVec (bernAndOrPMF p hp0 hp1) {a, b} =
      (Real.negMulLog w0 + Real.negMulLog w1 + Real.negMulLog w2) / Real.log 2 := by
  unfold entVec bernAndOrPMF
  rw [PMF.map_comp]
  exact entropy_bernPair_map_fin3 hp0 hp1
    (f := ({a, b} : Finset (Fin 4)).restrict ∘ andOrTuple)
    (g := fun k ⟨i, _⟩ => if i = a then g0 k else g1 k)
    (fun k₁ k₂ heq => hg (Prod.ext
      (by simpa using congrFun heq ⟨a, by simp⟩)
      (by simpa [hab.symm] using congrFun heq ⟨b, by simp⟩)))
    (c := c)
    (fun xy => funext fun ⟨i, hi⟩ => by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp [(hfg xy).1]
      · have hib : i = b := Finset.mem_singleton.mp hi'
        subst hib
        simp [hab.symm, (hfg xy).2]) w0 w1 w2 h0 h1 h2

private theorem entVec_bernAndOr_pairs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Fin 4)} (hS : S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 3} ∨ S = {1, 3} ∨ S = {2, 3}) :
    entVec (bernAndOrPMF p hp0 hp1) S = bernAndOrEnt p S := by
  have hpair_id1 : (Real.negMulLog (1 - p) + Real.negMulLog (p * (1 - p)) +
      Real.negMulLog (p * p)) / Real.log 2 = (1 + p) * binEnt p := by
    unfold binEnt; rw [Real.negMulLog_mul, Real.negMulLog_mul]; ring
  have hpair_id2 : (Real.negMulLog p + Real.negMulLog ((1 - p) * p) +
      Real.negMulLog ((1 - p) * (1 - p))) / Real.log 2 = (2 - p) * binEnt p := by
    unfold binEnt; rw [Real.negMulLog_mul, Real.negMulLog_mul]; ring
  have hpair_id3 : (Real.negMulLog ((1 - p) * (1 - p)) + Real.negMulLog (2 * (p * (1 - p))) +
      Real.negMulLog (p * p)) / Real.log 2 = 2 * binEnt p - 2 * p * (1 - p) := by
    unfold binEnt
    rw [Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show Real.negMulLog 2 = -(2 * Real.log 2) by simp [Real.negMulLog]]
    field_simp [hlog2]; ring
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · rw [show bernAndOrEnt p {0, 2} = (1 + p) * binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {0, 2} = 4 by decide]]
    rw [entropy_bernPair_pair_fin3 hp0 hp1 0 2 (by decide)
      (fun xy => if !xy.1 then 0 else if !xy.2 then 1 else 2)
      ![false, true, true] ![false, false, true] (by decide) (by decide)
      (1 - p) (p * (1 - p)) (p * p)
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type])
      (by simp [pairWeight, Fintype.sum_prod_type]), hpair_id1]
  · rw [show bernAndOrEnt p {1, 2} = (1 + p) * binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {1, 2} = 4 by decide]]
    rw [entropy_bernPair_pair_fin3 hp0 hp1 1 2 (by decide)
      (fun xy => if !xy.2 then 0 else if !xy.1 then 1 else 2)
      ![false, true, true] ![false, false, true] (by decide) (by decide)
      (1 - p) (p * (1 - p)) (p * p)
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type]), hpair_id1]
  · rw [show bernAndOrEnt p {0, 3} = (2 - p) * binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {0, 3} = 5 by decide]]
    rw [entropy_bernPair_pair_fin3 hp0 hp1 0 3 (by decide)
      (fun xy => if xy.1 then 0 else if xy.2 then 1 else 2)
      ![true, false, false] ![true, true, false] (by decide) (by decide)
      p ((1 - p) * p) ((1 - p) * (1 - p))
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type])
      (by simp [pairWeight, Fintype.sum_prod_type]), hpair_id2]
  · rw [show bernAndOrEnt p {1, 3} = (2 - p) * binEnt p by
      unfold bernAndOrEnt; rw [show bernAndOrTag {1, 3} = 5 by decide]]
    rw [entropy_bernPair_pair_fin3 hp0 hp1 1 3 (by decide)
      (fun xy => if xy.2 then 0 else if xy.1 then 1 else 2)
      ![true, false, false] ![true, true, false] (by decide) (by decide)
      p ((1 - p) * p) ((1 - p) * (1 - p))
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type]), hpair_id2]
  · rw [show bernAndOrEnt p {2, 3} = 2 * binEnt p - 2 * p * (1 - p) by
      unfold bernAndOrEnt; rw [show bernAndOrTag {2, 3} = 6 by decide]]
    rw [entropy_bernPair_pair_fin3 hp0 hp1 2 3 (by decide)
      (fun xy => if !(xy.1 || xy.2) then 0 else if !(xy.1 && xy.2) then 1 else 2)
      ![false, false, true] ![false, true, true] (by decide) (by decide)
      ((1 - p) * (1 - p)) (2 * (p * (1 - p))) (p * p)
      (by simp [pairWeight, Fintype.sum_prod_type])
      (by simp [pairWeight, Fintype.sum_prod_type]; ring)
      (by simp [pairWeight, Fintype.sum_prod_type]), hpair_id3]

private theorem entVec_bernAndOrPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entVec (bernAndOrPMF p hp0 hp1) = bernAndOrEnt p := by
  funext S
  by_cases hE : S = ∅
  · subst hE
    rw [show bernAndOrEnt p ∅ = 0 by
      unfold bernAndOrEnt; rw [show bernAndOrTag ∅ = 0 by decide]]
    exact entVec_empty _
  · by_cases h1 : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3}
    · exact entVec_bernAndOr_singletons hp0 hp1 h1
    · by_cases h2 : S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 3} ∨ S = {1, 3} ∨ S = {2, 3}
      · exact entVec_bernAndOr_pairs hp0 hp1 h2
      · have hinj : Function.Injective (S.restrict ∘ andOrTuple) := by
          clear * - hE h1 h2
          revert S
          decide
        have htag : bernAndOrTag S = 7 := by
          clear * - hE h1 h2
          revert S
          decide
        have hval : bernAndOrEnt p S = 2 * binEnt p := by
          unfold bernAndOrEnt
          rw [htag]
        rw [hval, entVec, bernAndOrPMF, PMF.map_comp, entropy_map_of_injective _ hinj,
          bernPairPMF, entropy_prod, entropy_bernoulliPMF]
        ring

private theorem bernAndOrEnt_mem_entropicRegion {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernAndOrEnt p ∈ EntropicRegion 4 :=
  ⟨fun _ => Bool, inferInstance, bernAndOrPMF p hp0 hp1, entVec_bernAndOrPMF hp0 hp1⟩

/-! ### Section 4: Asymptotic Convergence of the Residual to `vamos4Vec - h0Vec4` -/

private noncomputable def residual4 (p : ℝ) : Finset (Fin 4) → ℝ :=
  bernAndOrEnt p - ((binEnt p - 2 * p * (1 - p)) • e1Vec4 + (2 * p * (1 - p)) • e2Vec4)

private noncomputable def pSeq (k : ℕ) : ℝ := ((k : ℝ) + 3)⁻¹

private theorem pSeq_pos (k : ℕ) : 0 < pSeq k := by
  unfold pSeq; positivity

private theorem pSeq_lt_one (k : ℕ) : pSeq k < 1 := by
  unfold pSeq
  rw [inv_lt_one_iff₀]
  right
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem tendsto_pSeq_zero : Tendsto pSeq atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private theorem tendsto_log_inv_pSeq : Tendsto (fun k => Real.log (1 / pSeq k)) atTop atTop := by
  have h : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  refine h.congr fun k => ?_
  simp [pSeq]

private theorem tendsto_log_one_sub_div {u : ℕ → ℝ} (hu0 : Tendsto u atTop (nhds 0))
    (hupos : ∀ k, 0 < u k) :
    Tendsto (fun k => Real.log (1 - u k) / u k) atTop (nhds (-1)) := by
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    simpa only [sub_zero, div_one] using h1.log (by norm_num)
  have hslope := hd.tendsto_slope_zero
  have hu_nhds : Tendsto u atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0
      (Eventually.of_forall fun k => (hupos k).ne')
  refine (hslope.comp hu_nhds).congr fun k => ?_
  simp only [Function.comp_def, smul_eq_mul, zero_add, sub_zero, Real.log_one, div_eq_inv_mul]

private theorem tendsto_binEnt_pow_div_scale (d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun k => binEnt (pSeq k ^ d) / (pSeq k ^ d * Real.logb 2 (1 / pSeq k)))
      atTop (nhds (d : ℝ)) := by
  have hpd_zero : Tendsto (fun k => pSeq k ^ d) atTop (nhds 0) := by
    simpa only [zero_pow hd] using tendsto_pSeq_zero.pow d
  have hnum : Tendsto (fun k => -(1 - pSeq k ^ d) * (Real.log (1 - pSeq k ^ d) / pSeq k ^ d))
      atTop (nhds 1) := by
    simpa only [sub_zero, mul_neg, mul_one, neg_neg] using
      (tendsto_const_nhds.sub hpd_zero).neg.mul
        (tendsto_log_one_sub_div hpd_zero fun k => pow_pos (pSeq_pos k) d)
  have htail := hnum.div_atTop tendsto_log_inv_pSeq
  have hsum : Tendsto (fun k =>
      (d : ℝ) + -(1 - pSeq k ^ d) * (Real.log (1 - pSeq k ^ d) / pSeq k ^ d) /
        Real.log (1 / pSeq k))
      atTop (nhds (d : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (d : ℝ))).add htail
  refine hsum.congr fun k => ?_
  have hpk : pSeq k ^ d ≠ 0 := (pow_pos (pSeq_pos k) d).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogp : Real.log (1 / pSeq k) ≠ 0 :=
    (Real.log_pos ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k))).ne'
  have hneg : -Real.log (pSeq k) = Real.log (1 / pSeq k) := by rw [one_div, Real.log_inv]
  unfold binEnt Real.negMulLog Real.logb
  rw [Real.log_pow]
  field_simp [hpk, hlog2, hlogp]
  rw [← hneg]
  ring

private theorem tendsto_binEnt_div_plog :
    Tendsto (fun k => binEnt (pSeq k) / (pSeq k * Real.logb 2 (1 / pSeq k))) atTop (nhds 1) := by
  simpa only [pow_one, Nat.cast_one] using tendsto_binEnt_pow_div_scale 1 one_ne_zero

private theorem tendsto_binEnt_sq_div_scale :
    Tendsto (fun k => binEnt (pSeq k ^ 2) / (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)))
      atTop (nhds 2) := by
  simpa only [Nat.cast_ofNat] using tendsto_binEnt_pow_div_scale 2 two_ne_zero

private theorem tendsto_rD_div_scale :
    Tendsto (fun k =>
      (binEnt (2 * pSeq k - pSeq k ^ 2) - (2 * binEnt (pSeq k) - 2 * pSeq k * (1 - pSeq k))) /
        (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k))) atTop (nhds (-1)) := by
  have hhalf_zero : Tendsto (fun k => pSeq k / 2) atTop (nhds 0) := by
    simpa only [zero_div] using tendsto_pSeq_zero.div_const 2
  have h1 := tendsto_log_one_sub_div hhalf_zero fun k => by linarith [pSeq_pos k]
  have h2 := tendsto_log_one_sub_div tendsto_pSeq_zero pSeq_pos
  have hnum : Tendsto (fun k =>
      (-Real.log 2 - ((2 - pSeq k) / 2) * (Real.log (1 - pSeq k / 2) / (pSeq k / 2)) +
        2 * (1 - pSeq k) * (Real.log (1 - pSeq k) / pSeq k))) atTop
      (nhds (-Real.log 2 - ((2 - 0) / 2) * (-1) + 2 * (1 - 0) * (-1))) :=
    (tendsto_const_nhds.sub
      (((tendsto_const_nhds.sub tendsto_pSeq_zero).div_const 2).mul h1)).add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_pSeq_zero)).mul h2)
  have htail := hnum.div_atTop tendsto_log_inv_pSeq
  have hsum : Tendsto (fun k =>
      -1 + (-Real.log 2 - ((2 - pSeq k) / 2) * (Real.log (1 - pSeq k / 2) / (pSeq k / 2)) +
        2 * (1 - pSeq k) * (Real.log (1 - pSeq k) / pSeq k)) / Real.log (1 / pSeq k))
      atTop (nhds (-1)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).add htail
  refine hsum.congr fun k => ?_
  have hpk : 0 < pSeq k := pSeq_pos k
  have h1mhalf : 0 < 1 - pSeq k / 2 := by linarith [pSeq_lt_one k]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogp : Real.log (1 / pSeq k) ≠ 0 :=
    (Real.log_pos ((one_lt_div hpk).mpr (pSeq_lt_one k))).ne'
  have hlog_prod : Real.log (2 * pSeq k - pSeq k ^ 2) =
      Real.log (pSeq k) + Real.log 2 + Real.log (1 - pSeq k / 2) := by
    have hfac : 2 * pSeq k - pSeq k ^ 2 = pSeq k * (2 * (1 - pSeq k / 2)) := by ring
    rw [hfac, Real.log_mul hpk.ne' (by positivity), Real.log_mul (by norm_num) h1mhalf.ne']
    ring
  have hlog_sq : Real.log (1 - (2 * pSeq k - pSeq k ^ 2)) = 2 * Real.log (1 - pSeq k) := by
    have hfac : 1 - (2 * pSeq k - pSeq k ^ 2) = (1 - pSeq k) ^ 2 := by ring
    rw [hfac, Real.log_pow]
    norm_num
  have hneg : -Real.log (pSeq k) = Real.log (1 / pSeq k) := by rw [one_div, Real.log_inv]
  unfold binEnt Real.negMulLog Real.logb
  rw [hlog_prod, hlog_sq]
  field_simp [hpk.ne', hlog2, hlogp]
  rw [← hneg]
  ring

private theorem residual4_zero_of_other {S : Finset (Fin 4)}
    (hS : S ≠ {2} ∧ S ≠ {3} ∧ S ≠ {0, 2} ∧ S ≠ {1, 2} ∧ S ≠ {0, 3} ∧ S ≠ {1, 3}) (p : ℝ) :
    residual4 p S = 0 ∧ vVec4 S = 0 := by
  have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} ∨ S = {2, 3} ∨ S = {0, 1, 2} ∨
      S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
    clear * - hS
    revert S
    decide
  constructor
  · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      try (rw [show bernAndOrTag _ = 0 by decide])
      try (rw [show bernAndOrTag _ = 1 by decide])
      try (rw [show bernAndOrTag _ = 6 by decide])
      try (rw [show bernAndOrTag _ = 7 by decide])
      try (rw [show e1Nat4 _ = 0 by decide, show e2Nat4 _ = 0 by decide])
      try (rw [show e1Nat4 _ = 1 by decide, show e2Nat4 _ = 1 by decide])
      try (rw [show e1Nat4 _ = 2 by decide, show e2Nat4 _ = 1 by decide])
      try (rw [show e1Nat4 _ = 2 by decide, show e2Nat4 _ = 2 by decide])
      push_cast
      ring
  · have hnat : vamos4Nat S = e1Nat4 S + e2Nat4 S := by
      clear * - hcases
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    change vamos4Vec S - ((e1Nat4 S : ℝ) + (e2Nat4 S : ℝ)) = 0
    rw [vamos4Vec_eq_nat, hnat]
    push_cast
    ring

private theorem residual4_pair2 {S : Finset (Fin 4)} (hS : S = {0, 2} ∨ S = {1, 2}) :
    vVec4 S = 1 ∧ ∀ p, residual4 p S = p * binEnt p := by
  constructor
  · rcases hS with rfl | rfl <;>
      (change vamos4Vec _ - ((e1Nat4 _ : ℝ) + (e2Nat4 _ : ℝ)) = 1
       rw [vamos4Vec_eq_nat, show vamos4Nat _ = 3 by decide,
         show e1Nat4 _ = 1 by decide, show e2Nat4 _ = 1 by decide]; norm_num)
  · intro p
    rcases hS with rfl | rfl <;>
      (dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
         Pi.smul_apply, smul_eq_mul]
       rw [show bernAndOrTag _ = 4 by decide,
         show e1Nat4 _ = 1 by decide, show e2Nat4 _ = 1 by decide]
       push_cast; ring)

private theorem residual4_pair3 {S : Finset (Fin 4)} (hS : S = {0, 3} ∨ S = {1, 3}) :
    vVec4 S = -1 ∧ ∀ p, residual4 p S = -(p * binEnt p) := by
  constructor
  · rcases hS with rfl | rfl <;>
      (change vamos4Vec _ - ((e1Nat4 _ : ℝ) + (e2Nat4 _ : ℝ)) = -1
       rw [vamos4Vec_eq_nat, show vamos4Nat _ = 3 by decide,
         show e1Nat4 _ = 2 by decide, show e2Nat4 _ = 2 by decide]; norm_num)
  · intro p
    rcases hS with rfl | rfl <;>
      (dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
         Pi.smul_apply, smul_eq_mul]
       rw [show bernAndOrTag _ = 5 by decide,
         show e1Nat4 _ = 2 by decide, show e2Nat4 _ = 2 by decide]
       push_cast; ring)

private theorem tendsto_residual4_div_scale (S : Finset (Fin 4)) :
    Tendsto (fun k => residual4 (pSeq k) S / (pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)))
      atTop (nhds (vVec4 S)) := by
  have hlogb_ne : ∀ k, Real.logb 2 (1 / pSeq k) ≠ 0 := fun k =>
    (Real.logb_pos (by norm_num) ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k))).ne'
  by_cases hC : S = {2}
  · subst hC
    rw [show vVec4 {2} = 2 by
      change vamos4Vec {2} - ((e1Nat4 {2} : ℝ) + (e2Nat4 {2} : ℝ)) = 2
      rw [vamos4Vec_eq_nat, show vamos4Nat {2} = 2 by decide,
        show e1Nat4 {2} = 0 by decide, show e2Nat4 {2} = 0 by decide]; norm_num]
    refine tendsto_binEnt_sq_div_scale.congr fun k => congrArg (· / _) ?_
    dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [show bernAndOrTag {2} = 2 by decide,
      show e1Nat4 {2} = 0 by decide, show e2Nat4 {2} = 0 by decide]
    norm_num
  · by_cases hD : S = {3}
    · subst hD
      rw [show vVec4 {3} = -1 by
        change vamos4Vec {3} - ((e1Nat4 {3} : ℝ) + (e2Nat4 {3} : ℝ)) = -1
        rw [vamos4Vec_eq_nat, show vamos4Nat {3} = 2 by decide,
          show e1Nat4 {3} = 2 by decide, show e2Nat4 {3} = 1 by decide]; norm_num]
      refine tendsto_rD_div_scale.congr fun k => congrArg (· / _) ?_
      dsimp only [residual4, bernAndOrEnt, e1Vec4, e2Vec4, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [show bernAndOrTag {3} = 3 by decide,
        show e1Nat4 {3} = 2 by decide, show e2Nat4 {3} = 1 by decide]
      norm_num; ring
    · by_cases hAC : S = {0, 2} ∨ S = {1, 2}
      · have hval := residual4_pair2 hAC
        rw [hval.1]
        refine tendsto_binEnt_div_plog.congr fun k => ?_
        rw [hval.2 (pSeq k)]
        field_simp [(pSeq_pos k).ne', hlogb_ne k]
      · by_cases hAD : S = {0, 3} ∨ S = {1, 3}
        · have hval := residual4_pair3 hAD
          rw [hval.1]
          refine tendsto_binEnt_div_plog.neg.congr fun k => ?_
          rw [hval.2 (pSeq k)]
          field_simp [(pSeq_pos k).ne', hlogb_ne k]
        · push Not at hAC hAD
          have h0 := residual4_zero_of_other ⟨hC, hD, hAC.1, hAC.2, hAD.1, hAD.2⟩
          simp only [fun k => (h0 (pSeq k)).1, zero_div, (h0 0).2]
          exact tendsto_const_nhds

/-! ### Section 5: Non-Polyhedrality Theorems for All `n ≥ 4` -/

private theorem linearMap_eq_sum_single {n : ℕ} (L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (f : Finset (Fin n) → ℝ) :
    L f = ∑ S : Finset (Fin n), f S * L (Pi.single S 1) := by
  have hf : f = ∑ S : Finset (Fin n), f S • Pi.single S (1 : ℝ) := by
    funext T
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hf]
  rw [map_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [map_smul, smul_eq_mul]

private theorem linearMap_continuous {n : ℕ} (L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) :
    Continuous L := by
  have hfun : (L : (Finset (Fin n) → ℝ) → ℝ) =
      fun f => ∑ S : Finset (Fin n), f S * L (Pi.single S 1) :=
    funext (linearMap_eq_sum_single L)
  rw [hfun]
  have hsum : ∀ s : Finset (Finset (Fin n)),
      Continuous fun f : Finset (Fin n) → ℝ => ∑ S ∈ s, f S * L (Pi.single S 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact Continuous.add (Continuous.mul (continuous_apply a) continuous_const) ih
  exact hsum Finset.univ

private theorem linear_nonneg_on_vamos_sub_h0 {n : ℕ} (hn : 4 ≤ n)
    (L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ h ∈ EntropicRegion n, 0 ≤ L h)
    (hL0 : L (lift4Vec hn h0Vec4) = 0) :
    0 ≤ L (lift4Vec hn vVec4) := by
  have he1_nn : 0 ≤ L (lift4Vec hn e1Vec4) :=
    hL _ (lift4Vec_mem_entropicRegion hn e1Vec4_mem_entropicRegion)
  have he2_nn : 0 ≤ L (lift4Vec hn e2Vec4) :=
    hL _ (lift4Vec_mem_entropicRegion hn e2Vec4_mem_entropicRegion)
  have hsum0 : L (lift4Vec hn e1Vec4) + L (lift4Vec hn e2Vec4) = 0 := by
    rw [← map_add]
    exact hL0
  have he1_0 : L (lift4Vec hn e1Vec4) = 0 := by linarith
  have he2_0 : L (lift4Vec hn e2Vec4) = 0 := by linarith
  let scale : ℕ → ℝ := fun k => pSeq k ^ 2 * Real.logb 2 (1 / pSeq k)
  have hscale_pos : ∀ k, 0 < scale k := fun k =>
    mul_pos (sq_pos_of_pos (pSeq_pos k))
      (Real.logb_pos (by norm_num) ((one_lt_div (pSeq_pos k)).mpr (pSeq_lt_one k)))
  have hL_nn : ∀ k, 0 ≤ L ((scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k))) := by
    intro k
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (hscale_pos k).le) ?_
    have hres : lift4Vec hn (residual4 (pSeq k)) =
        lift4Vec hn (bernAndOrEnt (pSeq k)) -
          ((binEnt (pSeq k) - 2 * pSeq k * (1 - pSeq k)) • lift4Vec hn e1Vec4 +
            (2 * pSeq k * (1 - pSeq k)) • lift4Vec hn e2Vec4) := rfl
    rw [hres, map_sub, map_add, map_smul, map_smul, he1_0, he2_0]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero]
    exact hL _ (lift4Vec_mem_entropicRegion hn
      (bernAndOrEnt_mem_entropicRegion (pSeq_pos k).le (pSeq_lt_one k).le))
  have hL_lim : Tendsto (fun k => L ((scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k))))
      atTop (nhds (L (lift4Vec hn vVec4))) := by
    rw [linearMap_eq_sum_single L (lift4Vec hn vVec4)]
    have hsum : ∀ s : Finset (Finset (Fin n)), Tendsto (fun k =>
        ∑ S ∈ s, ((scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k))) S * L (Pi.single S 1))
        atTop (nhds (∑ S ∈ s, lift4Vec hn vVec4 S * L (Pi.single S 1))) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | cons S s hS ih =>
        simp only [Finset.sum_cons]
        have hterm : Tendsto (fun k =>
            ((scale k)⁻¹ • lift4Vec hn (residual4 (pSeq k))) S * L (Pi.single S 1))
            atTop (nhds (lift4Vec hn vVec4 S * L (Pi.single S 1))) := by
          refine ((tendsto_residual4_div_scale (restrict4 hn S)).mul_const
            (L (Pi.single S 1))).congr fun k => ?_
          simp only [Pi.smul_apply, smul_eq_mul, lift4Vec, scale, div_eq_inv_mul]
        exact hterm.add ih
    exact (hsum Finset.univ).congr fun k => (linearMap_eq_sum_single L _).symm
  exact ge_of_tendsto' hL_lim hL_nn

/-- **Matúš's (2007) finite-family incompleteness theorem for all `n ≥ 4`** (recalled in
`DoughertyFreilingZeger2011`, `arXiv:1104.3602v1`, §IX, p. 20, and `MatusCsirmaz2016`,
`arXiv:1310.5957v1`, §1, p. 2): no finite family of valid linear information inequalities
cuts out `AlmostEntropicCone n` inside the Shannon polymatroid cone `{h | IsPolymatroid h}`. -/
theorem exists_polymatroid_not_almostEntropic_of_finset {n : ℕ} (hn : 4 ≤ n)
    {m : ℕ} (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (hw : ∀ i, ∀ h ∈ AlmostEntropicCone n, 0 ≤ w i h) :
    ∃ h : Finset (Fin n) → ℝ,
      IsPolymatroid h ∧ (∀ i, 0 ≤ w i h) ∧ h ∉ AlmostEntropicCone n := by
  let h0 := lift4Vec hn h0Vec4
  let v := lift4Vec hn vVec4
  let posIdx : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i h0
  let bound : Fin m → ℝ := fun i => w i h0 / (|w i v| + 1)
  let t : ℝ :=
    if hne : posIdx.Nonempty then min 1 (posIdx.inf' hne bound) else 1
  have ht_pos : 0 < t := by
    dsimp [t]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact div_pos (Finset.mem_filter.mp hi).2 (by positivity)
    · exact zero_lt_one
  have ht_le1 : t ≤ 1 := by
    dsimp [t]
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have ht_le : ∀ i, 0 < w i h0 → t ≤ bound i := fun i hi => by
    have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : posIdx.Nonempty := ⟨i, hmem⟩
    dsimp [t]
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le bound hmem)
  let g : Finset (Fin n) → ℝ := (1 - t) • h0 + t • vamosVec hn
  have hg_eq : g = h0 + t • v := by
    funext S
    change (1 - t) * h0 S + t * lift4Vec hn vamos4Vec S =
      h0 S + t * (lift4Vec hn vamos4Vec S - h0 S)
    ring
  refine ⟨g, ?_, ?_, convex_combo_not_mem_almostEntropic hn ht_pos⟩
  · have hh0_pm : IsPolymatroid h0 := by
      rcases lift4Vec_mem_entropicRegion hn h0Vec4_mem_entropicRegion with ⟨α, _, P, hP⟩
      dsimp only [h0]
      rw [← hP]
      exact entVec_isPolymatroid P
    have hv_pm : IsPolymatroid (vamosVec hn) := isPolymatroid_lift4Vec hn vamos4Vec_isPolymatroid
    exact (hh0_pm.smul (sub_nonneg.mpr ht_le1)).add (hv_pm.smul ht_pos.le)
  · intro i
    rw [hg_eq, map_add, map_smul, smul_eq_mul]
    have h0_nn : 0 ≤ w i h0 := hw i h0 (subset_closure (lift4Vec_mem_entropicRegion hn
      h0Vec4_mem_entropicRegion))
    rcases eq_or_lt_of_le h0_nn with h0_eq | h0_pos
    · rw [← h0_eq, zero_add]
      have hv_nn : 0 ≤ w i v :=
        linear_nonneg_on_vamos_sub_h0 hn (w i)
          (fun h hh => hw i h (subset_closure hh)) h0_eq.symm
      exact mul_nonneg ht_pos.le hv_nn
    · have hle := ht_le i h0_pos
      have hden : (0 : ℝ) < |w i v| + 1 := by positivity
      have hmul : t * (|w i v| + 1) ≤ w i h0 := (le_div_iff₀ hden).mp hle
      have habs : -(t * |w i v|) ≤ t * w i v := by
        have := neg_abs_le (w i v)
        nlinarith
      nlinarith

private theorem linear_nonneg_of_affine_cone {n : ℕ}
    {S : Set (Finset (Fin n) → ℝ)} (hEnt : EntropicRegion n ⊆ S)
    (w : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hS : ∀ h ∈ S, c ≤ w h)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ EntropicRegion n) : 0 ≤ w h := by
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -w h := neg_pos.mpr hlt
  let k : ℕ := Nat.floor ((-c) / (-w h)) + 1
  have hk : (-c) / (-w h) < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : -c < (k : ℝ) * (-w h) := (div_lt_iff₀ hneg).mp hk
  have hmem : (k : ℝ) • h ∈ S := hEnt (entropicRegion_nsmul_mem hh k)
  have hge := hS _ hmem
  rw [map_smul, smul_eq_mul] at hge
  linarith

/-- **Matúš's (2007) Non-Polyhedrality Theorem for all `n ≥ 4`** (recalled in
`DoughertyFreilingZeger2011`, `arXiv:1104.3602v1`, §IX, p. 20, and `MatusCsirmaz2016`,
`arXiv:1310.5957v1`, §1, p. 2): `AlmostEntropicCone n` is not a finite intersection of closed
affine half-spaces. -/
theorem almostEntropicCone_not_polyhedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ (m : ℕ) (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ),
      AlmostEntropicCone n = {h | ∀ i, c i ≤ w i h} := by
  rintro ⟨m, w, c, hEq⟩
  have hc0 : ∀ i, c i ≤ 0 := fun i => by
    have h0 : (0 : Finset (Fin n) → ℝ) ∈ AlmostEntropicCone n := almostEntropicCone_zero_mem n
    rw [hEq] at h0
    simpa only [map_zero] using h0 i
  have hw_nn : ∀ i, ∀ h ∈ AlmostEntropicCone n, 0 ≤ w i h := fun i h hh =>
    closure_minimal (s := EntropicRegion n) (t := {v | 0 ≤ w i v})
      (fun v hv => linear_nonneg_of_affine_cone (S := AlmostEntropicCone n) subset_closure
        (w i) (c i) (fun u hu => by rw [hEq] at hu; exact hu i) hv)
      (isClosed_le continuous_const (linearMap_continuous (w i))) hh
  obtain ⟨h, _, hwh, hnot⟩ := exists_polymatroid_not_almostEntropic_of_finset hn w hw_nn
  apply hnot
  rw [hEq]
  intro i
  exact (hc0 i).trans (hwh i)

/-- **Non-polyhedrality of `EntropicRegion n` for all `n ≥ 4`**: `EntropicRegion n` is likewise
not a finite intersection of closed affine half-spaces. -/
theorem entropicRegion_not_polyhedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ (m : ℕ) (w : Fin m → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) (c : Fin m → ℝ),
      EntropicRegion n = {h | ∀ i, c i ≤ w i h} := by
  rintro ⟨m, w, c, hEq⟩
  have hclosed : IsClosed (EntropicRegion n) := by
    rw [hEq]
    have hset : {h : Finset (Fin n) → ℝ | ∀ i, c i ≤ w i h} =
        ⋂ i : Fin m, {h | c i ≤ w i h} := by ext h; simp
    rw [hset]
    exact isClosed_iInter fun i => isClosed_le continuous_const (linearMap_continuous (w i))
  exact almostEntropicCone_not_polyhedral hn ⟨m, w, c, by
    rw [AlmostEntropicCone, hclosed.closure_eq, hEq]⟩

end

end Cslib.Probability.PMF
