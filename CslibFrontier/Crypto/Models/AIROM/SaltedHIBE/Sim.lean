/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH
import CslibFrontier.Probability.PMF.Uniform

/-!
# Salted Random-Oracle HIBE: `H1` Reprogramming and Trapdoor-Free Simulation Equivalence

Proves the distributional reprogramming and trapdoor-free simulation hops underlying the `BF-ROM`
reduction in `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction`:

* `bind_hibeProgramH1_eq`: on any salt `a` absent from `O.fixed.image Prod.fst`, reprogramming the
  salt-`a` `H1` slice via `hibeProgramH1` with uniform `(b, x)` preserves `O.toPMF` identically.
* `eval_hibePreLoop_eq_simPre`: against `hibeProgramH1`, the real/random HIBE experiment loops
  agree identically in distribution with the trapdoor-free simulation loops `hibeSimPostLoop` /
  `hibeSimPreLoop` that receive only `(a_sk * g1, a_sk * g2, b * g2, c * g1, c * g2)`.
* `bind_unif_hibeSimPreLoop_eq_rand`: averaging a fixed mask `u <- BitString mLen` turns the
  real-mode simulator into the random-pad simulator.
* `eval_hibePreLoop_real_eq_simUpdate`, `eval_hibePreLoop_rand_eq_simUnif`: fixed-salt experiment
  rewrites preparing the identical-until-bad hop.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### `H1` Slice-Reprogramming Equivalence -/

section ReprogramH1

variable {L mLen : ℕ} {F G₂ Gₜ Salt Id : Type}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id]

private def hibeIsOnPath (idStar : HibeId L Id) (p : Fin (L + 1) × Id) : Bool :=
  if p.1.val = 0 then true else decide (idStar.path[p.1.val - 1]? = some p.2)

private noncomputable def hibeTableEquiv (idStar : HibeId L Id) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) :
    (Fin (L + 1) × Id → F) ≃ (Fin (L + 1) × Id → G₂) :=
  let e₂ : F ≃ G₂ := Equiv.ofBijective (fun k : F => k • g₂) hg₂
  let pStar : Fin (L + 1) × Id := (0, idStar.root)
  { toFun := fun y p => hibeProgramH1Val idStar g₂ (y pStar • g₂) y p
    invFun := fun h p =>
      if p = pStar then e₂.symm (h pStar)
      else if hibeIsOnPath idStar p then e₂.symm (h p)
      else e₂.symm (h p + h pStar)
    left_inv := fun y => by
      funext p
      have he₂ (k : F) : e₂.symm (k • g₂) = k := e₂.symm_apply_apply k
      by_cases hp : p = pStar
      · subst hp
        simp [pStar, hibeProgramH1Val, he₂]
      · simp only [hp, ↓reduceIte, hibeIsOnPath, hibeProgramH1Val]
        by_cases h0 : p.1.val = 0
        · have hr : p.2 ≠ idStar.root := fun h => hp (Prod.ext (Fin.ext h0) h)
          simp [h0, hr, he₂]
        · by_cases hon : idStar.path[p.1.val - 1]? = some p.2
          · simp [h0, hon, he₂]
          · simp [pStar, h0, hon, sub_add_cancel, he₂]
    right_inv := fun h => by
      funext p
      have he₂ (v : G₂) : e₂.symm v • g₂ = v := e₂.apply_symm_apply v
      by_cases hp : p = pStar
      · subst hp
        simp [pStar, hibeProgramH1Val, he₂]
      · simp only [hibeProgramH1Val, ↓reduceIte, he₂]
        by_cases h0 : p.1.val = 0
        · have hr : p.2 ≠ idStar.root := fun h => hp (Prod.ext (Fin.ext h0) h)
          simp [hp, h0, hr, hibeIsOnPath, he₂]
        · by_cases hon : idStar.path[p.1.val - 1]? = some p.2
          · simp [hp, h0, hon, hibeIsOnPath, he₂]
          · simp [hp, h0, hon, hibeIsOnPath, he₂, add_sub_cancel_right] }

private theorem hibeProgramH1Val_eq_tableEquiv (idStar : HibeId L Id) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (b : F) (x : Fin (L + 1) × Id → F) :
    hibeProgramH1Val idStar g₂ (b • g₂) x =
      hibeTableEquiv idStar g₂ hg₂ (Function.update x (0, idStar.root) b) := by
  funext p
  simp only [hibeTableEquiv, Equiv.coe_fn_mk, Function.update_self, hibeProgramH1Val]
  by_cases h0 : p.1.val = 0
  · by_cases hr : p.2 = idStar.root
    · simp [h0, hr]
    · have hne : p ≠ (0, idStar.root) := fun h => hr (congrArg Prod.snd h)
      simp [h0, hr, Function.update_of_ne hne]
  · have hne : p ≠ (0, idStar.root) := fun h =>
      h0 (congrArg (fun q : Fin (L + 1) × Id => q.1.val) h)
    simp [h0, Function.update_of_ne hne]

private theorem bind_update_uniform {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (k : (ι → α) → PMF β) :
    ((PMF.uniformOfFintype α).bind fun b =>
      (PMF.uniformOfFintype (ι → α)).bind fun x => k (Function.update x i b)) =
    (PMF.uniformOfFintype (ι → α)).bind k := by
  let O0 : BitFixingOracle ι α 0 := ⟨∅, le_rfl, fun _ => Classical.arbitrary α⟩
  have h1 := O0.toPMF_bind_update_uniform (x := i) (by simp [O0])
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle, uniformOracle] at h1
  rw [PMF.bind_comm]
  conv_rhs => rw [← h1]
  simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem hibeProgramH1_extend (a : Salt) (idStar : HibeId L Id) (g₂ B₂ : G₂)
    (x : Fin (L + 1) × Id → F) (f : Fin (L + 1) × Id → SaltedHibeRange G₂ mLen)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) :
    let e : Fin (L + 1) × Id → SaltedHibeDomain L Salt Id Gₜ := fun p => (a, Sum.inl p)
    hibeProgramH1 a idStar g₂ B₂ x (Function.extend e f H0) =
      Function.extend e (fun p => (hibeProgramH1Val idStar g₂ B₂ x p, (f p).2)) H0 := by
  intro e
  have he : Function.Injective e := fun _ _ h => by simpa [e] using h
  funext ⟨a', q⟩
  cases q with
  | inl p =>
    by_cases ha : a' = a
    · subst ha
      simp [hibeProgramH1, e, he.extend_apply]
    · have hnot : ¬ ∃ r, e r = (a', Sum.inl p) := fun ⟨_, hr⟩ =>
        ha (congrArg Prod.fst hr).symm
      simp [hibeProgramH1, ha, Function.extend_apply' _ _ _ hnot]
  | inr gt =>
    have hnot : ¬ ∃ r, e r = (a', Sum.inr gt) := fun ⟨_, hr⟩ => by cases hr
    simp [hibeProgramH1, Function.extend_apply' _ _ _ hnot]

/-- Reprogramming the salt-`a` `H1` slice with uniform `(b, x)` preserves `O.toPMF` whenever `a`
has no fixed coordinates in `O`. -/
public theorem bind_hibeProgramH1_eq [Fintype F] [Fintype G₂] [Fintype Salt] [Fintype Id]
    [Fintype Gₜ] [DecidableEq Gₜ] {P : ℕ} {β : Type}
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (idStar : HibeId L Id) (g₂ : G₂) (hg₂ : Function.Bijective fun k : F => k • g₂)
    {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst)
    (g : (SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) → PMF β) :
    (O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype F).bind fun b =>
        (PMF.uniformOfFintype (Fin (L + 1) × Id → F)).bind fun x =>
          g (hibeProgramH1 a idStar g₂ (b • g₂) x H0)) =
    O.toPMF.bind g := by
  let N := Fin (L + 1) × Id
  let e : N → SaltedHibeDomain L Salt Id Gₜ := fun p => (a, Sum.inl p)
  have he : Function.Injective e := fun _ _ h => by simpa [e] using h
  have hfreeE : ∀ p : N, e p ∉ O.fixed := fun p hp =>
    hfree (Finset.mem_image.mpr ⟨e p, hp, rfl⟩)
  let eqP : (N → G₂) × (N → BitString mLen) ≃ (N → SaltedHibeRange G₂ mLen) :=
    { toFun := fun p q => (p.1 q, p.2 q)
      invFun := fun f => (fun q => (f q).1, fun q => (f q).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsplit (k : (N → G₂) → (N → BitString mLen) → PMF β) :
      ((uniformOracle N (SaltedHibeRange G₂ mLen)).bind fun f =>
        k (fun p => (f p).1) (fun p => (f p).2)) =
      ((PMF.uniformOfFintype (N → G₂)).bind fun f₁ =>
        (PMF.uniformOfFintype (N → BitString mLen)).bind fun f₂ => k f₁ f₂) := by
    have hmap := Probability.PMF.uniformOfFintype_map_equiv eqP
    have hprod := (PMF.uniformOfFintype_prod (N → G₂) (N → BitString mLen)).symm
    rw [uniformOracle, ← hmap, hprod, PMF.bind_map, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun f₁ => ?_)
    simp [PMF.bind_map, Function.comp_def, eqP]
  rw [← O.toPMF_bind_bind_extend he hfreeE]
  refine (congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_)).trans
    (O.toPMF_bind_bind_extend he hfreeE g)
  trans ((uniformOracle N (SaltedHibeRange G₂ mLen)).bind fun f =>
    (PMF.uniformOfFintype (N → G₂)).bind fun h₁ =>
      g (Function.extend e (fun p => (h₁ p, (f p).2)) H0))
  · refine congrArg (PMF.bind _) (funext fun f => ?_)
    have hre (b : F) (x : N → F) :
        hibeProgramH1 a idStar g₂ (b • g₂) x (Function.extend e f H0) =
          Function.extend e (fun p =>
            (hibeTableEquiv idStar g₂ hg₂ (Function.update x (0, idStar.root) b) p, (f p).2))
            H0 := by
      rw [hibeProgramH1_extend, hibeProgramH1Val_eq_tableEquiv idStar g₂ hg₂ b x]
    simp_rw [hre]
    rw [bind_update_uniform (0, idStar.root)
      (fun y => g (Function.extend e (fun p => (hibeTableEquiv idStar g₂ hg₂ y p, (f p).2)) H0)),
      ← Probability.PMF.uniformOfFintype_map_equiv (hibeTableEquiv idStar g₂ hg₂), PMF.bind_map]
    rfl
  · rw [hsplit (fun _ f₂ => (PMF.uniformOfFintype (N → G₂)).bind fun h₁ =>
        g (Function.extend e (fun p => (h₁ p, f₂ p)) H0)),
      PMF.bind_const, PMF.bind_comm,
      ← hsplit (fun f₁ f₂ => g (Function.extend e (fun p => (f₁ p, f₂ p)) H0))]

end ReprogramH1

/-! ### Trapdoor-Free Simulation Loops and Exact Equivalence -/

section SimEquiv

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Id]

/-- Post-challenge trapdoor-free simulation loop returning the adversary's output bit. -/
@[expose] public noncomputable def hibeSimPostLoop [Fintype F] (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev => do
    match ← B ⟨a, A₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge _ _ => pure false
  | rem + 1, prev => do
    match ← B ⟨a, A₁, prev⟩ with
    | .halt b => pure b
    | .challenge _ _ => pure false
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem (some (st', .extractKey none))
      else
        let ts ← ProbOracleComp.sample ($ᵗ (Fin id.path.length → F))
        let sk := hibeSimKey g₁ g₂ A₁ A₂ B₂ idStar x id ts
        hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem (some (st', .extractKey (some sk)))

/-- Pre-challenge trapdoor-free simulation loop returning the adversary's output bit. -/
@[expose] public noncomputable def hibeSimPreLoop [Fintype F] (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂)
    (sel? : Option (Req → BitString mLen)) (pad : BitString mLen)
    (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev => do
    match ← B ⟨a, A₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge req st' =>
      let v ← match sel? with
        | some sel => pure (sel req + pad)
        | none => ProbOracleComp.sample ($ᵗ BitString mLen)
      hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B 0
        (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))
  | rem + 1, prev => do
    match ← B ⟨a, A₁, prev⟩ with
    | .halt b => pure b
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel? pad idStar a x B rem
          (some (st', .extractKey none))
      else
        let ts ← ProbOracleComp.sample ($ᵗ (Fin id.path.length → F))
        let sk := hibeSimKey g₁ g₂ A₁ A₂ B₂ idStar x id ts
        hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel? pad idStar a x B rem
          (some (st', .extractKey (some sk)))
    | .challenge req st' =>
      let v ← match sel? with
        | some sel => pure (sel req + pad)
        | none => ProbOracleComp.sample ($ᵗ BitString mLen)
      hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B (rem + 1)
        (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))

/-- Averaging `hibeSimPreLoop (some sel) u` over uniform `u` yields `hibeSimPreLoop none`. -/
public theorem bind_unif_hibeSimPreLoop_eq_rand [Fintype F] (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (sel : Req → BitString mLen)
    (pad0 : BitString mLen) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      ((PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        ProbComp.eval ((hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ (some sel) u idStar a x B rem prev).run
          fun d => pure (H d))) =
      ProbComp.eval ((hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ none pad0 idStar a x B rem
        prev).run fun d => pure (H d))
  | 0, prev => by
    simp only [hibeSimPreLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ | extract _ _ => simp [PMF.bind_const]
    | challenge req st' =>
      simp only [run_bind, run_pure, run_sample, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.pure_bind]
      exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (sel req)) fun v =>
        ProbComp.eval ((hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B 0
          (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))).run
            fun d => pure (H d))
  | rem + 1, prev => by
    simp only [hibeSimPreLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ => simp [PMF.bind_const]
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte]
        exact bind_unif_hibeSimPreLoop_eq_rand g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel pad0 idStar a x H B rem _
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun ts =>
          bind_unif_hibeSimPreLoop_eq_rand g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel pad0 idStar a x H B rem _)
    | challenge req st' =>
      simp only [run_bind, run_pure, run_sample, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.pure_bind]
      exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (sel req)) fun v =>
        ProbComp.eval ((hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B (rem + 1)
          (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))).run
            fun d => pure (H d))

private def shiftCoordEquiv {n : ℕ} (jStar : Fin n) (a_sk : F) : (Fin n → F) ≃ (Fin n → F) where
  toFun ts := Function.update ts jStar (a_sk + ts jStar)
  invFun ts := Function.update ts jStar (ts jStar - a_sk)
  left_inv ts := funext fun j => by by_cases hj : j = jStar <;> simp [hj]
  right_inv ts := funext fun j => by by_cases hj : j = jStar <;> simp [hj]

private theorem sum_zipWith_smul_ofFn {n : ℕ} (ts : Fin n → F) (ps : Fin n → G₂) :
    (List.zipWith (fun t p => t • p) (List.ofFn ts) (List.ofFn ps)).sum =
      ∑ j : Fin n, ts j • ps j := by
  have hzip : List.zipWith (fun t p => t • p) (List.ofFn ts) (List.ofFn ps) =
      List.ofFn (fun j => ts j • ps j) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hzip, List.sum_ofFn]

variable [DecidableEq Salt]

private theorem hibeExtract_programH1_shift (g₁ : G₁) (g₂ : G₂)
    (a_sk b : F) (idStar id : HibeId L Id) (hroot : id.root = idStar.root)
    (x : Fin (L + 1) × Id → F) (a : Salt)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    {jStar : Fin id.path.length} (hdiv : HibeId.firstDiverge idStar id = some jStar)
    (hoff : idStar.path[jStar.val]? ≠ some id.path[jStar]) (ts : Fin id.path.length → F) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    hibeExtract g₁ (hibeHash1 H) a a_sk id (shiftCoordEquiv jStar a_sk ts) =
      hibeSimKey g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) idStar x id ts := by
  intro H
  have hP0 : hibeRootPoint (hibeHash1 H) a id = b • g₂ := by
    simp [hibeRootPoint, hibeHash1, H, hibeProgramH1, hibeProgramH1Val, hroot]
  have hPj (j : Fin id.path.length) :
      hibeExtPoint (hibeHash1 H) a id j =
        hibeProgramH1Val idStar g₂ (b • g₂) x
          (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt id.depth_le)⟩, id.path[j]) := by
    simp [hibeExtPoint, hibeHash1, H, hibeProgramH1]
  have hPstar : hibeProgramH1Val idStar g₂ (b • g₂) x
      (⟨jStar.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le jStar.isLt id.depth_le)⟩,
        id.path[jStar]) =
      x (⟨jStar.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le jStar.isLt id.depth_le)⟩,
        id.path[jStar]) • g₂ - b • g₂ := by
    simp only [hibeProgramH1Val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact ite_eq_right hoff
  apply HibeSK.ext
  · simp only [hibeExtract, hibeSimKey, hroot, ne_eq, not_true_eq_false, ↓reduceIte, hdiv, hP0,
      hPj, shiftCoordEquiv, Equiv.coe_fn_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jStar),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
    have hrest : ∑ j ∈ Finset.univ.erase jStar,
        Function.update ts jStar (a_sk + ts jStar) j •
          hibeProgramH1Val idStar g₂ (b • g₂) x
            (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt id.depth_le)⟩, id.path[j]) =
        ∑ j ∈ Finset.univ.erase jStar,
          ts j • hibeProgramH1Val idStar g₂ (b • g₂) x
            (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt id.depth_le)⟩, id.path[j]) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, hrest, add_smul, ← add_assoc, ← add_assoc, ← add_assoc]
    congr 1
    rw [hPstar, smul_sub, ← mul_smul a_sk (x _), mul_comm a_sk (x _), mul_smul]
    abel
  · refine List.ext_getElem (by simp [hibeExtract, hibeSimKey, hroot, hdiv]) fun i hi _ => ?_
    simp only [hibeExtract, hibeSimKey, hroot, ne_eq, not_true_eq_false, ↓reduceIte, hdiv,
      List.getElem_ofFn, shiftCoordEquiv, Equiv.coe_fn_mk]
    by_cases hjeq : (⟨i, by simpa [hibeExtract] using hi⟩ : Fin id.path.length) = jStar
    · simp [hjeq, add_smul]
    · simp [hjeq]

variable [Fintype F]

private theorem eval_hibeOracleExtract_eq_simKey (g₁ : G₁) (g₂ : G₂)
    (a_sk b : F) (idStar id : HibeId L Id) (hnot : ¬ id.IsPrefix idStar)
    (x : Fin (L + 1) × Id → F) (a : Salt)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    ProbComp.eval ((hibeOracleExtract g₁ a a_sk id).run fun d => pure (H d)) =
      (PMF.uniformOfFintype (Fin id.path.length → F)).map
        (hibeSimKey g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) idStar x id) := by
  intro H
  have heval : ProbComp.eval ((hibeOracleExtract g₁ a a_sk id).run fun d => pure (H d)) =
      (PMF.uniformOfFintype (Fin id.path.length → F)).map
        (hibeExtract g₁ (hibeHash1 H) a a_sk id) := by
    simp only [hibeOracleExtract, run_bind, run_query, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, eval_hibeQueryExtList_run,
      PMF.pure_bind, PMF.map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ts => congrArg PMF.pure ?_)
    apply HibeSK.ext
    · rw [sum_zipWith_smul_ofFn]
      simp [hibeExtract, hibeRootPoint, hibeExtPoint, hibeHash1]
    · rfl
  rw [heval]
  by_cases hroot : id.root = idStar.root
  · obtain ⟨jStar, hdiv, hoff⟩ := HibeId.firstDiverge_isSome_of_not_isPrefix hroot hnot
    conv_lhs =>
      rw [← Probability.PMF.uniformOfFintype_map_equiv (shiftCoordEquiv jStar a_sk), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ts =>
      hibeExtract_programH1_shift g₁ g₂ a_sk b idStar id hroot x a H0 hdiv hoff ts)
  · refine congrArg (PMF.map · _) (funext fun ts => ?_)
    apply HibeSK.ext
    · simp only [hibeExtract, hibeSimKey, hroot, ne_eq, not_false_eq_true, ↓reduceIte,
        hibeRootPoint, hibeExtPoint, hibeHash1, H, hibeProgramH1, hibeProgramH1Val]
      congr 1
      rw [← mul_smul, mul_comm, mul_smul]
    · simp [hibeExtract, hibeSimKey, hroot]

private theorem eval_hibePostLoop_eq_simPost (g₁ : G₁) (g₂ : G₂)
    (a_sk b : F) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      ProbComp.eval ((hibePostLoop g₁ idStar a a_sk B rem prev).run fun d => pure (H d)) =
        ProbComp.eval ((hibeSimPostLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) idStar a x B rem
          prev).run fun d => pure (H d))
  | 0, prev => rfl
  | rem + 1, prev => by
    dsimp only [hibePostLoop, hibeSimPostLoop]
    rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ => rfl
    | challenge _ _ => rfl
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte]
        exact eval_hibePostLoop_eq_simPost g₁ g₂ a_sk b idStar a x H0 B rem _
      · have hnot : ¬ id.IsPrefix idStar := fun h =>
          hpref ((HibeId.isPrefixOf_eq_true_iff _ _).mpr h)
        simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        rw [eval_hibeOracleExtract_eq_simKey g₁ g₂ a_sk b idStar id hnot x a H0, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun ts =>
          eval_hibePostLoop_eq_simPost g₁ g₂ a_sk b idStar a x H0 B rem _)

variable [AddCommGroup Gₜ] [Module F Gₜ]

omit [Fintype F] in
private theorem eval_hibeOracleChallenge_eq_simCT (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (a_sk b c : F) (sel? : Option (Req → BitString mLen)) (idStar : HibeId L Id) (req : Req)
    (x : Fin (L + 1) × Id → F) (a : Salt)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    let qStar : SaltedHibeDomain L Salt Id Gₜ := (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
    ProbComp.eval ((hibeOracleChallenge pair g₁ sel? a a_sk c idStar req).run fun d => pure (H d)) =
      match sel? with
      | some sel => PMF.pure (hibeSimChallengeCT idStar x (c • g₁) (c • g₂) (sel req + (H qStar).2))
      | none => (PMF.uniformOfFintype (BitString mLen)).map
          (hibeSimChallengeCT idStar x (c • g₁) (c • g₂)) := by
  intro H qStar
  have hp0 : (H (a, Sum.inl (⟨0, Nat.zero_lt_succ L⟩, idStar.root))).1 = b • g₂ := by
    simp [H, hibeProgramH1, hibeProgramH1Val]
  have hgt : c • pair (a_sk • g₁) (b • g₂) = (a_sk * b * c) • pair g₁ g₂ := by
    rw [map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, ← mul_smul]
    congr 1
    ring
  have hus : (List.ofFn fun j : Fin idStar.path.length =>
      hibeHash1 H (a, (⟨0 + j.val + 1, by have := j.isLt; have := idStar.depth_le; omega⟩,
        idStar.path[j]))).map (c • ·) =
      List.ofFn fun j : Fin idStar.path.length =>
        x (⟨j.val + 1, by have := j.isLt; have := idStar.depth_le; omega⟩, idStar.path[j]) •
          (c • g₂) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < idStar.path.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, hibeHash1, H, hibeProgramH1, ↓reduceIte,
      hibeProgramH1Val, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, List.getElem?_eq_getElem hi', Fin.getElem_fin]
    rw [← mul_smul, mul_comm, mul_smul]
  cases sel? with
  | some sel =>
    simp only [hibeOracleChallenge, hibeSimChallengeCT, run_bind, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, eval_hibeQueryExtList_run, PMF.pure_bind, hp0, hgt,
      hus, qStar]
  | none =>
    simp only [hibeOracleChallenge, hibeSimChallengeCT, run_bind, run_query, run_sample, run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_hibeQueryExtList_run, PMF.pure_bind, hus, PMF.map, Function.comp_def]

private theorem eval_hibePreLoop_challenge_step (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (a_sk b c : F) (sel? : Option (Req → BitString mLen)) (idStar : HibeId L Id) (a : Salt)
    (x : Fin (L + 1) × Id → F) (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) (k : ℕ) (req : Req) (st' : State) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    let qStar : SaltedHibeDomain L Salt Id Gₜ := (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
    ProbComp.eval (ProbOracleComp.run (do
        let ct ← hibeOracleChallenge pair g₁ sel? a a_sk c idStar req
        hibePostLoop g₁ idStar a a_sk B k (some (st', .challengeCT ct))) fun d => pure (H d)) =
      ProbComp.eval (ProbOracleComp.run (do
        let v ← match sel? with
          | some sel => pure (sel req + (H qStar).2)
          | none => ProbOracleComp.sample ($ᵗ BitString mLen)
        hibeSimPostLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) idStar a x B k
          (some (st', .challengeCT (hibeSimChallengeCT idStar x (c • g₁) (c • g₂) v))))
        fun d => pure (H d)) := by
  intro H qStar
  cases sel? with
  | some sel =>
    rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_hibeOracleChallenge_eq_simCT pair g₁ g₂ a_sk b c (some sel) idStar req x a H0]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact eval_hibePostLoop_eq_simPost g₁ g₂ a_sk b idStar a x H0 B k _
  | none =>
    rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_hibeOracleChallenge_eq_simCT pair g₁ g₂ a_sk b c none idStar req x a H0]
    simp only [run_sample, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun v =>
      eval_hibePostLoop_eq_simPost g₁ g₂ a_sk b idStar a x H0 B k _)

/-- Against `hibeProgramH1`, `hibePreLoop` evaluates identically to `hibeSimPreLoop`. -/
public theorem eval_hibePreLoop_eq_simPre (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (a_sk b c : F) (sel? : Option (Req → BitString mLen)) (idStar : HibeId L Id) (a : Salt)
    (x : Fin (L + 1) × Id → F) (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    let qStar : SaltedHibeDomain L Salt Id Gₜ := (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      ProbComp.eval ((hibePreLoop pair g₁ sel? idStar a a_sk c B rem prev).run fun d =>
          pure (H d)) =
        ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁) (c • g₂)
          sel? (H qStar).2 idStar a x B rem prev).run fun d => pure (H d))
  | 0, prev => by
    dsimp only [hibePreLoop, hibeSimPreLoop]
    rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ => rfl
    | extract _ _ => rfl
    | challenge req st' =>
      exact eval_hibePreLoop_challenge_step pair g₁ g₂ a_sk b c sel? idStar a x H0 B 0 req st'
  | rem + 1, prev => by
    dsimp only [hibePreLoop, hibeSimPreLoop]
    rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ => rfl
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte]
        exact eval_hibePreLoop_eq_simPre pair g₁ g₂ a_sk b c sel? idStar a x H0 B rem _
      · have hnot : ¬ id.IsPrefix idStar := fun h =>
          hpref ((HibeId.isPrefixOf_eq_true_iff _ _).mpr h)
        simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        rw [eval_hibeOracleExtract_eq_simKey g₁ g₂ a_sk b idStar id hnot x a H0, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun ts =>
          eval_hibePreLoop_eq_simPre pair g₁ g₂ a_sk b c sel? idStar a x H0 B rem _)
    | challenge req st' =>
      exact eval_hibePreLoop_challenge_step pair g₁ g₂ a_sk b c sel? idStar a x H0 B (rem + 1)
        req st'

/-- Fixed-salt real-mode experiment distribution rewritten in terms of `hibeSimPreLoop` against an
oracle updated at the target `H2` point `qStar = (a, inr ((a_sk * b * c) * pair g1 g2))`. -/
public theorem eval_hibePreLoop_real_eq_simUpdate [Fintype Salt] [Fintype G₂] [Fintype Gₜ]
    [DecidableEq Gₜ] [Fintype Id] {P q : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (sel : Req → BitString mLen) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst) :
    ((PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idStar a a_sk c B q none)) =
    (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun b =>
        (PMF.uniformOfFintype F).bind fun c =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (Fin (L + 1) × Id → F)).bind fun x =>
              (PMF.uniformOfFintype G₂).bind fun gDummy =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
                  let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
                  let qStar : SaltedHibeDomain L Salt Id Gₜ :=
                    (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
                  ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁)
                    (c • g₂) (some sel) u idStar a x B q none).run
                      fun d => pure (Function.update H qStar (gDummy, u) d)) := by
  refine congrArg (PMF.bind _) (funext fun a_sk => ?_)
  dsimp only [evalAgainstOracle]
  refine (congrArg (PMF.bind _) (funext fun c =>
    (bind_hibeProgramH1_eq O idStar g₂ hg₂ hfree _).symm)).trans ?_
  simp_rw [PMF.bind_comm O.toPMF (PMF.uniformOfFintype F)]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun c => ?_))
  let qStar : SaltedHibeDomain L Salt Id Gₜ := (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
  have hqfree : qStar ∉ O.fixed := fun h => hfree (Finset.mem_image.mpr ⟨qStar, h, rfl⟩)
  conv_lhs => rw [← O.toPMF_bind_update_uniform hqfree]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def,
    ← PMF.uniformOfFintype_prod G₂ (BitString mLen)]
  refine congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_)
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (BitString mLen))
    (PMF.uniformOfFintype (Fin (L + 1) × Id → F))]
  rw [PMF.bind_comm (PMF.uniformOfFintype G₂)]
  refine congrArg (PMF.bind _) (funext fun x =>
    congrArg (PMF.bind _) (funext fun gDummy => congrArg (PMF.bind _) (funext fun u => ?_)))
  have hcomm : hibeProgramH1 a idStar g₂ (b • g₂) x (Function.update H0 qStar (gDummy, u)) =
      Function.update (hibeProgramH1 a idStar g₂ (b • g₂) x H0) qStar (gDummy, u) := by
    funext ⟨a', q'⟩
    cases q' with
    | inl p =>
      have hne : (a', Sum.inl p) ≠ qStar := by simp [qStar]
      simp [hibeProgramH1, Function.update_of_ne hne]
    | inr gt =>
      by_cases heq : (a', Sum.inr gt) = qStar
      · simp [hibeProgramH1, heq]
      · simp [hibeProgramH1, Function.update_of_ne heq]
  rw [eval_hibePreLoop_eq_simPre, hcomm, Function.update_self]

/-- Fixed-salt random-mode experiment distribution rewritten in terms of `hibeSimPreLoop` averaged
over a uniform mask `u`. -/
public theorem eval_hibePreLoop_rand_eq_simUnif [Fintype Salt] [Fintype G₂] [Fintype Gₜ]
    [DecidableEq Gₜ] [Fintype Id] {P q : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (sel : Req → BitString mLen) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst) :
    ((PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none)) =
    (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun b =>
        (PMF.uniformOfFintype F).bind fun c =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (Fin (L + 1) × Id → F)).bind fun x =>
              (PMF.uniformOfFintype G₂).bind fun _ =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
                  let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
                  ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁)
                    (c • g₂) (some sel) u idStar a x B q none).run fun d => pure (H d)) := by
  refine congrArg (PMF.bind _) (funext fun a_sk => ?_)
  dsimp only [evalAgainstOracle]
  refine (congrArg (PMF.bind _) (funext fun c =>
    (bind_hibeProgramH1_eq O idStar g₂ hg₂ hfree _).symm)).trans ?_
  simp_rw [PMF.bind_comm O.toPMF (PMF.uniformOfFintype F)]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun c =>
    congrArg (PMF.bind O.toPMF) (funext fun H0 =>
      congrArg (PMF.bind _) (funext fun x => ?_))))
  rw [PMF.bind_const, eval_hibePreLoop_eq_simPre, ← bind_unif_hibeSimPreLoop_eq_rand]

end SimEquiv

end Cslib.Crypto.AIROM.SaltedHIBE
