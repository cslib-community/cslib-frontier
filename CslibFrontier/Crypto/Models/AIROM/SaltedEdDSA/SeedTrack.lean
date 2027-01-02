/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.SlicePatch
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Seed-Tracking Coupling for Salted EdDSA

Local helper module (not re-exported by the `SaltedEdDSA` umbrella) proving the unified
deterministic-vs-randomized nonce coupling bound `generic_bfrom_abs_sub_le` used by
`CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability

/-! ### Seed-Tracking Execution -/

private def runTrackSeeds {Salt Seed G M F α : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α →
    (EddsaDomain Salt Seed G M → F) → Finset Seed → ProbComp (α × Finset Seed)
  | .pure x, _, seen => pure (x, seen)
  | PFunctor.FreeM.liftBind (.inl n) k, H, seen =>
    ProbComp.unifFin n >>= fun v => runTrackSeeds a (k v) H seen
  | PFunctor.FreeM.liftBind (.inr d) k, H, seen =>
    let seen' := match d with
      | .inl (a', seed', _) => if a' = a then insert seed' seen else seen
      | .inr _ => seen
    runTrackSeeds a (k (H d)) H seen'

private theorem runTrackSeeds_map_fst {Salt Seed G M F α : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (prog : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α)
    (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed) :
    (ProbComp.eval (runTrackSeeds a prog H seen)).map Prod.fst =
      ProbComp.eval (prog.run fun d => pure (H d)) := by
  induction prog generalizing seen with
  | pure _ => simp [runTrackSeeds]
  | liftBind s cont ih =>
    cases s with
    | inl n =>
      change (ProbComp.eval (ProbComp.unifFin n >>= fun v => runTrackSeeds a (cont v) H seen)).map
          Prod.fst =
        ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inl n) >>= cont)
          fun d => pure (H d))
      rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      have hq : ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inl n))
          (fun d => pure (H d))) = ProbComp.eval (ProbComp.unifFin n) := by
        simp [ProbOracleComp.run, OracleComp.interpret_query]
      rw [hq]
      congr 1
      funext v
      exact ih v seen
    | inr d =>
      change (ProbComp.eval (runTrackSeeds a (cont (H d)) H _)).map Prod.fst =
        ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr d) >>= cont)
          fun d => pure (H d))
      have hq : (OracleComp.query (Sum.inr d) :
          ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) F) =
          ProbOracleComp.query d := rfl
      rw [hq, ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact ih (H d) _

private theorem mem_support_runTrackSeeds_mono {Salt Seed G M F α : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (prog : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α)
    (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed) {out : α × Finset Seed}
    (hout : out ∈ (ProbComp.eval (runTrackSeeds a prog H seen)).support) :
    seen ⊆ out.2 := by
  induction prog generalizing seen with
  | pure _ =>
    simp only [runTrackSeeds, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout
    subst hout; exact Finset.Subset.rfl
  | liftBind s _ ih =>
    cases s with
    | inl _ =>
      simp only [runTrackSeeds, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
      obtain ⟨v, -, hv⟩ := hout
      exact ih v seen hv
    | inr d =>
      have hsub := ih (H d) _ hout
      cases d with
      | inr _ => exact hsub
      | inl t =>
        rcases t with ⟨a', seed', _⟩
        by_cases ha : a' = a
        · exact (Finset.subset_insert _ _).trans (by simpa [ha] using hsub)
        · simpa [ha] using hsub

private theorem card_runTrackSeeds_le {Salt Seed G M F α : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) {prog : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α} {T : ℕ}
    (hT : prog.IsQueryBounded T) (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed)
    {out : α × Finset Seed} (hout : out ∈ (ProbComp.eval (runTrackSeeds a prog H seen)).support) :
    out.2.card ≤ seen.card + T := by
  induction hT generalizing seen with
  | pure _ _ =>
    change out ∈ (ProbComp.eval (pure (_, seen))).support at hout
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact Nat.le_add_right _ _
  | liftBind s cont n _ ih =>
    cases s with
    | inl m =>
      change out ∈ (ProbComp.eval (ProbComp.unifFin m >>= fun v =>
        runTrackSeeds a (cont v) H seen)).support at hout
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
      obtain ⟨v, -, hv⟩ := hout
      simpa only [Sum.elim_inl, add_zero] using ih v seen hv
    | inr d =>
      simp only [Sum.elim_inr]
      cases d with
      | inr _ =>
        have hstep := ih (H _) seen hout
        omega
      | inl t =>
        rcases t with ⟨a', seed', m⟩
        have hstep := ih (H (.inl (a', seed', m)))
          (if a' = a then insert seed' seen else seen) hout
        have hcard : (if a' = a then insert seed' seen else seen).card ≤ seen.card + 1 := by
          split_ifs
          · exact Finset.card_insert_le seed' seen
          · omega
        omega

private theorem runTrackSeeds_nonHit_eq {Salt Seed G M F α : Type}
    [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (skSeed : Seed) (H : EddsaDomain Salt Seed G M → F) (f : M → F)
    (prog : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α)
    (seen : Finset Seed) {out : α × Finset Seed} (hnot : skSeed ∉ out.2) :
    ProbComp.eval (runTrackSeeds a prog H seen) out =
      ProbComp.eval (runTrackSeeds a prog (patchNonceSlice a skSeed H f) seen) out := by
  induction prog generalizing seen with
  | pure _ => simp [runTrackSeeds]
  | liftBind s k ih =>
    cases s with
    | inl _ =>
      simp only [runTrackSeeds, ProbComp.eval_bind, PMF.bind_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun v _ => by rw [ih v seen]
    | inr d =>
      cases d with
      | inr x => simpa [runTrackSeeds, patchNonceSlice] using ih (H (.inr x)) seen
      | inl t =>
        rcases t with ⟨a', seed', m⟩
        by_cases hhit : a' = a ∧ seed' = skSeed
        · rcases hhit with ⟨ha', hsd'⟩
          subst ha' hsd'
          have h0 : ∀ H', ProbComp.eval (runTrackSeeds a' (k (H' (.inl (a', seed', m))))
              H' (insert seed' seen)) out = 0 := fun H' =>
            not_not.mp (mt (PMF.mem_support_iff _ _).mpr fun hm =>
              hnot (mem_support_runTrackSeeds_mono a' _ H' _ hm (Finset.mem_insert_self _ _)))
          simp only [runTrackSeeds, ↓reduceIte, h0]
        · have heq : patchNonceSlice a skSeed H f (.inl (a', seed', m)) =
              H (.inl (a', seed', m)) := by simp [patchNonceSlice, hhit]
          simpa [runTrackSeeds, heq] using ih (H (.inl (a', seed', m))) _

private def genericTrackLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      (EddsaDomain Salt Seed G M → F) → Finset Seed → ProbComp (Bool × Finset Seed)
  | rem, log, st, H, seen => do
    let pk := sk • g
    let (resp, seen') ← runTrackSeeds a (B ⟨a, pk, st⟩) H seen
    match onSign resp with
    | none => return (finish log resp H, seen')
    | some (m, st') =>
      match rem with
      | 0 => return (false, seen')
      | rem' + 1 =>
        let r := f m
        let R := r • g
        let c := H (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericTrackLoop g a sk f B onSign finish rem' ((m, sig) :: log) (some (st', sig)) H seen'

private theorem genericTrackLoop_map_fst {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F))
      (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed),
      (ProbComp.eval (genericTrackLoop g a sk f B onSign finish rem log st H seen)).map Prod.fst =
        ProbComp.eval (genericEagerLoop g a sk f B onSign finish rem log st H) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ H seen
    rw [genericTrackLoop, genericEagerLoop]
    simp only [ProbComp.eval_bind, PMF.map_bind, ← runTrackSeeds_map_fst a (B _) H seen,
      PMF.bind_map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨resp, _⟩ _ => by
      dsimp only [Function.comp_apply]
      cases h : onSign resp <;> simp
  | succ rem ih =>
    intro _ _ H seen
    rw [genericTrackLoop, genericEagerLoop]
    simp only [ProbComp.eval_bind, PMF.map_bind, ← runTrackSeeds_map_fst a (B _) H seen,
      PMF.bind_map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨resp, seen'⟩ _ => by
      dsimp only [Function.comp_apply]
      cases h : onSign resp with
      | none => simp
      | some _ =>
        simp only
        exact ih _ _ H seen'

private theorem mem_support_genericTrackLoop_mono {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F))
      (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed) {out : Bool × Finset Seed},
      out ∈ (ProbComp.eval (genericTrackLoop g a sk f B onSign finish rem log st H seen)).support →
      seen ⊆ out.2 := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ H seen _ ho
    simp only [genericTrackLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨rp, _⟩, h1, h2⟩ := ho
    have hsn := mem_support_runTrackSeeds_mono a _ H seen h1
    cases h : onSign rp <;>
      (simp only [h, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
       subst h2
       exact hsn)
  | succ rem ih =>
    intro _ _ H seen _ ho
    rw [genericTrackLoop] at ho
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨rp, sn⟩, h1, h2⟩ := ho
    have hsn := mem_support_runTrackSeeds_mono a _ H seen h1
    cases h : onSign rp with
    | none =>
      simp only [h, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      exact hsn
    | some _ =>
      simp only [h] at h2
      exact hsn.trans (ih _ _ H sn h2)

private theorem card_genericTrackLoop_le {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
    {T : ℕ} (g : G) (a : Salt) (sk : F) (f : M → F)
    {B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F))
      (H : EddsaDomain Salt Seed G M → F) (seen : Finset Seed) {out : Bool × Finset Seed},
      out ∈ (ProbComp.eval (genericTrackLoop g a sk f B onSign finish rem log st H seen)).support →
      out.2.card ≤ seen.card + (rem + 1) * T := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ H seen _ hout
    simp only [genericTrackLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨⟨resp, _⟩, h1, h2⟩ := hout
    cases h : onSign resp <;>
      (simp only [h, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
       subst h2
       simpa using card_runTrackSeeds_le a (hB _) H seen h1)
  | succ rem ih =>
    intro _ _ H seen _ hout
    rw [genericTrackLoop] at hout
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨⟨resp, seen'⟩, h1, h2⟩ := hout
    have hc1 := card_runTrackSeeds_le a (hB _) H seen h1
    cases h : onSign resp with
    | none =>
      simp only [h, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      dsimp only at hc1 ⊢
      nlinarith
    | some _ =>
      simp only [h] at h2
      have hc2 := ih _ _ H seen' h2
      dsimp only at hc1 hc2 ⊢
      have : (rem + 1 + 1) * T = T + (rem + 1) * T := by ring
      omega

private theorem genericTrackLoop_nonHit_eq {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (H : EddsaDomain Salt Seed G M → F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool)
    (hfin : ∀ log resp, finish log resp H = finish log resp (patchNonceSlice a skSeed H f)) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F))
      (seen : Finset Seed) {out : Bool × Finset Seed}, skSeed ∉ out.2 →
      ProbComp.eval (genericTrackLoop g a sk f B onSign finish rem log st H seen) out =
        ProbComp.eval (genericTrackLoop g a sk
          (fun m => patchNonceSlice a skSeed H f (.inl (a, skSeed, m)))
          B onSign finish rem log st (patchNonceSlice a skSeed H f) seen) out := by
  have hpure (st : Option (State × EddsaSig G F)) (resp : Resp) (seen seen' : Finset Seed)
      (b : Bool) (out : Bool × Finset Seed) (hnot : skSeed ∉ out.2) :
      ProbComp.eval (runTrackSeeds a (B ⟨a, sk • g, st⟩) H seen) (resp, seen') *
        ProbComp.eval (pure (b, seen')) out =
      ProbComp.eval (runTrackSeeds a (B ⟨a, sk • g, st⟩) (patchNonceSlice a skSeed H f) seen)
        (resp, seen') * ProbComp.eval (pure (b, seen')) out := by
    by_cases heq : out = (b, seen')
    · rw [runTrackSeeds_nonHit_eq a skSeed H f _ seen (by subst heq; exact hnot)]
    · simp [heq]
  intro rem
  induction rem with
  | zero =>
    intro log st seen out hnot
    rw [genericTrackLoop, genericTrackLoop]
    simp only [ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_congr fun ⟨resp, seen'⟩ => ?_
    cases onSign resp with
    | none => simpa [← hfin log resp] using hpure st resp seen seen' (finish log resp H) out hnot
    | some _ => exact hpure st resp seen seen' false out hnot
  | succ rem ih =>
    intro log st seen out hnot
    rw [genericTrackLoop, genericTrackLoop]
    simp only [ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_congr fun ⟨resp, seen'⟩ => ?_
    cases onSign resp with
    | none => simpa [← hfin log resp] using hpure st resp seen seen' (finish log resp H) out hnot
    | some _ =>
      have hfm1 : ∀ m, patchNonceSlice a skSeed H f (.inl (a, skSeed, m)) = f m :=
        fun m => by simp [patchNonceSlice]
      simp only [hfm1, show ∀ R m, patchNonceSlice a skSeed H f (.inr (a, R, sk • g, m)) =
        H (.inr (a, R, sk • g, m)) from fun _ _ => rfl]
      by_cases hmem : skSeed ∈ seen'
      · have h0 (H' : EddsaDomain Salt Seed G M → F) (f' : M → F) (lg' : _) (st' : _) :
            ProbComp.eval
              (genericTrackLoop g a sk f' B onSign finish rem lg' st' H' seen') out = 0 :=
          not_not.mp (mt (PMF.mem_support_iff _ out).mpr fun hm =>
            hnot (mem_support_genericTrackLoop_mono g a sk f' B onSign finish rem lg' st' H'
              seen' hm hmem))
        simp [h0]
      · rw [ih _ _ seen' hnot, runTrackSeeds_nonHit_eq a skSeed H f _ seen hmem,
          show (fun m => patchNonceSlice a skSeed H f (.inl (a, skSeed, m))) = f from funext hfm1]

/-! ### Unified `BF-ROM` Coupling Theorem -/

private theorem abs_sub_bind_toReal_le {α : Type} [Fintype α]
    (μ : PMF α) (f g : α → PMF Bool) (b : α → ℝ)
    (hb : ∀ x, |((f x) true).toReal - ((g x) true).toReal| ≤ b x) :
    |((μ.bind f) true).toReal - ((μ.bind g) true).toReal| ≤ ∑ x : α, (μ x).toReal * b x := by
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hb x) ENNReal.toReal_nonneg

private theorem sum_hit_seed_le {Salt Seed G M F State Resp : Type} {P q T : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (g : G) (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool)
    (a : Salt) (sk : Fˣ) :
    let μ := O.toPMF.bind fun H => (uniformOracle M F).bind fun f =>
      ProbComp.eval (genericTrackLoop g a (sk : F) f B onSign finish q [] none H ∅)
    ∑ skSeed : Seed, ((μ.map Prod.snd).toOuterMeasure {s | skSeed ∈ s}).toReal ≤
      (((q + 1) * T : ℕ) : ℝ) := by
  intro μ
  have heq (skSeed : Seed) : ((μ.map Prod.snd).toOuterMeasure {s | skSeed ∈ s}).toReal =
      ∑ s : Finset Seed, if skSeed ∈ s then ((μ.map Prod.snd) s).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun s _ => by
      by_cases h : skSeed ∈ s
      · simpa [Set.indicator, h] using PMF.apply_ne_top (μ.map Prod.snd) s
      · simp [Set.indicator, h]]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : skSeed ∈ s <;> simp [Set.indicator, h]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun s _ => ?_).trans_eq
    (by rw [← Finset.mul_sum, Probability.PMF.sum_toReal (μ.map Prod.snd), mul_one])
  by_cases hs : s ∈ (μ.map Prod.snd).support
  · obtain ⟨⟨b, s'⟩, hmem, hs_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    dsimp only at hs_eq
    subst hs_eq
    simp only [μ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨H, -, f, -, hf⟩ := hmem
    have hcard : s'.card ≤ (q + 1) * T := by
      simpa using card_genericTrackLoop_le g a (sk : F) f hB onSign finish q [] none H ∅ hf
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ENNReal.toReal_nonneg
  · have h0 : (μ.map Prod.snd) s = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hs)
    rw [h0, ENNReal.toReal_zero, mul_zero, mul_zero]

private theorem genericDetLoop_eq_eager {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool)
    (H : EddsaDomain Salt Seed G M → F) :
    ∀ rem log st, genericDetLoop g a sk skSeed B onSign finish rem log st H =
      genericEagerLoop g a sk (fun m => H (.inl (a, skSeed, m))) B onSign finish rem log st H := by
  intro rem
  induction rem with
  | zero =>
    intro _ _
    rw [genericDetLoop, genericEagerLoop]
  | succ _ ih =>
    intro _ _
    rw [genericDetLoop, genericEagerLoop]
    exact congrArg _ (funext fun resp => by
      cases onSign resp with | none => rfl | some _ => exact ih _ _)

/-- Per-`(a, sk)` `(P, T)`-`BF-ROM` coupling bound between deterministic and memoized randomized
nonces. -/
private theorem generic_pair_abs_sub_le {Salt Seed G M F State Resp : Type} {P q T : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (g : G) (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (EddsaDomain Salt Seed G M → F) → Bool)
    (hfin : ∀ log resp H H', (∀ x, H (.inr x) = H' (.inr x)) →
      finish log resp H = finish log resp H')
    (a : Salt) (sk : Fˣ) :
    |(((PMF.uniformOfFintype Seed).bind fun skSeed => O.toPMF.bind fun H =>
        ProbComp.eval
          (genericDetLoop g a (sk : F) skSeed B onSign finish q [] none H)) true).toReal -
      (((PMF.uniformOfFintype Seed).bind fun _ => O.toPMF.bind fun H =>
        ProbComp.eval
          (genericRandLoop g a (sk : F) B onSign finish q [] [] none H)) true).toReal| ≤
      ((fixedNonceSeeds O a).card : ℝ) / (Fintype.card Seed : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  classical
  let μ := O.toPMF.bind fun H => (uniformOracle M F).bind fun f =>
    ProbComp.eval (genericTrackLoop g a (sk : F) f B onSign finish q [] none H ∅)
  have hμ_fst : μ.map Prod.fst = O.toPMF.bind fun H =>
      ProbComp.eval (genericRandLoop g a (sk : F) B onSign finish q [] [] none H) := by
    simp only [μ, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun H _ => ?_
    have hr := eval_genericEager_eq_rand g a (sk : F) H B onSign finish q [] [] none
    rw [BitFixingOracle.toPMF_of_fixed_eq_empty _ (by simp [tblFixedOracle, tblDom])] at hr
    exact (Probability.PMF.bind_congr_on_support _ _ _ fun f _ =>
      genericTrackLoop_map_fst g a (sk : F) f B onSign finish q [] none H ∅).trans hr
  refine (abs_sub_bind_toReal_le (PMF.uniformOfFintype Seed) _ _
    (fun skSeed => (if skSeed ∈ fixedNonceSeeds O a then (1 : ℝ) else 0) +
      ((μ.map Prod.snd).toOuterMeasure {s | skSeed ∈ s}).toReal) fun skSeed => ?_).trans ?_
  · by_cases hmem : skSeed ∈ fixedNonceSeeds O a
    · simp only [hmem, ↓reduceIte]
      have h01 (μ' : PMF Bool) : 0 ≤ (μ' true).toReal ∧ (μ' true).toReal ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one μ' true⟩
      have h1 := h01 (O.toPMF.bind fun H =>
        ProbComp.eval (genericDetLoop g a (sk : F) skSeed B onSign finish q [] none H))
      have h2 := h01 (O.toPMF.bind fun H =>
        ProbComp.eval (genericRandLoop g a (sk : F) B onSign finish q [] [] none H))
      have hs0 : 0 ≤ ((μ.map Prod.snd).toOuterMeasure {s | skSeed ∈ s}).toReal :=
        ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hmem, ↓reduceIte, zero_add]
      let ν := O.toPMF.bind fun H => (uniformOracle M F).bind fun f =>
        ProbComp.eval (genericTrackLoop g a (sk : F)
          (fun m => patchNonceSlice a skSeed H f (.inl (a, skSeed, m)))
          B onSign finish q [] none (patchNonceSlice a skSeed H f) ∅)
      have hν_fst : ν.map Prod.fst = O.toPMF.bind fun H =>
          ProbComp.eval (genericDetLoop g a (sk : F) skSeed B onSign finish q [] none H) := by
        simp only [ν, PMF.map_bind]
        conv_rhs => rw [toPMF_eq_bind_patchNonceSlice O a skSeed hmem, PMF.bind_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
          rw [PMF.bind_map]
          exact Probability.PMF.bind_congr_on_support _ _ _ fun f _ => by
            dsimp only [Function.comp_apply]
            rw [genericTrackLoop_map_fst, ← genericDetLoop_eq_eager]
      rw [← hν_fst, ← hμ_fst, abs_sub_comm]
      exact abs_sub_track_le μ ν (fun s => skSeed ∈ s) fun out hnot => by
        simp only [μ, ν, PMF.bind_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun H _ => congrArg (O.toPMF H * ·)
          (Finset.sum_congr rfl fun f _ => congrArg (uniformOracle M F f * ·)
            (genericTrackLoop_nonHit_eq g a (sk : F) skSeed H f B onSign finish
              (fun log resp => hfin log resp H (patchNonceSlice a skSeed H f) fun _ => rfl)
              q [] none ∅ hnot))
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← div_eq_mul_inv, inv_mul_eq_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (sum_hit_seed_le (q := q) g O B hB onSign finish a sk) (Nat.cast_nonneg _))

/-- Generic deterministic-nonce oracle loop parameterized by `onSign` and challenge-only
`finish`. -/
@[expose] public def genericDetOracleLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, log, st => do
    let pk := sk • g
    let resp ← B ⟨a, pk, st⟩
    match onSign resp with
    | none =>
      match finish log resp with
      | .inr b => return b
      | .inl (a', R, pk', m, k) =>
        let c ← ProbOracleComp.query (.inr (a', R, pk', m))
        return k c
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.query (.inl (a, skSeed, m))
        let R := r • g
        let c ← ProbOracleComp.query (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericDetOracleLoop g a sk skSeed B onSign finish rem' ((m, sig) :: log) (some (st', sig))

/-- Generic memoized randomized-nonce oracle loop parameterized by `onSign` and challenge-only
`finish`. -/
@[expose] public noncomputable def genericRandOracleLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ℕ → List (M × F) → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, tbl, log, st => do
    let pk := sk • g
    let resp ← B ⟨a, pk, st⟩
    match onSign resp with
    | none =>
      match finish log resp with
      | .inr b => return b
      | .inl (a', R, pk', m, k) =>
        let c ← ProbOracleComp.query (.inr (a', R, pk', m))
        return k c
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let (r, tbl') ← ProbOracleComp.sample (lookupOrSampleNonce tbl m)
        let R := r • g
        let c ← ProbOracleComp.query (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericRandOracleLoop g a sk B onSign finish rem' tbl' ((m, sig) :: log) (some (st', sig))

/-- Generic deterministic-nonce `BF-ROM` experiment. -/
@[expose] public noncomputable def genericDetExp {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    (g : G) (q : ℕ) (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skSeed ← ProbOracleComp.sample ($ᵗ Seed)
  genericDetOracleLoop g a (sk : F) skSeed B onSign (finish a (sk : F)) q [] none

/-- Generic memoized randomized-nonce `BF-ROM` experiment. -/
@[expose] public noncomputable def genericRandExp {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M]
    (g : G) (q : ℕ) (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  genericRandOracleLoop g a (sk : F) B onSign (finish a (sk : F)) q [] [] none

private theorem eval_genericDetOracleLoop_eq {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (H : EddsaDomain Salt Seed G M → F) :
    ∀ rem log st,
      ProbComp.eval ((genericDetOracleLoop g a sk skSeed B onSign finish rem log st).run
        fun d => pure (H d)) =
      ProbComp.eval (genericDetLoop g a sk skSeed B onSign
        (fun lg r H' => match finish lg r with
          | .inr b => b | .inl (a', R, pk', m, k) => k (H' (.inr (a', R, pk', m))))
        rem log st H) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _
    rw [genericDetOracleLoop, genericDetLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      cases onSign r with | some _ => simp | none => cases finish _ r <;> simp
  | succ _ ih =>
    intro _ _
    rw [genericDetOracleLoop, genericDetLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      cases onSign r with
      | none => cases finish _ r <;> simp
      | some _ => simpa [ProbOracleComp.run_query] using ih _ _

private theorem eval_genericRandOracleLoop_eq {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (H : EddsaDomain Salt Seed G M → F) :
    ∀ rem tbl log st,
      ProbComp.eval ((genericRandOracleLoop g a sk B onSign finish rem tbl log st).run
        fun d => pure (H d)) =
      ProbComp.eval (genericRandLoop g a sk B onSign
        (fun lg r H' => match finish lg r with
          | .inr b => b | .inl (a', R, pk', m, k) => k (H' (.inr (a', R, pk', m))))
        rem tbl log st H) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _
    rw [genericRandOracleLoop, genericRandLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      cases onSign r with | some _ => simp | none => cases finish _ r <;> simp
  | succ _ ih =>
    intro _ _ _
    rw [genericRandOracleLoop, genericRandLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      cases onSign r with
      | none => cases finish _ r <;> simp
      | some _ =>
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
          pure_bind, ProbComp.eval_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tbl'⟩ _ => ih tbl' _ _

/-- Unified `(P, T)`-`BF-ROM` distinguishing bound between deterministic and memoized randomized
nonces across uniform `(a, sk, skSeed)`. -/
public theorem generic_bfrom_abs_sub_le {Salt Seed G M F State Resp : Type} {P q T : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp →
      (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    (Game.advantage
      (bfromGame O (genericDetExp g q onSign finish) B)
      (bfromGame O (genericRandExp g q onSign finish) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  let fin' (a : Salt) (sk : F) (lg : List (M × EddsaSig G F)) (r : Resp)
      (H' : EddsaDomain Salt Seed G M → F) : Bool :=
    match finish a sk lg r with
    | .inr b => b | .inl (a', R, pk', m, k) => k (H' (.inr (a', R, pk', m)))
  have hD : bfromGame O (genericDetExp g q onSign finish) B =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Seed).bind fun skSeed => O.toPMF.bind fun H =>
          ProbComp.eval
            (genericDetLoop g a (sk : F) skSeed B onSign (fin' a (sk : F)) q [] none H) := by
    simp only [bfromGame, evalAgainstOracle, genericDetExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun sk _ => ?_
    rw [PMF.bind_comm]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun skSeed _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun H _ =>
        eval_genericDetOracleLoop_eq g a (sk : F) skSeed B onSign (finish a (sk : F)) H q [] none
  have hR : bfromGame O (genericRandExp g q onSign finish) B =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Seed).bind fun _ => O.toPMF.bind fun H =>
          ProbComp.eval
            (genericRandLoop g a (sk : F) B onSign (fin' a (sk : F)) q [] [] none H) := by
    simp only [bfromGame, evalAgainstOracle, genericRandExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    rw [PMF.bind_comm]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun sk _ =>
      (PMF.bind_const _ _).symm.trans (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun H _ =>
          eval_genericRandOracleLoop_eq g a (sk : F) B onSign (finish a (sk : F)) H q [] [] none)
  rw [Game.coe_advantage, hD, hR]
  refine (abs_sub_bind_toReal_le (PMF.uniformOfFintype Salt) _ _
    (fun a => ((fixedNonceSeeds O a).card : ℝ) / (Fintype.card Seed : ℝ) +
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ)) fun a =>
    (abs_sub_bind_toReal_le (PMF.uniformOfFintype Fˣ) _ _ _ fun sk =>
      generic_pair_abs_sub_le g O B hB onSign (fin' a (sk : F))
        (fun _ _ _ _ heq => by dsimp only [fin']; cases finish a (sk : F) _ _ <;> simp [heq])
        a sk).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (PMF.uniformOfFintype Fˣ),
        one_mul])).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
    one_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← Finset.sum_div]
  rw [inv_mul_eq_div, div_div, mul_comm (Fintype.card Seed : ℝ)]
  exact add_le_add (div_le_div_of_nonneg_right
    (by exact_mod_cast card_fixedNonceSeeds_sum_le O) (by positivity)) le_rfl

end Cslib.Crypto.AIROM.SaltedEdDSA
