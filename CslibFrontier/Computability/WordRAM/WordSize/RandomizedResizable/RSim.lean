/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.Resizable.Rename
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive-adversary simulation logic (`RSim`) for resizable randomized Word-RAM

Generic `WordSize`-independent simulation combinators (`RSim`, `RSimPred`, sequencing, branching,
looping, geometric exit, and `rand` rules), `rCode_rename_comp`, and disjoint-fiber tightness
(`iSup_disjoint_fiber_eq`).

## Main definitions

* `Cslib.WordRAM.WordSize.RSim`, `RSimPred`.

## Main results

* `iSup_disjoint_fiber_eq`, `rCode_rename_comp`, `rSim_mono`, `rSim_seq`, `rSim_branch_pos`,
  `rSim_branch_neg`, `rSim_loop_enter`, `rSim_loop_geometric`, `rSim_rand_step`,
  `rSim_of_execRCodeDist_rename_exact`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Tightness of disjoint halting fibers under a monotone probability family. -/
theorem iSup_disjoint_fiber_eq {α β : Type*} (μ : PMF α) (ν : ℕ → PMF β)
    (fib : α → Set β) (all : Set β)
    (hmono : ∀ a, Monotone fun t => (ν t).toOuterMeasure (fib a))
    (hsub : ∀ a, fib a ⊆ all) (hdisj : Pairwise fun a₁ a₂ => Disjoint (fib a₁) (fib a₂))
    (hle : ∀ a, μ a ≤ ⨆ t, (ν t).toOuterMeasure (fib a)) :
    (⨆ t, (ν t).toOuterMeasure all) = 1 ∧
      ∀ a, (⨆ t, (ν t).toOuterMeasure (fib a)) = μ a := by
  have hsum_t (t : ℕ) :
      (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure all := by
    have hunion : (⋃ a, fib a) ⊆ all := Set.iUnion_subset hsub
    refine le_trans ?_ ((ν t).toOuterMeasure.mono hunion)
    have hmem_ind : ∀ s : Set β, (ν t).toOuterMeasure s = ∑' b, s.indicator (ν t) b := fun s =>
      PMF.toOuterMeasure_apply (ν t) s
    change (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure (⋃ a, fib a)
    simp_rw [hmem_ind]
    rw [tsum_comm]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ ⋃ a, fib a
    · obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hb
      rw [Set.indicator_of_mem hb, tsum_eq_single a₀]
      · rw [Set.indicator_of_mem ha₀]
      · intro a hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) ha₀) _
    · rw [Set.indicator_of_notMem hb]
      exact le_of_eq (tsum_eq_zero_iff.mpr fun a =>
        Set.indicator_of_notMem (fun ha => hb (Set.mem_iUnion.mpr ⟨a, ha⟩)) _)
  have hsum_le : (∑' a, ⨆ t, (ν t).toOuterMeasure (fib a)) ≤ ⨆ t, (ν t).toOuterMeasure all := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    exact iSup_le fun t => (hsum_t t).trans (le_iSup (fun k => (ν k).toOuterMeasure all) t)
  have hall_eq : (⨆ t, (ν t).toOuterMeasure all) = 1 :=
    le_antisymm (iSup_le fun t => Cslib.Probability.PMF.toOuterMeasure_le_one (ν t) all)
      ((μ.tsum_coe ▸ tsum_le_tsum hle).trans hsum_le)
  have hzero : (∑' a, ((⨆ t, (ν t).toOuterMeasure (fib a)) - μ a)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp ?_)
    rw [← μ.tsum_coe, ← tsum_add, μ.tsum_coe, add_zero,
      tsum_congr fun a => add_tsub_cancel_of_le (hle a)]
    exact hsum_le.trans_eq hall_eq
  exact ⟨hall_eq, fun a => le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero a))
      (hle a)⟩


/-- Composing two register renamings on an `RCode` equals renaming by the composite map. -/
theorem rCode_rename_comp {B : Basis} {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k)
    (c : RCode B m) : (c.rename f).rename g = c.rename (g ∘ f) := by
  have hop (o : Op B m) : (o.rename f).rename g = o.rename (g ∘ f) := by
    cases o <;> rfl
  have hcd (cd : Cond m) : (cd.rename f).rename g = cd.rename (g ∘ f) := by
    cases cd <;> rfl
  induction c <;> simp_all [RCode.rename]

/-- Adaptive-adversary simulation judgment for compiled resizable `RCode`. -/
@[expose] def RSim {α : Type*} {n : ℕ} (w₂ L' : ℕ) (Rel : α → RData n → Prop) (c' : RCode .exact n)
    (x : RData n) (μ : PMF α) (T' : ℝ≥0∞) : Prop :=
  ∀ {p : RProgram .exact n} {pc : ℕ}, p.Contains pc (c'.assemble pc) →
    (∀ T_hor, (∀ y ∈ μ.support, ∀ u, Rel y u → DemonicSafeWithin w₂ L' T_hor p ⟨pc + c'.size, u⟩) →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc, x⟩) ∧
    (∀ N, supExpectedStepsWithin w₂ p N (.running ⟨pc, x⟩) ≤
      T' + ∑' y, μ y * ⨆ (u : RData n) (_ : Rel y u),
        supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩)) ∧
    (∀ E : Set (RCfg n), E ⊆ RCfg.haltedSet n →
      (∑' y, μ y * ⨅ (u : RData n) (_ : Rel y u), haltedReachSet w₂ p E (pc + c'.size) u) ≤
        haltedReachSet w₂ p E pc x)

/-- Single-predicate specialization of `RSim`. -/
abbrev RSimPred {r n : ℕ} (w₂ L' : ℕ) (Rel : RData r → RData n → Prop)
    (c' : RCode .exact n) (x : RData n) (P : RData r → Prop) (T' : ℝ≥0∞) : Prop :=
  RSim w₂ L' (fun (_ : Unit) u => ∃ y, P y ∧ Rel y u) c' x (PMF.pure ()) T'

/-- Monotonicity of `RSim` in time bound and postcondition relation. -/
theorem rSim_mono {α : Type*} {n w₂ L' : ℕ} {Rel₁ Rel₂ : α → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF α} {T₁ T₂ : ℝ≥0∞}
    (h : RSim w₂ L' Rel₁ c' x μ T₁) (hT : T₁ ≤ T₂)
    (hR : ∀ y ∈ μ.support, ∀ u, Rel₁ y u → Rel₂ y u) :
    RSim w₂ L' Rel₂ c' x μ T₂ := fun hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  refine ⟨fun T_hor hc => hs T_hor fun y hy u hu => hc y hy u (hR y hy u hu),
    fun N => (he N).trans (add_le_add hT (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      iSup₂_le fun u hu => le_iSup₂_of_le u (hR y hy u hu) le_rfl)),
    fun E hE => (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      le_iInf₂ fun u hu => iInf₂_le u (hR y hy u hu)).trans (hh E hE)⟩

/-- Monotonicity of `RSim` specialized to a pure source outcome. -/
theorem rSim_pure_mono {α β : Type*} {n w₂ L' : ℕ} {Rel₁ : α → RData n → Prop}
    {Rel₂ : β → RData n → Prop} {c' : RCode .exact n} {x : RData n} {a : α} {b : β}
    {T₁ T₂ : ℝ≥0∞} (h : RSim w₂ L' Rel₁ c' x (PMF.pure a) T₁) (hT : T₁ ≤ T₂)
    (hR : ∀ u, Rel₁ a u → Rel₂ b u) :
    RSim w₂ L' Rel₂ c' x (PMF.pure b) T₂ := fun hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  simp only [PMF.support_pure, Set.mem_singleton_iff, forall_eq,
    Cslib.Probability.PMF.tsum_pure_mul] at hs he hh ⊢
  exact ⟨fun T_hor hc => hs T_hor fun u hu => hc u (hR u hu),
    fun N => (he N).trans (add_le_add hT (iSup₂_le fun u hu => le_iSup₂_of_le u (hR u hu) le_rfl)),
    fun E hE => (le_iInf₂ fun u hu => iInf₂_le u (hR u hu)).trans (hh E hE)⟩

/-- Lift a deterministic/demonic `RDemonicExec` derivation into `RSim`. -/
theorem rSim_of_demonic {α : Type*} {n w₂ L' k : ℕ} {Rel : α → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {y : α}
    (h : RDemonicExec w₂ L' c' x k fun u => Rel y u) :
    RSim w₂ L' Rel c' x (PMF.pure y) k := fun hp =>
  ⟨fun T_hor hc => h.demonicSafeWithin_assemble hp (hc y (by simp)),
   fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     h.supExpectedStepsWithin_assemble hp,
   fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     h.le_haltedReachSet_assemble hp hE⟩

/-- Weaken an `RSim` derivation to `RSimPred`. -/
theorem rSim_to_rSimPred {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {P : RData r → Prop} {T' : ℝ≥0∞}
    (h : RSim w₂ L' Rel c' x μ T') (hP : ∀ y ∈ μ.support, P y) :
    RSimPred w₂ L' Rel c' x P T' := fun hp => by
  obtain ⟨hs, he, hh⟩ := rSim_mono (Rel₂ := fun _ u => ∃ y, P y ∧ Rel y u) h le_rfl
    (fun y hy u hu => ⟨y, hP y hy, hu⟩) hp
  simp only [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul] at he hh
  exact ⟨fun T_hor hc => hs T_hor fun _ _ u hu => hc () (by simp) u hu,
    fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using he N,
    fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using hh E hE⟩

/-- Sequential composition rule for `RSim`. -/
theorem rSim_seq {α β : Type*} {n w₂ L' : ℕ} {Rel₁ : α → RData n → Prop}
    {Rel₂ : β → RData n → Prop} {c₁ c₂ : RCode .exact n} {x : RData n} {μ₁ : PMF α}
    {μ₂ : α → PMF β} {T₁ : ℝ≥0∞} {T₂ : α → ℝ≥0∞}
    (h₁ : RSim w₂ L' Rel₁ c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ c₂ u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨hs₁, he₁, hh₁⟩ := h₁ hp.append_left
  refine ⟨fun T_hor hc => hs₁ T_hor fun y hy u hu =>
      (h₂ y hy u hu hp.seq_right).1 T_hor fun z hz v hv => by
      simpa [RCode.size, Nat.add_assoc] using
        hc z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩) v hv,
    fun N => (he₁ N).trans <| (add_le_add le_rfl <|
      (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
        (h₂ y hy u hu hp.seq_right).2.1 N).trans_eq <| by
          simp_rw [mul_add, tsum_add, RCode.size, Nat.add_assoc,
            ← Cslib.Probability.PMF.tsum_bind_mul]).trans_eq
      (add_assoc _ _ _).symm,
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu => by
        simpa [RCode.size, Nat.add_assoc] using (h₂ y hy u hu hp.seq_right).2.2 E hE).trans
        (hh₁ E hE)⟩

/-- Positive-branch rule for `RSim`. -/
theorem rSim_branch_pos {α : Type*} {n w₂ L' : ℕ} {Rel : α → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF α} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : cond.Holds x.toData) (h : RSim w₂ L' Rel pos x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 1) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_pos
  have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
  have hst := fun advStep =>
    stepRandResizable_branch_pos (w := w₂) (advStep := advStep) (s := ⟨pc, x⟩) hp.branch_head hc
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
      hs _ fun y hy u hu => by
        rw [← hpc, ← RCode.size]
        exact (hct y hy u hu).anti (by omega),
    fun N => by
      rw [RCode.size, hpc]
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl (he N))).trans_eq
        (by ac_rfl),
    fun E hE => by
      rw [RCode.size, hpc]
      exact le_trans (hh E hE)
        (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + neg.size + 2, x⟩) hst)⟩

/-- Negative-branch rule for `RSim`. -/
theorem rSim_branch_neg {α : Type*} {n w₂ L' : ℕ} {Rel : α → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF α} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : ¬cond.Holds x.toData) (h : RSim w₂ L' Rel neg x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 2) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_neg
  have hst := fun advStep =>
    stepRandResizable_branch_neg (w := w₂) (advStep := advStep) (s := ⟨pc, x⟩) hp.branch_head hc
  have hjp_step := fun v advStep =>
    stepRandResizable_jump (w := w₂) (advStep := advStep) (s := ⟨pc + 1 + neg.size, v⟩)
      hp.branch_jump
  have hsz : pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 := by
    rw [RCode.size]
    omega
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
      hs _ fun y hy v hv => demonicSafeWithin_of_pure (hct y hy v hv).frontier_le (hjp_step v)
        fun _ _ _ => by
          rw [← hsz]
          exact (hct y hy v hv).anti (by omega),
    fun N => by
      have hjp : (∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u), supExpectedStepsWithin w₂ p N
          (.running ⟨pc + 1 + neg.size, u⟩)) ≤ 1 + ∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.branch cond pos neg).size, u⟩) :=
        (tsum_le_tsum fun y => mul_le_mul_right (iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hjp_step u)).trans
            (add_le_add le_rfl (by
              rw [← hsz]
              exact le_iSup₂_of_le (α := ℝ≥0∞) u hu le_rfl))) _).trans_eq
          (by simp_rw [mul_add, tsum_add, mul_one, μ.tsum_coe])
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl ((he N).trans
        (add_le_add le_rfl hjp)))).trans_eq (by
          rw [← one_add_one_eq_two]
          ac_rfl),
    fun E hE => (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun u hu =>
      le_trans (iInf₂_le u hu) (by
        rw [hsz]
        exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, u⟩)
          (s₁ := ⟨pc + neg.size + pos.size + 2, u⟩) (hjp_step u))) _).trans
      (le_trans (hh E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + 1, x⟩) hst))⟩

/-- One-iteration loop-entry rule for `RSim`. -/
theorem rSim_loop_enter {α β : Type*} {n w₂ L' : ℕ} {Rel₁ : α → RData n → Prop}
    {Rel₂ : β → RData n → Prop} {loop body : RCode .exact n} {x : RData n} {μ₁ : PMF α}
    {μ₂ : α → PMF β} {T₁ : ℝ≥0∞} {T₂ : α → ℝ≥0∞} (hfr : x.frontier ≤ L') (hent : loop.Enters x body)
    (hfr₁ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → u.frontier ≤ L')
    (hb : RSim w₂ L' Rel₁ body x μ₁ T₁)
    (hl : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ loop u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ loop x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w₂) hent
  obtain ⟨hsb, heb, hhb⟩ := hb hbody
  have hbk := fun u advStep =>
    stepRandResizable_jump (w := w₂) (advStep := advStep) (s := ⟨k + body.size, u⟩) hback
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hstep fun _ _ _ =>
      hsb _ fun y hy u hu => demonicSafeWithin_of_pure (hfr₁ y hy u hu)
        (hbk u) fun _ _ _ =>
          (hl y hy u hu hp).1 _ fun z hz v hv =>
            (hct z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩) v hv).anti (by omega),
    fun N => by
      have htail : (∑' y, μ₁ y * ⨆ u, ⨆ (_ : Rel₁ y u), supExpectedStepsWithin w₂ p N
          (.running ⟨k + body.size, u⟩)) ≤ 1 + (∑' y, μ₁ y * T₂ y) +
          ∑' y, (μ₁.bind μ₂) y * ⨆ u, ⨆ (_ : Rel₂ y u),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + loop.size, u⟩) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hbk u)).trans
            (add_le_add le_rfl ((hl y hy u hu hp).2.1 N))).trans_eq (by
              simp_rw [mul_add, tsum_add, mul_one, μ₁.tsum_coe,
                ← Cslib.Probability.PMF.tsum_bind_mul, add_assoc])
      exact ((supExpectedStepsWithin_le_of_const hstep).trans (add_le_add le_rfl
        ((heb N).trans (add_le_add le_rfl htail)))).trans_eq (by
          rw [← one_add_one_eq_two]
          ac_rfl),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu =>
        le_trans ((hl y hy u hu hp).2.2 E hE)
          (haltedReachSet_le_of_const (s := ⟨k + body.size, u⟩) (s₁ := ⟨pc, u⟩) (hbk u))).trans
        (le_trans (hhb E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨k, x⟩) hstep))⟩

private theorem rSim_loop_geometric_expect {r n w₂ L' pc : ℕ} {p : RProgram .exact n}
    {Rel RelS : RData r → RData n → Prop} {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n}
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hp : p.Contains pc ((RCode.loop cond' body').assemble pc)) (N : ℕ) :
    ∀ k ≤ N, ∀ z u, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q z → RelS z u →
      supExpectedStepsWithin w₂ p k (.running ⟨pc, u⟩) ≤
        (if cond.Holds z.toData then (B_tgt + 2) / p_exit else 0) + 2 +
          ∑' y, Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body z y *
            ⨆ (v : RData n) (_ : Rel y v),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩) := by
  let g : RData r → Prop := fun u => cond.Holds u.toData
  set M := (B_tgt + 2) / p_exit
  set K := fun y => ⨆ (v : RData n) (_ : Rel y v),
    supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩)
  intro k
  induction k with
  | zero => simp
  | succ k ihk =>
    intro hk z u hzi hzu
    obtain ⟨hrel, _, hiff⟩ := hsub z u hzu
    rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
    · simp only [hc, ↓reduceIte]
      have h1 := ExecRCodeDist.supExpectedStepsWithin_succ_le_of_const (w := w₂) (n := k)
        (s := ⟨pc, u⟩) fun _ => stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head (hiff.mpr hc)
      have hb := (hbody z hi hc u hzu hp.loop_body).2.1 k
      have hrest : (∑' y, μ_body z y * ⨆ v, ⨆ (_ : RelS y v), supExpectedStepsWithin w₂ p k
          (.running ⟨pc + 2 + body'.size, v⟩)) ≤ 1 +
          ((∑' y, μ_body z y * if g y then M else 0) + 2 +
            ∑' y, Probability.PMF.loopExit g μ_body z y * K y) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support (μ_body z) fun y hy =>
          iSup₂_le fun v hv => (supExpectedStepsWithin_le_of_const fun _ =>
            stepRandResizable_jump (s := ⟨pc + 2 + body'.size, v⟩) hp.loop_back).trans
              (add_le_add le_rfl (ihk (Nat.le_of_succ_le hk) y v (hinv z hi hc y hy) hv))).trans_eq
          (by
            rw [Probability.PMF.loopExit_of_holds hp_pos hinv hp_exit hi hc,
              Cslib.Probability.PMF.tsum_bind_mul]
            simp_rw [mul_add, tsum_add, mul_one, ENNReal.tsum_mul_right,
              (μ_body z).tsum_coe, one_mul]
            rfl)
      have hdrift := Probability.PMF.loopStep_drift_bound (μ_body z) g (C := B_tgt + 2)
        hp_pos (hp_exit z hi hc)
      calc supExpectedStepsWithin w₂ p (k + 1) (.running ⟨pc, u⟩)
          ≤ 1 + (B_tgt + (1 + ((∑' y, μ_body z y * if g y then M else 0) + 2 +
              ∑' y, Probability.PMF.loopExit g μ_body z y * K y))) :=
            h1.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl hrest)))
        _ = (B_tgt + 2 + ∑' y, μ_body z y * if g y then M else 0) + 2 +
              ∑' y, Probability.PMF.loopExit g μ_body z y * K y := by
            rw [← one_add_one_eq_two]
            ac_rfl
        _ ≤ M + 2 + ∑' y, Probability.PMF.loopExit g μ_body z y * K y :=
            add_le_add (add_le_add hdrift le_rfl) le_rfl
    · simp only [show ¬cond.Holds z.toData from hc, ↓reduceIte, zero_add]
      rw [Probability.PMF.loopExit_of_not_holds (cond := g) hc, Cslib.Probability.PMF.tsum_pure_mul]
      refine ((ExecRCodeDist.supExpectedStepsWithin_succ_le_of_const (w := w₂) (n := k)
        (s := ⟨pc, u⟩) fun _ => stepRandResizable_branch_neg (s := ⟨pc, u⟩) hp.head
          (mt hiff.mp hc)).trans (add_le_add le_rfl (supExpectedStepsWithin_le_of_const fun _ =>
          stepRandResizable_jump (s := ⟨pc + 1, u⟩) hp.loop_exit))).trans ?_
      rw [← add_assoc, one_add_one_eq_two]
      exact add_le_add le_rfl (le_iSup₂_of_le u hrel (by
        simpa [RCode.size, Nat.add_assoc] using
          supExpectedStepsWithin_mono w₂ p _ (Nat.le_of_succ_le hk)))

/-- Unbounded geometric-exit loop rule for `RSim`. -/
theorem rSim_loop_geometric {r n w₂ L' : ℕ} {Rel RelS : RData r → RData n → Prop}
    {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n} {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞} {src : RData r} {x : RData n}
    (hp_pos : 0 < p_exit)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hsrc : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q src) (hx : RelS src x) :
    RSim w₂ L' Rel (.loop cond' body') x
      (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body src)
      ((B_tgt + 2) / p_exit + 2) := fun {p pc} hp => by
  refine ⟨fun T_hor hct => ?_,
    fun N => (rSim_loop_geometric_expect hp_pos hsub hinv hp_exit hbody hp N N le_rfl
      src x hsrc hx).trans (add_le_add (add_le_add (by split_ifs <;> simp) le_rfl) le_rfl),
    fun E hE => ExecRCodeDist.haltedReachSet_loop_geometric hp hp_pos
      (fun z u h => ⟨(hsub z u h).1, (hsub z u h).2.2⟩) hinv hp_exit
      (fun z hi hc u hzu => (hbody z hi hc u hzu hp.loop_body).2.2 E hE) hsrc hx⟩
  have hmain : ∀ k ≤ T_hor, ∀ z u,
      Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q z → RelS z u →
      (∀ y ∈ (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body z).support,
        ∀ v, Rel y v →
        DemonicSafeWithin w₂ L' T_hor p ⟨pc + (RCode.loop cond' body').size, v⟩) →
      DemonicSafeWithin w₂ L' k p ⟨pc, u⟩ := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk z u hzi hzu hcz
      obtain ⟨hrel, hfr, hiff⟩ := hsub z u hzu
      rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
      · refine demonicSafeWithin_of_pure hfr
          (fun _ => stepRandResizable_branch_pos hp.head (hiff.mpr hc)) fun _ k₁ hk₁ =>
          (hbody z hi hc u hzu hp.loop_body).1 k₁ fun y hy v hv =>
            demonicSafeWithin_of_pure (hsub y v hv).2.1
              (fun _ => stepRandResizable_jump hp.loop_back) fun _ k₂ hk₂ =>
              ihk k₂ (by omega) (by omega) y v (hinv z hi hc y hy) hv fun w hw =>
                hcz w (by rw [Probability.PMF.loopExit_of_holds hp_pos hinv hp_exit hi hc]
                          exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hw⟩)
      · refine demonicSafeWithin_of_pure hfr
          (fun _ => stepRandResizable_branch_neg hp.head (mt hiff.mp hc)) fun _ _ _ =>
          demonicSafeWithin_of_pure hfr
            (fun _ => stepRandResizable_jump hp.loop_exit) fun _ _ _ => by
            simpa [RCode.size, Nat.add_assoc] using
              (hcz z (by
                rw [Probability.PMF.loopExit_of_not_holds
                  (cond := fun u : RData r => cond.Holds u.toData) hc]
                simp) u hrel).anti (by omega)
  exact hmain T_hor le_rfl src x hsrc hx hct

/-- Single native `RCode.rand` simulation rule for `RSim`. -/
theorem rSim_rand_step {m n w₂ L' : ℕ} {Rel : RData m → RData n → Prop}
    {d s : Fin m} {d' s' : Fin n} {u : RData m} {x : RData n} {T : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hreg : x.regs s' = u.regs s) (hfit : Fits w₂ (x.regs s'))
    (hT : 1 ≤ T) (hset : ∀ k : Fin (u.regs s + 1), Rel (u.set d k.val) (x.set d' k.val)) :
    RSim w₂ L' Rel (.rand d' s') x
      ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val) T := fun {p pc} hp => by
  have huc : ∀ {a b : ℕ} (hab : a = b) (j : Fin (a + 1)),
      (ProbComp.unifFin b).eval (finCongr (congrArg Nat.succ hab) j) =
        (ProbComp.unifFin a).eval j := by
    rintro a _ rfl j
    rfl
  refine ⟨fun T_hor hct => demonicSafeWithin_of_rand hfr hp.head hfit fun j _ _ => by
      let k : Fin (u.regs s + 1) := ⟨j.val, hreg ▸ j.isLt⟩
      have hmem : u.set d k.val ∈
          ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨k, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ k, rfl⟩
      exact (hct (u.set d k.val) hmem _ (hset k)).anti (by omega),
    fun N => iSup_le fun adv => (expectedStepsWithinAdv_running_le w₂ adv p N ⟨pc, x⟩).trans (by
      rw [stepRandResizable_rand_of_fits hp.head hfit, ProbComp.expect_bind,
        Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine add_le_add hT (tsum_le_tsum fun j => ?_)
      dsimp only
      rw [huc hreg j, ProbComp.expect_pure]
      exact mul_le_mul_right (le_iSup₂ (f := fun v (_ : Rel (u.set d j.val) v) =>
        supExpectedStepsWithin w₂ p N (.running ⟨pc + 1, v⟩))
        (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine (tsum_le_tsum fun j => ?_).trans (haltedReachSet_le_of_rand hE hp.head hfit)
      rw [huc hreg j]
      exact mul_le_mul_right (iInf₂_le (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _⟩

/-- Lift a renamed `ExecRCodeDist` derivation into `RSim`. -/
theorem rSim_of_execRCodeDist_rename_exact {m n w₂ L_peak : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : RCode .exact m} {x : RData n} {μ : PMF (RData m)} {T' : ℝ≥0∞}
    (h : ExecRCodeDist w₂ c (x.comap f) μ T' L_peak) :
    RSim w₂ L_peak (fun y v => v = y.extend f x) (c.rename f) x μ T' := fun hp => by
  have hr := h.rename hf
  refine ⟨fun T_hor hc => hr.demonicSafeWithin_assemble le_rfl hp fun u hu => ?_,
    fun N => (hr.supExpectedStepsWithin_assemble hp N).trans_eq <| congrArg (T' + ·) ?_,
    fun E hE => (le_of_eq ?_).trans (hr.le_haltedReachSet_assemble hp hE)⟩
  · supp_cases hu with ⟨y, hy, rfl⟩
    exact hc y hy _ rfl
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    simp only [iSup_iSup_eq_left]
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    simp only [iInf_iInf_eq_left]


end Cslib.WordRAM.WordSize
