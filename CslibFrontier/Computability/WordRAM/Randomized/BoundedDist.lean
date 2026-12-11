/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Tactic.SuppCases

/-!
# Frontier-bounded compositional distributional execution (`ExecCodeDistBounded`)

Instantiates `Cslib.WordRAM.ExecCodeDistBy` with `Cslib.WordRAM.ExecRandBounded w L`,
requiring every load and store inside its base randomized leaves to address memory strictly below
`L`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- Access-bounded compositional distributional execution requiring all leaf loads and stores to
stay strictly below address `L`. -/
abbrev ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
  ExecCodeDistBy (ExecRandBounded w L)

namespace ExecCodeDistBounded

variable {B : Basis} {r w L : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y : Data r}
  {μ μ₁ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Alias for `ExecCodeDistBy.of_execRand` specialized to `ExecRandBounded w L`. -/
theorem of_execRandBounded {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) :=
  ExecCodeDistBy.of_execRand h

/-- Alias for `ExecCodeDistBy.mono` specialized to `ExecCodeDistBounded w L`. -/
theorem mono (h : ExecCodeDistBounded w L c x μ T) (hle : T ≤ T') :
    ExecCodeDistBounded w L c x μ T' :=
  ExecCodeDistBy.mono h hle

/-- Alias for `ExecCodeDistBy.seq` specialized to `ExecCodeDistBounded w L`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ExecCodeDistBy.seq h₁ h₂

/-- Alias for `ExecCodeDistBy.branch_pos` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecCodeDistBounded w L pos x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1) :=
  ExecCodeDistBy.branch_pos hc h

/-- Alias for `ExecCodeDistBy.branch_neg` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecCodeDistBounded w L neg x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2) :=
  ExecCodeDistBy.branch_neg hc h

/-- Alias for `ExecCodeDistBy.loop_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loop_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loop_geometric` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_geometric (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x) :
    ExecCodeDistBounded w L (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
      ((B_body + 2) / p_exit + 2) :=
  ExecCodeDistBy.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDistBounded w L c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDistBounded w L c x μ' T' :=
  ExecCodeDistBy.congr_dist h hμ hT

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDistBounded w L c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w L c₂ y μ T₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem toExecCodeDist (h : ExecCodeDistBounded w L c x μ T) : ExecCodeDist w c x μ T :=
  h.mono_leaf fun hm => hm.toExecRand

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem of_execBoundedExact {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (ExecRandBounded.of_execBoundedExact h)

private theorem execRandBounded_of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  have stepPure {a : Data r} {k : ℕ} (ha : Inv a) {z : Data r × ℕ}
      (hz : z ∈ (pure (a, k) : ProbComp (Data r × ℕ)).support) : Inv z.1 := by
    supp_cases hz
    exact ha
  have stepMap {m₁ : ProbComp (Data r × ℕ)} (f : ℕ → ℕ) (hi₁ : ∀ z ∈ m₁.support, Inv z.1)
      {z : Data r × ℕ} (hz : z ∈ ((fun u => (u.1, f u.2)) <$> m₁).support) : Inv z.1 := by
    supp_cases hz with ⟨u, hu, rfl⟩
    exact hi₁ u hu
  have stepBind {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
      (f : ℕ → ℕ → ℕ) (hi₂ : ∀ z ∈ m₁.support, ∀ u ∈ (m₂ z.1).support, Inv u.1)
      {z : Data r × ℕ}
      (hz : z ∈ (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, f a.2 b.2)).support) : Inv z.1 := by
    supp_cases hz with ⟨a, ha, b, hb, rfl⟩
    exact hi₂ a ha b hb
  induction h with
  | skip => exact ⟨Cslib.Program.ExecRand.skip, fun _ => stepPure hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨.op hb hy, fun _ => stepPure hyi⟩
  | @rand dst src a hfit =>
    refine ⟨.rand hfit, fun z hz => ?_⟩
    supp_cases hz with ⟨k, rfl⟩
    exact hRand a dst src k.val hx (Nat.lt_succ_iff.mp k.isLt)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.seq h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (· + ·) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩
  | branch_pos ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_pos ht h1, fun _ => stepMap (· + 1) hi1⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun _ => stepMap (· + 2) hi1⟩
  | loop_exit ht => exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun _ => stepPure hx⟩
  | loop_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (fun a b => a + b + 2) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩
  | loopUntil_exit ht => exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht, fun _ => stepPure hx⟩
  | loopUntil_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (fun a b => a + b + 2) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩

/-- Convert an `ExecCodeDist` derivation preserved by an invariant `Inv` enforcing `BoundedAccess L`
into `ExecCodeDistBounded w L` (useful unconditionally at `L = 2 ^ w` with `Inv := Data.Bounded w`).
-/
theorem of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    (hx : Inv x) (h : ExecCodeDist w c x μ T) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, Inv y := by
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hi⟩ := execRandBounded_of_inv Inv hOp hRand hx hm
    exact ⟨.of_execRandBounded hmb, fun y hy => by
      rw [ProbComp.support_eval] at hy
      supp_cases hy
      exact hi _ ‹_›⟩
  | mono _ hle ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.mono hb hle, hi⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | branch_pos hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_pos hc hb, hi⟩
  | branch_neg hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_neg hc hb, hi⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | @loop_geometric t _ I Q μ_body _ _ _ a hp hpt _ hB hinv hpx ha ihb =>
    have liftS {z} (hs : Probability.PMF.LoopStateInv t.Holds I Q z) (hi : Inv z) :
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) z :=
      hs.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2, hi⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hi⟩)
    have hinv' : ∀ z, I z ∧ Inv z → t.Holds z → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) y :=
      fun z ⟨hzI, hzInv⟩ hc y hy => liftS (hinv z hzI hc y hy) ((ihb z hzI hc hzInv).2 y hy)
    exact ⟨.loop_geometric (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1) (fun z ⟨hzI, _⟩ => hB z hzI)
      hinv' (fun z ⟨hzI, _⟩ => hpx z hzI) (liftS ha hx),
      fun y hy => (Probability.PMF.mem_support_loopExit hp hinv' (fun z ⟨hzI, _⟩ => hpx z hzI)
        (liftS ha hx) hy).1.2.2⟩

end ExecCodeDistBounded

end Cslib.WordRAM
end
