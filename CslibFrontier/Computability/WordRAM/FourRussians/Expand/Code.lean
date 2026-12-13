/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Trace
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SuppCases

/-!
# Basis-polymorphic macro expansion for structured Word-RAM code

Defines `Cslib.WordRAM.FourRussians.expandCode`, the operation-predicate witness
`Cslib.WordRAM.FourRussians.Code.AllOps`, and semantic lifting theorems across trace, bounded,
bounded-randomized, and distributional Word-RAM executions, together with shared geometric loop-exit
and sequential PMF composition helpers for the resizable counterpart.

## Main definitions

* `Cslib.WordRAM.FourRussians.expandCode`, `Cslib.WordRAM.FourRussians.Code.AllOps`:
  structured code macro expansion and per-op predicate.

## Main results

* `Cslib.WordRAM.FourRussians.Code.allOps_true`,
  `Cslib.WordRAM.FourRussians.expandCode_not_readsWidth`: trivial `AllOps` and width-blindness.
* `Cslib.WordRAM.FourRussians.expandCode_traceExec`,
  `Cslib.WordRAM.FourRussians.expandCode_execBounded_inv`,
  `Cslib.WordRAM.FourRussians.expandCode_execBounded`,
  `Cslib.WordRAM.FourRussians.expandCode_execRandBounded_inv`,
  `Cslib.WordRAM.FourRussians.expandCode_execCodeDistBy_inv`,
  `Cslib.WordRAM.FourRussians.expandCode_execCodeDist_inv`: dilated semantic lifting theorems.
* `Cslib.WordRAM.FourRussians.mul_add_two_le`, `Cslib.WordRAM.FourRussians.bind_dist_step`,
  `Cslib.WordRAM.FourRussians.nat_le_mul_of_one_le`,
  `Cslib.WordRAM.FourRussians.mul_geom_bound_le`,
  `Cslib.WordRAM.FourRussians.loopExit_geom_lift`: shared scaling and PMF composition helpers.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.Probability
open scoped ENNReal

/-- Replace every `.op o` in `Code B r` by `compileOp o` and rename conditions and `rand`
registers along `liftReg`. -/
@[expose] def expandCode {B B' : Basis} {r r' : ℕ}
    (compileOp : Op B r → Code B' r') (liftReg : Fin r → Fin r') : Code B r → Code B' r'
  | .skip => .skip
  | .op o => compileOp o
  | .rand dst src => .rand (liftReg dst) (liftReg src)
  | .seq c₁ c₂ => .seq (expandCode compileOp liftReg c₁) (expandCode compileOp liftReg c₂)
  | .branch t pos neg =>
    .branch (t.rename liftReg) (expandCode compileOp liftReg pos)
      (expandCode compileOp liftReg neg)
  | .loop t body => .loop (t.rename liftReg) (expandCode compileOp liftReg body)
  | .loopUntil t body => .loopUntil (t.rename liftReg) (expandCode compileOp liftReg body)

/-- Predicate requiring every operation node inside `c` to satisfy `P`. -/
@[expose] def Code.AllOps {B : Basis} {r : ℕ} (P : Op B r → Prop) : Code B r → Prop
  | .skip | .rand _ _ => True
  | .op o => P o
  | .seq c₁ c₂ | .branch _ c₁ c₂ => Code.AllOps P c₁ ∧ Code.AllOps P c₂
  | .loop _ body | .loopUntil _ body => Code.AllOps P body

/-- Every `Code` satisfies the trivial all-true `Code.AllOps` predicate. -/
theorem Code.allOps_true {B : Basis} {r : ℕ} (c : Code B r) :
    Code.AllOps (fun _ => True) c := by induction c <;> simp_all [Code.AllOps]

/-- `expandCode` preserves width-blindness (`¬ReadsWidth`) when `compileOp` does on every op. -/
theorem expandCode_not_readsWidth {B B' : Basis} {r r' : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} {c : Code B r}
    (hOp : ∀ o, ¬o.ReadsWidth → ¬(compileOp o).ReadsWidth) (hc : ¬c.ReadsWidth) :
    ¬(expandCode compileOp liftReg c).ReadsWidth := by
  induction c <;> simp_all [expandCode, Code.ReadsWidth]

private theorem expandCode_traceExec_aux {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : List Probe → Data r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y ts, o.eval w x = some y → Inv (o.probes x ++ ts) x → ExecWithin w
      (compileOp o) (emb x) (emb y) K ∧ Inv ts y)
    {c : Code B r} {x y : Data r} {n : ℕ} {ts : List Probe} (suf : List Probe)
    (h : TraceExec w c x y n ts) (hinv : Inv (ts ++ suf) x) :
    ExecWithin w (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) ∧ Inv suf y := by
  induction h generalizing suf with
  | skip => exact ⟨Cslib.Program.ExecWithin.skip, hinv⟩
  | op ho => simpa only [expandCode, Nat.mul_one] using hOp _ _ _ suf ho hinv
  | @seq _ _ _ _ _ _ _ ts₁ us₁ _ _ ih₁ ih₂ =>
    obtain ⟨he₁, hy⟩ := ih₁ (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨he₂, hz⟩ := ih₂ suf hy
    exact ⟨by simpa only [expandCode, Nat.mul_add] using he₁.seq he₂, hz⟩
  | branch_pos hc _ ih =>
    obtain ⟨he, hy⟩ := ih suf hinv
    exact ⟨.mono (.branch_pos ((hcond _ _).mpr hc) he) (by nlinarith), hy⟩
  | branch_neg hc _ ih =>
    obtain ⟨he, hy⟩ := ih suf hinv
    exact ⟨.mono (.branch_neg (mt (hcond _ _).mp hc) he) (by nlinarith), hy⟩
  | loop_exit hc => exact ⟨.mono (.loop_exit (mt (hcond _ _).mp hc)) (by nlinarith), hinv⟩
  | @loop_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    obtain ⟨heb, hy⟩ := ihb (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨hel, hz⟩ := ihl suf hy
    exact ⟨.mono (.loop_iter ((hcond _ _).mpr hc) heb hel) (by nlinarith), hz⟩
  | loopUntil_exit hc =>
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_exit ((hcond _ _).mpr hc)) (by nlinarith),
      hinv⟩
  | @loopUntil_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    obtain ⟨heb, hy⟩ := ihb (us₁ ++ suf) (List.append_assoc ts₁ us₁ suf ▸ hinv)
    obtain ⟨hel, hz⟩ := ihl suf hy
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_iter (mt (hcond _ _).mp hc) heb hel)
      (by nlinarith), hz⟩

theorem expandCode_traceExec {B B' : Basis} {r r' w K : ℕ} {compileOp : Op B r → Code B' r'}
    {liftReg : Fin r → Fin r'} (emb : Data r → Data r') (Inv : List Probe → Data r → Prop)
    (hK : 1 ≤ K) (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y ts, o.eval w x = some y → Inv (o.probes x ++ ts) x →
      ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv ts y)
    {c : Code B r} {x y : Data r} {n : ℕ} {ts : List Probe} (h : TraceExec w c x y n ts)
    (hinv : Inv ts x) : ExecWithin w (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) :=
  (expandCode_traceExec_aux emb Inv hK hcond hOp [] h (by simpa using hinv)).1

theorem expandCode_execBounded_inv {B B' : Basis} {r r' w L L' K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y, OpOk o → o.BoundedAccess L x → Inv x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x y : Data r} {T : ℕ} (hinv : Inv x)
    (h : ExecBounded w L c x y T) :
    ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * T) ∧ Inv y := by
  rcases h with ⟨n, hn, hex⟩
  suffices hmain :
      ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * n) ∧ Inv y from
    ⟨ExecBounded.mono hmain.1 (Nat.mul_le_mul_left K hn), hmain.2⟩
  induction hex with
  | skip => exact ⟨ExecBoundedExact.skip.within, hinv⟩
  | op hb ho =>
    obtain ⟨hy', hy⟩ := hOp _ _ _ hCode hb hinv ho
    exact ⟨by simpa only [expandCode, Nat.mul_one] using hy', hy⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hy⟩ := ih₁ hCode.1 hinv (by omega)
    obtain ⟨h2, hz⟩ := ih₂ hCode.2 hy (by omega)
    exact ⟨by simpa only [expandCode, Nat.mul_add] using h1.seq h2, hz⟩
  | branch_pos hc _ ih =>
    obtain ⟨hb, hy⟩ := ih hCode.1 hinv (by omega)
    exact ⟨.mono (.branch_pos ((hcond _ _).mpr hc) hb) (by nlinarith), hy⟩
  | branch_neg hc _ ih =>
    obtain ⟨hb, hy⟩ := ih hCode.2 hinv (by omega)
    exact ⟨.mono (.branch_neg (mt (hcond _ _).mp hc) hb) (by nlinarith), hy⟩
  | loop_exit hc => exact ⟨.mono (.loop_exit (mt (hcond _ _).mp hc)) (by nlinarith), hinv⟩
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨hb, hy⟩ := ihb hCode hinv (by omega)
    obtain ⟨hl, hz⟩ := ihl hCode hy (by omega)
    exact ⟨.mono (.loop_iter ((hcond _ _).mpr hc) hb hl) (by nlinarith), hz⟩
  | loopUntil_exit hc =>
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_exit ((hcond _ _).mpr hc)) (by nlinarith),
      hinv⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨hb, hy⟩ := ihb hCode hinv (by omega)
    obtain ⟨hl, hz⟩ := ihl hCode hy (by omega)
    exact ⟨.mono (Cslib.Program.ExecWithin.loopUntil_iter (mt (hcond _ _).mp hc) hb hl)
      (by nlinarith), hz⟩

theorem expandCode_execBounded {B B' : Basis} {r r' w L L' K : ℕ} {compileOp : Op B r → Code B' r'}
    {liftReg : Fin r → Fin r'} (emb : Data r → Data r') (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hOp : ∀ o x y, o.BoundedAccess L x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K)
    {c : Code B r} {x y : Data r} {T : ℕ} (h : ExecBounded w L c x y T) :
    ExecBounded w L' (expandCode compileOp liftReg c) (emb x) (emb y) (K * T) :=
  (expandCode_execBounded_inv emb (fun _ => True) (fun _ => True) hK hcond
    (fun o x y _ hb _ ho => ⟨hOp o x y hb ho, trivial⟩) (Code.allOps_true c) trivial h).1

/-- Scale `c` by `K ≥ 1` in `ℝ≥0∞`: `c ≤ K * c`. -/
theorem nat_le_mul_of_one_le {c K : ℕ} (hK : 1 ≤ K) : (c : ℝ≥0∞) ≤ (K : ℝ≥0∞) * c := by
  simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hK : (1 : ℝ≥0∞) ≤ K) (by positivity)

private def RandMatch {α β : Type} (emb : α → β) (Q : α → Prop) (K : ℕ)
    (m : ProbComp (α × ℕ)) (m' : ProbComp (β × ℕ)) : Prop :=
  (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map emb ∧
  ProbComp.expect m' (fun z : β × ℕ => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
    ProbComp.expect m (fun z : α × ℕ => (z.2 : ℝ≥0∞)) ∧
  (∀ z' ∈ m'.support, ∃ z ∈ m.support, z'.1 = emb z.1 ∧ z'.2 ≤ K * z.2 ∧ Q z.1) ∧
  ∀ z ∈ m.support, Q z.1

private theorem bind_step_expect_le {α β : Type} (emb : α → β) {K : ℕ} (hK : 1 ≤ K) (c : ℕ)
    (m₁ : ProbComp (α × ℕ)) (m₁' : ProbComp (β × ℕ)) (m₂ : α → ProbComp (α × ℕ))
    (m₂' : β → ProbComp (β × ℕ)) (heval : (Prod.fst <$> m₁').eval = (Prod.fst <$> m₁).eval.map emb)
    (hexp₁ : ProbComp.expect m₁' (fun z : β × ℕ => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
      ProbComp.expect m₁ (fun z : α × ℕ => (z.2 : ℝ≥0∞)))
    (hexp₂ : ∀ a ∈ (Prod.fst <$> m₁).eval.support,
      ProbComp.expect (m₂' (emb a)) (fun u : β × ℕ => (u.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
        ProbComp.expect (m₂ a) (fun u : α × ℕ => (u.2 : ℝ≥0∞))) :
    ProbComp.expect (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c))
        (fun u : β × ℕ => (u.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) * ProbComp.expect (do
      let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c)) (fun u : α × ℕ => (u.2 : ℝ≥0∞)) := by
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const]
  have hExp {γ : Type} (m : ProbComp (γ × ℕ)) (f : γ → ℝ≥0∞) :
      ProbComp.expect m (fun z => f z.1) = ∑' x, (Prod.fst <$> m).eval x * f x :=
    (ProbComp.expect_map Prod.fst m f).symm
  have h2 : ProbComp.expect m₁' (fun z => ProbComp.expect (m₂' z.1) fun u => (u.2 : ℝ≥0∞)) ≤
      (K : ℝ≥0∞) *
        ProbComp.expect m₁ (fun z => ProbComp.expect (m₂ z.1) fun u => (u.2 : ℝ≥0∞)) := by
    rw [hExp m₁' (fun b => ProbComp.expect (m₂' b) fun u => (u.2 : ℝ≥0∞)),
      hExp m₁ (fun a => ProbComp.expect (m₂ a) fun u => (u.2 : ℝ≥0∞)),
      heval, Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ (Prod.fst <$> m₁).eval.support
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hexp₂ a ha) (by positivity)
    · simp only [not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha), zero_mul, mul_zero, le_refl]
  rw [add_right_comm, mul_add, mul_add, add_right_comm ((K : ℝ≥0∞) * _)]
  exact add_le_add (add_le_add hexp₁ (nat_le_mul_of_one_le (c := c) hK)) h2

private theorem bind_eval_fst_map {α β : Type} (emb : α → β) (c : ℕ) (m₁ : ProbComp (α × ℕ))
    (m₁' : ProbComp (β × ℕ)) (m₂ : α → ProbComp (α × ℕ)) (m₂' : β → ProbComp (β × ℕ))
    (hm₁' : (Prod.fst <$> m₁').eval = (Prod.fst <$> m₁).eval.map emb) (hm₂' : ∀ z ∈ m₁.support,
      (Prod.fst <$> m₂' (emb z.1)).eval = (Prod.fst <$> m₂ z.1).eval.map emb) :
    (Prod.fst <$> (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c))).eval = (Prod.fst <$>
      (do let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c))).eval.map emb := by
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hl : (m₁'.eval.bind fun a => (m₂' a.1).eval.bind fun a => PMF.pure a.1) =
      (Prod.fst <$> m₁').eval.bind fun b => PMF.map Prod.fst (m₂' b).eval := by
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rfl
  have hr : (m₁.eval.bind fun a => (m₂ a.1).eval.bind fun a => PMF.pure (emb a.1)) =
      (Prod.fst <$> m₁).eval.bind fun a => PMF.map emb (PMF.map Prod.fst (m₂ a).eval) := by
    simp only [ProbComp.eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  rw [hl, hr, hm₁', PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  simpa only [Function.comp_def, ProbComp.eval_map] using hm₂' z (ProbComp.support_eval m₁ ▸ hz)

private theorem bind_rand_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : β → ProbComp (β × ℕ) → Prop} {R : ProbComp (β × ℕ) → Prop} {K : ℕ} (c : ℕ)
    (hK : 1 ≤ K) {m₁ : ProbComp (α × ℕ)} {m₁' : ProbComp (β × ℕ)} {m₂ : α → ProbComp (α × ℕ)}
    (hm₁' : RandMatch emb Q K m₁ m₁')
    (hP_uniq : ∀ d' m₁ m₂, P d' m₁ → P d' m₂ → m₁ = m₂)
    (hmk : ∀ m₂' : β → ProbComp (β × ℕ), (∀ z' ∈ m₁'.support, P z'.1 (m₂' z'.1)) →
      R (do let z ← m₁'; let u ← m₂' z.1; pure (u.1, z.2 + u.2 + c)))
    (ih₂ : ∀ z ∈ m₁.support, Q z.1 → ∃ m₂', P (emb z.1) m₂' ∧ RandMatch emb Q K (m₂ z.1) m₂') :
    ∃ m'', R m'' ∧ RandMatch emb Q K
      (do let z ← m₁; let u ← m₂ z.1; pure (u.1, z.2 + u.2 + c)) m'' := by
  classical
  let m₂' : β → ProbComp (β × ℕ) := fun d' =>
    if hd : ∃ z ∈ m₁.support, Q z.1 ∧ emb z.1 = d' then
      Classical.choose (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1)
    else pure (d', 0)
  have hm₂'_at : ∀ z ∈ m₁.support, Q z.1 → P (emb z.1) (m₂' (emb z.1)) ∧
      RandMatch emb Q K (m₂ z.1) (m₂' (emb z.1)) := fun z hz hq => by
    have hd : ∃ z₀ ∈ m₁.support, Q z₀.1 ∧ emb z₀.1 = emb z.1 := ⟨z, hz, hq, rfl⟩
    have hP_ch : P (emb z.1) (m₂' (emb z.1)) := by
      have hm_ch : m₂' (emb z.1) =
          Classical.choose (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1) := by
        simp only [m₂', dite_eq_left_of_eq_true (eq_true hd)]
      have h1 : P (emb hd.choose.1) (m₂' (emb z.1)) := by
        rw [hm_ch]
        exact (Classical.choose_spec (ih₂ hd.choose hd.choose_spec.1 hd.choose_spec.2.1)).1
      exact Eq.subst (motive := fun d' => P d' (m₂' (emb z.1))) hd.choose_spec.2.2 h1
    obtain ⟨m_z, hm_z_P, hm_z_rm⟩ := ih₂ z hz hq
    have heq : m₂' (emb z.1) = m_z := hP_uniq (emb z.1) _ m_z hP_ch hm_z_P
    rw [heq]
    exact ⟨hm_z_P, hm_z_rm⟩
  refine ⟨_, hmk m₂' fun z' hz' => ?_,
    bind_eval_fst_map emb c m₁ m₁' m₂ m₂' hm₁'.1 fun z hz =>
      (hm₂'_at z hz (hm₁'.2.2.2 z hz)).2.1,
    bind_step_expect_le emb hK c m₁ m₁' m₂ m₂' hm₁'.1 hm₁'.2.1 fun a ha => ?_,
    fun u' hu' => ?_, fun u hu => ?_⟩
  · obtain ⟨z, hz, h1, _, hq⟩ := hm₁'.2.2.1 z' hz'
    exact h1 ▸ (hm₂'_at z hz hq).1
  · obtain ⟨z, hz, rfl⟩ := by simpa only [ProbComp.eval_map, PMF.mem_support_map_iff] using ha
    have hzs := ProbComp.support_eval m₁ ▸ hz
    exact (hm₂'_at z hzs (hm₁'.2.2.2 z hzs)).2.2.1
  · simp only [← ProbComp.support_eval, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu' ⊢
    rcases hu' with ⟨z', hz', v', hv', rfl⟩
    rw [ProbComp.support_eval] at hz' hv'
    obtain ⟨z, hz, hfz, hle₁, hqz⟩ := hm₁'.2.2.1 z' hz'
    obtain ⟨v, hv, hfv, hle₂, hqv⟩ := (hm₂'_at z hz hqz).2.2.2.1 v' (hfz ▸ hv')
    exact ⟨(v.1, z.2 + v.2 + c), ⟨z, ProbComp.support_eval m₁ ▸ hz, v,
      ProbComp.support_eval (m₂ z.1) ▸ hv, rfl⟩, hfv, by nlinarith, hqv⟩
  · supp_cases hu with ⟨z, hz, v, hv, rfl⟩
    exact (hm₂'_at z hz (hm₁'.2.2.2 z hz)).2.2.2.2 v hv

private theorem map_rand_step_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : ProbComp (β × ℕ) → Prop} {K c : ℕ} (hK : 1 ≤ K) {m : ProbComp (α × ℕ)}
    {m' : ProbComp (β × ℕ)} (hm' : P ((fun z : β × ℕ => (z.1, z.2 + c)) <$> m'))
    (hrm : RandMatch emb Q K m m') :
    ∃ m'', P m'' ∧ RandMatch emb Q K ((fun z : α × ℕ => (z.1, z.2 + c)) <$> m) m'' := by
  refine ⟨_, hm', by simp [ProbComp.eval_map, hrm.1], ?_, fun z' hz' => ?_, fun z hz => ?_⟩
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const,
      mul_add]
    exact add_le_add hrm.2.1 (nat_le_mul_of_one_le (c := c) hK)
  · rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz'
    rcases hz' with ⟨u, hu, rfl⟩
    obtain ⟨z, hz, hfst, hle, hqz⟩ := hrm.2.2.1 u (ProbComp.support_eval m' ▸ hu)
    refine ⟨(z.1, z.2 + c), ?_, hfst, by nlinarith, hqz⟩
    rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨z, ProbComp.support_eval m ▸ hz, rfl⟩
  · rw [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩
    exact hrm.2.2.2 u (ProbComp.support_eval m ▸ hu)

private theorem pure_rand_witness {α β : Type} (emb : α → β) (Q : α → Prop)
    {P : ProbComp (β × ℕ) → Prop} {K n t : ℕ} (y : α) (hq : Q y) (hm' : P (pure (emb y, n)))
    (hn : n ≤ K * t) : ∃ m', P m' ∧ RandMatch emb Q K (pure (y, t) : ProbComp (α × ℕ)) m' := by
  refine ⟨pure (emb y, n), hm', by simp [ProbComp.eval_pure, PMF.pure_map], ?_,
    fun z' hz' => ?_, fun z hz => ?_⟩
  · simpa [ProbComp.expect_pure] using (Nat.cast_le (α := ℝ≥0∞).mpr hn)
  · rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
    refine ⟨(y, t), ?_, congrArg Prod.fst hz', by simp [hz', hn], hq⟩
    rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff]
  · rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    exact hz ▸ hq

private theorem unif_rand_witness {r r' K : ℕ} (emb : Data r → Data r') (liftReg : Fin r → Fin r')
    (Q : Data r → Prop) {P : ProbComp (Data r' × ℕ) → Prop} (hK : 1 ≤ K) (x : Data r)
    (dst src : Fin r) (hreg : (emb x).regs (liftReg src) = x.regs src)
    (hset : ∀ v : ℕ, emb (x.set dst v) = (emb x).set (liftReg dst) v)
    (hq : ∀ v ≤ x.regs src, Q (x.set dst v)) (hm' : P ((fun y => (y, 1)) <$>
      ((fun k : Fin ((emb x).regs (liftReg src) + 1) => (emb x).set (liftReg dst) k.val) <$>
        ProbComp.unifFin ((emb x).regs (liftReg src))))) : ∃ m', P m' ∧ RandMatch emb Q K
      ((fun y => (y, 1)) <$> ((fun k : Fin (x.regs src + 1) => x.set dst k.val) <$>
        ProbComp.unifFin (x.regs src))) m' := by
  refine ⟨_, hm', ?_, ?_, fun z' hz' => ?_, fun z hz => ?_⟩
  · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, ← hset]
    exact congrArg (fun n => PMF.map (fun k : Fin (n + 1) => emb (x.set dst k.val))
      (ProbComp.unifFin n).eval) hreg
  · simp only [ProbComp.expect_map, Nat.cast_one, ProbComp.expect_const, mul_one]
    exact_mod_cast hK
  · simp only [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz' ⊢
    rcases hz' with ⟨y', ⟨v, _, rfl⟩, rfl⟩
    let v₀ : Fin (x.regs src + 1) := ⟨v.val, hreg ▸ v.isLt⟩
    exact ⟨(x.set dst v₀.val, 1), ⟨x.set dst v₀.val, ⟨v₀, by simp, rfl⟩, rfl⟩,
      (hset v₀.val).symm, by simpa using hK, hq v₀.val (Nat.lt_succ_iff.mp v₀.isLt)⟩
  · simp only [← ProbComp.support_eval, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨_, ⟨v, _, rfl⟩, rfl⟩
    exact hq v.val (Nat.lt_succ_iff.mp v.isLt)

private theorem expandCode_execRand_gen {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'}
    (evSrc : GenericOp B r → Data r → Option (Data r))
    (evDst : GenericOp B' r' → Data r' → Option (Data r'))
    (evRandSrc : GenericOp B r → Data r → Option (ProbComp (Data r)))
    (evRandDst : GenericOp B' r' → Data r' → Option (ProbComp (Data r')))
    (emb : Data r → Data r') (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    (hreg : ∀ d (i : Fin r), (emb d).regs (liftReg i) = d.regs i)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x m₀, OpOk o → Inv x → evRandSrc (.inl o) x = some m₀ → ∃ y n, m₀ = pure y ∧
      n ≤ K ∧ Inv y ∧ Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst })
        evRandDst (compileOp o) (emb x) (pure (emb y, n)))
    (hRand : ∀ (dst src : Fin r) x m₀, evRandSrc (.inr (dst, src)) x = some m₀ →
      Fits w (x.regs src) ∧ m₀ = ((fun k => x.set dst k.val) <$> ProbComp.unifFin (x.regs src)) ∧
      evRandDst (.inr (liftReg dst, liftReg src)) (emb x) = some ((fun k =>
        (emb x).set (liftReg dst) k.val) <$> ProbComp.unifFin ((emb x).regs (liftReg src))))
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {m}
    (h : Cslib.Program.ExecRand (I := { instructionSet w B r with eval := evSrc })
      evRandSrc c x m) :
    ∃ m', Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst }) evRandDst
        (expandCode compileOp liftReg c) (emb x) m' ∧ RandMatch emb Inv K m m' := by
  refine Cslib.Program.ExecRand.rec (I := { instructionSet w B r with eval := evSrc })
    (evalRand := evRandSrc) (motive := fun c x m _ => Code.AllOps OpOk c → Inv x →
      ∃ m', Cslib.Program.ExecRand (I := { instructionSet w B' r' with eval := evDst }) evRandDst
        (expandCode compileOp liftReg c) (emb x) m' ∧ RandMatch emb Inv K m m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hCode hinv
  · exact fun hCode hinv => pure_rand_witness emb Inv _ hinv .skip (by omega)
  · intro o x₀ m₀ hro hCode hinv
    cases o with
    | inl o =>
      obtain ⟨y, n, rfl, hn, hy, hrun⟩ := hOp o x₀ m₀ hCode hinv hro
      exact pure_rand_witness emb Inv y hy hrun (by simpa using hn)
    | inr draw =>
      rcases draw with ⟨dst, src⟩
      obtain ⟨_, rfl, hd⟩ := hRand dst src x₀ m₀ hro
      exact unif_rand_witness emb liftReg Inv hK x₀ dst src (hreg _ _) (hset _ _)
        (fun v hv => hInv_set _ _ _ v hinv hv) (.op hd)
  · intro _ _ _ _ _ _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode.1 hinv
    exact bind_rand_witness emb Inv 0 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .seq hm₁' hm₂') fun z hz => ih₂ z hz hCode.2
  · intro _ _ _ _ _ hc _ ih hCode hinv
    obtain ⟨_, hm', hrm⟩ := ih hCode.1 hinv
    exact map_rand_step_witness emb Inv hK (.branch_pos ((hcond _ _).mpr hc) hm') hrm
  · intro _ _ _ _ _ hc _ ih hCode hinv
    obtain ⟨_, hm', hrm⟩ := ih hCode.2 hinv
    exact map_rand_step_witness emb Inv hK (.branch_neg (mt (hcond _ _).mp hc) hm') hrm
  · exact fun hc _ hinv => pure_rand_witness emb Inv _ hinv (.loop_exit (mt (hcond _ _).mp hc))
      (by nlinarith)
  · intro _ _ _ _ _ hc _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode hinv
    exact bind_rand_witness emb Inv 2 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .loop_iter ((hcond _ _).mpr hc) hm₁' hm₂') fun z hz => ih₂ z hz hCode
  · exact fun hc _ hinv => pure_rand_witness emb Inv _ hinv (.loopUntil_exit ((hcond _ _).mpr hc))
      (by nlinarith)
  · intro _ _ _ _ _ hc _ _ ih₁ ih₂ hCode hinv
    obtain ⟨_, hm₁', hrm₁⟩ := ih₁ hCode hinv
    exact bind_rand_witness emb Inv 2 hK hrm₁ (fun _ _ _ h₁ h₂ => h₁.unique h₂)
      (fun _ hm₂' => .loopUntil_iter (mt (hcond _ _).mp hc) hm₁' hm₂') fun z hz =>
        ih₂ z hz hCode

private theorem evalGenericOp_rand {B : Basis} {r w : ℕ} {x : Data r} {dst src : Fin r}
    {m₀ : ProbComp (Data r)} (hro : evalGenericOp (B := B) w (.inr (dst, src)) x = some m₀) :
    Fits w (x.regs src) ∧ m₀ = ((fun k => x.set dst k.val) <$> ProbComp.unifFin (x.regs src)) := by
  simp only [evalGenericOp] at hro
  split_ifs at hro with hfit
  exact ⟨hfit, (Option.some.inj hro).symm⟩

private theorem reg_of_set_eq {r r' : ℕ} {liftReg : Fin r → Fin r'} {emb : Data r → Data r'}
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (d : Data r) (i : Fin r) : (emb d).regs (liftReg i) = d.regs i := by
  have h := congrArg (fun x => x.regs (liftReg i)) (hset d i (d.regs i))
  have hself : d.set i (d.regs i) = d := Data.ext (Function.update_eq_self i d.regs) rfl
  simpa [hself] using h

private theorem cond_of_reg_eq {r r' : ℕ} {liftReg : Fin r → Fin r'} {emb : Data r → Data r'}
    (hreg : ∀ d (i : Fin r), (emb d).regs (liftReg i) = d.regs i)
    (t : Cond r) (d : Data r) : (t.rename liftReg).Holds (emb d) ↔ t.Holds d := by
  cases t <;> simp [Cond.rename, Cond.Holds, hreg]

theorem expandCode_execRandBounded_inv {B B' : Basis} {r r' w L L' K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x y, OpOk o → o.BoundedAccess L x → Inv x → o.eval w x = some y →
      ExecBounded w L' (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x)
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded w L' (expandCode compileOp liftReg c) (emb x) m' ∧
      (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map emb ∧
      (ProbComp.expect m' fun z => (z.2 : ℝ≥0∞)) ≤ (K : ℝ≥0∞) *
        (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      ∀ z' ∈ m'.support, ∃ z ∈ m.support, z'.1 = emb z.1 ∧ z'.2 ≤ K * z.2 ∧ Inv z.1 := by
  have hreg := reg_of_set_eq hset
  obtain ⟨m', hm', hrm⟩ := expandCode_execRand_gen (boundedInstructionSet w L B r).eval
    (boundedInstructionSet w L' B' r').eval (evalBoundedRandOp w L) (evalBoundedRandOp w L')
    emb Inv OpOk hK (cond_of_reg_eq hreg) hreg hset hInv_set
    (fun o x _ hok hinv hro => by
      simp only [evalBoundedRandOp, Option.map_eq_some_iff] at hro
      obtain ⟨y, hy, rfl⟩ := hro
      obtain ⟨hb, ho⟩ := boundedInstructionSet_eval_eq_some.mp hy
      obtain ⟨⟨n, hn, hex⟩, hy'⟩ := hOp o x y hok hb hinv ho
      exact ⟨y, n, rfl, hn, hy', ExecRandBounded.of_execBoundedExact hex⟩)
    (fun dst src x _ hro =>
      let ⟨hf, hm⟩ := evalGenericOp_rand (B := B) (by simpa [evalBoundedRandOp] using hro)
      ⟨hf, hm, by simp [evalBoundedRandOp, evalGenericOp, hreg, hf]⟩)
    hCode hinv h
  exact ⟨m', hm', hrm.1, hrm.2.1, hrm.2.2.1⟩

/-- Simple linear scaling inequality `K * a + 2 ≤ K * (a + 2)` in `ℝ≥0∞` for `1 ≤ K`. -/
theorem mul_add_two_le {K : ℕ} (hK : 1 ≤ K) (a : ℝ≥0∞) :
    (K : ℝ≥0∞) * a + 2 ≤ K * (a + 2) := by
  rw [mul_add]
  exact add_le_add le_rfl (nat_le_mul_of_one_le (c := 2) hK)

/-- Dilate a geometric loop-exit expectation bound by `K ≥ 1` in `ℝ≥0∞`. -/
theorem mul_geom_bound_le {K : ℕ} (hK : 1 ≤ K) (B p : ℝ≥0∞) :
    ((K : ℝ≥0∞) * B + 2) / p + 2 ≤ (K : ℝ≥0∞) * ((B + 2) / p + 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_add, ← mul_assoc (K : ℝ≥0∞) (B + 2)]
  exact add_le_add (mul_le_mul_left (mul_add_two_le hK B) p⁻¹) (nat_le_mul_of_one_le (c := 2) hK)

/-- Transport geometric loop-exit invariants and distributions along an injection `emb`. -/
theorem loopExit_geom_lift {α β : Type} (hA : α → Prop) (hB' : β → Prop) (emb : α → β)
    (emb_inj : Function.Injective emb) (Inv : α → Prop) {I Q : α → Prop} {μ_body : α → PMF α}
    {T_body : α → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {K : ℕ} {x : α} {G_body : β → PMF β → ℝ≥0∞ → Prop}
    (hcond : ∀ z, hB' (emb z) ↔ hA z) (hp_pos : 0 < p_exit)
    (ih_body : ∀ z, I z → hA z → Inv z →
      G_body (emb z) ((μ_body z).map emb) ((K : ℝ≥0∞) * T_body z) ∧ ∀ y ∈ (μ_body z).support, Inv y)
    (hB : ∀ z, I z → hA z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → hA z → ∀ y ∈ (μ_body z).support, PMF.LoopStateInv hA I Q y)
    (hp_exit : ∀ z, I z → hA z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬hA y})
    (hx : PMF.LoopStateInv hA I Q x) (hinv_x : Inv x) :
    let I' : β → Prop := fun z' => ∃ z, z' = emb z ∧ I z ∧ Inv z
    let Q' : β → Prop := fun z' => ∃ z, z' = emb z ∧ Q z ∧ Inv z
    let μ' : β → PMF β := Function.extend emb (fun z => (μ_body z).map emb) PMF.pure
    let T' : β → ℝ≥0∞ := Function.extend emb (fun z => (K : ℝ≥0∞) * T_body z) (fun _ => 0)
    (∀ z', I' z' → hB' z' → G_body z' (μ' z') (T' z')) ∧
    (∀ z', I' z' → hB' z' → T' z' ≤ K * B_body) ∧
    (∀ z', I' z' → hB' z' → ∀ y' ∈ (μ' z').support, PMF.LoopStateInv hB' I' Q' y') ∧
    (∀ z', I' z' → hB' z' → p_exit ≤ (μ' z').toOuterMeasure {y' | ¬hB' y'}) ∧
    PMF.LoopStateInv hB' I' Q' (emb x) ∧
    PMF.loopExit hB' μ' (emb x) = (PMF.loopExit hA μ_body x).map emb ∧
    ∀ y ∈ (PMF.loopExit hA μ_body x).support, Inv y := by
  classical
  intro I' Q' μ' T'
  have hμ : ∀ z, μ' (emb z) = (μ_body z).map emb := fun z => emb_inj.extend_apply _ _ z
  have hinv_I : ∀ z, I z → hA z → Inv z → ∀ y ∈ (μ_body z).support, Inv y :=
    fun z hI hc hIz => (ih_body z hI hc hIz).2
  have hinv' : ∀ z', I' z' → hB' z' → ∀ y' ∈ (μ' z').support, PMF.LoopStateInv hB' I' Q' y' := by
    rintro z' ⟨z, rfl, hI, hIz⟩ hc y' hy'
    rw [hμ z, PMF.mem_support_map_iff] at hy'
    rcases hy' with ⟨y, hy, rfl⟩
    have hyI := hinv_I z hI ((hcond z).mp hc) hIz y hy
    rcases hinv z hI ((hcond z).mp hc) y hy with ⟨hyc, hyI'⟩ | ⟨hyc, hyQ⟩
    · exact Or.inl ⟨(hcond y).mpr hyc, y, rfl, hyI', hyI⟩
    · exact Or.inr ⟨mt (hcond y).mp hyc, y, rfl, hyQ, hyI⟩
  have hpx' : ∀ z', I' z' → hB' z' → p_exit ≤ (μ' z').toOuterMeasure {y' | ¬hB' y'} := by
    rintro z' ⟨z, rfl, hI, _⟩ hc
    rw [hμ z, PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq, hcond] using hp_exit z hI ((hcond z).mp hc)
  have hst' : PMF.LoopStateInv hB' I' Q' (emb x) :=
    hx.imp (fun ⟨hc, hI⟩ => ⟨(hcond x).mpr hc, x, rfl, hI, hinv_x⟩)
      (fun ⟨hc, hQ⟩ => ⟨mt (hcond x).mp hc, x, rfl, hQ, hinv_x⟩)
  refine ⟨fun z' ⟨z, hzeq, hI, hIz⟩ hc => ?_, fun z' ⟨z, hzeq, hI, _⟩ hc => ?_, hinv', hpx',
    hst', PMF.loopExit_map (cond := hA) (cond' := hB') hcond (fun z _ => hμ z) x, fun y hy => ?_⟩
  · subst hzeq
    dsimp only [T']
    rw [emb_inj.extend_apply _ _ z, hμ]
    exact (ih_body z hI ((hcond z).mp hc) hIz).1
  · subst hzeq
    dsimp only [T']
    rw [emb_inj.extend_apply _ _ z]
    exact mul_le_mul_of_nonneg_left (hB z hI ((hcond z).mp hc)) (by positivity)
  · obtain ⟨_, k, hk⟩ := PMF.mem_support_loopExit hp_pos hinv hp_exit hx hy
    exact PMF.loopIter_support_of_preserves hinv hinv_I k hx hinv_x y hk

private theorem expandCode_loop_geometric_inv {B' : Basis} {r r' w K : ℕ} {cond : Cond r}
    {body' : Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (emb_inj : Function.Injective emb) (Inv : Data r → Prop) (hK : 1 ≤ K)
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (emb x) ↔ t.Holds x)
    {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : Data r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (ih_body : ∀ z, I z → cond.Holds z → Inv z →
      ExecCodeDist w body' (emb z) ((μ_body z).map emb) ((K : ℝ≥0∞) * T_body z) ∧
        ∀ y ∈ (μ_body z).support, Inv y)
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : PMF.LoopStateInv cond.Holds I Q x) (hinv_x : Inv x) :
    ExecCodeDist w (.loop (cond.rename liftReg) body') (emb x)
      ((PMF.loopExit cond.Holds μ_body x).map emb) ((K : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)) ∧
      ∀ y ∈ (PMF.loopExit cond.Holds μ_body x).support, Inv y := by
  obtain ⟨hbody', hB', hinv', hpx', hx', heq, hsup⟩ := loopExit_geom_lift cond.Holds
    (cond.rename liftReg).Holds emb emb_inj Inv (G_body := ExecCodeDist w body')
    (hcond cond) hp_pos ih_body hB hinv hp_exit hx hinv_x
  exact ⟨(ExecCodeDist.loop_geometric _ _ hp_pos hp_top hbody' hB' hinv' hpx' hx').congr_dist
    heq (mul_geom_bound_le hK B_body p_exit), hsup⟩

/-- Lift sequential PMF composition through an injective state embedding `emb`. -/
theorem bind_dist_step {α β : Type} {G : β → PMF β → ℝ≥0∞ → Prop}
    {R : PMF β → ℝ≥0∞ → Prop} (emb : α → β) (emb_inj : Function.Injective emb) (Inv : α → Prop)
    (K : ℕ) {μ₁ : PMF α} {μ₂ : α → PMF α} {T₂ : α → ℝ≥0∞} {T₀ T₀' : ℝ≥0∞}
    (hle : T₀ ≤ (K : ℝ≥0∞) * T₀') (hcongr : ∀ {μ₁' μ₂' T₁' T₂'}, μ₁' = μ₂' → T₁' ≤ T₂' →
      R μ₁' T₁' → R μ₂' T₂')
    (hmk : ∀ (μ₂' : β → PMF β) (T₂' : β → ℝ≥0∞),
      (∀ y' ∈ (μ₁.map emb).support, G y' (μ₂' y') (T₂' y')) →
      R ((μ₁.map emb).bind μ₂') (T₀ + ∑' y', (μ₁.map emb) y' * T₂' y'))
    (hInv₁ : ∀ y ∈ μ₁.support, Inv y)
    (ih₂ : ∀ y ∈ μ₁.support, Inv y →
      G (emb y) ((μ₂ y).map emb) ((K : ℝ≥0∞) * T₂ y) ∧ ∀ z ∈ (μ₂ y).support, Inv z) :
    R ((μ₁.bind μ₂).map emb) ((K : ℝ≥0∞) * (T₀' + ∑' y, μ₁ y * T₂ y)) ∧
      ∀ z ∈ (μ₁.bind μ₂).support, Inv z := by
  classical
  let μ₂' : β → PMF β := Function.extend emb (fun y => (μ₂ y).map emb) PMF.pure
  let T₂' : β → ℝ≥0∞ := Function.extend emb (fun y => (K : ℝ≥0∞) * T₂ y) (fun _ => 0)
  have hc_eq : (μ₁.map emb).bind μ₂' = (μ₁.bind μ₂).map emb := by
    rw [PMF.map_bind, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun y _ =>
      emb_inj.extend_apply (fun y => (μ₂ y).map emb) PMF.pure y
  have hsum : ∑' y', (μ₁.map emb) y' * T₂' y' ≤ (K : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
    rw [← ENNReal.tsum_mul_left, Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_le_tsum fun y => ?_
    dsimp only [T₂']
    rw [emb_inj.extend_apply _ _ y, mul_left_comm]
  have hbind : ∀ y' ∈ (μ₁.map emb).support, G y' (μ₂' y') (T₂' y') := fun y' hy' => by
    rw [PMF.mem_support_map_iff] at hy'
    rcases hy' with ⟨y, hy, rfl⟩
    dsimp only [μ₂', T₂']
    rw [emb_inj.extend_apply _ _ y, emb_inj.extend_apply _ _ y]
    exact (ih₂ y hy (hInv₁ y hy)).1
  refine ⟨hcongr hc_eq ?_ (hmk μ₂' T₂' hbind), fun z hz => ?_⟩
  · rw [mul_add]
    exact add_le_add hle hsum
  · rw [PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩
    exact (ih₂ y hy (hInv₁ y hy)).2 z hzy

/-- Parametric distributional macro-expansion simulation lowering `ExecCodeDistBy` over a custom
source evaluator (`evSrc`/`evRandSrc`, matching `evalGenericOp` on `.inr`) into `ExecCodeDist w`
on `expandCode compileOp liftReg c`. -/
theorem expandCode_execCodeDistBy_inv {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'}
    (evSrc : GenericOp B r → Data r → Option (Data r))
    (evRandSrc : GenericOp B r → Data r → Option (ProbComp (Data r)))
    (emb : Data r → Data r') (emb_inj : Function.Injective emb) (Inv : Data r → Prop)
    (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x m₀, OpOk o → Inv x → evRandSrc (.inl o) x = some m₀ →
      ∃ y, m₀ = pure y ∧ ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv y)
    (hRand : ∀ (dst src : Fin r) x m₀, evRandSrc (.inr (dst, src)) x = some m₀ →
      evalGenericOp (B := B) w (.inr (dst, src)) x = some m₀)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {μ : PMF (Data r)}
    {T : ℝ≥0∞}
    (h : ExecCodeDistBy (Cslib.Program.ExecRand
      (I := { instructionSet w B r with eval := evSrc }) evRandSrc) c x μ T) :
    ExecCodeDist w (expandCode compileOp liftReg c) (emb x) (μ.map emb) ((K : ℝ≥0∞) * T) ∧
      ∀ y ∈ μ.support, Inv y := by
  have hreg := reg_of_set_eq hset
  have hcond := cond_of_reg_eq hreg
  induction h with
  | @of_execRand _ _ m hm =>
    obtain ⟨m', hm', heval, hexp, _, hsup⟩ := expandCode_execRand_gen evSrc
      (instructionSet w B' r').eval evRandSrc (evalGenericOp w) emb Inv OpOk hK hcond hreg hset
      hInv_set
      (fun o x₁ m₁ hok hx₁ hro => by
        obtain ⟨y, rfl, ⟨n, hn, hex⟩, hy'⟩ := hOp o x₁ m₁ hok hx₁ hro
        exact ⟨y, n, rfl, hn, hy', hex.execRand⟩)
      (fun dst src x₁ m₁ hro =>
        let ⟨hf, hr⟩ := evalGenericOp_rand (B := B) (hRand dst src x₁ m₁ hro)
        ⟨hf, hr, by simp only [evalGenericOp, hreg, hf, ↓reduceIte]⟩) hCode hinv hm
    refine ⟨(ExecCodeDist.of_execRand hm').congr_dist heval hexp, fun y hy => ?_⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hsup z (ProbComp.support_eval m ▸ hz)
  | mono _ hT ih =>
    exact (ih hCode hinv).imp (·.mono (mul_le_mul_of_nonneg_left hT (by positivity))) id
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode.1 hinv
    exact bind_dist_step emb emb_inj Inv K le_rfl (fun h1 h2 hc => hc.congr_dist h1 h2)
      (fun _ _ hb => .seq hc₁ hb) hInv₁ fun y hy => ih₂ y hy hCode.2
  | branch_pos hc _ ih =>
    obtain ⟨hb, hi⟩ := ih hCode.1 hinv
    exact ⟨(ExecCodeDist.branch_pos ((hcond _ _).mpr hc) hb).mono
      (by simpa only [mul_add, Nat.cast_one] using
        add_le_add le_rfl (nat_le_mul_of_one_le (c := 1) hK)), hi⟩
  | branch_neg hc _ ih =>
    obtain ⟨hb, hi⟩ := ih hCode.2 hinv
    exact ⟨(ExecCodeDist.branch_neg (mt (hcond _ _).mp hc) hb).mono (mul_add_two_le hK _), hi⟩
  | @loop_iter _ _ _ μ₁ μ₂ _ T₂ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode hinv
    exact bind_dist_step emb emb_inj Inv K (mul_add_two_le hK _) (fun h1 h2 hc' =>
      hc'.congr_dist h1 h2) (fun _ _ hb => .loop_iter ((hcond _ _).mpr hc) hc₁ hb) hInv₁
      fun y hy => ih₂ y hy hCode
  | loop_geometric I Q hp_pos hp_top _ hB hinv_l hp_exit hx ih_body =>
    exact expandCode_loop_geometric_inv emb emb_inj Inv hK hcond hp_pos hp_top
      (fun z hz hc hiz => ih_body z hz hc hCode hiz) hB hinv_l hp_exit hx hinv

theorem expandCode_execCodeDist_inv {B B' : Basis} {r r' w K : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} (emb : Data r → Data r')
    (emb_inj : Function.Injective emb) (Inv : Data r → Prop) (OpOk : Op B r → Prop) (hK : 1 ≤ K)
    (hset : ∀ d (i : Fin r) v, emb (d.set i v) = (emb d).set (liftReg i) v)
    (hInv_set : ∀ d (dst src : Fin r) v, Inv d → v ≤ d.regs src → Inv (d.set dst v))
    (hOp : ∀ o x y, OpOk o → Inv x → o.eval w x = some y →
      ExecWithin w (compileOp o) (emb x) (emb y) K ∧ Inv y)
    {c : Code B r} (hCode : Code.AllOps OpOk c) {x : Data r} (hinv : Inv x) {μ : PMF (Data r)}
    {T : ℝ≥0∞} (h : ExecCodeDist w c x μ T) : ExecCodeDist w (expandCode compileOp liftReg c)
      (emb x) (μ.map emb) ((K : ℝ≥0∞) * T) ∧ ∀ y ∈ μ.support, Inv y :=
  expandCode_execCodeDistBy_inv (instructionSet w B r).eval (evalGenericOp w) emb emb_inj Inv OpOk
    hK hset hInv_set
    (fun o x₀ _ hok hx₀ hro => by
      simp only [evalGenericOp, Option.map_eq_some_iff] at hro
      obtain ⟨y, ho, rfl⟩ := hro
      exact ⟨y, rfl, hOp o x₀ y hok hx₀ ho⟩)
    (fun _ _ _ _ hro => hro) hCode hinv h

end Cslib.WordRAM.FourRussians
