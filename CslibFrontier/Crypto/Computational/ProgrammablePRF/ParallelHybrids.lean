/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.AllSome
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Tactic.GameHop
import Mathlib.Data.List.GetD

/-!
# The hybrids of Theorem 5.3 (Appendix B.2)

The hybrid experiments of the proof that the construction of Figure 7 of Ghoshal, Zhou, Shi and
Peng [GhoshalZhouShiPeng2025] (`Cslib.Crypto.ProgrammablePRF.parallel`) has general functional
programming privacy (the proof of Theorem 5.3 in Section B.2, here under the chosen-member
random-to-random hypothesis), the two reductions of the proof, and the steps between consecutive
hybrids. `CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy` chains the steps;
`…ParallelEfficiency` certifies that the reductions are strict PPT.

Every experiment here is a frame (`progPrivFrame`): the adversary's first stage chooses a point
`x` and a member `i` of the family `F`, and on a valid point an inner experiment continues. In
the inner experiments `u` is the paper's uniform `v` and `w = F(i, u)` its `v′`; copy `k` is
programmed to its own bit at `x` XOR `uₖ ⊕ wₖ` (`shiftCopy`).

* Hybrid 1 is the real experiment, and Hybrid 2 (`parallelHyb2`) draws `u` and `w` first and sets
  the pad to `Eval(msk, x) ⊕ u`; they are equal (`eval_progPrivRealGame_parallel`).
* Hybrid 3 sets the pad to `PEval(sk, x) ⊕ w`. It is `parallelHopHybrid … 0`, and it differs from
  Hybrid 2 only when some copy is incorrect (`advantage_parallelHyb2_le`).
* `parallelHopHybrid … j` simulates the copies below `j`; `j = ℓout` is Hybrid 4. The reduction
  `parallelHopReduction` to δ-XOR privacy of the one-bit scheme guesses `j` and attacks copy `j`
  (`advantage_parallelHopHybrid_le`).
* Hybrid 5 replaces `w` by a uniform word. The reduction `parallelRtrReduction` to the
  random-to-random property of `F` runs Hybrid 4 with `F`'s output (`eval_parallelHopHybrid_last`)
  and Hybrid 5 with a uniform word, which is the ideal experiment with `parallelSim`
  (`eval_progPrivIdealGame_parallelSim`). It applies `F`'s property to the member that the
  privacy adversary chose, which is why the property is taken in the chosen-member form of
  `FunctionFamily.RandomToRandom`.

## Deviations from Section B.2

* **Hybrids 2 and 3.** The paper says they are statistically close because programming
  correctness holds with probability `1 - negl`. Here they differ only when some copy is
  incorrect, which happens with probability at most `ℓout · 2ν` for the correctness error `ν` of
  the one-bit scheme (`toOuterMeasure_mapM_progCopy_le`).
* **The hop index.** The paper's inner hybrids are chained one by one. The reduction here draws
  the hybrid index uniformly by rejection sampling with `n` attempts
  (`ProbComp.sampleUniformInterval`) and outputs `false` when every attempt fails, which costs
  `2^-n` (`Game.advantage_hybrid_interval_le`): one reduction then serves every security
  parameter.
* **Failed programming.** A copy whose programming returns `⊥` makes the adversary receive `⊥`
  (`none`), in every hybrid as in `parallel`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ProgrammablePRF

variable {MasterKey ProgKey σ Index : Type}

/-! ### The frame of the privacy experiments -/

section Frame

variable (P : ProgrammablePRF MasterKey ProgKey)

/-- The frame of the privacy experiments of `P`: run the adversary's first stage; on an invalid
point output `false`, otherwise continue with `inner` on the point, the member and the state.
`progPrivRealGame` and `progPrivIdealGame` are frames. -/
noncomputable def progPrivFrame
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ)
    (inner : List Bool → Index → σ → ProbComp Bool) : ProbComp Bool := do
  let ((x, i), state) ← (adversary n).choose ()
  if P.valid n x then inner x i state else pure false

/-- Frames whose inner experiments agree at every valid point agree. -/
private theorem eval_progPrivFrame_congr
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ)
    {f g : List Bool → Index → σ → ProbComp Bool}
    (h : ∀ x i state, P.valid n x = true →
      ProbComp.eval (f x i state) = ProbComp.eval (g x i state)) :
    ProbComp.eval (progPrivFrame P adversary n f) =
      ProbComp.eval (progPrivFrame P adversary n g) := by
  simp only [progPrivFrame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [hx, ↓reduceIte, h x i state hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]

/-- Frames whose inner experiments are `ε`-close at every valid point are `ε`-close. -/
private theorem advantage_progPrivFrame_le
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ)
    {f g : List Bool → Index → σ → ProbComp Bool} {ε : ℝ≥0}
    (h : ∀ x i state, P.valid n x = true →
      Game.advantage (ProbComp.eval (f x i state)) (ProbComp.eval (g x i state)) ≤ ε) :
    Game.advantage (ProbComp.eval (progPrivFrame P adversary n f))
      (ProbComp.eval (progPrivFrame P adversary n g)) ≤ ε := by
  simp only [progPrivFrame, ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun ⟨⟨x, i⟩, state⟩ => ?_
  by_cases hx : P.valid n x = true
  · simpa only [hx, ↓reduceIte] using h x i state hx
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- The real experiment is a frame. -/
private theorem progPrivRealGame_eq_frame (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ) :
    P.progPrivRealGame F adversary n = progPrivFrame P adversary n (fun x i state => do
      let msk ← P.gen n
      let v ← F.apply n i (P.eval n msk x)
      let sk ← P.prog n msk x v
      (adversary n).guess state sk) := rfl

end Frame

/-! ### The copies and the hybrids -/

section Hybrids

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)

/-- Copy `k` of Hybrids 2 and 3: a master key programmed at `x` to its own bit XOR `dₖ`. -/
@[expose] noncomputable def shiftCopy (n : ℕ) (x d : List Bool) (k : ℕ) :
    ProbComp (MasterKey × Option ProgKey) :=
  P.progCopy n x fun msk => (P.eval n msk x).headD false ^^ d.getD k false

/-- Hybrid 2 of the proof of Theorem 5.3, at the point `x` and the member `i`: draw `u` and
`w ← F(i, u)` first, program copy `k` to its own bit XOR `uₖ ⊕ wₖ`, and compute the pad from the
master keys as `Eval(msk, x) ⊕ u`. -/
noncomputable def parallelHyb2 (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let pairs ← (List.range (outLen n)).mapM
    (P.shiftCopy n x (BitString.listXor (outLen n) [u, w]))
  (adversary n).guess state ((pairs.map Prod.snd).allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [P.evalBits n x (pairs.map Prod.fst), u]⟩)

/-- Hybrid 3: as Hybrid 2, with the pad computed from the programmed keys as `PEval(sk, x) ⊕ w`. -/
private noncomputable def hyb3 (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let pairs ← (List.range (outLen n)).mapM
    (P.shiftCopy n x (BitString.listXor (outLen n) [u, w]))
  (adversary n).guess state ((pairs.map Prod.snd).allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [P.pevalBits n x keys, w]⟩)

/-- Copy `k` of the inner hybrid `j` between Hybrids 3 and 4: simulated below `j`, programmed as in
Hybrid 3 otherwise. -/
private noncomputable def hopCopy (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool) (j k : ℕ) :
    ProbComp (Option ProgKey) :=
  if k < j then some <$> sim n else Prod.snd <$> P.shiftCopy n x d k

/-- The inner hybrid `j` between Hybrids 3 and 4 of the proof of Theorem 5.3: Hybrid 3 with the
copies below `j` simulated by `sim`. It is Hybrid 3 at `j = 0` and Hybrid 4 at `j = outLen n`. -/
noncomputable def parallelHopHybrid (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n j : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let keys ← (List.range (outLen n)).mapM
    (P.hopCopy sim n x (BitString.listXor (outLen n) [u, w]) j)
  (adversary n).guess state (keys.allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [P.pevalBits n x keys, w]⟩)

/-- XOR with a fixed left word preserves the uniform distribution. -/
private theorem uniformList_map_listXor_left (m : ℕ) (r : List Bool) :
    (BitString.uniformList m).map (fun y => BitString.listXor m [r, y]) =
      BitString.uniformList m := by
  simpa only [BitString.listXor_pair_comm m r] using BitString.uniformList_map_listXor m r

/-- **Hybrid 1 is Hybrid 2** ([GhoshalZhouShiPeng2025], Section B.2): given the master keys, the
pad is uniform, and so is `u = Eval(msk, x) ⊕ pad`. -/
theorem eval_progPrivRealGame_parallel (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval ((P.parallel outLen).progPrivRealGame F adversary n) =
      ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHyb2 P outLen F adversary n)) := by
  rw [progPrivRealGame_eq_frame]
  refine eval_progPrivFrame_congr (P.parallel outLen) adversary n fun x i state _ => ?_
  simp only [parallel, parallelHyb2, pmf_norm, BitString.eval_sampleList]
  conv_lhs =>
    arg 2; ext keys
    rw [← uniformList_map_listXor_left (outLen n)
      (keys.map fun key => (P.eval n key x).headD false), PMF.bind_map]
  peel_binds u
  simp only [Function.comp_def, BitString.listXor_pair_self_left_of_length _
    (BitString.length_of_mem_support_uniformList u_mem)]
  peel_binds w
  rw [eval_replicate_bind_zip_targets (P.gen n) (outLen n)
    (fun keys => BitString.listXor (outLen n)
      [w, BitString.listXor (outLen n) [keys.map fun key => (P.eval n key x).headD false, u]])
    (fun a k => (P.eval n a x).headD false ^^ (BitString.listXor (outLen n) [u, w]).getD k false)
    (fun keys hlen => ⟨BitString.length_listXor _ _, fun k hk => ?_⟩)]
  · rfl
  · have hkL : k < outLen n := hlen ▸ hk
    have hr : (keys.map fun key => (P.eval n key x).headD false).getD k false =
        (P.eval n keys[k] x).headD false := by simp [List.getD_eq_getElem?_getD, hk]
    rw [BitString.getD_listXor_pair _ _ _ k hkL, BitString.getD_listXor_pair _ _ _ k hkL, hr,
      BitString.getD_listXor_pair _ _ _ k hkL, Bool.xor_comm, Bool.xor_assoc]

/-- No copy of the inner hybrid `0` is simulated. -/
private theorem hopCopy_zero (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool) :
    P.hopCopy sim n x d 0 = fun k => Prod.snd <$> P.shiftCopy n x d k :=
  funext fun k => by simp [hopCopy]

/-- Hybrid 3 is the inner hybrid `0`. -/
private theorem eval_hyb3_eq_hop_zero (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) :
    ProbComp.eval (hyb3 P outLen F adversary n x i state) =
      ProbComp.eval (parallelHopHybrid P outLen sim F adversary n 0 x i state) := by
  simp only [hyb3, parallelHopHybrid, hopCopy_zero, ← List.map_mapM, pmf_norm]

/-- **Hybrid 2 to Hybrid 3** ([GhoshalZhouShiPeng2025], Section B.2): the pads `Eval(msk, x) ⊕ u`
and `PEval(sk, x) ⊕ w` agree when every copy is correct, so the hybrids are `ℓout · 2ε`-close
when the one-bit scheme's correctness games at parameter `n` fail with probability at most `ε`
at every valid point and bit. -/
theorem advantage_parallelHyb2_le (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) {ε : ℝ≥0} (hε : ∀ x (b : Bool), P.valid n x = true →
      Game.failProbability (ProbComp.eval (P.correctnessGame n x [b])) ≤ ε) :
    Game.advantage
      (ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHyb2 P outLen F adversary n)))
      (ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHopHybrid P outLen sim F adversary n 0))) ≤ (outLen n : ℝ≥0) * (2 * ε) := by
  rw [← eval_progPrivFrame_congr (P.parallel outLen) adversary n fun x i state _ =>
    eval_hyb3_eq_hop_zero P outLen sim F adversary n x i state]
  refine advantage_progPrivFrame_le _ adversary n fun x i state hx => ?_
  simp only [parallelHyb2, hyb3, pmf_norm]
  peel_binds u w
  refine Game.closeTo_iff_advantage_le.mp ((Interactive.CloseTo.bind_of_eq_on _ _ _
    {pairs | ¬ P.CopiesCorrect n x (fun k msk => (P.eval n msk x).headD false ^^
      (BitString.listXor (outLen n) [u, w]).getD k false) pairs} fun pairs hsupp hgood => ?_).mono
    ((toOuterMeasure_mapM_progCopy_le P (fun b => hε x b hx) (outLen n) _).trans
      (by push_cast; exact le_rfl)))
  obtain ⟨keys, hkeys, hpx, -⟩ := not_not.mp hgood
  have hkp : ∀ k < outLen n, k < pairs.length := fun k hk => by
    have h := ((ProbComp.mem_support_mapM_iff _ _ _).mp hsupp).length_eq
    rw [List.length_range] at h
    omega
  have hpad : BitString.listXor (outLen n) [P.evalBits n x (pairs.map Prod.fst), u] =
      BitString.listXor (outLen n) [P.pevalBits n x keys, w] := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkL : k < outLen n := by simpa using hk
    rw [← List.getD_eq_getElem (d := false), ← List.getD_eq_getElem (d := false),
      BitString.getD_listXor_pair _ _ _ k hkL, BitString.getD_listXor_pair _ _ _ k hkL, hpx]
    have hk' := hkp k hkL
    have hr : (P.evalBits n x (pairs.map Prod.fst)).getD k false =
        (P.eval n pairs[k].1 x).headD false := by
      simp [ProgrammablePRF.evalBits, List.getD_eq_getElem?_getD, hk']
    dsimp only
    rw [hr, List.getD_eq_getElem (pairs.mapIdx _) _ (by simpa using hk'), List.getElem_mapIdx,
      BitString.getD_listXor_pair _ _ _ k hkL, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  simp only [hkeys, Option.map_some, hpad]

/-- Repeating a program over `List.range L` is `OracleComp.replicate L`. -/
private theorem mapM_range_const {β : Type} (L : ℕ) (c : ProbComp β) :
    (List.range L).mapM (fun _ => c) = OracleComp.replicate L c := by
  rw [OracleComp.replicate, show List.replicate L () = (List.range L).map fun _ => () by simp,
    List.mapM_map]
  rfl

/-! ### The random-to-random reduction (Hybrids 4 and 5) -/

/-- The reduction to the random-to-random property of `F` ([GhoshalZhouShiPeng2025],
Section B.2, from Hybrid 4 to Hybrid 5): it forwards the privacy adversary's member, keeps its
state and point, and on the challenge `y` simulates every copy and sets the pad to
`PEval(sk, x) ⊕ y`. -/
@[expose] noncomputable def parallelRtrReduction (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ) :
    ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool) := fun n =>
  { choose := fun _ => do
      let ((x, i), state) ← (adversary n).choose ()
      pure (i, (state, x))
    guess := fun s y =>
      if P.valid n s.2 then do
        let keys ← OracleComp.replicate (outLen n) (sim n)
        (adversary n).guess s.1
          (some ⟨keys, BitString.listXor (outLen n) [P.pevalBits n s.2 keys, y]⟩)
      else pure false }

/-- **Hybrid 4 is the random-to-random reduction with `F`** ([GhoshalZhouShiPeng2025],
Section B.2): with every copy simulated, the inner hybrid `outLen n` uses `w = F(i, u)` only in
the pad, which the reduction computes from its challenge. -/
theorem eval_parallelHopHybrid_last (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHopHybrid P outLen sim F adversary n (outLen n))) =
      ProbComp.eval (F.randomToRandomRealGame outLen (parallelRtrReduction P outLen sim adversary)
        n) := by
  have hcopies (x d : List Bool) :
      (List.range (outLen n)).mapM (P.hopCopy sim n x d (outLen n)) =
        List.map some <$> OracleComp.replicate (outLen n) (sim n) := by
    rw [List.mapM_congr_left (g := fun _ => some <$> sim n) fun k hk => by
      simp [hopCopy, List.mem_range.mp hk], ← List.map_mapM, mapM_range_const]
  simp only [progPrivFrame, parallelHopHybrid, hcopies, FunctionFamily.randomToRandomRealGame,
    parallelRtrReduction, pmf_norm]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [parallel, hx, ↓reduceIte, pmf_norm, List.allSome_map_some, Option.map_some]
  · simp only [parallel, hx, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

/-- **Hybrid 5 is the ideal experiment, and the random-to-random reduction without `F`**
([GhoshalZhouShiPeng2025], Section B.2): XOR with a uniform `w` makes the pad `PEval(sk, x) ⊕ w`
uniform and independent of the simulated keys, as in `parallelSim`. -/
theorem eval_progPrivIdealGame_parallelSim (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval ((P.parallel outLen).progPrivIdealGame (parallelSim outLen sim) adversary n) =
      ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen
        (parallelRtrReduction P outLen sim adversary) n) := by
  simp only [progPrivIdealGame, parallelSim, FunctionFamily.randomToRandomIdealGame,
    parallelRtrReduction, pmf_norm, BitString.eval_sampleList]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [parallel, hx, ↓reduceIte, pmf_norm]
    peel_binds keys
    conv_lhs => rw [BitString.eval_sampleList,
      ← uniformList_map_listXor_left (outLen n) (P.pevalBits n x keys), PMF.bind_map]
    rfl
  · simp only [parallel, hx, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

/-! ### The hop reduction (Hybrids 3 and 4) -/

/-- The state that the hop reduction keeps between its stages. -/
structure ParallelHopState (σ ProgKey : Type) where
  /-- The privacy adversary's state. -/
  state : σ
  /-- The programmed point. -/
  point : List Bool
  /-- The hop index; `outLen n` or more when the index sampler failed. -/
  hop : ℕ
  /-- The bits `u ⊕ w` by which the copies are shifted. -/
  diff : List Bool
  /-- The word `w = F(i, u)`. -/
  word : List Bool
  /-- The simulated keys of the copies below the hop index. -/
  front : List ProgKey

/-- Encoding of the hop reduction's state: its fields framed in declaration order. -/
enc_structure encParallelHopState (encσ : σ ↪ List Bool) (encProgKey : ProgKey ↪ List Bool) :
    ParallelHopState σ ProgKey where
  state : encσ,
  point : encBits,
  hop : encUnary,
  diff : encBits,
  word : encBits,
  front : (encList encProgKey)

/-- The hop index of `parallelHopReduction`: an index below `outLen n` drawn by
`ProbComp.sampleUniformInterval` with `n` attempts, uniform when an attempt succeeds, and
`outLen n` when every attempt fails. -/
@[expose] noncomputable def parallelHopIndex (outLen : ℕ → ℕ) (n : ℕ) : ProbComp ℕ :=
  (·.getD (outLen n)) <$> ProbComp.sampleUniformInterval (outLen n) n

/-- The reduction to δ-XOR functional programming privacy of the one-bit scheme
([GhoshalZhouShiPeng2025], Section B.2, from Hybrid 3 to Hybrid 4). It draws a hop index `j`
below `outLen n` (`parallelHopIndex`; on failure it outputs `false`), runs the privacy
adversary's first stage, draws `u` and `w ← F(i, u)`, simulates the copies below `j` and asks for
copy `j` programmed with the XOR member `[uⱼ ⊕ wⱼ]`. On the challenge key it programs the copies
above `j` itself, sets the pad to `PEval(sk, x) ⊕ w` and runs the adversary's second stage, with
`none` if the challenge or a copy it programs is `none`. -/
@[expose] noncomputable def parallelHopReduction (sim : ℕ → ProbComp ProgKey)
    (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool (ParallelHopState σ ProgKey) :=
  fun n =>
  { choose := fun _ => do
      let j ← parallelHopIndex outLen n
      let ((x, i), state) ← (adversary n).choose ()
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let d := BitString.listXor (outLen n) [u, w]
      let front ← OracleComp.replicate j (sim n)
      pure ((x, [d.getD j false]), ⟨state, x, j, d, w, front⟩)
    guess := fun s sk =>
      if s.hop < outLen n then do
        let back ← (List.range' (s.hop + 1) (outLen n - (s.hop + 1))).mapM fun k =>
          Prod.snd <$> P.shiftCopy n s.point s.diff k
        (adversary n).guess s.state ((s.front.map some ++ sk :: back).allSome.map fun keys =>
          ⟨keys, BitString.listXor (outLen n) [P.pevalBits n s.point keys, s.word]⟩)
      else pure false }

/-- Width-one XOR of two words is the XOR of their first bits. -/
private theorem listXor_one (a b : List Bool) :
    BitString.listXor 1 [a, b] = [a.headD false ^^ b.headD false] := by
  cases a <;> cases b <;> simp [BitString.listXor]

/-- Split the copies of the inner hybrid `j'` at an index `j < outLen n` at or below which `j'`
switches from simulated to programmed copies. -/
private theorem mapM_hopCopy_split (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool)
    {j j' : ℕ} (hj : j < outLen n) (hjj' : j ≤ j') (hj' : j' ≤ j + 1) :
    (List.range (outLen n)).mapM (P.hopCopy sim n x d j') = (do
      let front ← OracleComp.replicate j (sim n)
      let mid ← P.hopCopy sim n x d j' j
      let back ← (List.range' (j + 1) (outLen n - (j + 1))).mapM fun k =>
        Prod.snd <$> P.shiftCopy n x d k
      pure (front.map some ++ mid :: back)) := by
  have hrange : List.range (outLen n) =
      List.range j ++ j :: List.range' (j + 1) (outLen n - (j + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, outLen n = j + (m + 1) := ⟨outLen n - (j + 1), by omega⟩
    rw [hm, List.range_add, List.range_succ_eq_map, show j + (m + 1) - (j + 1) = m by omega,
      List.range'_eq_map_range]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  rw [hrange, List.mapM_append, List.mapM_cons,
    List.mapM_congr_left (l := List.range j) (g := fun _ => some <$> sim n) fun k hk => by
      simp [hopCopy, show k < j' by have := List.mem_range.mp hk; omega],
    ← List.map_mapM, mapM_range_const,
    List.mapM_congr_left (l := List.range' (j + 1) (outLen n - (j + 1)))
      (g := fun k => Prod.snd <$> P.shiftCopy n x d k) fun k hk => by
      simp [hopCopy, show ¬ k < j' by have := (List.mem_range'_1.mp hk).1; omega]]
  simp only [bind_map_left, bind_assoc, pure_bind]

/-- The hop reduction's experiment with programmed keys runs the inner hybrid `j` at the drawn
index `j`. -/
private theorem eval_hopReduction_real (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (hbit : P.outLen n = 1) :
    ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen)
        (parallelHopReduction P outLen sim F adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (outLen n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => ProbComp.eval (progPrivFrame (P.parallel outLen)
          adversary n (parallelHopHybrid P outLen sim F adversary n j)) := by
  simp only [progPrivRealGame, parallelHopReduction, parallelHopIndex, xorFamily, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none =>
    simp only [Option.getD_none, Option.elim_none, lt_irrefl, ↓reduceIte,
      apply_ite ProbComp.eval, pmf_norm, PMF.bind_const, ite_self]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [Option.getD_some, Option.elim_some, hj, ↓reduceIte, progPrivFrame,
      parallelHopHybrid, pmf_norm]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : P.valid n x = true
    · simp only [parallel, hx, ↓reduceIte, pmf_norm]
      peel_binds u w
      rw [mapM_hopCopy_split P outLen sim n x _ hj le_rfl (Nat.le_succ _)]
      simp only [hopCopy, lt_irrefl, ↓reduceIte, shiftCopy, progCopy, hbit, listXor_one,
        List.headD_cons, pmf_norm]
    · simp only [parallel, hx, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

/-- The hop reduction's experiment with simulated keys runs the inner hybrid `j + 1` at the drawn
index `j`. -/
private theorem eval_hopReduction_ideal (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (P.progPrivIdealGame sim (parallelHopReduction P outLen sim F adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (outLen n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => ProbComp.eval (progPrivFrame (P.parallel outLen)
          adversary n (parallelHopHybrid P outLen sim F adversary n (j + 1))) := by
  simp only [progPrivIdealGame, parallelHopReduction, parallelHopIndex, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none =>
    simp only [Option.getD_none, Option.elim_none, lt_irrefl, ↓reduceIte,
      apply_ite ProbComp.eval, pmf_norm, PMF.bind_const, ite_self]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [Option.getD_some, Option.elim_some, hj, ↓reduceIte, progPrivFrame,
      parallelHopHybrid, pmf_norm]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : P.valid n x = true
    · simp only [parallel, hx, ↓reduceIte, pmf_norm]
      peel_binds u w
      rw [mapM_hopCopy_split P outLen sim n x _ hj (Nat.le_succ _) le_rfl]
      simp only [hopCopy, Nat.lt_succ_self, ↓reduceIte, pmf_norm]
    · simp only [parallel, hx, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

/-- **Hybrid 3 to Hybrid 4** ([GhoshalZhouShiPeng2025], Section B.2): the inner hybrids `0` and
`outLen n` are at most `outLen n` times the advantage of the hop reduction apart, plus `2^-n` for
the failure of its index sampler. -/
theorem advantage_parallelHopHybrid_le (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (hbit : P.outLen n = 1) :
    Game.advantage
      (ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHopHybrid P outLen sim F adversary n 0)))
      (ProbComp.eval (progPrivFrame (P.parallel outLen) adversary n
        (parallelHopHybrid P outLen sim F adversary n (outLen n)))) ≤
      (outLen n : ℝ≥0) * Game.advantage
        (ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen)
          (parallelHopReduction P outLen sim F adversary) n))
        (ProbComp.eval (P.progPrivIdealGame sim
          (parallelHopReduction P outLen sim F adversary) n)) + ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_hopReduction_real P outLen sim F adversary n hbit,
    eval_hopReduction_ideal P outLen sim F adversary n]
  exact Game.advantage_hybrid_interval_le (outLen n) n fun j => ProbComp.eval (progPrivFrame
    (P.parallel outLen) adversary n (parallelHopHybrid P outLen sim F adversary n j))

end Hybrids

end ProgrammablePRF

end Cslib.Crypto
