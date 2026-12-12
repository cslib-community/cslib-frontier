/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Instance
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.ElimLoop
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.FinalProd
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.InitFactors
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Top-Level `runProg` Compilation and Realization

Combines `initFactors`, `elimOrderLoop`, and `finalResultProd` into the complete exact-basis
`Memory.Prog` `runProg` with end-to-end word-width, frontier, and `stepBound` guarantees.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.runProg`: top-level bucket-elimination program.
* `ElimInstance.limbCount`: precision for encoding live weights in any radix greater than one.

## Main results

* `ElimInstance.liveLimbs_spec` bounds the live payload and gives exact decoding at each prefix.
* `ElimInstance.bucketSum_lt` bounds partial sums of partial products in the same precision.
  These are representation bounds. The program below still performs single-word arithmetic.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

attribute [local wram_arith] ElimInstance.wordBound stepMemDelta

private theorem capFactor_le_maxEntry {inst : ElimInstance} {f : FactorTable ℕ ℕ}
    (hf : f ∈ inst.factors) :
    capFactor f ≤ max 1 inst.maxEntry := by
  unfold capFactor ElimInstance.maxEntry
  refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
  exact List.mem_le_foldl_max (List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem initState_stateCap_le (inst : ElimInstance) :
    stateCap inst.initState ≤ (max 1 inst.maxEntry) ^ inst.factors.length := by
  unfold stateCap ElimInstance.initState ElimState.ofFactors
  dsimp only
  simp only [max_self, Nat.one_mul]
  simpa [List.length_map] using
    List.prod_le_pow_length (inst.factors.map capFactor) (max 1 inst.maxEntry) fun _ hn => by
      rcases List.mem_map.mp hn with ⟨f, hf, rfl⟩
      exact capFactor_le_maxEntry hf

private theorem stateCap_eliminateOrder_le (d : ℕ) :
    ∀ (ord : List ℕ) (es : ElimState ℕ ℕ),
      stateCap (eliminateOrder d ord es) ≤ (max 1 d) ^ ord.length * stateCap es
  | [], es => by simp [eliminateOrder]
  | x :: xs, es => by
      simp only [eliminateOrder, List.length_cons, Nat.pow_succ]
      calc stateCap (eliminateOrder d xs (elimVar d x es))
          ≤ (max 1 d) ^ xs.length * stateCap (elimVar d x es) :=
            stateCap_eliminateOrder_le d xs (elimVar d x es)
        _ ≤ (max 1 d) ^ xs.length * (max 1 d * stateCap es) :=
            Nat.mul_le_mul_left _ (stateCap_elimVar_le d x es)
        _ = (max 1 d) ^ xs.length * max 1 d * stateCap es := (Nat.mul_assoc ..).symm

namespace ElimInstance

/-- Digits per count in radix `b`. Take `b = 2` for bits, or `b = 2 ^ (w / 2)` for limbs
with room for a digit product in one machine word. -/
@[expose] def limbCount (inst : ElimInstance) (b : ℕ) : ℕ :=
  Nat.log b ((max 1 inst.domain) ^ inst.order.length *
    (max 1 inst.maxEntry) ^ inst.factors.length) + 1

private theorem prefixCap_lt (inst : ElimInstance) {b : ℕ} (hb : 1 < b) (k extra : ℕ)
    (hk : (inst.order.take k).length + extra ≤ inst.order.length) :
    (max 1 inst.domain) ^ extra *
      stateCap (eliminateOrder inst.domain (inst.order.take k) inst.initState) <
        b ^ inst.limbCount b := by
  have h := stateCap_eliminateOrder_le inst.domain (inst.order.take k) inst.initState
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ h) ?_
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm extra]
  exact lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.pow_le_pow_right (le_max_left 1 _) hk) (initState_stateCap_le inst))
    (Nat.lt_pow_succ_log_self hb _)

private theorem cap_mem_le_prod {fs : List (FactorTable ℕ ℕ)} {f : FactorTable ℕ ℕ}
    (h : f ∈ fs) : capFactor f ≤ (fs.map capFactor).prod := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem h
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have hxs : 1 ≤ (xs.map capFactor).prod :=
    List.one_le_prod_of_one_le (by simp [one_le_capFactor])
  have hys : 1 ≤ (ys.map capFactor).prod :=
    List.one_le_prod_of_one_le (by simp [one_le_capFactor])
  exact (Nat.le_mul_of_pos_right _ hys).trans (Nat.le_mul_of_pos_left _ hxs)

/-- At each prefix, encode the scalar and all live entries in their original table order.
Every row decodes exactly, and the total payload fits the peak live-entry bound plus one
scalar. This excludes descriptors, transient buffers and retired tables. -/
theorem liveLimbs_spec (inst : ElimInstance) {b : ℕ} (hb : 1 < b) (k : ℕ) :
    let s := eliminateOrder inst.domain (inst.order.take k) inst.initState
    let weights := s.scalar :: s.live.flatMap (fun f => f.entries.toList)
    let rows := weights.map (lsbDecode b (inst.limbCount b))
    rows.map (Nat.ofDigits b) = weights ∧
      (∀ limb ∈ rows.flatten, limb < b) ∧
      rows.flatten.length ≤
        (peakLiveEntries inst.domain inst.order inst.initState + 1) * inst.limbCount b := by
  intro s weights rows
  have hcap : stateCap s < b ^ inst.limbCount b := by
    simpa using inst.prefixCap_lt hb k 0 (by simp)
  have hval : ∀ v ∈ weights, v < b ^ inst.limbCount b := by
    intro v hv
    refine lt_of_le_of_lt ?_ hcap
    rcases List.mem_cons.mp hv with rfl | h
    · have hp : 1 ≤ (s.live.map capFactor).prod :=
        List.one_le_prod_of_one_le (by simp [one_le_capFactor])
      exact (le_max_right 1 _).trans (Nat.le_mul_of_pos_right _ hp)
    · obtain ⟨f, hf, hv⟩ := List.mem_flatMap.mp h
      have hvf : v ≤ capFactor f := (List.mem_le_foldl_max hv).trans (le_max_right 1 _)
      exact (hvf.trans (cap_mem_le_prod hf)).trans
        (Nat.le_mul_of_pos_left _ (le_max_left 1 s.scalar))
  refine ⟨?_, ?_, ?_⟩
  · rw [show rows = weights.map (lsbDecode b (inst.limbCount b)) from rfl, List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v hv
    exact ofDigits_lsbDecode (hval v hv)
  · intro limb hl
    obtain ⟨row, hr, hl⟩ := List.mem_flatten.mp hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact mem_lsbDecode_lt (by omega : 0 < b) _ _ _ hl
  · have hlen : weights.length = liveEntries s.live + 1 := by
      simp [weights, List.length_flatMap, liveEntries]
    have hrows : rows.flatten.length = weights.length * inst.limbCount b := by
      simp only [rows, List.length_flatten, List.map_map, Function.comp_def, length_lsbDecode,
        List.map_const', List.sum_replicate_nat]
    rw [hrows, hlen]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ
      (liveEntries_eliminateOrder_take_le inst.domain inst.order inst.initState k))

/-- Any partial domain sum of prefix products from a live bucket fits the same limb
budget. The arbitrary assignments include mixed-radix table lookups and the arbitrary
prefix length includes the empty product. -/
theorem bucketSum_lt (inst : ElimInstance) {b : ℕ} (hb : 1 < b) {k : ℕ}
    (hk : k < inst.order.length) (x j : ℕ) (D : Finset (Fin inst.domain))
    (σ : Fin inst.domain → ℕ → ℕ) :
    let s := eliminateOrder inst.domain (inst.order.take k) inst.initState
    let bucket := s.live.filter fun f => decide (x ∈ f.scope)
    (∑ a ∈ D, ((bucket.take j).map fun f => f.evalAt inst.domain (σ a)).prod) <
      b ^ inst.limbCount b := by
  intro s bucket
  have htake : ((bucket.take j).map capFactor).prod ≤ stateCap s := by
    have htail : 1 ≤ ((bucket.drop j).map capFactor).prod :=
      List.one_le_prod_of_one_le (by simp [one_le_capFactor])
    refine (Nat.le_mul_of_pos_right _ htail).trans ?_
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    exact bucket_prod_le_stateCap x s
  have hsum : (∑ a ∈ D, ((bucket.take j).map fun f =>
      f.evalAt inst.domain (σ a)).prod) ≤ ∑ _ ∈ D, stateCap s := by
    refine Finset.sum_le_sum fun a _ => le_trans ?_ htake
    refine List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _) fun f _ => ?_
    rw [FactorTable.evalAt, Array.getD]
    split_ifs with h
    · exact (List.mem_le_foldl_max (Array.getElem_mem_toList h)).trans (le_max_right 1 _)
    · exact Nat.zero_le _
  have hcard : D.card ≤ inst.domain := by simpa using Finset.card_le_univ D
  have hcap := inst.prefixCap_lt hb k 1 (by rw [List.length_take]; omega)
  rw [pow_one] at hcap
  rw [Finset.sum_const, smul_eq_mul] at hsum
  exact lt_of_le_of_lt (hsum.trans
    (Nat.mul_le_mul_right _ (hcard.trans (le_max_right 1 _)))) hcap

end ElimInstance

/-- Top-level Word-RAM memory program executing bucket elimination on `ElimInstance`. -/
def runProg (_ : Unit) : Memory.Prog ℕ :=
  Memory.read 1 >>= fun dom =>
  Memory.read 2 >>= fun declLen =>
  Memory.read 3 >>= fun ordLen =>
  Memory.read 4 >>= fun facLen =>
  initFactors (5 + declLen + ordLen, facLen) >>= fun livePtr =>
  elimOrderLoop ⟨dom, 5 + declLen, ordLen, 1, livePtr, facLen, 5, declLen⟩ >>= fun finalSt =>
  finalResultProd ⟨finalSt.livePtr, finalSt.liveLen, finalSt.scalar⟩

private theorem decode_init_layout (inst : ElimInstance) :
    let s₀ := Memory.State.init inst.encode
    5 ≤ s₀.frontier ∧
      s₀.mem 1 = inst.domain ∧
      s₀.mem 2 = inst.declared.length ∧
      s₀.mem 3 = inst.order.length ∧
      s₀.mem 4 = inst.factors.length ∧
      HoldsIn 5 inst.declared s₀ ∧
      HoldsIn (5 + inst.declared.length) inst.order s₀ ∧
      HoldsIn (5 + inst.declared.length + inst.order.length)
        (inst.factors.flatMap encodeFactor) s₀ := by
  dsimp only
  have hall : HoldsIn 1 inst.encode (Memory.State.init inst.encode) :=
    holdsIn_init inst.encode
  have henc : inst.encode = inst.domain :: inst.declared.length :: inst.order.length ::
      inst.factors.length ::
      (inst.declared ++ (inst.order ++ inst.factors.flatMap encodeFactor)) := by
    simp [ElimInstance.encode, List.append_assoc]
  nth_rw 1 [henc] at hall
  obtain ⟨_, hm1, hr1⟩ := hall.cons
  obtain ⟨_, hm2, hr2⟩ := hr1.cons
  obtain ⟨_, hm3, hr3⟩ := hr2.cons
  obtain ⟨h4_lt, hm4, hr4⟩ := hr3.cons
  change HoldsIn 5 _ _ at hr4
  obtain ⟨hdecl, hr5⟩ := HoldsIn.append_iff.mp hr4
  obtain ⟨hord, hfac⟩ := HoldsIn.append_iff.mp hr5
  exact ⟨by omega, hm1, hm2, hm3, hm4, hdecl, hord, hfac⟩

/-- Word-size and capacity bounds on `inst` that feed `elimOrderLoop`'s precondition. -/
private theorem runProg_bounds {w : ℕ} (inst : ElimInstance) (hw : Fits w inst.wordBound) :
    let d := inst.domain
    let W := maxJointScopeLen d inst.order inst.initState
    let SW := max (maxScopeLen inst.factors) W
    let B := (max 1 d) ^ inst.order.length * (max 1 inst.maxEntry) ^ inst.factors.length
    Fits w 1 ∧ Fits w B ∧ Fits w ((max 1 d) ^ SW) ∧
      (∀ f ∈ inst.initState.live, f.scope.length ≤ SW) ∧
      (∀ st ∈ traceOrder d inst.order inst.initState, st.jointScopeVars ≤ W) ∧
      (max 1 d) ^ inst.order.length * stateCap inst.initState ≤ B :=
  ⟨by wram_omega, by wram_omega, by wram_omega,
    fun f hf => (each_mem_le_maxScopeLen f hf).trans (le_max_left _ _),
    fun _ hst => mem_traceOrder_joint_le _ _ _ hst,
    Nat.mul_le_mul_left _ (initState_stateCap_le inst)⟩

/-- The `initFactors` stage of `runProg`, ending in `elimOrderLoop`'s memory precondition. -/
private theorem runProg_init {w : ℕ} (inst : ElimInstance)
    (hwf : Memory.WellFormed w (Memory.State.init inst.encode)) (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    let d := inst.domain
    let R := inst.declared.length
    let T := inst.order.length
    let M := inst.factors.length
    let W := maxJointScopeLen d inst.order inst.initState
    let p := initFactors (5 + R + T, M)
    let s₁ := (Memory.spec 0).clientState s₀ p
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 1 + 6 * M ∧ Memory.WellFormed w s₁ ∧ HoldsIn (5 + R) inst.order s₁ ∧
      HoldsElimState ⟨1, (Memory.spec 0).clientResult s₀ p, M, 5, R⟩ inst.initState s₁ ∧
      Fits w (s₁.frontier + T * stepMemDelta R M (max (maxScopeLen inst.factors) W) d W) := by
  obtain ⟨-, -, -, -, -, hdecl, hord, hfac⟩ := decode_init_layout inst
  have hfr : (Memory.State.init inst.encode).frontier = inst.encode.length + 1 := rfl
  obtain ⟨hv, hfr₁, hpres, -, hholds, hcost⟩ := initFactors_spec hwf rfl hfac
    (by rw [hfr]; wram_omega)
  refine ⟨hv, hcost, wellFormed_clientState hwf hv, hord.mono_frontier hpres,
    ⟨by rw [hfr₁]; omega, rfl, rfl, rfl, hholds, hdecl.mono_frontier hpres⟩,
    by rw [hfr₁, hfr]; wram_omega⟩

/-- The `elimOrderLoop` stage of `runProg`, ending in `finalResultProd`'s precondition. -/
private theorem runProg_loop {w : ℕ} (inst : ElimInstance)
    (hwf : Memory.WellFormed w (Memory.State.init inst.encode)) (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    let d := inst.domain
    let R := inst.declared.length
    let T := inst.order.length
    let M := inst.factors.length
    let W := maxJointScopeLen d inst.order inst.initState
    let SW := max (maxScopeLen inst.factors) W
    let p₁ := initFactors (5 + R + T, M)
    let s₁ := (Memory.spec 0).clientState s₀ p₁
    let p₂ := elimOrderLoop ⟨d, 5 + R, T, 1, (Memory.spec 0).clientResult s₀ p₁, M, 5, R⟩
    let r := (Memory.spec 0).clientResult s₁ p₂
    let es := eliminateOrder d inst.order inst.initState
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ p₂) ∧
      memoryCost p₂ s₁ ≤ T * (1 + stepFixedCost R M SW d W) + (M + T) * stepBucketUnitCost SW d W ∧
      r.scalar = es.scalar ∧ r.liveLen = es.live.length ∧
      HoldsFactorList r.livePtr es.live ((Memory.spec 0).clientState s₁ p₂) ∧
      stateCap es ≤ (max 1 d) ^ T * (max 1 inst.maxEntry) ^ M := by
  obtain ⟨h1, hB, hpow, hSW, hW, hcap⟩ := runProg_bounds inst hw
  obtain ⟨-, -, hwf₁, hord₁, hes₁, hfit⟩ := runProg_init inst hwf hw
  obtain ⟨hv, -, -, ⟨-, hsc, hlen, -, hlive, -⟩, hcost⟩ := elimOrderLoop_spec
    (args := ⟨_, _, _, 1, _, _, 5, _⟩) (R := inst.declared.length) (M := inst.factors.length)
    hwf₁ hord₁ rfl hes₁ le_rfl le_rfl hSW hW (le_max_right _ _) hcap hB h1 hpow hfit
  exact ⟨hv, hcost, hsc, hlen, hlive,
    (stateCap_eliminateOrder_le inst.domain inst.order inst.initState).trans hcap⟩

/-- The `finalResultProd` stage of `runProg`. -/
private theorem runProg_final {w : ℕ} (inst : ElimInstance)
    (hwf : Memory.WellFormed w (Memory.State.init inst.encode)) (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    let R := inst.declared.length
    let T := inst.order.length
    let M := inst.factors.length
    let p₁ := initFactors (5 + R + T, M)
    let s₁ := (Memory.spec 0).clientState s₀ p₁
    let p₂ := elimOrderLoop ⟨inst.domain, 5 + R, T, 1, (Memory.spec 0).clientResult s₀ p₁, M, 5, R⟩
    let r := (Memory.spec 0).clientResult s₁ p₂
    let s₂ := (Memory.spec 0).clientState s₁ p₂
    let p₃ := finalResultProd ⟨r.livePtr, r.liveLen, r.scalar⟩
    (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂ p₃) ∧
      (Memory.spec 0).clientResult s₂ p₃ = inst.result ∧ memoryCost p₃ s₂ ≤ 3 * M := by
  intro s₀ R T M p₁ s₁ p₂ r s₂ p₃
  obtain ⟨-, -, hsc, hlen, hlive, -⟩ := runProg_loop inst hwf hw
  obtain ⟨hv, -, hres, hcost⟩ :=
    finalResultProd_spec (w := w) (args := ⟨r.livePtr, r.liveLen, r.scalar⟩) hsc hlen hlive
  exact ⟨hv, hres, hcost.trans
    (Nat.mul_le_mul_left 3 (hlen.trans_le (liveLength_eliminateOrder_le _ _ _)))⟩

theorem runProg_spec {w : ℕ} (inst : ElimInstance)
    (hin : InputFits w inst.encode) (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (runProg ())) ∧
      (Memory.spec 0).clientResult s₀ (runProg ()) = inst.result ∧
      memoryCost (runProg ()) s₀ ≤ inst.stepBound := by
  have hwf : Memory.WellFormed w (Memory.State.init inst.encode) :=
    Memory.wellFormed_init hin (by wram_omega)
  obtain ⟨h5, hm1, hm2, hm3, hm4, -, -, -⟩ := decode_init_layout inst
  obtain ⟨hv₁, hcost₁, -⟩ := runProg_init inst hwf hw
  obtain ⟨hv₂, hcost₂, -⟩ := runProg_loop inst hwf hw
  obtain ⟨hv₃, hres, hcost₃⟩ := runProg_final inst hwf hw
  dsimp only
  unfold runProg
  rw [clientResult_bind_read, hm1, clientResult_bind_read, hm2, clientResult_bind_read, hm3,
    clientResult_bind_read, hm4, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientResult_bind, hres]
  refine ⟨?_, rfl, ?_⟩
  · valid_prog [hv₁, hv₂, hv₃] with [hm1, hm2, hm3, hm4] <;> omega
  · dsimp only [stepFixedCost, stepBucketUnitCost, StateTransitionSpec.clientState] at hcost₂ hcost₃
    prog_cost [StateTransitionSpec.clientState, runClient_read, clientResult_read, hm1, hm2, hm3,
      hm4, ElimInstance.stepBound, stepFixedCost, stepBucketUnitCost]

theorem runProg_realizes :
    Realizes .exact runProg WordEncoding.encode WordEncoding.encode
      (fun w _ s =>
        ∃ inst : ElimInstance,
          s = Memory.State.init inst.encode ∧
          InputFits w inst.encode ∧
          Fits w inst.wordBound)
      (fun _ _ => 0) := by
  unfold runProg
  realize [initFactors_realizes, elimOrderLoop_realizes, finalResultProd_realizes]
  all_goals
    obtain ⟨inst, rfl, hin, hw⟩ := h
    obtain ⟨-, hm1, hm2, hm3, hm4, -, hord₀, hfac₀⟩ := decode_init_layout inst
    have hord_le : 5 + inst.declared.length + inst.order.length ≤ inst.encode.length + 1 :=
      hord₀.1
  -- Word-size side conditions on literals and header fields.
  any_goals wram_omega
  · simp only [hm2, hm3, hm4]
    refine ⟨inst.factors, by wram_omega, ?_, rfl, hfac₀⟩
    dsimp only [Memory.State.init]
    wram_omega
  · simp only [hm1, hm2, hm3, hm4]
    obtain ⟨h1, hB, hpow, hSW, hW, hcap⟩ := runProg_bounds inst hw
    obtain ⟨-, -, -, hord₁, hes₁, hfit⟩ := runProg_init inst hmem hw
    exact ⟨inst.order, inst.initState, inst.declared.length, inst.factors.length, _, _, _, h1,
      rfl, hord₁, hes₁, le_rfl, le_rfl, hSW, hW, le_max_right _ _, hcap, hB, hpow, hfit⟩
  · simp only [hm1, hm2, hm3, hm4]
    obtain ⟨-, hB, -⟩ := runProg_bounds inst hw
    obtain ⟨-, -, hsc, hlen, hlive, hcap⟩ := runProg_loop inst hmem hw
    exact ⟨_, _, by wram_omega, hlen.symm, hlive,
      by rw [hsc]; exact (Nat.mul_le_mul_right _ (le_max_right 1 _)).trans hcap, hB⟩

end Cslib.Algorithms.WordRAM.VariableElimination
