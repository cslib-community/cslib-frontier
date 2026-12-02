/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CountMin.WordRAM.Program

/-!
# Word-RAM `StateTransitionImpl` and `DynamicCertificate` for Count-Min sketches

This module packages `Cslib.DataStructure.CountMin.WordRAM.subroutineCode` as a certified
`Cslib.DataStructure.WordRAM.StateTransitionImpl` over `Basis.exact`, lifts it instruction-for-
instruction to `Basis.standard` (`implStandard`), and projects it to a standalone
`Cslib.WordRAM.DynamicCertificate` with worst-case `O(d)` instruction bounds (`17 * d + 21` per
`update`, `20 * d + 21` per `query`, including canonical result recoding and `halt`).

Because `Rep` allows arbitrary fixed row seeds `s.seeds`, the standalone adaptive-client bound
`client_bound` applies both to zero-initialized sketches and to sketches initialized with random
seeds by `initRandCode` in `CountMin.WordRAM.Randomized`.

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.impl`,
  `Cslib.DataStructure.CountMin.WordRAM.implStandard`: `WordRAM.StateTransitionImpl` certificates
  over `Basis.exact` and `Basis.standard`.
* `Cslib.DataStructure.CountMin.WordRAM.recoding`,
  `Cslib.DataStructure.CountMin.WordRAM.certificate`: paid 1-instruction canonical result recoding
  and standalone `DynamicCertificate` over `Basis.standard`.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.instruction_bound`: worst-case `O(d)` instruction bound
  per standalone `DynamicProgram` operation.
* `Cslib.DataStructure.CountMin.WordRAM.client_bound`: every admissible adaptive client executes
  from any valid `Rep` state in at most `history.length * (20 * d + 21)` standard Word-RAM
  instructions.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1][CormodeMuthukrishnan2005]
-/

@[expose] public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM

private theorem fits_of_lt_two_pow_w0 {w₀ w x : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hx : x < 2 ^ w₀) : Fits w x := by
  change x < 2 ^ w
  exact hx.trans (Nat.pow_lt_pow_right (by omega) (by omega))

/-- Certified `WordRAM.StateTransitionImpl` over `Basis.exact` realizing `spec w d w₀ M hM` in
`sketchSpace d M = 3 + d * (1 + 2 ^ M)` words with `O(d)` worst-case instructions per operation. -/
def impl {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec w d w₀ M hM) w base
      ![d, w₀, M] (SketchState.empty d w₀ M) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := sketchSpace d M) (spanTime := 8) (setupTime := 6) (initPotential := 0)
    (charge := fun _ o => opCharge d o)
    (rep := Rep base d w₀ M w hM)
    (potential := fun _ => 0)
    (encode := encodeOp)
    (argMatch := argMatch)
    (decode := decodeOp)
    (bounded := Rep.bounded)
    (arguments_fit := by
      intro s o hv i _
      have h1 : Fits w 1 := hfit.of_le (by unfold sketchSpace; omega)
      cases o with
      | update x c =>
        obtain ⟨hx, hmass⟩ := hv
        simp only [encodeOp]
        split_ifs
        · exact fits_zero w
        · exact fits_of_lt_two_pow_w0 hw₀ hw hx
        · exact hmass.of_le (Nat.le_add_left c _)
        · exact fits_zero w
      | query x =>
        simp only [encodeOp]
        split_ifs
        · exact h1
        · exact fits_of_lt_two_pow_w0 hw₀ hw hv
        · exact fits_zero w)
    (encode_matches := by
      intro o regs
      cases o <;> simp +decide [argMatch, encodeOp])
    (rep_supported := fun hreg hmem hbdd hr => hr.congr (hreg rBase rfl) hmem hbdd)
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j <;> decide)
    (incCur_eval := fun {x} h1 hfit_inc => by
      change x.regs rOne = 1 at h1
      change Data.put w x rCur (x.regs rCur + x.regs rOne) = some (x.set rCur (x.regs rCur + 1))
      rw [h1]
      exact Data.put_of_fits hfit_inc)
    (span_exec := fun {x} _ hfr hpar => by
      obtain ⟨x₁, he, hmem, hb, hfr₁, hk, hv, ha⟩ :=
        allocSpanCode_exec (NeZero.pos d) hfit hfr (hpar 0) (hpar 1) (hpar 2)
      refine ⟨x₁, he.within, hmem, hb, hfr₁, fun j => ?_⟩
      fin_cases j
      · exact hk
      · exact hv
      · exact ha)
    (setup_exec := fun {x₁} hbdd₁ hb₁ hfr₁ hpar₁ hzero => by
      obtain ⟨y, he, hb, hfr, -, -, -, hd_m, hw0_m, hM_m, hrest, hmod⟩ :=
        initSetupCode_exec hfit hb₁ hfr₁ (hpar₁ 0) (hpar₁ 1) (hpar₁ 2)
      refine ⟨y, he.within, hfr, ?_, le_rfl, hmod⟩
      refine ⟨he.within.bounded hbdd₁, hb, hd_m, hw0_m, hM_m, fun r => ?_, fun r j => ?_,
        by simp [SketchState.empty, fits_zero]⟩
      · rw [hrest _ (by unfold seedAddr; omega), hzero _ (seedAddr_mem_footprint r.isLt)]
        rfl
      · rw [hrest _ (by unfold counterAddr; omega),
          hzero _ (counterAddr_mem_footprint r.isLt j.isLt)]
        simp [SketchState.empty, CountMin.run, CountMin.get_zero])
    (step_exec := fun o hr hv harg => by
      obtain ⟨y, n, he, hn, hdec, hrep, hmod⟩ := opCode_spec hw₀ hM hw hfit o hr hv harg
      exact ⟨y, n, he, hdec, hrep, hmod, by omega⟩)

/-- Standard-basis Count-Min `WordRAM.StateTransitionImpl`, lifted instruction-for-instruction from
`Basis.exact`. -/
abbrev implStandard {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec w d w₀ M hM) w
      base ![d, w₀, M] (SketchState.empty d w₀ M) :=
  (impl hw₀ hM hw hfit).toStandard

/-- Canonical native result format for `CountMinOp.Result`. -/
def resultType : CountMinOp → ResultType
  | .update _ _ => .unit
  | .query _ => .nat

theorem resultType_eq (o : CountMinOp) : o.Result = (resultType o).Value := by
  cases o <;> rfl

/-- Paid 1-instruction canonical result recoding for standalone `DynamicProgram` projection. -/
def recoding {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    NativeResultRecoding CountMinOp.Result .standard rCM w
      (implStandard hw₀ hM hw hfit).decode (implStandard hw₀ hM hw hfit).rep
      (implStandard hw₀ hM hw hfit).potential :=
  NativeResultRecoding.ofCanonical rAns (fun _ => rAns) resultType resultType_eq
    fun {s x} o a _ hd => by
      cases o with
      | update _ _ => cases a; rfl
      | query _ =>
        change some (x.regs rAns) = some a at hd
        cases hd
        rfl

/-- Standalone `DynamicCertificate` over `Basis.standard` for the Word-RAM Count-Min sketch. -/
def certificate {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    DynamicCertificate (D := spec w d w₀ M hM)
      ((implStandard hw₀ hM hw hfit).toDynamicProgram (recoding hw₀ hM hw hfit)) w :=
  (implStandard hw₀ hM hw hfit).toCertificate (recoding hw₀ hM hw hfit) (fun _ _ _ _ => trivial)

/-- Worst-case instruction bound `opCharge d o + 2` (`17 * d + 21` per `update`, `20 * d + 21`
per `query`) for standalone `DynamicProgram` calls over `Basis.standard`, including 1-instruction
canonical recoding and final `halt`. -/
theorem instruction_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    DataStructure.Bound (certificate hw₀ hM hw hfit).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ o => opCharge d o + 2) := by
  intro s x o a y tr hr hv he
  exact (implStandard hw₀ hM hw hfit).toBound (recoding hw₀ hM hw hfit)
    (fun _ _ _ _ => trivial) (fun _ => rfl) hr hv he

private theorem totalCost_le_mul {w d w₀ M : ℕ} {hM : M ≤ w₀} [NeZero d]
    (s : SketchState d w₀ M) (ops : List CountMinOp) :
    (spec w d w₀ M hM).totalCost (fun _ o => opCharge d o + 2) s ops ≤
      ops.length * (20 * d + 21) := by
  induction ops generalizing s with
  | nil => simp [StateTransitionSpec.totalCost]
  | cons o ops ih =>
    simp only [StateTransitionSpec.totalCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ho : opCharge d o + 2 ≤ 20 * d + 21 := by cases o <;> (simp only [opCharge]; omega)
    exact (Nat.add_le_add ho (ih _)).trans_eq (Nat.add_comm _ _)

/-- Every admissible adaptive client executes on the standard-basis Word-RAM Count-Min sketch from
any valid representation `Rep base d w₀ M w hM s x` (for arbitrary fixed row seeds `s.seeds`),
returning the exact specification answer in at most `history.length * (20 * d + 21)`
instructions. -/
theorem client_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {β : Type*} (p : (spec w d w₀ M hM).Client β) {s : SketchState d w₀ M} {x : Data rCM}
    (hr : Rep base d w₀ M w hM s x)
    (hv : (spec w d w₀ M hM).ValidHistory s ((spec w d w₀ M hM).clientHistory s p)) :
    ∃ y traces,
      DataStructure.Executes
        (((implStandard hw₀ hM hw hfit).toDynamicProgram (recoding hw₀ hM hw hfit)).ExecOp w)
        p x ((spec w d w₀ M hM).clientResult s p) y traces ∧
      Rep base d w₀ M w hM ((spec w d w₀ M hM).clientState s p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec w d w₀ M hM).clientHistory s p).length * (20 * d + 21) := by
  obtain ⟨y, traces, he, hy, htot⟩ :=
    (implStandard hw₀ hM hw hfit).run_client_bound (recoding hw₀ hM hw hfit)
      (fun _ _ _ _ => trivial) (fun _ => rfl) p hr hv
  exact ⟨y, traces, he, hy, htot.trans (totalCost_le_mul s _)⟩

end Cslib.DataStructure.CountMin.WordRAM
