/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.GF2Rank
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Uniform quantum oracle circuit deciding Simon's decision language

When every slice `n ≥ 1` of `B : Set (List Bool)` satisfies `Cslib.QueryComplexity.SimonPromise`
(`Cslib.Complexity.IsSimonOracle B`), the unary decision language `Cslib.Complexity.simonLanguage B`
lies in `Cslib.Complexity.BQPWithOracle B encBits`
(`Cslib.Complexity.simonLanguage_mem_BQPWithOracle`).

On input `x` of length `ℓ`, one uniform oracle circuit family runs `(ℓ + 2)` parallel Simon rounds
side by side via `hadamardCodes` and `simonStepCodes`, applies a second `hadamardCodes` layer, and
compiles `1 ≤ ℓ ∧ x.all id ∧ GF2Rank.hasKernel (ℓ + 2) ℓ xs` into reversible classical gates,
matching the acceptance probability of `Cslib.Quantum.simonAlg` (`simonAlg_spec`).

## Main results

* `Cslib.Complexity.simonLanguage_mem_BQPWithOracle`: `IsSimonOracle B → simonLanguage B ∈ BQP^B`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
-/

public section

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode _root_.Turing _root_.Turing.MultiTapeTM Circuits
  Circuits.Boolean

/-- **Simon's quantum algorithm in `BQPWithOracle`** [Simon][Simon1997]: for every Simon promise
oracle `B`, `simonLanguage B ∈ BQPWithOracle B encBits`. -/
theorem simonLanguage_mem_BQPWithOracle {B : Set (List Bool)} (hB : IsSimonOracle B) :
    simonLanguage B ∈ BQPWithOracle B encBits := by
  classical
  let m : ℕ → ℕ := fun ℓ => ℓ + 2
  let inW : ℕ → ℕ := fun ℓ => ℓ + m ℓ * ℓ
  have hm_pt : ComputableInPolyTime m encUnary encUnary := by dsimp [m]; fun_prop
  have hinW_pt : ComputableInPolyTime inW encUnary encUnary := by dsimp [inW, m]; fun_prop
  let postFn : ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
    [decide (1 ≤ ℓ) && (w.take ℓ).all id &&
      GF2Rank.hasKernel (m ℓ) ℓ ((w.drop ℓ).take (m ℓ * ℓ))]
  have hpostFn_pt : ComputableInPolyTime postFn (encProd encUnary encBits) encBits := by
    let encIn := encProd encUnary encBits
    have hℓ := ComputableInPolyTime.fst encUnary encBits
    have hw := ComputableInPolyTime.snd encUnary encBits
    have hpos : ComputableInPolyTime (fun u : ℕ × List Bool => decide (1 ≤ u.1)) encIn encBool :=
      ComputableInPolyTime.unary_le' (.const 1) hℓ
    have hx := ComputableInPolyTime.bitsTakeWithInput hw hℓ
    have hall : ComputableInPolyTime (fun u : ℕ × List Bool => (u.2.take u.1).all id)
        encIn encBool :=
      ComputableInPolyTime.bitsAllWithInput hx (ComputableInPolyTime.snd encIn encBool)
    have hxs := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw hℓ)
      (ComputableInPolyTime.unary_mul' (hm_pt.comp hℓ) hℓ)
    have hkern := GF2Rank.computableInPolyTime_hasKernel.comp
      (((hm_pt.comp hℓ).prod hℓ).prod hxs)
    have hbit := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hpos.prod hall)).prod hkern)
    exact ComputableInPolyTime.bitsCons hbit (.const [])
  obtain ⟨postCircuits, hpostCode, hpostEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := inW) (m := fun _ => 1) hinW_pt (.const 1) hpostFn_pt
  obtain ⟨postGates, hpg_eq, hpostGates_pt⟩ : ∃ postGates : ℕ → ℕ,
      (∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ) ∧
      ComputableInPolyTime postGates encUnary encUnary :=
    ⟨fun ℓ => (postCircuits ℓ).code.1.length, fun _ => rfl, by have := hpostCode.fst'; fun_prop⟩
  let xBase : ℕ → ℕ → ℕ := fun n ℓ => 2 * n + 2 * ℓ + 2
  let ysBase : ℕ → ℕ → ℕ := fun n ℓ => xBase n ℓ + inW ℓ + postGates ℓ + 1
  let totalW : ℕ → ℕ → ℕ := fun n ℓ => ysBase n ℓ + m ℓ * ℓ
  let queryPairs : ℕ → List (ℕ × ℕ) := fun ℓ =>
    (List.range (m ℓ)).flatMap fun r => (List.range ℓ).map fun j => (r, j)
  let queryInsts : ℕ → ℕ → OracleCircuit := fun n ℓ =>
    (queryPairs ℓ).flatMap fun rj =>
      simonStepCodes ℓ (xBase n ℓ + ℓ) (ysBase n ℓ) rj.1 rj.2
  let postCodes : ℕ → ℕ → List GateCode := fun n ℓ =>
    let code := (postCircuits ℓ).code
    let z := inW ℓ + code.1.length
    ((Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))) ++
      [(false, 0, [xBase n ℓ + Reversible.outQubit z (code.2.getD 0 0)])]
  have hF_pt : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        ({ width := totalW sz.securityParameter sz.classicalInputLength
           queryWidth := 2 * sz.classicalInputLength + 1
           responseWidth := 1
           quantumInputWidth := 0
           outputWidth := 1
           instructions :=
             ((moveInputCodes (xBase sz.securityParameter sz.classicalInputLength)
                 sz.classicalInputLength ++
               hadamardCodes
                 (xBase sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
                 (m sz.classicalInputLength * sz.classicalInputLength)).map
               fun g => OracleGateCode.gate (false, g)) ++
             queryInsts sz.securityParameter sz.classicalInputLength ++
             ((hadamardCodes
                 (xBase sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
                 (m sz.classicalInputLength * sz.classicalInputLength) ++
               postCodes sz.securityParameter sz.classicalInputLength).map
               fun g => OracleGateCode.gate (false, g)) } : OracleCircuitDescription))
      encOracleInputSize encOracleCircuitDescription := by
    open scoped OracleInputSize OracleCircuitDescription in
    have hℓ_sz : ComputableInPolyTime OracleInputSize.classicalInputLength
        encOracleInputSize encUnary := by fun_prop
    have hn_sz : ComputableInPolyTime OracleInputSize.securityParameter
        encOracleInputSize encUnary := by fun_prop
    have hm_sz := hm_pt.comp hℓ_sz
    have hpg_sz := hpostGates_pt.comp hℓ_sz
    have hinW_sz := hinW_pt.comp hℓ_sz
    have hxB : ComputableInPolyTime
        (fun sz : OracleInputSize => xBase sz.securityParameter sz.classicalInputLength)
        encOracleInputSize encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) hn_sz)
          (ComputableInPolyTime.unary_mul' (.const 2) hℓ_sz))
        (.const 2)
    have hysB : ComputableInPolyTime
        (fun sz : OracleInputSize => ysBase sz.securityParameter sz.classicalInputLength)
        encOracleInputSize encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hxB hinW_sz) hpg_sz)
        (.const 1)
    have htotW : ComputableInPolyTime
        (fun sz : OracleInputSize => totalW sz.securityParameter sz.classicalInputLength)
        encOracleInputSize encUnary :=
      ComputableInPolyTime.unary_add' hysB (ComputableInPolyTime.unary_mul' hm_sz hℓ_sz)
    have hmove := computableInPolyTime_moveInputCodes hxB hℓ_sz
    have hhad := computableInPolyTime_hadamardCodes
      (ComputableInPolyTime.unary_add' hxB hℓ_sz)
      (ComputableInPolyTime.unary_mul' hm_sz hℓ_sz)
    have hpairs : ComputableInPolyTime
        (fun sz : OracleInputSize => queryPairs sz.classicalInputLength)
        encOracleInputSize (encList (encProd encUnary encUnary)) := by
      dsimp only [queryPairs, m]; fun_prop
    have hstepPair : ComputableInPolyTime
        (fun p : OracleInputSize × (ℕ × ℕ) =>
          simonStepCodes p.1.classicalInputLength
            (xBase p.1.securityParameter p.1.classicalInputLength + p.1.classicalInputLength)
            (ysBase p.1.securityParameter p.1.classicalInputLength) p.2.1 p.2.2)
        (encProd encOracleInputSize (encProd encUnary encUnary))
        (encList encOracleGateCode) := by
      have hp1 := ComputableInPolyTime.fst encOracleInputSize (encProd encUnary encUnary)
      have hp2 := ComputableInPolyTime.snd encOracleInputSize (encProd encUnary encUnary)
      exact computableInPolyTime_simonStepCodes (hℓ_sz.comp hp1)
        (ComputableInPolyTime.unary_add' (hxB.comp hp1) (hℓ_sz.comp hp1))
        (hysB.comp hp1)
        ((ComputableInPolyTime.fst encUnary encUnary).comp hp2)
        ((ComputableInPolyTime.snd encUnary encUnary).comp hp2)
    have hqueries : ComputableInPolyTime
        (fun sz : OracleInputSize => queryInsts sz.securityParameter sz.classicalInputLength)
        encOracleInputSize (encList encOracleGateCode) :=
      ComputableInPolyTime.flatMapWithInput hpairs hstepPair
    have hpost : ComputableInPolyTime
        (fun sz : OracleInputSize => postCodes sz.securityParameter sz.classicalInputLength)
        encOracleInputSize (encList encGateCode) := by
      have hpc : ComputableInPolyTime
          (fun sz : OracleInputSize => (postCircuits sz.classicalInputLength).code)
          encOracleInputSize encCode := hpostCode.comp hℓ_sz
      have hz := ComputableInPolyTime.unary_add' hinW_sz
        ((ComputableInPolyTime.length_list encGate).comp hpc.fst')
      have hcodes := Reversible.computableInPolyTime_codes
        (n := fun sz : OracleInputSize => inW sz.classicalInputLength)
        (z := fun sz : OracleInputSize =>
          inW sz.classicalInputLength + (postCircuits sz.classicalInputLength).code.1.length)
        (gates := fun sz : OracleInputSize => (postCircuits sz.classicalInputLength).code.1)
        hinW_sz hz hpc.fst'
      have heval := computableInPolyTime_map_shift hxB hcodes
      have hcopyOut := computableInPolyTime_copyOutCode hxB hz hpc.snd'
      exact ComputableInPolyTime.listAppend' heval hcopyOut
    have hpre := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' hmove hhad)
    have hend := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' hhad hpost)
    have hinsts := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hpre hqueries) hend
    have hqW := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) hℓ_sz) (.const 1)
    exact computableInPolyTime_oracleCircuitDescription htotW hqW (.const 1) (.const 0)
      (.const 1) hinsts
  have hpost_cls (n ℓ : ℕ) : IsClassical (totalW n ℓ) (postCodes n ℓ) := by
    dsimp only [postCodes]
    set code := (postCircuits ℓ).code
    set z := inW ℓ + code.1.length
    have hzW : xBase n ℓ + (z + 1) ≤ totalW n ℓ := by
      have := hpg_eq ℓ; dsimp [totalW, ysBase, z, code]; omega
    have heval : IsClassical (totalW n ℓ)
        ((Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))) :=
      isClassical_map_shift hzW (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z))
    have hcopy : IsClassical (totalW n ℓ)
        [(false, 0, [xBase n ℓ + Reversible.outQubit z (code.2.getD 0 0)])] := by
      intro g hg
      rw [List.mem_singleton.mp hg]
      have hxB_pos : 0 < xBase n ℓ := by dsimp [xBase]; omega
      exact ⟨rfl, by simp [GateCode.WellFormed, Reversible.outQubit]; omega⟩
    exact IsClassical.append.mpr ⟨heval, hcopy⟩
  let F : UniformOracleCircuitFamily :=
    { description n ℓ :=
        { width := totalW n ℓ
          queryWidth := 2 * ℓ + 1
          responseWidth := 1
          quantumInputWidth := 0
          outputWidth := 1
          instructions :=
            ((moveInputCodes (xBase n ℓ) ℓ ++
              hadamardCodes (xBase n ℓ + ℓ) (m ℓ * ℓ)).map
              fun g => OracleGateCode.gate (false, g)) ++
            queryInsts n ℓ ++
            ((hadamardCodes (xBase n ℓ + ℓ) (m ℓ * ℓ) ++ postCodes n ℓ).map
              fun g => OracleGateCode.gate (false, g)) }
      computableInPolyTime_description := hF_pt
      wellFormed n ℓ := by
        refine ⟨by dsimp [totalW, ysBase, xBase]; omega,
          by dsimp [totalW, ysBase, xBase]; omega,
          by dsimp [totalW, ysBase, xBase]; omega, fun inst hinst => ?_⟩
        dsimp only at hinst ⊢
        rcases List.mem_append.mp hinst with hleft | hright
        · rcases List.mem_append.mp hleft with hpre | hq
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpre
            rcases List.mem_append.mp hg with hm | hh
            · exact (isClassical_moveInputCodes (by dsimp [xBase]; omega)
                (by dsimp [totalW, ysBase, inW]; omega) g hm).2
            · exact wellFormed_hadamardCodes (by dsimp [totalW, ysBase, inW]; omega) g hh
          · obtain ⟨⟨r, j⟩, hrj, hmem⟩ := List.mem_flatMap.mp hq
            obtain ⟨r', hr', hj'⟩ := List.mem_flatMap.mp hrj
            obtain ⟨j', hj'', heq⟩ := List.mem_map.mp hj'
            cases heq
            have hr_lt : r < ℓ + 2 := List.mem_range.mp hr'
            have hj_lt : j < ℓ := List.mem_range.mp hj''
            obtain ⟨hc1, hc2⟩ := isClassical_simonStepCodes
              (W := totalW n ℓ) (xsBase := xBase n ℓ + ℓ) (ysBase := ysBase n ℓ)
              hr_lt hj_lt (by dsimp [xBase]; omega) (by dsimp [ysBase, inW, m]; omega)
              (by dsimp [totalW, m]; omega)
            dsimp only [simonStepCodes] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · rcases List.mem_append.mp hmem with hmem | hmem
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
                exact (hc1 g hg).2
              · rw [List.mem_singleton.mp hmem]
                dsimp [OracleGateCode.WellFormed, totalW, ysBase, xBase]; omega
            · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
              exact (hc2 g hg).2
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hright
          rcases List.mem_append.mp hg with hh | hp
          · exact wellFormed_hadamardCodes (by dsimp [totalW, ysBase, inW]; omega) g hh
          · exact (hpost_cls n ℓ g hp).2 }
  rw [mem_BQPWithOracle]
  refine ⟨F, fun x => ?_⟩
  dsimp only [encBits_apply]
  set ℓ := x.length
  set W := (F.description 0 x.length).width
  set xB := xBase 0 ℓ
  set ysB := ysBase 0 ℓ
  set H := languageOracleTable B (2 * ℓ + 1) 1
  have hm_eq : m ℓ = ℓ + 2 := rfl
  have hinW_eq : inW ℓ = ℓ + m ℓ * ℓ := rfl
  have hxB_eq : xB = 2 * ℓ + 2 := by simp [xB, xBase]
  have hysB_eq : ysB = xB + inW ℓ + postGates ℓ + 1 := rfl
  have hW_tot : W = ysB + m ℓ * ℓ := rfl
  have hW_pos : 0 < W := F.width_zero_pos ℓ
  have hxsW : (xB + ℓ) + m ℓ * ℓ ≤ W := by omega
  let simonKet (z y : Fin (m ℓ * ℓ) → Bool) : Fin W → Bool := fun k =>
    if xB ≤ k.val ∧ k.val < xB + ℓ then x.getD (k.val - xB) false
    else if h1 : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + m ℓ * ℓ then
      z ⟨k.val - (xB + ℓ), by omega⟩
    else if h2 : ysB ≤ k.val ∧ k.val < ysB + m ℓ * ℓ then
      y ⟨k.val - ysB, by omega⟩
    else false
  have hsimonKet_inj : Function.Injective (Function.uncurry simonKet) := by
    rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ heq
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · have hk : xB + ℓ + t.val < W := by have := t.isLt; omega
      have h := congrFun heq ⟨xB + ℓ + t.val, hk⟩
      simpa [simonKet, show ¬(xB + ℓ + t.val < xB + ℓ) by omega, t.isLt] using h
    · have hk : ysB + t.val < W := by have := t.isLt; omega
      have h := congrFun heq ⟨ysB + t.val, hk⟩
      have h1 : ¬(ysB + t.val < xB + ℓ) := by omega
      have h2 : ¬(ysB + t.val < xB + ℓ + m ℓ * ℓ) := by omega
      simpa [simonKet, h1, h2, t.isLt] using h
  have hmove_ket :
      classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x)) = simonKet 0 0 := by
    refine funext fun k => ?_
    rw [← readBit_fin (classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x))) k,
      classicalRun_moveInputCodes (by omega) (by omega) rfl k.val]
    dsimp only [simonKet, Pi.zero_apply, Bool.zero_eq_false]
    split_ifs <;> rfl
  have hglue_ket (a z y : Fin (m ℓ * ℓ) → Bool) :
      glue (blockEmb (xB + ℓ) hxsW) z (simonKet a y) = simonKet z y := by
    funext k
    rw [glue_blockEmb_apply hxsW]
    by_cases hk : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + m ℓ * ℓ
    · rw [dite_eq_left hk]
      simp only [simonKet, show ¬(k.val < xB + ℓ) by omega, and_false, ↓reduceIte]
      rw [dite_eq_left hk]
    · rw [dite_eq_right hk]
      dsimp only [simonKet]
      split_ifs <;> rfl
  have hcomp_ket (a y : Fin (m ℓ * ℓ) → Bool) :
      simonKet a y ∘ blockEmb (xB + ℓ) hxsW = a := by
    funext t
    have ht := t.isLt
    have hk : (blockEmb (xB + ℓ) hxsW t : ℕ) = xB + ℓ + t.val := by
      rw [blockEmb_apply_val]; omega
    simp only [Function.comp_apply, simonKet, hk,
      show ¬(xB + ℓ + t.val < xB + ℓ) by omega, and_false, ↓reduceIte]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 1; ext; dsimp; omega
  let flatG (a : Fin (m ℓ * ℓ) → Bool) : Fin (m ℓ * ℓ) → Bool := fun t =>
    oracleSimonFun B ℓ (BitString.block a (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  have hqueries_ket (a : Fin (m ℓ * ℓ) → Bool) :
      Circuit.eval (OracleCircuit.toCircuit W H (queryInsts 0 ℓ)) (ket (simonKet a 0)) =
        ket (simonKet a (flatG a)) := by
    let partY (K : ℕ) : Fin (m ℓ * ℓ) → Bool := fun t =>
      if t.val < K then flatG a t else false
    have hpair_step : ∀ (r j : ℕ) (hr : r < m ℓ) (hj : j < ℓ),
        Circuit.eval (OracleCircuit.toCircuit W H (simonStepCodes ℓ (xB + ℓ) ysB r j))
          (ket (simonKet a (partY (r * ℓ + j)))) =
          ket (simonKet a (partY (r * ℓ + j + 1))) := by
      intro r j hr hj
      have hrℓ : r * ℓ + j < m ℓ * ℓ := by
        have : (r + 1) * ℓ ≤ m ℓ * ℓ := Nat.mul_le_mul_right ℓ hr
        linarith
      have hlow : ∀ p ≤ 2 * ℓ + 1, readBit (simonKet a (partY (r * ℓ + j))) p = false := by
        intro p hp
        rw [readBit_of_lt _ (by omega)]
        have h1 : ¬(xB ≤ p) := by omega
        have h2 : ¬(xB + ℓ ≤ p) := by omega
        have h3 : ¬(ysB ≤ p) := by omega
        simp [simonKet, h1, h2, h3]
      have hy0 : readBit (simonKet a (partY (r * ℓ + j))) (ysB + (r * ℓ + j)) = false := by
        rw [readBit_of_lt _ (by omega)]
        have h1 : ¬(ysB + (r * ℓ + j) < xB + ℓ) := by omega
        have h2 : ¬(ysB + (r * ℓ + j) < xB + ℓ + m ℓ * ℓ) := by omega
        simp [simonKet, h1, h2, hrℓ, partY]
      rw [eval_simonStepCodes_ket B (W := W) (ℓ := ℓ) (xsBase := xB + ℓ) (ysBase := ysB)
        (show r < ℓ + 2 from hr) hj (by omega) (by rw [← hm_eq]; omega)
        (by rw [← hm_eq]) hlow hy0]
      congr 1
      have hread_a : (fun i : Fin ℓ =>
          readBit (simonKet a (partY (r * ℓ + j))) (xB + ℓ + (r * ℓ + i.val))) =
          BitString.block a ⟨r, hr⟩ := by
        funext i
        have hi_lt : r * ℓ + i.val < m ℓ * ℓ := by
          have : (r + 1) * ℓ ≤ m ℓ * ℓ := Nat.mul_le_mul_right ℓ hr
          have := i.isLt; linarith
        rw [readBit_of_lt _ (by omega)]
        have h1 : ¬(xB + ℓ + (r * ℓ + i.val) < xB + ℓ) := by omega
        simp only [simonKet, h1, and_false, ↓reduceIte]
        rw [dite_eq_left ⟨by omega, by omega⟩, BitString.block_apply]
        congr 1; apply Fin.ext; dsimp [finProdFinEquiv]; rw [Nat.add_sub_cancel_left]; ring
      rw [hread_a]
      have hfin_eq : finProdFinEquiv.symm (⟨r * ℓ + j, hrℓ⟩ : Fin (m ℓ * ℓ)) =
          (⟨r, hr⟩, ⟨j, hj⟩) := by
        apply finProdFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; dsimp [finProdFinEquiv]; ring
      funext k
      by_cases hk : k.val = ysB + (r * ℓ + j)
      · have hk_fin : k = ⟨ysB + (r * ℓ + j), by omega⟩ := Fin.ext hk
        rw [hk_fin, Function.update_self]
        have h1 : ¬(ysB + (r * ℓ + j) < xB + ℓ) := by omega
        have h2 : ¬(ysB + (r * ℓ + j) < xB + ℓ + m ℓ * ℓ) := by omega
        simp only [simonKet, h1, h2, and_false, ↓reduceIte, ↓reduceDIte]
        rw [dite_eq_left ⟨by omega, by omega⟩]
        simp only [Nat.add_sub_cancel_left, partY, Nat.lt_succ_self, ↓reduceIte, flatG, hfin_eq]
      · rw [Function.update_of_ne
          (show k ≠ ⟨ysB + (r * ℓ + j), by omega⟩ from Fin.ne_of_val_ne hk)]
        dsimp only [simonKet]
        split_ifs with c1 c2 c3
        · rfl
        · rfl
        · dsimp only [partY]
          have hne_sub : k.val - ysB ≠ r * ℓ + j := by omega
          have hiff : (k.val - ysB < r * ℓ + j) ↔ (k.val - ysB < r * ℓ + j + 1) := by omega
          by_cases hlt' : k.val - ysB < r * ℓ + j
          · rw [ite_eq_left hlt', ite_eq_left (hiff.mp hlt')]
          · rw [ite_eq_right hlt', ite_eq_right (mt hiff.mpr hlt')]
        · rfl
    have hrow_step : ∀ (r : ℕ) (hr : r < m ℓ),
        ∀ J ≤ ℓ,
          Circuit.eval
            (OracleCircuit.toCircuit W H
              (((List.range J).map fun j => (r, j)).flatMap fun rj =>
                simonStepCodes ℓ (xB + ℓ) ysB rj.1 rj.2))
            (ket (simonKet a (partY (r * ℓ)))) =
          ket (simonKet a (partY (r * ℓ + J))) := by
      intro r hr J hJ
      induction J with
      | zero => simp [OracleCircuit.toCircuit]
      | succ J ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append,
          OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append, ih (by omega)]
        simpa only [List.map_singleton, List.flatMap_singleton, Nat.add_assoc] using
          hpair_step r J hr (by omega)
    have hall_rows : ∀ R ≤ m ℓ,
        Quantum.Circuit.eval
          (OracleCircuit.toCircuit W H
            (((List.range R).flatMap fun r => (List.range ℓ).map fun j => (r, j)).flatMap
              fun rj => simonStepCodes ℓ (xB + ℓ) ysB rj.1 rj.2))
          (ket (simonKet a (partY 0))) =
        ket (simonKet a (partY (R * ℓ))) := by
      intro R hR
      induction R with
      | zero => simp [OracleCircuit.toCircuit]
      | succ R ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append,
          OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append, ih (by omega)]
        simpa [Nat.succ_mul] using hrow_step R (by omega) ℓ le_rfl
    have h0 : partY 0 = 0 := funext fun t => by simp [partY, Bool.zero_eq_false]
    have hm_end : partY (m ℓ * ℓ) = flatG a := funext fun t => by simp [partY, t.isLt]
    simpa [queryInsts, queryPairs, h0, hm_end] using hall_rows (m ℓ) le_rfl
  have hmove_cls : IsClassical W (moveInputCodes xB ℓ) :=
    isClassical_moveInputCodes (by omega) (by omega)
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m ℓ * ℓ)
  set ψ₂ : Qubits W :=
    ∑ a : Fin (m ℓ * ℓ) → Bool, c • ∑ z : Fin (m ℓ * ℓ) → Bool,
      (((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c) • ket (simonKet z (flatG a))
  obtain ⟨pc, hpc_def⟩ : ∃ pc, pc = postCodes 0 ℓ := ⟨_, rfl⟩
  have hrun_eq : F.languageRun B x =
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes W pc) ψ₂ := by
    have hrun_def : F.languageRun B x =
        Quantum.Circuit.eval
          (OracleCircuit.toCircuit W H
            (((moveInputCodes xB ℓ ++ hadamardCodes (xB + ℓ) (m ℓ * ℓ)).map
                fun g => OracleGateCode.gate (false, g)) ++
              queryInsts 0 ℓ ++
              ((hadamardCodes (xB + ℓ) (m ℓ * ℓ) ++ pc).map
                fun g => OracleGateCode.gate (false, g))))
          (ket (inputState W (false :: x))) := by
      rw [hpc_def]
      exact F.languageRun_eq B x
    have hψ₂_def : ψ₂ = ∑ a : Fin (m ℓ * ℓ) → Bool, c • ∑ z : Fin (m ℓ * ℓ) → Bool,
        (((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c) • ket (simonKet z (flatG a)) := rfl
    have hc_def : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m ℓ * ℓ) = c := rfl
    rw [hrun_def, hψ₂_def,
      OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
      Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
      OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
      Quantum.Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_ofCodes_ket hmove_cls, hmove_ket,
      eval_hadamardCodes_ket hxsW (simonKet 0 0) fun i => by
        have := (hcomp_ket 0 0); exact congrFun this i]
    simp only [hglue_ket, map_sum, map_smul, hqueries_ket,
      eval_hadamardCodes_ket_signVal hxsW, hcomp_ket, hc_def]
  have hψ₂_ket (z y : Fin (m ℓ * ℓ) → Bool) :
      ψ₂.ofLp (simonKet z y) =
        c * c * ∑ a with flatG a = y, ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
    simp only [ψ₂, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      ket_apply, smul_eq_mul]
    have hinner (a : Fin (m ℓ * ℓ) → Bool) :
        (∑ z' : Fin (m ℓ * ℓ) → Bool,
          (((BitString.signVal (a ⬝ᵥ z') : ℝ) : ℂ) * c) *
            if simonKet z y = simonKet z' (flatG a) then (1 : ℂ) else 0) =
        if flatG a = y then ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c else 0 := by
      rw [Finset.sum_eq_single z]
      · by_cases hy : flatG a = y
        · rw [hy]; simp
        · have hne : simonKet z y ≠ simonKet z (flatG a) := fun h =>
            hy (Prod.mk.inj (@hsimonKet_inj (z, y) (z, flatG a) h)).2.symm
          simp [hy, hne]
      · intro z' _ hz'
        have hne : simonKet z y ≠ simonKet z' (flatG a) := fun h =>
          hz' (Prod.mk.inj (@hsimonKet_inj (z, y) (z', flatG a) h)).1.symm
        simp [hne]
      · simp
    simp only [hinner, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have hψ₂_off (Y : Fin W → Bool) (hnot : ∀ z y, Y ≠ simonKet z y) : ψ₂.ofLp Y = 0 := by
    simp only [ψ₂, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      ket_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (hnot z (flatG a)), mul_zero], mul_zero]
  have hpost_bit (z y : Fin (m ℓ * ℓ) → Bool) :
      classicalRun pc (simonKet z y) ∈ accepting W ↔
        (decide (1 ≤ ℓ) && x.all id &&
          GF2Rank.hasKernel (m ℓ) ℓ (List.ofFn z)) = true := by
    set code := (postCircuits ℓ).code
    set z_out := inW ℓ + code.1.length
    set evalG := (Reversible.codes (inW ℓ) z_out code.1).map (GateCode.shift xB)
    set copyOut : List GateCode :=
      [(false, 0, [xB + Reversible.outQubit z_out (code.2.getD 0 0)])]
    have hz_le : xB + (inW ℓ + code.1.length + 1) ≤ W := by
      have := hpg_eq ℓ; dsimp only [code] at *; omega
    let w : List Bool := x ++ List.ofFn z
    have hx_len : x.length = ℓ := rfl
    have hw_len : w.length = inW ℓ := by simp [w, inW, hx_len]
    have hlow : ∀ p < xB, readBit (simonKet z y) p = false := by
      intro p hp
      rw [readBit_of_lt _ (by omega)]
      have h1 : ¬(xB ≤ p) := by omega
      have h2 : ¬(xB + ℓ ≤ p) := by omega
      have h3 : ¬(ysB ≤ p) := by omega
      simp [simonKet, h1, h2, h3]
    have hblk : ∀ p, xB ≤ p → p < xB + (inW ℓ + code.1.length + 1) →
        readBit (simonKet z y) p = w.getD (p - xB) false := by
      intro p hp1 hp2
      rw [readBit_of_lt _ (by omega)]
      have hnot_ys : ¬(ysB ≤ p) := by
        have := hpg_eq ℓ; dsimp only [code] at hp2 ⊢; omega
      by_cases hp_x : p < xB + ℓ
      · simp only [simonKet, hp1, hp_x, and_self, ↓reduceIte, w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      · by_cases hp_xs : p < xB + ℓ + m ℓ * ℓ
        · simp only [simonKet, hp_x, and_false, ↓reduceIte]
          rw [dite_eq_left ⟨by omega, hp_xs⟩]
          have hsub : p - xB - x.length = p - (xB + ℓ) := by omega
          simp only [w, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hsub, List.getElem?_ofFn,
            dite_eq_left (by omega), Option.getD_some]
        · simp only [simonKet, hp_x, hp_xs, hnot_ys, and_false, false_and, ↓reduceIte, ↓reduceDIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [hw_len]; dsimp [inW]; omega), Option.getD_none]
    obtain ⟨hY₁_low, hY₁_out⟩ :=
      readBit_shiftedCodes_outQubit (postCircuits ℓ) hz_le hw_len hlow hblk
    set Y₁ := classicalRun evalG (simonKet z y)
    have hwFin :
        (List.ofFn fun i : Fin (inW ℓ) => w[i.val]'(by rw [hw_len]; exact i.isLt)) = w := by
      apply List.ext_getElem (by simp [hw_len]); intro i _ _; simp
    have hsem : readBit Y₁ (xB + Reversible.outQubit z_out (code.2.getD 0 0)) =
        (postFn (ℓ, w)).getD 0 false := by
      have h := hpostEval ℓ (fun i => w[i.val]'(by rw [hw_len]; exact i.isLt)) 0
      rw [hwFin] at h
      exact (hY₁_out 0).trans h
    have hpostFn_w : (postFn (ℓ, w)).getD 0 false =
        (decide (1 ≤ ℓ) && x.all id && GF2Rank.hasKernel (m ℓ) ℓ (List.ofFn z)) := by
      have hz_len : (List.ofFn z).length = m ℓ * ℓ := List.length_ofFn
      dsimp only [postFn, w]
      rw [List.take_left' hx_len, List.drop_left' hx_len, List.take_of_length_le hz_len.le]
      rfl
    rw [hpostFn_w] at hsem
    have hpc_eq : pc = evalG ++ copyOut := hpc_def
    rw [hpc_eq, mem_accepting hW_pos, classicalRun_append,
      ← readBit_of_lt (classicalRun copyOut Y₁) hW_pos]
    simp only [copyOut, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, hW_pos, and_self, decide_true, Bool.true_and,
      List.all_cons, List.all_nil, Bool.and_true, hY₁_low 0 (by omega),
      Bool.false_xor]
    rw [hsem]
  have hpc_cls : IsClassical W pc := hpc_def ▸ hpost_cls 0 ℓ
  have hprob_eq : F.languageAcceptProb B x =
      ∑ zy : (Fin (m ℓ * ℓ) → Bool) × (Fin (m ℓ * ℓ) → Bool),
        if (decide (1 ≤ ℓ) && x.all id &&
            GF2Rank.hasKernel (m ℓ) ℓ (List.ofFn zy.1)) = true then
          ‖ψ₂.ofLp (simonKet zy.1 zy.2)‖ ^ 2
        else 0 := by
    rw [F.languageAcceptProb_eq, hrun_eq,
      Quantum.Circuit.measureProb_eval_ofCodes hpc_cls]
    set img := Finset.univ.image (Function.uncurry simonKet)
    rw [← Finset.sum_subset (Finset.subset_univ img) fun Y _ hY => by
      have hnot : ∀ z y, Y ≠ simonKet z y := fun z y h =>
        hY (Finset.mem_image.mpr ⟨(z, y), Finset.mem_univ _, h.symm⟩)
      rw [hψ₂_off Y hnot]; simp]
    rw [Finset.sum_image fun _ _ _ _ h => hsimonKet_inj h]
    refine Finset.sum_congr rfl fun ⟨z, y⟩ _ => ?_
    dsimp only [Function.uncurry_apply_pair]
    exact if_congr (hpost_bit z y) rfl rfl
  by_cases hvalid : (∀ b ∈ x, b = true) ∧ 1 ≤ ℓ
  · obtain ⟨hall_true, hℓ_pos⟩ := hvalid
    have hall_id : x.all id = true := List.all_eq_true.mpr hall_true
    obtain ⟨s, hs_prom⟩ := hB ℓ hℓ_pos
    have hmem_iff : x ∈ simonLanguage B ↔ s ≠ 0 := by
      rw [simonLanguage, Set.mem_ofPred_eq, and_iff_right hall_true, and_iff_right hℓ_pos]
      exact not_injective_iff_ne_zero_of_simonPromise hs_prom
    let N := Fintype.card ((Fin ℓ → Bool) × Fin ℓ)
    let E : Fin N ≃ (Fin ℓ → Bool) × Fin ℓ := (Fintype.equivFin _).symm
    have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩
    let i₀ : Fin N := ⟨0, hN_pos⟩
    let X := QueryComplexity.simonInput E (oracleSimonFun B ℓ)
    have hX_prom : QueryComplexity.SimonPromise (QueryComplexity.simonFun E X) s := by
      simpa only [X, QueryComplexity.simonFun_simonInput] using hs_prom
    let eFlat : (Fin (m ℓ) × Fin ℓ → Bool) ≃ (Fin (m ℓ * ℓ) → Bool) :=
      Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)
    have heFlat_dot (u v : Fin (m ℓ) × Fin ℓ → Bool) : eFlat u ⬝ᵥ eFlat v = u ⬝ᵥ v := by
      rw [dotProduct, dotProduct]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    have heFlat_G (u : Fin (m ℓ) × Fin ℓ → Bool) : flatG (eFlat u) = eFlat (simonG E X u) := by
      funext t
      have hg : eFlat (simonG E X u) t =
          oracleSimonFun B ℓ (Function.curry u (finProdFinEquiv.symm t).1)
            (finProdFinEquiv.symm t).2 := by
        change simonG E X u (finProdFinEquiv.symm t) = _
        rw [simonG_apply, QueryComplexity.simonFun_simonInput]
      rw [hg]
      dsimp only [flatG]
      congr 2
      funext i
      simp [BitString.block, eFlat, Function.curry]
    have hc_eq : c = (((Real.sqrt (2 ^ Fintype.card (Fin (m ℓ) × Fin ℓ)))⁻¹ : ℝ) : ℂ) := by
      have hcard : Fintype.card (Fin (m ℓ) × Fin ℓ) = m ℓ * ℓ := by simp
      rw [hcard]
      have hsqrt_pow (k : ℕ) : ((Real.sqrt 2)⁻¹ : ℝ) ^ k = (Real.sqrt (2 ^ k))⁻¹ := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), mul_inv, ih]
      simpa only [c, Complex.ofReal_pow] using congrArg Complex.ofReal (hsqrt_pow (m ℓ * ℓ))
    have hamp_eq (u v : Fin (m ℓ) × Fin ℓ → Bool) :
        ψ₂.ofLp (simonKet (eFlat u) (eFlat v)) =
          (run (simonAlg (m ℓ) E i₀) (simonInit i₀) X (m ℓ * ℓ)).ofLp (i₀, false, ⟨u, v⟩) := by
      rw [hψ₂_ket, run_simonAlg_apply, ite_eq_left ⟨rfl, rfl⟩, ← hc_eq]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv eFlat.symm _ _ fun a => ?_
      have ha_eq : eFlat (eFlat.symm a) = a := eFlat.apply_symm_apply a
      have hg_iff : flatG a = eFlat v ↔ simonG E X (eFlat.symm a) = v := by
        conv_lhs => rw [← ha_eq]
        rw [heFlat_G, eFlat.apply_eq_iff_eq]
      have hdot_eq : a ⬝ᵥ eFlat u = eFlat.symm a ⬝ᵥ u := by
        conv_lhs => rw [← ha_eq]
        exact heFlat_dot _ _
      simp only [hg_iff, hdot_eq]
    have hprob_simon :
        F.languageAcceptProb B x =
          measureProb (run (simonAlg (m ℓ) E i₀) (simonInit i₀) X (m ℓ * ℓ))
            (simonAccept (m ℓ) ℓ) := by
      rw [hprob_eq]
      simp only [decide_eq_true hℓ_pos, hall_id, Bool.true_and]
      set ψS := run (simonAlg (m ℓ) E i₀) (simonInit i₀) X (m ℓ * ℓ)
      have hmem_sum :
          (∑ y ∈ simonAccept (m ℓ) ℓ, ‖ψS.ofLp y‖ ^ 2) =
            ∑ p : Fin N × Bool × SimonWork (m ℓ) ℓ,
              if p ∈ simonAccept (m ℓ) ℓ then ‖ψS.ofLp p‖ ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl
      have hS_split :
          (∑ p : Fin N × Bool × SimonWork (m ℓ) ℓ,
            if p ∈ simonAccept (m ℓ) ℓ then ‖ψS.ofLp p‖ ^ 2 else 0) =
          ∑ uv : (Fin (m ℓ) × Fin ℓ → Bool) × (Fin (m ℓ) × Fin ℓ → Bool),
            if (i₀, false, ⟨uv.1, uv.2⟩) ∈ simonAccept (m ℓ) ℓ then
              ‖ψS.ofLp (i₀, false, ⟨uv.1, uv.2⟩)‖ ^ 2
            else 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_eq_single i₀ fun i hi =>
            Finset.sum_eq_zero fun ⟨b, w⟩ _ => by
              simp [ψS, run_simonAlg_apply, hi],
          Fintype.sum_prod_type, Fintype.sum_eq_single false fun b hb =>
            Finset.sum_eq_zero fun w _ => by
              simp [ψS, run_simonAlg_apply, hb]]
        let eW : SimonWork (m ℓ) ℓ ≃
            (Fin (m ℓ) × Fin ℓ → Bool) × (Fin (m ℓ) × Fin ℓ → Bool) :=
          ⟨fun w => (w.xs, w.ys), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        exact Fintype.sum_equiv eW _ _ fun ⟨_, _⟩ => rfl
      rw [measureProb, hmem_sum, hS_split]
      refine Fintype.sum_equiv (Equiv.prodCongr eFlat.symm eFlat.symm) _ _ fun ⟨z, y⟩ => ?_
      obtain ⟨u, rfl⟩ := eFlat.surjective z
      obtain ⟨v, rfl⟩ := eFlat.surjective y
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply]
      have hkern_iff : GF2Rank.hasKernel (m ℓ) ℓ (List.ofFn (eFlat u)) = true ↔
          (i₀, false, (⟨u, v⟩ : SimonWork (m ℓ) ℓ)) ∈ simonAccept (m ℓ) ℓ := by
        rw [mem_simonAccept]
        exact GF2Rank.hasKernel_ofFn_iff u
      by_cases hk : (i₀, false, (⟨u, v⟩ : SimonWork (m ℓ) ℓ)) ∈ simonAccept (m ℓ) ℓ
      · rw [ite_eq_left (hkern_iff.mpr hk), ite_eq_left hk, hamp_eq]
      · rw [ite_eq_right (mt hkern_iff.mp hk), ite_eq_right hk]
    have hspec := (simonAlg_spec E i₀).2 X s hX_prom
    rw [← hprob_simon] at hspec
    rw [hmem_iff]
    by_cases hs0 : s = 0
    · simp only [hs0, ne_eq, not_true_eq_false, IsEmpty.forall_iff, not_false_eq_true,
        forall_true_left, true_and]
      simp only [hs0, ne_eq, not_true_eq_false, decide_false, BitString.bitVal_false, sub_zero,
        abs_of_nonneg (F.languageAcceptProb_nonneg B x)] at hspec
      linarith
    · simp only [hs0, ne_eq, not_false_eq_true, forall_true_left, not_true_eq_false,
        IsEmpty.forall_iff, and_true]
      simp only [hs0, ne_eq, not_false_eq_true, decide_true, BitString.bitVal_true] at hspec
      linarith [abs_lt.mp hspec]
  · have hnot_mem : x ∉ simonLanguage B := fun ⟨h1, h2, _⟩ => hvalid ⟨h1, h2⟩
    have hcond_false : (decide (1 ≤ ℓ) && x.all id) = false := by
      by_cases h1 : 1 ≤ ℓ
      · have hnot_all : x.all id = false :=
          Bool.eq_false_iff.mpr fun ha => hvalid ⟨List.all_eq_true.mp ha, h1⟩
        simp [h1, hnot_all]
      · simp [h1]
    have hprob_zero : F.languageAcceptProb B x = 0 := by
      rw [hprob_eq, hcond_false]
      simp
    exact ⟨fun hm => absurd hm hnot_mem, fun _ => by linarith⟩

end Cslib.Complexity
