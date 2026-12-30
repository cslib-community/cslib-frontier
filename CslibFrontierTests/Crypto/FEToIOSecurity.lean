/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Main
import Mathlib.Tactic.NormNum

/-!
# External interface and non-vacuity tests for `FEToIO` security

Verifies that the public `FEToIO` security API (`Cslib.Crypto.Obfuscation.FEToIO.Main`,
`FEToIO.Hybrid`) is usable strictly through public imports (zero `import all`) and establishes
concrete non-vacuity and negative witnesses showing that the `CompactPKFE.IsSubExpIND`,
`IndistinguishabilityObfuscator.IsSubExpIO`, and `BoolCircuit.FuncEquiv` predicates are
non-vacuous:

1. **Downstream headline interface usability**: composes `feToIO_isSubExpIO`,
   `feToIO_isNonuniformIO`, `feToIO_isUniformIO`, and `exists_subExpIO_of_sublinearTimePKFE`
   (plus their nonuniform and uniform corollaries) generically in `(E, G)`.
2. **Concrete non-trivial same-shape functionally equivalent circuit pair**: exhibits distinct
   1-input, 1-gate circuits (`x ∧ x` vs `x ∨ x`) satisfying `SameShape` and `FuncEquiv` with
   distinct `encCircuit 1` encodings.
3. **Negative witness for `CompactPKFE.IsSubExpIND`**: refutes `IsSubExpIND` on a plaintext-
   exposing `CompactPKFE` via a zero-gate coordinate-projection distinguisher of advantage `1`.
4. **Negative witness for `IndistinguishabilityObfuscator.IsSubExpIO`**: refutes `IsSubExpIO` on
   an identity-encoding obfuscator via a zero-gate distinguisher on `(x ∧ x, x ∨ x)` of advantage
   `1`.
5. **Negative witness for `TreeChallenge` without `FuncEquiv`**: constructs a concrete
   `TreeChallenge` for non-equivalent 1-input circuits (`false` vs `true`) that is not
   `FEChallenge.Admissible`.
-/

public section

namespace CslibFrontierTests.Crypto.FEToIOSecurity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation
open Cslib.Crypto.Obfuscation.FE Cslib.Crypto.Obfuscation.FEToIO Cslib.Probability Filter
open scoped NNReal

/-! ### 1. Downstream headline API usability -/

/-- Generic downstream consumer check: all three `iO` security tiers (`IsSubExpIO`,
`IsNonuniformIO`, `IsUniformIO`) and their existential headlines compose cleanly from public
imports alone. -/
theorem headline_api_usable {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsSubExpIO ∧
      (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsNonuniformIO ∧
      (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsUniformIO ∧
      (∃ O : IndistinguishabilityObfuscator, O.IsSubExpIO) ∧
      (∃ O : IndistinguishabilityObfuscator, O.IsNonuniformIO) ∧
      (∃ O : IndistinguishabilityObfuscator, O.IsUniformIO) :=
  ⟨feToIO_isSubExpIO hPPT hEnc hCorr hIND hG,
   feToIO_isNonuniformIO hPPT hEnc hCorr hIND hG,
   feToIO_isUniformIO hPPT hEnc hCorr hIND hG,
   exists_subExpIO_of_sublinearTimePKFE hPPT hEnc hCorr hIND hG,
   exists_nonuniformIO_of_sublinearTimePKFE hPPT hEnc hCorr hIND hG,
   exists_uniformIO_of_sublinearTimePKFE hPPT hEnc hCorr hIND hG⟩

/-! ### 2. Distinct same-shape functionally equivalent circuit pair -/

private def andSelfCircuit : BoolCircuit :=
  ⟨1, Circuit.oneGate .and (fun _ => 0)⟩

private def orSelfCircuit : BoolCircuit :=
  ⟨1, Circuit.oneGate .or (fun _ => 0)⟩

private theorem andSelf_sameShape_orSelf : andSelfCircuit.SameShape orSelfCircuit :=
  ⟨rfl, by simp [andSelfCircuit, orSelfCircuit]⟩

private theorem andSelf_funcEquiv_orSelf : andSelfCircuit.FuncEquiv orSelfCircuit := by
  refine ⟨rfl, fun x => ?_⟩
  dsimp only [andSelfCircuit, orSelfCircuit] at x ⊢
  simp only [Circuit.eval_oneGate, interpretation, Bool.and_self, Bool.or_self]
  rfl

private theorem encCircuit_andSelf_ne_orSelf :
    encCircuit 1 andSelfCircuit ≠ encCircuit 1 orSelfCircuit := by
  intro h
  have heq := (encCircuit 1).injective h
  have hgate := congrArg (fun c : BoolCircuit => c.2.code.1) heq
  simp [andSelfCircuit, orSelfCircuit, Circuit.oneGate, Circuit.code, Program.code,
    Line.code] at hgate

private theorem not_circuitIndistinguishableAt_of_pure_ne {w : ℕ} {a b : List Bool}
    (hne : a ≠ b) (hε : ((2 : ℝ≥0) ^ 1)⁻¹ < 1) :
    ¬ CircuitIndistinguishableAt w (2 ^ 1) (((2 : ℝ≥0) ^ 1)⁻¹) (PMF.pure a) (PMF.pure b) := by
  rintro ⟨ha, hb, hsec⟩
  have hfa := ha a (by simp)
  have hfb := hb b (by simp)
  have hneq : toFixedBitString w a ≠ toFixedBitString w b :=
    fun heq => hne (toFixedBitString_injective_on hfa hfb heq)
  have hex : ∃ j : Fin (2 * w + 1), toFixedBitString w a j ≠ toFixedBitString w b j := by
    by_contra hall
    push Not at hall
    exact hneq (funext hall)
  obtain ⟨j, hj⟩ := hex
  let D : Circuit signature (2 * w + 1) 1 := Circuit.wiring signature (fun _ => j)
  have hadv := hsec D (by simp [D])
  have h1 : circuitDistinguishingAdvantage D (PMF.pure a) (PMF.pure b) = 1 := by
    rw [← NNReal.coe_inj, coe_circuitDistinguishingAdvantage]
    simp only [PMF.pure_map, D, Circuit.eval_wiring, NNReal.coe_one]
    cases ha_j : toFixedBitString w a j <;> cases hb_j : toFixedBitString w b j
    · exact (hj (ha_j.trans hb_j.symm)).elim
    · simp [ha_j, hb_j, PMF.pure_apply]
    · simp [ha_j, hb_j, PMF.pure_apply]
    · exact (hj (ha_j.trans hb_j.symm)).elim
  rw [h1] at hadv
  exact hε.not_ge hadv

/-! ### 3. Negative witness for `CompactPKFE.IsSubExpIND` -/

/-- Plaintext-leaking `CompactPKFE` witness whose ciphertext is the raw message. -/
def leakPKFE : CompactPKFE where
  setup _ _ _ := pure ⟨[], []⟩
  keyGen _ _ _ := pure []
  enc _ _ msg := pure msg
  dec _ _ _ := []

/-- **Non-vacuity of `CompactPKFE.IsSubExpIND`**: a plaintext-leaking `CompactPKFE` fails
`IsSubExpIND` against a zero-gate coordinate-projection circuit distinguisher. -/
theorem not_leakPKFE_isSubExpIND : ¬ leakPKFE.IsSubExpIND := by
  rintro ⟨d, hd, hsec⟩
  let C : MultiBoolCircuit := ⟨1, 0, Circuit.wiring signature Fin.elim0⟩
  let ch : FEChallenge := ⟨C, [false], [true]⟩
  have hAdm : ∀ _ : ℕ, ch.Admissible 0 := fun _ => ⟨by simp [ch, C], rfl, rfl, rfl⟩
  obtain ⟨w, -, -, -, -, hEv⟩ := hsec (fun _ => 0) (fun _ => ch)
    (by exact PolynomiallyBounded.const _) hAdm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  let κ := max N 1
  have h1 : 1 ^ d ≤ κ := by
    rw [one_pow]
    exact le_max_right N 1
  have hInd := hN κ (le_max_left N 1) 1 h1
  dsimp only [ch] at hInd
  have hDist (msg : List Bool) :
      leakPKFE.viewDist κ 0 C msg = PMF.pure (encPKFEView ⟨[], [], msg⟩) := by
    simp [CompactPKFE.viewDist, leakPKFE]
  rw [hDist [false], hDist [true]] at hInd
  have hne : encPKFEView ⟨[], [], [false]⟩ ≠ encPKFEView ⟨[], [], [true]⟩ := by
    intro h
    have := congrArg (fun v => (decPKFEView v).ct) h
    rw [decPKFEView_encPKFEView, decPKFEView_encPKFEView] at this
    exact Bool.false_ne_true (List.cons.inj this).1
  exact not_circuitIndistinguishableAt_of_pure_ne hne (by norm_num) hInd

/-! ### 4. Negative witness for `IndistinguishabilityObfuscator.IsSubExpIO` -/

/-- Trivial obfuscator witness that outputs the raw circuit encoding directly. -/
def leakObf : IndistinguishabilityObfuscator where
  obf _ C := pure (encCircuit 1 C)
  eval _ _ := false

/-- **Non-vacuity of `IndistinguishabilityObfuscator.IsSubExpIO`**: an obfuscator outputting raw
circuit encodings fails `IsSubExpIO` on `(andSelfCircuit, orSelfCircuit)` against a zero-gate
distinguisher. -/
theorem not_leakObf_isSubExpIO : ¬ leakObf.IsSubExpIO := by
  rintro ⟨-, -, d, -, hsec⟩
  obtain ⟨w, -, -, -, -, hEv⟩ := hsec (fun _ => andSelfCircuit) (fun _ => orSelfCircuit)
    (PolynomiallyBounded.const _) (fun _ => andSelf_sameShape_orSelf)
    (fun _ => andSelf_funcEquiv_orSelf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  let κ := max N 1
  have hInd := hN κ (le_max_left N 1) 1 (by
    rw [one_pow]
    exact le_max_right N 1)
  simp only [leakObf, ProbComp.eval_pure] at hInd
  exact not_circuitIndistinguishableAt_of_pure_ne encCircuit_andSelf_ne_orSelf (by norm_num) hInd

/-! ### 5. Negative witness for `TreeChallenge` without `FuncEquiv` -/

/-- **Boundary witness for `TreeChallenge`**: dropping `FuncEquiv` yields a concrete leaf
`TreeChallenge` (comparing constant `false` against constant `true`) that is not
`FEChallenge.Admissible`. -/
theorem not_admissible_treeChallenge_nonEquiv {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (κ₂ S : ℕ) :
    let C₀ : BoolCircuit := ⟨1, Circuit.oneGate (.const false) Fin.elim0⟩
    let C₁ : BoolCircuit := ⟨1, Circuit.oneGate (.const true) Fin.elim0⟩
    ∃ ch : FEChallenge, TreeChallenge hEnc G κ₂ C₀ C₁ ch ∧ ¬ ch.Admissible S := by
  intro C₀ C₁
  let pt₀ : NodePlaintext κ₂ 1 1 := normalPlaintext (fun _ => false)
    (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 C₀)) (fun _ => false)
  let pt₁ : NodePlaintext κ₂ 1 1 := normalPlaintext (fun _ => false)
    (toFixedBitString (encCircuitBound 1 1) (encCircuit 1 C₁)) (fun _ => false)
  refine ⟨⟨leafMultiCircuit 1 1 κ₂, encodeNodePlaintext pt₀, encodeNodePlaintext pt₁⟩,
    Or.inl ⟨fun _ => false, fun _ => false, rfl⟩, fun hAdm => ?_⟩
  have hev := congrArg (fun l => l.getD 0 false) hAdm.eval_eq
  simp only [MultiBoolCircuit.evalList, leafMultiCircuit, ofList_encodeNodePlaintext,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 2 by omega, ↓reduceDIte,
    Option.getD_some] at hev
  rw [eval_leafCircuit (by simp [C₀]) C₀.2 (by decide) pt₀ rfl ⟨0, by omega⟩,
    eval_leafCircuit (by simp [C₁]) C₁.2 (by decide) pt₁ rfl ⟨0, by omega⟩] at hev
  simp [C₀, C₁, interpretation] at hev

end CslibFrontierTests.Crypto.FEToIOSecurity
