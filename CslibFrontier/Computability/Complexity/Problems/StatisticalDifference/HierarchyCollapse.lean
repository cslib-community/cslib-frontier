/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Collapse
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum

/-!
# Statistical Difference reductions, `PromiseAM`, and polynomial-hierarchy collapses

**Definition scope:** `PromiseReducibleToSD` and `ReducibleToSD`
(`Cslib.Complexity.PromiseReducibleToSD`, `Cslib.Complexity.ReducibleToSD`) are the polynomial-time
downward closure of `StatisticalDifference (2 / 3) (1 / 3)` — not the interactive statistical
zero-knowledge classes `PromiseSZK` and `SZK` defined via interactive proof systems and PPT
simulators. The interactive `SZK` definition and the completeness equivalence of
[Sahai and Vadhan][SahaiVadhan2003] remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205). All inclusions and
collapses below are intermediate steps proved for `PromiseReducibleToSD` and `ReducibleToSD`.

We establish `PromiseBPP ⊆ PromiseReducibleToSD ⊆ PromiseAM`,
`BPP ⊆ ReducibleToSD ⊆ AM ⊆ Π₂ ∩ PSPACE`, and the polynomial-hierarchy collapse
`coNP ⊆ ReducibleToSD → PH = Σ₂ = AM`, as steps toward the classical `SZK` inclusions and
collapses of [Fortnow][Fortnow1989SZK], [Aiello and Håstad][AielloHastad1991], and
[Sahai and Vadhan][SahaiVadhan2003].

* **`PromiseBPP ⊆ PromiseReducibleToSD` and `BPP ⊆ ReducibleToSD`**
  (`Cslib.Complexity.PromiseBPP_subset_PromiseReducibleToSD`,
  `Cslib.Complexity.BPP_subset_ReducibleToSD`): given a polynomial-time bounded-error verifier `V`,
  we compile `fun x => [V x]` into a uniform 1-output De Morgan circuit family via
  `CircuitValue.exists_uniformCircuitFamily` and compare against a constant-`false` 1-bit circuit.
  The statistical distance equals the acceptance probability of `V`.
* **`PromiseReducibleToSD ⊆ PromiseAM` and `StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM`**
  (`Cslib.Complexity.PromiseReducibleToSD_subset_PromiseAM`,
  `Cslib.Complexity.statisticalDifference_mem_PromiseAM`): restricting any
  `X ∈ PromiseReducibleToSD enc` to its promise subtype yields a total language in `ReducibleToSD`,
  hence in `AM` by `reducibleToSD_subset_AM`
  (`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin`,
  [SahaiVadhan2003], [GoldwasserSipser1986]); extending the resulting polynomial-time verifier
  off-promise via `ComputableInPolyTime.exists_bool_extension` places `X` in `PromiseAM`
  (`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin`).
* **Hierarchy inclusions and collapses**: composing `reducibleToSD_subset_AM` with Babai–Moran
  (`AM ⊆ Π₂`, [BabaiMoran1988]) and Boppana–Håstad–Zachos ([BoppanaHastadZachos1987]) gives
  `ReducibleToSD ⊆ Π₂`, `ReducibleToSD ⊆ PSPACE`, and `coNP ⊆ ReducibleToSD → PH = Σ₂ = AM`
  (steps toward [Fortnow1989SZK], [AielloHastad1991]).

## Main results

* `Cslib.Complexity.PromiseBPP_subset_PromiseReducibleToSD`,
  `Cslib.Complexity.BPP_subset_ReducibleToSD`:
  `PromiseBPP ⊆ PromiseReducibleToSD` and `BPP ⊆ ReducibleToSD`.
* `Cslib.Complexity.PromiseReducibleToSD_subset_PromiseAM`,
  `Cslib.Complexity.statisticalDifference_mem_PromiseAM`: `PromiseReducibleToSD ⊆ PromiseAM` and
  `StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM`.
* `Cslib.Complexity.reducibleToSD_subset_PiP_two`, `Cslib.Complexity.reducibleToSD_subset_PSPACE`:
  `ReducibleToSD ⊆ Π₂` and `ReducibleToSD ⊆ PSPACE`.
* `Cslib.Complexity.PH_eq_SigmaP_two_of_coNP_subset_reducibleToSD`,
  `Cslib.Complexity.SigmaP_two_eq_AM_of_coNP_subset_reducibleToSD`: `coNP ⊆ ReducibleToSD`
  collapses `PH` to `Σ₂ = AM`.

## References

* [L. Fortnow, *The complexity of perfect zero-knowledge*][Fortnow1989SZK]
* [W. Aiello, J. Håstad, *Statistical zero-knowledge languages can be recognized in two
  rounds*][AielloHastad1991]
* [A. Sahai, S. Vadhan, *A complete problem for statistical zero knowledge*][SahaiVadhan2003]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [R. B. Boppana, J. Håstad, S. Zachos, *Does co-NP have short interactive
  proofs?*][BoppanaHastadZachos1987]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM Circuits Circuits.Boolean Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### `PromiseBPP ⊆ PromiseReducibleToSD` and `BPP ⊆ ReducibleToSD` -/

section BPPToSZK

/-- The 1-output De Morgan circuit on `n` inputs that always outputs `false`. -/
private def constFalseCircuit (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (Op.const false) Fin.elim0

private theorem eval_constFalseCircuit (n : ℕ) (x : BitString n) :
    (constFalseCircuit n).eval interpretation x = fun _ => false := by
  funext j
  rfl

private theorem outputDist_constFalseCircuit (n : ℕ) :
    (constFalseCircuit n).outputDist interpretation = PMF.pure (fun _ => false) := by
  rw [Circuit.outputDist, show (constFalseCircuit n).eval interpretation =
    Function.const _ (fun _ => false) from funext (eval_constFalseCircuit n), PMF.map_const]

/-- Statistical distance between a 1-bit circuit `C` and the constant-`false` circuit equals the
fraction of inputs on which `C` outputs `true`. -/
private theorem dist_outputDist_constFalseCircuit {n : ℕ} (C : Circuit signature n 1) :
    dist (C.outputDist interpretation) ((constFalseCircuit n).outputDist interpretation) =
      (#(univ.filter fun r : BitString n => C.eval interpretation r 0 = true) : ℝ) / 2 ^ n := by
  rw [dist_comm, outputDist_constFalseCircuit, PMF.dist_pure_left, Circuit.outputDist,
    PMF.toReal_uniformOfFintype_map_apply]
  have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
  have hfilt : (univ.filter fun r : BitString n => C.eval interpretation r = fun _ => false) =
      univ.filter fun r : BitString n => C.eval interpretation r 0 = false := by
    refine filter_congr fun r _ => ?_
    exact ⟨fun h => congrFun h 0, fun h => funext fun j => by rw [Fin.eq_zero j, h]⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    (fun r => C.eval interpretation r 0 = true)
  simp only [card_univ, hcard, Bool.not_eq_true] at hsum
  rw [Finset.dens_eq_card_div_card, hcard, hfilt]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  push_cast
  field_simp
  cast_linarith [hsum]

/-- **`PromiseBPP ⊆ PromiseReducibleToSD`** (step toward `PromiseBPP ⊆ PromiseSZK`; interactive
`SZK` remains open under `#3205`): compile a polynomial-time bounded-error verifier into a uniform
1-output De Morgan circuit family via `CircuitValue.exists_uniformCircuitFamily` and pair the
resulting sampler with the constant-`false` 1-bit circuit. -/
theorem PromiseBPP_subset_PromiseReducibleToSD {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseReducibleToSD enc := by
  rintro X ⟨p, V, hV, hX⟩
  have hp_u : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  have hF : ComputableInPolyTime (fun x : α × List Bool => [V x]) (encProd enc encBits) encBits :=
    hV.of_enc_eq fun _ => rfl
  obtain ⟨bppCirc, hleft, hbppEval⟩ := CircuitValue.exists_uniformCircuitFamily
    hp_u (ComputableInPolyTime.const (encOut := encUnary) 1) hF
  let f : α → SDInstance := fun a =>
    ⟨p.eval (enc a).length, 1, bppCirc a, constFalseCircuit (p.eval (enc a).length)⟩
  have hdist (a : α) : (f a).distance =
      (acceptCount V a (p.eval (enc a).length) : ℝ) / 2 ^ p.eval (enc a).length := by
    dsimp only [SDInstance.distance, f]
    rw [dist_outputDist_constFalseCircuit]
    congr 2
    exact congrArg card (filter_congr fun r _ => by rw [hbppEval a r 0]; rfl)
  have hf_poly : ComputableInPolyTime f enc encSDInstance := by
    have hp_b : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp hp_u
    have hright : ComputableInPolyTime
        (fun a => (constFalseCircuit (p.eval (enc a).length)).code) enc encCode :=
      Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := encOp)
        (Op.const false) (args := fun _ => Fin.elim0) hp_b (fun j => j.elim0)
    have hraw := (hp_u.prod (ComputableInPolyTime.const (encOut := encUnary) 1)).prod
      (hleft.prod hright)
    exact hraw.of_enc_eq fun a => encSDInstance_apply (f a)
  refine ⟨f, hf_poly, fun a ha => ?_, fun a ha => ?_⟩
  · rw [mem_yes_statisticalDifference, hdist]
    have hpos : (0 : ℝ) < 2 ^ p.eval (enc a).length := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    cast_linarith [boundedErrorAt_true_iff.1 ((hX a).1 ha)]
  · rw [mem_no_statisticalDifference (by norm_num), hdist]
    have hpos : (0 : ℝ) < 2 ^ p.eval (enc a).length := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    cast_linarith [boundedErrorAt_false_iff.1 ((hX a).2 ha)]

/-- **`BPP ⊆ ReducibleToSD`** (step toward `BPP ⊆ SZK`; interactive `SZK` remains open under
`#3205`), specializing `PromiseBPP_subset_PromiseReducibleToSD` to total languages. -/
theorem BPP_subset_ReducibleToSD {α : Type} (enc : α ↪ List Bool) : BPP enc ⊆ ReducibleToSD enc :=
  fun _ hA => PromiseBPP_subset_PromiseReducibleToSD enc hA

end BPPToSZK

/-! ### Off-promise verifier extension via `ComputableInPolyTime.exists_bool_extension` -/

section SubtypeExtension

/-- If the restriction of a promise problem `Q` to its promise subtype lies in `AM`, then
`Q ∈ PromiseAM`. -/
private theorem mem_PromiseAM_of_subtype_mem_AM {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α}
    (h : {b : {a : α // a ∈ Q.yes ∨ a ∈ Q.no} | b.val ∈ Q.yes} ∈
      AM ((Function.Embedding.subtype _).trans enc)) :
    Q ∈ PromiseAM enc := by
  obtain ⟨p, q, Vβ, hVβ, hAM⟩ := h
  obtain ⟨g, hg, hagree⟩ := hVβ.exists_bool_extension
  let V : α × List Bool → Bool := fun x => g (encProd enc encBits x)
  have hV : ComputableInPolyTime V (encProd enc encBits) encBool :=
    hg.comp (.of_eq fun _ => rfl)
  rw [isArthurMerlinVerifier_iff_decidesWithBoundedError] at hAM
  have htransfer {a : α} (b : {a : α // a ∈ Q.yes ∨ a ∈ Q.no}) (hb : b.val = a) (ans : Bool)
      (hbound : 2 * 2 ^ p.eval (enc a).length ≤
        3 * #{r : Fin (p.eval (enc a).length) → Bool |
          decide (∃ y : Fin (q.eval (enc a).length) → Bool,
            Vβ (b, List.ofFn r ++ List.ofFn y) = true) = ans}) :
      BoundedErrorAt enc p (arthurMerlinSlice enc q V) a ans := by
    subst hb
    dsimp only [BoundedErrorAt, arthurMerlinSlice]
    refine hbound.trans_eq (congrArg (3 * ·) (congrArg card (filter_congr fun r _ => ?_)))
    simp only [V, show ∀ w, g (encProd enc encBits (b.val, w)) = Vβ (b, w) from fun w =>
      hagree (b, w)]
  refine ⟨p, q, V, hV, fun a =>
    ⟨fun ha => htransfer ⟨a, .inl ha⟩ rfl true ((hAM ⟨a, .inl ha⟩).1 ha),
      fun ha => htransfer ⟨a, .inr ha⟩ rfl false ((hAM ⟨a, .inr ha⟩).2
        fun hmem => Set.disjoint_left.1 Q.disjoint hmem ha)⟩⟩

end SubtypeExtension

/-! ### `PromiseReducibleToSD ⊆ PromiseAM`, `ReducibleToSD ⊆ Π₂ ∩ PSPACE`, and PH collapses -/

/-- **`PromiseReducibleToSD ⊆ PromiseAM`** (step toward `PromiseSZK ⊆ PromiseAM`; interactive
`SZK` remains open under `#3205`): restricting any `X ∈ PromiseReducibleToSD enc` to its promise
subtype yields a total language in `ReducibleToSD`, hence in `AM` by `reducibleToSD_subset_AM`
(`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin`,
[SahaiVadhan2003], [GoldwasserSipser1986]); off-promise extension via
`mem_PromiseAM_of_subtype_mem_AM` places `X` in `PromiseAM`. -/
theorem PromiseReducibleToSD_subset_PromiseAM {α : Type} (enc : α ↪ List Bool) :
    PromiseReducibleToSD enc ⊆ PromiseAM enc := by
  rintro X ⟨f, hf, hyes, hno⟩
  refine mem_PromiseAM_of_subtype_mem_AM (reducibleToSD_subset_AM ?_)
  refine ⟨fun b => f b.val, hf.comp (.of_eq fun _ => rfl), fun b hb => hyes hb, fun b hb => ?_⟩
  exact hno (b.property.resolve_left hb)

/-- `StatisticalDifference (2 / 3) (1 / 3)` lies in `PromiseAM`. -/
theorem statisticalDifference_mem_PromiseAM :
    StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM encSDInstance :=
  PromiseReducibleToSD_subset_PromiseAM encSDInstance
    (PromiseProblem.PolyTimeReducible.refl encSDInstance _)

/-- **`ReducibleToSD ⊆ Π₂`** (step toward `SZK ⊆ Π₂`; interactive `SZK` remains open under
`#3205`), composing `reducibleToSD_subset_AM` with `AM ⊆ Π₂`. -/
theorem reducibleToSD_subset_PiP_two {α : Type} (enc : α ↪ List Bool) :
    ReducibleToSD enc ⊆ PiP 2 enc :=
  reducibleToSD_subset_AM.trans AM_subset_PiP_two

/-- **`ReducibleToSD ⊆ PSPACE`** (step toward `SZK ⊆ PSPACE`; interactive `SZK` remains open under
`#3205`), composing `ReducibleToSD ⊆ Π₂ ⊆ PH ⊆ PSPACE`. -/
theorem reducibleToSD_subset_PSPACE {α : Type} (enc : α ↪ List Bool) :
    ReducibleToSD enc ⊆ PSPACE enc :=
  (reducibleToSD_subset_PiP_two enc).trans ((PiP_subset_PH 2).trans PH_subset_PSPACE)

/-- **Polynomial-hierarchy collapse under `coNP ⊆ ReducibleToSD`** (step toward Fortnow /
Aiello–Håstad for interactive `SZK`, which remains open under `#3205`): if `coNP ⊆ ReducibleToSD`
for every encoding of instances, then `PH = Σ₂` (via `reducibleToSD_subset_AM` and
Boppana–Håstad–Zachos `PH_eq_SigmaP_two_of_coNP_subset_AM`). -/
theorem PH_eq_SigmaP_two_of_coNP_subset_reducibleToSD
    (h : ∀ {α : Type} (enc : α ↪ List Bool), coNP enc ⊆ ReducibleToSD enc) :
    ∀ {α : Type} (enc : α ↪ List Bool), PH enc = SigmaP 2 enc :=
  fun _ => PH_eq_SigmaP_two_of_coNP_subset_AM fun encB => (h encB).trans reducibleToSD_subset_AM

/-- If `coNP ⊆ ReducibleToSD` for every encoding of instances (step toward interactive `SZK`,
which remains open under `#3205`), then `Σ₂ = AM`. -/
theorem SigmaP_two_eq_AM_of_coNP_subset_reducibleToSD
    (h : ∀ {α : Type} (enc : α ↪ List Bool), coNP enc ⊆ ReducibleToSD enc) :
    ∀ {α : Type} (enc : α ↪ List Bool), SigmaP 2 enc = AM enc :=
  fun _ => SigmaP_two_eq_AM_of_coNP_subset_AM fun encB => (h encB).trans reducibleToSD_subset_AM

end Cslib.Complexity
