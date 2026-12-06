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

import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List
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

* **`PromiseAM`** (`Cslib.Complexity.PromiseAM`): promise-problem Arthur–Merlin games matching
  `IsArthurMerlinVerifier` through `PromiseProblem.SolvesWithBoundedError` on `arthurMerlinSlice`,
  agreeing with `AM` on total languages (`Cslib.Complexity.ofSet_mem_PromiseAM`) and closed under
  promise reductions (`Cslib.Complexity.mem_PromiseAM_of_polyTimeReducible`).
* **`PromiseBPP ⊆ PromiseReducibleToSD` and `BPP ⊆ ReducibleToSD`**
  (`Cslib.Complexity.PromiseBPP_subset_PromiseReducibleToSD`,
  `Cslib.Complexity.BPP_subset_ReducibleToSD`): given a polynomial-time bounded-error verifier `V`,
  we compile `V` into uniform De Morgan circuits (`CircuitValue.exists_uniformCircuits`), hardwire
  the framed instance prefix via `Boolean.prefixCircuit` / `Boolean.prefixCode`, and compare
  against a constant-`false` 1-bit circuit. The statistical distance equals the acceptance
  probability of `V`.
* **`PromiseReducibleToSD ⊆ PromiseAM` and `StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM`**
  (`Cslib.Complexity.PromiseReducibleToSD_subset_PromiseAM`,
  `Cslib.Complexity.statisticalDifference_mem_PromiseAM`): restricting any
  `X ∈ PromiseReducibleToSD enc` to its promise subtype yields a total language in `ReducibleToSD`,
  hence in `AM` by `reducibleToSD_subset_AM`
  (`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin`,
  [SahaiVadhan2003], [GoldwasserSipser1986]); extending the resulting polynomial-time verifier
  off-promise via `CircuitValue.exists_uniformCircuits` places `X` in `PromiseAM`.
* **Hierarchy inclusions and collapses**: composing `reducibleToSD_subset_AM` with Babai–Moran
  (`AM ⊆ Π₂`, [BabaiMoran1988]) and Boppana–Håstad–Zachos ([BoppanaHastadZachos1987]) gives
  `ReducibleToSD ⊆ Π₂`, `ReducibleToSD ⊆ PSPACE`, and `coNP ⊆ ReducibleToSD → PH = Σ₂ = AM`
  (steps toward [Fortnow1989SZK], [AielloHastad1991]).

## Main definitions

* `Cslib.Complexity.PromiseAM`: the promise-problem version of `AM`.

## Main results

* `Cslib.Complexity.mem_PromiseAM_of_polyTimeReducible`: `PromiseAM` is closed under
  polynomial-time promise reductions.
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

/-! ### `PromiseAM` and closure under promise reductions -/

/-- Promise-problem version of `AM`, matching `IsArthurMerlinVerifier` via
`PromiseProblem.SolvesWithBoundedError` on `arthurMerlinSlice`. -/
@[expose] def PromiseAM {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
    PromiseProblem.SolvesWithBoundedError enc p (arthurMerlinSlice enc q V) X}

/-- A decision problem, as a total promise problem, lies in `PromiseAM` iff it lies in `AM`. -/
@[simp]
theorem ofSet_mem_PromiseAM {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseAM enc ↔ A ∈ AM enc := by
  simp only [PromiseAM, AM, Set.mem_ofPred_eq, isArthurMerlinVerifier_iff_decidesWithBoundedError,
    DecidesWithBoundedError]

/-- `PromiseAM` is closed under polynomial-time many-one promise reductions. -/
theorem mem_PromiseAM_of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {X : PromiseProblem α} {Y : PromiseProblem β}
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) (hY : Y ∈ PromiseAM encB) :
    X ∈ PromiseAM encA := by
  obtain ⟨f, hf, hyes, hno⟩ := hXY
  obtain ⟨p, q, V, hV, hVY⟩ := hY
  obtain ⟨P, T₁, hT₁, hPe, hT₁e⟩ := exists_truncated_verifier hf p (.snd encB encBits)
  obtain ⟨Q, T₂, hT₂, hQe, hT₂e⟩ := exists_truncated_verifier hf q (.snd encB encBits)
  have hPu : ComputableInPolyTime (fun a => P.eval (encA a).length) encA encUnary :=
    (ComputableInPolyTime.unary_eval P).comp (ComputableInPolyTime.encoding_length encA)
  let V' : α × List Bool → Bool := fun x =>
    V (f x.1, T₁ x ++ T₂ (x.1, x.2.drop (P.eval (encA x.1).length)))
  have hV' : ComputableInPolyTime V' (encProd encA encBits) encBool :=
    hV.comp ((hf.comp (.fst encA encBits)).prod (.bitsAppend hT₁
      (hT₂.comp ((ComputableInPolyTime.fst encA encBits).prod
        (.bitsDropWithInput (.snd encA encBits) (hPu.comp (.fst encA encBits)))))))
  have hsplit (a : α) (u : Fin (P.eval (encA a).length) → Bool)
      (v : Fin (Q.eval (encA a).length) → Bool) :
      V' (a, List.ofFn u ++ List.ofFn v) =
        V (f a, (List.ofFn u).take (p.eval (encB (f a)).length) ++
          (List.ofFn v).take (q.eval (encB (f a)).length)) := by
    simp only [V', hT₁e, hT₂e]
    have hlen : p.eval (encB (f a)).length ≤ (List.ofFn u).length := by
      simp only [List.length_ofFn]
      exact hPe a
    rw [List.take_append_of_le_length hlen, List.drop_left' List.length_ofFn]
  refine ⟨P, Q, V', hV', fun a => ?_⟩
  have hslice_true (r : Fin (P.eval (encA a).length) → Bool) :
      arthurMerlinSlice encA Q V' (a, List.ofFn r) = true ↔
        arthurMerlinSlice encB q V
          (f a, (List.ofFn r).take (p.eval (encB (f a)).length)) = true := by
    simp only [arthurMerlinSlice, decide_eq_true_eq, hsplit]
    exact BitString.exists_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = true)
  have hslice_false (r : Fin (P.eval (encA a).length) → Bool) :
      arthurMerlinSlice encA Q V' (a, List.ofFn r) = false ↔
        arthurMerlinSlice encB q V (f a, (List.ofFn r).take (p.eval (encB (f a)).length)) =
          false := by
    simp only [arthurMerlinSlice, decide_eq_false_iff_not, not_exists, Bool.not_eq_true, hsplit]
    exact BitString.forall_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = false)
  constructor
  · intro ha
    dsimp only [BoundedErrorAt]
    simp only [hslice_true]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => arthurMerlinSlice encB q V (f a, w) = true) ((hVY (f a)).1 (hyes ha))
  · intro ha
    dsimp only [BoundedErrorAt]
    simp only [hslice_false]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => arthurMerlinSlice encB q V (f a, w) = false) ((hVY (f a)).2 (hno ha))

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

/-- Evaluating a circuit family at two equal arities on matching inputs yields the same output. -/
private theorem eval_circuits_cast {n m : ℕ} (h : n = m)
    (circuits : (k : ℕ) → Circuit signature k 1) (x : Fin n → Bool) (y : Fin m → Bool)
    (hxy : ∀ i : Fin n, x i = y ⟨i.val, h ▸ i.isLt⟩) :
    (circuits n).eval interpretation x 0 = (circuits m).eval interpretation y 0 := by
  subst h
  congr 1
  funext i
  exact hxy i

/-- Evaluating a circuit family at two equal bit lists yields the same output. -/
private theorem eval_circuits_list_eq {w w' : List Bool} (hw : w = w')
    (circuits : (k : ℕ) → Circuit signature k 1) :
    (circuits w.length).eval interpretation (fun i => w[i]) 0 =
      (circuits w'.length).eval interpretation (fun i => w'[i]) 0 := by
  subst hw
  rfl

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
`SZK` remains open under `#3205`): compile a polynomial-time bounded-error verifier into uniform De
Morgan circuits, hardwire the framed instance prefix, and pair the resulting sampler with the
constant-`false` 1-bit circuit. -/
theorem PromiseBPP_subset_PromiseReducibleToSD {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseReducibleToSD enc := by
  rintro X ⟨p, V, hV, hX⟩
  obtain ⟨circuits, hcirc, heval⟩ := CircuitValue.exists_uniformCircuits hV
  let bppCirc (a : α) : Circuit signature (p.eval (enc a).length) 1 :=
    Boolean.prefixCircuit (Cslib.Encoding.delimit (enc a))
      (circuits ((Cslib.Encoding.delimit (enc a)).length + p.eval (enc a).length))
  let f : α → SDInstance := fun a =>
    ⟨p.eval (enc a).length, 1, bppCirc a, constFalseCircuit (p.eval (enc a).length)⟩
  have hbppEval (a : α) (r : BitString (p.eval (enc a).length)) :
      (bppCirc a).eval interpretation r 0 = V (a, List.ofFn r) := by
    dsimp only [bppCirc]
    rw [Boolean.eval_prefixCircuit]
    have heval' :
        (circuits (Cslib.Encoding.delimit (enc a) ++ List.ofFn r).length).eval interpretation
        (fun i => (Cslib.Encoding.delimit (enc a) ++ List.ofFn r)[i]) 0 = V (a, List.ofFn r) := by
      rw [← eval_circuits_list_eq
        (show encProd enc encBits (a, List.ofFn r) =
            Cslib.Encoding.delimit (enc a) ++ List.ofFn r by
          simp only [encProd_apply, encBits_apply]) circuits]
      exact heval (a, List.ofFn r)
    have hlen : (Cslib.Encoding.delimit (enc a)).length + p.eval (enc a).length =
        (Cslib.Encoding.delimit (enc a) ++ List.ofFn r).length := by
      simp only [List.length_append, List.length_ofFn]
    refine (eval_circuits_cast hlen circuits _ _ fun i => ?_).trans heval'
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Fin.val_castAdd]
      exact (List.getElem_append_left j.isLt).symm
    · simp only [Fin.append_right, Fin.val_natAdd]
      change r j =
        (Cslib.Encoding.delimit (enc a) ++ List.ofFn r)[(Cslib.Encoding.delimit (enc a)).length +
          j.val]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_ofFn]
  have hdist (a : α) : (f a).distance =
      (acceptCount V a (p.eval (enc a).length) : ℝ) / 2 ^ p.eval (enc a).length := by
    dsimp only [SDInstance.distance, f]
    rw [dist_outputDist_constFalseCircuit]
    congr 2
    exact congrArg card (filter_congr fun r _ => by rw [hbppEval])
  have hf_poly : ComputableInPolyTime f enc encSDInstance := by
    have hp_u : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
    have hp_b : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp hp_u
    have hframe : ComputableInPolyTime (fun a => Cslib.Encoding.delimit (enc a)) enc encBits :=
      ComputableInPolyTime.delimit.comp (.of_eq fun _ => rfl)
    have hflen :
        ComputableInPolyTime (fun a => (Cslib.Encoding.delimit (enc a)).length) enc encUnary :=
      ComputableInPolyTime.length_bits.comp hframe
    have htot : ComputableInPolyTime
        (fun a => (Cslib.Encoding.delimit (enc a)).length + p.eval (enc a).length) enc encUnary :=
      ComputableInPolyTime.unary_add' hflen hp_u
    have hleft : ComputableInPolyTime (fun a => (bppCirc a).code) enc encCode := by
      have hpc := Boolean.computableInPolyTime_prefixCode hframe hp_b (hcirc.comp htot)
      simpa only [bppCirc, Boolean.code_prefixCircuit, Function.comp_apply] using hpc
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

/-! ### Off-promise verifier extension via uniform tableau circuits -/

section SubtypeExtension

/-- Extending a polynomial-time Boolean verifier from a subtype `Subtype P` to the ambient type
`α` via `CircuitValue.exists_uniformCircuits`: the extended verifier constructs and evaluates the
uniform tableau circuit of the subtype machine on every encoded pair, agreeing with `V` on
`Subtype P` and running in polynomial time everywhere. -/
private theorem exists_extend_subtype_polyTime {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {V : Subtype P × List Bool → Bool}
    (hV : ComputableInPolyTime V
      (encProd ((Function.Embedding.subtype P).trans enc) encBits) encBool) :
    ∃ V' : α × List Bool → Bool,
      ComputableInPolyTime V' (encProd enc encBits) encBool ∧
      ∀ (b : Subtype P) (w : List Bool), V' (b.val, w) = V (b, w) := by
  obtain ⟨circuits, hcirc, heval⟩ := CircuitValue.exists_uniformCircuits hV
  let V' : α × List Bool → Bool := fun x =>
    (evalCircuitOutputs (circuits (encProd enc encBits x).length).code
      (encProd enc encBits x)).headD false
  have hw : ComputableInPolyTime (fun x : α × List Bool => encProd enc encBits x)
      (encProd enc encBits) encBits :=
    .of_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun x : α × List Bool => (encProd enc encBits x).length)
      (encProd enc encBits) encUnary :=
    ComputableInPolyTime.encoding_length (encProd enc encBits)
  have hout := computableInPolyTime_evalCircuitOutputs (hcirc.comp hlen) hw
  have hV' : ComputableInPolyTime V' (encProd enc encBits) encBool := by
    change ComputableInPolyTime (fun x => (evalCircuitOutputs
      (circuits (encProd enc encBits x).length).code (encProd enc encBits x)).headD false) _ _
    fun_prop
  refine ⟨V', hV', fun b w => ?_⟩
  let u : List Bool := encProd enc encBits (b.val, w)
  have hofFn : List.ofFn (fun i : Fin u.length => u[i]) = u := List.ofFn_getElem
  dsimp only [V']
  change (evalCircuitOutputs (circuits u.length).code u).headD false = V (b, w)
  have hcode : evalCircuitOutputs (circuits u.length).code u =
      List.ofFn ((circuits u.length).eval interpretation (fun i : Fin u.length => u[i])) := by
    simpa only [hofFn] using
      evalCircuitOutputs_code (circuits u.length) (fun i : Fin u.length => u[i])
  rw [hcode]
  have hhead : (List.ofFn ((circuits u.length).eval interpretation
      (fun i : Fin u.length => u[i]))).headD false =
      (circuits u.length).eval interpretation (fun i : Fin u.length => u[i]) 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  rw [hhead]
  exact heval (b, w)

/-- If the restriction of a promise problem `Q` to its promise subtype lies in `AM`, then
`Q ∈ PromiseAM`. -/
private theorem mem_PromiseAM_of_subtype_mem_AM {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α}
    (h : {b : {a : α // a ∈ Q.yes ∨ a ∈ Q.no} | b.val ∈ Q.yes} ∈
      AM ((Function.Embedding.subtype _).trans enc)) :
    Q ∈ PromiseAM enc := by
  obtain ⟨p, q, Vβ, hVβ, hAM⟩ := h
  obtain ⟨V, hV, hVeq⟩ := exists_extend_subtype_polyTime hVβ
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
    simp only [hVeq b]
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
