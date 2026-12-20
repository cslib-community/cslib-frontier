/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.PH.OracleTranscript
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Tactic.PolyTime

/-!
# The symmetric alternation class `S₂P`

A problem `A` lies in **symmetric alternation** `S₂P` (`Cslib.Complexity.S2P`) when a
polynomial-time verifier `V (a, y ++ z)` admits an irrefutable YES witness `y` (beating every `z`)
for `a ∈ A` and an irrefutable NO witness `z` (beating every `y`) for `a ∉ A`
[Canetti1996], [RussellSundaram1998], [Cai2007]. As in `Cslib.Complexity.PH`, the YES and NO
witnesses may have separate polynomial lengths `p` and `q`; padding the shorter block shows this
matches the equal-length definition.

Defined polymorphically over `enc : α ↪ List Bool`, `S2P` satisfies:
* **Closure (`compl_mem_S2P_iff`, `PolyTimeReducible.mem_S2P`):** swapping witness blocks and
  negating `V` gives `coS₂P = S₂P`; `S2P` is closed under polynomial-time many-one reductions.
* **Hierarchy bounds (`S2P_subset_SigmaP_two_inter_PiP_two`, `NP_subset_S2P`, `coNP_subset_S2P`,
  `P_subset_S2P`):** `P ⊆ NP ∪ coNP ⊆ S₂P ⊆ Σ₂P ∩ Π₂P`.
* **`P^NP ⊆ S₂P` (`PWithOracle_subset_S2P`, `iUnion_PWithOracle_NP_subset_S2P`):** each player
  gives an oracle reply transcript with `NP` witnesses for `true` replies, and the verifier checks
  the first disagreement [RussellSundaram1998], [Cai2007].
* **`BPP ⊆ MA ⊆ S₂P` (`MA_subset_S2P`, `BPP_subset_S2P`):** amplifying an `MA` verifier via
  `merlinArthurRepeat` yields a Lautemann shift cover (`s = m + 1`) on YES instances and
  `k = W + s m + 1` refuting challenges via union bound on NO instances [RussellSundaram1998],
  [Canetti1996].

## Main definitions

* `Cslib.Complexity.IsS2PVerifier`: symmetric-alternation verifier specification.
* `Cslib.Complexity.S2P`: the complexity class `S₂P`.

## Main results

* `Cslib.Complexity.compl_mem_S2P_iff`: `S₂P` is closed under complement.
* `Cslib.Complexity.PolyTimeReducible.mem_S2P`: `S₂P` is closed under polynomial-time reductions.
* `Cslib.Complexity.S2P_subset_SigmaP_two_inter_PiP_two`: `S₂P ⊆ Σ₂P ∩ Π₂P`.
* `Cslib.Complexity.NP_subset_S2P`, `Cslib.Complexity.coNP_subset_S2P`,
  `Cslib.Complexity.P_subset_S2P`.
* `Cslib.Complexity.PWithOracle_subset_S2P`, `Cslib.Complexity.iUnion_PWithOracle_NP_subset_S2P`:
  `P^NP ⊆ S₂P`.
* `Cslib.Complexity.MA_subset_S2P`, `Cslib.Complexity.BPP_subset_S2P`: `BPP ⊆ MA ⊆ S₂P`.

## References

* [R. Canetti, *More on BPP and the polynomial-time hierarchy*][Canetti1996]
* [A. Russell and R. Sundaram, *Symmetric alternation captures BPP*][RussellSundaram1998]
* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Definition and basic closure -/

/-- `V` is a symmetric-alternation (`S₂P`) verifier for `A` with YES-witness length `p(|enc a|)`
and NO-witness length `q(|enc a|)`: members admit an irrefutable `y` (`V (a, y ++ z) = true` for all
`z`) and non-members admit an irrefutable `z` (`V (a, y ++ z) = false` for all `y`). -/
@[expose] def IsS2PVerifier (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a,
    (a ∈ A → ∃ y : List Bool, y.length = p.eval (enc a).length ∧
      ∀ z : List Bool, z.length = q.eval (enc a).length → V (a, y ++ z) = true) ∧
    (a ∉ A → ∃ z : List Bool, z.length = q.eval (enc a).length ∧
      ∀ y : List Bool, y.length = p.eval (enc a).length → V (a, y ++ z) = false)

/-- The symmetric alternation class `S₂P` with respect to `enc`
([Canetti1996], [RussellSundaram1998]). -/
@[expose] def S2P (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ IsS2PVerifier enc p q V A}

/-- `S₂P` is closed under complement: swap the YES and NO witness blocks and negate `V`. -/
theorem compl_mem_S2P (hA : A ∈ S2P enc) : Aᶜ ∈ S2P enc := by
  obtain ⟨p, q, V, hV, hS⟩ := hA
  refine Set.mem_ofPred.2 ⟨q, p,
    fun x => !V (x.1, x.2.drop (q.eval (enc x.1).length) ++ x.2.take (q.eval (enc x.1).length)),
    by polytime, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨z, hz, hVz⟩ := (hS a).2 ha
    exact ⟨z, hz, fun y hy => by simp [← hz, hVz y hy]⟩
  · obtain ⟨y, hy, hVy⟩ := (hS a).1 (not_not.1 ha)
    exact ⟨y, hy, fun z hz => by simp [← hz, hVy z hz]⟩

/-- `S₂P` equals its complement class `coS₂P`. -/
theorem compl_mem_S2P_iff : Aᶜ ∈ S2P enc ↔ A ∈ S2P enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_S2P h, compl_mem_S2P⟩

/-- `S₂P` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_S2P {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ S2P encB) :
    A ∈ S2P encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, q, V, hV, hS⟩ := hB
  obtain ⟨P₁, T₁, hT₁, hP₁, hT₁e⟩ := exists_truncated_verifier hf p (.snd encB encBits)
  obtain ⟨P₂, T₂, hT₂, hP₂, hT₂e⟩ := exists_truncated_verifier hf q (.snd encB encBits)
  let V' : α × List Bool → Bool := fun x =>
    V (f x.1, T₁ x ++ T₂ (x.1, x.2.drop (P₁.eval (encA x.1).length)))
  have hV'_append (a : α) {y z : List Bool} (hy : y.length = P₁.eval (encA a).length) :
      V' (a, y ++ z) =
        V (f a, y.take (p.eval (encB (f a)).length) ++ z.take (q.eval (encB (f a)).length)) := by
    simp only [V', hT₁e a (y ++ z), List.take_append_of_le_length (hy ▸ hP₁ a), ← hy,
      List.drop_left, hT₂e a z]
  refine Set.mem_ofPred.2 ⟨P₁, P₂, V', by polytime [V'], fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨y₀, hy₀, hVy₀⟩ := (hS (f a)).1 ((hiff a).1 ha)
    refine ⟨y₀ ++ List.replicate (P₁.eval (encA a).length - y₀.length) false,
      by simp [hy₀, Nat.add_sub_of_le (hP₁ a)], fun z hz => ?_⟩
    rw [hV'_append a (by simp [hy₀, Nat.add_sub_of_le (hP₁ a)]), List.take_left' hy₀]
    exact hVy₀ _ (by simp [hz, Nat.min_eq_left (hP₂ a)])
  · obtain ⟨z₀, hz₀, hVz₀⟩ := (hS (f a)).2 fun h => ha ((hiff a).2 h)
    refine ⟨z₀ ++ List.replicate (P₂.eval (encA a).length - z₀.length) false,
      by simp [hz₀, Nat.add_sub_of_le (hP₂ a)], fun y hy => ?_⟩
    rw [hV'_append a hy, List.take_left' hz₀]
    exact hVz₀ _ (by simp [hy, Nat.min_eq_left (hP₁ a)])

/-! ### Inclusions between `P`, `NP`, `coNP`, `S₂P`, and `Σ₂P ∩ Π₂P` -/

/-- **`S₂P ⊆ Σ₂P`.** -/
theorem S2P_subset_SigmaP_two : S2P enc ⊆ SigmaP 2 enc := by
  rintro A ⟨p, q, V, hV, hS⟩
  refine ⟨[p, q], V, rfl, hV, fun a => ?_⟩
  simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
    alternation_nil, List.append_nil]
  refine ⟨(hS a).1, fun ⟨y, hy, hVy⟩ => by_contra fun ha => ?_⟩
  obtain ⟨z, hz, hVz⟩ := (hS a).2 ha
  exact Bool.noConfusion ((hVy z hz).symm.trans (hVz y hy))

/-- **`S₂P ⊆ Π₂P`.** -/
theorem S2P_subset_PiP_two : S2P enc ⊆ PiP 2 enc := fun _ hA => by
  simpa only [compl_compl] using compl_mem_PiP_iff.2 (S2P_subset_SigmaP_two (compl_mem_S2P hA))

/-- **`S₂P ⊆ Σ₂P ∩ Π₂P`.** -/
theorem S2P_subset_SigmaP_two_inter_PiP_two : S2P enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  fun _ hA => ⟨S2P_subset_SigmaP_two hA, S2P_subset_PiP_two hA⟩

/-- **`NP ⊆ S₂P`.** -/
theorem NP_subset_S2P : NP enc ⊆ S2P enc := by
  intro A hA
  obtain ⟨p, V, hV, hA⟩ := mem_NP.1 hA
  refine ⟨p, 0, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨y, hy, hVy⟩ := (hA a).1 ha
    exact ⟨y, hy, fun z hz => by simp [List.length_eq_zero_iff.1 (by simpa using hz), hVy]⟩
  · exact ⟨[], by simp, fun y hy =>
      Bool.eq_false_iff.2 fun h => ha ((hA a).2 ⟨y, hy, by simpa using h⟩)⟩

/-- **`coNP ⊆ S₂P`.** -/
theorem coNP_subset_S2P : coNP enc ⊆ S2P enc := fun _ hA =>
  compl_mem_S2P_iff.1 (NP_subset_S2P hA)

/-- **`P ⊆ S₂P`.** -/
theorem P_subset_S2P : P enc ⊆ S2P enc :=
  P_subset_NP.trans NP_subset_S2P

/-! ### `P^NP ⊆ S₂P` -/

/-- Side-check for `P^NP ⊆ S₂P`: checks that the `T(|enc a|)`-bit transcript prefix replays to
`encBool want` and every `true` reply bit is a pending query certified by its `W_A(|enc a|)`-bit
witness row under `V_A`. -/
private def oracleSideValid {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (T q_A W_A : Polynomial ℕ) (V_A : List Bool × List Bool → Bool)
    (want : Bool) (a : α) (side : List Bool) : Bool :=
  let n := (enc a).length
  let tr := side.take (T.eval n)
  let wits := side.drop (T.eval n)
  decide (machine.replayOutput (enc a) tr = encBool want) &&
    (List.range (T.eval n)).all fun i =>
      !tr.getD i false ||
        ((machine.pendingQuery (machine.replayPrefix (enc a) tr i)).isSome &&
          V_A (machine.pendingRequest (machine.replayPrefix (enc a) tr i),
            (BitString.listRow (W_A.eval n) i wits).take
              (q_A.eval (machine.pendingRequest (machine.replayPrefix (enc a) tr i)).length)))

private theorem computableInPolyTime_oracleSideValid {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (T q_A W_A : Polynomial ℕ) {V_A : List Bool × List Bool → Bool}
    (hV_A : ComputableInPolyTime V_A (encProd encBits encBits) encBool) (want : Bool) :
    ComputableInPolyTime (fun x : α × List Bool =>
      oracleSideValid machine enc T q_A W_A V_A want x.1 x.2)
      (encProd enc encBits) encBool := by
  have harg : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ =>
        ((enc p.1.1, p.1.2.take (T.eval (enc p.1.1).length)), p.2))
      (encProd (encProd enc encBits) encUnary)
      (encProd (encProd encBits encBits) encUnary) := by polytime
  have _ := machine.replayPrefix_isQuery_pt.comp harg
  have hreq := machine.replayPrefix_pendingRequest_pt.comp harg
  have _ := hV_A.comp (hreq.prod (by polytime))
  polytime [oracleSideValid]

/-- The `S₂P` verifier simulating a deterministic polynomial-time oracle machine with an `NP`
oracle. -/
private def oracleS2PVerifier {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (T q_A W_A P_side : Polynomial ℕ)
    (V_A : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let y := x.2.take (P_side.eval n)
  let z := x.2.drop (P_side.eval n)
  let trY := y.take (T.eval n)
  let trZ := z.take (T.eval n)
  oracleSideValid machine enc T q_A W_A V_A true x.1 y &&
    (!oracleSideValid machine enc T q_A W_A V_A false x.1 z ||
      (List.range (T.eval n)).any fun i =>
        (trY.getD i false && !trZ.getD i false) &&
          (List.range i).all fun j => trY.getD j false == trZ.getD j false)

open Classical in
private theorem oracleSideValid_canonical {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α) (want : Bool)
    (hout : machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)) =
      encBool want) :
    ∃ sideStar : List Bool,
      sideStar.length = (T + T * q_A.comp (Polynomial.X + T)).eval (enc a).length ∧
      sideStar.take (T.eval (enc a).length) =
        machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a) ∧
      oracleSideValid machine enc T q_A (q_A.comp (Polynomial.X + T)) V_A want a sideStar =
        true := by
  set n := (enc a).length
  set W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
  set trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval n) (enc a)
  have htrStar_len : trStar.length = T.eval n := machine.length_oracleReplies _ _ _
  have htrStar_yes (i : ℕ) (hi : i < T.eval n) (hbit : trStar.getD i false = true) :=
    mem_oracleTranscriptYes.1 ((mem_oracleTranscriptYes_inter_oracleTranscriptNo
      (machine := machine) (enc := enc) (A := O) (x := (a, trStar))).2
      (by rw [htrStar_len])).1 i (htrStar_len.symm ▸ hi) hbit
  let rowOf (i : Fin (T.eval n)) : List Bool :=
    if h : trStar.getD i.val false = true then
      let w := Classical.choose ((hVer_A _).1 (htrStar_yes i.val i.isLt h).2)
      w ++ List.replicate (W_A.eval n - w.length) false
    else List.replicate (W_A.eval n) false
  have hrowOf_len (i : Fin (T.eval n)) : (rowOf i).length = W_A.eval n := by
    dsimp only [rowOf]
    split_ifs with h
    · have hw := (Classical.choose_spec ((hVer_A _).1 (htrStar_yes i.val i.isLt h).2)).1
      have := machine.length_pendingRequest_replayPrefix_le (enc a) trStar i.val
      rw [List.length_append, List.length_replicate, hw]
      exact Nat.add_sub_of_le (by simpa [W_A] using q_A.eval_mono (by omega))
    · simp
  refine ⟨trStar ++ (List.ofFn rowOf).flatten,
    by simp [htrStar_len, List.length_flatten, List.map_ofFn, Function.comp_def, hrowOf_len],
    List.take_left' htrStar_len, ?_⟩
  dsimp only [oracleSideValid]
  rw [List.take_left' htrStar_len, List.drop_left' htrStar_len, hout]
  simp only [decide_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true]
  intro i hi
  rcases Bool.eq_false_or_eq_true (trStar.getD i false) with hbit | hbit
  · have hspec := Classical.choose_spec ((hVer_A _).1 (htrStar_yes i hi hbit).2)
    refine Or.inr ⟨(htrStar_yes i hi hbit).1, ?_⟩
    rw [BitString.listRow_flatten_ofFn rowOf hrowOf_len ⟨i, hi⟩]
    dsimp only [rowOf]
    rw [dite_eq_left_of_eq_true (eq_true hbit), List.take_left' (by simpa using hspec.1)]
    exact hspec.2
  · exact Or.inl hbit

private theorem oracleSideValid_spec {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α) (want : Bool) (side : List Bool)
    (hval : oracleSideValid machine enc T q_A (q_A.comp (Polynomial.X + T)) V_A want a side =
      true) :
    machine.replayOutput (enc a) (side.take (T.eval (enc a).length)) = encBool want ∧
    ∀ i < T.eval (enc a).length, (side.take (T.eval (enc a).length)).getD i false = true →
      (machine.pendingQuery (machine.replayPrefix (enc a)
        (side.take (T.eval (enc a).length)) i)).isSome ∧
      machine.pendingRequest (machine.replayPrefix (enc a)
        (side.take (T.eval (enc a).length)) i) ∈ O := by
  simp only [oracleSideValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hval
  refine ⟨hval.1, fun i hi hbit => ?_⟩
  obtain ⟨hq, hV⟩ := (hval.2 i hi).resolve_left
    (by simp only [hbit, Bool.true_eq_false, not_false_eq_true])
  have := machine.length_pendingRequest_replayPrefix_le (enc a)
    (side.take (T.eval (enc a).length)) i
  exact ⟨hq, (hVer_A _).2 ⟨_, by
    rw [List.length_take, BitString.length_listRow]
    exact Nat.min_eq_left (by simpa using q_A.eval_mono (by omega)), hV⟩⟩

open Classical in
private theorem oracleTranscript_refute_first_diff {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T : Polynomial ℕ} (a : α)
    {tr : List Bool} (htr_len : tr.length = T.eval (enc a).length)
    {i : ℕ} (hiT : i < T.eval (enc a).length)
    (hagree : ∀ j < i, tr.getD j false =
      (machine.oracleReplies (fun q => decide (q ∈ O))
        (T.eval (enc a).length) (enc a)).getD j false)
    (hbStar : (machine.oracleReplies (fun q => decide (q ∈ O))
      (T.eval (enc a).length) (enc a)).getD i false = false)
    (hmem : (machine.pendingQuery (machine.replayPrefix (enc a) tr i)).isSome ∧
      machine.pendingRequest (machine.replayPrefix (enc a) tr i) ∈ O) : False := by
  set trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)
  have htrStar_len : trStar.length = T.eval (enc a).length := machine.length_oracleReplies _ _ _
  have hpref : machine.replayPrefix (enc a) tr i = machine.replayPrefix (enc a) trStar i := by
    rw [Turing.MultiTapePTM.replayPrefix, Turing.MultiTapePTM.replayPrefix]
    congr 1
    refine List.ext_getElem (by simp [htr_len, htrStar_len]) fun j hj _ => ?_
    rw [List.length_take] at hj
    simpa only [List.getElem_take, List.getD_eq_getElem _ _ (by omega : j < tr.length),
      List.getD_eq_getElem _ _ (by omega : j < trStar.length)] using hagree j (by omega)
  exact mem_oracleTranscriptNo.1 ((mem_oracleTranscriptYes_inter_oracleTranscriptNo
    (machine := machine) (enc := enc) (A := O) (x := (a, trStar))).2
    (by rw [htrStar_len])).2 i (htrStar_len.symm ▸ hiT) hbStar
    (hpref ▸ hmem.1) (hpref ▸ hmem.2)

open Classical in
private theorem oracleS2PVerifier_yes {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α)
    (hout : machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)) =
      encBool true) :
    let W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
    let P_side : Polynomial ℕ := T + T * W_A
    ∃ y : List Bool, y.length = P_side.eval (enc a).length ∧
      ∀ z : List Bool, z.length = P_side.eval (enc a).length →
        oracleS2PVerifier machine enc T q_A W_A P_side V_A (a, y ++ z) = true := by
  intro W_A P_side
  set n := (enc a).length
  set trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval n) (enc a)
  have htrStar_len : trStar.length = T.eval n := machine.length_oracleReplies _ _ _
  obtain ⟨sideStar, hsideStar_len, htakeStar, hsideStar_valid⟩ :=
    oracleSideValid_canonical machine hVer_A a true hout
  refine ⟨sideStar, hsideStar_len, fun z hz => ?_⟩
  dsimp only [oracleS2PVerifier]
  rw [← hsideStar_len, List.take_left, List.drop_left, htakeStar, hsideStar_valid]
  simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
  rcases Bool.eq_false_or_eq_true (oracleSideValid machine enc T q_A W_A V_A false a z) with
    hvalZ | hvalZ
  · obtain ⟨houtZ, hmemZ⟩ := oracleSideValid_spec machine hVer_A a false z hvalZ
    have htrZ_len : (z.take (T.eval n)).length = T.eval n := by
      simpa [hz] using Nat.min_eq_left (show T.eval n ≤ P_side.eval n by simp [P_side])
    have hex : ∃ i, i < T.eval n ∧ trStar.getD i false ≠ (z.take (T.eval n)).getD i false :=
      by_contra fun h => by
        push Not at h
        have heq : trStar = z.take (T.eval n) := List.ext_getElem (htrStar_len.trans htrZ_len.symm)
          fun i hi _ => by
            simpa only [List.getD_eq_getElem _ _ hi,
              List.getD_eq_getElem _ _ (htrZ_len.symm ▸ htrStar_len ▸ hi)] using
                h i (htrStar_len ▸ hi)
        exact Bool.noConfusion (encBool.injective (hout.symm.trans (heq.symm ▸ houtZ)))
    obtain ⟨hiT, hdiff⟩ := Nat.find_spec hex
    have hagree (j : ℕ) (hj : j < Nat.find hex) :=
      by_contra fun h => Nat.find_min hex hj ⟨hj.trans hiT, h⟩
    have htrZ_false : (z.take (T.eval n)).getD (Nat.find hex) false = false :=
      Bool.eq_false_iff.2 fun hbZ => oracleTranscript_refute_first_diff machine a htrZ_len hiT
        (fun j hj => (hagree j hj).symm) (by grind) (hmemZ _ hiT hbZ)
    refine Or.inr (List.any_eq_true.2 ⟨Nat.find hex, List.mem_range.2 hiT, ?_⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨⟨by grind, htrZ_false⟩, hagree⟩
  · exact Or.inl hvalZ

open Classical in
private theorem oracleS2PVerifier_no {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α)
    (hout : machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)) =
      encBool false) :
    let W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
    let P_side : Polynomial ℕ := T + T * W_A
    ∃ z : List Bool, z.length = P_side.eval (enc a).length ∧
      ∀ y : List Bool, y.length = P_side.eval (enc a).length →
        oracleS2PVerifier machine enc T q_A W_A P_side V_A (a, y ++ z) = false := by
  intro W_A P_side
  set n := (enc a).length
  obtain ⟨sideStar, hsideStar_len, htakeStar, hsideStar_valid⟩ :=
    oracleSideValid_canonical machine hVer_A a false hout
  refine ⟨sideStar, hsideStar_len, fun y hy => Bool.eq_false_iff.2 fun h => ?_⟩
  dsimp only [oracleS2PVerifier] at h
  rw [← hy, List.take_left, List.drop_left, htakeStar, hsideStar_valid] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hvalY, i, hiT, ⟨hbY, hbStar⟩, hagree⟩ := h
  exact oracleTranscript_refute_first_diff machine a
    (by simpa [hy] using Nat.min_eq_left (show T.eval n ≤ P_side.eval n by simp [P_side]))
    hiT hagree hbStar ((oracleSideValid_spec machine hVer_A a true y hvalY).2 i hiT hbY)

/-- **`P^O ⊆ S₂P` for every `O ∈ NP`** ([RussellSundaram1998], [Cai2007]). -/
theorem PWithOracle_subset_S2P {O : Set (List Bool)} (hO : O ∈ NP encBits) :
    PWithOracle O enc ⊆ S2P enc := by
  classical
  obtain ⟨q_A, V_A, hV_A, hVer_A⟩ := mem_NP.1 hO
  rintro L ⟨f, hf, hL⟩
  obtain ⟨t, m, machine, T, hout⟩ := hf.exists_replayOutput
  set W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
  set P_side : Polynomial ℕ := T + T * W_A
  have _ (want : Bool) := computableInPolyTime_oracleSideValid machine enc T q_A W_A hV_A want
  refine Set.mem_ofPred.2 ⟨P_side, P_side, oracleS2PVerifier machine enc T q_A W_A P_side V_A,
    by polytime [oracleS2PVerifier], fun a =>
      ⟨fun ha => oracleS2PVerifier_yes machine hVer_A a ((hL a).1 ha ▸ hout a),
        fun ha => oracleS2PVerifier_no machine hVer_A a
          ((Bool.eq_false_iff.2 fun h => ha ((hL a).2 h)) ▸ hout a)⟩⟩

/-- **`P^NP ⊆ S₂P`** ([RussellSundaram1998], [Cai2007]). -/
theorem iUnion_PWithOracle_NP_subset_S2P (enc : α ↪ List Bool) :
    (⋃ O ∈ NP encBits, PWithOracle O enc) ⊆ S2P enc :=
  Set.iUnion₂_subset fun _ hO => PWithOracle_subset_S2P hO

/-! ### Russell–Sundaram: `MA ⊆ S₂P` and `BPP ⊆ S₂P` -/

private theorem two_mul_shifts_le_two_pow : ∀ m₀ : ℕ,
    2 * (12 * (m₀ + 12) * m₀ + 1) ≤ 2 ^ (m₀ + 12)
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
    have ih := two_mul_shifts_le_two_pow (k + 3)
    rw [show k + 4 + 12 = (k + 3 + 12) + 1 by omega, pow_succ']
    nlinarith

/-- The Russell–Sundaram `S₂P` verifier for an amplified `MA` verifier `V` with proof length `q`,
random-string length `m`, `s` YES shifts, and `k` NO challenge strings. -/
private def maS2PVerifier (enc : α ↪ List Bool) (q pAmp sPoly kPoly : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let W := q.eval n
  let m := pAmp.eval n
  let s := sPoly.eval n
  let k := kPoly.eval n
  let y₀ := x.2.take W
  let rest := x.2.drop W
  (List.range k).all fun j =>
    (List.range s).any fun i =>
      V (x.1, y₀ ++ List.zipWith Bool.xor (BitString.listRow m (s + j) rest)
        (BitString.listRow m i rest))

private theorem listRow_append_blocks {m s k : ℕ} {u z : List Bool}
    (hu : u.length = s * m) (i : Fin s) (j : Fin k) :
    List.zipWith Bool.xor (BitString.listRow m (s + j.val) (u ++ z))
        (BitString.listRow m i.val (u ++ z)) =
      List.ofFn (BitString.block (BitString.ofList (k * m) z) j +
        BitString.block (BitString.ofList (s * m) u) i) := by
  rw [BitString.ofFn_add, ← BitString.listRow_eq_ofFn m j z,
    BitString.listRow_eq_ofFn (count := s) m i (u ++ z),
    BitString.ofList_append_of_le (le_of_eq hu.symm)]
  simp only [BitString.listRow, Nat.add_mul, ← hu, ← List.drop_drop, List.drop_left]

/-- Combinatorial NO-soundness step for `MA ⊆ S₂P`: if every proof `y₀` is accepted on at most a
`2 ^ (-E)` fraction of random strings and `2 * s ≤ 2 ^ E`, then `k > W + s * m` challenge strings
simultaneously refute every proof–shift pair `(y₀, u)`. -/
private theorem exists_refuting_challenges {W m E s k : ℕ}
    {P : BitString W → BitString m → Prop} [∀ y, DecidablePred (P y)]
    (hbound : ∀ y : BitString W, 2 ^ E * #(univ.filter fun r => P y r) ≤ 2 ^ m)
    (h2s : 2 * s ≤ 2 ^ E) (hk : W + s * m < k) :
    ∃ zVec : Fin k → BitString m,
      ∀ (y₀ : BitString W) (u : Fin s → BitString m),
        ∃ j : Fin k, ∀ i : Fin s, ¬ P y₀ (zVec j + u i) := by
  let badZ (yu : BitString W × (Fin s → BitString m)) : Finset (Fin k → BitString m) :=
    Fintype.piFinset fun _ : Fin k => {r : BitString m | ∃ i, P yu.1 (r + yu.2 i)}
  obtain ⟨zVec, -, hzVec⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.biUnion badZ) (t := univ) (Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) <| by
      calc 2 ^ k * #(univ.biUnion badZ)
          ≤ ∑ yu, 2 ^ k * #(badZ yu) :=
            (Finset.mul_sum univ (fun yu => #(badZ yu)) (2 ^ k)).symm ▸
              Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _yu : BitString W × (Fin s → BitString m), (2 ^ m) ^ k :=
            Finset.sum_le_sum fun yu _ => by
              rw [show #(badZ yu) =
                  (#{r : BitString m | ∃ i, r + yu.2 i ∈ univ.filter (P yu.1)}) ^ k by
                simp [badZ, Fintype.card_piFinset], ← mul_pow]
              exact Nat.pow_le_pow_left
                (BitString.two_mul_card_filter_exists_add_mem_le _ (hbound yu.1) h2s yu.2) k
        _ = 2 ^ (W + s * m) * (2 ^ m) ^ k := by simp [pow_add, ← pow_mul, mul_comm m s]
        _ < 2 ^ k * #(univ : Finset (Fin k → BitString m)) := by
            simpa [pow_mul] using
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right one_lt_two hk) (by positivity))
  refine ⟨zVec, fun y₀ u => by_contra fun h => ?_⟩
  push Not at h
  exact hzVec (mem_biUnion.2
    ⟨(y₀, u), mem_univ _, Fintype.mem_piFinset.2 fun j => by simpa using h j⟩)

private theorem maS2PVerifier_yes {e q pAmp sPoly kPoly : Polynomial ℕ}
    {V : α × List Bool → Bool} {a : α}
    (hy₀_ex : ∃ y₀ : BitString (q.eval (enc a).length),
      ErrorExponentAt enc e pAmp (fun z => V (z.1, List.ofFn y₀ ++ z.2)) a true)
    (hcover : pAmp.eval (enc a).length < e.eval (enc a).length * sPoly.eval (enc a).length) :
    ∃ y : List Bool, y.length = (q + sPoly * pAmp).eval (enc a).length ∧
      ∀ z : List Bool, z.length = (kPoly * pAmp).eval (enc a).length →
        maS2PVerifier enc q pAmp sPoly kPoly V (a, y ++ z) = true := by
  set n := (enc a).length
  obtain ⟨y₀, hy₀⟩ := hy₀_ex
  let good : Finset (BitString (pAmp.eval n)) :=
    univ.filter fun r => V (a, List.ofFn y₀ ++ List.ofFn r) = true
  obtain ⟨u, hu⟩ := BitString.exists_forall_exists_add_mem_of_two_pow_mul_card_compl_le good
    (by simpa [ErrorExponentAt, good, Finset.compl_filter] using hy₀) hcover
  let uList : List Bool := List.ofFn (BitString.blocksEquiv.symm u)
  refine ⟨List.ofFn y₀ ++ uList, by simp [uList], fun z _ => ?_⟩
  dsimp only [maS2PVerifier]
  rw [List.append_assoc, List.take_left' (List.length_ofFn (f := y₀)),
    List.drop_left' (List.length_ofFn (f := y₀))]
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true]
  intro j hj
  obtain ⟨i, hi⟩ := hu (BitString.block (BitString.ofList (kPoly.eval n * pAmp.eval n) z) ⟨j, hj⟩)
  exact ⟨i.val, i.isLt, by
    rw [listRow_append_blocks (by simp [uList, n]) i ⟨j, hj⟩]
    simpa only [uList, BitString.ofList_ofFn, ← BitString.blocksEquiv_apply,
      Equiv.apply_symm_apply] using (mem_filter.1 hi).2⟩

private theorem maS2PVerifier_no {e q pAmp sPoly kPoly : Polynomial ℕ}
    {V : α × List Bool → Bool} {a : α}
    (hno : ∀ y₀ : BitString (q.eval (enc a).length),
      ErrorExponentAt enc e pAmp (fun z => V (z.1, List.ofFn y₀ ++ z.2)) a false)
    (h2s : 2 * sPoly.eval (enc a).length ≤ 2 ^ e.eval (enc a).length)
    (hk : q.eval (enc a).length + sPoly.eval (enc a).length * pAmp.eval (enc a).length <
      kPoly.eval (enc a).length) :
    ∃ z : List Bool, z.length = (kPoly * pAmp).eval (enc a).length ∧
      ∀ y : List Bool, y.length = (q + sPoly * pAmp).eval (enc a).length →
        maS2PVerifier enc q pAmp sPoly kPoly V (a, y ++ z) = false := by
  set n := (enc a).length
  obtain ⟨zVec, hzVec⟩ := exists_refuting_challenges
    (P := fun (y₀ : BitString (q.eval n)) (r : BitString (pAmp.eval n)) =>
      V (a, List.ofFn y₀ ++ List.ofFn r) = true)
    (fun y₀ => by simpa only [ErrorExponentAt, Bool.not_false] using hno y₀) h2s hk
  let z : List Bool := List.ofFn (BitString.blocksEquiv.symm zVec)
  refine ⟨z, by simp [z], fun y hy => Bool.eq_false_iff.2 fun htrue => ?_⟩
  have hyW : q.eval n ≤ y.length := by simp [hy]
  dsimp only [maS2PVerifier] at htrue
  rw [List.take_append_of_le_length hyW, List.drop_append_of_le_length hyW] at htrue
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true] at htrue
  obtain ⟨j, hj⟩ := hzVec (BitString.ofList (q.eval n) (y.take (q.eval n)))
    (BitString.block (BitString.ofList (sPoly.eval n * pAmp.eval n) (y.drop (q.eval n))))
  obtain ⟨i, hi, hVi⟩ := htrue j.val j.isLt
  rw [listRow_append_blocks (by simp [hy, n]) ⟨i, hi⟩ j] at hVi
  exact hj ⟨i, hi⟩ (by
    simpa only [z, BitString.ofList_ofFn, ← BitString.blocksEquiv_apply, Equiv.apply_symm_apply,
      BitString.ofFn_ofList
        (show (y.take (q.eval n)).length = q.eval n by simp [Nat.min_eq_left hyW])]
      using hVi)

/-- **Russell–Sundaram (`MA ⊆ S₂P`)** ([RussellSundaram1998], [Cai2007]): amplifying an `MA`
verifier via `merlinArthurRepeat` yields a Lautemann shift cover on YES instances and refuting
challenge strings on NO instances. -/
theorem MA_subset_S2P : MA enc ⊆ S2P enc := by
  rintro A ⟨q, p₀, V₀, hV₀, hMA⟩
  set e : Polynomial ℕ := p₀ + Polynomial.C 12
  set pAmp : Polynomial ℕ := 12 * e * p₀
  have _ := computableInPolyTime_merlinArthurRepeat hV₀ q (6 * e) p₀
  set sPoly : Polynomial ℕ := pAmp + 1
  set kPoly : Polynomial ℕ := q + sPoly * pAmp + 1
  refine Set.mem_ofPred.2 ⟨q + sPoly * pAmp, kPoly * pAmp,
    maS2PVerifier enc q pAmp sPoly kPoly (merlinArthurRepeat enc q (6 * e) p₀ V₀),
    by polytime [maS2PVerifier], fun a =>
      ⟨fun ha => maS2PVerifier_yes ((hMA.repeatMajority e a).1 ha) (by simp [sPoly, e]; nlinarith),
        fun ha => maS2PVerifier_no ((hMA.repeatMajority e a).2 ha)
          (by simpa [sPoly, pAmp, e] using two_mul_shifts_le_two_pow (p₀.eval (enc a).length))
          (by simp [kPoly])⟩⟩

/-- **`BPP ⊆ S₂P`** ([Canetti1996], [RussellSundaram1998]; sharpens Sipser–Lautemann
`BPP ⊆ Σ₂P ∩ Π₂P`). -/
theorem BPP_subset_S2P : BPP enc ⊆ S2P enc :=
  BPP_subset_MA.trans MA_subset_S2P

end Cslib.Complexity
