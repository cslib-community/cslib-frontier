/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.HardTable
public import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
public import CslibFrontier.Computability.Complexity.Classes.PP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.PP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Kannan Diagonalization and `PP`-Closure Core

This module factors the circuit-model-agnostic pieces shared by classical and quantum
Kannan/Vinodchandran circuit lower bounds [Kannan1982], [Vinodchandran2005].

## Main definitions

* `Cslib.Complexity.KannanCore.firstHardLanguage`: lexicographically-first hard-table language for
  an arbitrary arity schedule and hardness predicate.

## Main results

* `Cslib.Complexity.KannanCore.exists_hardTable_of_card_lt`: functional counting argument producing
  a `2 ^ m`-bit truth table defeating every code in a finite class of cardinality `< 2 ^ (2 ^ m)`.
* `Cslib.Complexity.KannanCore.poly_add_le_two_pow_log_sq`: quasipolynomial growth inequality
  `c * (n + 1) ^ r + slack ≤ 2 ^ ((Nat.log 2 (n + 2)) ^ 2)` for `2 ^ (c + 2 * r + slack + 4) ≤ n`.
* `Cslib.Complexity.KannanCore.exists_mem_PP_notMem_of_collapse` and
  `Cslib.Complexity.KannanCore.exists_mem_notMem_poly_of_not_subset`: class-generic dichotomy
  wrappers for fixed-polynomial `PP` and superpolynomial `PPQP` lower bounds.
* `Cslib.Complexity.KannanCore.computableInPolyTime_two_pow_arity`: polynomial-time unary
  computation of `2 ^ Kannan.arity k (proj q).length`.
* `Cslib.Complexity.KannanCore.firstHardLanguage_mem_PP_of_easy_mem_PP`: generic `PP` membership of
  `firstHardLanguage (Kannan.arity k) Hard` from `Easy ∈ PP (encProd encBits encBits)` and `PP`
  quantifier-closure hypotheses.

## References

* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [N. V. Vinodchandran, *A note on the circuit complexity of PP*][Vinodchandran2005]
-/

public section

namespace Cslib.Complexity.KannanCore

open Turing.MultiTapeTM

/-- **Generic functional counting argument**: if a finite set `Code` has cardinality strictly below
`2 ^ (2 ^ m)` and each `c : Code` decides at most one `m`-bit truth table, then some `2 ^ m`-bit
truth table is decided by no `c : Code`. -/
theorem exists_hardTable_of_card_lt {m : ℕ} {Code : Type*} [Fintype Code]
    (Decides : Code → List Bool → Prop)
    (hfunc : ∀ c (t₁ t₂ : Fin (2 ^ m) → Bool),
      Decides c (List.ofFn t₁) → Decides c (List.ofFn t₂) → t₁ = t₂)
    (hcard : Fintype.card Code < 2 ^ (2 ^ m)) :
    ∃ T : List Bool, T.length = 2 ^ m ∧ ∀ c : Code, ¬ Decides c T := by
  classical
  let Easy : Finset (Fin (2 ^ m) → Bool) :=
    Finset.univ.filter fun t => ∃ c : Code, Decides c (List.ofFn t)
  have hle : Easy.card ≤ Fintype.card Code := by
    by_cases hE : Easy.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hE
      obtain ⟨c₀, _⟩ := (Finset.mem_filter.mp ht₀).2
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun t => if h : t ∈ Easy then Classical.choose (Finset.mem_filter.mp h).2 else c₀)
        (fun _ _ => Finset.mem_univ _) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
      simp only [Finset.mem_coe] at ht₁ ht₂
      dsimp only at heq
      rw [dite_eq_left ht₁, dite_eq_left ht₂] at heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp ht₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp ht₂).2
      rw [heq] at h1
      exact hfunc _ t₁ t₂ h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      exact Nat.zero_le _
  have hlt : Easy.card < (Finset.univ : Finset (Fin (2 ^ m) → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hle.trans_lt hcard
  obtain ⟨t, -, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨List.ofFn t, List.length_ofFn, fun c hc =>
    ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, c, hc⟩)⟩

/-- Lexicographically-first hard-table language for an arbitrary arity schedule `arity` and
hardness predicate `Hard`. -/
@[expose] def firstHardLanguage (arity : ℕ → ℕ) (Hard : ℕ → List Bool → Prop) : Language Bool :=
  {x | ∃ T, IsFirstHardTable (Hard x.length) T ∧ MCSP.tableValue T (x.take (arity x.length)) = true}

/-- Quasipolynomial growth bound: `c * (n + 1) ^ r + slack ≤ 2 ^ ((Nat.log 2 (n + 2)) ^ 2)`
whenever `2 ^ (c + 2 * r + slack + 4) ≤ n`. -/
theorem poly_add_le_two_pow_log_sq {c r slack n : ℕ}
    (hn : 2 ^ (c + 2 * r + slack + 4) ≤ n) :
    c * (n + 1) ^ r + slack ≤ 2 ^ ((Nat.log 2 (n + 2)) ^ 2) := by
  set L := Nat.log 2 (n + 2)
  have hL_ge : c + 2 * r + slack + 4 ≤ L :=
    (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (hn.trans (by omega))
  have hn1 : n + 1 ≤ 2 ^ (2 * L) := Nat.le_of_lt <|
    calc n + 1 < n + 2 := by omega
      _ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcs : c + slack ≤ 2 ^ (c + slack + 1) :=
    (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have hpos : 1 ≤ (n + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hexp : c + slack + 1 + 2 * r * L ≤ L ^ 2 := by nlinarith
  calc c * (n + 1) ^ r + slack
      ≤ (c + slack) * (n + 1) ^ r := by nlinarith
    _ ≤ 2 ^ (c + slack + 1) * (2 ^ (2 * L)) ^ r :=
        Nat.mul_le_mul hcs (Nat.pow_le_pow_left hn1 r)
    _ = 2 ^ (c + slack + 1 + 2 * r * L) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp

/-- Generic fixed-polynomial dichotomy for `PP`: either `PP ⊄ 𝒞_on` already yields a hard language
in `PP`, or the collapse `PP ⊆ 𝒞_on` produces one via `hdiag`. -/
theorem exists_mem_PP_notMem_of_collapse {𝒞_on : Set (Set (List Bool))}
    {SizeClass : (ℕ → ℕ) → Set (Language Bool)} {k : ℕ}
    (hpoly : ∀ (L : Language Bool) (c : ℕ),
      L ∈ SizeClass (fun n => c * (n + 1) ^ k) → (L : Set (List Bool)) ∈ 𝒞_on)
    (hdiag : PP encBits ⊆ 𝒞_on →
      ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
        ∀ c : ℕ, L ∉ SizeClass (fun n => c * (n + 1) ^ k)) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c : ℕ, L ∉ SizeClass (fun n => c * (n + 1) ^ k) := by
  by_cases hPP : PP encBits ⊆ 𝒞_on
  · exact hdiag hPP
  · obtain ⟨L, hLPP, hLnC⟩ := Set.not_subset.mp hPP
    exact ⟨L, hLPP, fun c hc => hLnC (hpoly L c hc)⟩

/-- Generic superpolynomial separation extractor: from `¬ 𝒞_big ⊆ 𝒞_on` and inclusion of every
fixed-polynomial `SizeClass` inside `𝒞_on`, obtain a single language in `𝒞_big` escaping every
`SizeClass (fun n => c * (n + 1) ^ k)`. -/
theorem exists_mem_notMem_poly_of_not_subset {𝒞_big 𝒞_on : Set (Set (List Bool))}
    {SizeClass : (ℕ → ℕ) → Set (Language Bool)}
    (hnot : ¬ 𝒞_big ⊆ 𝒞_on)
    (hpoly : ∀ (L : Language Bool) (c k : ℕ),
      L ∈ SizeClass (fun n => c * (n + 1) ^ k) → (L : Set (List Bool)) ∈ 𝒞_on) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ 𝒞_big ∧
      ∀ c k : ℕ, L ∉ SizeClass (fun n => c * (n + 1) ^ k) := by
  obtain ⟨L, hLb, hLnC⟩ := Set.not_subset.mp hnot
  exact ⟨L, hLb, fun c k hc => hLnC (hpoly L c k hc)⟩

private theorem two_pow_arity_le (k n : ℕ) : 2 ^ Kannan.arity k n ≤ Kannan.tableBound k n := by
  rw [Kannan.arity, Kannan.tableBound, Nat.mul_comm, pow_mul, ← Nat.mul_pow,
    pow_succ 2 (Nat.log 2 (n + 1)), Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))) _

/-- Computing `2 ^ Kannan.arity k (proj q).length` in unary polynomial time from any polynomial-time
bitstring projection `proj`. -/
theorem computableInPolyTime_two_pow_arity {α : Type} {enc : α ↪ List Bool} (k : ℕ)
    {proj : α → List Bool} (hproj : ComputableInPolyTime proj enc encBits) :
    ComputableInPolyTime (fun q => 2 ^ Kannan.arity k (proj q).length) enc encUnary := by
  open ComputableInPolyTime in
  have hn := length_bits.comp hproj
  have hm : ComputableInPolyTime (fun q => Kannan.arity k (proj q).length) enc encUnary := by
    unfold Kannan.arity; fun_prop
  have htb : ComputableInPolyTime (fun q => Kannan.tableBound k (proj q).length) enc encUnary := by
    unfold Kannan.tableBound; fun_prop
  exact binary_to_unary_bounded (binary_two_pow.comp hm) htb fun _ => two_pow_arity_le k _

/-- **Generic `PP` membership of `firstHardLanguage (Kannan.arity k) Hard`**: given an `Easy`
predicate in `PP (encProd encBits encBits)` characterizing `¬ Hard x.length (T.take (2 ^ m))` on
full-length truncated tables, together with existential and universal polynomial-length quantifier
closure of `PP`, the lexicographically-first hard-table language lies in `PP encBits`. -/
theorem firstHardLanguage_mem_PP_of_easy_mem_PP (k : ℕ)
    {Hard : ℕ → List Bool → Prop}
    (hHard_len : ∀ n T, Hard n T → T.length = 2 ^ Kannan.arity k n)
    {Easy : Set (List Bool × List Bool)}
    (hEasy_PP : Easy ∈ PP (encProd encBits encBits))
    (hEasy_iff : ∀ x T : List Bool,
      (T.take (2 ^ Kannan.arity k x.length)).length = 2 ^ Kannan.arity k x.length →
      ((x, T) ∈ Easy ↔ ¬ Hard x.length (T.take (2 ^ Kannan.arity k x.length))))
    (hexists : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ A} ∈ PP enc)
    (hforall : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∀ w : List Bool, w.length = p.eval (enc a).length → (a, w) ∈ A} ∈ PP enc) :
    (firstHardLanguage (Kannan.arity k) Hard : Set (List Bool)) ∈ PP encBits := by
  open ComputableInPolyTime in
  let encXT := encProd encBits encBits
  let encXTT' := encProd encXT encBits
  have hEasy_on_T' : {q : (List Bool × List Bool) × List Bool | (q.1.1, q.2) ∈ Easy} ∈
      PP encXTT' :=
    (show PolyTimeReducible encXTT' encXT _ Easy from
      ⟨fun q => (q.1.1, q.2), ((fst encXT encBits).fst').prod (snd encXT encBits),
        fun _ => Iff.rfl⟩).mem_PP hEasy_PP
  obtain ⟨gEasy', hgEasy'_mem, hgEasy'_spec⟩ := mem_PP_iff_exists_GapP.mp hEasy_on_T'
  have h2m' := computableInPolyTime_two_pow_arity k ((fst encXT encBits).fst')
  have hlt_T'_pt := binary_lt' (bitsBinaryValue.comp' (bitsTakeWithInput (snd encXT encBits) h2m'))
    (bitsBinaryValue.comp' (bitsTakeWithInput ((fst encXT encBits).snd') h2m'))
  let ImpEasy : Set ((List Bool × List Bool) × List Bool) :=
    {q | BitString.binaryValue (q.2.take (2 ^ Kannan.arity k q.1.1.length)) <
      BitString.binaryValue (q.1.2.take (2 ^ Kannan.arity k q.1.1.length)) → (q.1.1, q.2) ∈ Easy}
  have hImpEasy_PP : ImpEasy ∈ PP encXTT' := by
    refine mem_PP_iff_exists_GapP.mpr ⟨_,
      GapP.ite_mem hlt_T'_pt hgEasy'_mem (mem_GapP_of_polyTime (const (1 : ℤ))), fun q => ?_⟩
    dsimp only [ImpEasy, Set.mem_ofPred_eq]
    by_cases hlt : BitString.binaryValue (q.2.take (2 ^ Kannan.arity k q.1.1.length)) <
        BitString.binaryValue (q.1.2.take (2 ^ Kannan.arity k q.1.1.length))
    · rw [decide_eq_true hlt]; simp only [↓reduceIte, hlt, forall_true_left]; exact hgEasy'_spec q
    · rw [decide_eq_false hlt]; simp [hlt]
  have hFirstHard_PP : Easyᶜ ∩ {p : List Bool × List Bool |
      ∀ wT' : List Bool, wT'.length = (Kannan.tablePoly k).eval (encXT p).length →
        (p, wT') ∈ ImpEasy} ∈ PP encXT :=
    inter_mem_PP (compl_mem_PP hEasy_PP) (hforall hImpEasy_PP (Kannan.tablePoly k))
  obtain ⟨gFH, hgFH_mem, hgFH_spec⟩ := mem_PP_iff_exists_GapP.mp hFirstHard_PP
  have htv_x_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        MCSP.tableValue (p.2.take (2 ^ Kannan.arity k p.1.length))
          (p.1.take (Kannan.arity k p.1.length))) encXT encBool := by
    have hx := fst encBits encBits
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Kannan.arity k p.1.length)
        encXT encUnary := by unfold Kannan.arity; fun_prop
    exact MCSP.computableInPolyTime_tableValue.comp
      ((bitsTakeWithInput (snd encBits encBits) (computableInPolyTime_two_pow_arity k hx)).prod
        (bitsTakeWithInput hx hm))
  let FirstTrue : Set (List Bool × List Bool) :=
    {p | (p ∈ Easyᶜ ∧ ∀ wT' : List Bool, wT'.length = (Kannan.tablePoly k).eval (encXT p).length →
          (p, wT') ∈ ImpEasy) ∧
      MCSP.tableValue (p.2.take (2 ^ Kannan.arity k p.1.length))
        (p.1.take (Kannan.arity k p.1.length)) = true}
  have hFirstTrue_PP : FirstTrue ∈ PP encXT := by
    refine mem_PP_iff_exists_GapP.mpr ⟨_, GapP.ite_mem htv_x_pt hgFH_mem GapP.zero_mem, fun p => ?_⟩
    dsimp only [FirstTrue, Set.mem_ofPred_eq]
    cases hv : MCSP.tableValue (p.2.take (2 ^ Kannan.arity k p.1.length))
        (p.1.take (Kannan.arity k p.1.length))
    · simp only [Bool.false_eq_true, ↓reduceIte, and_false, Pi.zero_apply, lt_self_iff_false]
    · simp only [↓reduceIte, and_true]; exact hgFH_spec p
  suffices h : (firstHardLanguage (Kannan.arity k) Hard : Set (List Bool)) =
      {x | ∃ wT : List Bool, wT.length = (Kannan.tablePoly k).eval (encBits x).length ∧
        (x, wT) ∈ FirstTrue} by
    rw [h]; exact hexists hFirstTrue_PP (Kannan.tablePoly k)
  ext x
  simp only [firstHardLanguage, encBits_apply, Kannan.eval_tablePoly]
  have h2m_le : 2 ^ Kannan.arity k x.length ≤ Kannan.tableBound k x.length :=
    two_pow_arity_le k x.length
  have h2m_le_pair (wT : List Bool) :
      2 ^ Kannan.arity k x.length ≤ (Kannan.tablePoly k).eval (encXT (x, wT)).length := by
    have hx_le : x.length ≤ (encXT (x, wT)).length := by
      simp only [encXT, length_encProd, encBits_apply]; omega
    exact (h2m_le.trans_eq (Kannan.eval_tablePoly k x.length).symm).trans
      (Polynomial.eval_mono (Kannan.tablePoly k) hx_le)
  constructor
  · rintro ⟨T, hT, hv⟩
    have hTlen : T.length = 2 ^ Kannan.arity k x.length := hHard_len x.length T hT.1
    let wT := T ++ List.replicate (Kannan.tableBound k x.length - 2 ^ Kannan.arity k x.length) false
    have hwT_take : wT.take (2 ^ Kannan.arity k x.length) = T := List.take_left' hTlen
    refine ⟨wT, by simp only [wT, List.length_append, hTlen, List.length_replicate]; omega,
      ⟨⟨fun hE => ((hEasy_iff x wT (by rw [hwT_take, hTlen])).mp hE) (hwT_take ▸ hT.1),
        fun wT' hwT'_len hlt => ?_⟩, by rwa [hwT_take]⟩⟩
    rw [hwT_take] at hlt
    exact (hEasy_iff x wT'
      (by rw [List.length_take, hwT'_len, Nat.min_eq_left (h2m_le_pair wT)])).mpr
      fun hH => (not_le.mpr hlt) (hT.2 _ hH)
  · rintro ⟨wT, hwT_len, ⟨⟨hHard, hNoE⟩, hv⟩⟩
    let T := wT.take (2 ^ Kannan.arity k x.length)
    have hT_len : T.length = 2 ^ Kannan.arity k x.length := by
      rw [List.length_take, hwT_len, Nat.min_eq_left h2m_le]
    refine ⟨T, ⟨by by_contra hnot; exact hHard ((hEasy_iff x wT hT_len).mpr hnot),
      fun T' hT' => ?_⟩, hv⟩
    by_contra hlt
    have hT'len : T'.length = 2 ^ Kannan.arity k x.length := hHard_len x.length T' hT'
    let wT' := T' ++ List.replicate ((Kannan.tablePoly k).eval (encXT (x, wT)).length -
      2 ^ Kannan.arity k x.length) false
    have hwT'_take : wT'.take (2 ^ Kannan.arity k x.length) = T' := List.take_left' hT'len
    have hE := hNoE wT' (by have := h2m_le_pair wT; simp only [wT', List.length_append, hT'len,
      List.length_replicate]; omega) (by rw [hwT'_take]; exact not_le.mp hlt)
    exact ((hEasy_iff x wT' (by rw [hwT'_take, hT'len])).mp hE) (hwT'_take ▸ hT')

end Cslib.Complexity.KannanCore
