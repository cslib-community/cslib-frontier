/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.UniversalRelation
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplexor Relation, Half-Duplex KW Games, and XOR-KRW Reductions to `P ⊄ NC¹`

This module formalizes three major relaxations and structural reductions of the Karchmer–Raz–
Wigderson (KRW) program for separating `P` from `NC¹`, reusing canonical
`BooleanFunction`, `Formula`, `Protocol`, `tableFn`, `krwLang`, and `Nondeterministic.coverNumber`:

1. **Multiplexor relation `MuxRel n` and completeness for `P ⊄ NC¹`** [Meir2020]:
   * `MuxRel n` asks Alice (`(T, x)` with `tableFn n T x = true`) and Bob (`(T', y)` with
     `tableFn n T' y = false`) to output `j : Fin n` with `DiffersAt x y j` whenever `T = T'`.
     We prove `n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n) ≤ n - 1 + Nat.clog 2 n` (for `n ≥ M₀`).
   * `KWMuxCompose f n` composes `KW_f` with `MuxRel n` under a shared `n`-bit truth table `T`,
     bounded above by `formulaDepth (sharedMuxCompose f n)` and bounded below by the elementary
     envelope `max (formulaDepth f) (CC(MuxRel n))` via direct outer/inner embeddings.
   * Constructing an explicit multi-tape polynomial-time language `muxIterLang ∈ P encBits`
     evaluating `k`-fold `sharedMuxCompose`, we prove Meir's completeness theorem:
     `WeakMuxKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.
2. **Silent half-duplex and partially half-duplex communication games**
   [HooverImpagliazzoMihajlinSmal2018, MihajlinSmal2021]:
   * Dual synchronous strategy trees `HDStrategy` with actions `recv | send Bool` and faithful
     silent half-duplex observations `sil | sent | got Bool` (no collision detection: simultaneous
     transmission yields `(.sent, .sent)`), defining `hdSilentComplexity`.
   * Exact factor-3 simulation sandwich:
     `hdSilentComplexity R A B ≤ Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B`,
     yielding `WeakHDSilentKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1` on `krwLang`.
   * Exact `2 * r`-round recursive ternary silent half-duplex protocol for `KW_{parity (3 ^ r)}`
     (detecting round-1 collisions via round-2 silence `.sil`), proving
     `hdSilentComplexity (KW_{parity (3^r)}) ≤ 2 * r` (strictly below classical
     `formulaDepth (parity 3) ≥ 4` at `r = 1`).
   * Partially half-duplex complexity `phdComplexity` (requiring classical one-sender/one-receiver
     execution `HDClassicalOn` on actions whenever the function index matches `idxA x = idxB y`),
     the exact uniformization lemma `phdComplexity_le_of_forall_ecomplexity_le`, and the
     nondeterministic non-equality cover lower bound
     `2 ^ n ≤ coverNumberFun true (NE on BitString (2 ^ n))`.
3. **Unshared XOR-KRW composition and reduction to `P ⊄ NC¹`** [MihajlinSmal2021]:
   * Unshared blockwise XOR-composition `xorBlockCompose f g X Y = f (i ↦ X i + g (Y i))` for
     `f : BooleanFunction (d * m)` and vector function `g : BitString m → BitString m` (at `d = 1`,
     `(f ⊞ g)(x, y) = f (x + g y)` with no shared-mask promise), its KW game `xorKWCompose f g`,
     exact XOR-shift depth invariance `formulaDepth (fun w => g (w + z)) = formulaDepth g`,
     `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`, and exact equality
     `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`.
   * Explicit polynomial-time iterated unshared XOR-composition language
     `iterXorKrwLang ∈ P encBits` taking `k` vector truth tables `g_1, ..., g_k : BitString m →
     BitString m` and a `(2 ^ k * m)`-bit input, proving Mihajlin–Smal's reduction
     `WeakXORKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.
   * Exact embedding of `urXorFuncCompose n g` (`U_n ⊞ KW_g` for `g : BitString n → BitString n`)
     into `krwURFuncCompose n G` (`U_n ⋄_{KRW} KW_G` for a single Boolean function `G` on
     `1 + Nat.clog 2 n + n` bits).
4. **Unconditional additive slack witness for `KRWConjecture`:**
   `formulaDepth (parity 3) + formulaDepth (parity 5) ≥ formulaDepth (parity 3 ⋄ parity 5) + 1`,
   showing any additive constant `c` witnessing `KRWConjecture` satisfies `1 ≤ c`.

## Scope

The conjectures `WeakMuxKRWConjecture`, `WeakHDSilentKRWConjecture`, and `WeakXORKRWConjecture`
remain open and are stated as hypotheses, not axioms. The unconditional `(3/2) n - O(log n)`
lower bound of [MihajlinSmal2021] for `U_n ⊞ KW_g` via domain-graph pruning is not formalized here
and remains an open follow-up; this file establishes the partially half-duplex
uniformization bridge, the `NE_{2^n}` nondeterministic cover bound, the `U_n ⊞ KW_g ≤ U_n ⋄ KW_G`
reduction, and the conditional `WeakXORKRWConjecture → P ⊄ NC¹` theorem.

## Main definitions

* `Cslib.Communication.MuxRel`, `Cslib.Communication.KWMuxCompose`,
  `Cslib.Communication.sharedMuxCompose`, `Cslib.Communication.muxIterLang`,
  `Cslib.Communication.WeakMuxKRWConjecture`: Meir's multiplexor relation, iterated polynomial-time
  language, and weak multiplexor KRW hypothesis [Meir2020].
* `Cslib.Communication.HDAction`, `Cslib.Communication.HDObs`, `Cslib.Communication.hdStep`,
  `Cslib.Communication.HDStrategy`, `Cslib.Communication.hdRun`,
  `Cslib.Communication.hdSilentComplexity`, `Cslib.Communication.phdComplexity`: silent and
  partially half-duplex communication models [HooverImpagliazzoMihajlinSmal2018, MihajlinSmal2021].
* `Cslib.Communication.xorBlockCompose`, `Cslib.Communication.xorComposeFn`,
  `Cslib.Communication.xorKWCompose`, `Cslib.Communication.iterXorKrwLang`,
  `Cslib.Communication.WeakXORKRWConjecture`, `Cslib.Communication.krwURFuncCompose`,
  `Cslib.Communication.urXorFuncCompose`: XOR-KRW composition, polynomial-time iterated language,
  and universal-with-function composition relations [MihajlinSmal2021].

## Main results

* `Cslib.Communication.ecomplexity_muxRel_le`,
  `Cslib.Communication.exists_sub_clog_le_ecomplexity_muxRel`,
  `Cslib.Communication.ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_kwMuxCompose`,
  `Cslib.Communication.ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective`,
  `Cslib.Communication.max_formulaDepth_muxRel_le_ecomplexity_kwMuxCompose`,
  `Cslib.Communication.muxIterLang_mem_P`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakMuxKRW`: tight multiplexor bounds,
  elementary `max(D(f), CC(MuxRel n))` composition envelope, and Meir's completeness reduction
  to `P ⊄ NC¹` [Meir2020].
* `Cslib.Communication.hdSilentComplexity_le_ecomplexity`,
  `Cslib.Communication.ecomplexity_le_three_mul_hdSilentComplexity`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakHDSilentKRW`,
  `Cslib.Communication.hdSilentComplexity_kwParity_three_pow_le`: half-duplex factor-3 sandwich,
  conditional separation, and exact `2 * r`-round ternary parity protocol
  [HooverImpagliazzoMihajlinSmal2018].
* `Cslib.Communication.phdComplexity_le_of_forall_ecomplexity_le`,
  `Cslib.Communication.card_le_coverNumberFun_ne`,
  `Cslib.Communication.two_pow_le_coverNumberFun_ne_truthTable`: partially half-duplex
  uniformization and nondeterministic hardness of non-equality on truth tables [MihajlinSmal2021].
* `Cslib.Communication.formulaDepth_comp_add`,
  `Cslib.Communication.formulaDepth_le_formulaDepth_xorComposeFn`,
  `Cslib.Communication.ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn`,
  `Cslib.Communication.iterXorKrwLang_mem_P`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakXORKRW`,
  `Cslib.Communication.ecomplexity_urXorFuncCompose_le_krwURFuncCompose`: XOR-shift depth
  invariance, unshared `f ⊞ g` KW equivalence, `WeakXORKRWConjecture → P ⊄ NC¹`, and
  `U_n ⊞ KW_g` reduction to `U_n ⋄_{KRW} KW_G` [MihajlinSmal2021].
* `Cslib.Communication.one_le_of_krwConjecture_witness`: unconditional `c ≥ 1` lower bound on
  `KRWConjecture`'s additive slack.

## References

* [K. Hoover, R. Impagliazzo, I. Mihajlin, and A. V. Smal, *Half-Duplex Communication
  Complexity*][HooverImpagliazzoMihajlinSmal2018]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

private theorem sq_le_two_pow_of_four_le_local : ∀ {t : ℕ}, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    calc (d + 1) ^ 2 ≤ 2 * d ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by rw [pow_succ']

private theorem depthWith_binaryCost_const_eq_zero {m : ℕ} (b : Bool) :
    (Cslib.Circuits.Formula.const (n := m) b :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature m).depthWith binaryCost = 0 := by
  simp only [Cslib.Circuits.Formula.const, Cslib.Circuits.Formula.depthWith_gate,
    binaryCost_const, Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, add_zero]

private theorem depthWith_bind_le_of_eq_zero {σ : Cslib.Circuits.Signature} {n k : ℕ}
    (cost : σ.Op → ℕ) (F : Cslib.Circuits.Formula σ n)
    {s : Fin n → Cslib.Circuits.Formula σ k} (hs : ∀ i, (s i).depthWith cost = 0) :
    (F.bind s).depthWith cost ≤ F.depthWith cost := by
  induction F with
  | input i => simp only [Cslib.Circuits.Formula.input_bind, Cslib.Circuits.Formula.depthWith_input,
      hs i, le_rfl]
  | gate op args ih =>
      rw [Cslib.Circuits.Formula.gate_bind, Cslib.Circuits.Formula.depthWith_gate,
        Cslib.Circuits.Formula.depthWith_gate]
      exact Nat.add_le_add_right
        (Finset.sup_le fun j _ => (ih j).trans
          (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j))) _

private theorem formulaDepth_le_of_literal_sub {n m : ℕ} {f : BooleanFunction m}
    {g : BooleanFunction n}
    (s : Fin n → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature m)
    (hs0 : ∀ i, (s i).depthWith binaryCost = 0)
    (heval : ∀ x : BitString m,
      g (fun i => (s i).eval Cslib.Circuits.Boolean.interpretation x) = f x) :
    formulaDepth f ≤ formulaDepth g := by
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth g
  have hcomp : (F.bind s).Computes Cslib.Circuits.Boolean.interpretation f := fun x => by
    rw [Cslib.Circuits.Formula.eval_bind, hF, heval]
  exact (formulaDepth_le hcomp).trans
    ((depthWith_bind_le_of_eq_zero binaryCost F hs0).trans_eq hdF)

private theorem drop_take_ofList_eq_ofFn (w : List Bool) {off len : ℕ}
    (hb : off + len ≤ w.length) :
    (w.drop off).take len =
      List.ofFn (fun i : Fin len => ofList w.length w ⟨off + i.val, by omega⟩) :=
  List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
    fun i hi _ => by
      simp only [List.length_take, List.length_drop] at hi
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, ofList,
        List.getD_eq_getElem _ _ (by omega : off + i < w.length)]

private theorem polyTime_two_pow_of_le_log {f : List Bool → ℕ}
    (hf : ComputableInPolyTime f encBits encUnary)
    (hle : ∀ w : List Bool, f w ≤ Nat.log 2 w.length) :
    ComputableInPolyTime (fun w : List Bool => 2 ^ f w) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp hf)
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits (.const 1)) fun w => by
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · have hf0 : f w = 0 := by have := hle w; rw [h0, Nat.log_zero_right] at this; omega
        rw [hf0, pow_zero]; omega
      · have := (Nat.pow_le_pow_right two_pos (hle w)).trans (Nat.pow_log_le_self 2 (by omega))
        omega

/-- Shared `P encBits` membership engine for threshold-guarded slice languages computed by
`iterateWith` followed by reading bit `0` of an output bit-list projection. -/
private theorem ofSlices_mem_P_of_iteratedHead {Par S : Type}
    (slice : (n : ℕ) → BooleanFunction n) (threshold : ℕ)
    (encP : Par ↪ List Bool) (encS : S ↪ List Bool)
    (par : List Bool → Par) (k : List Bool → ℕ) (init : List Bool → S)
    (step : Par → S → S) (outBits : S → List Bool)
    (hpar : ComputableInPolyTime par encBits encP)
    (hk : ComputableInPolyTime k encBits encUnary)
    (hinit : ComputableInPolyTime init encBits encS)
    (hstep : ComputableInPolyTime (fun q : Par × S => step q.1 q.2) (encProd encP encS) encS)
    (hout : ComputableInPolyTime outBits encS encBits)
    (bound : List Bool → ℕ) (hbound : PolyBounded (fun w => (encBits w).length) bound)
    (hlen : ∀ w i, i ≤ k w → (encS ((step (par w))^[i] (init w))).length ≤ bound w)
    (heq : ∀ w, slice w.length (ofList w.length w) =
      if threshold ≤ w.length then ((outBits ((step (par w))^[k w] (init w)))[0]?).getD false
      else false) :
    (Language.ofSlices slice : Set (List Bool)) ∈ P encBits := by
  refine ofSlices_mem_P ?_
  have hiter := ComputableInPolyTime.iterateWith (step := step) hpar hk hinit hstep
    (bound := bound) hbound hlen
  have hhead := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? (hout.comp hiter) (.const 0)) (.const false)
  have hcond := ComputableInPolyTime.unary_le' (.const threshold) ComputableInPolyTime.length_bits
  have hfn : (fun w : List Bool => slice w.length (ofList w.length w)) = fun w =>
      cond (decide (threshold ≤ w.length))
        (((outBits ((step (par w))^[k w] (init w)))[0]?).getD false)
        false := funext fun w => by
    rw [heq w]; by_cases h : threshold ≤ w.length <;> simp [h]
  rw [hfn]
  exact ComputableInPolyTime.cond' hcond hhead (.const false)

/-- Shared `∉ NC 1` diagonalization refuter from super-logarithmic depth amplification: if for
every threshold `M` there exist `n, K : ℕ` and `S : ℝ` with `M < S`, `M < K`,
`log₂ n + 1 ≤ β * S`, and `K * (α * S - c) ≤ formulaDepth (L.slice n)`, then `L ∉ NC 1`. -/
private theorem notMem_NC_one_of_depth_amplification (L : Language Bool)
    {α β c : ℝ} (hα : 0 < α)
    (hamp : ∀ M : ℕ, ∃ (n K : ℕ) (S : ℝ),
      (M : ℝ) < S ∧ (M : ℝ) < (K : ℝ) ∧
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ β * S ∧
      (K : ℝ) * (α * S - c) ≤ (formulaDepth (L.slice n) : ℝ)) :
    L ∉ NC 1 := by
  intro hmem
  obtain ⟨C, hC⟩ := mem_NC_one_iff_formulaDepth_le.1 hmem
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 * max c 0) / α)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2 * β * (C : ℝ)) / α)
  obtain ⟨n, K, S, hSM, hKM, hlog, hfd⟩ := hamp (max M₁ M₂)
  have hM₁_lt : (M₁ : ℝ) < S := lt_of_le_of_lt (by exact_mod_cast le_max_left M₁ M₂) hSM
  have hM₂_lt : (M₂ : ℝ) < (K : ℝ) := lt_of_le_of_lt (by exact_mod_cast le_max_right M₁ M₂) hKM
  have hS_pos : 0 < S := lt_of_le_of_lt (Nat.cast_nonneg _) hM₁_lt
  have hc_le : c ≤ (α / 2) * S := by
    have h1 : 2 * max c 0 < (M₁ : ℝ) * α := (div_lt_iff₀ hα).1 hM₁
    have h2 : (M₁ : ℝ) * α < S * α := mul_lt_mul_of_pos_right hM₁_lt hα
    linarith [le_max_left c 0]
  have hcoeff : β * (C : ℝ) < (K : ℝ) * (α / 2) := by
    have h1 : 2 * β * (C : ℝ) < (M₂ : ℝ) * α := (div_lt_iff₀ hα).1 hM₂
    have h2 : (M₂ : ℝ) * α < (K : ℝ) * α := mul_lt_mul_of_pos_right hM₂_lt hα
    linarith
  have hCn : (formulaDepth (L.slice n) : ℝ) ≤ (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hC n
  have hstrict : (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) < (formulaDepth (L.slice n) : ℝ) := by
    calc (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)
        ≤ (C : ℝ) * (β * S) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C)
      _ = (β * (C : ℝ)) * S := by ring
      _ < ((K : ℝ) * (α / 2)) * S := mul_lt_mul_of_pos_right hcoeff hS_pos
      _ = (K : ℝ) * ((α / 2) * S) := by ring
      _ ≤ (K : ℝ) * (α * S - c) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K)
      _ ≤ (formulaDepth (L.slice n) : ℝ) := hfd
  linarith

private theorem ecomplexity_le_of_comap_map {X Y Z X' Y' Z' : Type*}
    {R : X → Y → Z → Prop} {R' : X' → Y' → Z' → Prop}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (fa : X → X') (fb : Y → Y') (g : Z' → Z)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z',
      (fa x ∈ A' → fb y ∈ B' → R' (fa x) (fb y) z') → R x y (g z')) :
    Protocol.ecomplexity R A B ≤ Protocol.ecomplexity R' A' B' :=
  Protocol.le_ecomplexity_iff.mpr fun p hp =>
    (Protocol.ecomplexity_le_depth (p := (p.comap fa fb).map g) fun x hx y hy => by
      simpa only [Protocol.run_map, Protocol.run_comap] using
        h x hx y hy (p.run (fa x) (fb y)) fun hfa hfb => hp _ hfa _ hfb).trans_eq
      (by simp only [Protocol.depth_map, Protocol.depth_comap])

/-! ### Section 1: Or Meir (CC 2020) Multiplexor Relation & `WeakMuxKRWConjecture → P ⊄ NC¹` -/

section Multiplexor

/-- **Multiplexor Karchmer–Wigderson relation `MuxRel n`** [Meir2020]: Alice holds `(T, x)` and Bob
holds `(T', y)`. Under the promise `T = T'`, `tableFn n T x = true`, and `tableFn n T' y = false`,
they must output a coordinate `j : Fin n` where `x j ≠ y j`. -/
def MuxRel (n : ℕ) (a b : BitString (2 ^ n) × BitString n) (j : Fin n) : Prop :=
  (a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j

@[simp] theorem muxRel_iff {n : ℕ} {a b : BitString (2 ^ n) × BitString n} {j : Fin n} :
    MuxRel n a b j ↔
      ((a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Constructive depth upper bound for `MuxRel n` (`1 ≤ n`): ignore `T, T'` and solve
`UniversalRel (Fin n)` on `(x, y)` in at most `n - 1 + Nat.clog 2 n` bits. -/
theorem ecomplexity_muxRel_le {n : ℕ} (hn : 1 ≤ n) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤ ((n - 1 + Nat.clog 2 n : ℕ) : ℕ∞) := by
  let q : Protocol (BitString (2 ^ n) × BitString n) (BitString (2 ^ n) × BitString n) (Fin n) :=
    (universalRelUpperProtocol n hn).comap Prod.snd Prod.snd
  have hq : q.Solves (MuxRel n) Set.univ Set.univ := by
    intro a _ b _
    rw [muxRel_iff]
    rintro ⟨hT, ha, hb⟩
    have hne : a.2 ≠ b.2 := fun heq => by
      rw [hT, heq] at ha
      exact Bool.noConfusion (ha.symm.trans hb)
    simpa only [q, Protocol.run_comap] using
      (universalRel_iff.mp (solves_universalRelUpperProtocol hn a.2 (Set.mem_univ _)
        b.2 (Set.mem_univ _))) hne
  refine (Protocol.ecomplexity_le_depth hq).trans ?_
  exact_mod_cast (Protocol.depth_comap (Prod.snd : BitString (2 ^ n) × BitString n → BitString n)
    Prod.snd _).trans_le (depth_universalRelUpperProtocol_le hn)

/-- Fixing `T = T' = tableOfFn g` embeds `KW_g` directly into `MuxRel n`, so
`formulaDepth g ≤ CC(MuxRel n)` for every `g : BooleanFunction n` (`1 ≤ n`). -/
theorem formulaDepth_le_ecomplexity_muxRel {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (MuxRel n) Set.univ Set.univ := by
  have : NeZero n := ⟨by omega⟩
  rw [formulaDepth_eq_ecomplexity g]
  exact ecomplexity_le_of_comap_map
    (fun x => (tableOfFn g, x)) (fun y => (tableOfFn g, y)) id fun x hx y hy z hz =>
      (muxRel_iff.mp (hz trivial trivial))
        ⟨rfl, by rw [tableFn_tableOfFn]; exact hx, by rw [tableFn_tableOfFn]; exact hy⟩

/-- Shannon lower bound for `MuxRel n`: for all sufficiently large `n`,
`n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n)`. -/
theorem exists_sub_clog_le_ecomplexity_muxRel :
    ∃ M₀ : ℕ, ∀ n ≥ M₀,
      ((n - Nat.clog 2 (3 * n) : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (MuxRel n) Set.univ Set.univ := by
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  refine ⟨max M₀ 1, fun n hn => ?_⟩
  obtain ⟨g, hg⟩ := hM₀ n ((le_max_left M₀ 1).trans hn)
  have hle : n - Nat.clog 2 (3 * n) ≤ formulaDepth g := by omega
  exact (Nat.cast_le.mpr hle).trans (formulaDepth_le_ecomplexity_muxRel
    ((le_max_right M₀ 1).trans hn) g)

/-- **Shared-table multiplexor composition `KWMuxCompose f n` (`KW_f ⋄_{KRW} MuxRel n`)**
[Meir2020]: Alice holds `(T, X)` and Bob holds `(T', Y)`. Under `T = T'`,
`f (i ↦ tableFn n T (X i)) = true`, and `f (i ↦ tableFn n T' (Y i)) = false`, they must output
`(i, j)` with `DiffersAt (X i) (Y i) j`. -/
def KWMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ)
    (a b : BitString (2 ^ n) × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
    f (fun i => tableFn n b.1 (b.2 i)) = false) →
    DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem kwMuxCompose_iff {m : ℕ} {f : BooleanFunction m} {n : ℕ}
    {a b : BitString (2 ^ n) × (Fin m → BitString n)} {out : Fin m × Fin n} :
    KWMuxCompose f n a b out ↔
      ((a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
        f (fun i => tableFn n b.1 (b.2 i)) = false) →
        DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

/-- Boolean function `sharedMuxCompose f n : BooleanFunction (2 ^ n + m * n)` reading a `2 ^ n`-bit
truth table `T` followed by `m` blocks of `n` bits `X` and evaluating
`f (fun i => tableFn n T (block X i))`. -/
@[expose] def sharedMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ) :
    BooleanFunction (2 ^ n + m * n) :=
  fun w =>
    let T : BitString (2 ^ n) := fun k => w ⟨k.val, by omega⟩
    let X : BitString (m * n) := fun k => w ⟨2 ^ n + k.val, by omega⟩
    f fun i => tableFn n T (BitString.block X i)

/-- Every protocol for `KWMuxCompose f n` reduces to `formulaDepth (sharedMuxCompose f n)`:
restricting the KW protocol of `sharedMuxCompose f n` to equal truth tables `T = T'` forces the
differing bit to lie inside the `m * n`-bit block vector `X`. -/
theorem ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (f : BooleanFunction m) :
    Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ ≤
      (formulaDepth (sharedMuxCompose f n) : ℕ∞) := by
  have hpos : 0 < 2 ^ n + m * n := by have := Nat.one_le_two_pow (n := n); omega
  have : NeZero (2 ^ n + m * n) := ⟨Nat.ne_of_gt hpos⟩
  rw [formulaDepth_eq_ecomplexity (sharedMuxCompose f n)]
  let embed (a : BitString (2 ^ n) × (Fin m → BitString n)) : BitString (2 ^ n + m * n) :=
    fun k =>
      if hk : k.val < 2 ^ n then a.1 ⟨k.val, hk⟩
      else blocksEquiv.symm a.2 ⟨k.val - 2 ^ n, by omega⟩
  let decode (k : Fin (2 ^ n + m * n)) : Fin m × Fin n :=
    if hk : k.val < 2 ^ n then (⟨0, hm⟩, ⟨0, hn⟩)
    else finProdFinEquiv.symm ⟨k.val - 2 ^ n, by omega⟩
  have heval (a : BitString (2 ^ n) × (Fin m → BitString n)) :
      sharedMuxCompose f n (embed a) = f (fun i => tableFn n a.1 (a.2 i)) := by
    dsimp only [sharedMuxCompose]
    congr 1
    funext i
    have hT : (fun k : Fin (2 ^ n) => embed a ⟨k.val, by omega⟩) = a.1 := by
      funext k
      dsimp only [embed]
      simp only [k.isLt, ↓reduceDIte]
    have hX : (fun k : Fin (m * n) => embed a ⟨2 ^ n + k.val, by omega⟩) =
        blocksEquiv.symm a.2 := by
      funext k
      dsimp only [embed]
      have hge : ¬ (2 ^ n + k.val < 2 ^ n) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hT, hX, congrFun (block_blocksEquiv_symm a.2) i]
  refine ecomplexity_le_of_comap_map embed embed decode fun a _ b _ k hk => ?_
  rw [kwMuxCompose_iff]
  rintro ⟨hT, ha, hb⟩
  have hdiff : embed a k ≠ embed b k := hk ((heval a).trans ha) ((heval b).trans hb)
  simp only [decode, differsAt_iff]
  dsimp only [embed] at hdiff
  split_ifs at hdiff ⊢ with hlt
  · exact absurd (congrFun hT _) hdiff
  · simpa only [blocksEquiv_symm_apply] using hdiff

/-- Fixing `T = T' = tableOfFn g` embeds `KW_{f ⋄ g}` directly into `KWMuxCompose f n`. -/
theorem formulaDepth_blockCompose_le_ecomplexity_kwMuxCompose {m n : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n) :
    (formulaDepth (f ⋄ g) : ℕ∞) ≤
      Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos (m * n) with hmn | hmn
  · have hcomp : (Cslib.Circuits.Formula.const ((f ⋄ g) (fun i => Fin.elim0 (hmn ▸ i))) :
        Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (m * n)).Computes
        Cslib.Circuits.Boolean.interpretation (f ⋄ g) := fun x => by
      simp only [Cslib.Circuits.Formula.eval_const]
      congr 1; funext i; exact Fin.elim0 (hmn ▸ i)
    have h0 : formulaDepth (f ⋄ g) = 0 :=
      Nat.eq_zero_of_le_zero ((formulaDepth_le hcomp).trans (by simp))
    rw [h0]; exact bot_le
  have : NeZero (m * n) := ⟨Nat.ne_of_gt hmn⟩
  rw [formulaDepth_eq_ecomplexity (f ⋄ g)]
  exact ecomplexity_le_of_comap_map
    (fun x => (tableOfFn g, BitString.block x)) (fun y => (tableOfFn g, BitString.block y))
    finProdFinEquiv fun x hx y hy _ hres =>
      (kwMuxCompose_iff.mp (hres trivial trivial))
        ⟨rfl, by simp only [tableFn_tableOfFn, ← blockCompose_apply]; exact hx,
          by simp only [tableFn_tableOfFn, ← blockCompose_apply]; exact hy⟩

/-- **Direct outer-function embedding for `KWMuxCompose f n`**: for every `1 ≤ m`, `1 ≤ n`, and
`f : BooleanFunction m`, `formulaDepth f ≤ CC(KWMuxCompose f n)` by fixing `T` to the first-bit
projection and repeating each outer bit across its `n`-bit block. -/
theorem formulaDepth_le_ecomplexity_kwMuxCompose {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : BooleanFunction m) :
    (formulaDepth f : ℕ∞) ≤ Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  have : NeZero m := ⟨by omega⟩
  rw [formulaDepth_eq_ecomplexity f]
  let T : BitString (2 ^ n) := tableOfFn fun z : BitString n => z ⟨0, hn⟩
  exact ecomplexity_le_of_comap_map
    (fun u => (T, fun i _ => u i)) (fun v => (T, fun i _ => v i)) Prod.fst fun u hu v hv _ hres =>
      (kwMuxCompose_iff.mp (hres trivial trivial))
        ⟨rfl, by simp only [T, tableFn_tableOfFn]; exact hu,
          by simp only [T, tableFn_tableOfFn]; exact hv⟩

private theorem exists_sensitive_edge_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Function.Surjective f) :
    ∃ (u₀ v₀ : BitString m) (i₀ : Fin m),
      f u₀ = true ∧ f v₀ = false ∧ ∀ i : Fin m, i ≠ i₀ → u₀ i = v₀ i := by
  obtain ⟨a, ha⟩ := hf true
  obtain ⟨b, hb⟩ := hf false
  let h : ℕ → BitString m := fun k i => if i.val < k then b i else a i
  have h0 : f (h 0) = true := by
    have heq : h 0 = a := funext fun i => by simp only [h, Nat.not_lt_zero, ↓reduceIte]
    rw [heq, ha]
  have hm : f (h m) = false := by
    have heq : h m = b := funext fun i => by simp only [h, i.isLt, ↓reduceIte]
    rw [heq, hb]
  have hstep : ∃ k < m, f (h k) = true ∧ f (h (k + 1)) = false := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k ≤ m, f (h k) = true := by
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hkt : f (h k) = true := ih (by omega)
        have hne : f (h (k + 1)) ≠ false := hnone k (by omega) hkt
        cases hval : f (h (k + 1))
        · exact absurd hval hne
        · rfl
    exact Bool.noConfusion ((hall m le_rfl).symm.trans hm)
  obtain ⟨k, hk, hkt, hkf⟩ := hstep
  refine ⟨h k, h (k + 1), ⟨k, hk⟩, hkt, hkf, fun i hi => ?_⟩
  have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
  dsimp only [h]
  by_cases hlt : i.val < k
  · have hlt' : i.val < k + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]
  · have hlt' : ¬ i.val < k + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]

/-- **Inner multiplexor embedding for `KWMuxCompose f n`**: for every surjective
`f : BooleanFunction m` and every `n : ℕ`, `CC(MuxRel n) ≤ CC(KWMuxCompose f n)` via a sensitive
edge `(u₀, v₀, i₀)` of `f`, placing the `MuxRel n` inputs in block `i₀` and filling all blocks
`i ≠ i₀` identically for both players from the shared truth table. -/
theorem ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤
      Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  classical
  obtain ⟨u₀, v₀, i₀, hu₀, hv₀, hagree⟩ := exists_sensitive_edge_of_surjective hf
  have hu₀_ne : u₀ i₀ ≠ v₀ i₀ := by
    intro heq
    have huv : u₀ = v₀ := funext fun i => by
      by_cases hi : i = i₀
      · subst hi; exact heq
      · exact hagree i hi
    exact Bool.noConfusion (hu₀.symm.trans (huv ▸ hv₀))
  let flipT : BitString (2 ^ n) → BitString (2 ^ n) :=
    if u₀ i₀ then id else fun T k => !T k
  have hflip_eval : ∀ (T : BitString (2 ^ n)) (w : BitString n),
      tableFn n (flipT T) w = if u₀ i₀ then tableFn n T w else !tableFn n T w := by
    intro T w
    cases h : u₀ i₀ <;> simp only [flipT, h, ↓reduceIte, id_eq, Bool.false_eq_true, tableFn]
  let pick : BitString (2 ^ n) → Bool → BitString n := fun T b =>
    if h : ∃ w : BitString n, tableFn n T w = b then Classical.choose h else fun _ => false
  have hpick : ∀ (T : BitString (2 ^ n)) (b : Bool),
      (∃ w : BitString n, tableFn n T w = b) → tableFn n T (pick T b) = b := by
    intro T b hex
    simp only [pick, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let embedA : BitString (2 ^ n) × BitString n → BitString (2 ^ n) × (Fin m → BitString n) :=
    fun a => (flipT a.1, fun i => if i = i₀ then a.2 else pick (flipT a.1) (u₀ i))
  let embedB : BitString (2 ^ n) × BitString n → BitString (2 ^ n) × (Fin m → BitString n) :=
    fun b => (flipT b.1, fun i => if i = i₀ then b.2 else pick (flipT b.1) (v₀ i))
  refine ecomplexity_le_of_comap_map embedA embedB Prod.snd fun a _ b _ out hout => ?_
  rw [muxRel_iff]
  rintro ⟨hT, ha, hb⟩
  have hT' : flipT a.1 = flipT b.1 := congrArg flipT hT
  have hA_i0 : tableFn n (flipT a.1) a.2 = u₀ i₀ := by rw [hflip_eval, ha]; cases u₀ i₀ <;> rfl
  have hB_i0 : tableFn n (flipT b.1) b.2 = v₀ i₀ := by
    rw [hflip_eval, hb]; revert hu₀_ne; cases u₀ i₀ <;> cases v₀ i₀ <;> decide
  have hex : ∀ c : Bool, ∃ w : BitString n, tableFn n (flipT a.1) w = c := fun c => by
    by_cases hc : c = u₀ i₀
    · exact ⟨a.2, hc ▸ hA_i0⟩
    · have hcv : c = v₀ i₀ := by
        revert hc hu₀_ne; cases c <;> cases u₀ i₀ <;> cases v₀ i₀ <;> decide
      exact ⟨b.2, hT' ▸ hcv ▸ hB_i0⟩
  have hfA : f (fun i => tableFn n (embedA a).1 ((embedA a).2 i)) = true := by
    have heq : (fun i => tableFn n (embedA a).1 ((embedA a).2 i)) = u₀ := funext fun i => by
      dsimp only [embedA]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hA_i0]
      · simp only [hi, ↓reduceIte]; exact hpick (flipT a.1) (u₀ i) (hex (u₀ i))
    rw [heq, hu₀]
  have hfB : f (fun i => tableFn n (embedB b).1 ((embedB b).2 i)) = false := by
    have heq : (fun i => tableFn n (embedB b).1 ((embedB b).2 i)) = v₀ := funext fun i => by
      dsimp only [embedB]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hB_i0]
      · simp only [hi, ↓reduceIte]; exact hpick (flipT b.1) (v₀ i) (hT' ▸ hex (v₀ i))
    rw [heq, hv₀]
  have hres := kwMuxCompose_iff.mp (hout trivial trivial) ⟨hT', hfA, hfB⟩
  have hi0 : out.1 = i₀ := by
    by_contra hne
    have hsame : (embedA a).2 out.1 = (embedB b).2 out.1 := by
      simp only [embedA, embedB, hne, ↓reduceIte, hT', hagree out.1 hne]
    exact (differsAt_iff.mp hres) (congrFun hsame out.2)
  simpa only [embedA, embedB, hi0, ↓reduceIte] using hres

/-- **Elementary outer/inner envelope for `KWMuxCompose f n`**: combining
`formulaDepth_le_ecomplexity_kwMuxCompose` and
`ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective` yields
`max (formulaDepth f) (CC(MuxRel n)) ≤ CC(KWMuxCompose f n)` for all `1 ≤ m`, `1 ≤ n`, and
surjective `f : BooleanFunction m`. (Together with `exists_sub_clog_le_ecomplexity_muxRel`, this
elementary envelope already dominates `D(f) / 4 + 2 * s - O(1)` at `n = 2 ^ s` with no
parity-shrinkage input.) -/
theorem max_formulaDepth_muxRel_le_ecomplexity_kwMuxCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    max (formulaDepth f : ℕ∞) (Protocol.ecomplexity (MuxRel n) Set.univ Set.univ) ≤
      Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ :=
  max_le (formulaDepth_le_ecomplexity_kwMuxCompose hm hn f)
    (ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective hf)

/-- **Weak multiplexor KRW composition conjecture** [Meir2020]: there exist `ε > 0` and `c : ℝ`
such that for all surjective `f : BooleanFunction m` (`1 ≤ m`) and `1 ≤ n`,
`formulaDepth f + ε * n ≤ CC(KW_f ⋄_{KRW} MuxRel n) + c`.
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakMuxKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m n : ℕ} (f : BooleanFunction m),
    1 ≤ m → 1 ≤ n → Function.Surjective f →
    (formulaDepth f : ℝ) + ε * (n : ℝ) ≤
      ((Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ).toNat : ℝ) + c

/-- Input arity of `k`-fold iterated shared-table multiplexor composition at block width `m`. -/
@[expose] def muxIterArity (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ m + muxIterArity m k * m

@[simp] theorem muxIterArity_zero (m : ℕ) : muxIterArity m 0 = 1 := rfl

@[simp] theorem muxIterArity_succ (m k : ℕ) :
    muxIterArity m (k + 1) = 2 ^ m + muxIterArity m k * m := rfl

private theorem one_le_muxIterArity (m k : ℕ) : 1 ≤ muxIterArity m k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    rw [muxIterArity_succ]
    have := Nat.one_le_two_pow (n := m)
    omega

/-- `k`-fold iterated shared-table multiplexor composition `muxIterFn m k`. -/
@[expose] def muxIterFn (m : ℕ) : (k : ℕ) → BooleanFunction (muxIterArity m k)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => sharedMuxCompose (muxIterFn m k) m

private theorem muxIterArity_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := by
  have haux : ∀ k ≥ 1, muxIterArity m k + 2 ^ m ≤ 2 * m ^ k * 2 ^ m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [muxIterArity_succ, muxIterArity_zero, one_mul, pow_one]
      have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      have h3 : 3 ≤ 2 * m := by omega
      nlinarith
    | succ k hk ih =>
      rw [muxIterArity_succ, pow_succ]
      have hstep : 2 ^ m + muxIterArity m k * m + 2 ^ m ≤ (muxIterArity m k + 2 ^ m) * m := by
        nlinarith [Nat.one_le_two_pow (n := m)]
      calc 2 ^ m + muxIterArity m k * m + 2 ^ m
          ≤ (muxIterArity m k + 2 ^ m) * m := hstep
        _ ≤ (2 * m ^ k * 2 ^ m) * m := Nat.mul_le_mul_right m ih
        _ = 2 * (m ^ k * m) * 2 ^ m := by ring
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [muxIterArity_zero, pow_zero, mul_one]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · exact (Nat.le_add_right _ _).trans (haux k hk)

/-- Block arity `m(n) = ⌊log₂ n⌋ / 2` for `muxIterLang`. -/
@[expose] def muxIterBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 2

/-- Iteration depth `k(n) = ⌊m(n) / (2 * (⌈log₂ m(n)⌉ + 1))⌋` for `muxIterLang`. -/
@[expose] def muxIterDepthParam (n : ℕ) : ℕ :=
  muxIterBlockSize n / (2 * (Nat.clog 2 (muxIterBlockSize n) + 1))

theorem muxIterArity_le_input {n : ℕ} (hn : 16 ≤ n) :
    muxIterArity (muxIterBlockSize n) (muxIterDepthParam n) ≤ n := by
  set m := muxIterBlockSize n
  set k := muxIterDepthParam n
  have hlog4 : 4 ≤ Nat.log 2 n := by
    have : 2 ^ 4 ≤ n := by omega
    exact Nat.le_log_of_pow_le one_lt_two this
  have hm2 : 2 ≤ m := by
    change 2 ≤ Nat.log 2 n / 2
    omega
  have hmk_le : 2 * m ^ k ≤ 2 ^ m := by
    have hm_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
    have hmul : 2 * (Nat.clog 2 m * k) ≤ m := by
      have h1 : (2 * (Nat.clog 2 m + 1)) * k ≤ m := Nat.mul_div_le m _
      nlinarith
    have hpow1 : m ^ k ≤ 2 ^ (Nat.clog 2 m * k) := by
      calc m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left hm_pow k
        _ = 2 ^ (Nat.clog 2 m * k) := (pow_mul 2 _ _).symm
    have hexp : 1 + Nat.clog 2 m * k ≤ m := by omega
    calc 2 * m ^ k ≤ 2 * 2 ^ (Nat.clog 2 m * k) := Nat.mul_le_mul_left 2 hpow1
      _ = 2 ^ (1 + Nat.clog 2 m * k) := by rw [pow_add, pow_one]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hexp
  have h2m_le : 2 ^ (2 * m) ≤ n := by
    have h2mle : 2 * m ≤ Nat.log 2 n := by
      change 2 * (Nat.log 2 n / 2) ≤ Nat.log 2 n
      omega
    exact (Nat.pow_le_pow_right two_pos h2mle).trans (Nat.pow_log_le_self 2 (by omega))
  calc muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := muxIterArity_le hm2 k
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hmk_le
    _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ n := h2m_le

/-- Slice `n` of the explicit iterated shared-table multiplexor language `muxIterLang`. -/
@[expose] def muxIterSlice (n : ℕ) : BooleanFunction n :=
  if hn : 16 ≤ n then
    let m := muxIterBlockSize n
    let k := muxIterDepthParam n
    have hb : muxIterArity m k ≤ n := muxIterArity_le_input hn
    fun w => muxIterFn m k fun i => w ⟨i.val, by omega⟩
  else
    fun _ => false

/-- Explicit polynomial-time iterated shared-table multiplexor language
`Language.ofSlices muxIterSlice` [Meir2020]. -/
@[expose] def muxIterLang : Language Bool :=
  Language.ofSlices muxIterSlice

/-- One bottom-up shared-table multiplexor evaluation step on raw bit lists. -/
private def muxIterListStep (m twoPowM : ℕ) (cur : List Bool) : List Bool :=
  let tbl := cur.take twoPowM
  let body := cur.drop twoPowM
  (listRows (body.length / m) m body).map fun row =>
    (tbl[boundedBinaryValue tbl.length row]?).getD false

private theorem length_muxIterListStep_le (m twoPowM : ℕ) (cur : List Bool) :
    (muxIterListStep m twoPowM cur).length ≤ cur.length := by
  simp only [muxIterListStep, List.length_map, length_listRows, List.length_drop]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

private theorem length_iterate_muxIterListStep_le (m twoPowM : ℕ) (cur : List Bool) :
    ∀ i : ℕ, ((muxIterListStep m twoPowM)^[i] cur).length ≤ cur.length
  | 0 => le_rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (length_muxIterListStep_le m twoPowM _).trans
        (length_iterate_muxIterListStep_le m twoPowM cur i)

private theorem muxIterListStep_ofFn {m j : ℕ} (hm : 0 < m)
    (x : BitString (muxIterArity m (j + 1))) :
    muxIterListStep m (2 ^ m) (List.ofFn x) =
      List.ofFn fun i : Fin (muxIterArity m j) =>
        tableFn m (fun k : Fin (2 ^ m) => x ⟨k.val, by simp only [muxIterArity_succ]; omega⟩)
          (BitString.block (fun k : Fin (muxIterArity m j * m) =>
            x ⟨2 ^ m + k.val, by simp only [muxIterArity_succ]; omega⟩) i) := by
  let T : BitString (2 ^ m) := fun k => x ⟨k.val, by simp only [muxIterArity_succ]; omega⟩
  let X : BitString (muxIterArity m j * m) :=
    fun k => x ⟨2 ^ m + k.val, by simp only [muxIterArity_succ]; omega⟩
  have htake : (List.ofFn x).take (2 ^ m) = List.ofFn T := List.ext_getElem
    (by
      rw [List.length_take, List.length_ofFn, List.length_ofFn, muxIterArity_succ]
      exact Nat.min_eq_left (Nat.le_add_right _ _))
    fun i hi _ => by
      simp only [List.getElem_take, List.getElem_ofFn, T]
  have hdrop : (List.ofFn x).drop (2 ^ m) = List.ofFn X := List.ext_getElem
    (by
      rw [List.length_drop, List.length_ofFn, List.length_ofFn, muxIterArity_succ]
      exact Nat.add_sub_cancel_left _ _)
    fun i hi _ => by
      simp only [List.getElem_drop, List.getElem_ofFn, X]
  dsimp only [muxIterListStep]
  rw [htake, hdrop]
  have hdiv : (List.ofFn X).length / m = muxIterArity m j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [hdiv, listRows_ofFn (k := muxIterArity m j) (m := m) X, List.map_ofFn]
  congr 1
  funext i
  dsimp only [Function.comp_def, tableFn]
  have hlt : binaryValue (List.ofFn (BitString.block X i)) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (BitString.block X i))
  have hbd : boundedBinaryValue (List.ofFn T).length (List.ofFn (BitString.block X i)) =
      binaryValue (List.ofFn (BitString.block X i)) := by
    rw [boundedBinaryValue_eq, List.length_ofFn, Nat.min_eq_right hlt.le]
  rw [hbd, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some,
    List.getElem_ofFn]

private theorem iterate_muxIterListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (x : BitString (muxIterArity m k)),
      (muxIterListStep m (2 ^ m))^[k] (List.ofFn x) = [muxIterFn m k x]
  | 0, x => by
      simp only [Function.iterate_zero, id_eq, muxIterFn]
      refine List.ext_getElem ?_ fun i hi _ => ?_
      · exact (List.length_ofFn).trans (muxIterArity_zero m)
      · have hi0 : i = 0 := by rw [List.length_ofFn, muxIterArity_zero] at hi; omega
        subst hi0
        rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply, muxIterListStep_ofFn hm x]
      exact iterate_muxIterListStep_ofFn hm k _

private theorem muxIterSlice_ofList (w : List Bool) :
    muxIterSlice w.length (ofList w.length w) =
      let m := muxIterBlockSize w.length
      let k := muxIterDepthParam w.length
      if 16 ≤ w.length then
        (((muxIterListStep m (2 ^ m))^[k] (w.take (muxIterArity m k)))[0]?).getD false
      else false := by
  dsimp only
  by_cases hn : 16 ≤ w.length
  · simp only [muxIterSlice, hn, ↓reduceDIte, ↓reduceIte]
    set m := muxIterBlockSize w.length
    set k := muxIterDepthParam w.length
    have hb : muxIterArity m k ≤ w.length := muxIterArity_le_input hn
    have hmpos : 0 < m := by
      have hlog4 : 4 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le one_lt_two (by omega)
      change 0 < Nat.log 2 w.length / 2; omega
    have hx := drop_take_ofList_eq_ofFn w (off := 0) (len := muxIterArity m k) (by omega)
    simp only [List.drop_zero, zero_add] at hx
    rw [hx, iterate_muxIterListStep_ofFn hmpos k]; rfl
  · simp only [muxIterSlice, hn, ↓reduceDIte, ↓reduceIte]

/-- **Machine-checked polynomial-time uniformity (`muxIterLang ∈ P encBits`)**: `muxIterLang` is
decided in polynomial time on canonical multi-tape Turing machines. -/
theorem muxIterLang_mem_P : (muxIterLang : Set (List Bool)) ∈ P encBits := by
  have hlen := ComputableInPolyTime.length_bits
  have hlog : ComputableInPolyTime (fun w : List Bool => Nat.log 2 w.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp hlen
  have hm : ComputableInPolyTime (fun w : List Bool => muxIterBlockSize w.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_div' hlog (.const 2)
  have hden : ComputableInPolyTime
      (fun w : List Bool => 2 * (Nat.clog 2 (muxIterBlockSize w.length) + 1))
      encBits encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_clog_const 2).comp hm)
        (.const 1))
  have hk : ComputableInPolyTime (fun w : List Bool => muxIterDepthParam w.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_div' hm hden
  have hcap := ComputableInPolyTime.unary_add' hlen (.const 1)
  have htwoPow : ComputableInPolyTime
      (fun w : List Bool => 2 ^ muxIterBlockSize w.length) encBits encUnary :=
    polyTime_two_pow_of_le_log hm fun _ => Nat.div_le_self _ _
  let arStep (p : (ℕ × ℕ) × ℕ) (acc : ℕ) : ℕ := min p.2 (p.1.2 + acc * p.1.1)
  have hpar : ComputableInPolyTime
      (fun w : List Bool => (muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length))
      encBits (encProd encUnary encUnary) :=
    ComputableInPolyTime.pair hm htwoPow
  have hparAr : ComputableInPolyTime
      (fun w : List Bool => ((muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length),
        w.length + 1))
      encBits (encProd (encProd encUnary encUnary) encUnary) :=
    ComputableInPolyTime.pair hpar hcap
  let encArIn : ((ℕ × ℕ) × ℕ) × ℕ ↪ List Bool :=
    encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
  have harStep : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => arStep q.1 q.2)
      encArIn encUnary := by
    have hq1 := ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encUnary) encUnary
    have hq11 := (ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary).comp hq1
    exact ComputableInPolyTime.unary_min.comp
      (ComputableInPolyTime.pair
        ((ComputableInPolyTime.snd (encProd encUnary encUnary) encUnary).comp hq1)
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.snd encUnary encUnary).comp hq11)
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.snd (encProd (encProd encUnary encUnary) encUnary) encUnary)
            ((ComputableInPolyTime.fst encUnary encUnary).comp hq11))))
  have harCap : ComputableInPolyTime
      (fun w : List Bool =>
        (arStep ((muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length), w.length + 1))^[
          muxIterDepthParam w.length] 1)
      encBits encUnary :=
    ComputableInPolyTime.iterateWith (step := arStep) hparAr
      hk (.const 1) harStep (bound := fun w => w.length + 1)
      (by simpa only [encUnary_apply, List.length_replicate] using hcap.polyBounded)
      fun w i _ => by
        simp only [encUnary_apply, List.length_replicate]
        cases i with
        | zero => simp only [Function.iterate_zero, id_eq]; omega
        | succ _ => rw [Function.iterate_succ_apply']; exact Nat.min_le_left _ _
  have har_eq (w : List Bool) (hn : 16 ≤ w.length) :
      (arStep ((muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length), w.length + 1))^[
        muxIterDepthParam w.length] 1 =
        muxIterArity (muxIterBlockSize w.length) (muxIterDepthParam w.length) := by
    have hb := muxIterArity_le_input hn
    have hlog4 : 4 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le one_lt_two (by omega)
    have hm1 : 1 ≤ muxIterBlockSize w.length := by change 1 ≤ Nat.log 2 w.length / 2; omega
    have hmono : ∀ j ≤ muxIterDepthParam w.length,
        muxIterArity (muxIterBlockSize w.length) j ≤ w.length + 1 := fun j hj => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hle_k : muxIterArity (muxIterBlockSize w.length) j ≤
          muxIterArity (muxIterBlockSize w.length) (j + d) := by
        clear hd hj
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          rw [← Nat.add_assoc, muxIterArity_succ]
          exact ih.trans ((Nat.le_mul_of_pos_right _ hm1).trans (Nat.le_add_left _ _))
      rw [← hd] at hle_k; omega
    have hind : ∀ j ≤ muxIterDepthParam w.length,
        (arStep ((muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length), w.length + 1))^[j] 1 =
          muxIterArity (muxIterBlockSize w.length) j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [arStep]; rw [← muxIterArity_succ, Nat.min_eq_right (hmono (j + 1) hj)]
    exact hind _ le_rfl
  let encStepIn : (ℕ × ℕ) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encUnary) encBits
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => muxIterListStep p.1.1 p.1.2 p.2)
      encStepIn encBits := by
    have hparP := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
    have hmP := (ComputableInPolyTime.fst encUnary encUnary).comp hparP
    have htP := (ComputableInPolyTime.snd encUnary encUnary).comp hparP
    have hcurP := ComputableInPolyTime.snd (encProd encUnary encUnary) encBits
    have htblP := ComputableInPolyTime.bitsTakeWithInput hcurP htP
    have hbodyP := ComputableInPolyTime.bitsDropWithInput hcurP htP
    have hrows := ComputableInPolyTime.bitsRowsWithInput
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.length_bits.comp hbodyP) hmP)
      hmP hbodyP
    have hlookup : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × List Bool =>
          ((q.1.2.take q.1.1.2)[boundedBinaryValue (q.1.2.take q.1.1.2).length q.2]?).getD false)
        (encProd encStepIn encBits) encBool := by
      have htblQ := htblP.comp (ComputableInPolyTime.fst encStepIn encBits)
      have hidx := ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (ComputableInPolyTime.length_bits.comp htblQ) (ComputableInPolyTime.snd encStepIn encBits)
      exact ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.bitsGetElem? htblQ hidx) (.const false)
    exact ComputableInPolyTime.mapToBitsWithInput hrows hlookup
  exact ofSlices_mem_P_of_iteratedHead muxIterSlice 16 (encProd encUnary encUnary) encBits
    (fun w => (muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length))
    (fun w => muxIterDepthParam w.length)
    (fun w => w.take ((arStep ((muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length),
      w.length + 1))^[muxIterDepthParam w.length] 1))
    (fun p => muxIterListStep p.1 p.2) id hpar hk
    (ComputableInPolyTime.bitsTakeWithInput .id' harCap) hstep .id'
    (fun w => w.length)
    (by simpa only [encUnary_apply, List.length_replicate] using hlen.polyBounded)
    (fun w i _ => by
      simpa only [encBits_apply] using (length_iterate_muxIterListStep_le _ _ _ i).trans
        (by rw [List.length_take]; exact Nat.min_le_right _ _))
    (fun w => by
      rw [muxIterSlice_ofList]; by_cases hn : 16 ≤ w.length <;> simp [hn, har_eq])

/-- Unconditional restriction lower bound:
`formulaDepth (muxIterFn m k) ≤ formulaDepth (muxIterSlice n)`. -/
theorem formulaDepth_muxIterFn_le_muxIterSlice {n : ℕ} (hn : 16 ≤ n) :
    formulaDepth (muxIterFn (muxIterBlockSize n) (muxIterDepthParam n)) ≤
      formulaDepth (muxIterSlice n) := by
  set m := muxIterBlockSize n
  set k := muxIterDepthParam n
  have hb : muxIterArity m k ≤ n := muxIterArity_le_input hn
  refine formulaDepth_le_of_literal_sub
    (fun i : Fin n => if h1 : i.val < muxIterArity m k then
      Cslib.Circuits.Formula.input ⟨i.val, h1⟩ else Cslib.Circuits.Formula.const false)
    (fun i => by
      split_ifs
      · exact rfl
      · exact depthWith_binaryCost_const_eq_zero false)
    fun x => ?_
  simp only [muxIterSlice, hn, ↓reduceDIte]
  congr 1; funext i
  have hi : i.val < muxIterArity m k := i.isLt
  simp only [hi, ↓reduceDIte, Cslib.Circuits.Formula.eval_input]
  rfl

private theorem surjective_sharedMuxCompose' {m n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction m}
    (hf : Function.Surjective f) : Function.Surjective (sharedMuxCompose f n) := by
  intro b
  obtain ⟨u, hu⟩ := hf b
  let g : BooleanFunction n := fun x => x ⟨0, hn⟩
  let T : BitString (2 ^ n) := tableOfFn g
  let X : BitString (m * n) := blocksEquiv.symm fun i _ => u i
  let w : BitString (2 ^ n + m * n) := fun k =>
    if hk : k.val < 2 ^ n then T ⟨k.val, hk⟩ else X ⟨k.val - 2 ^ n, by omega⟩
  refine ⟨w, ?_⟩
  dsimp only [sharedMuxCompose]
  have hT : (fun k : Fin (2 ^ n) => w ⟨k.val, by omega⟩) = T :=
    funext fun k => by simp only [w, k.isLt, ↓reduceDIte]
  have hX : (fun k : Fin (m * n) => w ⟨2 ^ n + k.val, by omega⟩) = X := funext fun k => by
    have hge : ¬ (2 ^ n + k.val < 2 ^ n) := by omega
    simp only [w, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hT, hX]
  have harg : (fun i : Fin m => tableFn n T (BitString.block X i)) = u := funext fun i => by
    dsimp only [T]; rw [tableFn_tableOfFn]
    dsimp only [g, X]; rw [congrFun (block_blocksEquiv_symm (fun i _ => u i)) i]
  rw [harg, hu]

private theorem surjective_muxIterFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, Function.Surjective (muxIterFn m k)
  | 0 => fun b => ⟨fun _ => b, rfl⟩
  | k + 1 => surjective_sharedMuxCompose' hm (surjective_muxIterFn hm k)

private theorem muxIterFn_depth_ge_of_weakMux {m : ℕ} (hm : 1 ≤ m) {ε c : ℝ}
    (hstep : ∀ {m' n' : ℕ} (f' : BooleanFunction m'),
      1 ≤ m' → 1 ≤ n' → Function.Surjective f' →
      (formulaDepth f' : ℝ) + ε * (n' : ℝ) ≤
        ((Protocol.ecomplexity (KWMuxCompose f' n') Set.univ Set.univ).toNat : ℝ) + c) :
    ∀ k : ℕ, (k : ℝ) * (ε * (m : ℝ) - c) ≤ (formulaDepth (muxIterFn m k) : ℝ)
  | 0 => by simp only [Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
  | k + 1 => by
      have ih := muxIterFn_depth_ge_of_weakMux hm hstep k
      have h1 := hstep (muxIterFn m k) (one_le_muxIterArity m k) hm (surjective_muxIterFn hm k)
      have hle_e := ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose
        (one_le_muxIterArity m k) hm (muxIterFn m k)
      have hne : Protocol.ecomplexity (KWMuxCompose (muxIterFn m k) m) Set.univ Set.univ ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_e
      rw [← ENat.natCast_toNat hne] at hle_e
      have h2 : ((Protocol.ecomplexity (KWMuxCompose (muxIterFn m k) m)
          Set.univ Set.univ).toNat : ℝ) ≤ (formulaDepth (muxIterFn m (k + 1)) : ℝ) := by
        exact_mod_cast Nat.cast_le.mp hle_e
      push_cast; linarith

/-- **Meir (CC 2020) Multiplexor Completeness (`WeakMuxKRWConjecture → muxIterLang ∉ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang` does not belong to non-uniform `NC 1` [Meir2020]. -/
theorem muxIterLang_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    muxIterLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hmux
  refine notMem_NC_one_of_depth_amplification muxIterLang (β := 8) (c := c) hε fun M => ?_
  set t := max 6 (2 * M + 6)
  set n := 2 ^ (2 ^ (t + 1))
  have hn16 : 16 ≤ n := by
    have h4 : 4 ≤ 2 ^ (t + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    exact (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos h4)
  have hlogn : Nat.log 2 n = 2 ^ (t + 1) := Nat.log_pow one_lt_two _
  have hm_eq : muxIterBlockSize n = 2 ^ t := by
    rw [muxIterBlockSize, hlogn, pow_succ, Nat.mul_div_cancel _ two_pos]
  have hk_eq : muxIterDepthParam n = 2 ^ t / (2 * (t + 1)) := by
    rw [muxIterDepthParam, hm_eq, Nat.clog_pow 2 t one_lt_two]
  have hk_gt : M < muxIterDepthParam n := by
    rw [hk_eq]
    have hsq := sq_le_two_pow_of_four_le_local (by omega : 4 ≤ t)
    have ht_ge : 2 * M + 6 ≤ t := le_max_right 6 (2 * M + 6)
    have hmul : (M + 1) * (2 * (t + 1)) ≤ 2 ^ t := by nlinarith
    have hdiv : M + 1 ≤ 2 ^ t / (2 * (t + 1)) := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have h2t_gt : M < 2 ^ t := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨n, muxIterDepthParam n, (2 ^ t : ℝ), by exact_mod_cast h2t_gt,
    by exact_mod_cast hk_gt, ?_, ?_⟩
  · rw [hlogn]; push_cast; rw [pow_succ]
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ t by exact_mod_cast Nat.le_self_pow (by omega) 2]
  · have hiter := muxIterFn_depth_ge_of_weakMux (m := muxIterBlockSize n)
      (by rw [hm_eq]; exact Nat.one_le_two_pow) hstep (muxIterDepthParam n)
    have hrest : (formulaDepth (muxIterFn (muxIterBlockSize n) (muxIterDepthParam n)) : ℝ) ≤
        (formulaDepth (muxIterLang.slice n) : ℝ) := by
      simpa only [muxIterLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (formulaDepth_muxIterFn_le_muxIterSlice hn16)
    rw [hm_eq] at hiter hrest
    have hiter' : (muxIterDepthParam n : ℝ) * (ε * (2 ^ t : ℝ) - c) ≤
        (formulaDepth (muxIterFn (2 ^ t) (muxIterDepthParam n)) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hiter
    exact hiter'.trans hrest

/-- **Meir (CC 2020) Completeness Theorem (`WeakMuxKRWConjecture → P ⊄ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang ∈ P encBits` lies outside non-uniform `NC 1`
[Meir2020]. -/
theorem exists_mem_P_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨muxIterLang, muxIterLang_mem_P, muxIterLang_notMem_NC_one_of_weakMuxKRW hmux⟩

end Multiplexor

/-! ### Section 2: Half-Duplex and Partially Half-Duplex Communication Games -/

section HalfDuplex

/-- One-round action in a half-duplex communication protocol
[HooverImpagliazzoMihajlinSmal2018]: listen (`recv`) or transmit a bit (`send b`). -/
inductive HDAction : Type
  | recv
  | send (b : Bool)
  deriving DecidableEq

/-- One-round observation in the silent half-duplex channel [HooverImpagliazzoMihajlinSmal2018]:
`sil` (both listened), `sent` (transmitted — a walkie-talkie sender receives no collision
feedback, so simultaneous transmission also yields `sent`), or `got b` (listener receiving `b`). -/
inductive HDObs : Type
  | sil
  | sent
  | got (b : Bool)
  deriving DecidableEq

/-- Silent half-duplex channel transition returning `(aliceObs, bobObs)` with no collision
detection (`(.send _, .send _) ↦ (.sent, .sent)`) [HooverImpagliazzoMihajlinSmal2018]. -/
@[expose] def hdStep : HDAction → HDAction → HDObs × HDObs
  | .recv, .recv => (.sil, .sil)
  | .recv, .send b => (.got b, .sent)
  | .send a, .recv => (.sent, .got a)
  | .send _, .send _ => (.sent, .sent)

/-- Synchronous `r`-round half-duplex strategy tree for one player holding input `W` and producing
output `Z`. -/
inductive HDStrategy (W Z : Type*) : ℕ → Type _
  | leaf (out : W → Z) : HDStrategy W Z 0
  | node {r : ℕ} (act : W → HDAction) (next : HDObs → HDStrategy W Z r) : HDStrategy W Z (r + 1)

/-- Synchronous execution of a pair of `r`-round silent half-duplex strategies on `(x, y)`,
returning both players' outputs `(zA, zB)`. -/
@[expose] def hdRun {X Y Z : Type*} :
    ∀ {r : ℕ}, HDStrategy X Z r → HDStrategy Y Z r → X → Y → Z × Z
  | 0, .leaf outA, .leaf outB, x, y => (outA x, outB y)
  | _ + 1, .node actA nextA, .node actB nextB, x, y =>
      let obs := hdStep (actA x) (actB y)
      hdRun (nextA obs.1) (nextB obs.2) x y

/-- A pair of silent half-duplex strategies solves relation `R` on `A × B` when both players agree
on a valid answer for every `(x, y) ∈ A × B`. -/
def HDSolves {X Y Z : Type*} {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r)
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1

@[simp] theorem hdSolves_iff {X Y Z : Type*} {r : ℕ}
    {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    HDSolves sA sB R A B ↔
      ∀ x ∈ A, ∀ y ∈ B, (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1 :=
  Iff.rfl

/-- Minimum number of rounds of a synchronous silent half-duplex protocol solving `R` on `A × B`,
or `⊤` if none exists [HooverImpagliazzoMihajlinSmal2018]. -/
noncomputable def hdSilentComplexity {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r), HDSolves sA sB R A B},
    (r.val : ℕ∞)

theorem hdSilentComplexity_le {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    {r : ℕ} {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r} (h : HDSolves sA sB R A B) :
    hdSilentComplexity R A B ≤ r :=
  iInf_le (fun t : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
    HDSolves sA sB R A B} => (t.val : ℕ∞)) ⟨r, sA, sB, h⟩

theorem le_hdSilentComplexity_iff {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    {k : ℕ∞} :
    k ≤ hdSilentComplexity R A B ↔
      ∀ (r : ℕ) (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
        HDSolves sA sB R A B → k ≤ r := by
  simp only [hdSilentComplexity, le_iInf_iff, Subtype.forall, forall_exists_index]

/-- Predicate asserting that two strategies execute purely classically (strictly one sender and
one listener in every round, checked on the players' actions) on input pair `(x, y)`. -/
def HDClassicalOn {X Y Z : Type*} :
    ∀ {r : ℕ}, HDStrategy X Z r → HDStrategy Y Z r → X → Y → Prop
  | 0, .leaf _, .leaf _, _, _ => True
  | _ + 1, .node actA nextA, .node actB nextB, x, y =>
      let obs := hdStep (actA x) (actB y)
      (actA x = .recv ↔ actB y ≠ .recv) ∧
        HDClassicalOn (nextA obs.1) (nextB obs.2) x y

@[simp] theorem hdClassicalOn_leaf {X Y Z : Type*}
    (outA : X → Z) (outB : Y → Z) (x : X) (y : Y) :
    HDClassicalOn (HDStrategy.leaf outA) (HDStrategy.leaf outB) x y ↔ True :=
  Iff.rfl

@[simp] theorem hdClassicalOn_node {X Y Z : Type*} {r : ℕ}
    (actA : X → HDAction) (nextA : HDObs → HDStrategy X Z r)
    (actB : Y → HDAction) (nextB : HDObs → HDStrategy Y Z r) (x : X) (y : Y) :
    HDClassicalOn (HDStrategy.node actA nextA) (HDStrategy.node actB nextB) x y ↔
      ((actA x = .recv ↔ actB y ≠ .recv) ∧
        HDClassicalOn (nextA (hdStep (actA x) (actB y)).1)
          (nextB (hdStep (actA x) (actB y)).2) x y) :=
  Iff.rfl

private theorem hdStep_swap (a b : HDAction) :
    hdStep b a = ((hdStep a b).2, (hdStep a b).1) := by
  cases a <;> cases b <;> rfl

private theorem hdRun_swap {X Y Z : Type*} :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X) (y : Y),
      hdRun sB sA y x = ((hdRun sA sB x y).2, (hdRun sA sB x y).1) ∧
      (HDClassicalOn sB sA y x ↔ HDClassicalOn sA sB x y)
  | 0, .leaf _, .leaf _, _, _ => ⟨rfl, Iff.rfl⟩
  | _ + 1, .node actA nextA, .node actB nextB, x, y => by
      simp only [hdRun, HDClassicalOn, hdStep_swap (actA x) (actB y)]
      have ih := hdRun_swap (nextA (hdStep (actA x) (actB y)).1)
        (nextB (hdStep (actA x) (actB y)).2) x y
      refine ⟨ih.1, and_congr ?_ ih.2⟩
      cases actA x <;> cases actB y <;> simp

/-- Pad a classical strategy pair cleanly by having Alice send `false` and Bob listen, preserving
`HDClassicalOn`. -/
private def padClassicalAlice {X Z : Type*} (outA : X → Z) : (r : ℕ) → HDStrategy X Z r
  | 0 => .leaf outA
  | r + 1 => .node (fun _ => .send false) (fun _ => padClassicalAlice outA r)

private def padClassicalBob {Y Z : Type*} (outB : Y → Z) : (r : ℕ) → HDStrategy Y Z r
  | 0 => .leaf outB
  | r + 1 => .node (fun _ => .recv) (fun _ => padClassicalBob outB r)

private theorem hdRun_padClassical {X Y Z : Type*} (outA : X → Z) (outB : Y → Z) (x : X) (y : Y) :
    ∀ r : ℕ, hdRun (padClassicalAlice outA r) (padClassicalBob outB r) x y = (outA x, outB y) ∧
      HDClassicalOn (padClassicalAlice outA r) (padClassicalBob outB r) x y
  | 0 => ⟨rfl, trivial⟩
  | r + 1 => by
      obtain ⟨hrun, hcl⟩ := hdRun_padClassical outA outB x y r
      exact ⟨hrun, ⟨by simp, hcl⟩⟩

/-- Pointwise input-dependent conditional combinator on `HDStrategy`: player chooses between two
same-depth strategies based on a local predicate `c : W → Bool`. -/
private def hdCond {W Z : Type*} (c : W → Bool) :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W Z r → HDStrategy W Z r
  | 0, .leaf o₀, .leaf o₁ => .leaf fun w => cond (c w) (o₁ w) (o₀ w)
  | _ + 1, .node a₀ n₀, .node a₁ n₁ =>
      .node (fun w => cond (c w) (a₁ w) (a₀ w)) fun obs => hdCond c (n₀ obs) (n₁ obs)

private theorem hdRun_hdCond_left {X Y Z : Type*} (c : X → Bool) :
    ∀ {r : ℕ} (sA₀ sA₁ : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X) (y : Y),
      hdRun (hdCond c sA₀ sA₁) sB x y = cond (c x) (hdRun sA₁ sB x y) (hdRun sA₀ sB x y) ∧
      (HDClassicalOn (hdCond c sA₀ sA₁) sB x y ↔
        if c x then HDClassicalOn sA₁ sB x y else HDClassicalOn sA₀ sB x y)
  | 0, .leaf _, .leaf _, .leaf _, x, _ => by
      cases hc : c x <;> simp [hdCond, hdRun, HDClassicalOn, hc]
  | _ + 1, .node a₀ n₀, .node a₁ n₁, .node aB nB, x, y => by
      cases hc : c x
      · simp only [hdCond, hdRun, HDClassicalOn, hc, Bool.cond_false, Bool.false_eq_true,
          ↓reduceIte]
        have ih := hdRun_hdCond_left c (n₀ (hdStep (a₀ x) (aB y)).1)
          (n₁ (hdStep (a₀ x) (aB y)).1) (nB (hdStep (a₀ x) (aB y)).2) x y
        simp only [hc, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at ih
        exact ⟨ih.1, by simp only [ih.2]⟩
      · simp only [hdCond, hdRun, HDClassicalOn, hc, Bool.cond_true, ↓reduceIte]
        have ih := hdRun_hdCond_left c (n₀ (hdStep (a₁ x) (aB y)).1)
          (n₁ (hdStep (a₁ x) (aB y)).1) (nB (hdStep (a₁ x) (aB y)).2) x y
        simp only [hc, Bool.cond_true, ↓reduceIte] at ih
        exact ⟨ih.1, by simp only [ih.2]⟩

private theorem hdRun_hdCond_right {X Y Z : Type*} (c : Y → Bool)
    {r : ℕ} (sA : HDStrategy X Z r) (sB₀ sB₁ : HDStrategy Y Z r) (x : X) (y : Y) :
    hdRun sA (hdCond c sB₀ sB₁) x y = cond (c y) (hdRun sA sB₁ x y) (hdRun sA sB₀ x y) ∧
    (HDClassicalOn sA (hdCond c sB₀ sB₁) x y ↔
      if c y then HDClassicalOn sA sB₁ x y else HDClassicalOn sA sB₀ x y) := by
  have h1 := hdRun_swap (hdCond c sB₀ sB₁) sA y x
  have hL := hdRun_hdCond_left c sB₀ sB₁ sA y x
  have h0 := hdRun_swap sB₀ sA y x
  have h2 := hdRun_swap sB₁ sA y x
  cases hc : c y <;> simp_all

/-- Faithful conversion of any classical `Protocol` of depth `≤ r` into a synchronous `r`-round
half-duplex strategy pair executing purely classically on every input pair. -/
private def hdPairOfProtocol {X Y Z : Type*} :
    ∀ (r : ℕ) (p : Protocol X Y Z), p.depth ≤ r → HDStrategy X Z r × HDStrategy Y Z r
  | r, .output z, _ => (padClassicalAlice (fun _ => z) r, padClassicalBob (fun _ => z) r)
  | 0, .alice _ _ _, h => absurd h (by simp)
  | 0, .bob _ _ _, h => absurd h (by simp)
  | r + 1, .alice send p₀ p₁, h =>
      have h0 : p₀.depth ≤ r := by simp only [Protocol.depth_alice] at h; omega
      have h1 : p₁.depth ≤ r := by simp only [Protocol.depth_alice] at h; omega
      let s0 := hdPairOfProtocol r p₀ h0
      let s1 := hdPairOfProtocol r p₁ h1
      (.node (fun x => .send (send x)) (fun _ => hdCond send s0.1 s1.1),
       .node (fun _ => .recv) (fun obs => match obs with | .got true => s1.2 | _ => s0.2))
  | r + 1, .bob send p₀ p₁, h =>
      have h0 : p₀.depth ≤ r := by simp only [Protocol.depth_bob] at h; omega
      have h1 : p₁.depth ≤ r := by simp only [Protocol.depth_bob] at h; omega
      let s0 := hdPairOfProtocol r p₀ h0
      let s1 := hdPairOfProtocol r p₁ h1
      (.node (fun _ => .recv) (fun obs => match obs with | .got true => s1.1 | _ => s0.1),
       .node (fun y => .send (send y)) (fun _ => hdCond send s0.2 s1.2))

private theorem hdRun_hdPairOfProtocol {X Y Z : Type*} :
    ∀ (r : ℕ) (p : Protocol X Y Z) (h : p.depth ≤ r) (x : X) (y : Y),
      hdRun (hdPairOfProtocol r p h).1 (hdPairOfProtocol r p h).2 x y = (p.run x y, p.run x y) ∧
      HDClassicalOn (hdPairOfProtocol r p h).1 (hdPairOfProtocol r p h).2 x y
  | 0, .output z, _, x, y => hdRun_padClassical (fun _ => z) (fun _ => z) x y 0
  | r + 1, .output z, _, x, y => hdRun_padClassical (fun _ => z) (fun _ => z) x y (r + 1)
  | 0, .alice _ _ _, h, _, _ => absurd h (by simp)
  | 0, .bob _ _ _, h, _, _ => absurd h (by simp)
  | r + 1, .alice send p₀ p₁, h, x, y => by
      have h0 : p₀.depth ≤ r := by simp only [Protocol.depth_alice] at h; omega
      have h1 : p₁.depth ≤ r := by simp only [Protocol.depth_alice] at h; omega
      have ih0 := hdRun_hdPairOfProtocol r p₀ h0 x y
      have ih1 := hdRun_hdPairOfProtocol r p₁ h1 x y
      cases hs : send x
      · simp only [hdPairOfProtocol, hdRun, HDClassicalOn, Protocol.run_alice, hs,
          Bool.cond_false, hdStep]
        have hc := hdRun_hdCond_left send (hdPairOfProtocol r p₀ h0).1
          (hdPairOfProtocol r p₁ h1).1 (hdPairOfProtocol r p₀ h0).2 x y
        simp only [hs, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨hc.1.trans ih0.1, ⟨by simp, hc.2.mpr ih0.2⟩⟩
      · simp only [hdPairOfProtocol, hdRun, HDClassicalOn, Protocol.run_alice, hs,
          Bool.cond_true, hdStep]
        have hc := hdRun_hdCond_left send (hdPairOfProtocol r p₀ h0).1
          (hdPairOfProtocol r p₁ h1).1 (hdPairOfProtocol r p₁ h1).2 x y
        simp only [hs, Bool.cond_true, ↓reduceIte] at hc
        exact ⟨hc.1.trans ih1.1, ⟨by simp, hc.2.mpr ih1.2⟩⟩
  | r + 1, .bob send p₀ p₁, h, x, y => by
      have h0 : p₀.depth ≤ r := by simp only [Protocol.depth_bob] at h; omega
      have h1 : p₁.depth ≤ r := by simp only [Protocol.depth_bob] at h; omega
      have ih0 := hdRun_hdPairOfProtocol r p₀ h0 x y
      have ih1 := hdRun_hdPairOfProtocol r p₁ h1 x y
      cases hs : send y
      · simp only [hdPairOfProtocol, hdRun, HDClassicalOn, Protocol.run_bob, hs,
          Bool.cond_false, hdStep]
        have hc := hdRun_hdCond_right send (hdPairOfProtocol r p₀ h0).1
          (hdPairOfProtocol r p₀ h0).2 (hdPairOfProtocol r p₁ h1).2 x y
        simp only [hs, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨hc.1.trans ih0.1, ⟨by simp, hc.2.mpr ih0.2⟩⟩
      · simp only [hdPairOfProtocol, hdRun, HDClassicalOn, Protocol.run_bob, hs,
          Bool.cond_true, hdStep]
        have hc := hdRun_hdCond_right send (hdPairOfProtocol r p₁ h1).1
          (hdPairOfProtocol r p₀ h0).2 (hdPairOfProtocol r p₁ h1).2 x y
        simp only [hs, Bool.cond_true, ↓reduceIte] at hc
        exact ⟨hc.1.trans ih1.1, ⟨by simp, hc.2.mpr ih1.2⟩⟩

/-- **Silent half-duplex complexity is at most classical communication complexity**
[HooverImpagliazzoMihajlinSmal2018]. -/
theorem hdSilentComplexity_le_ecomplexity {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) :
    hdSilentComplexity R A B ≤ Protocol.ecomplexity R A B := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let s := hdPairOfProtocol p.depth p le_rfl
  refine hdSilentComplexity_le (sA := s.1) (sB := s.2) fun x hx y hy => ?_
  have hrun := (hdRun_hdPairOfProtocol p.depth p le_rfl x y).1
  rw [hrun]
  exact ⟨rfl, hp x hx y hy⟩

private def hdIsSend : HDAction → Bool
  | .recv => false
  | .send _ => true

private def hdSentBit : HDAction → Bool
  | .recv => false
  | .send b => b

/-- Clean domain-tracked 3-bit-per-round classical simulation avoiding any `Nonempty X` hypothesis:
at every leaf, whenever `A' ∩ {x}` and `B' ∩ {y}` are both nonempty, agreement `outA x = outB y`
forces `outA` to be constant on `A'`, so a single `Protocol.output` solves the leaf rectangle. -/
private noncomputable def protocolOfHDOn {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ}, HDStrategy X Z r → HDStrategy Y Z r → Set X → Set Y → Protocol X Y Z
  | 0, .leaf outA, .leaf _, A', _ =>
      open Classical in
      if hA : A'.Nonempty then Protocol.output (outA hA.choose)
      else Protocol.output (Classical.arbitrary Z)
  | _ + 1, .node actA nextA, .node actB nextB, A', B' =>
      Protocol.alice (fun x => hdIsSend (actA x))
        (Protocol.bob (fun y => hdIsSend (actB y))
          (protocolOfHDOn (nextA .sil) (nextB .sil)
            (A' ∩ {x | hdIsSend (actA x) = false}) (B' ∩ {y | hdIsSend (actB y) = false}))
          (Protocol.bob (fun y => hdSentBit (actB y))
            (protocolOfHDOn (nextA (.got false)) (nextB .sent)
              (A' ∩ {x | hdIsSend (actA x) = false})
              (B' ∩ {y | hdIsSend (actB y) = true ∧ hdSentBit (actB y) = false}))
            (protocolOfHDOn (nextA (.got true)) (nextB .sent)
              (A' ∩ {x | hdIsSend (actA x) = false})
              (B' ∩ {y | hdIsSend (actB y) = true ∧ hdSentBit (actB y) = true}))))
        (Protocol.bob (fun y => hdIsSend (actB y))
          (Protocol.alice (fun x => hdSentBit (actA x))
            (protocolOfHDOn (nextA .sent) (nextB (.got false))
              (A' ∩ {x | hdIsSend (actA x) = true ∧ hdSentBit (actA x) = false})
              (B' ∩ {y | hdIsSend (actB y) = false}))
            (protocolOfHDOn (nextA .sent) (nextB (.got true))
              (A' ∩ {x | hdIsSend (actA x) = true ∧ hdSentBit (actA x) = true})
              (B' ∩ {y | hdIsSend (actB y) = false})))
          (protocolOfHDOn (nextA .sent) (nextB .sent)
            (A' ∩ {x | hdIsSend (actA x) = true}) (B' ∩ {y | hdIsSend (actB y) = true})))

private theorem depth_protocolOfHDOn_le {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (A' : Set X) (B' : Set Y),
      (protocolOfHDOn sA sB A' B').depth ≤ 3 * r
  | 0, .leaf _, .leaf _, A', _ => by
      dsimp only [protocolOfHDOn]
      split_ifs <;> simp
  | r + 1, .node actA nextA, .node actB nextB, A', B' => by
      simp only [protocolOfHDOn, Protocol.depth_alice, Protocol.depth_bob]
      have h1 := depth_protocolOfHDOn_le (nextA .sil) (nextB .sil)
        (A' ∩ {x | hdIsSend (actA x) = false}) (B' ∩ {y | hdIsSend (actB y) = false})
      have h2 := depth_protocolOfHDOn_le (nextA (.got false)) (nextB .sent)
        (A' ∩ {x | hdIsSend (actA x) = false})
        (B' ∩ {y | hdIsSend (actB y) = true ∧ hdSentBit (actB y) = false})
      have h3 := depth_protocolOfHDOn_le (nextA (.got true)) (nextB .sent)
        (A' ∩ {x | hdIsSend (actA x) = false})
        (B' ∩ {y | hdIsSend (actB y) = true ∧ hdSentBit (actB y) = true})
      have h4 := depth_protocolOfHDOn_le (nextA .sent) (nextB (.got false))
        (A' ∩ {x | hdIsSend (actA x) = true ∧ hdSentBit (actA x) = false})
        (B' ∩ {y | hdIsSend (actB y) = false})
      have h5 := depth_protocolOfHDOn_le (nextA .sent) (nextB (.got true))
        (A' ∩ {x | hdIsSend (actA x) = true ∧ hdSentBit (actA x) = true})
        (B' ∩ {y | hdIsSend (actB y) = false})
      have h6 := depth_protocolOfHDOn_le (nextA .sent) (nextB .sent)
        (A' ∩ {x | hdIsSend (actA x) = true}) (B' ∩ {y | hdIsSend (actB y) = true})
      omega

private theorem eq_recv_of_hdIsSend_false {a : HDAction} (h : hdIsSend a = false) :
    a = .recv := by
  cases a <;> simp_all [hdIsSend]

private theorem eq_send_of_hdIsSend_true {a : HDAction} {b : Bool}
    (h1 : hdIsSend a = true) (h2 : hdSentBit a = b) : a = .send b := by
  cases a <;> simp_all [hdIsSend, hdSentBit]

private theorem exists_send_of_hdIsSend_true {a : HDAction} (h : hdIsSend a = true) :
    ∃ b, a = .send b := by
  cases a with
  | recv => simp [hdIsSend] at h
  | send b => exact ⟨b, rfl⟩

private theorem run_protocolOfHDOn {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (A' : Set X) (B' : Set Y),
      (∀ x ∈ A', ∀ y ∈ B', (hdRun sA sB x y).1 = (hdRun sA sB x y).2) →
      ∀ x ∈ A', ∀ y ∈ B', (protocolOfHDOn sA sB A' B').run x y = (hdRun sA sB x y).1
  | 0, .leaf outA, .leaf outB, A', B', hagree, x, hx, y, hy => by
      dsimp only [protocolOfHDOn, hdRun]
      have hne : A'.Nonempty := ⟨x, hx⟩
      rw [dite_eq_left hne, Protocol.run_output]
      exact (hagree hne.choose hne.choose_spec y hy).trans (hagree x hx y hy).symm
  | r + 1, .node actA nextA, .node actB nextB, A', B', hagree, x, hx, y, hy => by
      cases hax : actA x with
      | recv =>
        cases hby : actB y with
        | recv =>
          simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend, hax,
            hby, Bool.cond_false, hdStep]
          refine run_protocolOfHDOn (nextA .sil) (nextB .sil) _ _ ?_ x ?_ y ?_
          · intro x' hx' y' hy'
            have h1 := eq_recv_of_hdIsSend_false hx'.2
            have h2 := eq_recv_of_hdIsSend_false hy'.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩
        | send b =>
          cases b <;>
            (simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
              hdSentBit, hax, hby, Bool.cond_false, Bool.cond_true, hdStep];
             refine run_protocolOfHDOn (nextA (.got _)) (nextB .sent) _ _ ?_ x ?_ y ?_)
          · intro x' hx' y' hy'
            have h1 := eq_recv_of_hdIsSend_false hx'.2
            have h2 := eq_send_of_hdIsSend_true hy'.2.1 hy'.2.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩
          · intro x' hx' y' hy'
            have h1 := eq_recv_of_hdIsSend_false hx'.2
            have h2 := eq_send_of_hdIsSend_true hy'.2.1 hy'.2.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩
      | send a =>
        cases hby : actB y with
        | recv =>
          cases a <;>
            (simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
              hdSentBit, hax, hby, Bool.cond_false, Bool.cond_true, hdStep];
             refine run_protocolOfHDOn (nextA .sent) (nextB (.got _)) _ _ ?_ x ?_ y ?_)
          · intro x' hx' y' hy'
            have h1 := eq_send_of_hdIsSend_true hx'.2.1 hx'.2.2
            have h2 := eq_recv_of_hdIsSend_false hy'.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩
          · intro x' hx' y' hy'
            have h1 := eq_send_of_hdIsSend_true hx'.2.1 hx'.2.2
            have h2 := eq_recv_of_hdIsSend_false hy'.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩
        | send b =>
          simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend, hax,
            hby, Bool.cond_true, hdStep]
          refine run_protocolOfHDOn (nextA .sent) (nextB .sent) _ _ ?_ x ?_ y ?_
          · intro x' hx' y' hy'
            obtain ⟨a', h1⟩ := exists_send_of_hdIsSend_true hx'.2
            obtain ⟨b', h2⟩ := exists_send_of_hdIsSend_true hy'.2
            simpa only [hdRun, h1, h2, hdStep] using hagree x' hx'.1 y' hy'.1
          · exact ⟨hx, by simp [hax]⟩
          · exact ⟨hy, by simp [hby]⟩

/-- **Exact 3-bit-per-round classical simulation of silent half-duplex protocols**
[HooverImpagliazzoMihajlinSmal2018]: `Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B`. -/
theorem ecomplexity_le_three_mul_hdSilentComplexity {X Y Z : Type*} [Nonempty Z]
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B := by
  by_cases htop : hdSilentComplexity R A B = ⊤
  · rw [htop, ENat.mul_top (by decide : (3 : ℕ∞) ≠ 0)]
    exact le_top
  · set r := (hdSilentComplexity R A B).toNat
    have hr_eq : (r : ℕ∞) = hdSilentComplexity R A B := ENat.natCast_toNat htop
    have hnot : ¬ ((r + 1 : ℕ) : ℕ∞) ≤ hdSilentComplexity R A B := by
      rw [← hr_eq, Nat.cast_le]; omega
    rw [le_hdSilentComplexity_iff] at hnot
    push Not at hnot
    obtain ⟨r', sA, sB, hsol, hlt⟩ := hnot
    have hr'_le : r' ≤ r := by
      have : r' < r + 1 := Nat.cast_lt.mp hlt
      omega
    let p := protocolOfHDOn sA sB A B
    have hp : p.Solves R A B := fun x hx y hy => by
      rw [run_protocolOfHDOn sA sB A B (fun x' hx' y' hy' => (hsol x' hx' y' hy').1) x hx y hy]
      exact (hsol x hx y hy).2
    rw [← hr_eq]
    calc Protocol.ecomplexity R A B ≤ p.depth := Protocol.ecomplexity_le_depth hp
      _ ≤ (3 * r' : ℕ) := Nat.cast_le.mpr (depth_protocolOfHDOn_le sA sB A B)
      _ ≤ (3 * r : ℕ) := Nat.cast_le.mpr (Nat.mul_le_mul_left 3 hr'_le)
      _ = 3 * (r : ℕ∞) := by push_cast; rfl

/-- **Weak silent half-duplex KRW composition conjecture** [HooverImpagliazzoMihajlinSmal2018]:
there exist `ε > 0` and `c : ℝ` such that for all surjective `f : BooleanFunction m` (`1 ≤ m`) and
`g : BooleanFunction k` (`1 ≤ k`),
`hd(KW_f) + ε * hd(KW_g) ≤ hd(KW_{f ⋄ g}) + c`. -/
@[expose] def WeakHDSilentKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    1 ≤ m → 1 ≤ k → Function.Surjective f → Function.Surjective g →
    ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) +
        ε * ((hdSilentComplexity DiffersAt {x | g x = true} {y | g y = false}).toNat : ℝ) ≤
      ((hdSilentComplexity DiffersAt {x | (f ⋄ g) x = true}
          {y | (f ⋄ g) y = false}).toNat : ℝ) + c

private theorem hdSilentComplexity_kw_ne_top {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false} ≠ ⊤ := by
  have : NeZero m := ⟨by omega⟩
  have h1 := hdSilentComplexity_le_ecomplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f] at h1
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1

private theorem formulaDepth_le_three_mul_hdSilent {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    formulaDepth f ≤
      3 * (hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat := by
  have : NeZero m := ⟨by omega⟩
  have h := ecomplexity_le_three_mul_hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f,
    ← ENat.natCast_toNat (hdSilentComplexity_kw_ne_top hm f)] at h
  exact_mod_cast h

private theorem hdSilent_le_formulaDepth {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    (hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat ≤ formulaDepth f := by
  have : NeZero m := ⟨by omega⟩
  have h := hdSilentComplexity_le_ecomplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f,
    ← ENat.natCast_toNat (hdSilentComplexity_kw_ne_top hm f)] at h
  exact Nat.cast_le.mp h

/-- **Conditional separation `P ⊄ NC¹` from `WeakHDSilentKRWConjecture`**
[HooverImpagliazzoMihajlinSmal2018]: `krwLang ∈ P encBits` lies outside `NC 1`. -/
theorem exists_mem_P_notMem_NC_one_of_weakHDSilentKRW (h : WeakHDSilentKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 := by
  refine ⟨krwLang, krwLang_mem_P, ?_⟩
  obtain ⟨ε, hε, c, hstep⟩ := h
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  refine notMem_NC_one_of_depth_amplification krwLang (α := ε / 6) (β := 2) (c := c) (by positivity)
    fun M => ?_
  set t := max (max 5 M₀) (M + 3)
  have ht5 : 5 ≤ t := (le_max_left 5 M₀).trans (le_max_left _ _)
  have htM₀ : M₀ ≤ 2 ^ t :=
    ((le_max_right 5 M₀).trans (le_max_left _ _)).trans (Nat.le_of_lt t.lt_two_pow_self)
  set n := 2 ^ (2 ^ t + 1)
  have hn2 : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have hhalf : n / 2 = 2 ^ (2 ^ t) := by
    change 2 ^ (2 ^ t + 1) / 2 = 2 ^ (2 ^ t); rw [pow_succ, Nat.mul_div_cancel _ two_pos]
  have hm_eq : krwBlockSize n = 2 ^ t := by rw [krwBlockSize, hhalf, Nat.log_pow one_lt_two]
  have hk_eq : krwDepthParam n = 2 ^ t / (t + 1) := by
    rw [krwDepthParam, hm_eq, Nat.clog_pow 2 t one_lt_two]
  have hlogn : Nat.log 2 n = 2 ^ t + 1 := Nat.log_pow one_lt_two (2 ^ t + 1)
  obtain ⟨f, hf⟩ := hM₀ (krwBlockSize n) (hm_eq ▸ htM₀)
  have hclog3 : Nat.clog 2 (3 * 2 ^ t) ≤ t + 2 :=
    Nat.clog_le_of_le_pow (by rw [pow_add]; norm_num; linarith [Nat.one_le_two_pow (n := t)])
  have ht_half : 2 * (t + 2) ≤ 2 ^ t := by
    have hsq := sq_le_two_pow_of_four_le_local (by omega : 4 ≤ t); nlinarith
  have hfd_nat : 2 ^ (t - 1) ≤ formulaDepth f := by
    have hclog3' : Nat.clog 2 (3 * krwBlockSize n) ≤ t + 2 := hm_eq ▸ hclog3
    have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hm_pos : 1 ≤ krwBlockSize n := by rw [hm_eq]; exact Nat.one_le_two_pow
  have hfsurj : Function.Surjective f :=
    surjective_of_pos_formulaDepth (lt_of_lt_of_le Nat.one_le_two_pow hfd_nat)
  have hhd_f : (2 ^ t : ℝ) / 6 ≤
      ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) := by
    have h3 : (formulaDepth f : ℝ) ≤
        3 * ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) := by
      exact_mod_cast formulaDepth_le_three_mul_hdSilent hm_pos f
    have hcast : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (formulaDepth f : ℝ) := by exact_mod_cast hfd_nat
    have h2 : ((2 ^ t : ℕ) : ℝ) = 2 * ((2 ^ (t - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ t = 2 * 2 ^ (t - 1) by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ'])
    push_cast at hcast h2 ⊢; linarith
  have hind : ∀ j : ℕ, (j : ℝ) *
      (ε * ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) - c) ≤
      ((hdSilentComplexity DiffersAt {x | iterBlockCompose f (j + 1) x = true}
        {y | iterBlockCompose f (j + 1) y = false}).toNat : ℝ) := by
    intro j
    induction j with
    | zero => simp only [Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
    | succ j ih =>
      have h1 :
          ((hdSilentComplexity DiffersAt {x | iterBlockCompose f (j + 1) x = true}
              {y | iterBlockCompose f (j + 1) y = false}).toNat : ℝ) +
          ε * ((hdSilentComplexity DiffersAt {x | f x = true}
              {y | f y = false}).toNat : ℝ) ≤
          ((hdSilentComplexity DiffersAt {x | iterBlockCompose f (j + 1 + 1) x = true}
              {y | iterBlockCompose f (j + 1 + 1) y = false}).toNat : ℝ) + c :=
        hstep (iterBlockCompose f (j + 1)) f (Nat.one_le_pow (j + 1) _ hm_pos) hm_pos
          (surjective_iterBlockCompose hfsurj (j + 1)) hfsurj
      push_cast; rw [add_mul, one_mul]; linarith
  have hk_ge : t - 1 ≤ krwDepthParam n := by
    rw [hk_eq]
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    have hsq := sq_le_two_pow_of_four_le_local (by omega : 4 ≤ t)
    have : (t - 1) * (t + 1) ≤ t ^ 2 := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
      rw [hs, Nat.add_sub_cancel]; nlinarith
    exact this.trans hsq
  have hk_pos : 1 ≤ krwDepthParam n := by omega
  have h2t_gt : M < 2 ^ t := lt_of_lt_of_le (by omega) (Nat.le_of_lt t.lt_two_pow_self)
  have hk_gt : M < krwDepthParam n - 1 := by omega
  refine ⟨n, krwDepthParam n - 1, (2 ^ t : ℝ), by exact_mod_cast h2t_gt,
    by exact_mod_cast hk_gt, ?_, ?_⟩
  · rw [hlogn]; push_cast
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ t by exact_mod_cast Nat.le_self_pow (by omega) 2]
  · have hiter := hind (krwDepthParam n - 1)
    rw [Nat.sub_add_cancel hk_pos] at hiter
    have hhd_le_fd : ((hdSilentComplexity DiffersAt
        {x | iterBlockCompose f (krwDepthParam n) x = true}
        {y | iterBlockCompose f (krwDepthParam n) y = false}).toNat : ℝ) ≤
        (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) := by
      exact_mod_cast hdSilent_le_formulaDepth (Nat.one_le_pow _ _ hm_pos)
        (iterBlockCompose f (krwDepthParam n))
    have hrest : (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) ≤
        (formulaDepth (krwLang.slice n) : ℝ) := by
      simpa only [krwLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (formulaDepth_iterBlockCompose_le_krwSlice hn2 f)
    have hstep_le : (ε / 6) * (2 ^ t : ℝ) - c ≤
        ε * ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) - c := by
      have := mul_le_mul_of_nonneg_left hhd_f hε.le; linarith
    exact (mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg _)).trans
      ((hiter.trans hhd_le_fd).trans hrest)

/-! #### Exact `2 * r`-round silent half-duplex protocol for `KW_{parity (3 ^ r)}` (HIMS 2018) -/

private def thirdSlice {r : ℕ} (x : BitString (3 ^ (r + 1))) (b : Fin 3) : BitString (3 ^ r) :=
  fun j => x ⟨b.val * 3 ^ r + j.val, by
    have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ']
    have hb := b.isLt
    have hj := j.isLt
    nlinarith⟩

private def thirdIndex {r : ℕ} (b : Fin 3) (j : Fin (3 ^ r)) : Fin (3 ^ (r + 1)) :=
  ⟨b.val * 3 ^ r + j.val, by
    have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ']
    have hb := b.isLt
    have hj := j.isLt
    nlinarith⟩

private theorem parity_three_pow_succ {r : ℕ} (x : BitString (3 ^ (r + 1))) :
    parity (3 ^ (r + 1)) x =
      ((parity (3 ^ r) (thirdSlice x 0) ^^ parity (3 ^ r) (thirdSlice x 1)) ^^
        parity (3 ^ r) (thirdSlice x 2)) := by
  have heq : parity (3 ^ (r + 1)) x =
      parity 3 (fun b : Fin 3 => parity (3 ^ r) (thirdSlice x b)) := by
    simp only [parity, parityOn_eq_sum]
    let e : Fin 3 × Fin (3 ^ r) ≃ Fin (3 ^ (r + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ']))
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ fun ⟨b, j⟩ => ?_
    dsimp only [thirdSlice]
    congr 1
    apply Fin.ext
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [heq]
  simp only [parity, parityOn_eq_sum, Fin.sum_univ_three, Bool.add_eq_xor]

private def hdMap {W Z Z' : Type*} (f : Z → Z') :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W Z' r
  | 0, .leaf out => .leaf (f ∘ out)
  | _ + 1, .node act next => .node act fun obs => hdMap f (next obs)

private def hdComap {W W' Z : Type*} (g : W' → W) :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W' Z r
  | 0, .leaf out => .leaf (out ∘ g)
  | _ + 1, .node act next => .node (act ∘ g) fun obs => hdComap g (next obs)

private theorem hdRun_hdMap_hdComap {X X' Y Y' Z Z' : Type*}
    (f : Z → Z') (gA : X' → X) (gB : Y' → Y) :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X') (y : Y'),
      hdRun (hdMap f (hdComap gA sA)) (hdMap f (hdComap gB sB)) x y =
        (f (hdRun sA sB (gA x) (gB y)).1, f (hdRun sA sB (gA x) (gB y)).2)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node _ nextA, .node _ nextB, x, y =>
      hdRun_hdMap_hdComap f gA gB (nextA _) (nextB _) x y

/-- Recursive `2 * r`-round silent half-duplex strategy pair for `KW_{parity (3 ^ r)}`
[HooverImpagliazzoMihajlinSmal2018]: Alice and Bob recursively locate a differing third in
exactly `2` synchronous rounds per level. -/
private def parityThreePowHD :
    (r : ℕ) → HDStrategy (BitString (3 ^ r)) (Fin (3 ^ r)) (2 * r) ×
      HDStrategy (BitString (3 ^ r)) (Fin (3 ^ r)) (2 * r)
  | 0 => (.leaf fun _ => ⟨0, Nat.zero_lt_one⟩, .leaf fun _ => ⟨0, Nat.zero_lt_one⟩)
  | r + 1 =>
      let prev := parityThreePowHD r
      let subA (b : Fin 3) : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r) :=
        hdMap (thirdIndex b) (hdComap (fun x => thirdSlice x b) prev.1)
      let subB (b : Fin 3) : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r) :=
        hdMap (thirdIndex b) (hdComap (fun y => thirdSlice y b) prev.2)
      let pA0 (x : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice x 0)
      let pA1 (x : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice x 1)
      let pB0 (y : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice y 0)
      let pB1 (y : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice y 1)
      -- Round 1: Alice listens iff `pA0 = true` else sends `pA1`;
      --          Bob listens iff `pB0 = false` else sends `pB1`.
      -- Round 2: On `.sent`, a player listens; a round-1 collision `(.sent, .sent)` causes both
      --          players to listen in round 2 and observe `.sil`, routing both to `sub 0`.
      let stratA : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r + 2) :=
        .node (fun x => if pA0 x then .recv else .send (pA1 x)) fun obs1 =>
          match obs1 with
          | .sil => .node (fun _ => .recv) (fun _ => subA 0)
          | .got b1 =>
              .node (fun x => .send (pA1 x ^^ b1))
                (fun _ => hdCond (fun x => pA1 x ^^ b1) (subA 2) (subA 1))
          | .sent =>
              .node (fun _ => .recv) fun obs2 =>
                match obs2 with
                | .sil => subA 0
                | .got true => subA 1
                | _ => subA 2
      let stratB : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r + 2) :=
        .node (fun y => if pB0 y then .send (pB1 y) else .recv) fun obs1 =>
          match obs1 with
          | .sil => .node (fun _ => .recv) (fun _ => subB 0)
          | .got a1 =>
              .node (fun y => .send (a1 ^^ pB1 y))
                (fun _ => hdCond (fun y => a1 ^^ pB1 y) (subB 2) (subB 1))
          | .sent =>
              .node (fun _ => .recv) fun obs2 =>
                match obs2 with
                | .sil => subB 0
                | .got true => subB 1
                | _ => subB 2
      (stratA, stratB)

private theorem parityThreePowHD_solves :
    ∀ (r : ℕ) (x y : BitString (3 ^ r)),
      parity (3 ^ r) x ≠ parity (3 ^ r) y →
      (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).1 =
        (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).2 ∧
      DiffersAt x y (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).1
  | 0, x, y, hne => by
      refine ⟨rfl, ?_⟩
      simp only [parityThreePowHD, hdRun, differsAt_iff]
      intro h0
      apply hne
      congr 1
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
        Fin.ext (by have := i.isLt; simp only [pow_zero] at this; omega)
      rw [hi, h0]
  | r + 1, x, y, hne => by
      have hpx := parity_three_pow_succ x
      have hpy := parity_three_pow_succ y
      have hsub (b : Fin 3)
          (hb : parity (3 ^ r) (thirdSlice x b) ≠ parity (3 ^ r) (thirdSlice y b)) :
          let res := hdRun
            (hdMap (thirdIndex b) (hdComap (fun z => thirdSlice z b) (parityThreePowHD r).1))
            (hdMap (thirdIndex b) (hdComap (fun z => thirdSlice z b) (parityThreePowHD r).2)) x y
          res.1 = res.2 ∧ DiffersAt x y res.1 := by
        dsimp only
        rw [hdRun_hdMap_hdComap]
        obtain ⟨hag, hdiff⟩ := parityThreePowHD_solves r (thirdSlice x b) (thirdSlice y b) hb
        exact ⟨congrArg (thirdIndex b) hag, hdiff⟩
      have hne_of_eq0 (heq0 : parity (3 ^ r) (thirdSlice x 0) = parity (3 ^ r) (thirdSlice y 0)) :
          ((parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice y 1)) = false →
            parity (3 ^ r) (thirdSlice x 2) ≠ parity (3 ^ r) (thirdSlice y 2)) ∧
          ((parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice y 1)) = true →
            parity (3 ^ r) (thirdSlice x 1) ≠ parity (3 ^ r) (thirdSlice y 1)) :=
        ⟨fun hxor heq2 => by
          have heq1 : parity (3 ^ r) (thirdSlice x 1) = parity (3 ^ r) (thirdSlice y 1) := by
            cases h1 : parity (3 ^ r) (thirdSlice x 1) <;>
              cases h2 : parity (3 ^ r) (thirdSlice y 1) <;> simp_all
          exact hne (by rw [hpx, hpy, heq0, heq1, heq2]),
         fun hxor => by
          cases h1 : parity (3 ^ r) (thirdSlice x 1) <;>
            cases h2 : parity (3 ^ r) (thirdSlice y 1) <;> simp_all⟩
      cases ha0 : parity (3 ^ r) (thirdSlice x 0) <;> cases hb0 : parity (3 ^ r) (thirdSlice y 0)
      · simp only [parityThreePowHD, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte, hdStep]
        have ⟨h2, h1⟩ := hne_of_eq0 (ha0.trans hb0.symm)
        cases hxor : (parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice y 1))
        · have hc := hdRun_hdCond_right
            (fun z => parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice z 1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).2))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).2)) x y
          simp only [hxor, Bool.cond_false] at hc ⊢; rw [hc.1]; exact hsub 2 (h2 hxor)
        · have hc := hdRun_hdCond_right
            (fun z => parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice z 1))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).2))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).2)) x y
          simp only [hxor, Bool.cond_true] at hc ⊢; rw [hc.1]; exact hsub 1 (h1 hxor)
      · simp only [parityThreePowHD, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte, hdStep]
        exact hsub 0 (by rw [ha0, hb0]; decide)
      · simp only [parityThreePowHD, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte, hdStep]
        exact hsub 0 (by rw [ha0, hb0]; decide)
      · simp only [parityThreePowHD, hdRun, ha0, hb0, ↓reduceIte, hdStep]
        have ⟨h2, h1⟩ := hne_of_eq0 (ha0.trans hb0.symm)
        cases hxor : (parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice y 1))
        · have hc := hdRun_hdCond_left
            (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice y 1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).1))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).2)) x y
          simp only [hxor, Bool.cond_false] at hc ⊢; rw [hc.1]; exact hsub 2 (h2 hxor)
        · have hc := hdRun_hdCond_left
            (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice y 1))
            (hdMap (thirdIndex 2) (hdComap (fun z => thirdSlice z 2) (parityThreePowHD r).1))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).1))
            (hdMap (thirdIndex 1) (hdComap (fun z => thirdSlice z 1) (parityThreePowHD r).2)) x y
          simp only [hxor, Bool.cond_true] at hc ⊢; rw [hc.1]; exact hsub 1 (h1 hxor)

/-- **HIMS (2018) Exact `2 * r`-Round Silent Half-Duplex Protocol for `KW_{parity (3 ^ r)}`**
[HooverImpagliazzoMihajlinSmal2018]: strictly beats classical `formulaDepth (parity (3 ^ r)) ≥
⌈2 r log₂ 3⌉` for every `r ≥ 1` (e.g., `2` rounds vs classical `4` bits at `r = 1`). -/
theorem hdSilentComplexity_kwParity_three_pow_le (r : ℕ) :
    hdSilentComplexity DiffersAt
      {x : BitString (3 ^ r) | parity (3 ^ r) x = true}
      {y : BitString (3 ^ r) | parity (3 ^ r) y = false} ≤ ((2 * r : ℕ) : ℕ∞) :=
  hdSilentComplexity_le (sA := (parityThreePowHD r).1) (sB := (parityThreePowHD r).2)
    fun x hx y hy => parityThreePowHD_solves r x y (by rw [hx, hy]; decide)

/-- Concrete strict separation between silent half-duplex and classical KW complexity on `parity 3`:
`hdSilentComplexity (KW_{parity 3}) ≤ 2 < 4 ≤ formulaDepth (parity 3)`. -/
theorem hdSilentComplexity_kwParity_three_lt_formulaDepth :
    hdSilentComplexity DiffersAt
      {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false} <
      (formulaDepth (parity 3) : ℕ∞) := by
  have hhd : hdSilentComplexity DiffersAt
      {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false} ≤
      ((2 : ℕ) : ℕ∞) :=
    hdSilentComplexity_kwParity_three_pow_le 1
  have hcl : 4 ≤ formulaDepth (parity 3) := by
    have h := clog_sq_le_formulaDepth_parity 3
    have h4 : 4 ≤ Nat.clog 2 (3 ^ 2) := by decide
    exact h4.trans h
  calc hdSilentComplexity DiffersAt
        {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false}
      ≤ ((2 : ℕ) : ℕ∞) := hhd
    _ < ((4 : ℕ) : ℕ∞) := by decide
    _ ≤ (formulaDepth (parity 3) : ℕ∞) := Nat.cast_le.mpr hcl

/-! #### Partially half-duplex uniformization & `NE_{2^n}` nondeterministic hardness (MS 2021) -/

/-- A pair of synchronous `r`-round strategies solves `R` in the **partially half-duplex** model
indexed by `(idxA, idxB)` [MihajlinSmal2021] when on every `(x, y) ∈ A × B` with `idxA x = idxB y`,
execution is purely classical (`HDClassicalOn`) and both players agree on a valid answer. -/
def PHDSolves {X Y Z ι : Type*} {r : ℕ} (idxA : X → ι) (idxB : Y → ι)
    (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r)
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, idxA x = idxB y →
    HDClassicalOn sA sB x y ∧
      (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1

@[simp] theorem phdSolves_iff {X Y Z ι : Type*} {r : ℕ}
    {idxA : X → ι} {idxB : Y → ι} {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    PHDSolves idxA idxB sA sB R A B ↔
      ∀ x ∈ A, ∀ y ∈ B, idxA x = idxB y →
        HDClassicalOn sA sB x y ∧
          (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1 :=
  Iff.rfl

/-- Minimum number of rounds of a partially half-duplex protocol solving `R` on `A × B` with
index maps `(idxA, idxB)`, or `⊤` if none exists [MihajlinSmal2021]. -/
noncomputable def phdComplexity {X Y Z ι : Type*} (idxA : X → ι) (idxB : Y → ι)
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
    PHDSolves idxA idxB sA sB R A B}, (r.val : ℕ∞)

theorem phdComplexity_le {X Y Z ι : Type*} {idxA : X → ι} {idxB : Y → ι}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {r : ℕ}
    {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r}
    (h : PHDSolves idxA idxB sA sB R A B) :
    phdComplexity idxA idxB R A B ≤ r :=
  iInf_le (fun t : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
    PHDSolves idxA idxB sA sB R A B} => (t.val : ℕ∞)) ⟨r, sA, sB, h⟩

theorem le_phdComplexity_iff {X Y Z ι : Type*} {idxA : X → ι} {idxB : Y → ι}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {k : ℕ∞} :
    k ≤ phdComplexity idxA idxB R A B ↔
      ∀ (r : ℕ) (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
        PHDSolves idxA idxB sA sB R A B → k ≤ r := by
  simp only [phdComplexity, le_iInf_iff, Subtype.forall, forall_exists_index]

/-- Local index-dispatch combinator on `HDStrategy`: player with input `w` runs the strategy
selected by `idx w : ι`. -/
private def hdDispatch {W Z ι : Type*} (idx : W → ι) :
    ∀ {r : ℕ}, (ι → HDStrategy W Z r) → HDStrategy W Z r
  | 0, F => .leaf fun w => match F (idx w) with | .leaf out => out w
  | _ + 1, F =>
      .node (fun w => match F (idx w) with | .node act _ => act w)
        fun obs => hdDispatch idx fun i => match F i with | .node _ next => next obs

private theorem hdRun_hdDispatch_eq {X Y Z ι : Type*} (idxA : X → ι) (idxB : Y → ι) :
    ∀ {r : ℕ} (FA : ι → HDStrategy X Z r) (FB : ι → HDStrategy Y Z r)
      (x : X) (y : Y), idxA x = idxB y →
      hdRun (hdDispatch idxA FA) (hdDispatch idxB FB) x y =
        hdRun (FA (idxA x)) (FB (idxA x)) x y ∧
      (HDClassicalOn (hdDispatch idxA FA) (hdDispatch idxB FB) x y ↔
        HDClassicalOn (FA (idxA x)) (FB (idxA x)) x y)
  | 0, FA, FB, x, y, h => by
      dsimp only [hdDispatch, hdRun, HDClassicalOn]
      rw [← h]
      cases FA (idxA x)
      cases FB (idxA x)
      exact ⟨rfl, Iff.rfl⟩
  | _ + 1, FA, FB, x, y, h => by
      simp only [hdDispatch, hdRun, HDClassicalOn]
      rw [← h]
      cases hA : FA (idxA x) with
      | node actA nextA =>
        cases hB : FB (idxA x) with
        | node actB nextB =>
          simp only [hdRun, HDClassicalOn]
          have ih := hdRun_hdDispatch_eq idxA idxB
            (fun i => match FA i with | .node _ n => n (hdStep (actA x) (actB y)).1)
            (fun i => match FB i with | .node _ n => n (hdStep (actA x) (actB y)).2) x y h
          simp only [hA, hB] at ih
          exact ⟨ih.1, by simp only [ih.2]⟩

/-- **Mihajlin–Smal partially half-duplex uniformization lemma** [MihajlinSmal2021]: if for every
index `i : ι` there is a classical protocol of depth at most `d` solving `R` on slice `i`, then
combining them via `hdDispatch` gives a single partially half-duplex protocol of depth at most `d`.
In particular, any lower bound on `phdComplexity` yields an existential slice `i : ι` with high
classical complexity. -/
theorem phdComplexity_le_of_forall_ecomplexity_le {X Y Z ι : Type*}
    (idxA : X → ι) (idxB : Y → ι) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) {d : ℕ}
    (h : ∀ i : ι, Protocol.ecomplexity R (A ∩ idxA ⁻¹' {i}) (B ∩ idxB ⁻¹' {i}) ≤ d) :
    phdComplexity idxA idxB R A B ≤ d := by
  have hex : ∀ i : ι, ∃ p : Protocol X Y Z,
      p.Solves R (A ∩ idxA ⁻¹' {i}) (B ∩ idxB ⁻¹' {i}) ∧ p.depth ≤ d :=
    fun i => Protocol.ecomplexity_le_iff.mp (h i)
  choose P hP hPd using hex
  let FA (i : ι) := (hdPairOfProtocol d (P i) (hPd i)).1
  let FB (i : ι) := (hdPairOfProtocol d (P i) (hPd i)).2
  refine phdComplexity_le (sA := hdDispatch idxA FA) (sB := hdDispatch idxB FB)
    fun x hx y hy hidx => ?_
  obtain ⟨hrun, hcl⟩ := hdRun_hdDispatch_eq idxA idxB FA FB x y hidx
  obtain ⟨hrunP, hclP⟩ := hdRun_hdPairOfProtocol d (P (idxA x)) (hPd (idxA x)) x y
  rw [hrun, hcl, hrunP]
  exact ⟨hclP, rfl, hP (idxA x) x ⟨hx, rfl⟩ y ⟨hy, hidx.symm⟩⟩

/-- **Nondeterministic hardness of non-equality on `BitString M`** [MihajlinSmal2021]: any
nondeterministic `true`-cover of `NE_M(x, y) = decide (x ≠ y)` has at least `M` rectangles, since
the `r`-bit signature `x ↦ (i ↦ decide (x ∈ A_i))` is injective on `BitString M`. -/
theorem card_le_coverNumberFun_ne (M : ℕ) :
    (M : ℕ∞) ≤
      Nondeterministic.coverNumberFun true (fun x y : BitString M => decide (x ≠ y))
        Set.univ Set.univ := by
  classical
  refine Nondeterministic.le_coverNumberFun_iff.mpr fun r C hC => Nat.cast_le.mpr ?_
  obtain ⟨hmono, hcov⟩ := Nondeterministic.isCover_fun_iff.mp hC
  let sig (x : BitString M) : BitString r := fun i => decide (x ∈ (C i).1)
  have hinj : Function.Injective sig := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hxC, hyC⟩ := hcov x (Set.mem_univ _) y (Set.mem_univ _) (decide_eq_true hne)
    have hnot : y ∉ (C i).1 := fun hy1 => by
      have hbad := hmono i y (Set.mem_univ _) hy1 y (Set.mem_univ _) hyC
      simp at hbad
    have hi := congrFun hxy i
    simp only [sig, hxC, hnot, decide_true, decide_false] at hi
    exact Bool.noConfusion hi
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard

/-- Specialization to `n`-bit Boolean truth tables (`M = 2 ^ n`): `NE` on `BitString (2 ^ n)` has
cover number at least `2 ^ n` and nondeterministic complexity at least `n`. -/
theorem two_pow_le_coverNumberFun_ne_truthTable (n : ℕ) :
    ((2 ^ n : ℕ) : ℕ∞) ≤
      Nondeterministic.coverNumberFun true (fun T T' : BitString (2 ^ n) => decide (T ≠ T'))
        Set.univ Set.univ :=
  card_le_coverNumberFun_ne (2 ^ n)

end HalfDuplex

/-! ### Section 3: Mihajlin–Smal (CCC 2021) XOR-KRW Composition & `WeakXORKRW → P ⊄ NC¹` -/

section XORKRW

/-- **Unshared blockwise XOR-composition `(f ⊞ g)(X, Y) = f (i ↦ X i + g (Y i))`**
[MihajlinSmal2021]: for `f : BooleanFunction (d * m)` and vector function
`g : BitString m → BitString m`, Alice and Bob hold independent (unshared) `d`-block inputs
`(X, Y)`. At `d = 1`, this is `(f ⊞ g)(x, y) = f (x + g y)`. -/
@[expose] def xorBlockCompose {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : Fin d → BitString m) : Bool :=
  f (blocksEquiv.symm fun i => X i + g (Y i))

/-- Uncurried Boolean function `xorComposeFn f g : BooleanFunction (d * m + d * m)` computing
`xorBlockCompose f g (block X) (block Y)` on two independent `d * m`-bit halves `(X, Y)`
[MihajlinSmal2021]. -/
@[expose] def xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) : BooleanFunction (d * m + d * m) :=
  fun w =>
    let X : BitString (d * m) := fun k => w ⟨k.val, by omega⟩
    let Y : BitString (d * m) := fun k => w ⟨d * m + k.val, by omega⟩
    xorBlockCompose f g (BitString.block X) (BitString.block Y)

/-- **Unshared XOR-KRW communication game `xorKWCompose f g` (`KW_{f ⊞ g}`)** [MihajlinSmal2021]:
Alice holds `(X, Y)` with `xorBlockCompose f g X Y = true` and Bob holds `(X', Y')` with
`xorBlockCompose f g X' Y' = false` (with NO shared-mask promise between `X` and `X'`); they must
output either `Sum.inl (i, j)` with `DiffersAt (X i) (X' i) j` or `Sum.inr (i, j)` with
`DiffersAt (Y i) (Y' i) j`. -/
def xorKWCompose {d m : ℕ} (f : BooleanFunction (d * m)) (g : BitString m → BitString m)
    (a b : (Fin d → BitString m) × (Fin d → BitString m))
    (out : (Fin d × Fin m) ⊕ (Fin d × Fin m)) : Prop :=
  (xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
    match out with
    | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
    | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2

@[simp] theorem xorKWCompose_iff {d m : ℕ} {f : BooleanFunction (d * m)}
    {g : BitString m → BitString m}
    {a b : (Fin d → BitString m) × (Fin d → BitString m)}
    {out : (Fin d × Fin m) ⊕ (Fin d × Fin m)} :
    xorKWCompose f g a b out ↔
      ((xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
        match out with
        | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
        | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2) :=
  Iff.rfl

/-- **Exact XOR-shift invariance of De Morgan formula depth:** shifting inputs by any mask
`z : BitString n` preserves `formulaDepth` identically, because literal negations have binary cost
`0`. -/
theorem formulaDepth_comp_add {n : ℕ} (g : BooleanFunction n) (z : BitString n) :
    formulaDepth (fun w : BitString n => g (w + z)) = formulaDepth g := by
  have hle (h : BooleanFunction n) (s : BitString n) :
      formulaDepth (fun w => h (w + s)) ≤ formulaDepth h :=
    formulaDepth_le_of_literal_sub
      (fun i : Fin n => if s i then (Cslib.Circuits.Formula.input i).not
        else Cslib.Circuits.Formula.input i)
      (fun i => by cases s i <;> simp [Cslib.Circuits.Formula.depthWith_not, binaryCost_not])
      fun w => by
        congr 1; funext i
        cases hsi : s i <;>
          simp only [hsi, Bool.false_eq_true, ↓reduceIte, Cslib.Circuits.Formula.eval_not,
            Cslib.Circuits.Formula.eval_input, Pi.add_apply, Bool.add_eq_xor] <;>
          cases w i <;> decide
  refine le_antisymm (hle g z) ?_
  have hinv : (fun w : BitString n => g ((w + z) + z)) = g := funext fun w => by
    congr 1; funext i; simp only [Pi.add_apply, Bool.add_eq_xor]; cases w i <;> cases z i <;> decide
  simpa only [hinv] using hle (fun w => g (w + z)) z

/-- Fixing `Y = 0` and shifting `X` by `g 0` embeds `f` into `xorComposeFn f g` without increasing
formula depth: `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`. -/
theorem formulaDepth_le_formulaDepth_xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) :
    formulaDepth f ≤ formulaDepth (xorComposeFn f g) := by
  let shift : BitString (d * m) := blocksEquiv.symm fun _ : Fin d => g 0
  rw [← formulaDepth_comp_add f shift]
  let sub : Fin (d * m + d * m) → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (d * m) :=
    fun k =>
      if hk : k.val < d * m then Cslib.Circuits.Formula.input ⟨k.val, hk⟩
      else Cslib.Circuits.Formula.const false
  refine formulaDepth_le_of_literal_sub sub
    (fun k => by
      dsimp only [sub]
      split_ifs
      · exact rfl
      · exact depthWith_binaryCost_const_eq_zero false)
    fun w => ?_
  dsimp only [xorComposeFn, xorBlockCompose]
  congr 1; funext k
  have hX : (fun j : Fin (d * m) => (sub ⟨j.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation w) = w :=
    funext fun j => by simp only [sub, j.isLt, ↓reduceDIte, Cslib.Circuits.Formula.eval_input]
  have hY : (fun j : Fin (d * m) => (sub ⟨d * m + j.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation w) = 0 := funext fun j => by
    have hge : ¬ (d * m + j.val < d * m) := by omega
    simp only [sub, hge, ↓reduceDIte, Cslib.Circuits.Formula.eval_const]; rfl
  rw [hX, hY]
  simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, shift]
  have hzero : BitString.block (0 : BitString (d * m)) (finProdFinEquiv.symm k).1 = 0 :=
    funext fun _ => rfl
  rw [hzero, Equiv.apply_symm_apply]

/-- **Exact equivalence `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`:** the unshared
communication game `xorKWCompose f g` is isomorphic to the Karchmer–Wigderson game of
`xorComposeFn f g` on `d * m + d * m` bits. -/
theorem ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (f : BooleanFunction (d * m)) (g : BitString m → BitString m) :
    Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ =
      (formulaDepth (xorComposeFn f g) : ℕ∞) := by
  have hpos : 0 < d * m + d * m := by have := Nat.mul_pos hd hm; omega
  have : NeZero (d * m + d * m) := ⟨Nat.ne_of_gt hpos⟩
  rw [formulaDepth_eq_ecomplexity (xorComposeFn f g)]
  let embed (a : (Fin d → BitString m) × (Fin d → BitString m)) : BitString (d * m + d * m) :=
    fun k =>
      if hk : k.val < d * m then blocksEquiv.symm a.1 ⟨k.val, hk⟩
      else blocksEquiv.symm a.2 ⟨k.val - d * m, by omega⟩
  let unembed (w : BitString (d * m + d * m)) : (Fin d → BitString m) × (Fin d → BitString m) :=
    (BitString.block fun k : Fin (d * m) => w ⟨k.val, by omega⟩,
     BitString.block fun k : Fin (d * m) => w ⟨d * m + k.val, by omega⟩)
  let decode (k : Fin (d * m + d * m)) : (Fin d × Fin m) ⊕ (Fin d × Fin m) :=
    if hk : k.val < d * m then .inl (finProdFinEquiv.symm ⟨k.val, hk⟩)
    else .inr (finProdFinEquiv.symm ⟨k.val - d * m, by omega⟩)
  let encode : (Fin d × Fin m) ⊕ (Fin d × Fin m) → Fin (d * m + d * m)
    | .inl p => ⟨(finProdFinEquiv p).val, by have := (finProdFinEquiv p).isLt; omega⟩
    | .inr p => ⟨d * m + (finProdFinEquiv p).val, by have := (finProdFinEquiv p).isLt; omega⟩
  have heval (a : (Fin d → BitString m) × (Fin d → BitString m)) :
      xorComposeFn f g (embed a) = xorBlockCompose f g a.1 a.2 := by
    dsimp only [xorComposeFn]
    have hX : (fun k : Fin (d * m) => embed a ⟨k.val, by omega⟩) = blocksEquiv.symm a.1 :=
      funext fun k => by simp only [embed, k.isLt, ↓reduceDIte]
    have hY : (fun k : Fin (d * m) => embed a ⟨d * m + k.val, by omega⟩) =
        blocksEquiv.symm a.2 := funext fun k => by
      have hge : ¬ (d * m + k.val < d * m) := by omega
      simp only [embed, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hX, hY, block_blocksEquiv_symm, block_blocksEquiv_symm]
  apply le_antisymm
  · refine ecomplexity_le_of_comap_map embed embed decode fun a _ b _ k hk => ?_
    rw [xorKWCompose_iff]
    rintro ⟨ha, hb⟩
    have hdiff : embed a k ≠ embed b k := hk ((heval a).trans ha) ((heval b).trans hb)
    simp only [decode]
    dsimp only [embed] at hdiff
    split_ifs at hdiff ⊢ with hlt <;>
      simpa only [blocksEquiv_symm_apply, differsAt_iff] using hdiff
  · refine ecomplexity_le_of_comap_map unembed unembed encode fun x hx y hy z hz => ?_
    have hres := (xorKWCompose_iff.mp (hz trivial trivial)) ⟨hx, hy⟩
    cases z with
    | inl idx | inr idx =>
      simpa only [encode, unembed, BitString.block_apply, differsAt_iff] using hres

/-- **Weak XOR-KRW composition conjecture** [MihajlinSmal2021]: there exist `ε > 0` and `c : ℝ`
such that for all `1 ≤ d`, `1 ≤ m`, and every surjective `f : BooleanFunction (d * m)`, there
exists a vector function `g : BitString m → BitString m` satisfying
`formulaDepth f + ε * m ≤ CC(xorKWCompose f g) + c` (equivalently
`formulaDepth f + ε * m ≤ formulaDepth (xorComposeFn f g) + c`).
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakXORKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {d m : ℕ} (f : BooleanFunction (d * m)),
    1 ≤ d → 1 ≤ m → Function.Surjective f →
    ∃ g : BitString m → BitString m,
      (formulaDepth f : ℝ) + ε * (m : ℝ) ≤
        ((Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ).toNat : ℝ) + c

/-- Decode a flat `(2 ^ m * m)`-bit truth table `T` as a vector function
`BitString m → BitString m`: on input `y : BitString m`, coordinate `j : Fin m` looks up bit
`finProdFinEquiv (idx, j)` of `T`, where `idx = binaryValue (List.ofFn y)`. -/
@[expose] def vecTableFn (m : ℕ) (T : BitString (2 ^ m * m)) : BitString m → BitString m :=
  fun y j => tableFn m (fun idx : Fin (2 ^ m) => T (finProdFinEquiv (idx, j))) y

/-- Encode any vector function `g : BitString m → BitString m` as a `(2 ^ m * m)`-bit string. -/
@[expose] def vecTableOfFn {m : ℕ} (g : BitString m → BitString m) : BitString (2 ^ m * m) :=
  blocksEquiv.symm fun idx : Fin (2 ^ m) => g (ofList m (binaryWord m idx.val))

@[simp] theorem vecTableFn_vecTableOfFn {m : ℕ} (g : BitString m → BitString m) (y : BitString m) :
    vecTableFn m (vecTableOfFn g) y = g y := by
  funext j
  dsimp only [vecTableFn, vecTableOfFn]
  have hrow : (fun idx : Fin (2 ^ m) =>
      blocksEquiv.symm (fun idx' : Fin (2 ^ m) => g (ofList m (binaryWord m idx'.val)))
        (finProdFinEquiv (idx, j))) = tableOfFn (fun u => g u j) := by
    funext idx
    rw [blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [hrow, tableFn_tableOfFn]

private theorem two_pow_succ_mul_eq (m k : ℕ) :
    2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := by
  rw [pow_succ]
  ring

/-- `k`-fold iterated unshared XOR-composition `iterXorFn k gs : BooleanFunction (2 ^ k * m)`
applying `gs 0, ..., gs (k - 1) : BitString m → BitString m` from outermost to innermost layer
[MihajlinSmal2021]. -/
@[expose] def iterXorFn {m : ℕ} :
    (k : ℕ) → (Fin k → BitString m → BitString m) → BooleanFunction (2 ^ k * m)
  | 0, _ => fun x => if h : 0 < 2 ^ 0 * m then x ⟨0, h⟩ else false
  | k + 1, gs => fun w =>
      xorComposeFn (iterXorFn k (fun r => gs r.succ)) (gs 0) (fun i => w ⟨i.val, by
        rw [two_pow_succ_mul_eq]; exact i.isLt⟩)

private theorem surjective_xorComposeFn {d m : ℕ} {f : BooleanFunction (d * m)}
    (g : BitString m → BitString m) (hf : Function.Surjective f) :
    Function.Surjective (xorComposeFn f g) := by
  intro b
  obtain ⟨u, hu⟩ := hf b
  let shift : BitString (d * m) := blocksEquiv.symm fun _ : Fin d => g 0
  let X : BitString (d * m) := u + shift
  let w : BitString (d * m + d * m) := fun k =>
    if hk : k.val < d * m then X ⟨k.val, hk⟩ else false
  refine ⟨w, ?_⟩
  dsimp only [xorComposeFn, xorBlockCompose]
  have hX : (fun k : Fin (d * m) => w ⟨k.val, by omega⟩) = X := by
    funext k; dsimp only [w]; simp only [k.isLt, ↓reduceDIte]
  have hY : (fun k : Fin (d * m) => w ⟨d * m + k.val, by omega⟩) = 0 := by
    funext k; dsimp only [w]
    have hge : ¬ (d * m + k.val < d * m) := by omega
    simp only [hge, ↓reduceDIte]
    rfl
  rw [hX, hY, ← hu]
  congr 1
  funext k
  simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, X, shift]
  have hzero : BitString.block (0 : BitString (d * m)) (finProdFinEquiv.symm k).1 = 0 :=
    funext fun _ => rfl
  rw [hzero, Equiv.apply_symm_apply]
  simp only [Bool.add_eq_xor]
  cases u k <;> cases g 0 (finProdFinEquiv.symm k).2 <;> decide

private theorem surjective_iterXorFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (gs : Fin k → BitString m → BitString m), Function.Surjective (iterXorFn k gs)
  | 0, _ => fun b => ⟨fun _ => b, by
      dsimp only [iterXorFn]
      have hpos : 0 < 2 ^ 0 * m := by simp only [pow_zero, one_mul]; omega
      simp only [hpos, ↓reduceDIte]⟩
  | k + 1, gs => by
      intro b
      obtain ⟨w, hw⟩ := surjective_xorComposeFn (gs 0) (surjective_iterXorFn hm k _) b
      refine ⟨fun i => w ⟨i.val, by rw [← two_pow_succ_mul_eq]; exact i.isLt⟩, ?_⟩
      simpa only [iterXorFn] using hw

private theorem formulaDepth_iterXorFn_succ {m k : ℕ}
    (gs : Fin (k + 1) → BitString m → BitString m) :
    formulaDepth (iterXorFn (k + 1) gs) =
      formulaDepth (xorComposeFn (iterXorFn k (fun r => gs r.succ)) (gs 0)) :=
  have heq : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := two_pow_succ_mul_eq m k
  le_antisymm
    (formulaDepth_le_of_literal_sub
      (fun i => Cslib.Circuits.Formula.input ⟨i.val, by rw [heq]; exact i.isLt⟩)
      (fun _ => rfl) fun _ => rfl)
    (formulaDepth_le_of_literal_sub
      (fun i => Cslib.Circuits.Formula.input ⟨i.val, by rw [← heq]; exact i.isLt⟩)
      (fun _ => rfl) fun _ => rfl)

/-- Block width `m(n) = ⌊log₂ n / 3⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 3

/-- Iteration depth `k(n) = ⌊log₂ n / 6⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwDepthParam (n : ℕ) : ℕ := Nat.log 2 n / 6

theorem xorKrwInputBound_le {n : ℕ} (hn : 4096 ≤ n) :
    xorKrwDepthParam n * (2 ^ xorKrwBlockSize n * xorKrwBlockSize n) +
      2 ^ xorKrwDepthParam n * xorKrwBlockSize n ≤ n := by
  set m := xorKrwBlockSize n
  set k := xorKrwDepthParam n
  have hlog12 : 12 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 12 ≤ n)
  have hm4 : 4 ≤ m := by change 4 ≤ Nat.log 2 n / 3; omega
  have hkm : k ≤ m := by change Nat.log 2 n / 6 ≤ Nat.log 2 n / 3; omega
  have hsq : m ^ 2 ≤ 2 ^ m := sq_le_two_pow_of_four_le_local hm4
  have htbl : k * (2 ^ m * m) ≤ 2 ^ (2 * m) := by
    have hkm2 : k * m ≤ 2 ^ m := (Nat.mul_le_mul_right m hkm).trans (by nlinarith)
    calc k * (2 ^ m * m) = (k * m) * 2 ^ m := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hkm2
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hleaf : 2 ^ k * m ≤ 2 ^ (2 * m) := by
    have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hkm
    have h2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    calc 2 ^ k * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hsum : 2 ^ (2 * m) + 2 ^ (2 * m) ≤ 2 ^ (3 * m) := by
    have hexp : 2 * m + 1 ≤ 3 * m := by omega
    calc 2 ^ (2 * m) + 2 ^ (2 * m) = 2 ^ (2 * m + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right two_pos hexp
  have h3m : 2 ^ (3 * m) ≤ n := by
    have hle : 3 * m ≤ Nat.log 2 n := by change 3 * (Nat.log 2 n / 3) ≤ Nat.log 2 n; omega
    exact (Nat.pow_le_pow_right two_pos hle).trans (Nat.pow_log_le_self 2 (by omega))
  omega

/-- Slice `n` of the explicit unshared XOR-KRW iterated vector-table language: for `n ≥ 4096`,
reads `k` independent `(2 ^ m * m)`-bit vector truth tables `T_0, ..., T_{k-1}` followed by a
`(2 ^ k * m)`-bit leaf input `x`, and evaluates `iterXorFn k (r ↦ vecTableFn m (T r)) x`. -/
@[expose] def iterXorKrwSlice (n : ℕ) : BooleanFunction n :=
  if hn : 4096 ≤ n then
    let m := xorKrwBlockSize n
    let k := xorKrwDepthParam n
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
    fun w =>
      let tablesFlat : BitString (k * (2 ^ m * m)) := fun i => w ⟨i.val, by omega⟩
      let x : BitString (2 ^ k * m) := fun i => w ⟨k * (2 ^ m * m) + i.val, by omega⟩
      iterXorFn k (fun r => vecTableFn m (BitString.block tablesFlat r)) x
  else
    fun _ => false

/-- Explicit polynomial-time unshared XOR-KRW iterated truth-table language
`Language.ofSlices iterXorKrwSlice` [MihajlinSmal2021]. -/
@[expose] def iterXorKrwLang : Language Bool :=
  Language.ofSlices iterXorKrwSlice

private theorem flatten_ofFn_ofFn :
    ∀ {d m : ℕ} (F : Fin d → BitString m),
      (List.ofFn fun i : Fin d => List.ofFn (F i)).flatten = List.ofFn (blocksEquiv.symm F)
  | 0, _, _ => by
      simp only [List.ofFn_zero, List.flatten_nil, zero_mul]
  | d + 1, m, F => by
      rw [List.ofFn_succ, List.flatten_cons, flatten_ofFn_ofFn (fun i => F i.succ)]
      have hdm : (d + 1) * m = m + d * m := by ring
      refine List.ext_getElem ?_ fun p hp _ => ?_
      · simp only [List.length_append, List.length_ofFn, hdm]
      · simp only [List.length_append, List.length_ofFn] at hp
        simp only [List.getElem_ofFn, blocksEquiv_symm_apply]
        by_cases hpm : p < m
        · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hpm)]
          simp only [List.getElem_ofFn]
          have hpair : finProdFinEquiv.symm (⟨p, by omega⟩ : Fin ((d + 1) * m)) = (0, ⟨p, hpm⟩) :=
            finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, mul_zero, add_zero]))
          rw [hpair]
        · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn, blocksEquiv_symm_apply]
          let q := finProdFinEquiv.symm (⟨p - m, by omega⟩ : Fin (d * m))
          have hq : q.2.val + m * q.1.val = p - m :=
            congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨p - m, by omega⟩ : Fin (d * m)))
          have hpair : finProdFinEquiv.symm (⟨p, by omega⟩ : Fin ((d + 1) * m)) = (q.1.succ, q.2) :=
            finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_succ, mul_add, mul_one]
              omega))
          rw [hpair]

/-- One bottom-up unshared XOR-composition evaluation step on `(tablesRem, cur)`: pops the front
`(twoPowM * m)`-bit vector truth table `tbl`, evaluates it on every `m`-bit block of the second
half `right` of `cur`, flattens the resulting `m`-bit vectors, and XORs them with the first half
`left` of `cur`. -/
private def xorKrwListStep (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    List Bool × List Bool :=
  let tblSize := twoPowM * m
  let tbl := acc.1.take tblSize
  let tablesNext := acc.1.drop tblSize
  let half := acc.2.length / 2
  let left := acc.2.take half
  let right := acc.2.drop half
  let rows := listRows (right.length / m) m right
  let gVec := rows.flatMap fun row =>
    (tbl.drop (boundedBinaryValue twoPowM row * m)).take m
  (tablesNext, left.zipWith xor gVec)

private theorem length_xorKrwListStep_le (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    (xorKrwListStep m twoPowM acc).1.length ≤ acc.1.length ∧
      (xorKrwListStep m twoPowM acc).2.length ≤ acc.2.length := by
  refine ⟨?_, ?_⟩
  · simp only [xorKrwListStep, List.length_drop]
    exact Nat.sub_le _ _
  · simp only [xorKrwListStep, List.length_zipWith, List.length_take]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)

private theorem length_iterate_xorKrwListStep_le (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    ∀ i : ℕ, ((xorKrwListStep m twoPowM)^[i] acc).1.length ≤ acc.1.length ∧
      ((xorKrwListStep m twoPowM)^[i] acc).2.length ≤ acc.2.length
  | 0 => ⟨le_rfl, le_rfl⟩
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      have h1 := length_xorKrwListStep_le m twoPowM ((xorKrwListStep m twoPowM)^[i] acc)
      have h2 := length_iterate_xorKrwListStep_le m twoPowM acc i
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem xorKrwListStep_ofFn {m j : ℕ} (hm : 0 < m) (T : BitString (2 ^ m * m))
    (tablesTail : List Bool) (x : BitString (2 ^ (j + 1) * m)) :
    xorKrwListStep m (2 ^ m) (List.ofFn T ++ tablesTail, List.ofFn x) =
      (tablesTail, List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) =>
        BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨k.val, by rw [two_pow_succ_mul_eq]; omega⟩) i +
          vecTableFn m T (BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨2 ^ j * m + k.val, by rw [two_pow_succ_mul_eq]; omega⟩) i))) := by
  have hlen : 2 ^ (j + 1) * m = 2 ^ j * m + 2 ^ j * m := two_pow_succ_mul_eq m j
  have htakeT : (List.ofFn T ++ tablesTail).take (2 ^ m * m) = List.ofFn T := by
    rw [List.take_left' (List.length_ofFn)]
  have hdropT : (List.ofFn T ++ tablesTail).drop (2 ^ m * m) = tablesTail := by
    rw [List.drop_left' (List.length_ofFn)]
  have hhalf : (List.ofFn x).length / 2 = 2 ^ j * m := by
    rw [List.length_ofFn, hlen]; omega
  let X : BitString (2 ^ j * m) := fun k => x ⟨k.val, by rw [hlen]; omega⟩
  let Y : BitString (2 ^ j * m) := fun k => x ⟨2 ^ j * m + k.val, by rw [hlen]; omega⟩
  have hleft : (List.ofFn x).take ((List.ofFn x).length / 2) = List.ofFn X := by
    rw [hhalf]
    refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn, hlen]; omega)
      fun i hi _ => by simp only [List.getElem_take, List.getElem_ofFn, X]
  have hright : (List.ofFn x).drop ((List.ofFn x).length / 2) = List.ofFn Y := by
    rw [hhalf]
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn, hlen]; omega)
      fun i hi _ => by simp only [List.getElem_drop, List.getElem_ofFn, Y]
  dsimp only [xorKrwListStep]
  rw [htakeT, hdropT, hleft, hright]
  refine Prod.ext rfl ?_
  have hdiv : (List.ofFn Y).length / m = 2 ^ j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [hdiv, listRows_ofFn (k := 2 ^ j) (m := m) Y]
  have hrowLookup (i : Fin (2 ^ j)) :
      ((List.ofFn T).drop
        (boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) * m)).take m =
        List.ofFn (vecTableFn m T (BitString.block Y i)) := by
    have hlt : binaryValue (List.ofFn (BitString.block Y i)) < 2 ^ m := by
      simpa only [List.length_ofFn] using
        binaryValue_lt_two_pow (List.ofFn (BitString.block Y i))
    have hbd : boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) =
        binaryValue (List.ofFn (BitString.block Y i)) := by
      rw [boundedBinaryValue_eq, Nat.min_eq_right hlt.le]
    rw [hbd]
    refine List.ext_getElem ?_ fun r hr _ => ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : (binaryValue (List.ofFn (BitString.block Y i)) + 1) * m ≤ 2 ^ m * m :=
        Nat.mul_le_mul_right m hlt
      have hmul' : binaryValue (List.ofFn (BitString.block Y i)) * m + m ≤ 2 ^ m * m := by
        nlinarith
      omega
    · simp only [List.length_take, List.length_drop, List.length_ofFn] at hr
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, vecTableFn, tableFn]
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      ring
  have hflat : (List.ofFn fun i : Fin (2 ^ j) => List.ofFn (BitString.block Y i)).flatMap
      (fun row => ((List.ofFn T).drop (boundedBinaryValue (2 ^ m) row * m)).take m) =
      List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) => vecTableFn m T (BitString.block Y i)) := by
    have hflat_map (l : List (List Bool)) (f : List Bool → List Bool) :
        l.flatMap f = (l.map f).flatten := by
      rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
    rw [hflat_map, List.map_ofFn]
    have hfn : (fun i : Fin (2 ^ j) =>
        ((List.ofFn T).drop
          (boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) * m)).take m) =
        fun i : Fin (2 ^ j) => List.ofFn (vecTableFn m T (BitString.block Y i)) :=
      funext hrowLookup
    rw [show ((fun row => ((List.ofFn T).drop (boundedBinaryValue (2 ^ m) row * m)).take m) ∘
        fun i : Fin (2 ^ j) => List.ofFn (BitString.block Y i)) =
        fun i : Fin (2 ^ j) => List.ofFn (vecTableFn m T (BitString.block Y i)) from hfn]
    exact flatten_ofFn_ofFn _
  rw [hflat]
  refine List.ext_getElem ?_ fun p hp _ => ?_
  · simp only [List.length_zipWith, List.length_ofFn, min_self]
  · simp only [List.length_zipWith, List.length_ofFn, min_self] at hp
    simp only [List.getElem_zipWith, List.getElem_ofFn, blocksEquiv_symm_apply, Pi.add_apply,
      Bool.add_eq_xor, BitString.block_apply, Prod.mk.eta, Equiv.apply_symm_apply, X, Y]

private theorem iterate_xorKrwListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (Ts : Fin k → BitString (2 ^ m * m)) (x : BitString (2 ^ k * m)),
      (((xorKrwListStep m (2 ^ m))^[k]
          ((List.ofFn fun r : Fin k => List.ofFn (Ts r)).flatten, List.ofFn x)).2[0]?).getD false =
        iterXorFn k (fun r => vecTableFn m (Ts r)) x
  | 0, _, x => by
      have hpos : 0 < 2 ^ 0 * m := by simp only [pow_zero, one_mul]; exact hm
      have hlen0 : 0 < (List.ofFn x).length := by rw [List.length_ofFn]; exact hpos
      simp only [Function.iterate_zero, id_eq, iterXorFn, hpos, ↓reduceDIte,
        List.getElem?_eq_getElem hlen0, Option.getD_some, List.getElem_ofFn]
  | k + 1, Ts, x => by
      rw [Function.iterate_succ_apply, List.ofFn_succ, List.flatten_cons,
        xorKrwListStep_ofFn hm (Ts 0) _ x]
      exact iterate_xorKrwListStep_ofFn hm k (fun r => Ts r.succ) _

private theorem iterXorKrwSlice_ofList (w : List Bool) :
    iterXorKrwSlice w.length (ofList w.length w) =
      let m := xorKrwBlockSize w.length
      let k := xorKrwDepthParam w.length
      let tblTotal := k * (2 ^ m * m)
      if 4096 ≤ w.length then
        (((xorKrwListStep m (2 ^ m))^[k]
          (w.take tblTotal, (w.drop tblTotal).take (2 ^ k * m))).2[0]?).getD false
      else false := by
  dsimp only
  by_cases hn : 4096 ≤ w.length
  · simp only [iterXorKrwSlice, hn, ↓reduceDIte, ↓reduceIte]
    set m := xorKrwBlockSize w.length
    set k := xorKrwDepthParam w.length
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ w.length := xorKrwInputBound_le hn
    have hmpos : 0 < m := by
      have hlog12 : 12 ≤ Nat.log 2 w.length :=
        Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 12 ≤ w.length)
      change 0 < Nat.log 2 w.length / 3; omega
    have hTflat := drop_take_ofList_eq_ofFn w (off := 0) (len := k * (2 ^ m * m)) (by omega)
    simp only [List.drop_zero, zero_add] at hTflat
    have hT : w.take (k * (2 ^ m * m)) =
        (List.ofFn fun r : Fin k => List.ofFn (BitString.block
          (fun i : Fin (k * (2 ^ m * m)) => ofList w.length w ⟨i.val, by omega⟩) r)).flatten := by
      rw [hTflat, flatten_ofFn_ofFn, blocksEquiv_symm_block]
    have hx := drop_take_ofList_eq_ofFn w (off := k * (2 ^ m * m)) (len := 2 ^ k * m) hb
    rw [hT, hx, iterate_xorKrwListStep_ofFn hmpos k]
  · simp only [iterXorKrwSlice, hn, ↓reduceDIte, ↓reduceIte]

/-- **Machine-checked polynomial-time uniformity (`iterXorKrwLang ∈ P encBits`)**:
`iterXorKrwLang` is decided in polynomial time on canonical multi-tape Turing machines. -/
theorem iterXorKrwLang_mem_P : (iterXorKrwLang : Set (List Bool)) ∈ P encBits := by
  have hlen := ComputableInPolyTime.length_bits
  have hlog : ComputableInPolyTime (fun w : List Bool => Nat.log 2 w.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp hlen
  have hm : ComputableInPolyTime (fun w : List Bool => xorKrwBlockSize w.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_div' hlog (.const 3)
  have hk : ComputableInPolyTime (fun w : List Bool => xorKrwDepthParam w.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_div' hlog (.const 6)
  have htwoPow : ComputableInPolyTime
      (fun w : List Bool => 2 ^ xorKrwBlockSize w.length) encBits encUnary :=
    polyTime_two_pow_of_le_log hm fun _ => Nat.div_le_self _ _
  have htwoPowK : ComputableInPolyTime
      (fun w : List Bool => 2 ^ xorKrwDepthParam w.length) encBits encUnary :=
    polyTime_two_pow_of_le_log hk fun _ => Nat.div_le_self _ _
  have htblTotal := ComputableInPolyTime.unary_mul' hk (ComputableInPolyTime.unary_mul' htwoPow hm)
  have hleafLen := ComputableInPolyTime.unary_mul' htwoPowK hm
  let encState : List Bool × List Bool ↪ List Bool := encProd encBits encBits
  have hinit : ComputableInPolyTime
      (fun w : List Bool =>
        (w.take (xorKrwDepthParam w.length *
            (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length)),
         (w.drop (xorKrwDepthParam w.length *
            (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length))).take
          (2 ^ xorKrwDepthParam w.length * xorKrwBlockSize w.length)))
      encBits encState :=
    ComputableInPolyTime.pair
      (ComputableInPolyTime.bitsTakeWithInput .id' htblTotal)
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput .id' htblTotal) hleafLen)
  have hpar : ComputableInPolyTime
      (fun w : List Bool => (xorKrwBlockSize w.length, 2 ^ xorKrwBlockSize w.length))
      encBits (encProd encUnary encUnary) :=
    ComputableInPolyTime.pair hm htwoPow
  let encStepIn : (ℕ × ℕ) × (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encUnary) encState
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => xorKrwListStep p.1.1 p.1.2 p.2)
      encStepIn encState := by
    have hparP := ComputableInPolyTime.fst (encProd encUnary encUnary) encState
    have hmP := (ComputableInPolyTime.fst encUnary encUnary).comp hparP
    have htwoP := (ComputableInPolyTime.snd encUnary encUnary).comp hparP
    have htblSizeP := ComputableInPolyTime.unary_mul' htwoP hmP
    have haccP := ComputableInPolyTime.snd (encProd encUnary encUnary) encState
    have htablesP := (ComputableInPolyTime.fst encBits encBits).comp haccP
    have hcurP := (ComputableInPolyTime.snd encBits encBits).comp haccP
    have htblP := ComputableInPolyTime.bitsTakeWithInput htablesP htblSizeP
    have hhalfP := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.length_bits.comp hcurP) (.const 2)
    have hrightP := ComputableInPolyTime.bitsDropWithInput hcurP hhalfP
    have hrowsP := ComputableInPolyTime.bitsRowsWithInput
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.length_bits.comp hrightP) hmP)
      hmP hrightP
    let stepLookup (p : (ℕ × ℕ) × (List Bool × List Bool)) (row : List Bool) : List Bool :=
      ((p.2.1.take (p.1.2 * p.1.1)).drop (boundedBinaryValue p.1.2 row * p.1.1)).take p.1.1
    have hlookup : ComputableInPolyTime (fun q => stepLookup q.1 q.2)
        (encProd encStepIn encBits) encBits := by
      have hq1 := ComputableInPolyTime.fst encStepIn encBits
      have hmQ := hmP.comp hq1
      have hidxQ := ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (htwoP.comp hq1) (ComputableInPolyTime.snd encStepIn encBits)
      exact ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (htblP.comp hq1)
          (ComputableInPolyTime.unary_mul' hidxQ hmQ)) hmQ
    exact ComputableInPolyTime.pair
      (ComputableInPolyTime.bitsDropWithInput htablesP htblSizeP)
      (ComputableInPolyTime.bitsZipWithInput xor
        (ComputableInPolyTime.bitsTakeWithInput hcurP hhalfP)
        (ComputableInPolyTime.flatMapToBitsWithInput hrowsP hlookup))
  have hbound :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 4) hlen) (.const 4)
  exact ofSlices_mem_P_of_iteratedHead iterXorKrwSlice 4096 (encProd encUnary encUnary) encState
    (fun w => (xorKrwBlockSize w.length, 2 ^ xorKrwBlockSize w.length))
    (fun w => xorKrwDepthParam w.length)
    (fun w =>
      (w.take (xorKrwDepthParam w.length *
         (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length)),
       (w.drop (xorKrwDepthParam w.length *
         (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length))).take
        (2 ^ xorKrwDepthParam w.length * xorKrwBlockSize w.length)))
    (fun p => xorKrwListStep p.1 p.2) Prod.snd hpar hk hinit hstep
    (ComputableInPolyTime.snd encBits encBits)
    (fun w => 4 * w.length + 4)
    (by simpa only [encUnary_apply, List.length_replicate] using hbound.polyBounded)
    (fun w i _ => by
      set initPair :=
        (w.take (xorKrwDepthParam w.length *
           (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length)),
         (w.drop (xorKrwDepthParam w.length *
           (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length))).take
          (2 ^ xorKrwDepthParam w.length * xorKrwBlockSize w.length))
      have hle := length_iterate_xorKrwListStep_le (xorKrwBlockSize w.length)
        (2 ^ xorKrwBlockSize w.length) initPair i
      have h1 : initPair.1.length ≤ w.length := by rw [List.length_take]; exact Nat.min_le_right _ _
      have h2 : initPair.2.length ≤ w.length := by
        rw [List.length_take, List.length_drop]; exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
      dsimp only [encState]
      simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]; omega)
    iterXorKrwSlice_ofList

/-- Unconditional restriction lower bound: fixing the `k` vector truth tables of
`iterXorKrwSlice n` to `vecTableOfFn (gs r)` embeds `iterXorFn k gs` without increasing formula
depth. -/
theorem formulaDepth_iterXorFn_le_iterXorKrwSlice {n : ℕ} (hn : 4096 ≤ n)
    (gs : Fin (xorKrwDepthParam n) →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n)) :
    formulaDepth (iterXorFn (xorKrwDepthParam n) gs) ≤ formulaDepth (iterXorKrwSlice n) := by
  let m := xorKrwBlockSize n
  let k := xorKrwDepthParam n
  have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
  let tablesConst : BitString (k * (2 ^ m * m)) :=
    blocksEquiv.symm fun r : Fin k => vecTableOfFn (gs r)
  let s : Fin n → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (2 ^ k * m) := fun i =>
    if h1 : i.val < k * (2 ^ m * m) then Cslib.Circuits.Formula.const (tablesConst ⟨i.val, h1⟩)
    else if h2 : i.val < k * (2 ^ m * m) + 2 ^ k * m then
      Cslib.Circuits.Formula.input ⟨i.val - k * (2 ^ m * m), by omega⟩
    else Cslib.Circuits.Formula.const false
  refine formulaDepth_le_of_literal_sub s
    (fun i => by
      dsimp only [s]; split_ifs
      · exact depthWith_binaryCost_const_eq_zero _
      · exact rfl
      · exact depthWith_binaryCost_const_eq_zero _)
    fun x => ?_
  simp only [iterXorKrwSlice, hn, ↓reduceDIte]
  have hT : (fun i : Fin (k * (2 ^ m * m)) => (s ⟨i.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation x) = tablesConst :=
    funext fun i => by simp only [s, i.isLt, ↓reduceDIte, Cslib.Circuits.Formula.eval_const]
  have hx : (fun i : Fin (2 ^ k * m) => (s ⟨k * (2 ^ m * m) + i.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation x) = x := funext fun i => by
    have h1 : ¬ (k * (2 ^ m * m) + i.val < k * (2 ^ m * m)) := by omega
    have h2 : k * (2 ^ m * m) + i.val < k * (2 ^ m * m) + 2 ^ k * m := by omega
    simp only [s, h1, ↓reduceDIte, h2, Cslib.Circuits.Formula.eval_input, Nat.add_sub_cancel_left]
  have hgs : (fun r : Fin k => vecTableFn m (BitString.block
      (fun i : Fin (k * (2 ^ m * m)) => (s ⟨i.val, by omega⟩).eval
        Cslib.Circuits.Boolean.interpretation x) r)) = gs := by
    funext r y
    rw [hT]; dsimp only [tablesConst]
    rw [congrFun (block_blocksEquiv_symm (fun r' : Fin k => vecTableOfFn (gs r'))) r,
      vecTableFn_vecTableOfFn]
  rw [hgs, hx]

/-- **Mihajlin–Smal (CCC 2021) (`WeakXORKRWConjecture → iterXorKrwLang ∉ NC¹`):**
assuming `WeakXORKRWConjecture` for the unshared blockwise XOR-composition `f ⊞ g`, the explicit
polynomial-time language `iterXorKrwLang` does not belong to non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem iterXorKrwLang_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    iterXorKrwLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hxor
  refine notMem_NC_one_of_depth_amplification iterXorKrwLang (α := 2 * ε) (β := 7) (c := c)
    (by positivity) fun M => ?_
  set t := max 2 (M + 1)
  set n := 2 ^ (6 * t)
  have hn4096 : 4096 ≤ n :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ 6 * t))
  have hlogn : Nat.log 2 n = 6 * t := Nat.log_pow one_lt_two (6 * t)
  have hm_eq : xorKrwBlockSize n = 2 * t := by rw [xorKrwBlockSize, hlogn]; omega
  have hk_eq : xorKrwDepthParam n = t := by rw [xorKrwDepthParam, hlogn]; omega
  have hm_pos : 1 ≤ xorKrwBlockSize n := by omega
  have hind : ∀ j : ℕ, ∃ gs : Fin j →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n),
      (j : ℝ) * (ε * (xorKrwBlockSize n : ℝ) - c) ≤ (formulaDepth (iterXorFn j gs) : ℝ) := by
    intro j
    induction j with
    | zero => exact ⟨Fin.elim0, by simp only [Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _⟩
    | succ j ih =>
      obtain ⟨gs', hgs'⟩ := ih
      obtain ⟨g₀, hg₀⟩ := hstep (iterXorFn j gs') Nat.one_le_two_pow hm_pos
        (surjective_iterXorFn hm_pos j gs')
      rw [ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn Nat.one_le_two_pow hm_pos,
        ENat.toNat_natCast] at hg₀
      refine ⟨Fin.cons g₀ gs', ?_⟩
      have hsucc : formulaDepth (iterXorFn (j + 1) (Fin.cons g₀ gs')) =
          formulaDepth (xorComposeFn (iterXorFn j gs') g₀) := by
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          formulaDepth_iterXorFn_succ (Fin.cons g₀ gs')
      rw [hsucc]; push_cast; rw [add_mul, one_mul]; linarith
  obtain ⟨gs, hgs⟩ := hind (xorKrwDepthParam n)
  have ht_gt : M < t := by omega
  refine ⟨n, t, (t : ℝ), by exact_mod_cast ht_gt, by exact_mod_cast ht_gt, ?_, ?_⟩
  · rw [hlogn]; push_cast; linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast (by omega : 1 ≤ t)]
  · have hrest : (formulaDepth (iterXorFn (xorKrwDepthParam n) gs) : ℝ) ≤
        (formulaDepth (iterXorKrwLang.slice n) : ℝ) := by
      simpa only [iterXorKrwLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (formulaDepth_iterXorFn_le_iterXorKrwSlice hn4096 gs)
    have hgs' := hgs.trans hrest
    rw [hk_eq, hm_eq] at hgs'
    refine (le_of_eq ?_).trans hgs'
    push_cast; ring

/-- **Mihajlin–Smal (CCC 2021) Separation Reduction (`WeakXORKRWConjecture → P ⊄ NC¹`):**
assuming `WeakXORKRWConjecture`, `iterXorKrwLang ∈ P encBits` lies outside non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem exists_mem_P_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨iterXorKrwLang, iterXorKrwLang_mem_P, iterXorKrwLang_notMem_NC_one_of_weakXORKRW hxor⟩

/-! #### Reverse-direction composition `U_m ⋄_{KRW} KW_g` and `U_n ⊞ KW_g` embedding -/

/-- **Reverse-direction universal-with-function composition `U_m ⋄_{KRW} KW_g`:**
Alice holds `X : Fin m → BitString n`, Bob holds `Y : Fin m → BitString n`; under the promise
`(fun i => g (X i)) ≠ (fun i => g (Y i))`, they must output `(i, j)` with
`DiffersAt (X i) (Y i) j`. -/
def krwURFuncCompose (m : ℕ) {n : ℕ} (g : BooleanFunction n)
    (X Y : Fin m → BitString n) (out : Fin m × Fin n) : Prop :=
  (fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2

@[simp] theorem krwURFuncCompose_iff {m n : ℕ} {g : BooleanFunction n}
    {X Y : Fin m → BitString n} {out : Fin m × Fin n} :
    krwURFuncCompose m g X Y out ↔
      ((fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2) :=
  Iff.rfl

/-- **Vector XOR-composition `U_n ⊞ KW_g`** [MihajlinSmal2021] for `g : BitString n → BitString n`:
Alice holds `(xA, yA)`, Bob holds `(xB, yB)`; under `xA + g yA ≠ xB + g yB`, they must output
either `Sum.inl i` with `DiffersAt xA xB i` or `Sum.inr j` with `DiffersAt yA yB j`. -/
def urXorFuncCompose (n : ℕ) (g : BitString n → BitString n)
    (a b : BitString n × BitString n) (out : Fin n ⊕ Fin n) : Prop :=
  (a.1 + g a.2 ≠ b.1 + g b.2) →
    match out with
    | .inl i => DiffersAt a.1 b.1 i
    | .inr j => DiffersAt a.2 b.2 j

@[simp] theorem urXorFuncCompose_iff {n : ℕ} {g : BitString n → BitString n}
    {a b : BitString n × BitString n} {out : Fin n ⊕ Fin n} :
    urXorFuncCompose n g a b out ↔
      ((a.1 + g a.2 ≠ b.1 + g b.2) →
        match out with
        | .inl i => DiffersAt a.1 b.1 i
        | .inr j => DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Single Boolean function `urXorScalarFn g` on `1 + Nat.clog 2 n + n` bits computing
`b ^^ g w i` for `(b, indexBits i, w)`. -/
@[expose] def urXorScalarFn {n : ℕ} (hn : 1 ≤ n) (g : BitString n → BitString n) :
    BooleanFunction (1 + Nat.clog 2 n + n) :=
  fun z =>
    let b : Bool := z ⟨0, by omega⟩
    let idxBits : BitString (Nat.clog 2 n) := fun k => z ⟨1 + k.val, by omega⟩
    let i : Fin n := ⟨(BitString.equivFin (Nat.clog 2 n) idxBits : ℕ) % n, Nat.mod_lt _ hn⟩
    let w : BitString n := fun j => z ⟨1 + Nat.clog 2 n + j.val, by omega⟩
    xor b (g w i)

/-- **Reduction `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G`:** for every `1 ≤ n` and
`g : BitString n → BitString n`, the vector XOR-composition `urXorFuncCompose n g` reduces with
zero communication overhead to `krwURFuncCompose n (urXorScalarFn hn g)` on `1 + ⌈log₂ n⌉ + n`
bits. -/
theorem ecomplexity_urXorFuncCompose_le_krwURFuncCompose {n : ℕ} (hn : 1 ≤ n)
    (g : BitString n → BitString n) :
    Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn hn g)) Set.univ Set.univ := by
  let emb (a : BitString n × BitString n) : Fin n → BitString (1 + Nat.clog 2 n + n) :=
    fun i k =>
      if h0 : k.val = 0 then a.1 i
      else if h1 : k.val < 1 + Nat.clog 2 n then
        BitString.indexBits i ⟨k.val - 1, by omega⟩
      else a.2 ⟨k.val - (1 + Nat.clog 2 n), by omega⟩
  let dec (out : Fin n × Fin (1 + Nat.clog 2 n + n)) : Fin n ⊕ Fin n :=
    if h0 : out.2.val = 0 then .inl out.1
    else if h1 : out.2.val < 1 + Nat.clog 2 n then .inl out.1
    else .inr ⟨out.2.val - (1 + Nat.clog 2 n), by omega⟩
  have heval (a : BitString n × BitString n) (i : Fin n) :
      urXorScalarFn hn g (emb a i) = (a.1 + g a.2) i := by
    dsimp only [urXorScalarFn]
    have hb : emb a i ⟨0, by omega⟩ = a.1 i := by dsimp only [emb]; simp
    have hidx : (fun k : Fin (Nat.clog 2 n) => emb a i ⟨1 + k.val, by omega⟩) =
        BitString.indexBits i := funext fun k => by
      have hne : 1 + k.val ≠ 0 := by omega
      have hlt : 1 + k.val < 1 + Nat.clog 2 n := by omega
      simp only [emb, hne, ↓reduceDIte, hlt, Nat.add_sub_cancel_left]
    have hw : (fun j : Fin n => emb a i ⟨1 + Nat.clog 2 n + j.val, by omega⟩) = a.2 :=
      funext fun j => by
        have hne : 1 + Nat.clog 2 n + j.val ≠ 0 := by omega
        have hge : ¬ (1 + Nat.clog 2 n + j.val < 1 + Nat.clog 2 n) := by omega
        simp only [emb, hne, ↓reduceDIte, hge, Nat.add_sub_cancel_left]
    have hfin : (⟨(BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i) : ℕ) % n,
        Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext (by simp only [BitString.indexBits, Equiv.apply_symm_apply, Fin.val_castLE,
        Nat.mod_eq_of_lt i.isLt])
    simp only [hb, hidx, hw, hfin]; rfl
  refine ecomplexity_le_of_comap_map emb emb dec fun a _ b _ out hout => ?_
  rw [urXorFuncCompose_iff]
  intro hne
  have hdiff := (krwURFuncCompose_iff.mp (hout trivial trivial)) (by simpa only [heval] using hne)
  dsimp only [dec]; rw [differsAt_iff] at hdiff; dsimp only [emb] at hdiff
  by_cases h0 : out.2.val = 0
  · simp only [h0, ↓reduceDIte] at hdiff ⊢; exact differsAt_iff.mpr hdiff
  · by_cases h1 : out.2.val < 1 + Nat.clog 2 n
    · simp only [h0, h1, ↓reduceDIte] at hdiff; exact absurd rfl hdiff
    · simp only [h0, h1, ↓reduceDIte] at hdiff ⊢; exact differsAt_iff.mpr hdiff

/-- Base lower bounds on `krwURFuncCompose m g`: for surjective `g : BooleanFunction n` and
`2 ≤ m`, `CC(U_m ⋄_{KRW} KW_g) ≥ max m (formulaDepth g)`. -/
theorem max_le_ecomplexity_krwURFuncCompose {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {g : BooleanFunction n} (hg : Function.Surjective g) :
    ((max m (formulaDepth g) : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (krwURFuncCompose m g) Set.univ Set.univ := by
  have hm_le : (m : ℕ∞) ≤ Protocol.ecomplexity (krwURFuncCompose m g) Set.univ Set.univ := by
    obtain ⟨w₁, hw₁⟩ := hg true; obtain ⟨w₀, hw₀⟩ := hg false
    refine (le_ecomplexity_universalRel hm).trans <| ecomplexity_le_of_comap_map
      (fun u : BitString m => fun i => if u i then w₁ else w₀)
      (fun v : BitString m => fun i => if v i then w₁ else w₀) Prod.fst fun u _ v _ out hout => ?_
    rw [universalRel_iff]
    intro huv
    have hgu : (fun i => g (if u i then w₁ else w₀)) = u :=
      funext fun i => by cases u i <;> simp [hw₁, hw₀]
    have hgv : (fun i => g (if v i then w₁ else w₀)) = v :=
      funext fun i => by cases v i <;> simp [hw₁, hw₀]
    have hdiff := (krwURFuncCompose_iff.mp (hout trivial trivial)) (by rw [hgu, hgv]; exact huv)
    exact differsAt_iff.mpr fun heq => hdiff (by simp only [heq])
  have hg_le : (formulaDepth g : ℕ∞) ≤
      Protocol.ecomplexity (krwURFuncCompose m g) Set.univ Set.univ := by
    have : NeZero n := ⟨by omega⟩
    rw [formulaDepth_eq_ecomplexity g]
    refine ecomplexity_le_of_comap_map (fun x _ => x) (fun y _ => y) Prod.snd
      fun x hx y hy out hout => ?_
    have hne : (fun _ : Fin m => g x) ≠ (fun _ : Fin m => g y) := fun h =>
      Bool.noConfusion (hx.symm.trans ((congrFun h ⟨0, by omega⟩).trans hy))
    exact (krwURFuncCompose_iff.mp (hout trivial trivial)) hne
  rcases le_total m (formulaDepth g) with h | h
  · rw [max_eq_right h]; exact hg_le
  · rw [max_eq_left h]; exact hm_le

end XORKRW

/-! ### Section 4: Unconditional `c ≥ 1` additive slack witness for `KRWConjecture` -/

section KRWSlackWitness

private theorem parity_blockCompose_eq (m k : ℕ) :
    parity m ⋄ parity k = parity (m * k) := by
  funext x
  rw [blockCompose_apply]
  change parityOn univ (fun i : Fin m => parityOn univ (BitString.block x i)) = parityOn univ x
  simp only [parityOn_eq_sum, BitString.block_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin k => x (finProdFinEquiv p)) x fun _ => rfl

/-- **Unconditional `c ≥ 1` additive slack witness on `parity 3 ⋄ parity 5 = parity 15`:**
`formulaDepth (parity 3) ≥ 4` (`3^2 = 9 > 8`), `formulaDepth (parity 5) ≥ 5` (`5^2 = 25 > 16`),
and `formulaDepth (parity 15) ≤ 2 * ⌈log₂ 15⌉ = 8`, so
`formulaDepth (parity 3 ⋄ parity 5) + 1 ≤ formulaDepth (parity 3) + formulaDepth (parity 5)`. -/
theorem parity_three_five_formulaDepth_slack :
    formulaDepth (parity 3 ⋄ parity 5) + 1 ≤
      formulaDepth (parity 3) + formulaDepth (parity 5) := by
  have h3 : 4 ≤ formulaDepth (parity 3) :=
    (by decide : 4 ≤ Nat.clog 2 (3 ^ 2)).trans (clog_sq_le_formulaDepth_parity 3)
  have h5 : 5 ≤ formulaDepth (parity 5) :=
    (by decide : 5 ≤ Nat.clog 2 (5 ^ 2)).trans (clog_sq_le_formulaDepth_parity 5)
  have h15 : formulaDepth (parity 3 ⋄ parity 5) ≤ 8 := by
    rw [parity_blockCompose_eq]
    have hle := formulaDepth_parity_le_two_mul_clog 15
    have h8 : 2 * Nat.clog 2 15 ≤ 8 := by decide
    exact hle.trans h8
  omega

/-- Any additive slack constant `c : ℕ` witnessing `KRWConjecture` must satisfy `1 ≤ c` (refuting
strict zero-slack additivity `c = 0`). -/
theorem one_le_of_krwConjecture_witness {c : ℕ}
    (hc : ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
      Function.Surjective f → Function.Surjective g →
      formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c) :
    1 ≤ c := by
  have h3surj : Function.Surjective (parity 3) :=
    surjective_of_pos_formulaDepth
      (lt_of_lt_of_le (by decide : 0 < 4)
        ((by decide : 4 ≤ Nat.clog 2 (3 ^ 2)).trans (clog_sq_le_formulaDepth_parity 3)))
  have h5surj : Function.Surjective (parity 5) :=
    surjective_of_pos_formulaDepth
      (lt_of_lt_of_le (by decide : 0 < 5)
        ((by decide : 5 ≤ Nat.clog 2 (5 ^ 2)).trans (clog_sq_le_formulaDepth_parity 5)))
  have hbound := hc (parity 3) (parity 5) h3surj h5surj
  have hslack := parity_three_five_formulaDepth_slack
  omega

end KRWSlackWitness

end Cslib.Communication
