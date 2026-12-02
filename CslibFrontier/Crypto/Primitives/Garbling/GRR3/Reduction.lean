/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Simulator
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Word-level hybrid PRF reduction for GRR3

This module lifts the typed GRR3 hybrid proof (`CslibFrontier.Crypto.Primitives.Garbling.GRR3`)
from fixed-circuit `View3` objects to the word-level garbling scheme `GRR3.scheme family`.

Given a two-stage `prv.sim` adversary `B` and a wire-count bound `P : ℕ → ℕ`, `prvSimReduction`
runs `(B k).choose ()` to obtain `(query, state)`. When `query.input.length = query.fn.val.n` and
`8 * query.fn.val.q ≤ 2 ^ k`, it samples hybrid coins `hybCoinLen k n m q`, draws a dyadic hybrid
index `j ← sampleDyadicIndex (P k)`, queries the label oracle at all `8 * q` gate-slot tweaks
`tweak k g r a` via `replyStepWord`, computes the word-level hybrid view `hybViewWord`, and passes
`some view` to `(B k).guess state`. Against any deterministic label table `T` read through
`labelCodec k`, this matches the typed `reduction3Step` (`eval_run_prvSimReduction`), yielding
both the exact advantage identity `prvSimAdvantage_simWord_eq` and the uniform strict oracle-PPT
bound `isOraclePPT_prvSimReduction`.

## Main definitions

* `Cslib.Crypto.Garbling.GRR3.hybCoinLen`: hybrid coin length
  `(n + m) + (2 * n + q) * (k + 1) + (3 * q + 8 * q) * (k + 2)`.
* `Cslib.Crypto.Garbling.GRR3.hybViewWord`: word-level hybrid `PrvView` matching `hybView3Of`.
* `Cslib.Crypto.Garbling.GRR3.prvSimReduction`: word-level label-PRF distinguisher for `B`.

## Main results

* `Cslib.Crypto.Garbling.GRR3.eval_prvView_eq_realView3`: `(scheme family).prvView` matches typed
  `realView3` mapped through `viewWord3`.
* `Cslib.Crypto.Garbling.GRR3.prvSimAdvantage_simWord_eq`: `prvSimAdvantage` equals
  `dyadicSize (P k)` times the finite label-PRF advantage of `prvSimReduction`.
* `Cslib.Crypto.Garbling.GRR3.isOraclePPT_prvSimReduction`: `prvSimReduction` is uniform strict
  oracle PPT whenever `family`, `B`, and `P` are efficient.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.GRR3

open Cslib.Circuits Cslib.Crypto.Garbling.PointPermute Probability ConventionalCircuit
open Turing.MultiTapeTM

/-! ### Small circuit and slot helpers -/

private lemma rowIndex_pos_nz {r : ℕ} (hr : r = 2) {colours : Fin r → Bool}
    (hnz : colours ≠ fun _ => false) : 0 < rowIndex colours := by
  by_contra h
  have hz : rowIndex colours = 0 := by omega
  apply hnz
  funext a
  rw [← testBit_rowIndex_of_eq_two hr colours, hz]
  exact Nat.zero_testBit _

private lemma wireA_lt_r (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.val.A (g.cast (size_toCircuit f)) - 1 < f.val.n + (toCircuit f).size := by
  have hAB := f.property.A_lt_B (g.cast (size_toCircuit f))
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [topo] at hAB hBg
  have hBg' : f.val.B (g.cast (size_toCircuit f)) < f.val.n + 1 + g.val := hBg
  have hgs : g.val < (toCircuit f).size := g.isLt
  omega

private lemma wireB_lt_r (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.val.B (g.cast (size_toCircuit f)) - 1 < f.val.n + (toCircuit f).size := by
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [topo] at hBg
  have hBg' : f.val.B (g.cast (size_toCircuit f)) < f.val.n + 1 + g.val := hBg
  have hgs : g.val < (toCircuit f).size := g.isLt
  omega

private lemma sum_arity_r {α : Type*} [AddCommMonoid α] (f : ValidCircuit)
    (g : Fin (toCircuit f).size) (h : Fin ((toCircuit f).topology.arity g) → α) :
    ∑ a, h a =
      h ⟨0, by rw [arity_topology_toCircuit f g]; omega⟩ +
      h ⟨1, by rw [arity_topology_toCircuit f g]; omega⟩ := by
  have har := arity_topology_toCircuit f g
  rw [← Fin.sum_congr' _ har.symm, Fin.sum_univ_two]
  rfl

private lemma wires_zero_r (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨0, by rw [arity_topology_toCircuit f g]; omega⟩ =
      Wire.ofNat (f.val.A (g.cast (size_toCircuit f)) - 1) (wireA_lt_r f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma wires_one_r (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨1, by rw [arity_topology_toCircuit f g]; omega⟩ =
      Wire.ofNat (f.val.B (g.cast (size_toCircuit f)) - 1) (wireB_lt_r f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma getD_zero_st {p : Bool} {k0 k1 : List Bool} :
    ([p] ++ k0 ++ k1).getD 0 false = p := rfl

private lemma drop_one_take_st {k : ℕ} {p : Bool} {k0 k1 : List Bool}
    (hk0 : k0.length = k + 1) : (([p] ++ k0 ++ k1).drop 1).take (k + 1) = k0 := by
  simp [List.take_left' hk0]

private lemma drop_k2_take_st {k : ℕ} {p : Bool} {k0 k1 : List Bool}
    (hk0 : k0.length = k + 1) (hk1 : k1.length = k + 1) :
    (([p] ++ k0 ++ k1).drop (k + 2)).take (k + 1) = k1 := by
  have hlen : ([p] ++ k0).length = k + 2 := by simp [hk0]
  rw [List.drop_left' hlen, List.take_of_length_le hk1.le]

private lemma getD_triple_eq {x : List Bool} (f : ValidCircuit) (hx : x.length = f.val.n)
    (w : Wire f.val.n (toCircuit f).size) :
    (toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x) w =
      (f.val.wires x f.val.q).getD w.toNat false := by
  have hof : List.ofFn (BitString.ofList f.val.n x) = x := BitString.ofFn_ofList hx
  rw [trace_toCircuit f (BitString.ofList f.val.n x) w, hof]

/-! ### Real view matches typed `realView3` -/

private def baseKeyIndex (n s : ℕ) : Wire n s × Bool → Fin ((n + s) * 2) :=
  fun ⟨w, b⟩ => ⟨2 * w.toNat + if b then 1 else 0, by have := w.toNat_lt; split_ifs <;> omega⟩

private theorem baseKeyIndex_bijective (n s : ℕ) : Function.Bijective (baseKeyIndex n s) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨w, b⟩ ⟨w', b'⟩ h
    simp only [baseKeyIndex, Fin.mk.injEq] at h
    have hw : w = w' := Wire.toNat_injective (by
      cases b <;> cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega)
    have hb : b = b' := by cases b <;> cases b' <;> simp_all
    rw [hw, hb]
  · rw [Fintype.card_prod, Fintype.card_congr (Wire.equivFin n s), Fintype.card_bool]
    simp only [Fintype.card_fin]

private lemma uniformList_map_realCoins (k n m s : ℕ) :
    (BitString.uniformList (coinLen k n m s)).map (fun coins =>
        (permInOf n coins, baseKeyOf k n m s coins, decCoinOf n m coins)) =
      PMF.uniformOfFintype
        ((Fin n → Bool) × (Wire n s × Bool → BitString (k + 1)) × (Fin m → Bool)) := by
  have hlen : coinLen k n m s = (n + m) + (n + s) * 2 * (k + 1) := rfl
  rw [hlen, BitString.uniformList_add, BitString.uniformList_add, PMF.map_bind]
  have hsplit : ∀ pCoins : List Bool, pCoins.length = n →
      PMF.map (fun coins => (permInOf n coins, baseKeyOf k n m s coins, decCoinOf n m coins))
        ((BitString.uniformList m).bind fun dCoins =>
          PMF.map (fun kCoins => (pCoins ++ dCoins) ++ kCoins)
            (BitString.uniformList ((n + s) * 2 * (k + 1)))) =
      (BitString.uniformList m).bind fun dCoins =>
        PMF.map (fun kCoins =>
          (BitString.ofList n pCoins,
            fun wb => BitString.ofList (k + 1)
              (BitString.listRow (k + 1) (baseKeyIndex n s wb).val kCoins),
            BitString.ofList m dCoins))
          (BitString.uniformList ((n + s) * 2 * (k + 1))) := by
    intro pCoins hp
    rw [PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support _ _ _
    intro dCoins hd
    have hdl : dCoins.length = m := BitString.length_of_mem_support_uniformList hd
    rw [PMF.map_comp]
    congr 1
    funext kCoins
    dsimp only [Function.comp_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [permInOf, permOf, BitString.ofList]
      rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · funext ⟨w, b⟩
      simp only [baseKeyOf, keyOf, baseKeyIndex]
      have hdrop : (pCoins ++ dCoins ++ kCoins).drop (n + m) = kCoins := by
        have hnm : (pCoins ++ dCoins).length = n + m := by simp [hp, hdl]
        rw [← hnm, List.drop_left]
      simp only [BitString.listRow, hdrop]
      congr 2
      cases b <;> simp
    · funext o
      simp only [decCoinOf, permOf, BitString.ofList]
      have hget : ((pCoins ++ dCoins) ++ kCoins).getD (n + o.val) false =
          dCoins.getD o.val false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hp, hdl]),
          List.getElem?_append_right (by omega)]
        simp [hp]
      exact hget
  rw [PMF.bind_bind]
  have h1 :
      (BitString.uniformList n).bind (fun pCoins =>
        (PMF.map (fun b => pCoins ++ b) (BitString.uniformList m)).bind fun left =>
          PMF.map (fun coins => (permInOf n coins, baseKeyOf k n m s coins, decCoinOf n m coins))
            (PMF.map (fun right => left ++ right)
              (BitString.uniformList ((n + s) * 2 * (k + 1))))) =
      (BitString.uniformList n).bind (fun pCoins =>
        (BitString.uniformList m).bind fun dCoins =>
          PMF.map (fun kCoins =>
            (BitString.ofList n pCoins,
              fun wb => BitString.ofList (k + 1)
                (BitString.listRow (k + 1) (baseKeyIndex n s wb).val kCoins),
              BitString.ofList m dCoins))
            (BitString.uniformList ((n + s) * 2 * (k + 1)))) := by
    apply Probability.PMF.bind_congr_on_support _ _ _
    intro pCoins hp
    rw [PMF.bind_map, ← hsplit pCoins (BitString.length_of_mem_support_uniformList hp),
      PMF.map_bind]
    rfl
  rw [h1]
  let eK := Equiv.ofBijective _ (baseKeyIndex_bijective n s)
  have hk_map : ∀ (p : Fin n → Bool) (d : Fin m → Bool),
      PMF.map (fun kCoins =>
        (p, fun wb => BitString.ofList (k + 1)
          (BitString.listRow (k + 1) (eK wb).val kCoins), d))
        (BitString.uniformList ((n + s) * 2 * (k + 1))) =
      PMF.map (fun bk => (p, bk, d))
        (PMF.uniformOfFintype (Wire n s × Bool → BitString (k + 1))) := by
    intro p d
    rw [← BitString.uniformList_map_listRow_equiv eK (k + 1), PMF.map_comp]
    rfl
  have h2 :
      (BitString.uniformList n).bind (fun pCoins =>
        (BitString.uniformList m).bind fun dCoins =>
          PMF.map (fun bk => (BitString.ofList n pCoins, bk, BitString.ofList m dCoins))
            (PMF.uniformOfFintype (Wire n s × Bool → BitString (k + 1)))) =
      PMF.uniformOfFintype
        ((Fin n → Bool) × (Wire n s × Bool → BitString (k + 1)) × (Fin m → Bool)) := by
    have hp_step :
        (BitString.uniformList n).bind (fun pCoins =>
          (BitString.uniformList m).bind fun dCoins =>
            PMF.map (fun bk => (BitString.ofList n pCoins, bk, BitString.ofList m dCoins))
              (PMF.uniformOfFintype (Wire n s × Bool → BitString (k + 1)))) =
        ((BitString.uniformList n).map (BitString.ofList n)).bind fun p =>
          ((BitString.uniformList m).map (BitString.ofList m)).bind fun d =>
            PMF.map (fun bk => (p, bk, d))
              (PMF.uniformOfFintype (Wire n s × Bool → BitString (k + 1))) := by
      simp only [PMF.bind_map]
      rfl
    rw [hp_step, BitString.uniformList_ofList, BitString.uniformList_ofList]
    simp only [← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]
    congr 1
    funext p
    rw [PMF.bind_comm]
  calc
    _ = (BitString.uniformList n).bind (fun pCoins =>
          (BitString.uniformList m).bind fun dCoins =>
            PMF.map (fun bk => (BitString.ofList n pCoins, bk, BitString.ofList m dCoins))
              (PMF.uniformOfFintype (Wire n s × Bool → BitString (k + 1)))) := by
        congr 1; funext pCoins; congr 1; funext dCoins
        exact hk_map (BitString.ofList n pCoins) (BitString.ofList m dCoins)
    _ = _ := h2

/-- **The real word view equals `realView3` mapped through `viewWord3`.** -/
theorem eval_prvView_eq_realView3 (family : List Bool → List Bool → List Bool) (k : ℕ)
    (q : Query ValidCircuit) (hx : q.input.length = q.fn.val.n) :
    ProbComp.eval ((scheme family).prvView k q) =
      (ProbComp.eval (realView3 (toCircuit q.fn) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit q.fn).topology k)
        (BitString.ofList q.fn.val.n q.input))).map (viewWord3 k q.fn) := by
  have hq : q.fn.val.q = (toCircuit q.fn).size := (size_toCircuit q.fn).symm
  have hview : ∀ coins : List Bool,
      let g := (scheme family).gb k q.fn coins
      ({ fn := g.fn, input := (scheme family).encode g.encInfo q.input,
         decInfo := g.decInfo } : PrvView) =
        viewWord3 k q.fn ((garble3With (toCircuit q.fn) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit q.fn).topology k)
          (permInOf q.fn.val.n coins)
          (baseKeyOf k q.fn.val.n q.fn.val.m (toCircuit q.fn).size coins)
          (decCoinOf q.fn.val.n q.fn.val.m coins)).view (BitString.ofList q.fn.val.n q.input)) := by
    intro coins
    dsimp only
    rw [gb_eq_encodeGarbled3 family k q.fn coins]
    simp only [scheme, encodeGarbled3, viewWord3, Garbled3.view, PrvView.mk.injEq, true_and,
      and_true]
    rw [projectiveEncode_labelBits (n := q.fn.val.n) _ hx]
    rfl
  simp only [Scheme.prvView, Scheme.garble, Scheme.coins, scheme, ProbComp.eval_bind,
    BitString.eval_sampleList, hq, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pure, realView3, ProbComp.eval_uniform]
  have hmap :
      ((BitString.uniformList (coinLen k q.fn.val.n q.fn.val.m (toCircuit q.fn).size)).map
        fun coins =>
          ({ fn := fnWord family k q.fn.val coins
             input := projectiveEncode (encInfoWord k q.fn.val coins) q.input
             decInfo := decInfoWord q.fn.val coins } : PrvView)) =
      ((BitString.uniformList (coinLen k q.fn.val.n q.fn.val.m (toCircuit q.fn).size)).map
        fun coins => (permInOf q.fn.val.n coins,
          baseKeyOf k q.fn.val.n q.fn.val.m (toCircuit q.fn).size coins,
          decCoinOf q.fn.val.n q.fn.val.m coins)).map
        fun p => viewWord3 k q.fn ((garble3With (toCircuit q.fn) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit q.fn).topology k)
          p.fst p.snd.fst p.snd.snd).view (BitString.ofList q.fn.val.n q.input)) := by
    rw [PMF.map_comp]
    congr 1
    funext coins
    exact hview coins
  rw [uniformList_map_realCoins] at hmap
  simpa only [PMF.map, Function.comp_def, ← PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.pure_bind] using hmap

/-! ### Hybrid coins and bijection with `HybCoins` -/

/-- The coin length of the word-level GRR3 hybrid reduction: `n + m` single bits (`actIn`,
`decCoin`), `(2 * n + q)` keys of width `k + 1` (`actKeyIn`, `gateKey`, `inactKeyIn`), and
`(3 * q + 8 * q)` labels of width `k + 2` (`filler`, `zeroSlot`). -/
@[expose] def hybCoinLen (k n m q : ℕ) : ℕ :=
  (n + m) + (2 * n + q) * (k + 1) + (3 * q + 8 * q) * (k + 2)

private def hybKeyIndex (n s : ℕ) : Fin n ⊕ Fin s ⊕ Fin n → Fin (2 * n + s)
  | .inl i => ⟨i.val, by omega⟩
  | .inr (.inl g) => ⟨n + g.val, by omega⟩
  | .inr (.inr i) => ⟨n + s + i.val, by omega⟩

private theorem hybKeyIndex_bijective (n s : ℕ) : Function.Bijective (hybKeyIndex n s) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (i | g | i) (i' | g' | i') h <;> simp only [hybKeyIndex, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega

private def hybLabIndex {n m s : ℕ} (τ : Circuit.Topology n m s) (hτ : ∀ g, τ.arity g = 2) :
    NonZeroRow τ ⊕ Slot τ → Fin (3 * s + 8 * s)
  | .inl r => ⟨3 * r.gate.val + (rowIndex r.colours - 1), by
      have hp := rowIndex_pos_nz (hτ r.gate) r.nonZero
      have hi := rowIndex_lt_four (hτ r.gate) r.colours
      have hg := r.gate.isLt
      omega⟩
  | .inr sl =>
      let ⟨⟨g, ρ⟩, a⟩ := sl
      ⟨3 * s + 8 * g.val + 2 * rowIndex ρ + a.val, by
        have hi := rowIndex_lt_four (hτ g) ρ
        have ha : a.val < 2 := a.isLt.trans_eq (hτ g)
        have hg := g.isLt
        omega⟩

private theorem hybLabIndex_bijective {n m s : ℕ} (τ : Circuit.Topology n m s)
    (hτ : ∀ g, τ.arity g = 2) : Function.Bijective (hybLabIndex τ hτ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (r | ⟨⟨g, ρ⟩, a⟩) (r' | ⟨⟨g', ρ'⟩, a'⟩) h <;>
      simp only [hybLabIndex, Fin.mk.injEq] at h
    · rcases r with ⟨g, ρ, hnz⟩
      rcases r' with ⟨g', ρ', hnz'⟩
      dsimp only at h
      have hp := rowIndex_pos_nz (hτ g) hnz
      have hp' := rowIndex_pos_nz (hτ g') hnz'
      have hi := rowIndex_lt_four (hτ g) ρ
      have hi' := rowIndex_lt_four (hτ g') ρ'
      obtain rfl : g = g' := Fin.ext (by omega)
      obtain rfl := rowIndex_injective_of_eq_two (hτ g) (show rowIndex ρ = rowIndex ρ' by omega)
      rfl
    · have hp := rowIndex_pos_nz (hτ r.gate) r.nonZero
      have hi := rowIndex_lt_four (hτ r.gate) r.colours
      have hg := r.gate.isLt
      omega
    · have hp := rowIndex_pos_nz (hτ r'.gate) r'.nonZero
      have hi := rowIndex_lt_four (hτ r'.gate) r'.colours
      have hg := r'.gate.isLt
      omega
    · have hi := rowIndex_lt_four (hτ g) ρ
      have hi' := rowIndex_lt_four (hτ g') ρ'
      have ha : a.val < 2 := a.isLt.trans_eq (hτ g)
      have ha' : a'.val < 2 := a'.isLt.trans_eq (hτ g')
      obtain rfl : g = g' := Fin.ext (by omega)
      obtain rfl := rowIndex_injective_of_eq_two (hτ g) (show rowIndex ρ = rowIndex ρ' by omega)
      obtain rfl : a = a' := Fin.ext (by omega)
      rfl
  · have hslot : Fintype.card (Slot τ) = 8 * s := by
      rw [Fintype.card_sigma]
      have hrow : ∀ r : Row τ, Fintype.card (Fin (τ.arity r.fst)) = 2 := fun r => by
        rw [Fintype.card_fin, hτ r.fst]
      simp only [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [Fintype.card_sigma]
      simp [hτ, Finset.sum_const, Finset.card_univ]
      omega
    rw [Fintype.card_sum, card_nonZeroRow τ hτ, hslot, Fintype.card_fin]

/-- Unpack a word of hybrid coins into typed `HybCoins`. -/
@[expose] def hybCoinsOf {σ : Signature} {n m : ℕ} (k : ℕ) (C : Circuit σ n m)
    (bCoins kCoins lCoins : List Bool) : HybCoins C (BitString (k + 1)) where
  actIn i := bCoins.getD i.val false
  actKeyIn i := BitString.ofList (k + 1) (BitString.listRow (k + 1) i.val kCoins)
  gateKey g := BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + g.val) kCoins)
  inactKeyIn i := BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + C.size + i.val) kCoins)
  filler r := labelOfWord k (simLabel k lCoins (3 * r.gate.val + (rowIndex r.colours - 1)))
  zeroSlot sl :=
    let ⟨⟨g, ρ⟩, a⟩ := sl
    labelOfWord k (simLabel k lCoins (3 * C.size + 8 * g.val + 2 * rowIndex ρ + a.val))
  decCoin o := bCoins.getD (n + o.val) false

private theorem uniformList_map_hybCoins {σ : Signature} {n m : ℕ} (k : ℕ) (C : Circuit σ n m)
    (hτ : ∀ g, C.topology.arity g = 2) :
    (BitString.uniformList (hybCoinLen k n m C.size)).map (fun coins =>
        let bCoins := coins.take (n + m)
        let rest := coins.drop (n + m)
        let kCoins := rest.take ((2 * n + C.size) * (k + 1))
        let lCoins := rest.drop ((2 * n + C.size) * (k + 1))
        hybCoinsOf k C bCoins kCoins lCoins) =
      PMF.uniformOfFintype (HybCoins C (BitString (k + 1))) := by
  let eK := Equiv.ofBijective _ (hybKeyIndex_bijective n C.size)
  let eL := Equiv.ofBijective _ (hybLabIndex_bijective C.topology hτ)
  let EK : (Fin n ⊕ Fin C.size ⊕ Fin n → BitString (k + 1)) ≃
      (Fin n → BitString (k + 1)) × (Fin C.size → BitString (k + 1)) ×
        (Fin n → BitString (k + 1)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  let EL : (NonZeroRow C.topology ⊕ Slot C.topology → BitString (k + 2)) ≃
      (NonZeroRow C.topology → BitString (k + 1) × Bool) ×
        (Slot C.topology → BitString (k + 1) × Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k))
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k)))
  have hK : (BitString.uniformList ((2 * n + C.size) * (k + 1))).map (fun kCoins =>
        (fun i : Fin n => BitString.ofList (k + 1) (BitString.listRow (k + 1) i.val kCoins),
          fun g : Fin C.size =>
            BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + g.val) kCoins),
          fun i : Fin n =>
            BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + C.size + i.val) kCoins))) =
      PMF.uniformOfFintype ((Fin n → BitString (k + 1)) × (Fin C.size → BitString (k + 1)) ×
        (Fin n → BitString (k + 1))) := by
    have hf : (fun kCoins =>
          (fun i : Fin n => BitString.ofList (k + 1) (BitString.listRow (k + 1) i.val kCoins),
            fun g : Fin C.size =>
              BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + g.val) kCoins),
            fun i : Fin n =>
              BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + C.size + i.val) kCoins))) =
        (EK : _ → _) ∘ fun kCoins idx =>
          BitString.ofList (k + 1) (BitString.listRow (k + 1) (eK idx).val kCoins) := by
      funext kCoins; rfl
    rw [hf, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv eK (k + 1)]
    exact PMF.uniformOfFintype_map_equiv EK
  have hL : (BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2))).map (fun lCoins =>
        (fun r : NonZeroRow C.topology =>
            labelOfWord k (simLabel k lCoins (3 * r.gate.val + (rowIndex r.colours - 1))),
          fun sl : Slot C.topology =>
            let ⟨⟨g, ρ⟩, a⟩ := sl
            labelOfWord k
              (simLabel k lCoins (3 * C.size + 8 * g.val + 2 * rowIndex ρ + a.val)))) =
      PMF.uniformOfFintype ((NonZeroRow C.topology → BitString (k + 1) × Bool) ×
        (Slot C.topology → BitString (k + 1) × Bool)) := by
    have hf : (fun lCoins =>
          (fun r : NonZeroRow C.topology =>
              labelOfWord k (simLabel k lCoins (3 * r.gate.val + (rowIndex r.colours - 1))),
            fun sl : Slot C.topology =>
              let ⟨⟨g, ρ⟩, a⟩ := sl
              labelOfWord k
                (simLabel k lCoins (3 * C.size + 8 * g.val + 2 * rowIndex ρ + a.val)))) =
        (EL : _ → _) ∘ fun lCoins idx =>
          BitString.ofList (k + 2) (BitString.listRow (k + 2) (eL idx).val lCoins) := by
      funext lCoins; rfl
    rw [hf, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv eL (k + 2)]
    exact PMF.uniformOfFintype_map_equiv EL
  have hB : (BitString.uniformList (n + m)).map (fun bCoins =>
        (fun i : Fin n => bCoins.getD i.val false,
          fun o : Fin m => bCoins.getD (n + o.val) false)) =
      PMF.uniformOfFintype ((Fin n → Bool) × (Fin m → Bool)) := by
    rw [BitString.uniformList_add, PMF.map_bind]
    have hstep :
        (BitString.uniformList n).bind (fun p =>
          PMF.map (fun bCoins => (fun i : Fin n => bCoins.getD i.val false,
              fun o : Fin m => bCoins.getD (n + o.val) false))
            (PMF.map (fun d => p ++ d) (BitString.uniformList m))) =
        (BitString.uniformList n).bind (fun p =>
          PMF.map (fun d => (BitString.ofList n p, BitString.ofList m d))
            (BitString.uniformList m)) := by
      apply Probability.PMF.bind_congr_on_support _ _ _
      intro p hp
      have hpl := BitString.length_of_mem_support_uniformList hp
      rw [PMF.map_comp]
      congr 1
      funext d
      refine Prod.ext (funext fun i => ?_) (funext fun o => ?_)
      · simp only [Function.comp_def, BitString.ofList]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · simp only [Function.comp_def, BitString.ofList]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega)]
        simp [hpl]
    rw [hstep]
    have hmap2 :
        (BitString.uniformList n).bind (fun p =>
          PMF.map (fun d => (BitString.ofList n p, BitString.ofList m d))
            (BitString.uniformList m)) =
        ((BitString.uniformList n).map (BitString.ofList n)).bind fun a =>
          ((BitString.uniformList m).map (BitString.ofList m)).map fun b => (a, b) := by
      simp only [PMF.bind_map, PMF.map_comp]
      rfl
    rw [hmap2, BitString.uniformList_ofList, BitString.uniformList_ofList,
      ← PMF.uniformOfFintype_prod]
  rw [hybCoinLen, BitString.uniformList_add, BitString.uniformList_add, PMF.map_bind]
  have hreassoc :
      ((BitString.uniformList (n + m)).bind fun b =>
          PMF.map (fun kC => b ++ kC) (BitString.uniformList ((2 * n + C.size) * (k + 1)))).bind
        (fun bk => PMF.map (fun lC => bk ++ lC)
          (BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2)))) =
      (BitString.uniformList (n + m)).bind fun b =>
        (BitString.uniformList ((2 * n + C.size) * (k + 1))).bind fun kC =>
          PMF.map (fun lC => (b ++ kC) ++ lC)
            (BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2))) := by
    simp only [PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
  have hclean :
      (BitString.uniformList (n + m)).bind (fun b =>
        (BitString.uniformList ((2 * n + C.size) * (k + 1))).bind fun kC =>
          PMF.map (fun lC => hybCoinsOf k C b kC lC)
            (BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2)))) =
      PMF.uniformOfFintype (HybCoins C (BitString (k + 1))) := by
    let combine : ((Fin n → Bool) × (Fin m → Bool)) ×
        ((Fin n → BitString (k + 1)) × (Fin C.size → BitString (k + 1)) ×
          (Fin n → BitString (k + 1))) ×
        ((NonZeroRow C.topology → BitString (k + 1) × Bool) ×
          (Slot C.topology → BitString (k + 1) × Bool)) → HybCoins C (BitString (k + 1)) :=
      fun ⟨⟨actIn, decCoin⟩, ⟨actKeyIn, gateKey, inactKeyIn⟩, ⟨filler, zeroSlot⟩⟩ =>
        ⟨actIn, actKeyIn, gateKey, inactKeyIn, filler, zeroSlot, decCoin⟩
    have hstep_eq :
        (BitString.uniformList (n + m)).bind (fun b =>
          (BitString.uniformList ((2 * n + C.size) * (k + 1))).bind fun kC =>
            PMF.map (fun lC => hybCoinsOf k C b kC lC)
              (BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2)))) =
        ((BitString.uniformList (n + m)).map fun b =>
          (fun i : Fin n => b.getD i.val false, fun o : Fin m => b.getD (n + o.val) false)).bind
          fun bp =>
            ((BitString.uniformList ((2 * n + C.size) * (k + 1))).map fun kC =>
              (fun i : Fin n => BitString.ofList (k + 1) (BitString.listRow (k + 1) i.val kC),
                fun g : Fin C.size =>
                  BitString.ofList (k + 1) (BitString.listRow (k + 1) (n + g.val) kC),
                fun i : Fin n => BitString.ofList (k + 1)
                  (BitString.listRow (k + 1) (n + C.size + i.val) kC))).bind fun kp =>
              ((BitString.uniformList ((3 * C.size + 8 * C.size) * (k + 2))).map fun lC =>
                (fun r : NonZeroRow C.topology =>
                    labelOfWord k (simLabel k lC (3 * r.gate.val + (rowIndex r.colours - 1))),
                  fun sl : Slot C.topology =>
                    let ⟨⟨g, ρ⟩, a⟩ := sl
                    labelOfWord k
                      (simLabel k lC (3 * C.size + 8 * g.val + 2 * rowIndex ρ + a.val)))).map
                fun lp => combine (bp, kp, lp) := by
      simp only [PMF.bind_map, PMF.map_comp]
      rfl
    rw [hstep_eq, hB, hK, hL]
    let eAll : (((Fin n → Bool) × (Fin m → Bool)) ×
        ((Fin n → BitString (k + 1)) × (Fin C.size → BitString (k + 1)) ×
          (Fin n → BitString (k + 1))) ×
        ((NonZeroRow C.topology → BitString (k + 1) × Bool) ×
          (Slot C.topology → BitString (k + 1) × Bool))) ≃
        HybCoins C (BitString (k + 1)) :=
      { toFun := combine
        invFun := fun c =>
          ((c.actIn, c.decCoin), (c.actKeyIn, c.gateKey, c.inactKeyIn), (c.filler, c.zeroSlot))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun _ => rfl }
    have hprod :
        (PMF.uniformOfFintype ((Fin n → Bool) × (Fin m → Bool))).bind (fun bp =>
          (PMF.uniformOfFintype ((Fin n → BitString (k + 1)) ×
            (Fin C.size → BitString (k + 1)) × (Fin n → BitString (k + 1)))).bind fun kp =>
            (PMF.uniformOfFintype ((NonZeroRow C.topology → BitString (k + 1) × Bool) ×
              (Slot C.topology → BitString (k + 1) × Bool))).map fun lp =>
              eAll (bp, kp, lp)) =
        (PMF.uniformOfFintype _).map eAll := by
      simp only [← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def, PMF.bind_bind,
        PMF.pure_bind]
    exact hprod.trans (PMF.uniformOfFintype_map_equiv eAll)
  rw [← hclean]
  rw [PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support _ _ _
  intro b hb
  have hbl := BitString.length_of_mem_support_uniformList hb
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support _ _ _
  intro kC hkC
  have hkl := BitString.length_of_mem_support_uniformList hkC
  dsimp only [Function.comp_def]
  rw [PMF.map_comp]
  congr 1
  funext lC
  dsimp only [Function.comp_def]
  have ht1 : ((b ++ kC) ++ lC).take (n + m) = b := by
    rw [List.append_assoc, ← hbl, List.take_left]
  have hd1 : ((b ++ kC) ++ lC).drop (n + m) = kC ++ lC := by
    rw [List.append_assoc, ← hbl, List.drop_left]
  have ht2 : (kC ++ lC).take ((2 * n + C.size) * (k + 1)) = kC := by
    rw [← hkl, List.take_left]
  have hd2 : (kC ++ lC).drop ((2 * n + C.size) * (k + 1)) = lC := by
    rw [← hkl, List.drop_left]
  rw [ht1, hd1, ht2, hd2]

/-! ### Word-level hybrid view construction -/

variable (family : List Bool → List Bool → List Bool)

/-- Slot `(g, 0, a)` word used during the `hybWire` fold (`useOracle = false` for `hwPre`,
`useOracle = true` for `hw`). -/
@[expose] def hybSlot00Word (k q j : ℕ) (lCoins : List Bool) (rs : List (List Bool))
    (useOracle : Bool) (wIdx : ℕ) (stPre st : List Bool) (g a : ℕ) : List Bool :=
  let actCol := st.getD 0 false
  let actKey := (st.drop 1).take (k + 1)
  let inactKey := (st.drop (k + 2)).take (k + 1)
  let actColPre := stPre.getD 0 false
  if !actCol then labelWord family k actKey (tweak k g 0 a)
  else if wIdx < j then simLabel k lCoins (3 * q + 8 * g + a)
  else if useOracle && decide (wIdx = j) && actColPre then rs.getD (8 * g + a) []
  else labelWord family k inactKey (tweak k g 0 a)

/-- Single gate step extending `hw` by the `[actCol] ++ activeKey ++ inactiveKey` entry of gate
`g`. -/
@[expose] def hybWireStep (k n q j : ℕ) (kCoins lCoins trace : List Bool)
    (hwPre rs : List (List Bool)) (useOracle : Bool) (a b : ℕ) (t : List Bool)
    (hw : List (List Bool)) (g : ℕ) : List (List Bool) :=
  let wA := min (hw.length + 1) a - 1
  let wB := min (hw.length + 1) b - 1
  let stA := hw.getD wA []
  let stB := hw.getD wB []
  let stPreA := hwPre.getD wA []
  let stPreB := hwPre.getD wB []
  let s0 := hybSlot00Word family k q j lCoins rs useOracle wA stPreA stA g 0
  let s1 := hybSlot00Word family k q j lCoins rs useOracle wB stPreB stB g 1
  let mask00 := List.zipWith xor s0 s1
  let c00 := mask00.getD (k + 1) false
  let k00 := (mask00.take (k + 1)) ++ List.replicate (k + 1 - (mask00.take (k + 1)).length) false
  let in0 := trace.getD wA false ^^ stA.getD 0 false
  let in1 := trace.getD wB false ^^ stB.getD 0 false
  let b00 := t.getD ((if in0 then 2 else 0) + (if in1 then 1 else 0)) false
  let trG := trace.getD (n + g) false
  let actColOut := trG ^^ (c00 ^^ b00)
  let gk := BitString.listRow (k + 1) (n + g) kCoins
  let actKeyOut := if b00 == trG then k00 else gk
  let inactKeyOut := if b00 == trG then gk else k00
  hw ++ [[actColOut] ++ actKeyOut ++ inactKeyOut]

private lemma length_hybWireStep_enc_le (k n q j : ℕ) (kCoins lCoins trace : List Bool)
    (hwPre rs : List (List Bool)) (useOracle : Bool) (a b : ℕ) (t : List Bool)
    (hw : List (List Bool)) (g : ℕ) :
    (encList encBits (hybWireStep family k n q j kCoins lCoins trace hwPre rs useOracle a b t
      hw g)).length ≤ (encList encBits hw).length + (2 * (2 * k + 3) + 1) := by
  dsimp only [hybWireStep]
  set s0 := hybSlot00Word family k q j lCoins rs useOracle (min (hw.length + 1) a - 1)
    (hwPre.getD (min (hw.length + 1) a - 1) []) (hw.getD (min (hw.length + 1) a - 1) []) g 0
  set s1 := hybSlot00Word family k q j lCoins rs useOracle (min (hw.length + 1) b - 1)
    (hwPre.getD (min (hw.length + 1) b - 1) []) (hw.getD (min (hw.length + 1) b - 1) []) g 1
  set mask00 := List.zipWith xor s0 s1
  set k00 := mask00.take (k + 1) ++ List.replicate (k + 1 - (mask00.take (k + 1)).length) false
  have hk00 : k00.length = k + 1 := by
    dsimp only [k00]
    rw [List.length_append, List.length_replicate, List.length_take]
    omega
  have hgk : (BitString.listRow (k + 1) (n + g) kCoins).length = k + 1 :=
    BitString.length_listRow _ _ _
  have hlen_entry :
      (([trace.getD (n + g) false ^^
          (mask00.getD (k + 1) false ^^
            t.getD ((if (trace.getD (min (hw.length + 1) a - 1) false ^^
                (hw.getD (min (hw.length + 1) a - 1) []).getD 0 false) then 2 else 0) +
              (if (trace.getD (min (hw.length + 1) b - 1) false ^^
                (hw.getD (min (hw.length + 1) b - 1) []).getD 0 false) then 1 else 0)) false)] ++
        (if (t.getD ((if (trace.getD (min (hw.length + 1) a - 1) false ^^
                (hw.getD (min (hw.length + 1) a - 1) []).getD 0 false) then 2 else 0) +
              (if (trace.getD (min (hw.length + 1) b - 1) false ^^
                (hw.getD (min (hw.length + 1) b - 1) []).getD 0 false) then 1 else 0)) false ==
            trace.getD (n + g) false) then k00 else BitString.listRow (k + 1) (n + g) kCoins) ++
        (if (t.getD ((if (trace.getD (min (hw.length + 1) a - 1) false ^^
                (hw.getD (min (hw.length + 1) a - 1) []).getD 0 false) then 2 else 0) +
              (if (trace.getD (min (hw.length + 1) b - 1) false ^^
                (hw.getD (min (hw.length + 1) b - 1) []).getD 0 false) then 1 else 0)) false ==
            trace.getD (n + g) false) then BitString.listRow (k + 1) (n + g) kCoins
          else k00)).length) = 2 * k + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> simp only [hk00, hgk] <;> omega
  rw [length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, encBits_apply, hlen_entry, ← length_encList]
  omega

/-- Initial `n` input wire states `[actIn, actKeyIn, inactKeyIn]` for the hybrid wire fold. -/
@[expose] def hybInitWires (k n q : ℕ) (bCoins kCoins : List Bool) : List (List Bool) :=
  (List.range n).map fun i =>
    [bCoins.getD i false] ++ BitString.listRow (k + 1) i kCoins ++
      BitString.listRow (k + 1) (n + q + i) kCoins

/-- One non-zero row (`i' ∈ {0, 1, 2}`, row index `r = i' + 1`) of gate `g` in the hybrid view. -/
@[expose] def hybRow3 (k j : ℕ) (lCoins : List Bool) (rs : List (List Bool))
    (wA wB : ℕ) (trA trB trG : Bool) (stPreA stPreB stA stB stG t : List Bool)
    (g i' : ℕ) : List Bool :=
  let r := i' + 1
  let cA := r.testBit 1
  let cB := r.testBit 0
  let pPreA := stPreA.getD 0 false
  let pPreB := stPreB.getD 0 false
  let hidden := ((cA != pPreA) && decide (wA < j)) || ((cB != pPreB) && decide (wB < j))
  if hidden then simLabel k lCoins (3 * g + i')
  else
    let pA := stA.getD 0 false
    let pB := stB.getD 0 false
    let pG := stG.getD 0 false
    let outVal := t.getD
      ((if (cA ^^ (trA ^^ pA)) then 2 else 0) + (if (cB ^^ (trB ^^ pB)) then 1 else 0)) false
    let outCol := outVal ^^ (trG ^^ pG)
    let outKey := if outCol == pG then (stG.drop 1).take (k + 1)
      else (stG.drop (k + 2)).take (k + 1)
    let slotA :=
      if decide (wA = j) && (cA != pPreA) then rs.getD (8 * g + 2 * r) []
      else
        let keyA := if cA == pA then (stA.drop 1).take (k + 1)
          else (stA.drop (k + 2)).take (k + 1)
        labelWord family k keyA (tweak k g r 0)
    let slotB :=
      if decide (wB = j) && (cB != pPreB) then rs.getD (8 * g + 2 * r + 1) []
      else
        let keyB := if cB == pB then (stB.drop 1).take (k + 1)
          else (stB.drop (k + 2)).take (k + 1)
        labelWord family k keyB (tweak k g r 1)
    List.zipWith xor (outKey ++ [outCol]) (List.zipWith xor slotA slotB)

/-- Word-level hybrid view built from raw circuit data `(n, m, gates)`, plaintext wire trace
`trace`, hybrid index `j`, hybrid coins `coins`, and oracle reply list `rs`. -/
@[expose] def hybViewWordRaw (k n m : ℕ) (gates : List (ℕ × ℕ × List Bool))
    (trace : List Bool) (j : ℕ) (coins : List Bool) (rs : List (List Bool)) : PrvView :=
  let q := gates.length
  let bCoins := coins.take (n + m)
  let rest := coins.drop (n + m)
  let kCoins := rest.take ((2 * n + q) * (k + 1))
  let lCoins := rest.drop ((2 * n + q) * (k + 1))
  let init := hybInitWires k n q bCoins kCoins
  let hwPre := (List.range q).foldl
    (fun acc g =>
      let (a, b, t) := gates.getD g (0, 0, [])
      hybWireStep family k n q j kCoins lCoins trace [] [] false a b t acc g)
    init
  let hw := (List.range q).foldl
    (fun acc g =>
      let (a, b, t) := gates.getD g (0, 0, [])
      hybWireStep family k n q j kCoins lCoins trace hwPre rs true a b t acc g)
    init
  let w := wireWidth n q
  let body := ((List.range q).map fun g =>
    let (a, b, t) := gates.getD g (0, 0, [])
    let wA := min (n + q) a - 1
    let wB := min (n + q) b - 1
    let trA := trace.getD wA false
    let trB := trace.getD wB false
    let trG := trace.getD (n + g) false
    let stPreA := hwPre.getD wA []
    let stPreB := hwPre.getD wB []
    let stA := hw.getD wA []
    let stB := hw.getD wB []
    let stG := hw.getD (n + g) []
    BitString.lowBits w a ++ BitString.lowBits w b ++
      hybRow3 family k j lCoins rs wA wB trA trB trG stPreA stPreB stA stB stG t g 0 ++
      hybRow3 family k j lCoins rs wA wB trA trB trG stPreA stPreB stA stB stG t g 1 ++
      hybRow3 family k j lCoins rs wA wB trA trB trG stPreA stPreB stA stB stG t g 2).flatten
  let outFlips := (List.range m).map fun o =>
    trace.getD (n + q - m + o) false ^^
      (hw.getD (n + q - m + o) []).getD 0 false ^^ bCoins.getD (n + o) false
  let input := ((List.range n).map fun i =>
    BitString.listRow (k + 1) i kCoins ++ [bCoins.getD i false]).flatten
  let decInfo := (List.range m).map fun o => bCoins.getD (n + o) false
  { fn := encFn ((k, n, m, q), body ++ outFlips), input := input, decInfo := decInfo }

/-- Word-level hybrid view on a conventional circuit `f` and input word `x`. -/
@[expose] def hybViewWord (k : ℕ) (f : ConventionalCircuit) (x : List Bool) (j : ℕ)
    (coins : List Bool) (rs : List (List Bool)) : PrvView :=
  hybViewWordRaw family k f.n f.m f.gateList (f.wires x f.q) j coins rs

/-- Word-level label-PRF distinguisher for a two-stage `prv.sim` adversary `B` and wire bound `P`.
-/
@[expose] noncomputable def prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (P : ℕ → ℕ) (k : ℕ) (_ : List Bool) : Probability.WordOracleComp Unit Bool := do
  let (query, state) ← ProbOracleComp.sample ((B k).choose ())
  if query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k then do
    let coins ← ProbOracleComp.sample
      (BitString.sampleList (hybCoinLen k query.fn.val.n query.fn.val.m query.fn.val.q))
    let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (P k))
    let rs ← OracleComp.iterate (8 * query.fn.val.q)
      (fun acc => replyStepWord (k + 2) (BitString.lowBits k acc.length) acc) []
    let view := hybViewWord family k query.fn.val query.input j coins rs
    ProbOracleComp.sample ((B k).guess state (some view))
  else
    ProbOracleComp.sample ((B k).guess state none)

/-! ### Correctness of `hybViewWord` against `hybView3Of` -/

private lemma foldl_hybWireStep_eq (k : ℕ) (f : ValidCircuit) {x : List Bool}
    (hx : x.length = f.val.n) (j : ℕ) (bCoins kCoins lCoins : List Bool)
    (T : BitString k → BitString (k + 1) × Bool)
    (useOracle : Bool) (hwPreList : List (List Bool))
    (hhwPre : useOracle = true →
      hwPreList = List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        let st := hybWire (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
          (hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
          (Wire.ofNat v.val v.isLt)
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey)
    (c : ℕ) (hc : c ≤ (toCircuit f).size) :
    let F := PRF.label (PRF.atLevel family (k + 1))
    let tw := slotTweak (toCircuit f).topology k
    let xB := BitString.ofList f.val.n x
    let hcT := hybCoinsOf k (toCircuit f) bCoins kCoins lCoins
    let hwPre := hybWire (toCircuit f) fullInterpretation F tw xB hcT (hybSlot00Over _ hcT j)
    let target : Slot (toCircuit f).topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
      decide (((toCircuit f).topology.wires g a).toNat = j ∧
        ρ a ≠ (hwPre ((toCircuit f).topology.wires g a)).actCol)
    let slot00 : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
      let ⟨⟨g, _⟩, a⟩ := s
      if ((toCircuit f).topology.wires g a).toNat < j then some (hcT.zeroSlot s)
      else if useOracle && target s then some (T (tw s))
      else none
    let rs := (List.range (8 * f.val.q)).map fun idx =>
      labelBits (T (BitString.ofList k (BitString.lowBits k idx)))
    let init := hybInitWires k f.val.n f.val.q bCoins kCoins
    (List.range c).foldl
      (fun acc g =>
        let entry := f.val.gateList.getD g (0, 0, [])
        hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q)
          hwPreList rs useOracle entry.fst entry.snd.fst entry.snd.snd acc g)
      init =
    List.ofFn fun v : Fin (f.val.n + c) =>
      let st := hybWire (toCircuit f) fullInterpretation F tw xB hcT slot00
        (Wire.ofNat v.val (by omega))
      [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey := by
  have hq : f.val.q = (toCircuit f).size := (size_toCircuit f).symm
  induction c with
  | zero =>
    apply List.ext_getElem (by simp [hybInitWires])
    intro i h₁ h₂
    simp only [List.range_zero, List.foldl_nil, hybInitWires, List.length_map,
      List.length_range] at h₁
    have hin : (Wire.ofNat i (by omega) : Wire f.val.n (toCircuit f).size) = .input ⟨i, h₁⟩ :=
      Wire.toNat_injective (by simp)
    simp only [List.range_zero, List.foldl_nil, hybInitWires, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, hin, hybWire_input, hybCoinsOf, hq,
      BitString.ofFn_ofList (BitString.length_listRow (k + 1) _ kCoins)]
  | succ c ih =>
    have hc_q : c < f.val.q := by rw [hq]; omega
    let g : Fin (toCircuit f).size := ⟨c, hc⟩
    let gf : Fin f.val.q := g.cast (size_toCircuit f)
    have hgate : f.val.gateList.getD c (0, 0, []) =
        (f.val.A gf, f.val.B gf,
          [f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
            f.val.G gf true true]) := by
      simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD, hc_q, gf, g]
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hgate]
    dsimp only
    rw [ih (by omega)]
    let F := PRF.label (PRF.atLevel family (k + 1))
    let tw := slotTweak (toCircuit f).topology k
    let xB := BitString.ofList f.val.n x
    let hcT := hybCoinsOf k (toCircuit f) bCoins kCoins lCoins
    let hwPre := hybWire (toCircuit f) fullInterpretation F tw xB hcT (hybSlot00Over _ hcT j)
    let target : Slot (toCircuit f).topology → Bool := fun ⟨⟨g₀, ρ⟩, a⟩ =>
      decide (((toCircuit f).topology.wires g₀ a).toNat = j ∧
        ρ a ≠ (hwPre ((toCircuit f).topology.wires g₀ a)).actCol)
    let slot00 : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
      let ⟨⟨g₀, _⟩, a⟩ := s
      if ((toCircuit f).topology.wires g₀ a).toNat < j then some (hcT.zeroSlot s)
      else if useOracle && target s then some (T (tw s))
      else none
    let hwFn := hybWire (toCircuit f) fullInterpretation F tw xB hcT slot00
    let rs := (List.range (8 * f.val.q)).map fun idx =>
      labelBits (T (BitString.ofList k (BitString.lowBits k idx)))
    have hA1 := f.property.one_le_A gf
    have hAB := f.property.A_lt_B gf
    have hBg := f.property.B_lt_gate gf
    simp only [topo] at hA1 hAB hBg
    have hBg' : f.val.B gf < f.val.n + 1 + c := hBg
    have hA_lt : f.val.A gf - 1 < f.val.n + c := by omega
    have hB_lt : f.val.B gf - 1 < f.val.n + c := by omega
    have hminA : min ((List.ofFn fun v : Fin (f.val.n + c) =>
        let st := hwFn (Wire.ofNat v.val (by omega))
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).length + 1)
        (f.val.A gf) - 1 = f.val.A gf - 1 := by
      rw [List.length_ofFn]; omega
    have hminB : min ((List.ofFn fun v : Fin (f.val.n + c) =>
        let st := hwFn (Wire.ofNat v.val (by omega))
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).length + 1)
        (f.val.B gf) - 1 = f.val.B gf - 1 := by
      rw [List.length_ofFn]; omega
    let wA : Wire f.val.n (toCircuit f).size := Wire.ofNat (f.val.A gf - 1) (wireA_lt_r f g)
    let wB : Wire f.val.n (toCircuit f).size := Wire.ofNat (f.val.B gf - 1) (wireB_lt_r f g)
    have hgetA : (List.ofFn fun v : Fin (f.val.n + c) =>
        let st := hwFn (Wire.ofNat v.val (by omega))
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
          (f.val.A gf - 1) [] =
        [(hwFn wA).actCol] ++ List.ofFn (hwFn wA).activeKey ++ List.ofFn (hwFn wA).inactiveKey := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hA_lt]; rfl
    have hgetB : (List.ofFn fun v : Fin (f.val.n + c) =>
        let st := hwFn (Wire.ofNat v.val (by omega))
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
          (f.val.B gf - 1) [] =
        [(hwFn wB).actCol] ++ List.ofFn (hwFn wB).activeKey ++ List.ofFn (hwFn wB).inactiveKey := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hB_lt]; rfl
    have har := arity_topology_toCircuit f g
    have hrz : rowIndex (fun _ : Fin ((toCircuit f).topology.arity g) => false) = 0 := by
      rw [rowIndex_of_eq_two har]; rfl
    have hslot_eq : ∀ (a : Fin ((toCircuit f).topology.arity g)) (wIdx : ℕ)
        (hw_lt : wIdx < f.val.n + (toCircuit f).size)
        (hw_eq : (toCircuit f).topology.wires g a = Wire.ofNat wIdx hw_lt),
        hybSlot00Word family k f.val.q j lCoins rs useOracle wIdx (hwPreList.getD wIdx [])
          ([(hwFn (Wire.ofNat wIdx hw_lt)).actCol] ++
            List.ofFn (hwFn (Wire.ofNat wIdx hw_lt)).activeKey ++
            List.ofFn (hwFn (Wire.ofNat wIdx hw_lt)).inactiveKey) c a.val =
          labelBits (if !(hwFn ((toCircuit f).topology.wires g a)).actCol then
              F (hwFn ((toCircuit f).topology.wires g a)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hwFn ((toCircuit f).topology.wires g a)).inactiveKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩)) := by
      intro a wIdx hw_lt_ns hw_eq
      have ha_lt : a.val < 2 := a.isLt.trans_eq har
      have hw_nat : ((toCircuit f).topology.wires g a).toNat = wIdx := by
        rw [hw_eq, Wire.toNat_ofNat]
      dsimp only [hybSlot00Word]
      rw [getD_zero_st, drop_one_take_st (by simp), drop_k2_take_st (by simp) (by simp)]
      rw [hw_eq]
      cases hact : (hwFn (Wire.ofNat wIdx hw_lt_ns)).actCol
      · simp only [Bool.not_false, ↓reduceIte, tw, slotTweak, hrz, F]
        rw [← labelWord_ofFn, ofFn_ofList_tweak]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : wIdx < j
        · have hlt' : ((toCircuit f).topology.wires g a).toNat < j := by rw [hw_nat]; exact hlt
          rw [ite_eq_left hlt]
          simp only [slot00, hlt', ↓reduceIte, hcT, hybCoinsOf, hrz, hq,
            labelBits_labelOfWord (length_simLabel k lCoins _)]
          rfl
        · have hlt' : ¬ ((toCircuit f).topology.wires g a).toNat < j := by rw [hw_nat]; exact hlt
          rw [ite_eq_right hlt]
          simp only [slot00, hlt', ↓reduceIte]
          cases huse : useOracle
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, tw, slotTweak, hrz, F]
            rw [← labelWord_ofFn, ofFn_ofList_tweak]
          · have hpre_get : (hwPreList.getD wIdx []).getD 0 false =
                (hwPre (Wire.ofNat wIdx hw_lt_ns)).actCol := by
              rw [hhwPre huse]
              conv_lhs =>
                arg 1
                rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hw_lt_ns,
                  Option.getD_some]
              rw [getD_zero_st]
            have htarg_eq : (decide (wIdx = j) && (hwPreList.getD wIdx []).getD 0 false) =
                target ⟨⟨g, fun _ => false⟩, a⟩ := by
              rw [hpre_get]
              simp only [target, hw_eq]
              cases (hwPre (Wire.ofNat wIdx hw_lt_ns)).actCol <;>
                by_cases heq : wIdx = j <;> simp [heq]
            simp only [Bool.true_and, htarg_eq]
            by_cases ht : target ⟨⟨g, fun _ => false⟩, a⟩ = true
            · rw [ite_eq_left ht, ite_eq_left ht]
              have hidx_lt : 8 * c + a.val < 8 * f.val.q := by omega
              simp only [rs, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hidx_lt, Option.map_some, Option.getD_some,
                tw, slotTweak, hrz, tweak]
              rfl
            · rw [ite_eq_right ht, ite_eq_right ht]
              simp only [tw, slotTweak, hrz, F]
              rw [← labelWord_ofFn, ofFn_ofList_tweak]
    have hs0 := hslot_eq ⟨0, by rw [har]; omega⟩ (f.val.A gf - 1) (wireA_lt_r f g)
      (wires_zero_r f g)
    have hs1 := hslot_eq ⟨1, by rw [har]; omega⟩ (f.val.B gf - 1) (wireB_lt_r f g)
      (wires_one_r f g)
    dsimp only [hybWireStep]
    rw [hminA, hminB, hgetA, hgetB, hs0, hs1]
    have hmask :
        List.zipWith xor
          (labelBits (if !(hwFn ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩)).actCol
              then F (hwFn ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, ⟨0, by rw [har]; omega⟩⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, ⟨0, by rw [har]; omega⟩⟩ with
              | some v => v
              | none =>
                  F (hwFn ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩)).inactiveKey
                    (tw ⟨⟨g, fun _ => false⟩, ⟨0, by rw [har]; omega⟩⟩)))
          (labelBits (if !(hwFn ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩)).actCol
              then F (hwFn ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, ⟨1, by rw [har]; omega⟩⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, ⟨1, by rw [har]; omega⟩⟩ with
              | some v => v
              | none =>
                  F (hwFn ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩)).inactiveKey
                    (tw ⟨⟨g, fun _ => false⟩, ⟨1, by rw [har]; omega⟩⟩))) =
        labelBits (∑ a, if !(hwFn ((toCircuit f).topology.wires g a)).actCol then
            F (hwFn ((toCircuit f).topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hwFn ((toCircuit f).topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)) := by
      rw [← labelBits_add, sum_arity_r f g]
    rw [hmask, getD_labelBits]
    have htake_m : ∀ (lbl : BitString (k + 1) × Bool),
        (labelBits lbl).take (k + 1) ++
          List.replicate (k + 1 - ((labelBits lbl).take (k + 1)).length) false =
        List.ofFn lbl.fst := fun lbl => by
      have ht : (labelBits lbl).take (k + 1) = List.ofFn lbl.fst := by
        rw [labelBits_apply, List.take_left' (by simp)]
      rw [ht, List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [htake_m, getD_zero_st, getD_zero_st]
    have htrA : (f.val.wires x f.val.q).getD (f.val.A gf - 1) false =
        (toCircuit f).program.trace fullInterpretation xB wA := by
      rw [getD_triple_eq f hx wA, Wire.toNat_ofNat]
    have htrB : (f.val.wires x f.val.q).getD (f.val.B gf - 1) false =
        (toCircuit f).program.trace fullInterpretation xB wB := by
      rw [getD_triple_eq f hx wB, Wire.toNat_ofNat]
    have htrG : (f.val.wires x f.val.q).getD (f.val.n + c) false =
        (toCircuit f).program.trace fullInterpretation xB (.gate g) := by
      rw [getD_triple_eq f hx (.gate g), Wire.toNat_gate]
    have hgetG : ∀ u v : Bool,
        ([f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
          f.val.G gf true true].getD ((if u then 2 else 0) + (if v then 1 else 0)) false) =
        f.val.G gf u v := fun u v => by cases u <;> cases v <;> rfl
    rw [htrA, htrB, htrG, hgetG, List.ofFn_succ' (n := f.val.n + c), List.concat_eq_append]
    congr 1
    have hgw : (Wire.ofNat (f.val.n + c) (by rw [size_toCircuit]; omega) :
        Wire f.val.n (toCircuit f).size) = .gate g := Wire.toNat_injective (by simp [g])
    simp only [Fin.val_last, hgw, List.cons.injEq, and_true]
    change _ = [(hwFn (.gate g)).actCol] ++ List.ofFn (hwFn (.gate g)).activeKey ++
      List.ofFn (hwFn (.gate g)).inactiveKey
    have hgate_st := hybWire_gate (toCircuit f) fullInterpretation F tw xB hcT slot00 g
    change hwFn (.gate g) = _ at hgate_st
    rw [hgate_st]
    have hb00_eq :
        fullInterpretation ((toCircuit f).program.lines g).op (fun a =>
          (toCircuit f).program.trace fullInterpretation xB ((toCircuit f).topology.wires g a) +
            (hwFn ((toCircuit f).topology.wires g a)).actCol) =
        f.val.G gf
          ((toCircuit f).program.trace fullInterpretation xB wA ^^ (hwFn wA).actCol)
          ((toCircuit f).program.trace fullInterpretation xB wB ^^ (hwFn wB).actCol) := by
      simp only [Circuit.topology]
      rw [lines_toCircuit f g]
      simp only [fullSignature, fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.add_eq_xor]
      rfl
    dsimp only
    rw [hb00_eq]
    have hgk_eq : BitString.listRow (k + 1) (f.val.n + c) kCoins =
        List.ofFn (hcT.gateKey g) := by
      simp only [hcT, hybCoinsOf, BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
      rfl
    rw [hgk_eq, BitString.neg_eq_self]
    simp only [Bool.add_eq_xor, beq_iff_eq]
    dsimp only [hwFn]
    split_ifs <;> dsimp only <;> convert rfl <;>
      (rename_i a _ _; cases slot00 ⟨⟨g, fun _ => false⟩, a⟩ <;> rfl)

private theorem hybViewWord_eq (k : ℕ) (f : ValidCircuit) {x bCoins kCoins lCoins : List Bool}
    (hx : x.length = f.val.n) (hb : bCoins.length = f.val.n + f.val.m)
    (hkC : kCoins.length = (2 * f.val.n + f.val.q) * (k + 1)) (j : ℕ)
    (T : BitString k → BitString (k + 1) × Bool) :
    let F := PRF.label (PRF.atLevel family (k + 1))
    let tw := slotTweak (toCircuit f).topology k
    let xB := BitString.ofList f.val.n x
    let hcT := hybCoinsOf k (toCircuit f) bCoins kCoins lCoins
    let hwPre := hybWire (toCircuit f) fullInterpretation F tw xB hcT (hybSlot00Over _ hcT j)
    let target : Slot (toCircuit f).topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
      decide (((toCircuit f).topology.wires g a).toNat = j ∧
        ρ a ≠ (hwPre ((toCircuit f).topology.wires g a)).actCol)
    let slot00 : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
      let ⟨⟨g, _⟩, a⟩ := s
      if ((toCircuit f).topology.wires g a).toNat < j then some (hcT.zeroSlot s)
      else if target s then some (T (tw s))
      else none
    let slotOver : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
      if target s then some (T (tw s)) else none
    let hw := hybWire (toCircuit f) fullInterpretation F tw xB hcT slot00
    let rs := (List.range (8 * f.val.q)).map fun idx =>
      labelBits (T (BitString.ofList k (BitString.lowBits k idx)))
    hybViewWord family k f.val x j ((bCoins ++ kCoins) ++ lCoins) rs =
      viewWord3 k f (hybView3Of (toCircuit f) fullInterpretation F tw xB hcT hw slotOver
        (isHiddenAt (toCircuit f) hwPre j)) := by
  have hq : f.val.q = (toCircuit f).size := (size_toCircuit f).symm
  have ht1 : ((bCoins ++ kCoins) ++ lCoins).take (f.val.n + f.val.m) = bCoins := by
    rw [List.append_assoc, ← hb, List.take_left]
  have hd1 : ((bCoins ++ kCoins) ++ lCoins).drop (f.val.n + f.val.m) = kCoins ++ lCoins := by
    rw [List.append_assoc, ← hb, List.drop_left]
  have ht2 : (kCoins ++ lCoins).take ((2 * f.val.n + f.val.q) * (k + 1)) = kCoins := by
    rw [← hkC, List.take_left]
  have hd2 : (kCoins ++ lCoins).drop ((2 * f.val.n + f.val.q) * (k + 1)) = lCoins := by
    rw [← hkC, List.drop_left]
  have hpre_fold := foldl_hybWireStep_eq family k f hx j bCoins kCoins lCoins T false []
    (by simp) (toCircuit f).size le_rfl
  have hpre_eq : (List.range f.val.q).foldl
      (fun acc g =>
        let entry := f.val.gateList.getD g (0, 0, [])
        hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q) [] [] false
          entry.fst entry.snd.fst entry.snd.snd acc g)
      (hybInitWires k f.val.n f.val.q bCoins kCoins) =
      List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        let st := hybWire (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
          (hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
          (Wire.ofNat v.val v.isLt)
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey := by
    have hrs_irrel : ∀ rs₁ rs₂ a b t acc g,
        hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q) [] rs₁ false
          a b t acc g =
        hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q) [] rs₂ false
          a b t acc g := fun _ _ _ _ _ _ _ => by
      simp only [hybWireStep, hybSlot00Word, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hstep_eq :
        (fun acc g =>
          let entry := f.val.gateList.getD g (0, 0, [])
          hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q) [] [] false
            entry.fst entry.snd.fst entry.snd.snd acc g) =
        (fun acc g =>
          let entry := f.val.gateList.getD g (0, 0, [])
          hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q) []
            ((List.range (8 * f.val.q)).map fun idx =>
              labelBits (T (BitString.ofList k (BitString.lowBits k idx)))) false
            entry.fst entry.snd.fst entry.snd.snd acc g) := by
      funext acc g
      exact hrs_irrel _ _ _ _ _ _ _
    rw [hstep_eq]
    have hslot_fn :
        (fun s : Slot (toCircuit f).topology =>
          if ((toCircuit f).topology.wires s.fst.fst s.snd).toNat < j then
            some ((hybCoinsOf k (toCircuit f) bCoins kCoins lCoins).zeroSlot s)
          else none) =
        hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j :=
      funext fun ⟨⟨_, _⟩, _⟩ => rfl
    simpa only [hq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hslot_fn] using hpre_fold
  have hhw_fold := foldl_hybWireStep_eq family k f hx j bCoins kCoins lCoins T true
    (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
      let st := hybWire (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
        (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
        (hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
        (Wire.ofNat v.val v.isLt)
      [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey)
    (fun _ => rfl) (toCircuit f).size le_rfl
  dsimp only [hybViewWord, hybViewWordRaw, viewWord3, hybView3Of, encodeFn3, encodeBody3]
  simp only [ConventionalCircuit.length_gateList, ht1, hd1, ht2, hd2]
  rw [hpre_eq]
  have hhw_eq : (List.range f.val.q).foldl
      (fun acc g =>
        let entry := f.val.gateList.getD g (0, 0, [])
        hybWireStep family k f.val.n f.val.q j kCoins lCoins (f.val.wires x f.val.q)
          (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
            let st := hybWire (toCircuit f) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
              (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
              (hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
              (Wire.ofNat v.val v.isLt)
            [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey)
          ((List.range (8 * f.val.q)).map fun idx =>
            labelBits (T (BitString.ofList k (BitString.lowBits k idx))))
          true entry.fst entry.snd.fst entry.snd.snd acc g)
      (hybInitWires k f.val.n f.val.q bCoins kCoins) =
      List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        let st := hybWire (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
          (fun s =>
            let ⟨⟨g, ρ⟩, a⟩ := s
            if ((toCircuit f).topology.wires g a).toNat < j then
              some ((hybCoinsOf k (toCircuit f) bCoins kCoins lCoins).zeroSlot s)
            else if decide (((toCircuit f).topology.wires g a).toNat = j ∧
                ρ a ≠ (hybWire (toCircuit f) fullInterpretation
                  (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
                  (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
                  (hybSlot00Over (toCircuit f) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
                  ((toCircuit f).topology.wires g a)).actCol) then
              some (T (slotTweak (toCircuit f).topology k s))
            else none)
          (Wire.ofNat v.val v.isLt)
        [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey := by
    simpa only [hq, Bool.true_and] using hhw_fold
  rw [hhw_eq, PrvView.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg encFn
    apply congrArg (Prod.mk _)
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply congrArg List.flatten
      rw [show List.range f.val.q = List.range (toCircuit f).size from congrArg List.range hq,
        List.map_range_eq_ofFn]
      congr 1
      funext g
      let gf : Fin f.val.q := g.cast (size_toCircuit f)
      have hg_q : g.val < f.val.q := by rw [hq]; exact g.isLt
      have hgate : f.val.gateList.getD g.val (0, 0, []) =
          (f.val.A gf, f.val.B gf,
            [f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
              f.val.G gf true true]) := by
        simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD, hg_q, gf, Fin.cast]
      rw [hgate]
      dsimp only
      have hA1 := f.property.one_le_A gf
      have hAB := f.property.A_lt_B gf
      have hBg := f.property.B_lt_gate gf
      simp only [topo] at hA1 hAB hBg
      have hBg' : f.val.B gf < f.val.n + 1 + g.val := hBg
      have hgs : g.val < (toCircuit f).size := g.isLt
      have hminA : min (f.val.n + f.val.q) (f.val.A gf) - 1 = f.val.A gf - 1 := by omega
      have hminB : min (f.val.n + f.val.q) (f.val.B gf) - 1 = f.val.B gf - 1 := by omega
      rw [hminA, hminB, show wireWidth f.val.n f.val.q = wireWidth f.val.n (toCircuit f).size from
        by rw [hq]]
      simp only [List.append_assoc]
      congr 1; congr 1
      conv_rhs =>
        simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
          List.append_nil]
      let F := PRF.label (PRF.atLevel family (k + 1))
      let tw := slotTweak (toCircuit f).topology k
      let xB := BitString.ofList f.val.n x
      let hcT := hybCoinsOf k (toCircuit f) bCoins kCoins lCoins
      let hwPre := hybWire (toCircuit f) fullInterpretation F tw xB hcT (hybSlot00Over _ hcT j)
      let target : Slot (toCircuit f).topology → Bool := fun ⟨⟨g₀, ρ⟩, a⟩ =>
        decide (((toCircuit f).topology.wires g₀ a).toNat = j ∧
          ρ a ≠ (hwPre ((toCircuit f).topology.wires g₀ a)).actCol)
      let slot00 : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
        let ⟨⟨g₀, _⟩, a⟩ := s
        if ((toCircuit f).topology.wires g₀ a).toNat < j then some (hcT.zeroSlot s)
        else if target s then some (T (tw s))
        else none
      let slotOver : Slot (toCircuit f).topology → Option (BitString (k + 1) × Bool) := fun s =>
        if target s then some (T (tw s)) else none
      let hw := hybWire (toCircuit f) fullInterpretation F tw xB hcT slot00
      let rs := (List.range (8 * f.val.q)).map fun idx =>
        labelBits (T (BitString.ofList k (BitString.lowBits k idx)))
      let wA : Wire f.val.n (toCircuit f).size := Wire.ofNat (f.val.A gf - 1) (wireA_lt_r f g)
      let wB : Wire f.val.n (toCircuit f).size := Wire.ofNat (f.val.B gf - 1) (wireB_lt_r f g)
      have hrow_match : ∀ i' : Fin 3,
          hybRow3 family k j lCoins rs (f.val.A gf - 1) (f.val.B gf - 1)
              ((f.val.wires x f.val.q).getD (f.val.A gf - 1) false)
              ((f.val.wires x f.val.q).getD (f.val.B gf - 1) false)
              ((f.val.wires x f.val.q).getD (f.val.n + g.val) false)
              ([(hwPre wA).actCol] ++ List.ofFn (hwPre wA).activeKey ++
                List.ofFn (hwPre wA).inactiveKey)
              ([(hwPre wB).actCol] ++ List.ofFn (hwPre wB).activeKey ++
                List.ofFn (hwPre wB).inactiveKey)
              ([(hw wA).actCol] ++ List.ofFn (hw wA).activeKey ++ List.ofFn (hw wA).inactiveKey)
              ([(hw wB).actCol] ++ List.ofFn (hw wB).activeKey ++ List.ofFn (hw wB).inactiveKey)
              ([(hw (.gate g)).actCol] ++ List.ofFn (hw (.gate g)).activeKey ++
                List.ofFn (hw (.gate g)).inactiveKey)
              [f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
                f.val.G gf true true]
              g.val i'.val =
            let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
            labelBits (if isHiddenAt (toCircuit f) hwPre j r then hcT.filler r
              else
                let trace := (toCircuit f).program.trace fullInterpretation xB
                let inPerm a := trace ((toCircuit f).topology.wires r.gate a) +
                  (hw ((toCircuit f).topology.wires r.gate a)).actCol
                let outVal := fullInterpretation ((toCircuit f).program.lines r.gate).op
                  fun a => r.colours a + inPerm a
                let outCol := outVal + (trace (.gate r.gate) + (hw (.gate r.gate)).actCol)
                let outKey :=
                  if outCol = (hw (.gate r.gate)).actCol then (hw (.gate r.gate)).activeKey
                  else (hw (.gate r.gate)).inactiveKey
                let mask := ∑ a,
                  match slotOver ⟨r.toRow, a⟩ with
                  | some v => v
                  | none =>
                    let key :=
                      if r.colours a = (hw ((toCircuit f).topology.wires r.gate a)).actCol then
                        (hw ((toCircuit f).topology.wires r.gate a)).activeKey
                      else (hw ((toCircuit f).topology.wires r.gate a)).inactiveKey
                    F key (tw ⟨r.toRow, a⟩)
                (outKey, outCol) + mask) := by
        intro i'
        let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
        have har := arity_topology_toCircuit f g
        have hri : rowIndex (fun a : Fin ((toCircuit f).topology.arity g) =>
            (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)) = i'.val + 1 := by
          rw [rowIndex_of_eq_two har]; simp only [har]; fin_cases i' <;> decide
        have hhid_iff :
            ((((i'.val + 1).testBit 1 != (hwPre wA).actCol) && decide (f.val.A gf - 1 < j)) ||
              (((i'.val + 1).testBit 0 != (hwPre wB).actCol) && decide (f.val.B gf - 1 < j))) =
              isHiddenAt (toCircuit f) hwPre j r := by
          apply Bool.eq_iff_iff.mpr
          simp only [isHiddenAt, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
            bne_iff_ne]
          have harg : (toCircuit f).topology.arity r.gate = 2 := har
          constructor
          · rintro (⟨hc0, hl0⟩ | ⟨hc1, hl1⟩)
            · refine ⟨⟨0, by rw [harg]; omega⟩, ?_, ?_⟩
              · change (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - 0) ≠
                  (hwPre ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩)).actCol
                rw [wires_zero_r f g, har]; exact hc0
              · change ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩).toNat < j
                rw [wires_zero_r f g, Wire.toNat_ofNat]; exact hl0
            · refine ⟨⟨1, by rw [harg]; omega⟩, ?_, ?_⟩
              · change (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - 1) ≠
                  (hwPre ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩)).actCol
                rw [wires_one_r f g, har]; exact hc1
              · change ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩).toNat < j
                rw [wires_one_r f g, Wire.toNat_ofNat]; exact hl1
          · rintro ⟨a, hca, hla⟩
            have ha : a.val = 0 ∨ a.val = 1 := by
              have hlt : a.val < 2 := a.isLt.trans_eq harg
              omega
            rcases ha with h0 | h1
            · left
              have ha0 : a = ⟨0, by rw [harg]; omega⟩ := Fin.ext h0
              rw [ha0] at hca hla
              refine ⟨?_, ?_⟩
              · change (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - 0) ≠
                  (hwPre ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩)).actCol at hca
                rw [wires_zero_r f g, har] at hca; exact hca
              · change ((toCircuit f).topology.wires g ⟨0, by rw [har]; omega⟩).toNat < j at hla
                rw [wires_zero_r f g, Wire.toNat_ofNat] at hla; exact hla
            · right
              have ha1 : a = ⟨1, by rw [harg]; omega⟩ := Fin.ext h1
              rw [ha1] at hca hla
              refine ⟨?_, ?_⟩
              · change (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - 1) ≠
                  (hwPre ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩)).actCol at hca
                rw [wires_one_r f g, har] at hca; exact hca
              · change ((toCircuit f).topology.wires g ⟨1, by rw [har]; omega⟩).toNat < j at hla
                rw [wires_one_r f g, Wire.toNat_ofNat] at hla; exact hla
        dsimp only [hybRow3]
        rw [getD_zero_st, getD_zero_st, hhid_iff]
        by_cases hhid : isHiddenAt (toCircuit f) hwPre j r = true
        · rw [ite_eq_left hhid, ite_eq_left hhid]
          have hri_r : rowIndex (nonZeroRowOf (toCircuit f).topology g
              (arity_topology_toCircuit f g) i').colours = i'.val + 1 := hri
          simp only [hcT, hybCoinsOf, labelBits_labelOfWord (length_simLabel k lCoins _)]
          rw [hri_r, Nat.add_sub_cancel]
          rfl
        · rw [ite_eq_right hhid, ite_eq_right hhid]
          rw [getD_zero_st, getD_zero_st, getD_zero_st,
            drop_one_take_st (by simp), drop_k2_take_st (by simp) (by simp),
            drop_one_take_st (by simp), drop_k2_take_st (by simp) (by simp),
            drop_one_take_st (by simp), drop_k2_take_st (by simp) (by simp),
            labelBits_add]
          have htrA : (f.val.wires x f.val.q).getD (f.val.A gf - 1) false =
              (toCircuit f).program.trace fullInterpretation xB wA := by
            rw [getD_triple_eq f hx wA, Wire.toNat_ofNat]
          have htrB : (f.val.wires x f.val.q).getD (f.val.B gf - 1) false =
              (toCircuit f).program.trace fullInterpretation xB wB := by
            rw [getD_triple_eq f hx wB, Wire.toNat_ofNat]
          have htrG : (f.val.wires x f.val.q).getD (f.val.n + g.val) false =
              (toCircuit f).program.trace fullInterpretation xB (.gate g) := by
            rw [getD_triple_eq f hx (.gate g), Wire.toNat_gate]
          have hgetG : ∀ u v : Bool,
              ([f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
                f.val.G gf true true].getD ((if u then 2 else 0) + (if v then 1 else 0)) false) =
              f.val.G gf u v := fun u v => by cases u <;> cases v <;> rfl
          have houtVal_eq :
              fullInterpretation ((toCircuit f).program.lines r.gate).op (fun a =>
                r.colours a + ((toCircuit f).program.trace fullInterpretation xB
                    ((toCircuit f).topology.wires r.gate a) +
                  (hw ((toCircuit f).topology.wires r.gate a)).actCol)) =
              f.val.G gf
                ((i'.val + 1).testBit 1 ^^
                  ((toCircuit f).program.trace fullInterpretation xB wA ^^ (hw wA).actCol))
                ((i'.val + 1).testBit 0 ^^
                  ((toCircuit f).program.trace fullInterpretation xB wB ^^ (hw wB).actCol)) := by
            change fullInterpretation ((toCircuit f).program.lines g).op (fun a =>
              (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a) +
                ((toCircuit f).program.trace fullInterpretation xB
                    ((toCircuit f).topology.wires g a) +
                  (hw ((toCircuit f).topology.wires g a)).actCol)) = _
            rw [har]
            simp only [Circuit.topology]
            rw [lines_toCircuit f g]
            simp only [fullSignature, fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.val_zero, Fin.val_one, Nat.sub_zero, Bool.add_eq_xor]
            rfl
          refine congrArg₂ (List.zipWith xor) ?_ ?_
          · rw [htrA, htrB, htrG, hgetG, labelBits_apply]
            dsimp only [r] at houtVal_eq
            rw [houtVal_eq]
            have hrg : (nonZeroRowOf (toCircuit f).topology g
                (arity_topology_toCircuit f g) i').gate = g := rfl
            simp only [hrg, Bool.add_eq_xor, beq_iff_eq]
            split_ifs <;> rfl
          · have hsum_r :
                labelBits (∑ a, match slotOver ⟨r.toRow, a⟩ with
                  | some v => v
                  | none =>
                    let key :=
                      if r.colours a = (hw ((toCircuit f).topology.wires r.gate a)).actCol then
                        (hw ((toCircuit f).topology.wires r.gate a)).activeKey
                      else (hw ((toCircuit f).topology.wires r.gate a)).inactiveKey
                    F key (tw ⟨r.toRow, a⟩)) =
                labelBits (∑ a : Fin ((toCircuit f).topology.arity g),
                  match slotOver ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩, a⟩ with
                  | some v => v
                  | none =>
                    let key :=
                      if (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a) =
                          (hw ((toCircuit f).topology.wires g a)).actCol then
                        (hw ((toCircuit f).topology.wires g a)).activeKey
                      else (hw ((toCircuit f).topology.wires g a)).inactiveKey
                    F key (tw ⟨⟨g, fun b =>
                      (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩, a⟩)) := rfl
            rw [hsum_r, sum_arity_r f g, labelBits_add]
            refine congrArg₂ (List.zipWith xor) ?_ ?_
            · have ht0 : (decide (f.val.A gf - 1 = j) &&
                  ((i'.val + 1).testBit 1 != (hwPre wA).actCol)) =
                  target ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨0, by rw [har]; omega⟩⟩ := by
                apply Bool.eq_iff_iff.mpr
                simp only [target, wires_zero_r f g, Wire.toNat_ofNat, har, Nat.sub_zero,
                  decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
                rfl
              rw [ht0]
              by_cases htg : target ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨0, by rw [har]; omega⟩⟩ = true
              · rw [ite_eq_left htg]
                simp only [slotOver, htg, ↓reduceIte]
                have hlt_r : 8 * g.val + 2 * (i'.val + 1) < 8 * f.val.q := by omega
                simp only [rs, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hlt_r, Option.map_some, Option.getD_some, tw, slotTweak, hri,
                  tweak, add_zero]
              · rw [ite_eq_right htg]
                rw [show slotOver ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨0, by rw [har]; omega⟩⟩ = none from ite_eq_right htg]
                dsimp only
                simp only [wires_zero_r f g, har, Nat.sub_zero, beq_iff_eq]
                split_ifs <;>
                  (simp only [F, tw, slotTweak, hri]; rw [← labelWord_ofFn, ofFn_ofList_tweak])
            · have ht1 : (decide (f.val.B gf - 1 = j) &&
                  ((i'.val + 1).testBit 0 != (hwPre wB).actCol)) =
                  target ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨1, by rw [har]; omega⟩⟩ := by
                apply Bool.eq_iff_iff.mpr
                simp only [target, wires_one_r f g, Wire.toNat_ofNat, har,
                  decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
                rfl
              rw [ht1]
              by_cases htg : target ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨1, by rw [har]; omega⟩⟩ = true
              · rw [ite_eq_left htg]
                simp only [slotOver, htg, ↓reduceIte]
                have hlt_r : 8 * g.val + 2 * (i'.val + 1) + 1 < 8 * f.val.q := by omega
                simp only [rs, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hlt_r, Option.map_some, Option.getD_some, tw, slotTweak, hri,
                  tweak]
              · rw [ite_eq_right htg]
                rw [show slotOver ⟨⟨g, fun b =>
                    (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - b)⟩,
                    ⟨1, by rw [har]; omega⟩⟩ = none from ite_eq_right htg]
                dsimp only
                simp only [wires_one_r f g, har, beq_iff_eq]
                split_ifs <;>
                  (simp only [F, tw, slotTweak, hri]; rw [← labelWord_ofFn, ofFn_ofList_tweak])
      have hgetPreA : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hwPre (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.A gf - 1) [] =
          [(hwPre wA).actCol] ++ List.ofFn (hwPre wA).activeKey ++
            List.ofFn (hwPre wA).inactiveKey := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (wireA_lt_r f g)]; rfl
      have hgetPreB : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hwPre (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.B gf - 1) [] =
          [(hwPre wB).actCol] ++ List.ofFn (hwPre wB).activeKey ++
            List.ofFn (hwPre wB).inactiveKey := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (wireB_lt_r f g)]; rfl
      have hgetHwA : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hw (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.A gf - 1) [] =
          [(hw wA).actCol] ++ List.ofFn (hw wA).activeKey ++ List.ofFn (hw wA).inactiveKey := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (wireA_lt_r f g)]; rfl
      have hgetHwB : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hw (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.B gf - 1) [] =
          [(hw wB).actCol] ++ List.ofFn (hw wB).activeKey ++ List.ofFn (hw wB).inactiveKey := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (wireB_lt_r f g)]; rfl
      have hgetHwG : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hw (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.n + g.val) [] =
          [(hw (.gate g)).actCol] ++ List.ofFn (hw (.gate g)).activeKey ++
            List.ofFn (hw (.gate g)).inactiveKey := by
        have hlt : f.val.n + g.val < f.val.n + (toCircuit f).size := by omega
        have hgw : (Wire.ofNat (f.val.n + g.val) hlt : Wire f.val.n (toCircuit f).size) = .gate g :=
          Wire.toNat_injective (by simp)
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt, Option.getD_some, hgw]
      dsimp only [hwPre, hw, F, tw, xB, hcT, slot00, target] at hgetPreA hgetPreB
      dsimp only [hwPre, hw, F, tw, xB, hcT, slot00, target] at hgetHwA hgetHwB hgetHwG
      simp only [List.append_assoc] at hgetPreA hgetPreB hgetHwA hgetHwB hgetHwG
      rw [hgetPreA, hgetPreB, hgetHwA, hgetHwB, hgetHwG]
      simp only [List.append_assoc] at hrow_match
      have hrow_close : ∀ i' : Fin 3,
          hybRow3 family k j lCoins rs (f.val.A gf - 1) (f.val.B gf - 1)
              ((f.val.wires x f.val.q).getD (f.val.A gf - 1) false)
              ((f.val.wires x f.val.q).getD (f.val.B gf - 1) false)
              ((f.val.wires x f.val.q).getD (f.val.n + g.val) false)
              ([(hwPre wA).actCol] ++ (List.ofFn (hwPre wA).activeKey ++
                List.ofFn (hwPre wA).inactiveKey))
              ([(hwPre wB).actCol] ++ (List.ofFn (hwPre wB).activeKey ++
                List.ofFn (hwPre wB).inactiveKey))
              ([(hw wA).actCol] ++ (List.ofFn (hw wA).activeKey ++ List.ofFn (hw wA).inactiveKey))
              ([(hw wB).actCol] ++ (List.ofFn (hw wB).activeKey ++ List.ofFn (hw wB).inactiveKey))
              ([(hw (.gate g)).actCol] ++ (List.ofFn (hw (.gate g)).activeKey ++
                List.ofFn (hw (.gate g)).inactiveKey))
              [f.val.G gf false false, f.val.G gf false true, f.val.G gf true false,
                f.val.G gf true true]
              g.val i'.val =
            labelBits ((hybView3Of (toCircuit f) fullInterpretation F tw xB hcT hw slotOver
              (isHiddenAt (toCircuit f) hwPre j)).table
                (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i')) :=
        fun i' => by
          refine (hrow_match i').trans ?_
          dsimp only [hybView3Of]
          congr 1
          by_cases hh : isHiddenAt (toCircuit f) hwPre j
              (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i') = true
          · rw [ite_eq_left hh, ite_eq_left hh]
          · rw [ite_eq_right hh, ite_eq_right hh]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
            cases slotOver
              ⟨(nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i').toRow,
                a⟩ <;>
              rfl
      exact congrArg₂ (· ++ ·) (hrow_close 0)
        (congrArg₂ (· ++ ·) (hrow_close (Fin.succ 0)) (hrow_close (Fin.succ (Fin.succ 0))))
    · rw [List.map_range_eq_ofFn]
      congr 1
      funext o
      have hm_le := f.property.m_le_q
      simp only [topo] at hm_le
      have hout_lt : f.val.n + f.val.q - f.val.m + o.val < f.val.n + (toCircuit f).size := by omega
      have hout_wire : (Wire.ofNat (f.val.n + f.val.q - f.val.m + o.val) hout_lt :
          Wire f.val.n (toCircuit f).size) = (toCircuit f).outputs o :=
        Wire.toNat_injective (by rw [Wire.toNat_ofNat, toNat_outputs_toCircuit])
      have htr_o : (f.val.wires x f.val.q).getD (f.val.n + f.val.q - f.val.m + o.val) false =
          (toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x)
            ((toCircuit f).outputs o) := by
        rw [getD_triple_eq f hx ((toCircuit f).outputs o), ← hout_wire, Wire.toNat_ofNat]
      have hget_o : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
          let st := hybWire (toCircuit f) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
            (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
            (fun s =>
              let ⟨⟨g, ρ⟩, a⟩ := s
              if ((toCircuit f).topology.wires g a).toNat < j then
                some ((hybCoinsOf k (toCircuit f) bCoins kCoins lCoins).zeroSlot ⟨⟨g, ρ⟩, a⟩)
              else if decide (((toCircuit f).topology.wires g a).toNat = j ∧
                  ρ a ≠ (hybWire (toCircuit f) fullInterpretation
                    (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
                    (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
                    (hybSlot00Over (toCircuit f)
                      (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
                    ((toCircuit f).topology.wires g a)).actCol) then
                some (T (slotTweak (toCircuit f).topology k ⟨⟨g, ρ⟩, a⟩))
              else none)
            (Wire.ofNat v.val v.isLt)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey).getD
            (f.val.n + f.val.q - f.val.m + o.val) [] =
          (let st := hybWire (toCircuit f) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
            (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
            (fun s =>
              let ⟨⟨g, ρ⟩, a⟩ := s
              if ((toCircuit f).topology.wires g a).toNat < j then
                some ((hybCoinsOf k (toCircuit f) bCoins kCoins lCoins).zeroSlot ⟨⟨g, ρ⟩, a⟩)
              else if decide (((toCircuit f).topology.wires g a).toNat = j ∧
                  ρ a ≠ (hybWire (toCircuit f) fullInterpretation
                    (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
                    (BitString.ofList f.val.n x) (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins)
                    (hybSlot00Over (toCircuit f)
                      (hybCoinsOf k (toCircuit f) bCoins kCoins lCoins) j)
                    ((toCircuit f).topology.wires g a)).actCol) then
                some (T (slotTweak (toCircuit f).topology k ⟨⟨g, ρ⟩, a⟩))
              else none)
            ((toCircuit f).outputs o)
          [st.actCol] ++ List.ofFn st.activeKey ++ List.ofFn st.inactiveKey) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hout_lt,
          Option.getD_some, hout_wire]
      rw [htr_o, hget_o, getD_zero_st]
      simp only [hybCoinsOf, Bool.add_eq_xor]
  · apply congrArg List.flatten
    rw [List.map_range_eq_ofFn]
    congr 1
    funext i
    simp only [hybCoinsOf, labelBits_apply,
      BitString.ofFn_ofList (BitString.length_listRow (k + 1) i.val kCoins)]
  · rw [List.map_range_eq_ofFn]
    rfl

/-! ### Running `prvSimReduction` matches `reduction3Step` and gives the advantage identity -/

private lemma hybSlot00Over_eq_end {σ : Signature} {n m : ℕ} {K : Type} (C : Circuit σ n m)
    (coins : HybCoins C K) {j : ℕ} (hj : n + C.size ≤ j) :
    hybSlot00Over C coins j = hybSlot00Over C coins (n + C.size) := by
  funext ⟨⟨g, ρ⟩, a⟩
  have hlt := (C.topology.wires g a).toNat_lt
  simp only [hybSlot00Over, show (C.topology.wires g a).toNat < j by omega, hlt, ↓reduceIte]

private lemma isHiddenAt_eq_end {σ : Signature} {n m : ℕ} {K : Type} (C : Circuit σ n m)
    (hw : Wire n C.size → HybWire K) {j : ℕ} (hj : n + C.size ≤ j) :
    isHiddenAt C hw j = isHiddenAt C hw (n + C.size) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [isHiddenAt, decide_eq_true_eq]
  constructor
  · rintro ⟨a, hne, _⟩
    exact ⟨a, hne, (C.topology.wires r.gate a).toNat_lt⟩
  · rintro ⟨a, hne, hlt⟩
    exact ⟨a, hne, by omega⟩

private lemma hybridGame3_eq_end_of_le {σ : Signature} {n m : ℕ} {K T : Type}
    [Fintype K] [Nonempty K] [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View3 C.topology K → ProbComp Bool) {j : ℕ} (hj : n + C.size ≤ j) :
    ProbComp.eval (hybridGame3 C I F tw x D j) =
      ProbComp.eval (hybridGame3 C I F tw x D (n + C.size)) := by
  simp only [hybridGame3, hybView3, hybSlot00Over_eq_end C _ hj, isHiddenAt_eq_end C _ hj]

private lemma eval_realExperiment_reduction3Step_all {σ : Signature} {n m : ℕ} {K T : Type}
    [Fintype K] [Nonempty K] [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View3 C.topology K → ProbComp Bool) (j : ℕ) :
    ProbComp.eval (PRF.realExperiment F (reduction3Step C I F tw x D j)) =
      ProbComp.eval (hybridGame3 C I F tw x D j) := by
  by_cases hj : j < n + C.size
  · exact eval_realExperiment_reduction3Step C I F tw x D j hj
  · have hge : n + C.size ≤ j := by omega
    have htarg : ∀ (hwPre : Wire n C.size → HybWire K) (s : Slot C.topology),
        (let ⟨⟨g, ρ⟩, a⟩ := s
         decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)) =
          false := fun hwPre ⟨⟨g, ρ⟩, a⟩ => by
      have hlt := (C.topology.wires g a).toNat_lt
      simp only [decide_eq_false_iff_not, not_and]
      intro heq; omega
    simp only [PRF.realExperiment, reduction3Step, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    trans ((PMF.uniformOfFintype K).bind fun _ => ProbComp.eval (hybridGame3 C I F tw x D j))
    · congr 1
      funext key
      simp only [hybridGame3, hybView3, ProbComp.eval_bind, ProbComp.eval_uniform]
      congr 1
      funext coins
      rw [run_querySlots]
      simp only [ProbComp.eval_pure, PMF.pure_bind, htarg, Bool.false_eq_true, ↓reduceIte]
      rfl
    · exact PMF.bind_const _ _

private theorem eval_run_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (P : ℕ → ℕ) (k : ℕ) (T : BitString k → BitString (k + 1) × Bool) :
    ProbComp.eval (((labelCodec k).adapt (prvSimReduction family B P k [])).run
        fun t => pure (T t)) =
      (ProbComp.eval ((B k).choose ())).bind fun p =>
        if p.fst.input.length = p.fst.fn.val.n ∧ 8 * p.fst.fn.val.q ≤ 2 ^ k then
          (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
            ProbComp.eval ((reduction3Step (toCircuit p.fst.fn) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit p.fst.fn).topology k)
              (BitString.ofList p.fst.fn.val.n p.fst.input)
              (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j.val).run
              fun t => pure (T t))
        else ProbComp.eval ((B k).guess p.snd none) := by
  rw [OracleCodec.run_adapt]
  simp only [prvSimReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind]
  congr 1
  funext ⟨query, state⟩
  dsimp only
  split_ifs with hcond
  · rcases hcond with ⟨hx, h8q⟩
    have hiter :
        ProbOracleComp.run
          (OracleComp.iterate (8 * query.fn.val.q)
            (fun acc => replyStepWord (k + 2) (BitString.lowBits k acc.length) acc) [])
          ((labelCodec k).wordOracle fun t => pure (T t)) =
        pure ((List.range (8 * query.fn.val.q)).map fun idx =>
          labelBits (T (BitString.ofList k (BitString.lowBits k idx)))) := by
      simpa only [List.take_of_length_le (length_labelBits _).le] using
        run_iterate_replyStepWord (k + 2) (8 * query.fn.val.q) (BitString.lowBits k)
          ((labelCodec k).wordOracle fun t => pure (T t))
          (fun idx => labelBits (T (BitString.ofList k (BitString.lowBits k idx)))) fun idx _ => by
            simp [OracleCodec.wordOracle, labelCodec, OracleCodec.bitString, labelBits]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, hiter, pure_bind,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map]
    rw [PMF.bind_comm]
    congr 1
    funext j
    have hq : query.fn.val.q = (toCircuit query.fn).size := (size_toCircuit query.fn).symm
    have hcoins_eq :
        (BitString.uniformList (hybCoinLen k query.fn.val.n query.fn.val.m query.fn.val.q)).bind
          (fun coins => ProbComp.eval ((B k).guess state (some (hybViewWord family k query.fn.val
            query.input j.val coins ((List.range (8 * query.fn.val.q)).map fun idx =>
              labelBits (T (BitString.ofList k (BitString.lowBits k idx)))))))) =
        (PMF.uniformOfFintype (HybCoins (toCircuit query.fn) (BitString (k + 1)))).bind
          (fun hcT =>
            let F := PRF.label (PRF.atLevel family (k + 1))
            let tw := slotTweak (toCircuit query.fn).topology k
            let xB := BitString.ofList query.fn.val.n query.input
            let hwPre := hybWire (toCircuit query.fn) fullInterpretation F tw xB hcT
              (hybSlot00Over _ hcT j.val)
            let target : Slot (toCircuit query.fn).topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
              decide (((toCircuit query.fn).topology.wires g a).toNat = j.val ∧
                ρ a ≠ (hwPre ((toCircuit query.fn).topology.wires g a)).actCol)
            let slot00 : Slot (toCircuit query.fn).topology → Option (BitString (k + 1) × Bool) :=
              fun s =>
                let ⟨⟨g, _⟩, a⟩ := s
                if ((toCircuit query.fn).topology.wires g a).toNat < j.val then
                  some (hcT.zeroSlot s)
                else if target s then some (T (tw s))
                else none
            let slotOver : Slot (toCircuit query.fn).topology → Option (BitString (k + 1) × Bool) :=
              fun s => if target s then some (T (tw s)) else none
            let hw := hybWire (toCircuit query.fn) fullInterpretation F tw xB hcT slot00
            ProbComp.eval ((B k).guess state (some (viewWord3 k query.fn
              (hybView3Of (toCircuit query.fn) fullInterpretation F tw xB hcT hw slotOver
                (isHiddenAt (toCircuit query.fn) hwPre j.val)))))) := by
      conv_lhs =>
        arg 1
        rw [hq]
      rw [← uniformList_map_hybCoins k (toCircuit query.fn) (arity_topology_toCircuit query.fn),
        PMF.bind_map]
      apply Probability.PMF.bind_congr_on_support _ _ _
      intro coins hmem
      have hcl := BitString.length_of_mem_support_uniformList hmem
      let bCoins := coins.take (query.fn.val.n + query.fn.val.m)
      let rest := coins.drop (query.fn.val.n + query.fn.val.m)
      let kCoins := rest.take ((2 * query.fn.val.n + (toCircuit query.fn).size) * (k + 1))
      let lCoins := rest.drop ((2 * query.fn.val.n + (toCircuit query.fn).size) * (k + 1))
      have hbl : bCoins.length = query.fn.val.n + query.fn.val.m := by
        dsimp only [bCoins]; rw [List.length_take, hcl]; dsimp only [hybCoinLen]; omega
      have hkl : kCoins.length = (2 * query.fn.val.n + query.fn.val.q) * (k + 1) := by
        dsimp only [kCoins, rest]
        rw [List.length_take, List.length_drop, hcl, hq]; dsimp only [hybCoinLen]; omega
      have hre : (bCoins ++ kCoins) ++ lCoins = coins := by
        simp only [bCoins, kCoins, lCoins, rest, List.append_assoc, List.take_append_drop]
      dsimp only [Function.comp_def]
      conv_lhs => rw [← hre]
      rw [hybViewWord_eq family k query.fn hx hbl hkl j.val T]
    dsimp only [Function.comp_def]
    rw [hcoins_eq]
    simp only [reduction3Step, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    congr 1
    funext hcT
    rw [run_querySlots]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    apply congrArg ProbComp.eval
    apply congrArg ((B k).guess state)
    apply congrArg some
    apply congrArg (viewWord3 k query.fn)
    congr 1
    · congr 1
      funext ⟨⟨_, _⟩, _⟩
      dsimp only
      split_ifs <;> rfl
    · funext ⟨⟨_, _⟩, _⟩
      dsimp only
      split_ifs <;> rfl
  · simp only [ProbOracleComp.run_sample]

/-- Exact per-oracle decomposition linking `prvSimReduction` directly to the averaged typed
reduction `reduction3`: on every valid query `(f, x)` in the support of `(B k).choose ()`, indices
below `m = f.n + (toCircuit f).size` run `reduction3` with probability `m / dyadicSize (P k)`, and
the remaining padding indices `m ≤ j < dyadicSize (P k)` run the oracle-independent tail steps. -/
private theorem eval_run_prvSimReduction_eq_reduction3 {σ : Type}
    (B : ℕ → PrvSimAdversary ValidCircuit σ) (P : ℕ → ℕ) (k : ℕ)
    (T : BitString k → BitString (k + 1) × Bool) (b : Bool)
    (hP : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P k) :
    ProbComp.eval (((labelCodec k).adapt (prvSimReduction family B P k [])).run
        fun t => pure (T t)) b =
      ∑' p : Query ValidCircuit × σ, ProbComp.eval ((B k).choose ()) p *
        if p.fst.input.length = p.fst.fn.val.n ∧ 8 * p.fst.fn.val.q ≤ 2 ^ k then
          let m := p.fst.fn.val.n + (toCircuit p.fst.fn).size
          let M := Probability.dyadicSize (P k)
          letI : NeZero m := ⟨by
            have h1 : 1 ≤ p.fst.fn.val.m := p.fst.fn.property.one_le_m
            have h2 : p.fst.fn.val.m ≤ p.fst.fn.val.q := p.fst.fn.property.m_le_q
            have h3 : (toCircuit p.fst.fn).size = p.fst.fn.val.q := size_toCircuit p.fst.fn
            omega⟩
          ((m : ENNReal) / (M : ENNReal)) *
            ProbComp.eval ((reduction3 (toCircuit p.fst.fn) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit p.fst.fn).topology k)
              (BitString.ofList p.fst.fn.val.n p.fst.input)
              (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V)))).run
              fun t => pure (T t)) b +
          (M : ENNReal)⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => m ≤ j.val),
              ProbComp.eval ((reduction3Step (toCircuit p.fst.fn) fullInterpretation
                (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit p.fst.fn).topology k)
                (BitString.ofList p.fst.fn.val.n p.fst.input)
                (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j.val).run
                fun t => pure (T t)) b
        else ProbComp.eval ((B k).guess p.snd none) b := by
  rw [eval_run_prvSimReduction, PMF.bind_apply]
  apply tsum_congr
  rintro ⟨query, state⟩
  by_cases hmem : (query, state) ∈ (ProbComp.eval ((B k).choose ())).support
  · congr 1
    dsimp only
    split_ifs with h
    · set m := query.fn.val.n + (toCircuit query.fn).size
      set M := Probability.dyadicSize (P k)
      have hm_pos : 0 < m := by
        have h1 : 1 ≤ query.fn.val.m := query.fn.property.one_le_m
        have h2 : query.fn.val.m ≤ query.fn.val.q := query.fn.property.m_le_q
        have h3 : (toCircuit query.fn).size = query.fn.val.q := size_toCircuit query.fn
        omega
      have hle : m ≤ M := by
        change query.fn.val.n + (toCircuit query.fn).size ≤ Probability.dyadicSize (P k)
        rw [size_toCircuit]
        exact (hP query state hmem h.left).trans (Probability.lt_dyadicSize _).le
      have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hm_pos hle)
      set step : ℕ → ENNReal := fun j =>
        ProbComp.eval ((reduction3Step (toCircuit query.fn) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit query.fn).topology k)
          (BitString.ofList query.fn.val.n query.input)
          (fun V => (B k).guess state (some (viewWord3 k query.fn V))) j).run
          fun t => pure (T t)) b
      have hred :
          ProbComp.eval ((reduction3 (toCircuit query.fn) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit query.fn).topology k)
            (BitString.ofList query.fn.val.n query.input)
            (fun V => (B k).guess state (some (viewWord3 k query.fn V)))).run
            fun t => pure (T t)) b =
          (m : ENNReal)⁻¹ * ∑ i : Fin m, step i.val := by
        simp only [reduction3, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply, PMF.uniformOfFintype_apply,
          tsum_fintype, Fintype.card_fin, Finset.mul_sum]
        rfl
      have hlhs :
          ((PMF.uniformOfFintype (Fin M)).bind fun j =>
            ProbComp.eval ((reduction3Step (toCircuit query.fn) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit query.fn).topology k)
              (BitString.ofList query.fn.val.n query.input)
              (fun V => (B k).guess state (some (viewWord3 k query.fn V))) j.val).run
              fun t => pure (T t))) b =
          (M : ENNReal)⁻¹ * ∑ j : Fin M, step j.val := by
        simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin,
          Finset.mul_sum]
        rfl
      have hlow : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < m), step j.val =
          ∑ i : Fin m, step i.val := by
        symm
        refine Finset.sum_nbij (fun i : Fin m => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) ?_ ?_ ?_ ?_
        · intro i _; simp [i.isLt]
        · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := M)) heq)
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro i _; rfl
      have hhi : Finset.univ.filter (fun j : Fin M => ¬ j.val < m) =
          Finset.univ.filter (fun j : Fin M => m ≤ j.val) := by
        ext j; simp
      have hcancel :
          ((m : ENNReal) / (M : ENNReal)) * ((m : ENNReal)⁻¹ * ∑ i : Fin m, step i.val) =
          (M : ENNReal)⁻¹ * ∑ i : Fin m, step i.val := by
        rw [div_eq_mul_inv, mul_right_comm (m : ENNReal), ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
            (ENNReal.natCast_ne_top m), one_mul, mul_comm]
      rw [hlhs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.val < m),
        hlow, hhi, mul_add]
      congr 1
      rw [hred, hcancel]
    · rfl
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

/-- The `j`-th global hybrid game for `prvSimAdvantage_simWord_eq`. -/
private noncomputable def prvSimHybrid {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k j : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun p =>
    if p.fst.input.length = p.fst.fn.val.n then
      ProbComp.eval (hybridGame3 (toCircuit p.fst.fn) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit p.fst.fn).topology k)
        (BitString.ofList p.fst.fn.val.n p.fst.input)
        (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j)
    else ProbComp.eval ((B k).guess p.snd none)

/-- **The `prv.sim` advantage of `B k` against `simWord` equals `dyadicSize (P k)` times the
label-PRF advantage of `prvSimReduction`.** -/
theorem prvSimAdvantage_simWord_eq {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (P : ℕ → ℕ) (k : ℕ)
    (hP : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P k)
    (hk : 8 * P k ≤ 2 ^ k) :
    prvSimAdvantage (scheme family) phiTopo k (simWord family k) (B k) =
      Probability.dyadicSize (P k) * PRF.advantage (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (prvSimReduction family B P k [])) := by
  have hreal0 : ProbComp.eval (prvSimExperiment (scheme family) phiTopo k (simWord family k)
      (B k) true) = prvSimHybrid family B k 0 := by
    simp only [prvSimExperiment, prvSimHybrid, ProbComp.eval_bind]
    apply Probability.PMF.bind_congr_on_support _ _ _
    rintro ⟨query, state⟩ _
    dsimp only
    by_cases hx : query.input.length = query.fn.val.n
    · change ProbComp.eval (if query.input.length = query.fn.val.n then _ else _) = _
      simp only [hx, ↓reduceIte, ProbComp.eval_bind, eval_prvView_eq_realView3 family k query hx,
        PMF.bind_map]
      rw [hybridGame3_zero]
      simp only [realGame3, ProbComp.eval_bind]
      rfl
    · change ProbComp.eval (if query.input.length = query.fn.val.n then _ else _) = _
      simp only [hx, ↓reduceIte]
  have hideal_end : ProbComp.eval (prvSimExperiment (scheme family) phiTopo k (simWord family k)
      (B k) false) = prvSimHybrid family B k (Probability.dyadicSize (P k)) := by
    simp only [prvSimExperiment, prvSimHybrid, ProbComp.eval_bind]
    apply Probability.PMF.bind_congr_on_support _ _ _
    rintro ⟨query, state⟩ hmem
    dsimp only
    by_cases hx : query.input.length = query.fn.val.n
    · change ProbComp.eval (if query.input.length = query.fn.val.n then _ else _) = _
      simp only [hx, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        eval_simWord family k query.fn, PMF.bind_map]
      have hle : query.fn.val.n + (toCircuit query.fn).size ≤ Probability.dyadicSize (P k) := by
        rw [size_toCircuit]
        exact (hP query state hmem hx).trans (Probability.lt_dyadicSize _).le
      rw [hybridGame3_eq_end_of_le _ _ _ _ _ _ hle, hybridGame3_end]
      simp only [simGame3, ProbComp.eval_bind]
      have hev : BitString.ofList query.fn.val.m
            ((scheme family).ev query.fn query.input) =
          (toCircuit query.fn).eval fullInterpretation
            (BitString.ofList query.fn.val.n query.input) := by
        have hof : List.ofFn (BitString.ofList query.fn.val.n query.input) = query.input :=
          BitString.ofFn_ofList hx
        apply List.ofFn_injective
        rw [eval_toCircuit, hof]
        exact BitString.ofFn_ofList
          (ConventionalCircuit.length_evalCirc query.fn.val query.input query.fn.property.m_le_q)
      rw [hev]
      rfl
    · change ProbComp.eval (if query.input.length = query.fn.val.n then _ else _) = _
      simp only [hx, ↓reduceIte]
  have hred_real :
      ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (prvSimReduction family B P k []))) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
        prvSimHybrid family B k j.val := by
    simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_prvSimReduction]
    rw [PMF.bind_comm]
    have hbody :
        (ProbComp.eval ((B k).choose ())).bind (fun p =>
          (PMF.uniformOfFintype (BitString (k + 1))).bind fun key =>
            if p.fst.input.length = p.fst.fn.val.n ∧ 8 * p.fst.fn.val.q ≤ 2 ^ k then
              (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
                ProbComp.eval ((reduction3Step (toCircuit p.fst.fn) fullInterpretation
                  (PRF.label (PRF.atLevel family (k + 1)))
                  (slotTweak (toCircuit p.fst.fn).topology k)
                  (BitString.ofList p.fst.fn.val.n p.fst.input)
                  (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j.val).run
                  fun t => pure (PRF.label (PRF.atLevel family (k + 1)) key t))
            else ProbComp.eval ((B k).guess p.snd none)) =
        (ProbComp.eval ((B k).choose ())).bind (fun p =>
          (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
            if p.fst.input.length = p.fst.fn.val.n then
              ProbComp.eval (hybridGame3 (toCircuit p.fst.fn) fullInterpretation
                (PRF.label (PRF.atLevel family (k + 1)))
                (slotTweak (toCircuit p.fst.fn).topology k)
                (BitString.ofList p.fst.fn.val.n p.fst.input)
                (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j.val)
            else ProbComp.eval ((B k).guess p.snd none)) := by
      apply Probability.PMF.bind_congr_on_support _ _ _
      rintro ⟨query, state⟩ hmem
      dsimp only
      by_cases hx : query.input.length = query.fn.val.n
      · have h8q : 8 * query.fn.val.q ≤ 2 ^ k := by
          have := hP query state hmem hx; omega
        simp only [hx, h8q, and_self, ↓reduceIte]
        rw [PMF.bind_comm]
        congr 1
        funext j
        simpa only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform] using
          eval_realExperiment_reduction3Step_all (toCircuit query.fn) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit query.fn).topology k)
            (BitString.ofList query.fn.val.n query.input)
            (fun V => (B k).guess state (some (viewWord3 k query.fn V))) j.val
      · simp only [hx, false_and, ↓reduceIte, PMF.bind_const]
    rw [hbody, PMF.bind_comm]
    rfl
  have hred_ideal :
      ProbComp.eval (PRF.idealExperiment
        ((labelCodec k).adapt (prvSimReduction family B P k []))) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
        prvSimHybrid family B k (j.val + 1) := by
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_prvSimReduction]
    rw [PMF.bind_comm]
    have hbody :
        (ProbComp.eval ((B k).choose ())).bind (fun p =>
          (PMF.uniformOfFintype (BitString k → BitString (k + 1) × Bool)).bind fun T =>
            if p.fst.input.length = p.fst.fn.val.n ∧ 8 * p.fst.fn.val.q ≤ 2 ^ k then
              (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
                ProbComp.eval ((reduction3Step (toCircuit p.fst.fn) fullInterpretation
                  (PRF.label (PRF.atLevel family (k + 1)))
                  (slotTweak (toCircuit p.fst.fn).topology k)
                  (BitString.ofList p.fst.fn.val.n p.fst.input)
                  (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) j.val).run
                  fun t => pure (T t))
            else ProbComp.eval ((B k).guess p.snd none)) =
        (ProbComp.eval ((B k).choose ())).bind (fun p =>
          (PMF.uniformOfFintype (Fin (Probability.dyadicSize (P k)))).bind fun j =>
            if p.fst.input.length = p.fst.fn.val.n then
              ProbComp.eval (hybridGame3 (toCircuit p.fst.fn) fullInterpretation
                (PRF.label (PRF.atLevel family (k + 1)))
                (slotTweak (toCircuit p.fst.fn).topology k)
                (BitString.ofList p.fst.fn.val.n p.fst.input)
                (fun V => (B k).guess p.snd (some (viewWord3 k p.fst.fn V))) (j.val + 1))
            else ProbComp.eval ((B k).guess p.snd none)) := by
      apply Probability.PMF.bind_congr_on_support _ _ _
      rintro ⟨query, state⟩ hmem
      dsimp only
      by_cases hx : query.input.length = query.fn.val.n
      · have h8q : 8 * query.fn.val.q ≤ 2 ^ k := by
          have := hP query state hmem hx; omega
        simp only [hx, h8q, and_self, ↓reduceIte]
        rw [PMF.bind_comm]
        congr 1
        funext j
        simpa only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform] using
          eval_idealExperiment_reduction3Step (toCircuit query.fn) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit query.fn).topology k)
            (slotTweak_injective k query.fn h8q)
            (BitString.ofList query.fn.val.n query.input)
            (fun V => (B k).guess state (some (viewWord3 k query.fn V))) j.val
      · simp only [hx, false_and, ↓reduceIte, PMF.bind_const]
    rw [hbody, PMF.bind_comm]
    rfl
  rw [prvSimAdvantage, Experiment.advantage, hideal_end, hreal0, Game.advantage_comm,
    Game.advantage_hybrid_average (prvSimHybrid family B k) _ _ le_rfl, PRF.advantage,
    hred_real, hred_ideal]
  simp only [Fin.is_lt, ↓reduceIte]

/-! ### Efficiency of `prvSimReduction` -/

section Efficiency

variable {family} (hfamily : ComputableInPolyTime family.uncurry (encPair encBits encBits) encBits)
include hfamily

private abbrev encSlot00In :
    ((((ℕ × ℕ × ℕ) × (List Bool × List (List Bool))) × (Bool × ℕ)) ×
      ((List Bool × List Bool) × (ℕ × ℕ))) ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encBits (encList encBits)))
      (encPair encBool encUnary))
    (encPair (encPair encBits encBits) (encPair encUnary encUnary))

private lemma hybSlot00Word_polyTime :
    ComputableInPolyTime
      (fun x => hybSlot00Word family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
        x.fst.fst.snd.fst x.fst.fst.snd.snd x.fst.snd.fst x.fst.snd.snd
        x.snd.fst.fst x.snd.fst.snd x.snd.snd.fst x.snd.snd.snd)
      encSlot00In encBits := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × (List Bool × List (List Bool))) × (Bool × ℕ)) ×
        ((List Bool × List Bool) × (ℕ × ℕ))) => x.fst)
      encSlot00In
      (encPair
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair encBits (encList encBits)))
        (encPair encBool encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × (List Bool × List (List Bool))) × (Bool × ℕ)) ×
        ((List Bool × List Bool) × (ℕ × ℕ))) => x.snd)
      encSlot00In (encPair (encPair encBits encBits) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'.fst'
  have hq := hf.fst'.fst'.snd'.fst'
  have hj := hf.fst'.fst'.snd'.snd'
  have hlC := hf.fst'.snd'.fst'
  have hrs := hf.fst'.snd'.snd'
  have huse := hf.snd'.fst'
  have hwIdx := hf.snd'.snd'
  have hstPre := hs.fst'.fst'
  have hst := hs.fst'.snd'
  have hg := hs.snd'.fst'
  have ha := hs.snd'.snd'
  let getActKey := fun x : ((((ℕ × ℕ × ℕ) × (List Bool × List (List Bool))) × (Bool × ℕ)) ×
      ((List Bool × List Bool) × (ℕ × ℕ))) =>
    (x.snd.fst.snd.drop 1).take (x.fst.fst.fst.fst + 1)
  let getInactKey := fun x : ((((ℕ × ℕ × ℕ) × (List Bool × List (List Bool))) × (Bool × ℕ)) ×
      ((List Bool × List Bool) × (ℕ × ℕ))) =>
    (x.snd.fst.snd.drop (x.fst.fst.fst.fst + 2)).take (x.fst.fst.fst.fst + 1)
  have hak : ComputableInPolyTime getActKey encSlot00In encBits := by
    dsimp only [getActKey]; polytime
  have hik : ComputableInPolyTime getInactKey encSlot00In encBits := by
    dsimp only [getInactKey]; polytime
  have htw := tweak_polyTime hk hg (ComputableInPolyTime.const 0) ha
  have hwA := labelWord_polyTime hfamily hk hak htw
  have hwI := labelWord_polyTime hfamily hk hik htw
  have hsim : ComputableInPolyTime (fun x =>
      simLabel x.fst.fst.fst.fst x.fst.fst.snd.fst
        (3 * x.fst.fst.fst.snd.fst + 8 * x.snd.snd.fst + x.snd.snd.snd))
      encSlot00In encBits := by
    dsimp only [simLabel]; polytime
  have hor : ComputableInPolyTime (fun x =>
      x.fst.fst.snd.snd.getD (8 * x.snd.snd.fst + x.snd.snd.snd) [])
      encSlot00In encBits := by
    polytime
  have hc3 : ComputableInPolyTime (fun x =>
      x.fst.snd.fst && decide (x.fst.snd.snd = x.fst.fst.fst.snd.snd) &&
        x.snd.fst.fst.getD 0 false) encSlot00In encBool := by
    polytime
  have hb3 := ComputableInPolyTime.ite hc3 hor hwI
  have hc2 : ComputableInPolyTime (fun x => decide (x.fst.snd.snd < x.fst.fst.fst.snd.snd))
      encSlot00In encBool := by
    polytime
  have hb2 := ComputableInPolyTime.ite hc2 hsim hb3
  have hc1 : ComputableInPolyTime (fun x => !x.snd.fst.snd.getD 0 false)
      encSlot00In encBool := by
    polytime
  convert ComputableInPolyTime.ite hc1 hwA hb2 using 1
  funext x
  simp [hybSlot00Word, getActKey, getInactKey]

private abbrev encWireStepPar :
    (((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) ↪ List Bool :=
  encPair
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encBits (encPair encBits encBits)))
    (encPair (encPair (encList encBits) (encList encBits)) encBool)

private abbrev encWireStepIn :
    (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) ↪ List Bool :=
  encPair (encPair encWireStepPar (encPair encNat (encPair encNat encBits)))
    (encPair (encList encBits) encUnary)

private lemma hybWireStep_polyTime :
    ComputableInPolyTime
      (fun x => hybWireStep family
        x.fst.fst.fst.fst.fst x.fst.fst.fst.fst.snd.fst x.fst.fst.fst.fst.snd.snd.fst
        x.fst.fst.fst.fst.snd.snd.snd x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd.fst
        x.fst.fst.fst.snd.snd.snd x.fst.fst.snd.fst.fst x.fst.fst.snd.fst.snd x.fst.fst.snd.snd
        x.fst.snd.fst x.fst.snd.snd.fst x.fst.snd.snd.snd x.snd.fst x.snd.snd)
      encWireStepIn (encList encBits) := by
  have hf : ComputableInPolyTime
      (fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
        ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
        (List (List Bool) × ℕ)) => x.fst)
      encWireStepIn (encPair encWireStepPar (encPair encNat (encPair encNat encBits))) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
        ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
        (List (List Bool) × ℕ)) => x.snd)
      encWireStepIn (encPair (encList encBits) encUnary) :=
    ComputableInPolyTime.snd _ _
  have hp := hf.fst'
  have hk := hp.fst'.fst'.fst'
  have hn := hp.fst'.fst'.snd'.fst'
  have hq := hp.fst'.fst'.snd'.snd'.fst'
  have hj := hp.fst'.fst'.snd'.snd'.snd'
  have hkC := hp.fst'.snd'.fst'
  have hlC := hp.fst'.snd'.snd'.fst'
  have htr := hp.fst'.snd'.snd'.snd'
  have hpre := hp.snd'.fst'.fst'
  have hrs := hp.snd'.fst'.snd'
  have huse := hp.snd'.snd'
  have ha := hf.snd'.fst'
  have hb := hf.snd'.snd'.fst'
  have ht := hf.snd'.snd'.snd'
  have hhw := hs.fst'
  have hg := hs.snd'
  let getWA := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    min (x.snd.fst.length + 1) x.fst.snd.fst - 1
  let getWB := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    min (x.snd.fst.length + 1) x.fst.snd.snd.fst - 1
  have hwA : ComputableInPolyTime getWA encWireStepIn encUnary := by
    dsimp only [getWA]; polytime
  have hwB : ComputableInPolyTime getWB encWireStepIn encUnary := by
    dsimp only [getWB]; polytime
  let getStA := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => x.snd.fst.getD (getWA x) []
  let getStB := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => x.snd.fst.getD (getWB x) []
  let getPreA := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => x.fst.fst.snd.fst.fst.getD (getWA x) []
  let getPreB := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => x.fst.fst.snd.fst.fst.getD (getWB x) []
  have hstA : ComputableInPolyTime getStA encWireStepIn encBits := by
    dsimp only [getStA]; polytime
  have hstB : ComputableInPolyTime getStB encWireStepIn encBits := by
    dsimp only [getStB]; polytime
  have hpreA : ComputableInPolyTime getPreA encWireStepIn encBits := by
    dsimp only [getPreA]; polytime
  have hpreB : ComputableInPolyTime getPreB encWireStepIn encBits := by
    dsimp only [getPreB]; polytime
  have hbaseSlot := (hk.prod (hq.prod hj)).prod (hlC.prod hrs)
  let getS0 := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => hybSlot00Word family
    x.fst.fst.fst.fst.fst x.fst.fst.fst.fst.snd.snd.fst x.fst.fst.fst.fst.snd.snd.snd
    x.fst.fst.fst.snd.snd.fst x.fst.fst.snd.fst.snd x.fst.fst.snd.snd
    (getWA x) (getPreA x) (getStA x) x.snd.snd 0
  let getS1 := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => hybSlot00Word family
    x.fst.fst.fst.fst.fst x.fst.fst.fst.fst.snd.snd.fst x.fst.fst.fst.fst.snd.snd.snd
    x.fst.fst.fst.snd.snd.fst x.fst.fst.snd.fst.snd x.fst.fst.snd.snd
    (getWB x) (getPreB x) (getStB x) x.snd.snd 1
  have hs0 : ComputableInPolyTime getS0 encWireStepIn encBits :=
    (hybSlot00Word_polyTime hfamily).comp
      ((hbaseSlot.prod (huse.prod hwA)).prod
        ((hpreA.prod hstA).prod (hg.prod (ComputableInPolyTime.const 0))))
  have hs1 : ComputableInPolyTime getS1 encWireStepIn encBits :=
    (hybSlot00Word_polyTime hfamily).comp
      ((hbaseSlot.prod (huse.prod hwB)).prod
        ((hpreB.prod hstB).prod (hg.prod (ComputableInPolyTime.const 1))))
  let getMask := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) => List.zipWith xor (getS0 x) (getS1 x)
  have hmask : ComputableInPolyTime getMask encWireStepIn encBits := by
    dsimp only [getMask]; polytime
  let getK00 := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    (getMask x).take (x.fst.fst.fst.fst.fst + 1) ++
      List.replicate (x.fst.fst.fst.fst.fst + 1 -
        ((getMask x).take (x.fst.fst.fst.fst.fst + 1)).length) false
  have hk00 : ComputableInPolyTime getK00 encWireStepIn encBits := by
    dsimp only [getK00]; polytime
  let getB00 := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    x.fst.snd.snd.snd.getD
      ((if (x.fst.fst.fst.snd.snd.snd.getD (getWA x) false ^^ (getStA x).getD 0 false)
          then 2 else 0) +
        (if (x.fst.fst.fst.snd.snd.snd.getD (getWB x) false ^^ (getStB x).getD 0 false)
          then 1 else 0)) false
  have hb00 : ComputableInPolyTime getB00 encWireStepIn encBool := by
    dsimp only [getB00]; polytime
  let getTrG := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    x.fst.fst.fst.snd.snd.snd.getD (x.fst.fst.fst.fst.snd.fst + x.snd.snd) false
  have htrG : ComputableInPolyTime getTrG encWireStepIn encBool := by
    dsimp only [getTrG]; polytime
  let getGk := fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
      (List (List Bool) × ℕ)) =>
    BitString.listRow (x.fst.fst.fst.fst.fst + 1)
      (x.fst.fst.fst.fst.snd.fst + x.snd.snd) x.fst.fst.fst.snd.fst
  have hgk : ComputableInPolyTime getGk encWireStepIn encBits := by
    dsimp only [getGk]; polytime
  have hactCol : ComputableInPolyTime
      (fun x => getTrG x ^^ ((getMask x).getD (x.fst.fst.fst.fst.fst + 1) false ^^ getB00 x))
      encWireStepIn encBool := by
    polytime
  have hcond : ComputableInPolyTime (fun x => getB00 x == getTrG x) encWireStepIn encBool := by
    polytime
  have hactKey := ComputableInPolyTime.ite hcond hk00 hgk
  have hinactKey := ComputableInPolyTime.ite hcond hgk hk00
  have hentry : ComputableInPolyTime
      (fun x => [getTrG x ^^ ((getMask x).getD (x.fst.fst.fst.fst.fst + 1) false ^^ getB00 x)] ++
        (if getB00 x == getTrG x then getK00 x else getGk x) ++
        (if getB00 x == getTrG x then getGk x else getK00 x))
      encWireStepIn encBits := by
    polytime
  have hres : ComputableInPolyTime
      (fun x : (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) × (ℕ × ℕ × List Bool)) ×
          (List (List Bool) × ℕ)) =>
        x.snd.fst ++ [[getTrG x ^^ ((getMask x).getD (x.fst.fst.fst.fst.fst + 1) false ^^
            getB00 x)] ++
          (if getB00 x == getTrG x then getK00 x else getGk x) ++
          (if getB00 x == getTrG x then getGk x else getK00 x)])
      encWireStepIn (encList encBits) := by
    polytime
  exact hres

private abbrev encHybRowIn :
    ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary encUnary) (encPair encBits (encList encBits)))
      (encPair (encPair encUnary encUnary) (encPair encBool (encPair encBool encBool))))
    (encPair
      (encPair (encPair encBits encBits) (encPair encBits (encPair encBits encBits)))
      (encPair encBits (encPair encUnary encUnary)))

private lemma hybRow3_polyTime :
    ComputableInPolyTime
      (fun x => hybRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd
        x.fst.fst.snd.fst x.fst.fst.snd.snd
        x.fst.snd.fst.fst x.fst.snd.fst.snd
        x.fst.snd.snd.fst x.fst.snd.snd.snd.fst x.fst.snd.snd.snd.snd
        x.snd.fst.fst.fst x.snd.fst.fst.snd
        x.snd.fst.snd.fst x.snd.fst.snd.snd.fst x.snd.fst.snd.snd.snd
        x.snd.snd.fst x.snd.snd.snd.fst x.snd.snd.snd.snd)
      encHybRowIn encBits := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
        ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
        (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
          (List Bool × (ℕ × ℕ)))) => x.fst)
      encHybRowIn
      (encPair
        (encPair (encPair encUnary encUnary) (encPair encBits (encList encBits)))
        (encPair (encPair encUnary encUnary) (encPair encBool (encPair encBool encBool)))) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
        ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
        (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
          (List Bool × (ℕ × ℕ)))) => x.snd)
      encHybRowIn
      (encPair
        (encPair (encPair encBits encBits) (encPair encBits (encPair encBits encBits)))
        (encPair encBits (encPair encUnary encUnary))) :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'.fst'
  have hj := hf.fst'.fst'.snd'
  have hlC := hf.fst'.snd'.fst'
  have hrs := hf.fst'.snd'.snd'
  have hwA := hf.snd'.fst'.fst'
  have hwB := hf.snd'.fst'.snd'
  have htrA := hf.snd'.snd'.fst'
  have htrB := hf.snd'.snd'.snd'.fst'
  have htrG := hf.snd'.snd'.snd'.snd'
  have hpreA := hs.fst'.fst'.fst'
  have hpreB := hs.fst'.fst'.snd'
  have hstA := hs.fst'.snd'.fst'
  have hstB := hs.fst'.snd'.snd'.fst'
  have hstG := hs.fst'.snd'.snd'.snd'
  have ht := hs.snd'.fst'
  have hg := hs.snd'.snd'.fst'
  have hi' := hs.snd'.snd'.snd'
  let getR := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) => x.snd.snd.snd.snd + 1
  have hr : ComputableInPolyTime getR encHybRowIn encUnary := by
    dsimp only [getR]; polytime
  let getCA := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) => (getR x).testBit 1
  let getCB := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) => (getR x).testBit 0
  have hca : ComputableInPolyTime getCA encHybRowIn encBool := by
    dsimp only [getCA]; polytime
  have hcb : ComputableInPolyTime getCB encHybRowIn encBool := by
    dsimp only [getCB]; polytime
  let getHid := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    ((getCA x != x.snd.fst.fst.fst.getD 0 false) &&
        decide (x.fst.snd.fst.fst < x.fst.fst.fst.snd)) ||
      ((getCB x != x.snd.fst.fst.snd.getD 0 false) &&
        decide (x.fst.snd.fst.snd < x.fst.fst.fst.snd))
  have hhid : ComputableInPolyTime getHid encHybRowIn encBool := by
    dsimp only [getHid]; polytime
  have hfill : ComputableInPolyTime (fun x =>
      simLabel x.fst.fst.fst.fst x.fst.fst.snd.fst (3 * x.snd.snd.snd.fst + x.snd.snd.snd.snd))
      encHybRowIn encBits := by
    dsimp only [simLabel]; polytime
  let getOutCol := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    x.snd.snd.fst.getD
      ((if (getCA x ^^ (x.fst.snd.snd.fst ^^ x.snd.fst.snd.fst.getD 0 false)) then 2 else 0) +
        (if (getCB x ^^ (x.fst.snd.snd.snd.fst ^^ x.snd.fst.snd.snd.fst.getD 0 false))
          then 1 else 0)) false ^^
      (x.fst.snd.snd.snd.snd ^^ x.snd.fst.snd.snd.snd.getD 0 false)
  have houtCol : ComputableInPolyTime getOutCol encHybRowIn encBool := by
    dsimp only [getOutCol]; polytime
  let getOutKey := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    if getOutCol x == x.snd.fst.snd.snd.snd.getD 0 false then
      (x.snd.fst.snd.snd.snd.drop 1).take (x.fst.fst.fst.fst + 1)
    else (x.snd.fst.snd.snd.snd.drop (x.fst.fst.fst.fst + 2)).take (x.fst.fst.fst.fst + 1)
  have houtKey : ComputableInPolyTime getOutKey encHybRowIn encBits := by
    dsimp only [getOutKey]; polytime
  let getKeyA := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    if getCA x == x.snd.fst.snd.fst.getD 0 false then
      (x.snd.fst.snd.fst.drop 1).take (x.fst.fst.fst.fst + 1)
    else (x.snd.fst.snd.fst.drop (x.fst.fst.fst.fst + 2)).take (x.fst.fst.fst.fst + 1)
  let getKeyB := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    if getCB x == x.snd.fst.snd.snd.fst.getD 0 false then
      (x.snd.fst.snd.snd.fst.drop 1).take (x.fst.fst.fst.fst + 1)
    else (x.snd.fst.snd.snd.fst.drop (x.fst.fst.fst.fst + 2)).take (x.fst.fst.fst.fst + 1)
  have hkeyA : ComputableInPolyTime getKeyA encHybRowIn encBits := by
    dsimp only [getKeyA]; polytime
  have hkeyB : ComputableInPolyTime getKeyB encHybRowIn encBits := by
    dsimp only [getKeyB]; polytime
  have htw0 := tweak_polyTime hk hg hr (ComputableInPolyTime.const 0)
  have htw1 := tweak_polyTime hk hg hr (ComputableInPolyTime.const 1)
  have hlw0 := labelWord_polyTime hfamily hk hkeyA htw0
  have hlw1 := labelWord_polyTime hfamily hk hkeyB htw1
  let getSlotA := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    if decide (x.fst.snd.fst.fst = x.fst.fst.fst.snd) &&
        (getCA x != x.snd.fst.fst.fst.getD 0 false) then
      x.fst.fst.snd.snd.getD (8 * x.snd.snd.snd.fst + 2 * getR x) []
    else labelWord family x.fst.fst.fst.fst (getKeyA x)
      (tweak x.fst.fst.fst.fst x.snd.snd.snd.fst (getR x) 0)
  let getSlotB := fun x : ((((ℕ × ℕ) × (List Bool × List (List Bool))) ×
      ((ℕ × ℕ) × (Bool × Bool × Bool))) ×
      (((List Bool × List Bool) × (List Bool × List Bool × List Bool)) ×
        (List Bool × (ℕ × ℕ)))) =>
    if decide (x.fst.snd.fst.snd = x.fst.fst.fst.snd) &&
        (getCB x != x.snd.fst.fst.snd.getD 0 false) then
      x.fst.fst.snd.snd.getD (8 * x.snd.snd.snd.fst + 2 * getR x + 1) []
    else labelWord family x.fst.fst.fst.fst (getKeyB x)
      (tweak x.fst.fst.fst.fst x.snd.snd.snd.fst (getR x) 1)
  have hslotA : ComputableInPolyTime getSlotA encHybRowIn encBits := by
    dsimp only [getSlotA]
    have hc : ComputableInPolyTime (fun x =>
        decide (x.fst.snd.fst.fst = x.fst.fst.fst.snd) &&
          (getCA x != x.snd.fst.fst.fst.getD 0 false)) encHybRowIn encBool := by
      polytime
    have hor : ComputableInPolyTime (fun x =>
        x.fst.fst.snd.snd.getD (8 * x.snd.snd.snd.fst + 2 * getR x) []) encHybRowIn encBits := by
      polytime
    exact ComputableInPolyTime.ite hc hor hlw0
  have hslotB : ComputableInPolyTime getSlotB encHybRowIn encBits := by
    dsimp only [getSlotB]
    have hc : ComputableInPolyTime (fun x =>
        decide (x.fst.snd.fst.snd = x.fst.fst.fst.snd) &&
          (getCB x != x.snd.fst.fst.snd.getD 0 false)) encHybRowIn encBool := by
      polytime
    have hor : ComputableInPolyTime (fun x =>
        x.fst.fst.snd.snd.getD (8 * x.snd.snd.snd.fst + 2 * getR x + 1) [])
        encHybRowIn encBits := by
      polytime
    exact ComputableInPolyTime.ite hc hor hlw1
  have helse : ComputableInPolyTime (fun x =>
      List.zipWith xor (getOutKey x ++ [getOutCol x]) (List.zipWith xor (getSlotA x) (getSlotB x)))
      encHybRowIn encBits := by
    polytime
  exact ComputableInPolyTime.ite hhid hfill helse

private abbrev encHybRawIn :
    (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
      (List Bool × List (List Bool))) ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary))
    (encPair encBits (encList encBits))

private abbrev encWireFoldPar :
    (((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) ×
      List (ℕ × ℕ × List Bool))) ↪ List Bool :=
  encPair encWireStepPar (encList (encPair encNat (encPair encNat encBits)))

private lemma hybWireFold_polyTime :
    ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) ×
          List (ℕ × ℕ × List Bool)) × List (List Bool) =>
        (List.range x.fst.snd.length).foldl
          (fun acc g =>
            let entry := x.fst.snd.getD g (0, 0, [])
            hybWireStep family
              x.fst.fst.fst.fst.fst x.fst.fst.fst.fst.snd.fst x.fst.fst.fst.fst.snd.snd.fst
              x.fst.fst.fst.fst.snd.snd.snd x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd.fst
              x.fst.fst.fst.snd.snd.snd x.fst.fst.snd.fst.fst x.fst.fst.snd.fst.snd
              x.fst.fst.snd.snd entry.fst entry.snd.fst entry.snd.snd acc g)
          x.snd)
      (encPair encWireFoldPar (encList encBits)) (encList encBits) := by
  let encIn := encPair encWireFoldPar (encList encBits)
  have hpar : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) ×
          List (ℕ × ℕ × List Bool)) × List (List Bool) => x.fst)
      encIn encWireFoldPar :=
    ComputableInPolyTime.fst _ _
  have hinit : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) ×
          List (ℕ × ℕ × List Bool)) × List (List Bool) => x.snd)
      encIn (encList encBits) :=
    ComputableInPolyTime.snd _ _
  have hlist : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) ×
          List (ℕ × ℕ × List Bool)) × List (List Bool) => List.range x.fst.snd.length)
      encIn (encList encUnary) := by
    have hgl := hpar.snd'
    polytime
  let step := fun (p : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
      ((List (List Bool) × List (List Bool)) × Bool)) × List (ℕ × ℕ × List Bool)))
      (acc : List (List Bool)) (g : ℕ) =>
    let entry := p.snd.getD g (0, 0, [])
    hybWireStep family p.fst.fst.fst.fst p.fst.fst.fst.snd.fst p.fst.fst.fst.snd.snd.fst
      p.fst.fst.fst.snd.snd.snd p.fst.fst.snd.fst p.fst.fst.snd.snd.fst p.fst.fst.snd.snd.snd
      p.fst.snd.fst.fst p.fst.snd.fst.snd p.fst.snd.snd entry.fst entry.snd.fst entry.snd.snd acc g
  have hstep : ComputableInPolyTime (fun z => step z.fst.fst z.fst.snd z.snd)
      (encPair (encPair encWireFoldPar (encList encBits)) encUnary) (encList encBits) := by
    have hzf : ComputableInPolyTime
        (fun z : ((((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) × List (ℕ × ℕ × List Bool)) ×
          List (List Bool)) × ℕ) => z.fst)
        (encPair (encPair encWireFoldPar (encList encBits)) encUnary)
        (encPair encWireFoldPar (encList encBits)) :=
      ComputableInPolyTime.fst _ _
    have hp := hzf.fst'
    have hacc := hzf.snd'
    have hg : ComputableInPolyTime
        (fun z : ((((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) × List (ℕ × ℕ × List Bool)) ×
          List (List Bool)) × ℕ) => z.snd)
        (encPair (encPair encWireFoldPar (encList encBits)) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hentry : ComputableInPolyTime (fun z => z.fst.fst.snd.getD z.snd (0, 0, []))
        (encPair (encPair encWireFoldPar (encList encBits)) encUnary)
        (encPair encNat (encPair encNat encBits)) := by
      have hgl := hp.snd'
      polytime
    exact (hybWireStep_polyTime hfamily).comp ((hp.fst'.prod hentry).prod (hacc.prod hg))
  have hk := hpar.fst'.fst'.fst'.fst'
  have hgrowth : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)) ×
          ((List (List Bool) × List (List Bool)) × Bool)) ×
          List (ℕ × ℕ × List Bool)) × List (List Bool) =>
        2 * (2 * x.fst.fst.fst.fst.fst + 3) + 1)
      encIn encUnary := by
    polytime
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encWireFoldPar) (encL := encList encUnary)
    (encB := encList encBits) (encA := encUnary) (encIn := encIn)
    hpar hlist hinit hstep (growth := fun x => 2 * (2 * x.fst.fst.fst.fst.fst + 3) + 1)
    (hgrowth.polyBounded_length.mono fun x => by
      rw [encUnary_apply, List.length_replicate])
    (fun x acc g _ => length_hybWireStep_enc_le family _ _ _ _ _ _ _ _ _ _ _ _ _ acc g)

private abbrev encHybGateBlockIn :
    ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
      ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encBits (encPair encBits (encList encBits))))
      (encPair (encPair (encList encBits) (encList encBits))
        (encList (encPair encNat (encPair encNat encBits)))))
    encUnary

omit hfamily in
private lemma hybGateRowLeft_polyTime :
    ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
          ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
        let entry := x.fst.snd.snd.getD x.snd (0, 0, [])
        let wA := min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst) entry.fst - 1
        let wB := min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst) entry.snd.fst - 1
        (((x.fst.fst.fst.fst, x.fst.fst.fst.snd.snd.snd),
          (x.fst.fst.snd.fst, x.fst.fst.snd.snd.snd)),
          ((wA, wB),
            (x.fst.fst.snd.snd.fst.getD wA false,
              x.fst.fst.snd.snd.fst.getD wB false,
              x.fst.fst.snd.snd.fst.getD (x.fst.fst.fst.snd.fst + x.snd) false))))
      encHybGateBlockIn
      (encPair
        (encPair (encPair encUnary encUnary) (encPair encBits (encList encBits)))
        (encPair (encPair encUnary encUnary) (encPair encBool (encPair encBool encBool)))) := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.fst)
      encHybGateBlockIn
      (encPair
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
          (encPair encBits (encPair encBits (encList encBits))))
        (encPair (encPair (encList encBits) (encList encBits))
          (encList (encPair encNat (encPair encNat encBits))))) :=
    ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.snd)
      encHybGateBlockIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'.fst'
  have hn := hf.fst'.fst'.snd'.fst'
  have hq := hf.fst'.fst'.snd'.snd'.fst'
  have hj := hf.fst'.fst'.snd'.snd'.snd'
  have hlC := hf.fst'.snd'.fst'
  have htr := hf.fst'.snd'.snd'.fst'
  have hrs := hf.fst'.snd'.snd'.snd'
  have hgates := hf.snd'.snd'
  have hentry : ComputableInPolyTime (fun x => x.fst.snd.snd.getD x.snd (0, 0, []))
      encHybGateBlockIn (encPair encNat (encPair encNat encBits)) := by
    polytime
  have ha := hentry.fst'
  have hb := hentry.snd'.fst'
  let getWA := fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
      ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
    min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst)
      (x.fst.snd.snd.getD x.snd (0, 0, [])).fst - 1
  let getWB := fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
      ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
    min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst)
      (x.fst.snd.snd.getD x.snd (0, 0, [])).snd.fst - 1
  have hwA : ComputableInPolyTime getWA encHybGateBlockIn encUnary := by
    dsimp only [getWA]; polytime
  have hwB : ComputableInPolyTime getWB encHybGateBlockIn encUnary := by
    dsimp only [getWB]; polytime
  have htrA : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.fst.getD (getWA x) false)
      encHybGateBlockIn encBool := by polytime
  have htrB : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.fst.getD (getWB x) false)
      encHybGateBlockIn encBool := by polytime
  have htrG : ComputableInPolyTime
      (fun x => x.fst.fst.snd.snd.fst.getD (x.fst.fst.fst.snd.fst + x.snd) false)
      encHybGateBlockIn encBool := by polytime
  exact ((hk.prod hj).prod (hlC.prod hrs)).prod
    ((hwA.prod hwB).prod (htrA.prod (htrB.prod htrG)))

omit hfamily in
private lemma hybGateRowSts_polyTime :
    ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
          ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
        let entry := x.fst.snd.snd.getD x.snd (0, 0, [])
        let wA := min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst) entry.fst - 1
        let wB := min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst) entry.snd.fst - 1
        ((x.fst.snd.fst.fst.getD wA [], x.fst.snd.fst.fst.getD wB []),
          (x.fst.snd.fst.snd.getD wA [], x.fst.snd.fst.snd.getD wB [],
            x.fst.snd.fst.snd.getD (x.fst.fst.fst.snd.fst + x.snd) [])))
      encHybGateBlockIn
      (encPair (encPair encBits encBits) (encPair encBits (encPair encBits encBits))) := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.fst)
      encHybGateBlockIn
      (encPair
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
          (encPair encBits (encPair encBits (encList encBits))))
        (encPair (encPair (encList encBits) (encList encBits))
          (encList (encPair encNat (encPair encNat encBits))))) :=
    ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.snd)
      encHybGateBlockIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hn := hf.fst'.fst'.snd'.fst'
  have hq := hf.fst'.fst'.snd'.snd'.fst'
  have hpre := hf.snd'.fst'.fst'
  have hhw := hf.snd'.fst'.snd'
  have hgates := hf.snd'.snd'
  have hentry : ComputableInPolyTime (fun x => x.fst.snd.snd.getD x.snd (0, 0, []))
      encHybGateBlockIn (encPair encNat (encPair encNat encBits)) := by
    polytime
  have ha := hentry.fst'
  have hb := hentry.snd'.fst'
  let getWA := fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
      ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
    min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst)
      (x.fst.snd.snd.getD x.snd (0, 0, [])).fst - 1
  let getWB := fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
      ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) =>
    min (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd.fst)
      (x.fst.snd.snd.getD x.snd (0, 0, [])).snd.fst - 1
  have hwA : ComputableInPolyTime getWA encHybGateBlockIn encUnary := by
    dsimp only [getWA]; polytime
  have hwB : ComputableInPolyTime getWB encHybGateBlockIn encUnary := by
    dsimp only [getWB]; polytime
  have hpreA : ComputableInPolyTime (fun x => x.fst.snd.fst.fst.getD (getWA x) [])
      encHybGateBlockIn encBits := by polytime
  have hpreB : ComputableInPolyTime (fun x => x.fst.snd.fst.fst.getD (getWB x) [])
      encHybGateBlockIn encBits := by polytime
  have hstA : ComputableInPolyTime (fun x => x.fst.snd.fst.snd.getD (getWA x) [])
      encHybGateBlockIn encBits := by polytime
  have hstB : ComputableInPolyTime (fun x => x.fst.snd.fst.snd.getD (getWB x) [])
      encHybGateBlockIn encBits := by polytime
  have hstG : ComputableInPolyTime
      (fun x => x.fst.snd.fst.snd.getD (x.fst.fst.fst.snd.fst + x.snd) [])
      encHybGateBlockIn encBits := by polytime
  exact (hpreA.prod hpreB).prod (hstA.prod (hstB.prod hstG))

private lemma hybGateRow_polyTime (i' : ℕ) :
    ComputableInPolyTime
      (fun x =>
        let k := x.fst.fst.fst.fst
        let n := x.fst.fst.fst.snd.fst
        let q := x.fst.fst.fst.snd.snd.fst
        let j := x.fst.fst.fst.snd.snd.snd
        let lCoins := x.fst.fst.snd.fst
        let trace := x.fst.fst.snd.snd.fst
        let rs := x.fst.fst.snd.snd.snd
        let hwPre := x.fst.snd.fst.fst
        let hw := x.fst.snd.fst.snd
        let gates := x.fst.snd.snd
        let g := x.snd
        let entry := gates.getD g (0, 0, [])
        let wA := min (n + q) entry.fst - 1
        let wB := min (n + q) entry.snd.fst - 1
        hybRow3 family k j lCoins rs wA wB (trace.getD wA false) (trace.getD wB false)
          (trace.getD (n + g) false) (hwPre.getD wA []) (hwPre.getD wB [])
          (hw.getD wA []) (hw.getD wB []) (hw.getD (n + g) []) entry.snd.snd g i')
      encHybGateBlockIn encBits := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.fst)
      encHybGateBlockIn
      (encPair
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
          (encPair encBits (encPair encBits (encList encBits))))
        (encPair (encPair (encList encBits) (encList encBits))
          (encList (encPair encNat (encPair encNat encBits))))) :=
    ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.snd)
      encHybGateBlockIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hgates := hf.snd'.snd'
  have hentry : ComputableInPolyTime (fun x => x.fst.snd.snd.getD x.snd (0, 0, []))
      encHybGateBlockIn (encPair encNat (encPair encNat encBits)) := by
    polytime
  have ht := hentry.snd'.snd'
  exact (hybRow3_polyTime hfamily).comp
    (hybGateRowLeft_polyTime.prod
      (hybGateRowSts_polyTime.prod (ht.prod (hg.prod (ComputableInPolyTime.const i')))))

private lemma hybGateBlock_polyTime :
    ComputableInPolyTime
      (fun x =>
        let k := x.fst.fst.fst.fst
        let n := x.fst.fst.fst.snd.fst
        let q := x.fst.fst.fst.snd.snd.fst
        let j := x.fst.fst.fst.snd.snd.snd
        let lCoins := x.fst.fst.snd.fst
        let trace := x.fst.fst.snd.snd.fst
        let rs := x.fst.fst.snd.snd.snd
        let hwPre := x.fst.snd.fst.fst
        let hw := x.fst.snd.fst.snd
        let gates := x.fst.snd.snd
        let g := x.snd
        let entry := gates.getD g (0, 0, [])
        let a := entry.fst
        let b := entry.snd.fst
        let t := entry.snd.snd
        let wA := min (n + q) a - 1
        let wB := min (n + q) b - 1
        let w := wireWidth n q
        BitString.lowBits w a ++ BitString.lowBits w b ++
          hybRow3 family k j lCoins rs wA wB (trace.getD wA false) (trace.getD wB false)
            (trace.getD (n + g) false) (hwPre.getD wA []) (hwPre.getD wB [])
            (hw.getD wA []) (hw.getD wB []) (hw.getD (n + g) []) t g 0 ++
          hybRow3 family k j lCoins rs wA wB (trace.getD wA false) (trace.getD wB false)
            (trace.getD (n + g) false) (hwPre.getD wA []) (hwPre.getD wB [])
            (hw.getD wA []) (hw.getD wB []) (hw.getD (n + g) []) t g 1 ++
          hybRow3 family k j lCoins rs wA wB (trace.getD wA false) (trace.getD wB false)
            (trace.getD (n + g) false) (hwPre.getD wA []) (hwPre.getD wB [])
            (hw.getD wA []) (hw.getD wB []) (hw.getD (n + g) []) t g 2)
      encHybGateBlockIn encBits := by
  have hf : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.fst)
      encHybGateBlockIn
      (encPair
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
          (encPair encBits (encPair encBits (encList encBits))))
        (encPair (encPair (encList encBits) (encList encBits))
          (encList (encPair encNat (encPair encNat encBits))))) :=
    ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ × ℕ) × (List Bool × List Bool × List (List Bool))) ×
        ((List (List Bool) × List (List Bool)) × List (ℕ × ℕ × List Bool))) × ℕ) => x.snd)
      encHybGateBlockIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hn := hf.fst'.fst'.snd'.fst'
  have hq := hf.fst'.fst'.snd'.snd'.fst'
  have hgates := hf.snd'.snd'
  have hentry : ComputableInPolyTime (fun x => x.fst.snd.snd.getD x.snd (0, 0, []))
      encHybGateBlockIn (encPair encNat (encPair encNat encBits)) := by
    polytime
  have ha := hentry.fst'
  have hb := hentry.snd'.fst'
  have hww := wireWidth_polyTime hn hq
  have hloA : ComputableInPolyTime
      (fun x => BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd.fst)
        (x.fst.snd.snd.getD x.snd (0, 0, [])).fst) encHybGateBlockIn encBits := by
    polytime
  have hloB : ComputableInPolyTime
      (fun x => BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd.fst)
        (x.fst.snd.snd.getD x.snd (0, 0, [])).snd.fst) encHybGateBlockIn encBits := by
    polytime
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hloA hloB) (hybGateRow_polyTime hfamily 0))
      (hybGateRow_polyTime hfamily 1))
    (hybGateRow_polyTime hfamily 2)

omit hfamily in
private lemma hybViewOutFlips_polyTime :
    ComputableInPolyTime
      (fun p : ((((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) × List (List Bool)) =>
        let x := p.fst
        let hw := p.snd
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        (List.range x.fst.fst.snd.snd.fst).map fun o =>
          x.fst.snd.fst.getD (x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length -
            x.fst.fst.snd.snd.fst + o) false ^^
            (hw.getD (x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length -
              x.fst.fst.snd.snd.fst + o) []).getD 0 false ^^
            bCoins.getD (x.fst.fst.snd.fst + o) false)
      (encPair encHybRawIn (encList encBits)) encBits := by
  have hx : ComputableInPolyTime
      (fun p : ((((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) × List (List Bool)) => p.fst)
      (encPair encHybRawIn (encList encBits)) encHybRawIn :=
    ComputableInPolyTime.fst _ _
  have hhw : ComputableInPolyTime
      (fun p : ((((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) × List (List Bool)) => p.snd)
      (encPair encHybRawIn (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.snd _ _
  have hcd := hx.fst'.fst'.snd'
  have hn := hcd.fst'
  have hm := hcd.snd'.fst'
  have hgates := hcd.snd'.snd'
  have htr := hx.fst'.snd'.fst'
  have hcoins := hx.snd'.fst'
  have hq : ComputableInPolyTime
      (fun p : ((((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) × List (List Bool)) =>
        p.fst.fst.fst.snd.snd.snd.length)
      (encPair encHybRawIn (encList encBits)) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  polytime

omit hfamily in
private lemma hybViewInputDec_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := (x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)).take
          ((2 * x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length) * (x.fst.fst.fst + 1))
        (((List.range x.fst.fst.snd.fst).map fun i =>
            BitString.listRow (x.fst.fst.fst + 1) i kCoins ++ [bCoins.getD i false]).flatten,
          (List.range x.fst.fst.snd.snd.fst).map fun o =>
            bCoins.getD (x.fst.fst.snd.fst + o) false))
      encHybRawIn (encPair encBits encBits) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.snd)
      encHybRawIn (encPair encBits (encList encBits)) :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'
  have hcd := hf.fst'.snd'
  have hn := hcd.fst'
  have hm := hcd.snd'.fst'
  have hgates := hcd.snd'.snd'
  have hcoins := hs.fst'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.snd.length) encHybRawIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  let getBC := fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
      (List Bool × List (List Bool))) => x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
  let getKC := fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
      (List Bool × List (List Bool))) =>
    (x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)).take
      ((2 * x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length) * (x.fst.fst.fst + 1))
  have hbc : ComputableInPolyTime getBC encHybRawIn encBits := by dsimp only [getBC]; polytime
  have hkc : ComputableInPolyTime getKC encHybRawIn encBits := by dsimp only [getKC]; polytime
  have hinput : ComputableInPolyTime
      (fun x => ((List.range x.fst.fst.snd.fst).map fun i =>
        BitString.listRow (x.fst.fst.fst + 1) i (getKC x) ++ [(getBC x).getD i false]).flatten)
      encHybRawIn encBits := by
    polytime
  have hdec : ComputableInPolyTime
      (fun x => (List.range x.fst.fst.snd.snd.fst).map fun o =>
        (getBC x).getD (x.fst.fst.snd.fst + o) false)
      encHybRawIn encBits := by
    polytime
  exact hinput.prod hdec

omit hfamily in
private lemma hybViewCoins_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        (bCoins, kCoins, lCoins))
      encHybRawIn (encPair encBits (encPair encBits encBits)) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.snd)
      encHybRawIn (encPair encBits (encList encBits)) :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'
  have hcd := hf.fst'.snd'
  have hn := hcd.fst'
  have hm := hcd.snd'.fst'
  have hgates := hcd.snd'.snd'
  have hcoins := hs.fst'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.snd.length) encHybRawIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  have hbc : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst))
      encHybRawIn encBits := by polytime
  have hkc : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        (x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)).take
          ((2 * x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length) * (x.fst.fst.fst + 1)))
      encHybRawIn encBits := by polytime
  have hlc : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        (x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)).drop
          ((2 * x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length) * (x.fst.fst.fst + 1)))
      encHybRawIn encBits := by polytime
  exact hbc.prod (hkc.prod hlc)

omit hfamily in
private lemma hybViewInit_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins)
      encHybRawIn (encList encBits) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hk := hf.fst'.fst'
  have hcd := hf.fst'.snd'
  have hn := hcd.fst'
  have hgates := hcd.snd'.snd'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.snd.length) encHybRawIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  have hbc := hybViewCoins_polyTime.fst'
  have hkc := hybViewCoins_polyTime.snd'.fst'
  dsimp only [hybInitWires]
  polytime

omit hfamily in
private lemma hybViewFoldBase_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        ((x.fst.fst.fst, x.fst.fst.snd.fst, q, x.fst.snd.snd), (kCoins, lCoins, x.fst.snd.fst)))
      encHybRawIn
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encBits (encPair encBits encBits))) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hk := hf.fst'.fst'
  have hcd := hf.fst'.snd'
  have hn := hcd.fst'
  have hgates := hcd.snd'.snd'
  have htr := hf.snd'.fst'
  have hj := hf.snd'.snd'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.snd.length) encHybRawIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  have hkc := hybViewCoins_polyTime.snd'.fst'
  have hlc := hybViewCoins_polyTime.snd'.snd'
  exact (hk.prod (hn.prod (hq.prod hj))).prod (hkc.prod (hlc.prod htr))

omit hfamily in
private lemma hybViewPreArgs_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let init := hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins
        (((((x.fst.fst.fst, x.fst.fst.snd.fst, q, x.fst.snd.snd), (kCoins, lCoins, x.fst.snd.fst)),
          (([], []), false)), x.fst.fst.snd.snd.snd), init))
      encHybRawIn (encPair encWireFoldPar (encList encBits)) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hgates := hf.fst'.snd'.snd'.snd'
  have hconst : ComputableInPolyTime
      (fun _ : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        ((([] : List (List Bool)), ([] : List (List Bool))), false))
      encHybRawIn (encPair (encPair (encList encBits) (encList encBits)) encBool) :=
    ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const [])).prod
      (ComputableInPolyTime.const false)
  exact ((hybViewFoldBase_polyTime.prod hconst).prod hgates).prod hybViewInit_polyTime

private lemma hybViewPre_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let init := hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins
        (List.range q).foldl
          (fun acc g =>
            let entry := x.fst.fst.snd.snd.snd.getD g (0, 0, [])
            hybWireStep family x.fst.fst.fst x.fst.fst.snd.fst q x.fst.snd.snd kCoins lCoins
              x.fst.snd.fst [] [] false entry.fst entry.snd.fst entry.snd.snd acc g)
          init)
      encHybRawIn (encList encBits) := by
  have h := (hybWireFold_polyTime hfamily).comp hybViewPreArgs_polyTime
  refine Eq.mp (congrArg (fun fn => ComputableInPolyTime fn encHybRawIn (encList encBits)) ?_) h
  funext x
  dsimp only [Function.comp_def]

private lemma hybViewHwArgs_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let init := hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins
        let hwPre := (List.range q).foldl
          (fun acc g =>
            let entry := x.fst.fst.snd.snd.snd.getD g (0, 0, [])
            hybWireStep family x.fst.fst.fst x.fst.fst.snd.fst q x.fst.snd.snd kCoins lCoins
              x.fst.snd.fst [] [] false entry.fst entry.snd.fst entry.snd.snd acc g)
          init
        (((((x.fst.fst.fst, x.fst.fst.snd.fst, q, x.fst.snd.snd), (kCoins, lCoins, x.fst.snd.fst)),
          ((hwPre, x.snd.snd), true)), x.fst.fst.snd.snd.snd), init))
      encHybRawIn (encPair encWireFoldPar (encList encBits)) := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.snd)
      encHybRawIn (encPair encBits (encList encBits)) :=
    ComputableInPolyTime.snd _ _
  have hgates := hf.fst'.snd'.snd'.snd'
  have hrs := hs.snd'
  have hmid : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let init := hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins
        let hwPre := (List.range q).foldl
          (fun acc g =>
            let entry := x.fst.fst.snd.snd.snd.getD g (0, 0, [])
            hybWireStep family x.fst.fst.fst x.fst.fst.snd.fst q x.fst.snd.snd kCoins lCoins
              x.fst.snd.fst [] [] false entry.fst entry.snd.fst entry.snd.snd acc g)
          init
        ((hwPre, x.snd.snd), true))
      encHybRawIn (encPair (encPair (encList encBits) (encList encBits)) encBool) :=
    ((hybViewPre_polyTime hfamily).prod hrs).prod (ComputableInPolyTime.const true)
  exact ((hybViewFoldBase_polyTime.prod hmid).prod hgates).prod hybViewInit_polyTime

private lemma hybViewHw_polyTime :
    ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        let q := x.fst.fst.snd.snd.snd.length
        let bCoins := x.snd.fst.take (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let rest := x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)
        let kCoins := rest.take ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let lCoins := rest.drop ((2 * x.fst.fst.snd.fst + q) * (x.fst.fst.fst + 1))
        let init := hybInitWires x.fst.fst.fst x.fst.fst.snd.fst q bCoins kCoins
        let hwPre := (List.range q).foldl
          (fun acc g =>
            let entry := x.fst.fst.snd.snd.snd.getD g (0, 0, [])
            hybWireStep family x.fst.fst.fst x.fst.fst.snd.fst q x.fst.snd.snd kCoins lCoins
              x.fst.snd.fst [] [] false entry.fst entry.snd.fst entry.snd.snd acc g)
          init
        (List.range q).foldl
          (fun acc g =>
            let entry := x.fst.fst.snd.snd.snd.getD g (0, 0, [])
            hybWireStep family x.fst.fst.fst x.fst.fst.snd.fst q x.fst.snd.snd kCoins lCoins
              x.fst.snd.fst hwPre x.snd.snd true entry.fst entry.snd.fst entry.snd.snd acc g)
          init)
      encHybRawIn (encList encBits) := by
  have h := (hybWireFold_polyTime hfamily).comp (hybViewHwArgs_polyTime hfamily)
  refine Eq.mp (congrArg (fun fn => ComputableInPolyTime fn encHybRawIn (encList encBits)) ?_) h
  funext x
  dsimp only [Function.comp_def]

private lemma hybViewWordRaw_polyTime :
    ComputableInPolyTime
      (fun x => hybViewWordRaw family x.fst.fst.fst x.fst.fst.snd.fst x.fst.fst.snd.snd.fst
        x.fst.fst.snd.snd.snd x.fst.snd.fst x.fst.snd.snd x.snd.fst x.snd.snd)
      encHybRawIn encPrvView := by
  have hf : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.fst)
      encHybRawIn (encPair (encPair encUnary encCircuitData) (encPair encBits encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
        (List Bool × List (List Bool))) => x.snd)
      encHybRawIn (encPair encBits (encList encBits)) :=
    ComputableInPolyTime.snd _ _
  have hk := hf.fst'.fst'
  have hcd := hf.fst'.snd'
  have hn := hcd.fst'
  have hm := hcd.snd'.fst'
  have hgates := hcd.snd'.snd'
  have htr := hf.snd'.fst'
  have hj := hf.snd'.snd'
  have hcoins := hs.fst'
  have hrs := hs.snd'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.snd.snd.snd.length) encHybRawIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp hgates
  have hlc : ComputableInPolyTime
      (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
          (List Bool × List (List Bool))) =>
        (x.snd.fst.drop (x.fst.fst.snd.fst + x.fst.fst.snd.snd.fst)).drop
          ((2 * x.fst.fst.snd.fst + x.fst.fst.snd.snd.snd.length) * (x.fst.fst.fst + 1)))
      encHybRawIn encBits := by
    polytime
  have hpre := hybViewPre_polyTime hfamily
  have hhw := hybViewHw_polyTime hfamily
  have hblkPar := ((hk.prod (hn.prod (hq.prod hj))).prod (hlc.prod (htr.prod hrs))).prod
    ((hpre.prod hhw).prod hgates)
  have hblks := ComputableInPolyTime.mapWith (hybGateBlock_polyTime hfamily) hblkPar
    (ComputableInPolyTime.range.comp hq)
  have hbody := ComputableInPolyTime.bitsFlatten hblks
  have houtFlips := hybViewOutFlips_polyTime.comp (ComputableInPolyTime.id'.prod hhw)
  have hhdr : ComputableInPolyTime
      (fun x => (x.fst.fst.fst, x.fst.fst.snd.fst, x.fst.fst.snd.snd.fst,
        x.fst.fst.snd.snd.snd.length)) encHybRawIn encHeader :=
    hk.prod (hn.prod (hm.prod hq))
  have henc : ComputableInPolyTime (fun y : (ℕ × ℕ × ℕ × ℕ) × List Bool => encFn y) encFn
      encBits := .of_eq fun _ => rfl
  have hfn := henc.comp (hhdr.prod (ComputableInPolyTime.bitsAppend hbody houtFlips))
  have hid := hybViewInputDec_polyTime
  exact encPrvView_mk_polyTime hfn hid.fst' hid.snd'

/-- **The word-level GRR3 hybrid reduction is uniform strict oracle PPT.** -/
theorem isOraclePPT_prvSimReduction {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption encPrvView)
      encBool encσ B)
    {P : ℕ → ℕ} (hP : ComputableInPolyTime P encUnary encUnary) :
    Probability.IsOraclePPT encBool (prvSimReduction family B P) := by
  have hn : ComputableInPolyTime (fun f : ValidCircuit => f.val.n) encValidCircuit encUnary :=
    circuitData_polyTime.fst'
  have hm : ComputableInPolyTime (fun f : ValidCircuit => f.val.m) encValidCircuit encUnary :=
    circuitData_polyTime.snd'.fst'
  have hq : ComputableInPolyTime (fun f : ValidCircuit => f.val.q) encValidCircuit encUnary := by
    have hgl := (ComputableInPolyTime.length_list
      (encPair encNat (encPair encNat encBits))).comp circuitData_polyTime.snd'.snd'
    convert hgl using 1
    funext f
    exact (ConventionalCircuit.length_gateList f.val).symm
  have hlen : ComputableInPolyTime
      (fun p : ℕ × ValidCircuit => hybCoinLen p.fst p.snd.val.n p.snd.val.m p.snd.val.q)
      (encPair encUnary encValidCircuit) encUnary := by
    have hk : ComputableInPolyTime (fun p : ℕ × ValidCircuit => p.fst)
        (encPair encUnary encValidCircuit) encUnary := ComputableInPolyTime.fst _ _
    have hfn : ComputableInPolyTime (fun p : ℕ × ValidCircuit => p.snd)
        (encPair encUnary encValidCircuit) encValidCircuit := ComputableInPolyTime.snd _ _
    have hn' := hn.comp hfn
    have hm' := hm.comp hfn
    have hq' := hq.comp hfn
    have hnm := ComputableInPolyTime.unary_add' hn' hm'
    have h2nq := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn') hq'
    have hk1 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
    have h38 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hq')
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hq')
    have hk2 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hnm (ComputableInPolyTime.unary_mul' h2nq hk1))
      (ComputableInPolyTime.unary_mul' h38 hk2)
  let encS1 := encPair (encPrvChosen encValidCircuit encσ) encBits
  let encS2 := encPair encS1 encUnary
  let encS3 := encPair encS2 (encList encBits)
  have hj_ppt : Probability.IsOraclePPTOn (Operation := Unit) encS1 encUnary
      (fun p => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (P p.fst.fst.fst))) := by
    have hf1 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool => p.fst)
        encS1 (encPrvChosen encValidCircuit encσ) :=
      ComputableInPolyTime.fst _ _
    have hk1 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool => p.fst.fst.fst)
        encS1 encUnary :=
      hf1.fst'.fst'
    exact (Probability.isPPTOn_sampleDyadicIndex (hP.comp hk1)).isOraclePPTOn (Operation := Unit)
  have hiter_ppt : Probability.IsOraclePPTOn encS2 (encList encBits)
      (fun p => OracleComp.iterate (8 * p.fst.fst.snd.fst.fn.val.q)
        (fun acc => replyStepWord (p.fst.fst.fst.fst + 2)
          (BitString.lowBits p.fst.fst.fst.fst acc.length) acc) []) := by
    have hf2 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ => p.fst)
        encS2 encS1 := ComputableInPolyTime.fst _ _
    have hk2 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ =>
          p.fst.fst.fst.fst) encS2 encUnary := hf2.fst'.fst'.fst'
    have hfn2 := encQuery_fn_polyTime ValidCircuit encValidCircuit hf2.fst'.snd'.fst'
    have hcount := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) (hq.comp hfn2)
    have hrl := ComputableInPolyTime.unary_add' hk2 (ComputableInPolyTime.const 2)
    have hreq : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
            List (List Bool) =>
          BitString.lowBits z.fst.fst.fst.fst.fst z.snd.length)
        (encPair encS2 (encList encBits)) encBits := by
      have hkf : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
              List (List Bool) => z.fst.fst.fst.fst.fst)
          (encPair encS2 (encList encBits)) encUnary :=
        hk2.comp (ComputableInPolyTime.fst encS2 (encList encBits))
      have hl : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
              List (List Bool) => z.snd.length)
          (encPair encS2 (encList encBits)) encUnary :=
        (ComputableInPolyTime.length_list encBits).comp
          (ComputableInPolyTime.snd encS2 (encList encBits))
      polytime
    exact isOraclePPTOn_iterate_replyStepWord hcount hrl hreq
  have hguess_ppt : Probability.IsOraclePPTOn (Operation := Unit) encS3 encBool
      (fun p => ProbOracleComp.sample
        ((B p.fst.fst.fst.fst.fst).guess p.fst.fst.fst.snd.snd
          (some (hybViewWord family p.fst.fst.fst.fst.fst p.fst.fst.fst.snd.fst.fn.val
            p.fst.fst.fst.snd.fst.input p.fst.snd p.fst.fst.snd p.snd)))) := by
    have hf3 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
            List (List Bool) => p.fst) encS3 encS2 := ComputableInPolyTime.fst _ _
    have hrs3 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
            List (List Bool) => p.snd) encS3 (encList encBits) := ComputableInPolyTime.snd _ _
    have hj3 := hf3.snd'
    have hcoins3 := hf3.fst'.snd'
    have hk3 := hf3.fst'.fst'.fst'.fst'
    have hq3 := hf3.fst'.fst'.snd'.fst'
    have hst3 := hf3.fst'.fst'.snd'.snd'
    have hfn3 := encQuery_fn_polyTime ValidCircuit encValidCircuit hq3
    have hx3 := encQuery_input_polyTime ValidCircuit encValidCircuit hq3
    have hcd3 := circuitData_polyTime.comp hfn3
    have htr3 := wires_polyTime.comp (hfn3.prod hx3)
    have hview3 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
            List (List Bool) =>
          hybViewWord family p.fst.fst.fst.fst.fst p.fst.fst.fst.snd.fst.fn.val
            p.fst.fst.fst.snd.fst.input p.fst.snd p.fst.fst.snd p.snd)
        encS3 encPrvView := by
      have heq :
          (fun p : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
              List (List Bool) =>
            hybViewWord family p.fst.fst.fst.fst.fst p.fst.fst.fst.snd.fst.fn.val
              p.fst.fst.fst.snd.fst.input p.fst.snd p.fst.fst.snd p.snd) =
          (fun x : (((ℕ × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) × (List Bool × ℕ)) ×
              (List Bool × List (List Bool))) =>
            hybViewWordRaw family x.fst.fst.fst x.fst.fst.snd.fst x.fst.fst.snd.snd.fst
              x.fst.fst.snd.snd.snd x.fst.snd.fst x.fst.snd.snd x.snd.fst x.snd.snd) ∘
            (fun p : ((((ℕ × List Bool) × Query ValidCircuit × σ) × List Bool) × ℕ) ×
                List (List Bool) =>
              (((p.fst.fst.fst.fst.fst,
                (p.fst.fst.fst.snd.fst.fn.val.n, p.fst.fst.fst.snd.fst.fn.val.m,
                  p.fst.fst.fst.snd.fst.fn.val.gateList)),
                (p.fst.fst.fst.snd.fst.fn.val.wires p.fst.fst.fst.snd.fst.input
                  p.fst.fst.fst.snd.fst.fn.val.q, p.fst.snd)),
                (p.fst.fst.snd, p.snd))) := by
        funext p
        unfold hybViewWord
        rfl
      rw [heq]
      exact (hybViewWordRaw_polyTime hfamily).comp
        (((hk3.prod hcd3).prod (htr3.prod hj3)).prod (hcoins3.prod hrs3))
    have hopt3 := (ComputableInPolyTime.optionSome encPrvView).comp hview3
    exact (hB.guess.preprocess (hk3.prod (hst3.prod hopt3))).isOraclePPTOn (Operation := Unit)
  have hcont : Probability.IsOraclePPTOn (Operation := Unit) encS1 encBool
      (fun p => do
        let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (P p.fst.fst.fst))
        let rs ← OracleComp.iterate (8 * p.fst.snd.fst.fn.val.q)
          (fun acc => replyStepWord (p.fst.fst.fst + 2)
            (BitString.lowBits p.fst.fst.fst acc.length) acc) []
        let view := hybViewWord family p.fst.fst.fst p.fst.snd.fst.fn.val
          p.fst.snd.fst.input j p.snd rs
        ProbOracleComp.sample ((B p.fst.fst.fst).guess p.fst.snd.snd (some view))) :=
    hj_ppt.bind_with (hiter_ppt.bind_with hguess_ppt)
  exact isOraclePPT_prvSimReduction_of_bounded hB 8 hn hq hlen
    (fun k query state coins => do
      let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (P k))
      let rs ← OracleComp.iterate (8 * query.fn.val.q)
        (fun acc => replyStepWord (k + 2) (BitString.lowBits k acc.length) acc) []
      let view := hybViewWord family k query.fn.val query.input j coins rs
      ProbOracleComp.sample ((B k).guess state (some view)))
    hcont

end Efficiency

end Cslib.Crypto.Garbling.GRR3
