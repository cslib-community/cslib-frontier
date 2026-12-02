/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Scheme
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Word-level privacy and obliviousness simulators for GRR3

This module implements the word-level simulator `simWord family k` (for `prv.sim`) and the
obliviousness simulator `simObvWord family k` (for `obv.sim`) of Naor–Pinkas–Sumner (1999) garbled
row reduction (`GRR3.scheme family`) under topology side information `phiTopo`.

Given security parameter `k`, output word `y`, and topology `t = (n, m, q, A, B)`, `simWord`
samples `m` decoding bits followed by `n + q` candidate wire labels and `3 * q` filler labels (each
`k + 2` bits). Whenever both active input colours of a gate are `false`, the gate's active label is
determined by the XOR of the two `00`-row PRF masks (matching the dropped all-zero row of GRR3);
otherwise it is taken from the fresh wire-label coin. Each of the `3` stored non-zero rows holds
the masked active output label if its colour pair matches the active input colours, and its fresh
filler label otherwise. Output flips `d` mask `y` against the output wires' active colours using
the `m` uniform decoding bits.

Because `d` is masked by `m` independent uniform bits, stripping `decInfo` from `simWord` yields a
distribution independent of `y` (`simWord_strip_decInfo_eq`), so `simObvWord` simply runs `simWord`
on `List.replicate t.val.m false` and drops `decInfo`.

## Main definitions

* `Cslib.Crypto.Garbling.GRR3.encObvView`: polynomial-time encoding of `ObvView`.
* `Cslib.Crypto.Garbling.GRR3.simCoinLen`: coin length `m + (n + q + q * 3) * (k + 2)`.
* `Cslib.Crypto.Garbling.GRR3.simViewWord`, `Cslib.Crypto.Garbling.GRR3.simWord`: deterministic
  core and probabilistic word-level `prv.sim` simulator.
* `Cslib.Crypto.Garbling.GRR3.simObvWord`: probabilistic word-level `obv.sim` simulator.

## Main results

* `Cslib.Crypto.Garbling.GRR3.eval_simWord`: `simWord` samples the word encoding `viewWord3` of
  the typed simulator `simulate3`.
* `Cslib.Crypto.Garbling.GRR3.simWord_strip_decInfo_eq`: dropping `decInfo` from `simWord` gives
  `simObvWord` for every `y` of length `m`.
* `Cslib.Crypto.Garbling.GRR3.isPPTOn_simWord`, `Cslib.Crypto.Garbling.GRR3.isPPTOn_simObvWord`:
  both simulators are uniform strict PPT whenever `family` is computable in polynomial time.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.GRR3

open Cslib.Circuits Cslib.Crypto.Garbling.PointPermute Probability ConventionalCircuit
open Turing.MultiTapeTM

/-- The encoding of an obliviousness view `(F, X)`: `F` and `X`, each framed as raw bits. -/
enc_structure encObvView : ObvView where
  fn : encBits, input : encBits

/-! ### Simulator coins and coin-to-typed equivalence -/

/-- The coin count of the GRR3 simulator at parameter `k` for `n` inputs, `m` outputs, and `q`
gates: `m` decoding bits followed by `n + q` wire labels and `3 * q` non-zero-row filler labels. -/
@[expose] def simCoinLen (k n m q : ℕ) : ℕ := m + (n + q + q * 3) * (k + 2)

/-- Filler labels for the `3 * s` non-zero rows read from the label portion of simulator coins. -/
@[expose] def simFillerRows3 {n m s : ℕ} (k : ℕ) (τ : Circuit.Topology n m s) (lCoins : List Bool)
    (r : NonZeroRow τ) : BitString (k + 1) × Bool :=
  labelOfWord k (simLabel k lCoins (n + s + 3 * r.gate.val + (rowIndex r.colours - 1)))

private lemma rowIndex_pos_of_nonZero {r : ℕ} (hr : r = 2) {colours : Fin r → Bool}
    (hnz : colours ≠ fun _ => false) : 0 < rowIndex colours := by
  by_contra h
  have hz : rowIndex colours = 0 := by omega
  apply hnz
  funext a
  rw [← testBit_rowIndex_of_eq_two hr colours, hz]
  exact Nat.zero_testBit _

private def simIndex3 {n m s : ℕ} (τ : Circuit.Topology n m s) (hτ : ∀ g, τ.arity g = 2) :
    Wire n s ⊕ NonZeroRow τ → Fin (n + s + s * 3)
  | .inl w => ⟨w.toNat, by have := w.toNat_lt; omega⟩
  | .inr r => ⟨n + s + 3 * r.gate.val + (rowIndex r.colours - 1), by
      have hpos := rowIndex_pos_of_nonZero (hτ r.gate) r.nonZero
      have hlt := rowIndex_lt_four (hτ r.gate) r.colours
      have hg := r.gate.isLt
      omega⟩

private theorem simIndex3_bijective {n m s : ℕ} (τ : Circuit.Topology n m s)
    (hτ : ∀ g, τ.arity g = 2) : Function.Bijective (simIndex3 τ hτ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (w | r) (w' | r') h <;> simp only [simIndex3, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Wire.toNat_injective h)
    · have := w.toNat_lt; omega
    · have := w'.toNat_lt; omega
    · rcases r with ⟨g, ρ, hnz⟩
      rcases r' with ⟨g', ρ', hnz'⟩
      dsimp only at h
      have hp := rowIndex_pos_of_nonZero (hτ g) hnz
      have hp' := rowIndex_pos_of_nonZero (hτ g') hnz'
      have hi := rowIndex_lt_four (hτ g) ρ
      have hi' := rowIndex_lt_four (hτ g') ρ'
      obtain rfl : g = g' := Fin.ext (by omega)
      obtain rfl := rowIndex_injective_of_eq_two (hτ g) (show rowIndex ρ = rowIndex ρ' by omega)
      rfl
  · rw [Fintype.card_sum, Fintype.card_congr (Wire.equivFin n s), card_nonZeroRow τ hτ]
    simp only [Fintype.card_fin]
    omega

private theorem uniformList_map_simCoins3 {n m s : ℕ} (k : ℕ) (τ : Circuit.Topology n m s)
    (hτ : ∀ g, τ.arity g = 2) :
    (BitString.uniformList ((n + s + s * 3) * (k + 2))).map
        (fun lCoins => ((simWireLabels k lCoins : Wire n s → _), simFillerRows3 k τ lCoins)) =
      PMF.uniformOfFintype
        ((Wire n s → BitString (k + 1) × Bool) × (NonZeroRow τ → BitString (k + 1) × Bool)) := by
  let e := Equiv.ofBijective _ (simIndex3_bijective τ hτ)
  let E : (Wire n s ⊕ NonZeroRow τ → BitString (k + 2)) ≃
      (Wire n s → BitString (k + 1) × Bool) × (NonZeroRow τ → BitString (k + 1) × Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k))
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k)))
  have h : (fun lCoins => ((simWireLabels k lCoins : Wire n s → _), simFillerRows3 k τ lCoins)) =
      (E : _ → _) ∘
        fun lCoins i => BitString.ofList (k + 2) (BitString.listRow (k + 2) (e i) lCoins) := by
    funext lCoins
    rfl
  rw [h, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv e (k + 2)]
  exact PMF.uniformOfFintype_map_equiv E

/-! ### Word-level simulator definitions -/

variable (family : List Bool → List Bool → List Bool)

/-- One non-zero row (`j ∈ {0, 1, 2}`, corresponding to row index `j + 1`) produced by the
word-level GRR3 simulator for gate `g`. -/
@[expose] def simRow3 (k n q : ℕ) (lCoins ka kb lg : List Bool) (idx g j : ℕ) : List Bool :=
  if j + 1 = idx then
    List.zipWith xor lg
      (List.zipWith xor (labelWord family k ka (tweak k g (j + 1) 0))
        (labelWord family k kb (tweak k g (j + 1) 1)))
  else simLabel k lCoins (n + q + 3 * g + j)

private lemma length_simRow3 (k n q : ℕ) (lCoins ka kb lg : List Bool) (hlg : lg.length = k + 2)
    (idx g j : ℕ) : (simRow3 family k n q lCoins ka kb lg idx g j).length = k + 2 := by
  dsimp only [simRow3]
  split_ifs
  · rw [List.length_zipWith, hlg, List.length_zipWith, length_labelWord, length_labelWord]
    omega
  · exact length_simLabel k lCoins _

/-- Single gate step of the word-level GRR3 simulator, extending the active wire-label list by the
gate's active label and appending its 3-row gate block to the body. -/
@[expose] def simGateStep (k n q : ℕ) (lCoins : List Bool) (a b : ℕ)
    (acc : List (List Bool) × List Bool) (g : ℕ) : List (List Bool) × List Bool :=
  let active := acc.fst
  let body := acc.snd
  let la := active.getD (min (active.length + 1) a - 1) []
  let lb := active.getD (min (active.length + 1) b - 1) []
  let ka := la.take (k + 1)
  let kb := lb.take (k + 1)
  let idx := (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0)
  let lg :=
    if idx = 0 then
      List.zipWith xor (labelWord family k ka (tweak k g 0 0))
        (labelWord family k kb (tweak k g 0 1))
    else simLabel k lCoins (n + g)
  let blk := BitString.lowBits (wireWidth n q) a ++ BitString.lowBits (wireWidth n q) b ++
    simRow3 family k n q lCoins ka kb lg idx g 0 ++
    simRow3 family k n q lCoins ka kb lg idx g 1 ++
    simRow3 family k n q lCoins ka kb lg idx g 2
  (active ++ [lg], body ++ blk)

private lemma length_simGateStep_enc_le (k n q : ℕ) (lCoins : List Bool) (a b : ℕ)
    (acc : List (List Bool) × List Bool) (g : ℕ) :
    (encPair (encList encBits) encBits (simGateStep family k n q lCoins a b acc g)).length ≤
      (encPair (encList encBits) encBits acc).length +
        (2 * (2 * (k + 2) + 1) + (2 * wireWidth n q + 3 * (k + 2))) := by
  dsimp only [simGateStep]
  set la := acc.fst.getD (min (acc.fst.length + 1) a - 1) []
  set lb := acc.fst.getD (min (acc.fst.length + 1) b - 1) []
  set ka := la.take (k + 1)
  set kb := lb.take (k + 1)
  set idx := (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0)
  set lg :=
    if idx = 0 then
      List.zipWith xor (labelWord family k ka (tweak k g 0 0))
        (labelWord family k kb (tweak k g 0 1))
    else simLabel k lCoins (n + g)
  have hlg : lg.length = k + 2 := by
    dsimp only [lg]
    split_ifs
    · rw [List.length_zipWith, length_labelWord, length_labelWord]
      omega
    · exact length_simLabel k lCoins _
  have h0 := length_simRow3 family k n q lCoins ka kb lg hlg idx g 0
  have h1 := length_simRow3 family k n q lCoins ka kb lg hlg idx g 1
  have h2 := length_simRow3 family k n q lCoins ka kb lg hlg idx g 2
  simp only [length_encPair, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encBits_apply, List.length_append,
    BitString.length_lowBits, hlg, h0, h1, h2]
  omega

/-- Deterministic core of the word-level GRR3 simulator operating directly on raw topology data
`(n, m, gates)`. -/
@[expose] def simViewWordRaw (k n m : ℕ) (gates : List (ℕ × ℕ)) (y coins : List Bool) : PrvView :=
  let q := gates.length
  let dCoins := coins.take m
  let lCoins := coins.drop m
  let initActive := (List.range n).map fun i => simLabel k lCoins i
  let res := (List.range q).foldl
    (fun acc g =>
      let ab := gates.getD g (0, 0)
      simGateStep family k n q lCoins ab.fst ab.snd acc g)
    (initActive, [])
  let outFlips := (List.range m).map fun o =>
    y.getD o false ^^ (res.fst.getD (n + q - m + o) []).getD (k + 1) false ^^ dCoins.getD o false
  { fn := encFn ((k, n, m, q), res.snd ++ outFlips)
    input := initActive.flatten
    decInfo := (List.range m).map fun o => dCoins.getD o false }

/-- Deterministic core of the word-level GRR3 simulator on output `y`, topology `t`, and coins
`coins`. -/
@[expose] def simViewWord (k : ℕ) (y : List Bool) (t : Topo) (coins : List Bool) : PrvView :=
  simViewWordRaw family k t.n t.m t.gateList y coins

/-- The word-level `prv.sim` simulator for `GRR3.scheme family` under topology side information
`phiTopo`. -/
@[expose] noncomputable def simWord (k : ℕ) : PrvSimulator ValidTopo :=
  fun y t => simViewWord family k y t.val <$>
    BitString.sampleList (simCoinLen k t.val.n t.val.m t.val.q)

/-- The word-level `obv.sim` simulator for `GRR3.scheme family`: runs `simWord` on the all-false
output word of length `t.val.m` and drops `decInfo`. -/
@[expose] noncomputable def simObvWord (k : ℕ) : ObvSimulator ValidTopo :=
  fun t => (fun v => ({ fn := v.fn, input := v.input } : ObvView)) <$>
    simWord family k (List.replicate t.val.m false) t

/-! ### Correctness of `simWord` against typed `simulate3` -/

private lemma wireA_lt' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.val.A (g.cast (size_toCircuit f)) - 1 < f.val.n + (toCircuit f).size := by
  have hAB := f.property.A_lt_B (g.cast (size_toCircuit f))
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [topo] at hAB hBg
  have hBg' : f.val.B (g.cast (size_toCircuit f)) < f.val.n + 1 + g.val := hBg
  have hgs : g.val < (toCircuit f).size := g.isLt
  omega

private lemma wireB_lt' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.val.B (g.cast (size_toCircuit f)) - 1 < f.val.n + (toCircuit f).size := by
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [topo] at hBg
  have hBg' : f.val.B (g.cast (size_toCircuit f)) < f.val.n + 1 + g.val := hBg
  have hgs : g.val < (toCircuit f).size := g.isLt
  omega

private lemma sum_arity_toCircuit' {α : Type*} [AddCommMonoid α] (f : ValidCircuit)
    (g : Fin (toCircuit f).size) (h : Fin ((toCircuit f).topology.arity g) → α) :
    ∑ a, h a =
      h ⟨0, by rw [arity_topology_toCircuit f g]; omega⟩ +
      h ⟨1, by rw [arity_topology_toCircuit f g]; omega⟩ := by
  have har := arity_topology_toCircuit f g
  rw [← Fin.sum_congr' _ har.symm, Fin.sum_univ_two]
  rfl

private lemma wires_toCircuit_zero'' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨0, by rw [arity_topology_toCircuit f g]; omega⟩ =
      Wire.ofNat (f.val.A (g.cast (size_toCircuit f)) - 1) (wireA_lt' f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma wires_toCircuit_one'' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨1, by rw [arity_topology_toCircuit f g]; omega⟩ =
      Wire.ofNat (f.val.B (g.cast (size_toCircuit f)) - 1) (wireB_lt' f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma take_labelBits' {k : ℕ} (label : BitString (k + 1) × Bool) :
    (labelBits label).take (k + 1) = List.ofFn label.fst := by
  rw [labelBits_apply, List.take_left' (by simp)]

private lemma foldl_simGateStep_eq (k : ℕ) (f : ValidCircuit) (lCoins : List Bool)
    (c : ℕ) (hc : c ≤ (toCircuit f).size) :
    let F := PRF.label (PRF.atLevel family (k + 1))
    let tw := slotTweak (toCircuit f).topology k
    let actRand : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool :=
      simWireLabels k lCoins
    let active := simActive (toCircuit f).topology F tw actRand
    let filler := simFillerRows3 k (toCircuit f).topology lCoins
    let initActive := (List.range f.val.n).map fun i => simLabel k lCoins i
    let res := (List.range c).foldl
      (fun acc g =>
        let ab := f.val.topo.gateList.getD g (0, 0)
        simGateStep family k f.val.n f.val.q lCoins ab.fst ab.snd acc g)
      (initActive, [])
    res.fst = (List.ofFn fun v : Fin (f.val.n + c) =>
        labelBits (active (Wire.ofNat v.val (by omega)))) ∧
      res.snd = (List.ofFn fun g' : Fin c =>
        let g : Fin (toCircuit f).size := ⟨g'.val, by omega⟩
        let gf := g.cast (size_toCircuit f)
        BitString.lowBits (wireWidth f.val.n (toCircuit f).size) (f.val.A gf) ++
          BitString.lowBits (wireWidth f.val.n (toCircuit f).size) (f.val.B gf) ++
          (List.ofFn fun i' : Fin 3 =>
            let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
            labelBits (if r.colours =
                fun a => (active ((toCircuit f).topology.wires r.gate a)).snd then
              active (.gate r.gate) + ∑ a, F (active ((toCircuit f).topology.wires r.gate a)).fst
                (tw ⟨r.toRow, a⟩)
            else filler r)).flatten).flatten := by
  induction c with
  | zero =>
    refine ⟨?_, by simp⟩
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.range_zero, List.foldl_nil, List.length_map, List.length_range] at h₁
    have hin : (Wire.ofNat i (by omega) : Wire f.val.n (toCircuit f).size) = .input ⟨i, h₁⟩ :=
      Wire.toNat_injective (by simp)
    simp only [List.range_zero, List.foldl_nil, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, hin, simActive_input, simWireLabels, Wire.toNat_input,
      labelBits_labelOfWord (length_simLabel k lCoins i)]
  | succ c ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hc_q : c < f.val.q := by rw [← size_toCircuit f]; omega
    let g : Fin (toCircuit f).size := ⟨c, hc⟩
    let gf : Fin f.val.q := g.cast (size_toCircuit f)
    have hgate : f.val.topo.gateList.getD c (0, 0) = (f.val.A gf, f.val.B gf) := by
      simp [Topo.gateList, topo, List.getD_eq_getElem?_getD, hc_q, gf, g]
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hgate]
    set initActive := (List.range f.val.n).map fun i => simLabel k lCoins i
    set res := (List.range c).foldl
      (fun acc g₀ =>
        let ab := f.val.topo.gateList.getD g₀ (0, 0)
        simGateStep family k f.val.n f.val.q lCoins ab.fst ab.snd acc g₀)
      (initActive, [])
    let F := PRF.label (PRF.atLevel family (k + 1))
    let tw := slotTweak (toCircuit f).topology k
    let actRand : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool :=
      simWireLabels k lCoins
    let active := simActive (toCircuit f).topology F tw actRand
    let filler := simFillerRows3 k (toCircuit f).topology lCoins
    have hA1 := f.property.one_le_A gf
    have hAB := f.property.A_lt_B gf
    have hBg := f.property.B_lt_gate gf
    simp only [topo] at hA1 hAB hBg
    have hBg' : f.val.B gf < f.val.n + 1 + c := hBg
    have hlen1 : res.fst.length = f.val.n + c := by rw [ih1, List.length_ofFn]
    have hminA : min (res.fst.length + 1) (f.val.A gf) - 1 = f.val.A gf - 1 := by
      rw [hlen1]; omega
    have hminB : min (res.fst.length + 1) (f.val.B gf) - 1 = f.val.B gf - 1 := by
      rw [hlen1]; omega
    have hA_lt_nc : f.val.A gf - 1 < f.val.n + c := by omega
    have hB_lt_nc : f.val.B gf - 1 < f.val.n + c := by omega
    have hgetA : res.fst.getD (min (res.fst.length + 1) (f.val.A gf) - 1) [] =
        labelBits (active (Wire.ofNat (f.val.A gf - 1) (wireA_lt' f g))) := by
      rw [hminA, ih1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hA_lt_nc]
      rfl
    have hgetB : res.fst.getD (min (res.fst.length + 1) (f.val.B gf) - 1) [] =
        labelBits (active (Wire.ofNat (f.val.B gf - 1) (wireB_lt' f g))) := by
      rw [hminB, ih1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hB_lt_nc]
      rfl
    have har := arity_topology_toCircuit f g
    let wA := Wire.ofNat (f.val.A gf - 1) (wireA_lt' f g)
    let wB := Wire.ofNat (f.val.B gf - 1) (wireB_lt' f g)
    let cA := (active wA).snd
    let cB := (active wB).snd
    let idx := (if cA then 2 else 0) + (if cB then 1 else 0)
    have hidx_zero : idx = 0 ↔
        (fun a => (active ((toCircuit f).topology.wires g a)).snd) = fun _ => false := by
      constructor
      · intro hz
        have hpair : cA = false ∧ cB = false := by
          dsimp only [idx] at hz
          cases hcA : cA <;> cases hcB : cB <;> simp [hcA, hcB] at hz ⊢
        funext a
        have ha : a.val = 0 ∨ a.val = 1 := by
          have hlt : a.val < 2 := a.isLt.trans_eq har
          omega
        rcases ha with h0 | h1
        · have ha0 : a = ⟨0, by rw [har]; omega⟩ := Fin.ext h0
          rw [ha0, wires_toCircuit_zero'' f g]; exact hpair.left
        · have ha1 : a = ⟨1, by rw [har]; omega⟩ := Fin.ext h1
          rw [ha1, wires_toCircuit_one'' f g]; exact hpair.right
      · intro hfun
        have h0 := congrFun hfun ⟨0, by rw [har]; omega⟩
        have h1 := congrFun hfun ⟨1, by rw [har]; omega⟩
        rw [wires_toCircuit_zero'' f g] at h0
        rw [wires_toCircuit_one'' f g] at h1
        change cA = false at h0
        change cB = false at h1
        simp [idx, h0, h1]
    have hlg : (if idx = 0 then
          List.zipWith xor (labelWord family k (List.ofFn (active wA).fst) (tweak k c 0 0))
            (labelWord family k (List.ofFn (active wB).fst) (tweak k c 0 1))
        else simLabel k lCoins (f.val.n + c)) = labelBits (active (.gate g)) := by
      have hgate_act := simActive_gate (toCircuit f) F tw actRand g
      change active (.gate g) = _ at hgate_act
      rw [hgate_act]
      dsimp only
      by_cases hz : idx = 0
      · have hfun := hidx_zero.mp hz
        rw [ite_eq_left hz, ite_eq_left hfun]
        simp only [BitString.neg_eq_self, Prod.mk.eta]
        rw [sum_arity_toCircuit' f g, wires_toCircuit_zero'' f g, wires_toCircuit_one'' f g,
          labelBits_add]
        have hrz : rowIndex (fun _ : Fin ((toCircuit f).topology.arity g) => false) = 0 := by
          rw [rowIndex_of_eq_two har]; rfl
        simp only [F, tw, slotTweak, hrz, ← labelWord_ofFn, ofFn_ofList_tweak]
        rfl
      · have hfun : (fun a => (active ((toCircuit f).topology.wires g a)).snd) ≠ fun _ => false :=
          fun h => hz (hidx_zero.mpr h)
        rw [ite_eq_right hz, ite_eq_right hfun]
        simp only [actRand, simWireLabels, Wire.toNat_gate,
          labelBits_labelOfWord (length_simLabel k lCoins _)]
        rfl
    refine ⟨?_, ?_⟩
    · dsimp only [simGateStep]
      rw [hgetA, hgetB, getD_labelBits, getD_labelBits, take_labelBits', take_labelBits', hlg,
        ih1, List.ofFn_succ' (n := f.val.n + c)]
      have hgw : (Wire.ofNat (f.val.n + c) (by rw [size_toCircuit]; omega) :
          Wire f.val.n (toCircuit f).size) = .gate g := Wire.toNat_injective (by simp [g])
      simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, hgw]
      rfl
    · dsimp only [simGateStep]
      rw [hgetA, hgetB, getD_labelBits, getD_labelBits, take_labelBits', take_labelBits', hlg]
      have hw : wireWidth f.val.n f.val.q = wireWidth f.val.n (toCircuit f).size := by
        rw [size_toCircuit]
      have hq_eq : f.val.q = (toCircuit f).size := (size_toCircuit f).symm
      rw [ih2, List.ofFn_succ' (n := c), List.concat_eq_append, List.flatten_append,
        List.flatten_singleton, hw]
      have hrow_eq : ∀ i' : Fin 3,
          simRow3 family k f.val.n f.val.q lCoins (List.ofFn (active wA).fst)
              (List.ofFn (active wB).fst) (labelBits (active (.gate g))) idx c i'.val =
            let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
            labelBits (if r.colours =
                fun a => (active ((toCircuit f).topology.wires r.gate a)).snd then
              active (.gate r.gate) + ∑ a, F (active ((toCircuit f).topology.wires r.gate a)).fst
                (tw ⟨r.toRow, a⟩)
            else filler r) := by
        intro i'
        let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
        have hrow_to : r.toRow =
            ⟨g, fun a => (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)⟩ := rfl
        have hri : rowIndex (fun a : Fin ((toCircuit f).topology.arity g) =>
            (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)) = i'.val + 1 := by
          rw [rowIndex_of_eq_two har]
          simp only [har]
          fin_cases i' <;> decide
        have hri_r : rowIndex (r := (toCircuit f).topology.arity g) r.colours = i'.val + 1 := hri
        have hidx_eq :
            rowIndex (fun a => (active ((toCircuit f).topology.wires g a)).snd) = idx := by
          rw [rowIndex_of_eq_two har, wires_toCircuit_zero'' f g, wires_toCircuit_one'' f g]
        have hcol_iff : i'.val + 1 = idx ↔
            r.colours = fun a => (active ((toCircuit f).topology.wires r.gate a)).snd := by
          change i'.val + 1 = idx ↔
            (r.colours : Fin ((toCircuit f).topology.arity g) → Bool) =
              fun a => (active ((toCircuit f).topology.wires g a)).snd
          constructor
          · intro h
            exact rowIndex_injective_of_eq_two har (by rw [hri_r, hidx_eq, h])
          · intro h
            rw [← hri_r, h, hidx_eq]
        dsimp only [simRow3]
        by_cases hm : i'.val + 1 = idx
        · have hrc := hcol_iff.mp hm
          rw [ite_eq_left hm, ite_eq_left hrc, labelBits_add]
          congr 1
          have hsum_eq :
              (∑ a, F (active ((toCircuit f).topology.wires r.gate a)).fst (tw ⟨r.toRow, a⟩)) =
                ∑ a : Fin ((toCircuit f).topology.arity g),
                  F (active ((toCircuit f).topology.wires g a)).fst
                    (tw ⟨⟨g, fun a =>
                      (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)⟩, a⟩) := rfl
          rw [hsum_eq, sum_arity_toCircuit' f g, wires_toCircuit_zero'' f g,
            wires_toCircuit_one'' f g, labelBits_add]
          simp only [F, tw, slotTweak, hri, ← labelWord_ofFn, ofFn_ofList_tweak]
          rfl
        · have hrc : r.colours ≠ fun a => (active ((toCircuit f).topology.wires r.gate a)).snd :=
            fun h => hm (hcol_iff.mpr h)
          rw [ite_eq_right hm, ite_eq_right hrc]
          have hri_r' : rowIndex (nonZeroRowOf (toCircuit f).topology g
              (arity_topology_toCircuit f g) i').colours = i'.val + 1 := hri
          simp only [filler, simFillerRows3, labelBits_labelOfWord (length_simLabel k lCoins _),
            hq_eq]
          rw [hri_r', Nat.add_sub_cancel]
          rfl
      have hthree :
          simRow3 family k f.val.n f.val.q lCoins (List.ofFn (active wA).fst)
              (List.ofFn (active wB).fst) (labelBits (active (.gate g))) idx c 0 ++
            simRow3 family k f.val.n f.val.q lCoins (List.ofFn (active wA).fst)
              (List.ofFn (active wB).fst) (labelBits (active (.gate g))) idx c 1 ++
            simRow3 family k f.val.n f.val.q lCoins (List.ofFn (active wA).fst)
              (List.ofFn (active wB).fst) (labelBits (active (.gate g))) idx c 2 =
          (List.ofFn fun i' : Fin 3 =>
            let r := nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i'
            labelBits (if r.colours =
                fun a => (active ((toCircuit f).topology.wires r.gate a)).snd then
              active (.gate r.gate) + ∑ a, F (active ((toCircuit f).topology.wires r.gate a)).fst
                (tw ⟨r.toRow, a⟩)
            else filler r)).flatten := by
        conv_rhs =>
          simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
            List.append_nil, ← List.append_assoc]
        exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (hrow_eq 0) (hrow_eq 1)) (hrow_eq 2)
      simp only [List.append_assoc] at hthree ⊢
      rw [hthree]
      rfl

private theorem simViewWord_eq (k : ℕ) (f : ValidCircuit) {y dCoins : List Bool}
    (hd : dCoins.length = f.val.m) (lCoins : List Bool) :
    simViewWord family k y f.val.topo (dCoins ++ lCoins) =
      viewWord3 k f (simView3With (toCircuit f).topology
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
        (BitString.ofList f.val.m y) (simWireLabels k lCoins)
        (simFillerRows3 k (toCircuit f).topology lCoins) (BitString.ofList f.val.m dCoins)) := by
  have htake : (dCoins ++ lCoins).take f.val.m = dCoins := by
    rw [← hd, List.take_left]
  have hdrop : (dCoins ++ lCoins).drop f.val.m = lCoins := by
    rw [← hd, List.drop_left]
  obtain ⟨hact, hbody⟩ := foldl_simGateStep_eq family k f lCoins (toCircuit f).size le_rfl
  dsimp only [simViewWord, simViewWordRaw, viewWord3, simView3With, encodeFn3, encodeBody3]
  have htn : f.val.topo.n = f.val.n := rfl
  have htm : f.val.topo.m = f.val.m := rfl
  have htq : f.val.topo.q = f.val.q := rfl
  simp only [Topo.length_gateList, htn, htm, htq, htake, hdrop]
  have hrange : List.range f.val.q = List.range (toCircuit f).size :=
    congrArg List.range (size_toCircuit f).symm
  rw [PrvView.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg encFn
    apply congrArg (Prod.mk _)
    rw [hrange, hbody]
    congr 1
    rw [List.map_range_eq_ofFn]
    congr 1
    funext o
    have hm_le := f.property.m_le_q
    simp only [topo] at hm_le
    have hout_lt : f.val.n + f.val.q - f.val.m + o.val < f.val.n + (toCircuit f).size := by
      rw [size_toCircuit]; omega
    have hout_wire : (Wire.ofNat (f.val.n + f.val.q - f.val.m + o.val) hout_lt :
        Wire f.val.n (toCircuit f).size) = (toCircuit f).outputs o :=
      Wire.toNat_injective (by rw [Wire.toNat_ofNat, toNat_outputs_toCircuit])
    have hget_act : (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        labelBits (simActive (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
          (slotTweak (toCircuit f).topology k) (simWireLabels k lCoins)
          (Wire.ofNat v v.isLt))).getD (f.val.n + f.val.q - f.val.m + o.val) [] =
        labelBits (simActive (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
          (slotTweak (toCircuit f).topology k) (simWireLabels k lCoins)
          ((toCircuit f).outputs o)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hout_lt,
        Option.getD_some, hout_wire]
    rw [hact, hget_act, getD_labelBits]
    simp only [BitString.ofList, Bool.add_eq_xor]
    rfl
  · congr 1
    rw [List.map_range_eq_ofFn]
    congr 1
    funext i
    simp only [simActive_input, simWireLabels, Wire.toNat_input,
      labelBits_labelOfWord (length_simLabel k lCoins i.val)]
  · rw [List.map_range_eq_ofFn]
    rfl

/-- **`simWord` computes the typed GRR3 simulator.** For every valid circuit `f` and output word
`y`, the word-level simulator `simWord` samples the `viewWord3` encoding of `simulate3`. -/
theorem eval_simWord (k : ℕ) (f : ValidCircuit) (y : List Bool) :
    ProbComp.eval (simWord family k y (phiTopo.phi f)) =
      (ProbComp.eval (simulate3 (toCircuit f).topology
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
        (BitString.ofList f.val.m y))).map (viewWord3 k f) := by
  have hq : f.val.q = (toCircuit f).size := (size_toCircuit f).symm
  have htn : f.val.topo.n = f.val.n := rfl
  have htm : f.val.topo.m = f.val.m := rfl
  have htq : f.val.topo.q = f.val.q := rfl
  simp only [simWord, simCoinLen, phiTopo, htn, htm, htq, ProbComp.eval_map,
    BitString.eval_sampleList, hq]
  rw [BitString.uniformList_add, PMF.map_bind]
  have hsplit : (BitString.uniformList f.val.m).bind (fun dCoins =>
        ((BitString.uniformList ((f.val.n + (toCircuit f).size + (toCircuit f).size * 3) *
            (k + 2))).map (dCoins ++ ·)).map (simViewWord family k y f.val.topo)) =
      (BitString.uniformList f.val.m).bind (fun dCoins =>
        (BitString.uniformList ((f.val.n + (toCircuit f).size + (toCircuit f).size * 3) *
            (k + 2))).map (fun lCoins =>
          viewWord3 k f (simView3With (toCircuit f).topology
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
            (BitString.ofList f.val.m y) (simWireLabels k lCoins)
            (simFillerRows3 k (toCircuit f).topology lCoins)
            (BitString.ofList f.val.m dCoins)))) := by
    apply Probability.PMF.bind_congr_on_support _ _ _
    intro dCoins hd
    rw [PMF.map_comp]
    congr 1
    funext lCoins
    exact simViewWord_eq family k f (BitString.length_of_mem_support_uniformList hd) lCoins
  rw [hsplit]
  have hinner : ∀ dCoins : List Bool,
      (BitString.uniformList ((f.val.n + (toCircuit f).size + (toCircuit f).size * 3) *
          (k + 2))).map (fun lCoins =>
        viewWord3 k f (simView3With (toCircuit f).topology
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (BitString.ofList f.val.m y) (simWireLabels k lCoins)
          (simFillerRows3 k (toCircuit f).topology lCoins)
          (BitString.ofList f.val.m dCoins))) =
      (PMF.uniformOfFintype ((Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool) ×
          (NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool))).map (fun p =>
        viewWord3 k f (simView3With (toCircuit f).topology
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (BitString.ofList f.val.m y) p.fst p.snd (BitString.ofList f.val.m dCoins))) := by
    intro dCoins
    rw [← uniformList_map_simCoins3 k (toCircuit f).topology (arity_topology_toCircuit f),
      PMF.map_comp]
    rfl
  simp_rw [hinner]
  have houter :
      (BitString.uniformList f.val.m).bind (fun dCoins =>
        (PMF.uniformOfFintype ((Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool) ×
          (NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool))).map (fun p =>
          viewWord3 k f (simView3With (toCircuit f).topology
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
            (BitString.ofList f.val.m y) p.fst p.snd (BitString.ofList f.val.m dCoins)))) =
      ((BitString.uniformList f.val.m).map (BitString.ofList f.val.m)).bind (fun decCoin =>
        (PMF.uniformOfFintype ((Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool) ×
          (NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool))).map (fun p =>
          viewWord3 k f (simView3With (toCircuit f).topology
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
            (BitString.ofList f.val.m y) p.fst p.snd decCoin))) := by
    rw [PMF.bind_map]
    rfl
  rw [houter, BitString.uniformList_ofList]
  simp only [simulate3, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, ← PMF.uniformOfFintype_prod]
  rw [PMF.bind_comm]
  congr 1
  funext a
  rw [PMF.bind_comm]

/-- **Dropping `decInfo` makes `simWord` independent of `y`.** For any topology `t` and any output
word `y` of length `t.val.m`, the marginal `(F, X)` of `simWord family k y t` equals
`simObvWord family k t`. -/
theorem simWord_strip_decInfo_eq (k : ℕ) (t : ValidTopo) {y : List Bool}
    (hy : y.length = t.val.m) :
    (ProbComp.eval (simWord family k y t)).map
        (fun v => ({ fn := v.fn, input := v.input } : ObvView)) =
      ProbComp.eval (simObvWord family k t) := by
  simp only [simObvWord, simWord, simCoinLen, ProbComp.eval_map, BitString.eval_sampleList]
  rw [PMF.map_comp, PMF.map_comp, BitString.uniformList_add, PMF.map_bind, PMF.map_bind]
  conv_lhs => rw [← hy, ← BitString.uniformList_map_zipWith_xor y, PMF.bind_map]
  rw [hy]
  apply Probability.PMF.bind_congr_on_support _ _ _
  intro dCoins hd
  have hdl : dCoins.length = t.val.m := BitString.length_of_mem_support_uniformList hd
  have hzl : (List.zipWith Bool.xor dCoins y).length = t.val.m := by
    rw [List.length_zipWith, hdl, hy, min_self]
  dsimp only [Function.comp_def]
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext lCoins
  dsimp only [Function.comp_def, simViewWord, simViewWordRaw]
  have htz : (List.zipWith Bool.xor dCoins y ++ lCoins).take t.val.m =
      List.zipWith Bool.xor dCoins y := by
    rw [← hzl, List.take_left]
  have hdz : (List.zipWith Bool.xor dCoins y ++ lCoins).drop t.val.m = lCoins := by
    rw [← hzl, List.drop_left]
  have htd : (dCoins ++ lCoins).take t.val.m = dCoins := by
    rw [← hdl, List.take_left]
  have hdd : (dCoins ++ lCoins).drop t.val.m = lCoins := by
    rw [← hdl, List.drop_left]
  simp only [htz, hdz, htd, hdd, ObvView.mk.injEq, and_true]
  congr 2
  congr 1
  apply List.map_congr_left
  intro o ho
  have hol : o < t.val.m := List.mem_range.mp ho
  have hget_z : (List.zipWith Bool.xor dCoins y).getD o false =
      (dCoins.getD o false ^^ y.getD o false) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem_zipWith]
    rfl
  have hget_r : (List.replicate t.val.m false).getD o false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hol]
    rfl
  rw [hget_z, hget_r]
  have hxor : ∀ a b c : Bool, (a ^^ b ^^ (c ^^ a)) = (false ^^ b ^^ c) := by decide
  exact hxor _ _ _

/-! ### Polynomial-time efficiency of `simWord` and `simObvWord` -/

section Efficiency

variable {family} (hfamily : ComputableInPolyTime family.uncurry (encPair encBits encBits) encBits)
include hfamily

private abbrev encSimRowIn :
    ((((ℕ × ℕ × ℕ) × List Bool) × (List Bool × List Bool × List Bool)) × (ℕ × ℕ × ℕ)) ↪
      List Bool :=
  encPair
    (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
      (encPair encBits (encPair encBits encBits)))
    (encPair encUnary (encPair encUnary encUnary))

private lemma simRow3_polyTime :
    ComputableInPolyTime
      (fun x => simRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
        x.fst.fst.snd x.fst.snd.fst x.fst.snd.snd.fst x.fst.snd.snd.snd
        x.snd.fst x.snd.snd.fst x.snd.snd.snd)
      encSimRowIn encBits := by
  have hfst : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (List Bool × List Bool × List Bool)) ×
        (ℕ × ℕ × ℕ)) => x.fst)
      encSimRowIn
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
        (encPair encBits (encPair encBits encBits))) :=
    ComputableInPolyTime.fst _ _
  have hbase := hfst.fst'
  have hk : ComputableInPolyTime (fun x => x.fst.fst.fst.fst) encSimRowIn encUnary :=
    hbase.fst'.fst'
  have hn : ComputableInPolyTime (fun x => x.fst.fst.fst.snd.fst) encSimRowIn encUnary :=
    hbase.fst'.snd'.fst'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.fst.snd.snd) encSimRowIn encUnary :=
    hbase.fst'.snd'.snd'
  have hlCoins : ComputableInPolyTime (fun x => x.fst.fst.snd) encSimRowIn encBits :=
    hbase.snd'
  have hlab := hfst.snd'
  have hka : ComputableInPolyTime (fun x => x.fst.snd.fst) encSimRowIn encBits := hlab.fst'
  have hkb : ComputableInPolyTime (fun x => x.fst.snd.snd.fst) encSimRowIn encBits :=
    hlab.snd'.fst'
  have hlg : ComputableInPolyTime (fun x => x.fst.snd.snd.snd) encSimRowIn encBits :=
    hlab.snd'.snd'
  have hind : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (List Bool × List Bool × List Bool)) ×
        (ℕ × ℕ × ℕ)) => x.snd)
      encSimRowIn (encPair encUnary (encPair encUnary encUnary)) :=
    ComputableInPolyTime.snd _ _
  have hidx : ComputableInPolyTime (fun x => x.snd.fst) encSimRowIn encUnary := hind.fst'
  have hg : ComputableInPolyTime (fun x => x.snd.snd.fst) encSimRowIn encUnary := hind.snd'.fst'
  have hj : ComputableInPolyTime (fun x => x.snd.snd.snd) encSimRowIn encUnary := hind.snd'.snd'
  have hj1 : ComputableInPolyTime (fun x => x.snd.snd.snd + 1) encSimRowIn encUnary := by
    polytime
  have htw0 := tweak_polyTime hk hg hj1 (ComputableInPolyTime.const 0)
  have htw1 := tweak_polyTime hk hg hj1 (ComputableInPolyTime.const 1)
  have hw0 := labelWord_polyTime hfamily hk hka htw0
  have hw1 := labelWord_polyTime hfamily hk hkb htw1
  have hthen : ComputableInPolyTime (fun x =>
      List.zipWith xor x.fst.snd.snd.snd
        (List.zipWith xor (labelWord family x.fst.fst.fst.fst x.fst.snd.fst
            (tweak x.fst.fst.fst.fst x.snd.snd.fst (x.snd.snd.snd + 1) 0))
          (labelWord family x.fst.fst.fst.fst x.fst.snd.snd.fst
            (tweak x.fst.fst.fst.fst x.snd.snd.fst (x.snd.snd.snd + 1) 1))))
      encSimRowIn encBits := by
    polytime
  have helse : ComputableInPolyTime (fun x =>
      simLabel x.fst.fst.fst.fst x.fst.fst.snd
        (x.fst.fst.fst.snd.fst + x.fst.fst.fst.snd.snd + 3 * x.snd.snd.fst + x.snd.snd.snd))
      encSimRowIn encBits := by
    dsimp only [simLabel]
    polytime
  have hcond : ComputableInPolyTime (fun x => decide (x.snd.snd.snd + 1 = x.snd.fst))
      encSimRowIn encBool := by
    polytime
  convert ComputableInPolyTime.ite hcond hthen helse using 1
  funext x
  simp [simRow3]

private abbrev encSimStepIn :
    ((((ℕ × ℕ × ℕ) × List Bool) × (ℕ × ℕ)) × ((List (List Bool) × List Bool) × ℕ)) ↪
      List Bool :=
  encPair
    (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
      (encPair encNat encNat))
    (encPair (encPair (encList encBits) encBits) encUnary)

private lemma simGateStep_polyTime :
    ComputableInPolyTime
      (fun x => simGateStep family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
        x.fst.fst.snd x.fst.snd.fst x.fst.snd.snd x.snd.fst x.snd.snd)
      encSimStepIn (encPair (encList encBits) encBits) := by
  have hfst : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (ℕ × ℕ)) ×
        ((List (List Bool) × List Bool) × ℕ)) => x.fst)
      encSimStepIn
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
        (encPair encNat encNat)) :=
    ComputableInPolyTime.fst _ _
  have hsnd : ComputableInPolyTime
      (fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (ℕ × ℕ)) ×
        ((List (List Bool) × List Bool) × ℕ)) => x.snd)
      encSimStepIn (encPair (encPair (encList encBits) encBits) encUnary) :=
    ComputableInPolyTime.snd _ _
  have hbase := hfst.fst'
  have hk : ComputableInPolyTime (fun x => x.fst.fst.fst.fst) encSimStepIn encUnary :=
    hbase.fst'.fst'
  have hn : ComputableInPolyTime (fun x => x.fst.fst.fst.snd.fst) encSimStepIn encUnary :=
    hbase.fst'.snd'.fst'
  have hq : ComputableInPolyTime (fun x => x.fst.fst.fst.snd.snd) encSimStepIn encUnary :=
    hbase.fst'.snd'.snd'
  have hlCoins : ComputableInPolyTime (fun x => x.fst.fst.snd) encSimStepIn encBits :=
    hbase.snd'
  have hab := hfst.snd'
  have ha : ComputableInPolyTime (fun x => x.fst.snd.fst) encSimStepIn encNat := hab.fst'
  have hb : ComputableInPolyTime (fun x => x.fst.snd.snd) encSimStepIn encNat := hab.snd'
  have hst := hsnd.fst'
  have hact : ComputableInPolyTime (fun x => x.snd.fst.fst) encSimStepIn (encList encBits) :=
    hst.fst'
  have hbody : ComputableInPolyTime (fun x => x.snd.fst.snd) encSimStepIn encBits := hst.snd'
  have hg : ComputableInPolyTime (fun x => x.snd.snd) encSimStepIn encUnary := hsnd.snd'
  let getLa := fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (ℕ × ℕ)) ×
      ((List (List Bool) × List Bool) × ℕ)) =>
    x.snd.fst.fst.getD (min (x.snd.fst.fst.length + 1) x.fst.snd.fst - 1) []
  let getLb := fun x : ((((ℕ × ℕ × ℕ) × List Bool) × (ℕ × ℕ)) ×
      ((List (List Bool) × List Bool) × ℕ)) =>
    x.snd.fst.fst.getD (min (x.snd.fst.fst.length + 1) x.fst.snd.snd - 1) []
  have hla : ComputableInPolyTime getLa encSimStepIn encBits := by
    dsimp only [getLa]; polytime
  have hlb : ComputableInPolyTime getLb encSimStepIn encBits := by
    dsimp only [getLb]; polytime
  let getKa := fun x => (getLa x).take (x.fst.fst.fst.fst + 1)
  let getKb := fun x => (getLb x).take (x.fst.fst.fst.fst + 1)
  have hka : ComputableInPolyTime getKa encSimStepIn encBits := by
    dsimp only [getKa]; polytime
  have hkb : ComputableInPolyTime getKb encSimStepIn encBits := by
    dsimp only [getKb]; polytime
  let getIdx := fun x =>
    (if (getLa x).getD (x.fst.fst.fst.fst + 1) false then 2 else 0) +
      (if (getLb x).getD (x.fst.fst.fst.fst + 1) false then 1 else 0)
  have hidx : ComputableInPolyTime getIdx encSimStepIn encUnary := by
    dsimp only [getIdx]; polytime
  have htw00 := tweak_polyTime hk hg (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have htw01 := tweak_polyTime hk hg (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
  have hm00 := labelWord_polyTime hfamily hk hka htw00
  have hm01 := labelWord_polyTime hfamily hk hkb htw01
  let getLg := fun x =>
    if getIdx x = 0 then
      List.zipWith xor
        (labelWord family x.fst.fst.fst.fst (getKa x) (tweak x.fst.fst.fst.fst x.snd.snd 0 0))
        (labelWord family x.fst.fst.fst.fst (getKb x) (tweak x.fst.fst.fst.fst x.snd.snd 0 1))
    else simLabel x.fst.fst.fst.fst x.fst.fst.snd (x.fst.fst.fst.snd.fst + x.snd.snd)
  have hlg : ComputableInPolyTime getLg encSimStepIn encBits := by
    have hcond : ComputableInPolyTime (fun x => decide (getIdx x = 0)) encSimStepIn encBool := by
      polytime
    have hthen : ComputableInPolyTime (fun x =>
        List.zipWith xor
          (labelWord family x.fst.fst.fst.fst (getKa x) (tweak x.fst.fst.fst.fst x.snd.snd 0 0))
          (labelWord family x.fst.fst.fst.fst (getKb x) (tweak x.fst.fst.fst.fst x.snd.snd 0 1)))
        encSimStepIn encBits := by
      polytime
    have helse : ComputableInPolyTime (fun x =>
        simLabel x.fst.fst.fst.fst x.fst.fst.snd (x.fst.fst.fst.snd.fst + x.snd.snd))
        encSimStepIn encBits := by
      dsimp only [simLabel]; polytime
    convert ComputableInPolyTime.ite hcond hthen helse using 1
    funext x
    simp [getLg]
  have mkRowPT : ∀ j : ℕ, ComputableInPolyTime
      (fun x => simRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
        x.fst.fst.snd (getKa x) (getKb x) (getLg x) (getIdx x) x.snd.snd j)
      encSimStepIn encBits := fun j =>
    (simRow3_polyTime hfamily).comp
      ((hbase.prod (hka.prod (hkb.prod hlg))).prod
        (hidx.prod (hg.prod (ComputableInPolyTime.const j))))
  have hr0 := mkRowPT 0
  have hr1 := mkRowPT 1
  have hr2 := mkRowPT 2
  have hww := wireWidth_polyTime hn hq
  have hloA : ComputableInPolyTime
      (fun x => BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd)
        x.fst.snd.fst) encSimStepIn encBits := by
    polytime
  have hloB : ComputableInPolyTime
      (fun x => BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd)
        x.fst.snd.snd) encSimStepIn encBits := by
    polytime
  have hact' : ComputableInPolyTime (fun x => x.snd.fst.fst ++ [getLg x])
      encSimStepIn (encList encBits) := by
    polytime
  have hbody' : ComputableInPolyTime (fun x =>
      x.snd.fst.snd ++
        (BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd) x.fst.snd.fst ++
          BitString.lowBits (wireWidth x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd)
            x.fst.snd.snd ++
          simRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
            x.fst.fst.snd (getKa x) (getKb x) (getLg x) (getIdx x) x.snd.snd 0 ++
          simRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
            x.fst.fst.snd (getKa x) (getKb x) (getLg x) (getIdx x) x.snd.snd 1 ++
          simRow3 family x.fst.fst.fst.fst x.fst.fst.fst.snd.fst x.fst.fst.fst.snd.snd
            x.fst.fst.snd (getKa x) (getKb x) (getLg x) (getIdx x) x.snd.snd 2))
      encSimStepIn encBits := by
    polytime
  exact hact'.prod hbody'

private abbrev encSimRawIn :
    (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) ↪ List Bool :=
  encPair (encPair (encPair encUnary encBits) encTopoData) encBits

private abbrev encSimPar :
    ((ℕ × ℕ × ℕ) × List Bool × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair encBits (encList (encPair encNat encNat)))

private lemma simViewWordRaw_polyTime :
    ComputableInPolyTime
      (fun x => simViewWordRaw family x.fst.fst.fst x.fst.snd.fst x.fst.snd.snd.fst
        x.fst.snd.snd.snd x.fst.fst.snd x.snd)
      encSimRawIn encPrvView := by
  have hfst : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) => x.fst)
      encSimRawIn (encPair (encPair encUnary encBits) encTopoData) :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun x => x.fst.fst.fst) encSimRawIn encUnary :=
    hfst.fst'.fst'
  have hy : ComputableInPolyTime (fun x => x.fst.fst.snd) encSimRawIn encBits :=
    hfst.fst'.snd'
  have htd := hfst.snd'
  have hn : ComputableInPolyTime (fun x => x.fst.snd.fst) encSimRawIn encUnary := htd.fst'
  have hm : ComputableInPolyTime (fun x => x.fst.snd.snd.fst) encSimRawIn encUnary := htd.snd'.fst'
  have hgates : ComputableInPolyTime (fun x => x.fst.snd.snd.snd) encSimRawIn
      (encList (encPair encNat encNat)) := htd.snd'.snd'
  have hcoins : ComputableInPolyTime (fun x => x.snd) encSimRawIn encBits :=
    ComputableInPolyTime.snd _ _
  have hq : ComputableInPolyTime (fun x => x.fst.snd.snd.snd.length) encSimRawIn encUnary := by
    polytime
  let getDCoins := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    x.snd.take x.fst.snd.snd.fst
  let getLCoins := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    x.snd.drop x.fst.snd.snd.fst
  have hdCoins : ComputableInPolyTime getDCoins encSimRawIn encBits := by
    dsimp only [getDCoins]; polytime
  have hlCoins : ComputableInPolyTime getLCoins encSimRawIn encBits := by
    dsimp only [getLCoins]; polytime
  let getInit := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    (List.range x.fst.snd.fst).map fun i => simLabel x.fst.fst.fst (getLCoins x) i
  have hinitL : ComputableInPolyTime getInit encSimRawIn (encList encBits) := by
    dsimp only [getInit, simLabel]
    polytime
  let par := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    ((x.fst.fst.fst, x.fst.snd.fst, x.fst.snd.snd.snd.length), (getLCoins x, x.fst.snd.snd.snd))
  have hpar : ComputableInPolyTime par encSimRawIn encSimPar :=
    (hk.prod (hn.prod hq)).prod (hlCoins.prod hgates)
  let step : ((ℕ × ℕ × ℕ) × List Bool × List (ℕ × ℕ)) →
      List (List Bool) × List Bool → ℕ → List (List Bool) × List Bool :=
    fun p acc g =>
      let ab := p.snd.snd.getD g (0, 0)
      simGateStep family p.fst.fst p.fst.snd.fst p.fst.snd.snd p.snd.fst ab.fst ab.snd acc g
  have hstep : ComputableInPolyTime (fun z => step z.fst.fst z.fst.snd z.snd)
      (encPair (encPair encSimPar (encPair (encList encBits) encBits)) encUnary)
      (encPair (encList encBits) encBits) := by
    have hzf : ComputableInPolyTime
        (fun z : ((((ℕ × ℕ × ℕ) × List Bool × List (ℕ × ℕ)) ×
          (List (List Bool) × List Bool)) × ℕ) => z.fst)
        (encPair (encPair encSimPar (encPair (encList encBits) encBits)) encUnary)
        (encPair encSimPar (encPair (encList encBits) encBits)) :=
      ComputableInPolyTime.fst _ _
    have hp := hzf.fst'
    have hacc := hzf.snd'
    have hgi : ComputableInPolyTime
        (fun z : ((((ℕ × ℕ × ℕ) × List Bool × List (ℕ × ℕ)) ×
          (List (List Bool) × List Bool)) × ℕ) => z.snd)
        (encPair (encPair encSimPar (encPair (encList encBits) encBits)) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hab : ComputableInPolyTime (fun z => z.fst.fst.snd.snd.getD z.snd (0, 0))
        (encPair (encPair encSimPar (encPair (encList encBits) encBits)) encUnary)
        (encPair encNat encNat) := by
      have hgl := hp.snd'.snd'
      polytime
    exact (simGateStep_polyTime hfamily).comp
      (((hp.fst'.prod hp.snd'.fst').prod hab).prod (hacc.prod hgi))
  have hlist : ComputableInPolyTime (fun x => List.range x.fst.snd.snd.snd.length)
      encSimRawIn (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x => (getInit x, ([] : List Bool)))
      encSimRawIn (encPair (encList encBits) encBits) :=
    hinitL.prod (ComputableInPolyTime.const [])
  have hww := wireWidth_polyTime hn hq
  let growth := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    2 * (2 * (x.fst.fst.fst + 2) + 1) +
      (2 * wireWidth x.fst.snd.fst x.fst.snd.snd.snd.length + 3 * (x.fst.fst.fst + 2))
  have hgrowth : ComputableInPolyTime growth encSimRawIn encUnary := by
    dsimp only [growth]; polytime
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encSimPar) (encL := encList encUnary)
    (encB := encPair (encList encBits) encBits) (encA := encUnary) (encIn := encSimRawIn)
    hpar hlist hinit hstep (growth := growth)
    (hgrowth.polyBounded_length.mono fun x => by
      rw [encUnary_apply, List.length_replicate])
    (fun x acc g _ => length_simGateStep_enc_le family _ _ _ _ _ _ acc g)
  let getRes := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    (List.range x.fst.snd.snd.snd.length).foldl (step (par x)) (getInit x, [])
  have hresFst : ComputableInPolyTime (fun x => (getRes x).fst) encSimRawIn (encList encBits) :=
    hfold.fst'
  have hresSnd : ComputableInPolyTime (fun x => (getRes x).snd) encSimRawIn encBits :=
    hfold.snd'
  let getOutFlips := fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
    (List.range x.fst.snd.snd.fst).map fun o =>
      x.fst.fst.snd.getD o false ^^
        ((getRes x).fst.getD
          (x.fst.snd.fst + x.fst.snd.snd.snd.length - x.fst.snd.snd.fst + o) []).getD
            (x.fst.fst.fst + 1) false ^^
        (getDCoins x).getD o false
  have houtFlips : ComputableInPolyTime getOutFlips encSimRawIn encBits := by
    dsimp only [getOutFlips]; polytime
  have hhdr : ComputableInPolyTime
      (fun x => (x.fst.fst.fst, x.fst.snd.fst, x.fst.snd.snd.fst, x.fst.snd.snd.snd.length))
      encSimRawIn encHeader :=
    hk.prod (hn.prod (hm.prod hq))
  have henc : ComputableInPolyTime (fun y : (ℕ × ℕ × ℕ × ℕ) × List Bool => encFn y) encFn
      encBits := .of_eq fun _ => rfl
  have hfn : ComputableInPolyTime
      (fun x => encFn ((x.fst.fst.fst, x.fst.snd.fst, x.fst.snd.snd.fst, x.fst.snd.snd.snd.length),
        (getRes x).snd ++ getOutFlips x))
      encSimRawIn encBits :=
    henc.comp (hhdr.prod (ComputableInPolyTime.bitsAppend hresSnd houtFlips))
  have hinput : ComputableInPolyTime (fun x => (getInit x).flatten) encSimRawIn encBits := by
    polytime
  have hdec : ComputableInPolyTime
      (fun x => (List.range x.fst.snd.snd.fst).map fun o => (getDCoins x).getD o false)
      encSimRawIn encBits := by
    polytime
  exact encPrvView_mk_polyTime hfn hinput hdec

private abbrev encSimInput : (ℕ × List Bool × ValidTopo) ↪ List Bool :=
  encPair encUnary (encPair encBits encValidTopo)

omit hfamily in
private lemma simCoinLen_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × ValidTopo =>
        simCoinLen p.fst p.snd.snd.val.n p.snd.snd.val.m p.snd.snd.val.gateList.length)
      encSimInput encUnary := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool × ValidTopo => p.fst)
      encSimInput encUnary := ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime
      (fun p : ℕ × List Bool × ValidTopo =>
        (p.snd.snd.val.n, p.snd.snd.val.m, p.snd.snd.val.gateList))
      encSimInput encTopoData :=
    topoData_polyTime.comp (ComputableInPolyTime.snd _ _).snd'
  have hn := ht.fst'
  have hm := ht.snd'.fst'
  have hq := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp ht.snd'.snd'
  have h3q := ComputableInPolyTime.unary_mul' hq (ComputableInPolyTime.const 3)
  have hnq := ComputableInPolyTime.unary_add' hn hq
  have hcnt := ComputableInPolyTime.unary_add' hnq h3q
  have hk2 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.unary_mul' hcnt hk2)

private lemma simViewWord_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × ValidTopo) × List Bool =>
        simViewWord family p.fst.fst p.fst.snd.fst p.fst.snd.snd.val p.snd)
      (encPair encSimInput encBits) encPrvView := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool × ValidTopo => p.fst)
      encSimInput encUnary := ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime (fun p : ℕ × List Bool × ValidTopo => p.snd.fst)
      encSimInput encBits := (ComputableInPolyTime.snd _ _).fst'
  have ht : ComputableInPolyTime
      (fun p : ℕ × List Bool × ValidTopo =>
        (p.snd.snd.val.n, p.snd.snd.val.m, p.snd.snd.val.gateList))
      encSimInput encTopoData :=
    topoData_polyTime.comp (ComputableInPolyTime.snd _ _).snd'
  have heq :
      (fun p : (ℕ × List Bool × ValidTopo) × List Bool =>
        simViewWord family p.fst.fst p.fst.snd.fst p.fst.snd.snd.val p.snd) =
      (fun x : (((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ))) × List Bool) =>
        simViewWordRaw family x.fst.fst.fst x.fst.snd.fst x.fst.snd.snd.fst
          x.fst.snd.snd.snd x.fst.fst.snd x.snd) ∘
        (fun p : (ℕ × List Bool × ValidTopo) × List Bool =>
          (((p.fst.fst, p.fst.snd.fst),
            (p.fst.snd.snd.val.n, p.fst.snd.snd.val.m, p.fst.snd.snd.val.gateList)), p.snd)) := by
    funext p
    unfold simViewWord
    rfl
  rw [heq]
  exact (simViewWordRaw_polyTime hfamily).comp
    ((((hk.prod hy).prod ht).comp (ComputableInPolyTime.fst encSimInput encBits)).prod
      (ComputableInPolyTime.snd encSimInput encBits))

/-- **The GRR3 `prv.sim` simulator is uniform strict PPT.** -/
theorem isPPTOn_simWord :
    IsPPTOn (encPair encUnary (encPair encBits encValidTopo)) encPrvView
      (fun p => simWord family p.fst p.snd.fst p.snd.snd) := by
  have h : IsPPTOn encSimInput encPrvView (fun p : ℕ × List Bool × ValidTopo =>
      simViewWord family p.fst p.snd.fst p.snd.snd.val <$>
        BitString.sampleList
          (simCoinLen p.fst p.snd.snd.val.n p.snd.snd.val.m p.snd.snd.val.gateList.length)) :=
    IsPPTOn.of_seeded simCoinLen_polyTime (simViewWord_polyTime hfamily)
  refine h.congr ?_
  rintro ⟨k, y, t⟩
  dsimp only [simWord]
  rw [Topo.length_gateList]

/-- **The GRR3 `obv.sim` simulator is uniform strict PPT.** -/
theorem isPPTOn_simObvWord :
    IsPPTOn (encPair encUnary encValidTopo) encObvView
      (fun p => simObvWord family p.fst p.snd) := by
  have hk : ComputableInPolyTime (fun p : ℕ × ValidTopo => p.fst)
      (encPair encUnary encValidTopo) encUnary := ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun p : ℕ × ValidTopo => p.snd)
      (encPair encUnary encValidTopo) encValidTopo := ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ValidTopo => p.snd.val.m)
      (encPair encUnary encValidTopo) encUnary := (topoData_polyTime.comp ht).snd'.fst'
  have hrep : ComputableInPolyTime
      (fun p : ℕ × ValidTopo => List.replicate p.snd.val.m false)
      (encPair encUnary encValidTopo) encBits := by
    polytime
  have hid : ComputableInPolyTime (fun v : PrvView => v) encPrvView encPrvView :=
    .of_eq fun _ => rfl
  have hstrip : ComputableInPolyTime
      (fun v : PrvView => ({ fn := v.fn, input := v.input } : ObvView))
      encPrvView encObvView :=
    encObvView_mk_polyTime (encPrvView_fn_polyTime hid) (encPrvView_input_polyTime hid)
  exact ((isPPTOn_simWord hfamily).preprocess (hk.prod (hrep.prod ht))).map_with
    (hstrip.comp (ComputableInPolyTime.snd _ _))

end Efficiency

end Cslib.Crypto.Garbling.GRR3
