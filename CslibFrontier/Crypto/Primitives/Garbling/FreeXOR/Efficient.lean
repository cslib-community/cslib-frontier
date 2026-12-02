/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Scheme
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Free-XOR garbling is efficient

`FreeXOR.scheme hash` of `CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Scheme` is an efficient
garbling scheme (`Scheme.IsEfficient`) for valid conventional circuits encoded by `encValidCircuit`
whenever the hash family `hash` is computed in polynomial time (`FreeXOR.scheme_isEfficient`).

`En`, `De` and `ev` reuse `projectiveEncode_polyTime`, `PointPermute.decodeWord_polyTime` and
`evalCirc_polyTime`. The garbler propagates zero labels by a fold over the gates, writes the body of
`F` with `PointPermute.bodyWith`, and reads the decoding bits from the zero labels. The evaluator is
a fold over the gates whose state is the labels so far and the position of the next gate's block.

We also define the Free-XOR side information `phiXor : SideInfo ValidCircuit XorTopology`, which
exposes the circuit topology together with one boolean per gate indicating whether the gate computes
XOR while hiding the truth tables of all non-XOR gates, together with its polynomial-time
projection certificate `phiXor_polyTime`.

## Main definitions

* `Cslib.Crypto.Garbling.FreeXOR.XorTopology`: topology together with XOR gate flags.
* `Cslib.Crypto.Garbling.FreeXOR.encXorTopology`: encoding of `XorTopology`.
* `Cslib.Crypto.Garbling.FreeXOR.phiXor`: side information revealing topology and XOR gate flags.
* `Cslib.Crypto.Garbling.FreeXOR.xorFlags`: XOR gate flags projected from four-bit gate records
  via `isXorTable`.

## Main results

* `Cslib.Crypto.Garbling.FreeXOR.scheme_isEfficient`: Free-XOR garbling is efficient.
* `Cslib.Crypto.Garbling.FreeXOR.phiXor_compatible`: `phiXor` agrees with `scheme`'s length
  readers.
* `Cslib.Crypto.Garbling.FreeXOR.xorFlags_polyTime`: `xorFlags` is computed in polynomial time.
* `Cslib.Crypto.Garbling.FreeXOR.phiXor_polyTime`: `phiXor` is computed in polynomial time.
-/

public section

namespace Cslib.Crypto.Garbling.FreeXOR

open Turing.MultiTapeTM

/-! ### Side information -/

/-- Side information for Free-XOR garbling: the circuit's valid topology `topo` together with the
list of booleans recording which gates compute XOR. -/
structure XorTopology where
  /-- The circuit topology (input/output counts and argument wires). -/
  topo : ValidTopo
  /-- For each gate `g`, whether it computes XOR. -/
  free : List Bool
  deriving DecidableEq

/-- Encoding of `XorTopology` via `encValidTopo` and `encBits`. -/
enc_structure encXorTopology : XorTopology where
  topo : encValidTopo, free : encBits

/-- Free-XOR side information `Φ_xor(f)`: reveals `f`'s valid topology and which gates compute XOR,
while hiding the truth tables of all non-XOR gates. -/
@[expose] def phiXor : SideInfo ValidCircuit XorTopology where
  phi f := ⟨phiTopo.phi f, List.ofFn fun g => isXorGate f.val g⟩
  inLen t := t.topo.val.n
  outLen t := t.topo.val.m
  size t := t.topo.val.q

/-- `phiXor` is compatible with `FreeXOR.scheme hash`. -/
theorem phiXor_compatible (hash : List Bool → List Bool → List Bool) :
    phiXor.Compatible (scheme hash) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- Library infrastructure (no cited result): `isXorTable` is computed in polynomial time. -/
theorem isXorTable_polyTime : ComputableInPolyTime isXorTable encBits encBool := by
  polytime [isXorTable]

/-- Library construction (no cited definition): XOR-gate flags projected from four-bit gate
records `(A, B, tt)` via `isXorTable`. -/
@[expose] def xorFlags (gates : List (ℕ × ℕ × List Bool)) : List Bool :=
  gates.map fun (_, _, tt) => isXorTable tt

/-- Library infrastructure (no cited result): `xorFlags` on a valid circuit's gate list equals
`(phiXor.phi f).free`. -/
theorem xorFlags_gateList (f : ValidCircuit) : xorFlags f.val.gateList = (phiXor.phi f).free := by
  simp only [xorFlags, phiXor, ConventionalCircuit.gateList, List.map_ofFn]
  exact congrArg List.ofFn (funext fun g => isXorTable_eq (f.val.G g))

/-- Library infrastructure (no cited result): `xorFlags` is computed in polynomial time. -/
theorem xorFlags_polyTime :
    ComputableInPolyTime xorFlags (encList (encProd encNat (encProd encNat encBits))) encBits := by
  exact (by polytime : ComputableInPolyTime (fun l : List Bool => l) (encList encBool) encBits).comp
    (by polytime [isXorTable])

/-- `phiXor` runs in polynomial time from `encValidCircuit`. -/
theorem phiXor_polyTime : ComputableInPolyTime phiXor.phi encValidCircuit encXorTopology :=
  encXorTopology_mk_polyTime phiTopo_polyTime <| by
    rw [show (fun f : ValidCircuit => List.ofFn fun g => isXorGate f.val g) =
        fun f => xorFlags f.val.gateList from funext fun f => (xorFlags_gateList f).symm]
    exact xorFlags_polyTime.comp circuitData_polyTime.snd'.snd'

section Words

variable (hash : List Bool → List Bool → List Bool)

/-! ### Lengths of labels -/

private theorem length_le_of_mem_propagateWords (k : ℕ) (f : ConventionalCircuit)
    (coins : List Bool) (s : ℕ) : ∀ w ∈ propagateWords k f coins s, w.length ≤ k + 2 :=
  length_le_of_mem_simPropWords k f.topo (List.ofFn (isXorGate f)) (coins.drop (k + 1)) s

private theorem length_propagateWords (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) {s : ℕ}
    (hs : s ≤ f.q) : (propagateWords k f coins s).length = f.n + s :=
  length_simPropWords k f.topo (List.ofFn (isXorGate f)) (coins.drop (k + 1)) hs

/-! ### Zero-label propagation as a fold -/

private def propagateWordStep (k : ℕ) (coins : List Bool) (ws : List (List Bool))
    (gate : ℕ × ℕ × List Bool) : List (List Bool) :=
  ws ++ [if isXorTable gate.2.2 then
    (List.zipWith xor (ws.getD (min (ws.length + 1) gate.1 - 1) [])
      (ws.getD (min (ws.length + 1) gate.2.1 - 1) [])).take (k + 2)
  else baseWord k coins ws.length]

private theorem propagateWords_eq_foldl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool)
    {s : ℕ} (hs : s ≤ f.q) :
    propagateWords k f coins s =
      (f.gateList.take s).foldl (propagateWordStep k coins)
        ((List.range f.n).map (HalfGates.inputWord k coins)) := by
  induction s with
  | zero => simp [propagateWords, simPropWords, List.map_range_eq_ofFn]; rfl
  | succ s ih =>
    have hsq : s < f.q := hs
    rw [List.take_add_one, List.foldl_append, ← ih hsq.le, propagateWords, simPropWords,
      dite_eq_left (show s < f.topo.q from hsq)]
    simp only [ConventionalCircuit.gateList, List.getElem?_ofFn, hsq, ↓reduceDIte,
      Option.toList_some, List.foldl_cons, List.foldl_nil, propagateWordStep,
      List.getD_min_length_succ_sub_one, isXorTable_eq, ConventionalCircuit.topo]
    rw [length_propagateWords k f coins hsq.le,
      show (List.ofFn (isXorGate f)).getD s false = isXorGate f ⟨s, hsq⟩ by
        simp [List.getD_eq_getElem?_getD, hsq]]
    by_cases hxor : isXorGate f ⟨s, hsq⟩ = true
    · rw [ite_eq_left hxor, ite_eq_left (show decide (f.G ⟨s, hsq⟩ = xor) = true from hxor)]
      have ha := HalfGates.length_getD_le (length_le_of_mem_propagateWords k f coins s)
        (f.A ⟨s, hsq⟩ - 1)
      rw [List.take_of_length_le (by rw [List.length_zipWith]; omega)]; rfl
    · rw [ite_eq_right hxor, ite_eq_right (show ¬ decide (f.G ⟨s, hsq⟩ = xor) = true from hxor)]
      rfl

/-! ### Evaluator as a fold with bounded growth -/

private def evalUnmasked (k w g : ℕ) (block a b : List Bool) : List Bool :=
  let i := (if HalfGates.colourWord k a then 2 else 0) +
    (if HalfGates.colourWord k b then 1 else 0)
  let row := (block.drop (2 * w + 1 + i * (k + 2))).take (k + 2)
  List.zipWith xor row
    (List.zipWith xor (keyHashWord hash k a (PointPermute.tweak k g i 0))
      (keyHashWord hash k b (PointPermute.tweak k g i 1)))

private def evalGateCut (k w : ℕ) (body : List Bool) (state : List (List Bool) × ℕ) (g : ℕ) :
    List (List Bool) × ℕ :=
  let block := body.drop state.2
  let a := state.1.getD
    (BitString.boundedBinaryValue state.1.length (block.take w).reverse - 1) []
  let b := state.1.getD
    (BitString.boundedBinaryValue state.1.length ((block.drop w).take w).reverse - 1) []
  if block.getD (2 * w) false then
    (state.1 ++ [(List.zipWith xor a b).take (k + 2)], state.2 + (2 * w + 1))
  else
    (state.1 ++ [evalUnmasked hash k w g block a b], state.2 + (2 * w + 1 + 4 * (k + 2)))

private theorem evalGate_eq_evalGateCut (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) (hstate : ∀ l ∈ state.1, l.length ≤ k + 2) :
    evalGate hash k w body state g = evalGateCut hash k w body state g ∧
      ∀ l ∈ (evalGate hash k w body state g).1, l.length ≤ k + 2 := by
  obtain ⟨labels, pos⟩ := state
  have happ {u : List Bool} (hu : u.length ≤ k + 2) :
      ∀ l ∈ labels ++ [u], l.length ≤ k + 2 := fun l hl =>
    (List.mem_append.mp hl).elim (hstate l) fun hl => List.mem_singleton.mp hl ▸ hu
  simp only [evalGate, evalGateCut, evalUnmasked]
  split
  · have hzip {a b : List Bool} (ha : a.length ≤ k + 2) :
        (List.zipWith xor a b).length ≤ k + 2 := by
      rw [List.length_zipWith]; omega
    exact ⟨by rw [List.take_of_length_le (hzip (HalfGates.length_getD_le hstate _))],
      happ (hzip (HalfGates.length_getD_le hstate _))⟩
  · exact ⟨rfl, happ (by simp only [List.length_zipWith, List.length_take]; omega)⟩

private theorem foldl_evalGate_eq (k w : ℕ) (body : List Bool) (gates : List ℕ) :
    ∀ state : List (List Bool) × ℕ, (∀ l ∈ state.1, l.length ≤ k + 2) →
      gates.foldl (evalGate hash k w body) state =
        gates.foldl (evalGateCut hash k w body) state := by
  induction gates with
  | nil => exact fun _ _ => rfl
  | cons g gates ih =>
    intro state hstate
    obtain ⟨heq, hnext⟩ := evalGate_eq_evalGateCut hash k w body state g hstate
    rw [List.foldl_cons, List.foldl_cons, ← heq]
    exact ih _ hnext

private theorem length_evalGateCut_le (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) :
    (encProd (encList encBits) encUnary (evalGateCut hash k w body state g)).length ≤
      (encProd (encList encBits) encUnary state).length + (8 * (k + 2) + 2 * w + 10) := by
  obtain ⟨labels, pos⟩ := state
  simp only [evalGateCut, evalUnmasked]
  split <;>
    simp only [length_encProd, length_encList, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, encBits_apply, encUnary_apply,
      List.length_replicate, List.length_zipWith, List.length_take] <;> omega

/-! ### The garbled function from gate data -/

private def rowFromTable (k : ℕ) (Δ aLabel bLabel gLabel table : List Bool) (g i : ℕ) :
    List Bool :=
  let b₀ := i.testBit 1 ^^ HalfGates.colourWord k aLabel
  let b₁ := i.testBit 0 ^^ HalfGates.colourWord k bLabel
  let bit := table.getD ((if b₀ then 2 else 0) + (if b₁ then 1 else 0)) false
  let out := List.zipWith xor gLabel (HalfGates.maskWord k Δ bit)
  let m₀ := keyHashWord hash k (List.zipWith xor aLabel (HalfGates.maskWord k Δ b₀))
    (PointPermute.tweak k g i 0)
  let m₁ := keyHashWord hash k (List.zipWith xor bLabel (HalfGates.maskWord k Δ b₁))
    (PointPermute.tweak k g i 1)
  List.zipWith xor out (List.zipWith xor m₀ m₁)

private def gateRow (k n : ℕ) (Δ : List Bool) (labels : List (List Bool)) (table : List Bool)
    (g a b i : ℕ) : List Bool :=
  let isXor := isXorTable table
  (if i = 0 then [isXor] else []) ++
    if isXor then [] else
      rowFromTable hash k Δ (labels.getD a []) (labels.getD b []) (labels.getD (n + g) [])
        table g i

private theorem fnWord_eq (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    fnWord hash k f coins = PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
      PointPermute.bodyWith f.n f.gateList.length ((propagateWords k f coins f.q).length + 1)
        (fun g => (f.gateList.getD g (0, 0, [])).1) (fun g => (f.gateList.getD g (0, 0, [])).2.1)
        (fun g a b i => gateRow hash k f.n (HalfGates.offsetWord k coins)
          (propagateWords k f coins f.q) ((f.gateList.getD g (0, 0, [])).2.2) g a b i)) := by
  have hgate (g : Fin f.q) : f.gateList.getD g (0, 0, []) = (f.A g, f.B g,
      [f.G g false false, f.G g false true, f.G g true false, f.G g true true]) := by
    simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD]
  rw [ConventionalCircuit.length_gateList, PointPermute.bodyWith_eq_ofFn f.A f.B
    (fun g i => gateRow hash k f.n (HalfGates.offsetWord k coins)
      (propagateWords k f coins f.q)
      [f.G g false false, f.G g false true, f.G g true false, f.G g true true]
      g (f.A g - 1) (f.B g - 1) i)
    (fun g => by rw [hgate]) (fun g => by rw [hgate])
    (fun g i => by simp only [hgate, gateRow, List.getD_min_length_succ_sub_one])]
  simp only [fnWord]
  congr 2
  refine congrArg List.flatten (congrArg List.ofFn (funext fun g => ?_))
  simp only [gateWord, gateRow, rowFromTable, isXorTable_eq, getD_table, rowWord,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_assoc]
  by_cases hxor : f.G g = xor <;> simp [isXorGate, hxor]

end Words

/-! ### Certificates -/

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

attribute [local fun_prop] HalfGates.hashWord_polyTime

include hf in
/-- The key-only hash on words is computed in polynomial time. -/
theorem keyHashWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {a t : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits) (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun x => keyHashWord hash (k x) (a x) (t x)) encIn encBits := by
  polytime [keyHashWord, BitString.listRow]

attribute [local fun_prop] keyHashWord_polyTime PointPermute.tweak_polyTime
  PointPermute.wireWidth_polyTime HalfGates.labelAt_polyTime HalfGates.xorCut_polyTime
  HalfGates.encInfoWord_polyTime_of

@[local fun_prop] private theorem isXorTable_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → List Bool} (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun x => isXorTable (t x)) encIn encBool :=
  isXorTable_polyTime.comp ht

private theorem propagateWordStep_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × List Bool) × List (List Bool)) × (ℕ × ℕ × List Bool) =>
        propagateWordStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encBits) (encList encBits))
        (encProd encNat (encProd encNat encBits))) (encList encBits) := by
  polytime [propagateWordStep, baseWord, isXorTable, BitString.listRow]

include hf in
@[local fun_prop] private theorem evalUnmasked_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k w g : γ → ℕ} {block a b : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hblock : ComputableInPolyTime block encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => evalUnmasked hash (k x) (w x) (g x) (block x) (a x) (b x))
      encIn encBits := by
  polytime [evalUnmasked, HalfGates.colourWord]

include hf in
private theorem evalGateCut_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ × List Bool) × (List (List Bool) × ℕ)) × ℕ =>
        evalGateCut hash p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encBits))
        (encProd (encList encBits) encUnary)) encUnary)
      (encProd (encList encBits) encUnary) := by
  polytime [evalGateCut]

include hf in
private theorem evalWord_polyTime :
    ComputableInPolyTime (fun (F, X) => evalWord hash F X) (encProd encBits encBits) encBits := by
  let dec (p : List Bool × List Bool) := PointPermute.fnDecoder.decode p.1
  have hdec : ComputableInPolyTime dec (encProd encBits encBits) PointPermute.encFn :=
    PointPermute.fnDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst _ _)
  have hgrowth : ComputableInPolyTime (fun p : List Bool × List Bool =>
      8 * ((dec p).1.1 + 2) + 2 * PointPermute.wireWidth (dec p).1.2.1 (dec p).1.2.2.2 + 10)
      (encProd encBits encBits) encUnary := by
    polytime
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encUnary encBits)) (encL := encList encUnary)
    (encB := encProd (encList encBits) encUnary) (encA := encUnary)
    (encIn := encProd encBits encBits)
    (step := fun par state g => evalGateCut hash par.1 par.2.1 par.2.2 state g)
    (par := fun p => ((dec p).1.1, PointPermute.wireWidth (dec p).1.2.1 (dec p).1.2.2.2, (dec p).2))
    (list := fun p => List.range (dec p).1.2.2.2)
    (init := fun p => (BitString.listRows (dec p).1.2.1 ((dec p).1.1 + 2) p.2, 0))
    (by polytime) (by polytime) (by polytime [BitString.listRows, BitString.listRow])
    (evalGateCut_polyTime hf) (by growth_poly) (fun _ _ _ _ => length_evalGateCut_le hash _ _ _ _ _)
  have hfin : ComputableInPolyTime (fun p : List (List Bool) × ℕ => (p.1.drop p.2).flatten)
      (encProd (encList encBits) encUnary) encBits := by
    polytime
  convert hfin.comp (hfold.fst'.prod (by polytime : ComputableInPolyTime
    (fun p : List Bool × List Bool => (dec p).1.2.1 + (dec p).1.2.2.2 - (dec p).1.2.2.1)
    (encProd encBits encBits) encUnary)) using 1
  funext p
  dsimp only [evalWord, Function.comp_def, dec]
  refine congrArg (fun s : List (List Bool) × ℕ => (s.1.drop _).flatten)
    (foldl_evalGate_eq hash _ _ _ _ _ fun l hl => ?_)
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
  simp

private abbrev encGbInput : (ℕ × ValidCircuit × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encValidCircuit encBits)

@[local fun_prop] private theorem validCircuit_n_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.n) encIn encUnary :=
  circuitData_polyTime.fst'.comp hf

@[local fun_prop] private theorem validCircuit_m_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.m) encIn encUnary :=
  circuitData_polyTime.snd'.fst'.comp hf

@[local fun_prop] private theorem validCircuit_gateList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.gateList) encIn
      (encList (encProd encNat (encProd encNat encBits))) :=
  circuitData_polyTime.snd'.snd'.comp hf

@[local fun_prop] private theorem validCircuit_q_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.q) encIn encUnary := by
  simpa only [Function.comp_def, ConventionalCircuit.length_gateList] using
    (ComputableInPolyTime.length_list _).comp (validCircuit_gateList_polyTime hf)

@[local fun_prop] private theorem propagateWords_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {f : γ → ValidCircuit} {coins : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hfc : ComputableInPolyTime f encIn encValidCircuit)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => propagateWords (k x) (f x).val (coins x) (f x).val.q)
      encIn (encList encBits) := by
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary encBits)
    (encL := encList (encProd encNat (encProd encNat encBits))) (encB := encList encBits)
    (encA := encProd encNat (encProd encNat encBits)) (encIn := encIn)
    (step := fun par ws gate => propagateWordStep par.1 par.2 ws gate)
    (par := fun x => (k x, coins x)) (list := fun x => (f x).val.gateList)
    (init := fun x => (List.range (f x).val.n).map (HalfGates.inputWord (k x) (coins x)))
    (by polytime) (by polytime)
    (by polytime [HalfGates.inputWord, BitString.listRow]) propagateWordStep_polyTime
    (growth := fun x => 2 * (k x + 2) + 1) (by growth_poly)
    fun x ws gate _ => by
      simp only [propagateWordStep, length_encList, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encBits_apply]
      split
      · simp only [List.length_take]; omega
      · simp [baseWord]
  convert hfold using 1
  funext x
  rw [propagateWords_eq_foldl _ _ _ le_rfl,
    List.take_of_length_le (ConventionalCircuit.length_gateList _).le]

include hf in
@[local fun_prop] private theorem rowFromTable_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k g i : γ → ℕ} {Δ aLabel bLabel gLabel table : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (ha : ComputableInPolyTime aLabel encIn encBits)
    (hb : ComputableInPolyTime bLabel encIn encBits)
    (hgL : ComputableInPolyTime gLabel encIn encBits)
    (ht : ComputableInPolyTime table encIn encBits) (hg : ComputableInPolyTime g encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => rowFromTable hash (k x) (Δ x) (aLabel x) (bLabel x)
      (gLabel x) (table x) (g x) (i x)) encIn encBits := by
  polytime [rowFromTable, HalfGates.maskWord, HalfGates.colourWord]

include hf in
private theorem gateRow_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k n g a b i : γ → ℕ}
    {Δ table : γ → List Bool} {labels : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encBits)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits))
    (htable : ComputableInPolyTime table encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => gateRow hash (k x) (n x) (Δ x) (labels x) (table x)
      (g x) (a x) (b x) (i x)) encIn encBits := by
  polytime [gateRow]

include hf in
private theorem fnWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
      fnWord hash x.1 x.2.1.val x.2.2) encGbInput encBits := by
  simp only [fnWord_eq]
  have hgate : ComputableInPolyTime (fun p : (ℕ × ValidCircuit × List Bool) × ℕ =>
      p.1.2.1.val.gateList.getD p.2 (0, 0, [])) (encProd encGbInput encUnary)
      (encProd encNat (encProd encNat encBits)) := by
    polytime
  refine (ComputableInPolyTime.of_eq (encIn := PointPermute.encFn) (encOut := encBits)
    (f := fun y : (ℕ × ℕ × ℕ × ℕ) × List Bool => PointPermute.encFn y) fun _ => rfl).comp
    (ComputableInPolyTime.prod (enc₁ := PointPermute.encHeader)
      (by polytime) (PointPermute.bodyWith_polyTime
        (by polytime) (by polytime) (by polytime) hgate.fst' hgate.snd'.fst' ?_))
  have htable : ComputableInPolyTime (fun p : (ℕ × ValidCircuit × List Bool) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1.val.gateList.getD p.2.1 (0, 0, [])).2.2)
      (encProd encGbInput (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
      encBits :=
    hgate.snd'.snd'.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst')
  exact gateRow_polyTime hf (by polytime) (by polytime)
    (by polytime [HalfGates.offsetWord, BitString.listRow]) (by polytime) htable
    (by polytime) (by polytime) (by polytime) (by polytime)

private theorem decInfoWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
      decInfoWord x.1 x.2.1.val x.2.2) encGbInput encBits := by
  have heq : (fun x : ℕ × ValidCircuit × List Bool => decInfoWord x.1 x.2.1.val x.2.2) =
      fun x => (List.range x.2.1.val.m).map fun o => HalfGates.colourWord x.1
        ((propagateWords x.1 x.2.1.val x.2.2 x.2.1.val.q).getD
          (x.2.1.val.n + x.2.1.val.q - x.2.1.val.m + o) []) :=
    funext fun x => by rw [decInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  polytime [HalfGates.colourWord]

include hf in
private theorem gb_polyTime :
    ComputableInPolyTime (fun (k, f, coins) => (scheme hash).gb k f coins) encGbInput
      Scheme.encGarbled :=
  Scheme.encGarbled_mk_polyTime (fnWord_polyTime hf) (by polytime) decInfoWord_polyTime

private theorem coins_polyTime :
    ComputableInPolyTime (fun (k, f) => (scheme hash).coins k f)
      (encProd encUnary encValidCircuit) encUnary := by
  change ComputableInPolyTime (fun x : ℕ × ValidCircuit =>
    (x.1 + 1) + (x.2.val.n + x.2.val.q) * (x.1 + 2)) _ _
  polytime

include hf in
/-- **Free-XOR garbling is efficient** for every hash family computed in polynomial time
(`CircularCorrelationRobust.polyTime` supplies `hf`): the length readers `n` and `m`, the number of
coins and the garbler on `(1^k, f, r)`, and `En`, `Ev`, `De` and `ev` on their encoded arguments,
run in polynomial time, for valid conventional circuits encoded by `encValidCircuit`. -/
theorem scheme_isEfficient : (scheme hash).IsEfficient encValidCircuit where
  inLen := circuitData_polyTime.fst'
  outLen := circuitData_polyTime.snd'.fst'
  coins := coins_polyTime
  gb := gb_polyTime hf
  encode := projectiveEncode_polyTime
  evalGarbled := evalWord_polyTime hf
  decode := PointPermute.decodeWord_polyTime
  ev := evalCirc_polyTime

end Cslib.Crypto.Garbling.FreeXOR
