/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Scheme
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Half-gates garbling is efficient

`HalfGates.scheme hash` of `CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Scheme` is an
efficient garbling scheme (`Scheme.IsEfficient`) for XOR–AND circuits encoded by
`encXorAndCircuit` whenever the hash family `hash` is computed in polynomial time, as
`CircularCorrelationRobust.polyTime` provides: `HalfGates.scheme_isEfficient`.

`En` and `De` are those of point-and-permute garbling and `ev` is the semantics of conventional
circuits, so their certificates are `projectiveEncode_polyTime`,
`PointPermute.decodeWord_polyTime` and `evalCirc_polyTime`. The garbler computes the
zero labels by a fold over the gates of the encoded circuit whose state grows by one label per
gate, writes the body of the garbled function with `PointPermute.bodyWith`, whose four rows per
gate are here the AND bit, the two ciphertexts of an AND gate and an empty row, and reads the
decoding bits from the zero labels. The evaluator is a fold over the gates whose state is the
labels so far and the position of the next gate's block.

In both folds a new label is cut to `k + 2` bits, which changes nothing since no label has more,
and which bounds the growth of the state; and wire numbers read in binary are capped at one past
the number of labels so far, which changes no lookup (`List.getD_min_length_succ_sub_one`).

A body whose rows read only the gate, its AND bit and the row number, as the bodies written by
the simulator and by the privacy reduction do, is certified once from gate data
(`HalfGates.bodyWith_gateData_polyTime`).

## Main results

* `Cslib.Crypto.Garbling.HalfGates.scheme_isEfficient`: half-gates garbling is efficient.
* `Cslib.Crypto.Garbling.HalfGates.bodyWith_gateData_polyTime`: bodies from gate data whose rows
  read the gate, its AND bit and the row number are computed in polynomial time.
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM

namespace HalfGates

section Words

variable (hash : List Bool → List Bool → List Bool)

/-! ### Lengths of labels -/

/-- A defaulted lookup in words of at most `k + 2` bits has at most `k + 2` bits. -/
theorem length_getD_le {k : ℕ} {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, w.length ≤ k + 2) (i : ℕ) : (ws.getD i []).length ≤ k + 2 := by
  rcases List.getD_mem_or ws i [] with h | h
  · exact hws _ h
  · rw [h]
    simp

/-- The evaluator's AND gate writes at most `k + 2` bits. -/
theorem length_andWord_le (k g : ℕ) (TG TE a b : List Bool) :
    (andWord hash k g TG TE a b).length ≤ k + 2 := by
  simp only [andWord, List.length_zipWith, length_hashWord]
  omega

/-- The zero label of a gate has at most `k + 2` bits when its first argument does. -/
private theorem length_zeroGate_le (k g : ℕ) (Δ a b : List Bool) (isAnd : Bool)
    (ha : a.length ≤ k + 2) : (zeroGate hash k g Δ a b isAnd).length ≤ k + 2 := by
  unfold zeroGate
  split
  · exact length_andWord_le hash _ _ _ _ _ _
  · simp only [List.length_zipWith]
    omega

/-- Every zero label word has at most `k + 2` bits. -/
private theorem length_le_of_mem_zeroWords (k : ℕ) (f : ConventionalCircuit) (coins : List Bool)
    (s : ℕ) : ∀ w ∈ zeroWords hash k f coins s, w.length ≤ k + 2 := by
  fun_induction zeroWords hash k f coins s with
  | case1 => -- 0: input words
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    simp [inputWord]
  | case2 s hsq ws ih => -- s + 1, s < f.q: append gate `s`
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ih w hw
    · rw [List.mem_singleton.mp hw]
      exact length_zeroGate_le hash _ _ _ _ _ _ (length_getD_le ih _)
  | case3 => assumption -- s + 1, ¬s < f.q: unchanged

/-- The first `n + s` zero label words, for `s ≤ q`. -/
private theorem length_zeroWords (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) {s : ℕ}
    (hs : s ≤ f.q) : (zeroWords hash k f coins s).length = f.n + s := by
  induction s with
  | zero => simp [zeroWords]
  | succ s ih =>
    rw [zeroWords, dite_eq_left (show s < f.q by omega), List.length_append, ih (by omega)]
    rfl

/-! ### The zero labels as a fold -/


/-- One gate of the garbler's zero labels, from the gate's data `(A, B, table)`: the zero label of
gate `|ws| - n`, cut to `k + 2` bits, with the argument wires capped at `|ws| + 1`. -/
private def zeroStep (k n : ℕ) (Δ : List Bool) (ws : List (List Bool))
    (gate : ℕ × ℕ × List Bool) : List (List Bool) :=
  ws ++ [(zeroGate hash k (ws.length - n) Δ (ws.getD (min (ws.length + 1) gate.1 - 1) [])
    (ws.getD (min (ws.length + 1) gate.2.1 - 1) []) (gate.2.2.getD 3 false)).take (k + 2)]

/-- **The zero labels in fold form.** The garbler's zero label words of the first `n + s` wires,
`s ≤ q`, are the fold of `zeroStep` over the data of the first `s` gates. -/
private theorem zeroWords_eq_foldl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) {s : ℕ}
    (hs : s ≤ f.q) :
    zeroWords hash k f coins s =
      (f.gateList.take s).foldl (zeroStep hash k f.n (offsetWord k coins))
      ((List.range f.n).map (inputWord k coins)) := by
  induction s with
  | zero => simp [zeroWords, List.map_range_eq_ofFn]
  | succ s ih =>
    have hsq : s < f.q := hs
    rw [List.take_add_one, List.foldl_append, ← ih hsq.le, zeroWords, dite_eq_left hsq]
    have hget : f.gateList[s]? = some (f.A ⟨s, hsq⟩, f.B ⟨s, hsq⟩,
        [f.G ⟨s, hsq⟩ false false, f.G ⟨s, hsq⟩ false true, f.G ⟨s, hsq⟩ true false,
          f.G ⟨s, hsq⟩ true true]) := by
      simp [ConventionalCircuit.gateList, hsq]
    rw [hget]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, zeroStep,
      List.getD_min_length_succ_sub_one]
    rw [length_zeroWords hash k f coins hsq.le, Nat.add_sub_cancel_left,
      List.take_of_length_le (length_zeroGate_le hash _ _ _ _ _ _
        (length_getD_le (length_le_of_mem_zeroWords hash k f coins s) _))]
    rfl

/-! ### The evaluator as a fold with bounded growth -/


/-- `evalGate` with the label of an XOR gate cut to `k + 2` bits. -/
private def evalGateCut (k w : ℕ) (body : List Bool) (state : List (List Bool) × ℕ) (g : ℕ) :
    List (List Bool) × ℕ :=
  let block := body.drop state.2
  let a := state.1.getD
    (BitString.boundedBinaryValue state.1.length (block.take w).reverse - 1) []
  let b := state.1.getD
    (BitString.boundedBinaryValue state.1.length ((block.drop w).take w).reverse - 1) []
  if block.getD (2 * w) false then
    (state.1 ++ [andWord hash k g ((block.drop (2 * w + 1)).take (k + 2))
      ((block.drop (2 * w + 1 + (k + 2))).take (k + 2)) a b], state.2 + (2 * w + 1 + 2 * (k + 2)))
  else (state.1 ++ [(List.zipWith xor a b).take (k + 2)], state.2 + (2 * w + 1))

/-- On labels of at most `k + 2` bits, one gate of `Ev` is `evalGateCut`, and the new labels have at
most `k + 2` bits. -/
private theorem evalGate_eq_evalGateCut (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) (hstate : ∀ l ∈ state.1, l.length ≤ k + 2) :
    evalGate hash k w body state g = evalGateCut hash k w body state g ∧
      ∀ l ∈ (evalGate hash k w body state g).1, l.length ≤ k + 2 := by
  obtain ⟨labels, pos⟩ := state
  have happ {u : List Bool} (hu : u.length ≤ k + 2) :
      ∀ l ∈ labels ++ [u], l.length ≤ k + 2 := by
    simp only [List.mem_append, List.mem_singleton]
    rintro l (hl | rfl)
    · exact hstate l hl
    · exact hu
  simp only [evalGate, evalGateCut]
  split
  · exact ⟨rfl, happ (length_andWord_le hash _ _ _ _ _ _)⟩
  · have hzip (a b : List Bool) (ha : a.length ≤ k + 2) :
        (List.zipWith xor a b).length ≤ k + 2 := by
      rw [List.length_zipWith]
      omega
    exact ⟨by rw [List.take_of_length_le (hzip _ _ (length_getD_le hstate _))],
      happ (hzip _ _ (length_getD_le hstate _))⟩

/-- On labels of at most `k + 2` bits, `Ev`'s fold is the fold of `evalGateCut`. -/
private theorem foldl_evalGate_eq (k w : ℕ) (body : List Bool) (gates : List ℕ) :
    ∀ state : List (List Bool) × ℕ, (∀ l ∈ state.1, l.length ≤ k + 2) →
      gates.foldl (evalGate hash k w body) state =
        gates.foldl (evalGateCut hash k w body) state := by
  induction gates with
  | nil => intro _ _; rfl
  | cons g gates ih =>
    intro state hstate
    obtain ⟨heq, hnext⟩ := evalGate_eq_evalGateCut hash k w body state g hstate
    rw [List.foldl_cons, List.foldl_cons, ← heq]
    exact ih _ hnext

/-- One gate of `evalGateCut` adds at most one label of `k + 2` bits and moves by at most one
block. -/
private theorem length_evalGateCut_le (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) :
    (encProd (encList encBits) encUnary (evalGateCut hash k w body state g)).length ≤
      (encProd (encList encBits) encUnary state).length + (8 * (k + 2) + 2 * w + 4) := by
  obtain ⟨labels, pos⟩ := state
  unfold evalGateCut
  extract_lets block a b
  split
  · have := length_andWord_le hash k g ((block.drop (2 * w + 1)).take (k + 2))
      ((block.drop (2 * w + 1 + (k + 2))).take (k + 2)) a b
    enc_len [encList_append]
  · enc_len [encList_append, List.length_take]

/-! ### The garbled function from gate data -/


/-- Row `i` of gate `g` of the garbled function in the layout of `PointPermute.bodyWith`, from the
gate's AND bit and the zero labels, reading the argument wires `a` and `b`: row `0` is the AND bit,
rows `1` and `2` are the generator and evaluator halves of an AND gate, and every other row is
empty. -/
private def gateRow (k : ℕ) (Δ : List Bool) (labels : List (List Bool)) (isAnd : Bool)
    (g a b i : ℕ) : List Bool :=
  if i = 0 then [isAnd]
  else if isAnd then
    if i = 1 then genWord hash k g Δ (labels.getD a []) (labels.getD b [])
    else if i = 2 then evWord hash k g Δ (labels.getD a []) (labels.getD b [])
    else []
  else []

/-- The garbled function of `f` from its data: the header, and the body `bodyWith` of the gate list
with the rows `gateRow` on argument wires capped at one past the number of zero labels. -/
private theorem fnWord_eq (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    fnWord hash k f coins = PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
      PointPermute.bodyWith f.n f.gateList.length ((zeroWords hash k f coins f.q).length + 1)
        (fun g => (f.gateList.getD g (0, 0, [])).1) (fun g => (f.gateList.getD g (0, 0, [])).2.1)
        (fun g a b i => gateRow hash k (offsetWord k coins) (zeroWords hash k f coins f.q)
          ((f.gateList.getD g (0, 0, [])).2.2.getD 3 false) g a b i)) := by
  have hgate (g : Fin f.q) : f.gateList.getD g (0, 0, []) = (f.A g, f.B g,
      [f.G g false false, f.G g false true, f.G g true false, f.G g true true]) := by
    simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD]
  rw [ConventionalCircuit.length_gateList, PointPermute.bodyWith_eq_ofFn f.A f.B
    (fun g i => gateRow hash k (offsetWord k coins) (zeroWords hash k f coins f.q)
      (f.G g true true) g (f.A g - 1) (f.B g - 1) i)
    (fun g => by rw [hgate]) (fun g => by rw [hgate])
    (fun g i => by simp only [hgate, gateRow, List.getD_min_length_succ_sub_one]; rfl)]
  simp only [fnWord]
  congr 2
  refine congrArg List.flatten (congrArg List.ofFn (funext fun g => ?_))
  simp only [gateWord, gateRow, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_assoc]
  cases f.G g true true <;> simp

end Words

/-! ### Certificates -/

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
/-- The hash on words is computed in polynomial time. -/
theorem hashWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {x t : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun a => hashWord hash (k a) (x a) (t a)) encIn encBits := by
  polytime [hashWord]

/-- Tweaks are computed in polynomial time. -/
theorem tweakWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {s : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hs : ComputableInPolyTime s encIn encBool) :
    ComputableInPolyTime (fun a => tweakWord (k a) (g a) (s a)) encIn encBits := by
  polytime [tweakWord]

attribute [local fun_prop] hashWord_polyTime tweakWord_polyTime

include hf in
/-- The generator half is computed in polynomial time. -/
private theorem genWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {Δ a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => genWord hash (k x) (g x) (Δ x) (a x) (b x)) encIn encBits := by
  polytime [genWord, maskWord, colourWord]

include hf in
/-- The evaluator half is computed in polynomial time. -/
private theorem evWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {Δ a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => evWord hash (k x) (g x) (Δ x) (a x) (b x)) encIn encBits := by
  polytime [evWord]

include hf in
/-- The evaluator's AND gate is computed in polynomial time. -/
theorem andWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {TG TE a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hTG : ComputableInPolyTime TG encIn encBits)
    (hTE : ComputableInPolyTime TE encIn encBits) (ha : ComputableInPolyTime a encIn encBits)
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => andWord hash (k x) (g x) (TG x) (TE x) (a x) (b x)) encIn
      encBits := by
  polytime [andWord, maskWord, colourWord]

attribute [local fun_prop] genWord_polyTime evWord_polyTime andWord_polyTime

include hf in
private theorem zeroStep_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ × List Bool) × List (List Bool)) × (ℕ × ℕ × List Bool) =>
        zeroStep hash p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encBits)) (encList encBits))
        (encProd encNat (encProd encNat encBits))) (encList encBits) := by
  polytime [zeroStep, zeroGate]

/-- A label read at a wire number written in binary, capped by the number of labels. -/
theorem labelAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {labels : γ → List (List Bool)} {u : γ → List Bool}
    (hlabels : ComputableInPolyTime labels encIn (encList encBits))
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => (labels x).getD
      (BitString.boundedBinaryValue (labels x).length (u x).reverse - 1) []) encIn encBits := by
  polytime

/-- The sum of two words, cut to `k + 2` bits. -/
theorem xorCut_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => (List.zipWith xor (a x) (b x)).take (k x + 2)) encIn
      encBits := by
  polytime

attribute [local fun_prop] labelAt_polyTime xorCut_polyTime PointPermute.wireWidth_polyTime

include hf in
/-- One gate of `evalGateCut` is computed in polynomial time. -/
private theorem evalGateCut_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ × List Bool) × (List (List Bool) × ℕ)) × ℕ =>
        evalGateCut hash p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encBits))
        (encProd (encList encBits) encUnary)) encUnary)
      (encProd (encList encBits) encUnary) := by
  polytime [evalGateCut]

include hf in
/-- A row of a garbled function is computed in polynomial time. -/
private theorem gateRow_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g a b i : γ → ℕ}
    {Δ : γ → List Bool} {labels : γ → List (List Bool)} {isAnd : γ → Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits))
    (hisAnd : ComputableInPolyTime isAnd encIn encBool)
    (hg : ComputableInPolyTime g encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => gateRow hash (k x) (Δ x) (labels x) (isAnd x) (g x) (a x)
      (b x) (i x)) encIn encBits := by
  polytime [gateRow]

/-! ### Evaluation -/

include hf in
/-- `Ev` runs in polynomial time. -/
private theorem evalWord_polyTime :
    ComputableInPolyTime (fun (F, X) => evalWord hash F X) (encProd encBits encBits) encBits := by
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool =>
      PointPermute.fnDecoder.decode p.1) (encProd encBits encBits) PointPermute.encFn :=
    PointPermute.fnDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst _ _)
  have hw := PointPermute.wireWidth_polyTime hdec.fst'.snd'.fst' hdec.fst'.snd'.snd'.snd'
  have hfin : ComputableInPolyTime (fun p : List (List Bool) × ℕ => (p.1.drop p.2).flatten)
      (encProd (encList encBits) encUnary) encBits := by polytime
  have hc : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (PointPermute.fnDecoder.decode p.1).1.2.1 + (PointPermute.fnDecoder.decode p.1).1.2.2.2 -
        (PointPermute.fnDecoder.decode p.1).1.2.2.1) (encProd encBits encBits) encUnary := by
    polytime
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encUnary encBits)) (encL := encList encUnary)
    (encB := encProd (encList encBits) encUnary) (encA := encUnary)
    (encIn := encProd encBits encBits)
    (step := fun par state g => evalGateCut hash par.1 par.2.1 par.2.2 state g)
    (par := fun p : List Bool × List Bool => ((PointPermute.fnDecoder.decode p.1).1.1,
      PointPermute.wireWidth (PointPermute.fnDecoder.decode p.1).1.2.1
        (PointPermute.fnDecoder.decode p.1).1.2.2.2, (PointPermute.fnDecoder.decode p.1).2))
    (list := fun p => List.range (PointPermute.fnDecoder.decode p.1).1.2.2.2)
    (init := fun p => (BitString.listRows (PointPermute.fnDecoder.decode p.1).1.2.1
      ((PointPermute.fnDecoder.decode p.1).1.1 + 2) p.2, 0))
    (by polytime) (by polytime) (by polytime [BitString.listRows, BitString.listRow])
    (evalGateCut_polyTime hf)
    (growth := fun p => 8 * ((PointPermute.fnDecoder.decode p.1).1.1 + 2) +
      2 * PointPermute.wireWidth (PointPermute.fnDecoder.decode p.1).1.2.1
        (PointPermute.fnDecoder.decode p.1).1.2.2.2 + 4)
    (by growth_poly) (fun _ _ _ _ => length_evalGateCut_le hash _ _ _ _ _)
  convert hfin.comp (hfold.fst'.prod hc) using 1
  funext p
  dsimp only [evalWord, Function.comp_def]
  refine congrArg (fun s : List (List Bool) × ℕ => (s.1.drop _).flatten)
    (foldl_evalGate_eq hash _ _ _ _ _ fun l hl => ?_)
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
  simp

/-! ### Bodies from gate data -/

/-- **A garbled function body from gate data** is computed in polynomial time when each row
reads only the number of its gate, the gate's AND bit and its own number, and is computed in
polynomial time from them. -/
theorem bodyWith_gateData_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    {gates : γ → List (ℕ × ℕ × List Bool)} {row : γ × ℕ × Bool × ℕ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hgates : ComputableInPolyTime gates encIn (encList (encProd encNat (encProd encNat encBits))))
    (hrow : ComputableInPolyTime row
      (encProd encIn (encProd encUnary (encProd encBool encUnary))) encBits) :
    ComputableInPolyTime (fun x => PointPermute.bodyWith (n x) (gates x).length 0
      (fun g => ((gates x).getD g (0, 0, [])).1) (fun g => ((gates x).getD g (0, 0, [])).2.1)
      (fun g _ _ i => row (x, g, ((gates x).getD g (0, 0, [])).2.2.getD 3 false, i))) encIn
      encBits := by
  have hgate : ComputableInPolyTime (fun p : γ × ℕ => (gates p.1).getD p.2 (0, 0, []))
      (encProd encIn encUnary) (encProd encNat (encProd encNat encBits)) := by polytime
  have hisAnd : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      ((gates p.1).getD p.2.1 (0, 0, [])).2.2.getD 3 false)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encBool :=
    (hgate.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.snd _ _).fst')).snd'.snd'.bitsGetDWithInput (.const 3) false
  exact PointPermute.bodyWith_polyTime
    (row := fun x g _ _ i => row (x, g, ((gates x).getD g (0, 0, [])).2.2.getD 3 false, i))
    hn (by polytime) (by polytime) hgate.fst' hgate.snd'.fst' (by polytime)

/-! ### Garbling -/

/-- The input `(1^k, f, r)` of the garbler. -/
private abbrev encGbInput : (ℕ × XorAndCircuit × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encXorAndCircuit encBits)

private theorem n_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → XorAndCircuit}
    (hf : ComputableInPolyTime f encIn encXorAndCircuit) :
    ComputableInPolyTime (fun x => (f x).circuit.n) encIn encUnary :=
  ((circuitData_polyTime.comp XorAndCircuit.val_polyTime).comp hf).fst'

private theorem m_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → XorAndCircuit}
    (hf : ComputableInPolyTime f encIn encXorAndCircuit) :
    ComputableInPolyTime (fun x => (f x).circuit.m) encIn encUnary :=
  ((circuitData_polyTime.comp XorAndCircuit.val_polyTime).comp hf).snd'.fst'

private theorem gateList_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → XorAndCircuit}
    (hf : ComputableInPolyTime f encIn encXorAndCircuit) :
    ComputableInPolyTime (fun x => (f x).circuit.gateList) encIn
      (encList (encProd encNat (encProd encNat encBits))) :=
  ((circuitData_polyTime.comp XorAndCircuit.val_polyTime).comp hf).snd'.snd'

private theorem q_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → XorAndCircuit}
    (hf : ComputableInPolyTime f encIn encXorAndCircuit) :
    ComputableInPolyTime (fun x => (f x).circuit.q) encIn encUnary := by
  simpa only [Function.comp_def, ConventionalCircuit.length_gateList] using
    (ComputableInPolyTime.length_list _).comp (gateList_polyTime hf)

private theorem offsetWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {coins : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => offsetWord (k x) (coins x)) encIn encBits := by
  polytime [offsetWord, BitString.listRow]

attribute [local fun_prop] n_polyTime m_polyTime gateList_polyTime q_polyTime offsetWord_polyTime

include hf in
/-- The garbler's zero labels are computed in polynomial time. -/
private theorem zeroWords_polyTime :
    ComputableInPolyTime (fun x : ℕ × XorAndCircuit × List Bool =>
      zeroWords hash x.1 x.2.1.circuit x.2.2 x.2.1.circuit.q) encGbInput (encList encBits) := by
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encUnary encBits))
    (encL := encList (encProd encNat (encProd encNat encBits))) (encB := encList encBits)
    (encA := encProd encNat (encProd encNat encBits)) (encIn := encGbInput)
    (step := fun par ws gate => zeroStep hash par.1 par.2.1 par.2.2 ws gate)
    (par := fun x => (x.1, x.2.1.circuit.n, offsetWord x.1 x.2.2))
    (list := fun x => x.2.1.circuit.gateList)
    (init := fun x => (List.range x.2.1.circuit.n).map (inputWord x.1 x.2.2))
    (by polytime) (by polytime) (by polytime [inputWord, BitString.listRow]) (zeroStep_polyTime hf)
    (growth := fun x => 2 * (x.1 + 2) + 1) (by growth_poly)
    (fun _ _ _ _ => by enc_len [zeroStep, encList_append, List.length_take])
  convert hfold using 1
  funext x
  rw [zeroWords_eq_foldl hash _ _ _ le_rfl,
    List.take_of_length_le (ConventionalCircuit.length_gateList _).le]

include hf in
/-- The garbled function is computed in polynomial time. -/
private theorem fnWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × XorAndCircuit × List Bool =>
      fnWord hash x.1 x.2.1.circuit x.2.2) encGbInput encBits := by
  have hZ := zeroWords_polyTime hf
  have hgate : ComputableInPolyTime (fun p : (ℕ × XorAndCircuit × List Bool) × ℕ =>
      p.1.2.1.circuit.gateList.getD p.2 (0, 0, [])) (encProd encGbInput encUnary)
      (encProd encNat (encProd encNat encBits)) := by polytime
  have hZ' := hZ.comp (ComputableInPolyTime.fst encGbInput
    (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
  have hisAnd : ComputableInPolyTime (fun p : (ℕ × XorAndCircuit × List Bool) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1.circuit.gateList.getD p.2.1 (0, 0, [])).2.2.getD 3 false)
      (encProd encGbInput (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
      encBool :=
    (hgate.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.snd _ _).fst')).snd'.snd'.bitsGetDWithInput (.const 3) false
  have henc : ComputableInPolyTime (fun y : (ℕ × ℕ × ℕ × ℕ) × List Bool => PointPermute.encFn y)
      PointPermute.encFn encBits := .of_eq fun _ => rfl
  simp only [fnWord_eq]
  refine henc.comp
    ((by polytime : ComputableInPolyTime _ encGbInput PointPermute.encHeader).prod ?_)
  exact PointPermute.bodyWith_polyTime (by polytime) (by polytime) (by polytime) hgate.fst'
    hgate.snd'.fst' (gateRow_polyTime hf (by polytime) (by polytime) hZ' hisAnd (by polytime)
      (by polytime) (by polytime) (by polytime))

/-- Encoding information `encInfoWord` is computed in polynomial time from the security
parameter, the input count `f.n`, and the coins. -/
theorem encInfoWord_polyTime_of {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {f : γ → ConventionalCircuit} {coins : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hn : ComputableInPolyTime (fun x => (f x).n) encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => encInfoWord (k x) (f x) (coins x)) encIn encBits := by
  have hrow : ComputableInPolyTime (fun p : γ × ℕ =>
      List.zipWith xor (inputWord (k p.1) (coins p.1) (p.2 / 2))
        (maskWord (k p.1) (offsetWord (k p.1) (coins p.1)) (p.2.testBit 0)))
      (encProd encIn encUnary) encBits := by
    polytime [inputWord, maskWord, BitString.listRow]
  have heq : (fun x => encInfoWord (k x) (f x) (coins x)) = fun x =>
      ((List.range (2 * (f x).n)).map fun j => List.zipWith xor (inputWord (k x) (coins x) (j / 2))
        (maskWord (k x) (offsetWord (k x) (coins x)) (j.testBit 0))).flatten :=
    funext fun x => by rw [encInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  exact ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.mapWithInput (by polytime) hrow)

include hf in
/-- The decoding information is computed in polynomial time. -/
private theorem decInfoWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × XorAndCircuit × List Bool =>
      decInfoWord hash x.1 x.2.1.circuit x.2.2) encGbInput encBits := by
  have hZ := (zeroWords_polyTime hf).comp (ComputableInPolyTime.fst encGbInput encUnary)
  have heq : (fun x : ℕ × XorAndCircuit × List Bool => decInfoWord hash x.1 x.2.1.circuit x.2.2) =
      fun x => (List.range x.2.1.circuit.m).map fun o => colourWord x.1
        ((zeroWords hash x.1 x.2.1.circuit x.2.2 x.2.1.circuit.q).getD
          (x.2.1.circuit.n + x.2.1.circuit.q - x.2.1.circuit.m + o) []) :=
    funext fun x => by rw [decInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  exact ComputableInPolyTime.mapToBitsWithInput (by polytime) (by polytime [colourWord])

include hf in
/-- The garbler runs in polynomial time. -/
private theorem gb_polyTime :
    ComputableInPolyTime (fun (k, f, coins) => (scheme hash).gb k f coins) encGbInput
      Scheme.encGarbled :=
  Scheme.encGarbled_mk_polyTime (fnWord_polyTime hf)
    (encInfoWord_polyTime_of (by polytime) (by polytime) (by polytime)) (decInfoWord_polyTime hf)

/-- The number of coins is computed in polynomial time. -/
private theorem coins_polyTime :
    ComputableInPolyTime (fun (k, f) => (scheme hash).coins k f)
      (encProd encUnary encXorAndCircuit) encUnary := by
  change ComputableInPolyTime (fun x : ℕ × XorAndCircuit => (x.1 + 1) + x.2.circuit.n * (x.1 + 2))
    (encProd encUnary encXorAndCircuit) encUnary
  polytime

include hf in
/-- **Half-gates garbling is efficient** for every hash family computed in polynomial time
(`CircularCorrelationRobust.polyTime` supplies `hf`): the length readers `n` and `m`, the number of
coins and the garbler on `(1^k, f, r)`, and `En`, `Ev`, `De` and `ev` on their encoded arguments,
run in polynomial time, for XOR–AND circuits encoded by `encXorAndCircuit`. -/
theorem scheme_isEfficient : (scheme hash).IsEfficient encXorAndCircuit where
  inLen := (circuitData_polyTime.comp XorAndCircuit.val_polyTime).fst'
  outLen := (circuitData_polyTime.comp XorAndCircuit.val_polyTime).snd'.fst'
  coins := coins_polyTime
  gb := gb_polyTime hf
  encode := projectiveEncode_polyTime
  evalGarbled := evalWord_polyTime hf
  decode := PointPermute.decodeWord_polyTime
  ev := evalCirc_polyTime.comp
    ((XorAndCircuit.val_polyTime.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

end HalfGates

end Cslib.Crypto.Garbling
