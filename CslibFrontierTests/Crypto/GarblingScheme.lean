/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR
import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for the abstract garbling-scheme framework

A trivial scheme on length-indexed bit strings is shown valid and well typed, an adversary with an
invalid query has advantage zero, a one-bit gate scheme with shape-only side information separates
`unitSideInfo` from `SideInfo.circ` on a valid `prv.ind` query, its inverters are verified, and the
reductions between indistinguishability and simulation security (`prv` and `obv`) are instantiated.
`prv.sim` with one simulator for every adversary (`Scheme.PrvSimSecureUniversal`) holds for the
trivial scheme, whose output is its input, and fails for `leakyScheme`, which garbles a function
with no output but whose garbled input is the input: an adversary that queries a uniform bit and
compares it with the first bit of `X` wins every real run and half of the simulated ones, whatever
the simulator. Importing both `CslibFrontier.Crypto.Primitives.Garbling.Basic` and
`CslibFrontier.Crypto.Primitives.Garbling.Foundations` also checks that the point-and-permute
circuit garbling API and the abstract BHR12 framework coexist without namespace collisions.
The final section runs executable `#guard` regressions for `Cslib.Circuits.wireTable`,
`Cslib.Circuits.Circuit.Topology.instDecidableIsOrdered`, and the materialized
`Garbling.evaluate`, `Garbling.evaluateVec`, `Garbling.Garbled.run`, `Garbling.Garbled.runVec`,
`FreeXOR.propagate`, `FreeXOR.propagateVec`, `FreeXOR.evaluate`, `FreeXOR.evaluateVec`,
`FreeXOR.Garbled.run`, `FreeXOR.Garbled.runVec`, `FreeXOR.View.run`, and `FreeXOR.View.runVec`
implementations on 7-, 21-, 32-, and 64-gate chains (including multi-output circuits and a
forward-dependency unordered topology fallback that genuinely separates synchronous rounds from a
single pass) beyond the former exponential timeouts.
-/

namespace CslibFrontierTests.Crypto.GarblingScheme

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability
open scoped NNReal

/-- The scheme on bit strings of a given length that garbles nothing: `ev` is the identity, the
garbled function and the encoding information are empty, and the decoding information records the
output length. -/
def identityScheme : Scheme ℕ :=
  ⟨id, id, id, fun _ x => x, fun _ _ _ _ => 0, fun _ n _ => ⟨[], [], List.replicate n false⟩,
    fun _ x => x, fun _ x => x, fun d y => if y.length = d.length then some y else none⟩

theorem eq_of_mem_support_identityScheme {k n : ℕ} {g : Scheme.Garbled}
    (hg : g ∈ (ProbComp.eval (identityScheme.garble k n)).support) :
    g = ⟨[], [], List.replicate n false⟩ := by
  obtain ⟨coins, -, rfl⟩ := identityScheme.mem_support_eval_garble_iff.mp hg
  rfl

theorem identityScheme_isValid : identityScheme.IsValid where
  length _ _ _ _ h _ hg _ hg' := by
    obtain ⟨hn, -, -⟩ := h; cases hn
    rw [eq_of_mem_support_identityScheme hg, eq_of_mem_support_identityScheme hg']
    exact ⟨rfl, rfl, rfl⟩
  nonDegenerate _ _ _ _ h _ _ := by obtain ⟨hn, -, -⟩ := h; cases hn; exact ⟨rfl, rfl⟩
  correct _ _ n x hx g hg := by
    have hx' : x.length = n := hx
    rw [eq_of_mem_support_identityScheme hg]
    change (if x.length = (List.replicate n false).length then some x else none) = some x
    simp [hx']

theorem identityScheme_wellTyped : identityScheme.WellTyped :=
  ⟨fun _ _ hx => hx, fun _ _ n g hg Y y hy => by
    rw [eq_of_mem_support_identityScheme hg] at hy
    change y ∈ (if Y.length = (List.replicate n false).length then some Y else none) at hy
    rw [List.length_replicate] at hy
    split_ifs at hy with h
    · exact Option.mem_some_iff.mp hy ▸ h
    · simp at hy⟩

example : identityScheme.decode [false, false] [true] = none := by decide

/-- An adversary asking for a function with one input on empty inputs. -/
def invalidAdversary : PrvIndAdversary ℕ Unit :=
  ⟨fun _ => pure (⟨⟨1, []⟩, ⟨1, []⟩⟩, ()), fun _ _ => pure true⟩

theorem prvIndAdvantage_invalidAdversary (k : ℕ) :
    Experiment.advantage
      (prvIndExperiment identityScheme (SideInfo.circ identityScheme) k invalidAdversary false)
      (prvIndExperiment identityScheme (SideInfo.circ identityScheme) k invalidAdversary true) =
        0 := by
  refine prvIndAdvantage_eq_zero_of_invalid _ _ _ _ fun pair st hmem => ?_
  simp only [invalidAdversary, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hmem
  obtain ⟨rfl, -⟩ := hmem
  decide

/-- A scheme over `Bool` (`false` = identity gate, `true` = negation gate on one-bit inputs). -/
def gateScheme : Scheme Bool :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun b x => x.map (fun bit => bit ^^ b),
    fun _ _ _ _ => 0, fun _ b _ => ⟨[b], [], [false]⟩, fun _ x => x,
    fun F x => x.map (fun bit => bit ^^ F.headD false),
    fun d y => if y.length = d.length then some y else none⟩

/-- Side information that reveals only the unit shape `(1, 1, 1)` and hides the gate bit. -/
def unitSideInfo : SideInfo Bool Unit := ⟨fun _ => (), fun _ => 1, fun _ => 1, fun _ => 1⟩

theorem unitSideInfo_compatible : unitSideInfo.Compatible gateScheme := fun _ => ⟨rfl, rfl, rfl⟩

/-- The constant inverter returning the identity gate `false`. -/
def invertUnit : Unit → Bool := fun _ => false

/-- The `ev`-inverter returning the query of the identity gate `false` on the target output `y`. -/
def evInvertUnit : Unit → List Bool → Query Bool := fun _ y => ⟨false, y⟩

theorem unitSideInfo_isInverter : unitSideInfo.IsInverter invertUnit := fun _ => rfl

theorem unitSideInfo_isEvInverter : unitSideInfo.IsEvInverter gateScheme evInvertUnit :=
  fun _ _ hx =>
    ⟨rfl, by simpa [gateScheme, evInvertUnit] using hx, by simp [gateScheme, evInvertUnit]⟩

example : prvIndValid gateScheme unitSideInfo ⟨⟨false, [true]⟩, ⟨true, [false]⟩⟩ := by decide

example :
    ¬ prvIndValid gateScheme (SideInfo.circ gateScheme) ⟨⟨false, [true]⟩, ⟨true, [false]⟩⟩ := by
  decide

/-! ### `prv.sim` with one simulator for every adversary -/

section Universal

open Turing.MultiTapeTM Probability

/-- The simulator for the trivial scheme: the output as the garbled input, with an empty garbled
function and decoding information of the output's length. -/
noncomputable def identitySim : ℕ → PrvSimulator ℕ :=
  fun _ y _ => pure ⟨[], y, List.replicate y.length false⟩

/-- **The trivial scheme satisfies `prv.sim` with one simulator**: its output is its input, so
`identitySim` writes the real view exactly. -/
theorem prvSimSecureUniversal_identityScheme :
    identityScheme.PrvSimSecureUniversal (SideInfo.circ identityScheme) encUnary encUnary := by
  refine ⟨identitySim, ?_, fun σ encσ B _ => ?_⟩
  · have h : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ =>
        (⟨[], p.2.1, List.replicate p.2.1.length false⟩ : PrvView))
        (encProd encUnary (encProd encBits encUnary)) encPrvView := by
      polytime
    exact h.isPPTOn.congr fun ⟨_, _, _⟩ => rfl
  · refine negligible_of_eventually_le negligible_zero (Filter.Eventually.of_forall fun k => ?_)
    have heq : ProbComp.eval (prvSimExperiment identityScheme (SideInfo.circ identityScheme) k
        (identitySim k) (B k) false) =
        ProbComp.eval (prvSimExperiment identityScheme (SideInfo.circ identityScheme) k
          (identitySim k) (B k) true) := by
      simp only [prvSimExperiment, ProbComp.eval_bind, Bool.false_eq_true, ↓reduceIte]
      refine congrArg _ (funext fun p => ?_)
      by_cases hp : p.1.input.length = identityScheme.inLen p.1.fn
      · simp [hp, identitySim, Scheme.prvView, Scheme.garble, identityScheme]
      · simp only [hp, ↓reduceIte]
    simp only [Experiment.advantage, heq, Game.advantage_self]
    exact le_rfl

/-- A garbling scheme of functions with no output whose garbled input is the input itself: the
function `n` takes `n` bits and returns the empty word, and `En(e, x) = x`. It is correct. -/
def leakyScheme : Scheme ℕ where
  inLen := id
  outLen _ := 0
  size := id
  ev _ _ := []
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ _ := []
  decode _ _ := some []

theorem leakyScheme_correct : leakyScheme.Correct := fun _ _ _ _ _ _ _ => rfl

/-- The adversary against `leakyScheme`: query a uniform one-bit input of the function `1`, keep
it, and compare its bit with the first bit of the garbled input. -/
noncomputable def bitGuesser : ℕ → PrvSimAdversary ℕ (List Bool) := fun _ =>
  { choose := fun _ => do
      let w ← BitString.sampleList 1
      return (⟨1, w⟩, w)
    guess := fun w V => pure ((V.getD ⟨[], [], []⟩).input.getD 0 false == w.getD 0 false) }

theorem isPPT_bitGuesser :
    TwoStage.IsPPT encUnit (encQuery ℕ encUnary) (encSilentOption encPrvView) encBool encBits
      bitGuesser where
  choose := by
    have h : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool => ((⟨1, p.2⟩ : Query ℕ), p.2))
        (encProd (encProd encUnary encUnit) encBits) (encProd (encQuery ℕ encUnary) encBits) := by
      polytime
    refine (IsPPTOn.of_seeded (count := fun _ : ℕ × Unit => 1) (.const 1) h).congr fun x => ?_
    simp only [bitGuesser, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm
  guess := by
    have hX : ComputableInPolyTime (fun p : ℕ × List Bool × Option PrvView =>
        (p.2.2.getD ⟨[], [], []⟩).input.getD 0 false)
        (encProd encUnary (encProd encBits (encSilentOption encPrvView))) encBool := by
      fun_prop
    have hw : ComputableInPolyTime (fun p : ℕ × List Bool × Option PrvView => p.2.1.getD 0 false)
        (encProd encUnary (encProd encBits (encSilentOption encPrvView))) encBool := by
      fun_prop
    exact ((ComputableInPolyTime.of_finite fun q : Bool × Bool => q.1 == q.2).comp
      (hX.prod hw)).isPPTOn.congr fun ⟨_, _, _⟩ => rfl

/-- Against every simulator, `bitGuesser` has `prv.sim` advantage `1 / 2`: it wins every real run,
and the simulated garbled input does not depend on the uniform bit. -/
theorem prvSimAdvantage_bitGuesser (S : PrvSimulator ℕ) (k : ℕ) :
    (Experiment.advantage
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) false)
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) true) : ℝ) =
        1 / 2 := by
  have hsample : ProbComp.eval (BitString.sampleList 1) =
      (PMF.uniformOfFintype Bool).bind fun b => PMF.pure [b] := by
    rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
    simp only [PMF.pure_map]
  have hreal : ProbComp.eval
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) true) =
        PMF.pure true := by
    simp only [prvSimExperiment, bitGuesser, bind_pure_comp, List.getD_eq_getElem?_getD,
      leakyScheme, id_eq, ↓reduceIte, Scheme.prvView, Scheme.garble, Functor.map_map,
      Option.getD_some, Option.getD_none, List.length_nil, lt_self_iff_false, not_false_eq_true,
      getElem?_neg, Bool.false_beq, bind_map_left, BEq.rfl, ProbComp.eval_bind, hsample,
      PMF.bind_bind, PMF.pure_bind, List.length_cons, zero_add, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.bind_const]
    exact PMF.map_const _ _
  have hsim : ProbComp.eval
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) false) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          ((ProbComp.eval (S [] 1)).map fun V => V.input.getD 0 false).map (· == b) := by
    simp [prvSimExperiment, bitGuesser, leakyScheme, hsample, PMF.map_comp, Function.comp_def,
      SideInfo.circ]
  rw [Experiment.advantage, hreal, hsim, Game.advantage_comm,
    Game.coe_advantage_pure_true_left]
  have h := Game.succProbability_uniform_bool_beq
    (fun _ => (ProbComp.eval (S [] 1)).map fun V => V.input.getD 0 false)
  rw [Game.coe_succProbability] at h
  rw [h]
  ring

/-- **`leakyScheme` is not `prv.sim` secure with one simulator**, with the function as side
information: the notion is not trivial. -/
theorem not_prvSimSecureUniversal_leakyScheme :
    ¬ leakyScheme.PrvSimSecureUniversal (SideInfo.circ leakyScheme) encUnary encUnary := by
  rintro ⟨S, -, h⟩
  refine not_negligible_of_eventually_ge (c := 1 / 2) (by norm_num) (Filter.Eventually.of_forall
    fun k => ?_) (h _ encBits bitGuesser isPPT_bitGuesser)
  rw [← NNReal.coe_le_coe, prvSimAdvantage_bitGuesser]
  norm_num

end Universal

/-! ### Executable materialized wire-table regressions -/

section MaterializedEvalTests

open Cslib.Circuits

private def chainTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if g.val = 0 then .input ⟨k.val, k.isLt⟩
    else .gate ⟨g.val - 1, by omega⟩
  outputs _ :=
    if h : 0 < s then .gate ⟨s - 1, Nat.sub_lt h (by decide)⟩ else .input 0

private def unorderedChainTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if h : g.val + 1 < s then
      if k.val = 0 then .gate ⟨g.val + 1, h⟩ else .input 0
    else .input ⟨k.val, k.isLt⟩
  outputs _ :=
    if h : 0 < s then .gate ⟨0, h⟩ else .input 0

private def forwardMatchOrderedTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if g.val = 0 then .input ⟨k.val, k.isLt⟩
    else if k.val = 0 then .gate ⟨g.val - 1, by omega⟩ else .input 0
  outputs _ :=
    if h : 0 < s then .gate ⟨s - 1, Nat.sub_lt h (by decide)⟩ else .input 0

private def multiOutChainTopology (m s : ℕ) : Circuit.Topology 2 m s where
  arity _ := 2
  wires g k :=
    if g.val = 0 then .input ⟨k.val, k.isLt⟩
    else if k.val = 0 then .gate ⟨g.val - 1, by omega⟩ else .input 1
  outputs o :=
    if h : 0 < s then .gate ⟨o.val % s, Nat.mod_lt _ h⟩
    else .input ⟨o.val % 2, Nat.mod_lt _ (by decide)⟩

private def toyMaskF (k : ZMod 2) (t : ℕ) : ZMod 2 × Bool :=
  (k + (t : ZMod 2), (t % 2 == 1) ^^ (k == 1))

private def chainSlotTweak {m s : ℕ} (τ : Circuit.Topology 2 m s) (g : Fin s)
    (cols : Fin (τ.arity g) → Bool) (k : Fin (τ.arity g)) : ℕ :=
  g.val * 8 +
    (if h0 : 0 < τ.arity g then if cols ⟨0, h0⟩ then 2 else 0 else 0) +
    (if h1 : 1 < τ.arity g then if cols ⟨1, h1⟩ then 4 else 0 else 0) + k.val

private def toyWireKey {s : ℕ} : Wire 2 s × Bool → ZMod 2
  | (_, c) => if c then 1 else 0

private def xorGarbleTable {m s : ℕ} (τ : Circuit.Topology 2 m s) (tw : Slot τ → ℕ) :
    Row τ → ZMod 2 × Bool := fun r =>
  let c0 := if h0 : 0 < τ.arity r.1 then r.2 ⟨0, h0⟩ else false
  let c1 := if h1 : 1 < τ.arity r.1 then r.2 ⟨1, h1⟩ else false
  let outBit := c0 ^^ c1
  (toyWireKey (.gate r.1, outBit), outBit) + rowMask τ toyMaskF tw toyWireKey r

private def checkMaterializedGarblingSuite (chainSizes : List ℕ) (unord : ℕ)
    (multiOutCases : List (ℕ × ℕ)) : Bool :=
  let checkUnorderedForwardChain (u : ℕ) : Bool :=
    let τOrd := forwardMatchOrderedTopology u
    let τUnord := unorderedChainTopology u
    let twOrd : Slot τOrd → ℕ := fun sl => chainSlotTweak τOrd sl.1.1 sl.1.2 sl.2
    let twUnord : Slot τUnord → ℕ := fun sl =>
      chainSlotTweak τUnord ⟨u - 1 - sl.1.1.val, by have := sl.1.1.isLt; omega⟩ sl.1.2 sl.2
    let tableOrd := xorGarbleTable τOrd twOrd
    let tableUnord := xorGarbleTable τUnord twUnord
    let enc : Fin 2 → Bool → ZMod 2 × Bool := fun _ b => (if b then 1 else 0, b)
    let basicGOrd : Cslib.Crypto.Garbling.Garbled τOrd (ZMod 2) := ⟨tableOrd, enc, fun _ => false⟩
    let basicGUnord : Cslib.Crypto.Garbling.Garbled τUnord (ZMod 2) :=
      ⟨tableUnord, enc, fun _ => false⟩
    let xTrue : Fin 2 → Bool := fun i => i.val == 1
    let xFalse : Fin 2 → Bool := fun _ => false
    let evUnordTrue := Cslib.Crypto.Garbling.evaluate τUnord toyMaskF twUnord tableUnord
      (encode enc xTrue) 0
    let evUnordFalse := Cslib.Crypto.Garbling.evaluate τUnord toyMaskF twUnord tableUnord
      (encode enc xFalse) 0
    let evOrdTrue := Cslib.Crypto.Garbling.evaluate τOrd toyMaskF twOrd tableOrd
      (encode enc xTrue) 0
    -- On `xTrue = ![false, true]`, a single forward pass reads `init = (0, false)` for `.gate 1`
    -- at `.gate 0` and produces `(0, false)`, whereas `u` synchronous rounds propagate `(1, true)`
    -- from `.gate (u - 1)` down to `.gate 0`.
    decide τOrd.IsOrdered &&
      !decide τUnord.IsOrdered &&
      evUnordTrue == ((1 : ZMod 2), true) &&
      evUnordFalse == ((0 : ZMod 2), false) &&
      evOrdTrue == evUnordTrue &&
      (Cslib.Crypto.Garbling.evaluateVec τUnord toyMaskF twUnord tableUnord
        (encode enc xTrue)).toList == [((1 : ZMod 2), true)] &&
      basicGUnord.run toyMaskF twUnord xTrue 0 == true &&
      basicGUnord.run toyMaskF twUnord xFalse 0 == false &&
      basicGOrd.run toyMaskF twOrd xTrue 0 == basicGUnord.run toyMaskF twUnord xTrue 0 &&
      (basicGUnord.runVec toyMaskF twUnord xTrue).toList == [true]
  let checkMultiOutputSharing (m s : ℕ) : Bool :=
    let τ := multiOutChainTopology m s
    let tw : Slot τ → ℕ := fun sl => chainSlotTweak τ sl.1.1 sl.1.2 sl.2
    let table := xorGarbleTable τ tw
    let encPerm : Fin 2 → Bool → ZMod 2 × Bool := fun _ b => (if b then 1 else 0, b)
    let dec : Fin m → Bool := fun o => o.val % 3 == 1
    let x : Fin 2 → Bool := fun i => i.val == 1
    let X := encode encPerm x
    let G : Cslib.Crypto.Garbling.Garbled τ (ZMod 2) := ⟨table, encPerm, dec⟩
    let evVec := Cslib.Crypto.Garbling.evaluateVec τ toyMaskF tw table X
    let runVec := G.runVec toyMaskF tw x
    let freeAll : Fin s → Bool := fun _ => true
    let freeAlt : Fin s → Bool := fun g => g.val % 2 == 1
    let base : Wire 2 s → ZMod 2 × Bool := fun
      | .input i => (if i.val == 1 then 1 else 0, i.val == 1)
      | .gate g => ((g.val % 2 : ℕ), g.val % 3 == 1)
    let propVec := FreeXOR.propagateVec τ freeAlt base
    let fxGFree : FreeXOR.Garbled τ freeAll (ZMod 2) := ⟨fun _ => (0, false), encPerm, dec⟩
    let fxEvVec := FreeXOR.evaluateVec τ freeAll toyMaskF (fun _ => 0) (fun _ => (0, false)) X
    let fxRunVec := fxGFree.runVec toyMaskF (fun _ => 0) x
    let fxViewVec := (fxGFree.view x).runVec toyMaskF (fun _ => 0)
    -- Under `x = ![false, true]`, gate `g` computes `(g + 1)`-fold XOR of `true` (`g % 2 == 0`).
    let expectedOutBit (o : Fin m) : Bool :=
      if 0 < s then (o.val % s) % 2 == 0 else o.val % 2 == 1
    (List.finRange m).all (fun o =>
      let b := expectedOutBit o
      let lbl : ZMod 2 × Bool := (if b then 1 else 0, b)
      evVec[o.val] == lbl &&
        runVec[o.val] == (b + dec o) &&
        fxEvVec[o.val] == lbl &&
        fxRunVec[o.val] == (b + dec o) &&
        fxViewVec[o.val] == (b + dec o)) &&
      (List.finRange s).all (fun g =>
        propVec[(Wire.gate g : Wire 2 s).toNat]'(Wire.gate g : Wire 2 s).toNat_lt ==
          FreeXOR.propagate τ freeAlt base (.gate g))
  let checkChain (s : ℕ) : Bool :=
    let τ := chainTopology s
    let tw : Slot τ → ℕ := fun sl => chainSlotTweak τ sl.1.1 sl.1.2 sl.2
    let table : Row τ → ZMod 2 × Bool := fun r =>
      ((r.1.val : ZMod 2), r.2 ⟨0, Nat.zero_lt_two⟩ ^^ r.2 ⟨1, Nat.one_lt_two⟩)
    let X : Fin 2 → ZMod 2 × Bool := fun i => ((i.val : ZMod 2), i.val == 1)
    let x : Fin 2 → Bool := fun i => i.val == 1
    let enc : Fin 2 → Bool → ZMod 2 × Bool := fun i b => ((i.val : ZMod 2), b)
    let out := Cslib.Crypto.Garbling.evaluate τ toyMaskF tw table X 0
    let basicG : Cslib.Crypto.Garbling.Garbled τ (ZMod 2) := ⟨table, enc, fun _ => true⟩
    let basicRun := basicG.run toyMaskF tw x 0
    let stepRef (g : ℕ) (prev : ZMod 2 × Bool) : ZMod 2 × Bool :=
      let c0 := prev.2
      let k0 := prev.1
      let t0 := g * 8 + (if c0 then 6 else 0)
      let t1 := t0 + 1
      ((g : ZMod 2), false) - (toyMaskF k0 t0 + toyMaskF k0 t1)
    let ref := match s with
      | 0 => X 0
      | s' + 1 =>
        let g0 := ((0 : ZMod 2), true) - (toyMaskF 0 4 + toyMaskF 1 5)
        (List.range s').foldl (fun acc j => stepRef (j + 1) acc) g0
    let freeAll : Fin s → Bool := fun _ => true
    let freeNone : Fin s → Bool := fun _ => false
    let freeAlt : Fin s → Bool := fun g => g.val % 2 == 1
    let base : Wire 2 s → ZMod 2 × Bool := fun
      | .input i => ((i.val : ZMod 2), i.val == 1)
      | .gate g => ((g.val : ZMod 2), g.val % 3 == 1)
    let WAll := FreeXOR.propagateVec τ freeAll base
    let WAlt := FreeXOR.propagateVec τ freeAlt base
    let twNone : FreeXOR.GarbledSlot τ freeNone → ℕ := fun sl =>
      chainSlotTweak τ sl.1.1.val sl.1.2 sl.2
    let tableNone : FreeXOR.GarbledRow τ freeNone → ZMod 2 × Bool := fun r =>
      ((r.1.val.val : ZMod 2), r.2 ⟨0, Nat.zero_lt_two⟩ ^^ r.2 ⟨1, Nat.one_lt_two⟩)
    let evNone := FreeXOR.evaluate τ freeNone toyMaskF twNone tableNone X 0
    let evFree := FreeXOR.evaluate τ freeAll toyMaskF (fun _ => 0) (fun _ => (0, false)) X 0
    let fxGNone : FreeXOR.Garbled τ freeNone (ZMod 2) := ⟨tableNone, enc, fun _ => true⟩
    let fxGFree : FreeXOR.Garbled τ freeAll (ZMod 2) := ⟨fun _ => (0, false), enc, fun _ => true⟩
    let fxRunNone := fxGNone.run toyMaskF twNone x 0
    let fxRunFree := fxGFree.run toyMaskF (fun _ => 0) x 0
    let expectedAll : ZMod 2 × Bool := if s == 1 then (1, true) else (0, false)
    let expectedAlt : ZMod 2 × Bool :=
      if h : 0 < s then
        if (s - 1) % 2 == 1 then (0, false) else base (.gate ⟨s - 1, Nat.sub_lt h (by decide)⟩)
      else base (.input 0)
    decide τ.IsOrdered &&
      out == ref &&
      basicRun == (out.2 + true) &&
      (basicG.runVec toyMaskF tw x).toList == [basicRun] &&
      WAll[(τ.outputs 0).toNat]'(τ.outputs 0).toNat_lt == expectedAll &&
      WAlt[(τ.outputs 0).toNat]'(τ.outputs 0).toNat_lt == expectedAlt &&
      evNone == out &&
      evFree == expectedAll &&
      fxRunNone == (out.2 + true) &&
      (fxGNone.runVec toyMaskF twNone x).toList == [fxRunNone] &&
      (fxGNone.view x).run toyMaskF twNone 0 == fxRunNone &&
      ((fxGNone.view x).runVec toyMaskF twNone).toList == [fxRunNone] &&
      fxRunFree == (expectedAll.2 + true) &&
      (fxGFree.runVec toyMaskF (fun _ => 0) x).toList == [fxRunFree]
  let checkNullaryLocalWireTable (s : ℕ) : Bool :=
    let τ : Circuit.Topology 1 1 s :=
      { arity := fun _ => 0, wires := fun _ k => k.elim0, outputs := fun _ => .input 0 }
    let step : (Wire 1 s → ℕ) → Wire 1 s → ℕ
      | _, .input _ => 1
      | f, .gate g => (List.finRange (1 + g.val)).foldl
          (fun acc i => acc + f (Wire.ofNat i.val (by omega))) 0
    let tbl := wireTable τ step 0
    decide τ.IsOrdered &&
      (List.finRange s).all fun g =>
        tbl[(Wire.gate g : Wire 1 s).toNat]'(Wire.gate g : Wire 1 s).toNat_lt == 2 ^ g.val
  chainSizes.all checkChain &&
    checkUnorderedForwardChain unord &&
    checkNullaryLocalWireTable 8 &&
    multiOutCases.all fun (m, s) => checkMultiOutputSharing m s

set_option linter.hashCommand false in
#guard checkMaterializedGarblingSuite [0, 7, 21, 32, 64] 12 [(0, 16), (16, 0), (16, 64)]

end MaterializedEvalTests

section
set_option linter.hashCommand false

/--
info: 'CslibFrontierTests.Crypto.GarblingScheme.unitSideInfo_isEvInverter' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unitSideInfo_isEvInverter

/-- info: 'Cslib.Crypto.Garbling.SideInfo.circ_isInverter' does not depend on any axioms -/
#guard_msgs in
#print axioms SideInfo.circ_isInverter

end

end CslibFrontierTests.Crypto.GarblingScheme
