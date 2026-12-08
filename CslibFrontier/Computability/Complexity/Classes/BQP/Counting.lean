/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# `BQP ⊆ AWPP ⊆ PP`

The acceptance probability of a uniform family of Hadamard–Toffoli circuits is a gap function
divided by a power of two, `acceptGap / 2^h` (`Cslib.Quantum.acceptProb_eq_acceptGap`). Here both
are computed classically. The path simulation `Cslib.Quantum.pathStep` runs in polynomial time
(`Cslib.Quantum.computableInPolyTime_pathStep`), so the acceptance gap is a sum, over pairs of
polynomially long paths, of a polynomial-time integer, which is a `GapP` function; the number `h`
of Hadamard gates is computed in unary. Fenner's characterization of AWPP
(`Cslib.Complexity.AWPP`) then gives `BQP ⊆ AWPP` (`Cslib.Complexity.BQP_subset_AWPP`), and
`AWPP ⊆ PP` gives `BQP ⊆ PP` (`Cslib.Complexity.BQP_subset_PP`). With `PP ⊆ PSPACE`
(`Cslib.Complexity.PP_subset_PSPACE`) this gives `BQP ⊆ PSPACE`
(`Cslib.Complexity.BQP_subset_PSPACE`).

`BQP ⊆ PP` is due to Adleman, DeMarrais and Huang
[Adleman, DeMarrais, Huang][AdlemanDeMarraisHuang1997]. `BQP ⊆ AWPP` is Theorem 3.1 of
[Fortnow, Rogers][FortnowRogers1999], proved there through Lemma 3.2: the acceptance probability of
a quantum Turing machine running for `t` steps, with amplitudes in `{0, ±3/5, ±4/5, ±1}`, is a GapP
function divided by `5^{2t}`. For circuits over the Hadamard and Toffoli gates the denominator is
`2^h` instead. Fortnow and Rogers work with quantum Turing machines; this file works with the
uniform circuit families of `Cslib.Complexity.BQP`.

## Main results

* `Cslib.Quantum.computableInPolyTime_pathStep`,
  `Cslib.Quantum.computableInPolyTime_foldl_pathStep`: the path simulation runs in polynomial
  time.
* `Cslib.Complexity.onesPairGap_mem_GapP`: acceptance overlaps of polynomial-time gate codes
  and registers are `GapP`.
* `Cslib.Complexity.acceptGap_mem_GapP`: the acceptance gap of a uniform family is `GapP`.
* `Cslib.Complexity.BQP_subset_AWPP`, `Cslib.Complexity.BQP_subset_PP`,
  `Cslib.Complexity.BQP_subset_PSPACE`.

## References

* [L. Adleman, J. DeMarrais, M.-D. Huang, *Quantum computability*][AdlemanDeMarraisHuang1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003]
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

/-- Quantum path-simulation state `(reg, path, phase)`. -/
private structure PathState where
  /-- Current qubit register bitstring. -/
  reg : List Bool
  /-- Remaining unread Hadamard path bits. -/
  path : List Bool
  /-- Accumulated sign bit (`true` for `-1`). -/
  phase : Bool

/-- Encoding of `PathState` matching `encProd encBits (encProd encBits encBool)`. -/
private enc_structure encPathState : PathState where
  reg : encBits, path : encBits, phase : encBool

/-- Unpacked Hadamard/Toffoli gate code `(isHadamard, target, controls)`. -/
private structure GateFields where
  /-- Whether this gate is a Hadamard (`true`) or Toffoli (`false`) gate. -/
  isHadamard : Bool
  /-- Target wire index (unary). -/
  target : ℕ
  /-- Control wire indices (unary list). -/
  controls : List ℕ

/-- Encoding of `GateFields` matching `encGateCode`. -/
private enc_structure encGateFields : GateFields where
  isHadamard : encBool, target : encUnary, controls : (encList encUnary)

/-- Input `(state, gate)` to one path simulation step. -/
private structure PathStepIn where
  /-- Current simulation state. -/
  state : PathState
  /-- Next gate to apply. -/
  gate : GateFields

/-- Encoding of `PathStepIn` matching
`encProd (encProd encBits (encProd encBits encBool)) encGateCode`. -/
private enc_structure encPathStepIn : PathStepIn where
  state : encPathState, gate : encGateFields

/-- One simulation step on `PathState` and `GateFields`, written with polynomial-time list
operations. -/
private def pathStepStruct (st : PathState) (g : GateFields) : PathState :=
  if g.isHadamard then
    ⟨if g.target < st.reg.length then
        st.reg.take g.target ++ st.path.headD false :: st.reg.drop (g.target + 1) else st.reg,
      st.path.tail, st.phase ^^ (st.reg.getD g.target false && st.path.headD false)⟩
  else
    ⟨if g.target < st.reg.length then
        st.reg.take g.target ++
          (st.reg.getD g.target false ^^ g.controls.all fun c => st.reg.getD c false) ::
            st.reg.drop (g.target + 1) else st.reg,
      st.path, st.phase⟩

private theorem pathStep_eq_struct (st : List Bool × List Bool × Bool) (g : GateCode) :
    let r := pathStepStruct ⟨st.1, st.2.1, st.2.2⟩ ⟨g.1, g.2.1, g.2.2⟩
    pathStep st g = (r.reg, r.path, r.phase) := by
  obtain ⟨s, π, σ⟩ := st
  obtain ⟨_ | _, t, cs⟩ := g <;>
    simp only [pathStep, pathStepStruct, List.set_eq_take_append_cons_drop] <;> rfl

private theorem computableInPolyTime_pathStep_struct :
    ComputableInPolyTime (fun p : PathStepIn => pathStepStruct p.state p.gate)
      encPathStepIn encPathState := by
  polytime [pathStepStruct]

/-- **The path simulation step runs in polynomial time**, with the register and the unread path
as raw bit strings. -/
theorem computableInPolyTime_pathStep :
    ComputableInPolyTime (fun p : (List Bool × List Bool × Bool) × GateCode => pathStep p.1 p.2)
      (encProd (encProd encBits (encProd encBits encBool)) encGateCode)
      (encProd encBits (encProd encBits encBool)) := by
  have h := computableInPolyTime_pathStep_struct.comp
    (by fun_prop : ComputableInPolyTime
      (fun p : (List Bool × List Bool × Bool) × GateCode =>
        (⟨⟨p.1.1, p.1.2.1, p.1.2.2⟩, ⟨p.2.1, p.2.2.1, p.2.2.2⟩⟩ : PathStepIn))
      (encProd (encProd encBits (encProd encBits encBool)) encGateCode) encPathStepIn)
  exact h.of_enc_eq fun p => by
    rw [pathStep_eq_struct]
    rfl

/-- A simulation step never lengthens the encoded state. -/
private theorem length_encProd_pathStep (st : List Bool × List Bool × Bool) (g : GateCode) :
    (encProd encBits (encProd encBits encBool) (pathStep st g)).length ≤
      (encProd encBits (encProd encBits encBool) st).length + 0 := by
  obtain ⟨s, π, σ⟩ := st
  obtain ⟨_ | _, t, cs⟩ := g <;> simp [pathStep]

/-- **The path simulation runs in polynomial time** on computed gate codes and initial states. -/
theorem computableInPolyTime_foldl_pathStep {γ : Type} {encIn : γ ↪ List Bool}
    {gs : γ → List GateCode} {init : γ → List Bool × List Bool × Bool}
    (hgs : ComputableInPolyTime gs encIn (encList encGateCode))
    (hinit : ComputableInPolyTime init encIn (encProd encBits (encProd encBits encBool))) :
    ComputableInPolyTime (fun c => (gs c).foldl pathStep (init c)) encIn
      (encProd encBits (encProd encBits encBool)) :=
  ComputableInPolyTime.foldl_of_bounded_growth hgs hinit computableInPolyTime_pathStep
    length_encProd_pathStep

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- Instance paired with the first Hadamard path bitstring. -/
private structure PathPairPrefix (α : Type) where
  /-- Input instance. -/
  inst : α
  /-- First Hadamard path bitstring. -/
  path₁ : List Bool

/-- Encoding of `PathPairPrefix α` matching `encProd enc encBits`. -/
private enc_structure encPathPairPrefix (α : Type) (enc : α ↪ List Bool) :
    PathPairPrefix α where
  inst : enc, path₁ : encBits

/-- Input `(left, path₂)` for evaluating an acceptance-overlap summand over path pairs. -/
private structure PathPairIn (α : Type) where
  /-- Instance and first Hadamard path. -/
  left : PathPairPrefix α
  /-- Second Hadamard path bitstring. -/
  path₂ : List Bool

/-- Encoding of `PathPairIn α` matching `encProd (encProd enc encBits) encBits`. -/
private enc_structure encPathPairIn (α : Type) (enc : α ↪ List Bool) : PathPairIn α where
  left : (encPathPairPrefix α enc), path₂ : encBits

variable {α : Type} {enc : α ↪ List Bool}

/-- **Acceptance overlaps are `GapP` functions**: for gate codes and two registers computed in
polynomial time from the instance, the projected pair gap on the measured wires `S` is a `GapP`
function of the instance. -/
theorem onesPairGap_mem_GapP (S : List ℕ) {gs : α → List GateCode} {X X' : α → List Bool}
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits) (hX' : ComputableInPolyTime X' enc encBits) :
    (fun a => onesPairGap S (gs a) (X a) (X' a)) ∈ GapP enc := by
  let h : α → ℕ := fun a => hadamardCount (gs a)
  have hh : ComputableInPolyTime h enc encUnary := by
    simp only [h, hadamardCount_eq_countP]; fun_prop
  -- the simulations along the two paths of a pair
  let toState (s : List Bool × List Bool × Bool) : PathState := ⟨s.1, s.2.1, s.2.2⟩
  let run₁ : PathPairIn α → PathState := fun p =>
    toState ((gs p.left.inst).foldl pathStep (X p.left.inst, p.left.path₁, false))
  let run₂ : PathPairIn α → PathState := fun p =>
    toState ((gs p.left.inst).foldl pathStep (X' p.left.inst, p.path₂, false))
  have hrun₁ : ComputableInPolyTime run₁ (encPathPairIn α enc) encPathState :=
    (computableInPolyTime_foldl_pathStep (by fun_prop) (by fun_prop)).of_enc_eq fun _ => rfl
  have hrun₂ : ComputableInPolyTime run₂ (encPathPairIn α enc) encPathState :=
    (computableInPolyTime_foldl_pathStep (by fun_prop) (by fun_prop)).of_enc_eq fun _ => rfl
  have hreg₁ := encPathState_reg_polyTime hrun₁
  have _ := encPathState_reg_polyTime hrun₂
  have _ := encPathState_phase_polyTime hrun₁
  have _ := encPathState_phase_polyTime hrun₂
  let Tstruct : PathPairIn α → ℤ := fun p =>
    if (run₁ p).reg = (run₂ p).reg ∧ (S.all fun i => (run₁ p).reg.getD i false) = true then
      (if (run₁ p).phase ^^ (run₂ p).phase then -1 else 1) else 0
  have hall : ComputableInPolyTime
      (fun p : PathPairIn α => S.all fun i => (run₁ p).reg.getD i false)
      (encPathPairIn α enc) encBool := by
    have _ : ComputableInPolyTime (fun p : PathPairIn α × ℕ => (run₁ p.1).reg)
        (encProd (encPathPairIn α enc) encUnary) encBits :=
      hreg₁.comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.allWithInput (encA := encUnary) (.const S) (by polytime)
  have hTstruct : ComputableInPolyTime Tstruct (encPathPairIn α enc) encIntBin := by
    dsimp only [Tstruct]
    fun_prop
  let T : (α × List Bool) × List Bool → ℤ := fun p => Tstruct ⟨⟨p.1.1, p.1.2⟩, p.2⟩
  have hT : T ∈ GapP (encProd (encProd enc encBits) encBits) :=
    mem_GapP_of_polyTime (hTstruct.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool => (⟨⟨p.1.1, p.1.2⟩, p.2⟩ : PathPairIn α))
        (encProd (encProd enc encBits) encBits) (encPathPairIn α enc)))
  convert GapP.sum_bits_mem (GapP.sum_bits_mem hT (r := fun p : α × List Bool => h p.1)
    (by fun_prop)) hh using 2 with a
  rw [onesPairGap]
  rfl

/-- **The projected gap of a uniform family is a `GapP` function** of the instance. -/
theorem onesGap_mem_GapP (F : UniformCircuitFamily) (S : List ℕ) :
    (fun a => onesGap S (F.gates (enc a).length)
      (List.ofFn (inputState (F.width (enc a).length) (enc a)))) ∈ GapP enc := by
  have := F.computableInPolyTime_gates
  have := F.computableInPolyTime_width
  let X : α → List Bool := fun a =>
    enc a ++ List.replicate (F.width (enc a).length - (enc a).length) false
  have hX : ComputableInPolyTime X enc encBits := by dsimp only [X]; fun_prop
  convert onesPairGap_mem_GapP S (gs := fun a => F.gates (enc a).length) (by fun_prop) hX hX
    using 2 with a
  rw [ofFn_inputState (F.le_width _), onesGap_eq_onesPairGap]

/-- **The acceptance gap of a uniform family is a `GapP` function** of the instance. -/
theorem acceptGap_mem_GapP (F : UniformCircuitFamily) :
    (fun a => acceptGap (F.gates (enc a).length)
      (List.ofFn (inputState (F.width (enc a).length) (enc a)))) ∈ GapP enc :=
  onesGap_mem_GapP F [0]

/-- **`BQP ⊆ AWPP`** [Fortnow, Rogers][FortnowRogers1999]: the acceptance probability of a uniform
family is a `GapP` function divided by `2^h`, with `h` computed in polynomial time. -/
theorem BQP_subset_AWPP : BQP enc ⊆ AWPP enc := by
  rintro A ⟨F, hF⟩
  refine mem_AWPP_of_polyTime_exponent (acceptGap_mem_GapP F)
    (r := fun a => hadamardCount (F.gates (enc a).length))
    (by
      have := F.computableInPolyTime_gates
      simp only [hadamardCount_eq_countP]; fun_prop)
    fun a => ?_
  have hp : F.acceptProb (enc a) = _ :=
    acceptProb_eq_acceptGap _ (F.wellFormed (enc a).length) (enc a)
  set g := acceptGap (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a)))
  set r := hadamardCount (F.gates (enc a).length)
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  have h0 := (le_div_iff₀ hpos).mp (hp ▸ F.acceptProb_nonneg (enc a))
  have h1 := (div_le_iff₀ hpos).mp (hp ▸ F.acceptProb_le_one (enc a))
  refine ⟨⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ g),
      by exact_mod_cast (by linarith : (g : ℝ) ≤ 2 ^ r)⟩, fun ha => ?_, fun ha => ?_⟩
  · have := (le_div_iff₀ hpos).mp (hp ▸ (hF a).1 ha)
    exact_mod_cast (by linarith : (2 : ℝ) * 2 ^ r ≤ 3 * g)
  · have := (div_le_iff₀ hpos).mp (hp ▸ (hF a).2 ha)
    exact_mod_cast (by linarith : (3 : ℝ) * g ≤ 2 ^ r)

/-- **`BQP ⊆ PP`** [Adleman, DeMarrais, Huang][AdlemanDeMarraisHuang1997]. -/
theorem BQP_subset_PP : BQP enc ⊆ PP enc :=
  fun _ hA => AWPP_subset_PP (BQP_subset_AWPP hA)

/-- **`BQP ⊆ PSPACE`** [Bernstein, Vazirani][BernsteinVazirani1997], through `BQP ⊆ PP ⊆ PSPACE`.
[Arora and Barak, Theorem 20.25][AroraBarak07]. This is the library's `BQP`, over the fixed gate
set of `Cslib.Complexity.BQP`; the draft allows arbitrary elementary gates, whose equivalence with
this gate set is not formalized. -/
theorem BQP_subset_PSPACE : BQP enc ⊆ PSPACE enc :=
  fun _ hA => PP_subset_PSPACE (BQP_subset_PP hA)

end Cslib.Complexity
