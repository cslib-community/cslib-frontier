/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Scheme
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Tactic.RealizePPT

/-!
# Half-gates garbling is efficient

`HalfGates.scheme hash` of `CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Scheme` is an
efficient garbling scheme (`Scheme.IsEfficient`) for XOR–AND circuits encoded by
`encXorAndCircuit` whenever the hash family `hash` is computed in polynomial time, as
`CircularCorrelationRobust.polyTime` provides: `HalfGates.scheme_isEfficient`.

The scheme-level certificate instantiates `GateGadget.WordGadget.IsPolyTime.scheme_isEfficient`
from `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient` with the per-gate certificates
for `tweakWord`, `genWord`, `evWord` and `andWord`.

A body whose rows read only the gate, its AND bit and the row number, as the bodies written by
the simulator and by the privacy reduction do, is certified once from gate data
(`HalfGates.bodyWith_gateData_polyTime`).

## Main results

* `Cslib.Crypto.Garbling.HalfGates.scheme_isEfficient`: half-gates garbling is efficient.
* `Cslib.Crypto.Garbling.HalfGates.bodyWith_gateData_polyTime`: bodies from gate data whose rows
  read the gate, its AND bit and the row number are computed in polynomial time.
-/

public section

namespace Cslib.Crypto.Garbling.HalfGates

open Turing.MultiTapeTM GateGadget

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

/-- Tweaks are computed in polynomial time. -/
theorem tweakWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {s : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hs : ComputableInPolyTime s encIn encBool) :
    ComputableInPolyTime (fun a => tweakWord (k a) (g a) (s a)) encIn encBits := by
  realize_ppt [tweakWord]

attribute [local fun_prop] hashWord_polyTime tweakWord_polyTime

include hf in
@[local fun_prop]
private theorem genWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {Δ a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => genWord hash (k x) (g x) (Δ x) (a x) (b x)) encIn encBits := by
  realize_ppt [genWord, maskWord, colourWord]

include hf in
@[local fun_prop]
private theorem evWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {Δ a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => evWord hash (k x) (g x) (Δ x) (a x) (b x)) encIn encBits := by
  realize_ppt [evWord]

include hf in
/-- The evaluator's AND gate is computed in polynomial time. -/
theorem andWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g : γ → ℕ}
    {TG TE a b : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) (hTG : ComputableInPolyTime TG encIn encBits)
    (hTE : ComputableInPolyTime TE encIn encBits) (ha : ComputableInPolyTime a encIn encBits)
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => andWord hash (k x) (g x) (TG x) (TE x) (a x) (b x)) encIn
      encBits := by
  realize_ppt [andWord, maskWord, colourWord]

attribute [local fun_prop] andWord_polyTime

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
      encBits :=
  PointPermute.bodyWith_polyTime
    (row := fun x g _ _ i => row (x, g, ((gates x).getD g (0, 0, [])).2.2.getD 3 false, i))
    hn (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

include hf in
private theorem gadget_isPolyTime : (gadget hash).IsPolyTime where
  isFreeTable := by realize_ppt [gadget]
  zeroOut := by realize_ppt [gadget]
  garbleCt := by realize_ppt [gadget]
  evalOut := by realize_ppt [gadget]

include hf in
/-- **Half-gates garbling is efficient** for every hash family computed in polynomial time
(`CircularCorrelationRobust.polyTime` supplies `hf`): the length readers `n` and `m`, the number of
coins and the garbler on `(1^k, f, r)`, and `En`, `Ev`, `De` and `ev` on their encoded arguments,
run in polynomial time, for XOR–AND circuits encoded by `encXorAndCircuit`. -/
theorem scheme_isEfficient : (scheme hash).IsEfficient encXorAndCircuit :=
  (gadget_isPolyTime hf).scheme_isEfficient XorAndCircuit.val_polyTime

end Cslib.Crypto.Garbling.HalfGates
