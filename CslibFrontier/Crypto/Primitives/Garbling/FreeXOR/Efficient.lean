/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Tactic.RealizePPT

/-!
# Free-XOR garbling is efficient

`FreeXOR.scheme hash` of `CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Scheme` is an efficient
garbling scheme (`Scheme.IsEfficient`) for valid conventional circuits encoded by `encValidCircuit`
whenever the hash family `hash` is computed in polynomial time (`FreeXOR.scheme_isEfficient`).

The scheme-level certificate instantiates `GateGadget.WordGadget.IsPolyTime.scheme_isEfficient`
from `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient` with the per-gate certificates
for `isXorTable`, `keyHashWord`, `rowWord` and `evalNonXor`.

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

open Turing.MultiTapeTM GateGadget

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
  realize_ppt [isXorTable]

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
  realize_ppt [xorFlags, isXorTable]

/-- `phiXor` runs in polynomial time from `encValidCircuit`. -/
theorem phiXor_polyTime : ComputableInPolyTime phiXor.phi encValidCircuit encXorTopology :=
  encXorTopology_mk_polyTime phiTopo_polyTime <| by
    rw [show (fun f : ValidCircuit => List.ofFn fun g => isXorGate f.val g) =
        fun f => xorFlags f.val.gateList from funext fun f => (xorFlags_gateList f).symm]
    realize_ppt [xorFlags, isXorTable]

/-! ### Efficiency certificates -/

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

attribute [local fun_prop] hashWord_polyTime

include hf in
/-- The key-only hash on words is computed in polynomial time. -/
theorem keyHashWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {a t : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits) (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun x => keyHashWord hash (k x) (a x) (t x)) encIn encBits := by
  realize_ppt [keyHashWord, BitString.listRow]

attribute [local fun_prop] keyHashWord_polyTime PointPermute.tweak_polyTime

include hf in
private theorem gadget_isPolyTime : (gadget hash).IsPolyTime where
  isFreeTable := isXorTable_polyTime
  zeroOut := by realize_ppt [gadget]
  garbleCt := by realize_ppt [gadget, rowWord, maskWord, colourWord]
  evalOut := by realize_ppt [gadget, evalNonXor, colourWord]

include hf in
/-- **Free-XOR garbling is efficient** for every hash family computed in polynomial time
(`CircularCorrelationRobust.polyTime` supplies `hf`): the length readers `n` and `m`, the number of
coins and the garbler on `(1^k, f, r)`, and `En`, `Ev`, `De` and `ev` on their encoded arguments,
run in polynomial time, for valid conventional circuits encoded by `encValidCircuit`. -/
theorem scheme_isEfficient : (scheme hash).IsEfficient encValidCircuit :=
  (gadget_isPolyTime hf).scheme_isEfficient .id'

end Cslib.Crypto.Garbling.FreeXOR
