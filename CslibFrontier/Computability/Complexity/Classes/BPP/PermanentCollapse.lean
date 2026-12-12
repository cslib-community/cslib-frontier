/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Exp
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Tactic.RealizePPT

/-!
# Toda + Valiant collapses of `PH` from `ZeroOnePermanent` membership

Combines Toda's theorem (`PH ⊆ BP·⊕P`, one `#P` bit) and Valiant's `#P`-completeness of
`ZeroOnePermanent` to show `PH ⊆ P^{bitGraph ZeroOnePermanent}` on `encBits`, yielding immediate
collapses `PH ⊆ BPP` (via Zachos lowness `BPP^{BPP} = BPP`) and `PH ⊆ BPQP` (via
`P^{BPQP} ⊆ BPQP`) whenever the bit graph of the 0/1 permanent lies in `BPP` or `BPQP`
[FortnowKlivans2009], [AroraBarak09].

## Main results

* `Cslib.Complexity.PH_subset_PWithOracle_bitGraph_zeroOnePermanent`:
  `PH encBits ⊆ PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits`.
* `Cslib.Complexity.PH_subset_BPP_of_bitGraph_zeroOnePermanent_mem_BPP`: if the bit graph of
  `ZeroOnePermanent` is in `BPP`, then `PH ⊆ BPP`.
* `Cslib.Complexity.PH_subset_BPQP_of_bitGraph_zeroOnePermanent_mem_BPQP`: if the bit graph of
  `ZeroOnePermanent` is in `BPQP`, then `PH ⊆ BPQP`.

## References

* [L. Fortnow, A. R. Klivans, *Efficient learning algorithms yield circuit lower bounds*]
  [FortnowKlivans2009]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

/-- Every language in `PH` is polynomial-time Turing reducible to the bit graph of
`ZeroOnePermanent`, combining Toda's theorem (`PH ⊆ BP·⊕P`, one `#P` bit) and Valiant's
`#P`-completeness of `ZeroOnePermanent`. -/
theorem PH_subset_PWithOracle_bitGraph_zeroOnePermanent :
    PH encBits ⊆ PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  intro L hL
  obtain ⟨g, hgSharp, p, hgp⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  have hgOracle : ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) g
      encBits encNat :=
    zeroOnePermanent_computableInPolyTimeWithOracle hgSharp
  have hp_pt : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary := by
    realize_ppt
  have hbit_pt : ComputableInPolyTime (fun q : ℕ × ℕ => q.1.testBit q.2)
      (encProd encNat encUnary) encBool :=
    ComputableInPolyTime.binary_testBit (ComputableInPolyTime.fst encNat encUnary)
      (ComputableInPolyTime.snd encNat encUnary)
  exact ⟨fun x => (g x).testBit (p.eval x.length),
    (hgOracle.prod (hp_pt.computableInPolyTimeWithOracle _)).map hbit_pt, hgp⟩

/-- **Toda + Valiant collapse to `BPP`:** if the bit graph of `ZeroOnePermanent` is in `BPP`, then
`PH ⊆ BPP`. -/
theorem PH_subset_BPP_of_bitGraph_zeroOnePermanent_mem_BPP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ BPP encBits) :
    PH encBits ⊆ BPP encBits :=
  (PH_subset_PWithOracle_bitGraph_zeroOnePermanent.trans
    (PWithOracle_subset_BPPWithOracle _ encBits)).trans (BPPWithOracle_eq_BPP hperm encBits).subset

/-- **Toda + Valiant collapse to `BPQP`:** if the bit graph of `ZeroOnePermanent` is in `BPQP`,
then `PH ⊆ BPQP`. -/
theorem PH_subset_BPQP_of_bitGraph_zeroOnePermanent_mem_BPQP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ BPQP encBits) :
    PH encBits ⊆ BPQP encBits :=
  PH_subset_PWithOracle_bitGraph_zeroOnePermanent.trans (PWithOracle_subset_BPQP hperm)

end Cslib.Complexity
