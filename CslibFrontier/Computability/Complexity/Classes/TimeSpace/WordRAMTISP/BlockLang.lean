/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs

/-!
# Guarded Single-Block Transition Language `RAMBlockLang`

Defines the query record `RAMBlockQuery`, its static validity predicate `RAMBlockStaticOk`, and
the guarded single-block transition language `RAMBlockLang` for fixed additive word-RAM programs,
together with its soundness (`runs_of_mem_RAMBlockLang`) and completeness
(`mem_RAMBlockLang_of_honest`) characterizations.

## Main definitions

* `Cslib.WordRAM.RAMBlockQuery`, `Cslib.WordRAM.encRAMBlockQuery`: query record specifying a
  single-block transition between two sparse snapshots of an additive word-RAM program.
* `Cslib.WordRAM.RAMBlockStaticOk`: `Prop`-valued structure bundling the static step-budget,
  word-width, input-fit, snapshot well-formedness, and write-set inclusion guards of a query.
* `Cslib.WordRAM.RAMBlockLang`: guarded single-block transition language
  `RAMBlockLang p A_pow B_pow K_w`.

## Main results

* `Cslib.WordRAM.runs_of_mem_RAMBlockLang`: membership in `RAMBlockLang` implies an exact
  `q.steps`-step canonical `WordRAM.Runs` transition between the reconstructed states.
* `Cslib.WordRAM.mem_RAMBlockLang_of_honest`: an honest `q.steps`-step run between well-formed
  snapshots satisfying the static guards lies in `RAMBlockLang`.

## Implementation notes

* Separating the static guards into the `Prop`-valued `RAMBlockStaticOk` structure avoids a
  9-conjunct `∧`-chain in `RAMBlockLang` and `ramBlockStaticGuard_iff`, allowing downstream proofs
  to access individual guards by field name.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Query record for a guarded single-block transition of a fixed additive word-RAM program. -/
structure RAMBlockQuery (r : ℕ) where
  /-- Word width `w`. -/
  w : ℕ
  /-- Total logical input length placed at `mem[0]`. -/
  inputTotalLen : ℕ
  /-- Explicit nonzero prefix of input words placed at `mem[1..inputPrefix.length]`. -/
  inputPrefix : List ℕ
  /-- Starting sparse snapshot. -/
  startSnap : RAMSparseSnapshot r
  /-- Claimed ending sparse snapshot. -/
  endSnap : RAMSparseSnapshot r
  /-- Number of continuing steps to simulate. -/
  steps : ℕ
  /-- Auxiliary padding word controlling the encoded query length `N`. -/
  pad : List Bool
  deriving DecidableEq

/-- Framed tuple encoding of `RAMBlockQuery r`. -/
enc_structure encRAMBlockQuery (r : ℕ) : RAMBlockQuery r where
  w : encNat, inputTotalLen : encNat, inputPrefix : (encList encNat),
  startSnap : (encRAMSparseSnapshot r), endSnap : (encRAMSparseSnapshot r),
  steps : encNat, pad : encBits

/-- Static well-formedness and resource-budget guards for a `RAMBlockQuery` relative to its
encoded length `N = (encRAMBlockQuery r q).length`. -/
structure RAMBlockStaticOk {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Prop where
  /-- The step count satisfies `q.steps ^ A_pow ≤ (N + 1) ^ B_pow`. -/
  steps_le : q.steps ^ A_pow ≤ ((encRAMBlockQuery r q).length + 1) ^ B_pow
  /-- The word width satisfies `q.w ≤ K_w * (N.size + 1)`. -/
  w_le : q.w ≤ K_w * ((encRAMBlockQuery r q).length.size + 1)
  /-- The total input length fits in `q.w` bits. -/
  inputTotalLen_fits : Fits q.w q.inputTotalLen
  /-- The explicit input prefix has length at most `q.inputTotalLen`. -/
  inputPrefix_len_le : q.inputPrefix.length ≤ q.inputTotalLen
  /-- Every word in the explicit input prefix fits in `q.w` bits. -/
  inputPrefix_fits : ∀ v ∈ q.inputPrefix, Fits q.w v
  /-- The starting sparse snapshot is well-formed at word width `q.w`. -/
  start_wf : q.startSnap.WellFormed q.w
  /-- The ending sparse snapshot is well-formed at word width `q.w`. -/
  end_wf : q.endSnap.WellFormed q.w
  /-- Every address in `q.startSnap` is tracked in `q.endSnap.addrSet`. -/
  addrSet_subset : q.startSnap.addrSet ⊆ q.endSnap.addrSet

/-- Guarded single-block transition language `RAMBlockLang p A_pow B_pow K_w`: `q` belongs to the
language iff it satisfies `RAMBlockStaticOk A_pow B_pow K_w q` and `p` transitions from
`q.startSnap` to `q.endSnap` in `q.steps` steps with all stores inside `q.endSnap.addrSet`. -/
@[expose] def RAMBlockLang {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ) :
    Set (RAMBlockQuery r) :=
  {q | RAMBlockStaticOk A_pow B_pow K_w q ∧
    RunsInWriteSet q.w p q.endSnap.addrSet
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps}

/-- Soundness of `RAMBlockLang`: membership implies an exact `q.steps`-step run between the
reconstructed states. -/
theorem runs_of_mem_RAMBlockLang {r : ℕ} {p : Program .additive r} {A_pow B_pow K_w : ℕ}
    {q : RAMBlockQuery r} (hq : q ∈ RAMBlockLang p A_pow B_pow K_w) :
    Runs q.w p (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps :=
  hq.2.runs

/-- Completeness of `RAMBlockLang`: an honest `q.steps`-step run between well-formed snapshots
satisfying the step, width, and write-set guards lies in `RAMBlockLang`. -/
theorem mem_RAMBlockLang_of_honest {r : ℕ} {p : Program .additive r} {A_pow B_pow K_w : ℕ}
    {q : RAMBlockQuery r}
    (hsteps : q.steps ^ A_pow ≤ ((encRAMBlockQuery r q).length + 1) ^ B_pow)
    (hw : q.w ≤ K_w * ((encRAMBlockQuery r q).length.size + 1))
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hprefFit : ∀ v ∈ q.inputPrefix, Fits q.w v)
    (hstart : q.startSnap.WellFormed q.w)
    (hend : q.endSnap.WellFormed q.w)
    (hsub : q.startSnap.addrSet ⊆ q.endSnap.addrSet)
    (hrun : RunsInWriteSet q.w p q.endSnap.addrSet
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix)
      (q.endSnap.toStatePref q.inputTotalLen q.inputPrefix) q.steps) :
    q ∈ RAMBlockLang p A_pow B_pow K_w :=
  ⟨⟨hsteps, hw, hfitLen, hprefLen, hprefFit, hstart, hend, hsub⟩, hrun⟩

end Cslib.WordRAM
