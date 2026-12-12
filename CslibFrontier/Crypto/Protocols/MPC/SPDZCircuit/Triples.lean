/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Eval
public import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# SPDZ Authenticated Beaver Triple Preprocessing and Corrupt-Coalition Slices

This module formalizes ideal authenticated Beaver triple preprocessing (`sampleAuthTriple`,
`sampleCircuitTriples`), corrupt-coalition share and triple projections (`CorruptAuthShare`,
`CorruptAuthTriple`, `AuthTriple.restrict`), equivalence of the value shares to
`Beaver.beaverTripleFunctionality` (`map_toTripleShares_sampleAuthTriple`), and single-triple
masked-opening privacy (`map_sampleAuthTriple_restrict_mask_eq_uniform`).

## Implementation notes

* `sampleAuthTriple` generates uniform additive value shares for `a` and `b`, uniform additive
  shares summing to `a * b` for `c`, and uniform additive MAC shares under `alpha` with public
  modifier `δ = 0` (`AuthTriple.HasZeroDelta`).
* `map_sampleAuthTriple_restrict_mask_eq_uniform` factors the joint distribution of coalition `I`'s
  triple slice together with the honest parties' masked openings `(w₀ - a, w₁ - b)` in two steps:
  first replacing all four constrained additive sharings (`cVal`, `aMac`, `bMac`, `cMac`) on `I`
  with independent uniform distributions via `ProbComp.eval_restrict_sampleAdditiveShares`, and
  then relabeling the remaining full value-share vectors `(aVal, bVal)` through an explicit
  bijection (`realTripleAndComplEquiv`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.HasZeroDelta`: predicate asserting that all three
  public modifiers `δ` of an `AuthTriple` vanish.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sampleAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sampleProgramTriples`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sampleCircuitTriples`: ideal authenticated Beaver triple
  samplers for a single gate, a straight-line program, and a circuit.
* `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthShare.ofAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.restrict`: coalition-restricted authenticated share
  and Beaver triple projections.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.mem_support_sampleAuthTriple_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mem_support_sampleAuthTriple_hasZeroDelta`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mem_support_sampleCircuitTriples_valid`: support validity and
  zero-modifier guarantees for ideal triple preprocessing.
* `Cslib.Crypto.Protocols.MPC.SPDZ.map_toTripleShares_sampleAuthTriple`: projection of
  `sampleAuthTriple` to value shares matches `Beaver.beaverTripleFunctionality`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.bind_restrict_sampleAdditiveShares`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.map_sampleAuthTriple_restrict_mask_eq_uniform`: proper-coalition
  `PMF.bind` restriction lemma for `sampleAdditiveShares` and single-triple masked-opening privacy
  (showing that a freshly sampled triple's corrupt slice together with honest parties' masked
  openings is jointly uniform and independent of the wire values and `alpha`).

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver

/-! ### Ideal authenticated Beaver triple sampling -/

section TripleSampling

variable {q m inCount outCount : ℕ}

/-- All three public modifiers `δ` of an `AuthTriple` vanish (as produced by ideal triple
preprocessing). -/
structure AuthTriple.HasZeroDelta (tr : AuthTriple q m) : Prop where
  /-- Public modifier of `⟨a⟩` is `0`. -/
  aDelta : tr.a.delta = 0
  /-- Public modifier of `⟨b⟩` is `0`. -/
  bDelta : tr.b.delta = 0
  /-- Public modifier of `⟨c⟩` is `0`. -/
  cDelta : tr.c.delta = 0

/-- Sample a fresh uniform authenticated Beaver triple `(⟨a⟩, ⟨b⟩, ⟨c⟩)` with `δ = 0` under
global MAC key `alpha : ZMod q`, using uniform additive value and MAC shares. -/
@[expose] noncomputable def sampleAuthTriple (q m : ℕ) [NeZero q] (alpha : ZMod q) :
    ProbComp (AuthTriple q m) := do
  let aVal ← ProbComp.uniform (Fin m → ZMod q)
  let bVal ← ProbComp.uniform (Fin m → ZMod q)
  let a := ∑ i : Fin m, aVal i
  let b := ∑ i : Fin m, bVal i
  let cVal ← ProbComp.sampleAdditiveShares m (a * b)
  let aMac ← ProbComp.sampleAdditiveShares m (alpha * a)
  let bMac ← ProbComp.sampleAdditiveShares m (alpha * b)
  let cMac ← ProbComp.sampleAdditiveShares m (alpha * (a * b))
  return ⟨⟨0, aVal, aMac⟩, ⟨0, bVal, bMac⟩, ⟨0, cVal, cMac⟩⟩

theorem mem_support_sampleAuthTriple_valid [NeZero q] [NeZero m] (alpha : ZMod q)
    {tr : AuthTriple q m} (htr : tr ∈ (ProbComp.eval (sampleAuthTriple q m alpha)).support) :
    tr.Valid alpha := by
  supp_cases htr [sampleAuthTriple, ProbComp.mem_support_sampleAdditiveShares_iff] with
    ⟨aVal, bVal, cVal, hc, aMac, haMac, bMac, hbMac, cMac, hcMac, rfl⟩
  refine ⟨?_, ?_, ?_, hc⟩
  · simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, haMac]
  · simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, hbMac]
  · simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, hcMac, hc]

theorem mem_support_sampleAuthTriple_hasZeroDelta [NeZero q] (alpha : ZMod q)
    {tr : AuthTriple q m} (htr : tr ∈ (ProbComp.eval (sampleAuthTriple q m alpha)).support) :
    tr.HasZeroDelta := by
  supp_cases htr [sampleAuthTriple]
  exact ⟨rfl, rfl, rfl⟩

/-- Pushing `AuthTriple.toTripleShares` through `sampleAuthTriple q m alpha` yields the exact
distribution of `Beaver.beaverTripleFunctionality q m`. -/
theorem map_toTripleShares_sampleAuthTriple (q m : ℕ) [NeZero q] (alpha : ZMod q) :
    (ProbComp.eval (sampleAuthTriple q m alpha)).map AuthTriple.toTripleShares =
      ProbComp.eval (Beaver.beaverTripleFunctionality q m (fun _ => ())) := by
  have hts : ∀ tr : AuthTriple q m, tr.toTripleShares =
      fun i => ⟨tr.a.valShares i, tr.b.valShares i, tr.c.valShares i⟩ := fun _ => rfl
  rw [Beaver.eval_beaverTripleFunctionality_eq_bind_sharedMul]
  simp only [sampleAuthTriple, sharedMulFunctionality, pmf_norm, ProbComp.eval_uniform,
    PMF.map_bind, hts, PMF.bind_const]
  relabel_uniform
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod q) (fun _ => ZMod q)).symm

/-- Sample independent fresh uniform valid Beaver triples for every multiplication gate in `p`. -/
@[expose] noncomputable def sampleProgramTriples (q m : ℕ) [NeZero q]
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp (ProgramMulGate p → AuthTriple q m) :=
  ProbComp.sampleEach (fun (_ : ProgramMulGate p) => sampleAuthTriple q m alpha)

@[simp] theorem eval_sampleProgramTriples [NeZero q] {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp.eval (sampleProgramTriples q m p alpha) =
      PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleAuthTriple q m alpha) :=
  ProbComp.eval_sampleEach _

/-- Sample independent fresh uniform valid Beaver triples for every multiplication gate in `C`. -/
@[expose] noncomputable def sampleCircuitTriples (q m : ℕ) [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (alpha : ZMod q) :
    ProbComp (ProgramMulGate C.program → AuthTriple q m) :=
  sampleProgramTriples q m C.program alpha

theorem mem_support_sampleCircuitTriples_valid [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (alpha : ZMod q)
    {triples : ProgramMulGate C.program → AuthTriple q m}
    (htriples : triples ∈ (ProbComp.eval (sampleCircuitTriples q m C alpha)).support)
    (g : ProgramMulGate C.program) :
    (triples g).Valid alpha := by
  simp only [sampleCircuitTriples, eval_sampleProgramTriples, PMF.mem_support_pi_iff] at htriples
  exact mem_support_sampleAuthTriple_valid alpha (htriples g)

end TripleSampling

/-! ### Corrupt-coalition share and triple projections -/

section CorruptSlices

variable {q m : ℕ}

/-- Coalition `I`'s local slice of an `AuthShare`. -/
@[ext] structure CorruptAuthShare {m : ℕ} (I : Finset (Fin m)) (q : ℕ) where
  /-- Public modifier `δ`. -/
  delta : ZMod q
  /-- Corrupted parties' additive value shares. -/
  valShares : I → ZMod q
  /-- Corrupted parties' additive MAC shares. -/
  macShares : I → ZMod q
  deriving DecidableEq, Inhabited

noncomputable instance instFintypeCorruptAuthShare [NeZero q] (I : Finset (Fin m)) :
    Fintype (CorruptAuthShare I q) :=
  Fintype.ofEquiv (ZMod q × (I → ZMod q) × (I → ZMod q))
    { toFun := fun (d, v, g) => ⟨d, v, g⟩
      invFun := fun s => (s.delta, s.valShares, s.macShares)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Restrict a global `AuthShare q m` to coalition `I`. -/
@[expose] def CorruptAuthShare.ofAuthShare (I : Finset (Fin m)) (s : AuthShare q m) :
    CorruptAuthShare I q where
  delta := s.delta
  valShares := I.restrict s.valShares
  macShares := I.restrict s.macShares

/-- Coalition `I`'s slice of a freshly preprocessed authenticated Beaver triple (`δ = 0`). -/
@[ext] structure CorruptAuthTriple {m : ℕ} (I : Finset (Fin m)) (q : ℕ) where
  /-- Corrupted parties' `a` value shares. -/
  aVal : I → ZMod q
  /-- Corrupted parties' `b` value shares. -/
  bVal : I → ZMod q
  /-- Corrupted parties' `c` value shares. -/
  cVal : I → ZMod q
  /-- Corrupted parties' `a` MAC shares. -/
  aMac : I → ZMod q
  /-- Corrupted parties' `b` MAC shares. -/
  bMac : I → ZMod q
  /-- Corrupted parties' `c` MAC shares. -/
  cMac : I → ZMod q
  deriving DecidableEq, Inhabited

noncomputable instance instFintypeCorruptAuthTriple [NeZero q] (I : Finset (Fin m)) :
    Fintype (CorruptAuthTriple I q) :=
  Fintype.ofEquiv ((I → ZMod q) × (I → ZMod q) × (I → ZMod q) ×
      (I → ZMod q) × (I → ZMod q) × (I → ZMod q))
    { toFun := fun (av, bv, cv, am, bm, cm) => ⟨av, bv, cv, am, bm, cm⟩
      invFun := fun tr => (tr.aVal, tr.bVal, tr.cVal, tr.aMac, tr.bMac, tr.cMac)
      left_inv := fun (_, _, _, _, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Restrict an `AuthTriple` to coalition `I`. -/
@[expose] def AuthTriple.restrict (I : Finset (Fin m)) (tr : AuthTriple q m) :
    CorruptAuthTriple I q where
  aVal := I.restrict tr.a.valShares
  bVal := I.restrict tr.b.valShares
  cVal := I.restrict tr.c.valShares
  aMac := I.restrict tr.a.macShares
  bMac := I.restrict tr.b.macShares
  cMac := I.restrict tr.c.macShares

end CorruptSlices

/-! ### Single-triple masked-opening privacy -/

section SingleTriplePrivacy

variable {q m : ℕ}

private def realTripleAndComplEquiv (I : Finset (Fin m)) (w₀ w₁ : Fin m → ZMod q) :
    ((Fin m → ZMod q) × (Fin m → ZMod q) × (I → ZMod q) × (I → ZMod q) × (I → ZMod q) ×
      (I → ZMod q)) ≃
      (CorruptAuthTriple I q × ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)) where
  toFun
    | (aVal, bVal, cI, aMacI, bMacI, cMacI) =>
      (⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩,
       fun j => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))
  invFun
    | (trI, msgsC) =>
      (fun j => if hj : j ∈ I then trI.aVal ⟨j, hj⟩ else
          w₀ j - (msgsC ⟨j, Finset.mem_compl.mpr hj⟩).fst,
       fun j => if hj : j ∈ I then trI.bVal ⟨j, hj⟩ else
          w₁ j - (msgsC ⟨j, Finset.mem_compl.mpr hj⟩).snd,
       trI.cVal, trI.aMac, trI.bMac, trI.cMac)
  left_inv
    | (aVal, bVal, cI, aMacI, bMacI, cMacI) => by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · ext j
        by_cases hj : j ∈ I <;> simp [hj, Finset.restrict]
      · ext j
        by_cases hj : j ∈ I <;> simp [hj, Finset.restrict]
  right_inv
    | (⟨aValI, bValI, cValI, aMacI, bMacI, cMacI⟩, msgsC) => by
      refine Prod.ext (by ext ⟨j, hj⟩ <;> simp [Finset.restrict, hj]) ?_
      ext ⟨j, hj⟩ <;> simp [Finset.mem_compl.mp hj]

/-- Binding any continuation depending only on coalition `I`'s shares of
`ProbComp.sampleAdditiveShares m t` reduces to binding a uniform draw on `I → ZMod q`. -/
theorem bind_restrict_sampleAdditiveShares [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (t : ZMod q) {α : Type}
    (f : (I → ZMod q) → PMF α) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares m t)).bind (fun x => f (I.restrict x)) =
      (PMF.uniformOfFintype (I → ZMod q)).bind f := by
  rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI t, PMF.bind_map]
  rfl

/-- Single-triple masked-opening privacy: for any proper coalition `I ≠ Finset.univ`, pushing
`sampleAuthTriple q m alpha` to `(tr.restrict I, honest masked-opening shares)` produces the exact
independent uniform distribution over `CorruptAuthTriple I q` and honest-party mask shares. -/
theorem map_sampleAuthTriple_restrict_mask_eq_uniform [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (w₀ w₁ : Fin m → ZMod q) :
    (ProbComp.eval (sampleAuthTriple q m alpha)).map (fun tr =>
      (tr.restrict I,
       fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - tr.a.valShares j.val,
         w₁ j.val - tr.b.valShares j.val))) =
      (PMF.uniformOfFintype (CorruptAuthTriple I q)).bind (fun trI =>
        (PMF.uniformOfFintype ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)).map
          (fun msgsC => (trI, msgsC))) := by
  classical
  rw [PMF.uniformOfFintype_prod]
  simp only [sampleAuthTriple, AuthTriple.restrict, ProbComp.eval_uniform, pmf_norm]
  -- Replace the four constrained additive sharings on coalition `I` with independent uniform draws.
  have h4 (t₁ t₂ t₃ t₄ : ZMod q)
      (f : (I → ZMod q) → (I → ZMod q) → (I → ZMod q) → (I → ZMod q) →
        PMF (CorruptAuthTriple I q × ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))) :
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t₁)).bind (fun x₁ =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m t₂)).bind (fun x₂ =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m t₃)).bind (fun x₃ =>
            (ProbComp.eval (ProbComp.sampleAdditiveShares m t₄)).bind (fun x₄ =>
              f (I.restrict x₁) (I.restrict x₂) (I.restrict x₃) (I.restrict x₄))))) =
      (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₁ =>
        (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₂ =>
          (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₃ =>
            (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₄ => f y₁ y₂ y₃ y₄)))) := by
    rw [bind_restrict_sampleAdditiveShares I hI t₁ (fun y₁ =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t₂)).bind fun x₂ =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m t₃)).bind fun x₃ =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m t₄)).bind fun x₄ =>
            f y₁ (I.restrict x₂) (I.restrict x₃) (I.restrict x₄))]
    refine congrArg (PMF.bind _) (funext fun y₁ => ?_)
    rw [bind_restrict_sampleAdditiveShares I hI t₂ (fun y₂ =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t₃)).bind fun x₃ =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m t₄)).bind fun x₄ =>
          f y₁ y₂ (I.restrict x₃) (I.restrict x₄))]
    refine congrArg (PMF.bind _) (funext fun y₂ => ?_)
    rw [bind_restrict_sampleAdditiveShares I hI t₃ (fun y₃ =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t₄)).bind fun x₄ =>
        f y₁ y₂ y₃ (I.restrict x₄))]
    exact congrArg (PMF.bind _) (funext fun y₃ =>
      bind_restrict_sampleAdditiveShares I hI t₄ (f y₁ y₂ y₃))
  have hrest (aVal bVal : Fin m → ZMod q) :=
    h4 ((∑ i, aVal i) * ∑ i, bVal i) (alpha * ∑ i, aVal i) (alpha * ∑ i, bVal i)
      (alpha * ((∑ i, aVal i) * ∑ i, bVal i))
      (fun cI aMacI bMacI cMacI => PMF.pure ((⟨I.restrict aVal, I.restrict bVal, cI,
        aMacI, bMacI, cMacI⟩ : CorruptAuthTriple I q),
        fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val)))
  simp only [hrest]
  -- Relabel `(aVal, bVal)` via the bijection separating `I` from honest masked differences on `Iᶜ`.
  relabel_uniform (realTripleAndComplEquiv I w₀ w₁)

end SingleTriplePrivacy

end Cslib.Crypto.Protocols.MPC.SPDZ
