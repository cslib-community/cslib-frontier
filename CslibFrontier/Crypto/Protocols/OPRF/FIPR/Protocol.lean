/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
public import Mathlib.Algebra.Module.ZMod

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Units

/-!
# Freedman–Ishai–Pinkas–Reingold (2005) OT-Hybrid OPRF Protocol

Formalizes the Naor–Reingold-based semi-honest oblivious pseudorandom function (OPRF) protocol
motivated by [FreedmanIshaiPinkasReingold2005] over a `ZMod q`-module `(G, g)` in the batch-OT,
single-transfer OT, and group-OT hybrid models (reusing `encodedBitOTOfGroupOT` from
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge` and `BitString.equivFin` from
`CslibFrontier.Foundations.Data.BitString.Basic`):

1. **Ideal single-query OPRF functionality** (`oprfSpec`, `oprfAnswer`, `oprfFunctionality`):
   party `0` (sender) holds a key `k : K`, party `1` (receiver) holds an input `x : X`, party `0`
   receives `()`, and party `1` receives `F k x`.
2. **Unit-exponent Naor–Reingold evaluation** (`NRUnitKey`, `nrUnitExp`, `nrUnitEval`): restricts
   bit-position exponents to `(ZMod q)ˣ` while keeping `base : ZMod q` unrestricted so
   multiplicative blinding masks invert unconditionally without assuming `q` prime.
3. **Batch-OT and sequential-OT OPRF** (`fiprOPRFBatchProtocol`, `fiprOPRFSeqOTProtocol`):
   unconditional correctness (`evalWith_fiprOPRFBatch`) and exact zero-error semi-honest privacy
   across all four static coalitions in `batchOTWorld L (ZMod q)ˣ` and `otWorld (ZMod q)ˣ`.
4. **Computable `(ZMod q)ˣ`-OT bridge and group-OT OPRF** (`zmodUnitsToBits`, `bitsToZModUnits`,
   `zmodUnitsOTOfGroupOT`, `fiprOPRFGroupOTProtocol`): reduces `otFunctionality (ZMod q)ˣ` to `B`
   sequential calls to `otSpec G` whenever `q ≤ 2 ^ B` and `g ≠ 0` using `BitString.equivFin B`
   and `ZMod.unitOfCoprime` (computable, zero `Classical.choose`), yielding exact zero-error
   semi-honest privacy in `otWorld G` with `L * B` oracle rounds.

## Scope and modeling boundaries

* **Semi-honest OT-hybrid security.** All results here are exact `PMF` distributional identities
  in the static semi-honest model of `Cslib.Crypto.Protocols.MPC` across all four coalitions
  `I : Finset (Fin 2)` with unrestricted `ProbComp` simulators (no `IsPPTOn` efficiency
  certificates).
* **Exact uniform unit blinding.** `fiprOPRFBatchProtocol` draws sender blinding coins uniformly
  from `Fin L → (ZMod q)ˣ` via `ProbComp.uniform`. Plain-model DDH-OT reduction steps follow in
  `CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT`, and ideal-sampling pseudorandomness of
  `NRUnitKey` under DDH follows in `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfSpec`, `Cslib.Crypto.Protocols.OPRF.FIPR.oprfAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfFunctionality`: ideal single-query OPRF specification,
  outputs, and deterministic functionality.
* `Cslib.Crypto.Protocols.OPRF.FIPR.NRUnitKey`, `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitKeyEquiv`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitExp`, `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval`:
  unit-exponent Naor–Reingold key record, exponent product, and group evaluation.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprBatchOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.FIPRCoins`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFBatchProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFBatchSim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFSeqOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFSeqOTSim`: batch-OT and sequential-OT FIPR OPRF
  protocols and all-coalition simulators.
* `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsToBits`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.bitsToZModUnits`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsOTOfGroupOT`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsOTOfGroupOTSim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTSim`: computable `(ZMod q)ˣ`-OT bridge and
  `otSpec G`-hybrid FIPR OPRF protocol and simulator.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_fiprOPRFBatch`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFBatch`: exact execution law
  and zero-error semi-honest privacy in `batchOTWorld L (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFSeqOT`: zero-error
  semi-honest privacy in `otWorld (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.bitsToZModUnits_leftInverse`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT`: round-trip
  correctness and zero-error privacy of the `(ZMod q)ˣ`-OT bridge when `q ≤ 2 ^ B` and `g ≠ 0`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oracleRounds_fiprOPRFGroupOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFGroupOT`: exact `L * B` OT
  round count and zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol` in `otWorld G`.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability

/-! ### Ideal single-query OPRF functionality -/

/-- Two-party ideal oracle specification for single-query OPRF evaluation. -/
@[expose, reducible] def oprfSpec (K X Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases K (fun _ => X)
  Answer _ := Fin.cases Unit (fun _ => Y)

/-- Deterministic outputs of the ideal single-query OPRF functionality for `F : K → X → Y`. -/
@[expose] def oprfAnswer {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (oprfSpec K X Y).Query () i) :
    (i : Fin 2) → (oprfSpec K X Y).Answer () i :=
  Fin.cases (motive := (oprfSpec K X Y).Answer ()) () (fun _ => F (x 0) (x 1))

/-- Ideal single-query OPRF functionality for `F : K → X → Y`. -/
@[expose] def oprfFunctionality {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((oprfSpec K X Y).Query ()) ((oprfSpec K X Y).Answer ()) :=
  Functionality.ofDeterministic (oprfAnswer F)

/-! ### Unit-exponent Naor–Reingold evaluation and batch-OT FIPR protocol -/

/-- Key for the unit-exponent Naor–Reingold PRF over `ZMod q` on `L`-bit inputs: an unrestricted
base scalar `base : ZMod q` and `L` invertible bit-position factors
`factors : Fin L → (ZMod q)ˣ`. -/
@[ext]
structure NRUnitKey (q L : ℕ) where
  /-- Base scalar exponent `α₀ ∈ ZMod q`. -/
  base : ZMod q
  /-- Invertible per-bit scalar factors `αᵢ ∈ (ZMod q)ˣ`. -/
  factors : Fin L → (ZMod q)ˣ
  deriving DecidableEq

/-- Equivalence between `NRUnitKey q L` and `ZMod q × (Fin L → (ZMod q)ˣ)`. -/
@[expose] def nrUnitKeyEquiv (q L : ℕ) : NRUnitKey q L ≃ ZMod q × (Fin L → (ZMod q)ˣ) where
  toFun k := (k.base, k.factors)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (q L : ℕ) : Nonempty (NRUnitKey q L) :=
  ⟨⟨0, fun _ => 1⟩⟩

instance (q L : ℕ) [NeZero q] : Fintype (NRUnitKey q L) :=
  Fintype.ofEquiv _ (nrUnitKeyEquiv q L).symm

/-- Unit-exponent Naor–Reingold exponent product
`k.base * ∏ i, if x i then (k.factors i : ZMod q) else 1`. -/
@[expose] def nrUnitExp {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) : ZMod q :=
  k.base * ∏ i : Fin L, if x i then (k.factors i : ZMod q) else 1

/-- Unit-exponent Naor–Reingold evaluation `nrUnitExp k x • g`. -/
@[expose] def nrUnitEval {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (x : BitString L) : G :=
  nrUnitExp k x • g

/-- Schedule of the FIPR OPRF protocol in the `batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
abbrev fiprBatchOTSchedule (G : Type) (q L : ℕ) : Schedule 2 (batchOTSpec L (ZMod q)ˣ) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 G]

/-- Private coin types of the FIPR OPRF: sender draws `r : Fin L → (ZMod q)ˣ`, receiver `()`. -/
abbrev FIPRCoins (q L : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Fin L → (ZMod q)ˣ
  | ⟨1, _⟩ => Unit

/-- Pack sender blinding coins `r` and empty receiver coins into `(i : Fin 2) → FIPRCoins q L i`.
-/
@[expose] def fiprCoinsOf {q L : ℕ} (r : Fin L → (ZMod q)ˣ) : (i : Fin 2) → FIPRCoins q L i
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => ()

/-- Blinding product `(∏ j, z j : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
private def unitsProdScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  ((∏ j : Fin L, z j : (ZMod q)ˣ) : ZMod q)

/-- Inverse blinding product `((∏ j, z j)⁻¹ : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
private def unitsProdInvScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  (((∏ j : Fin L, z j)⁻¹ : (ZMod q)ˣ) : ZMod q)

/-- Masked receiver OT values `z j = r j * (if x j then k.factors j else 1)` in `(ZMod q)ˣ`. -/
@[expose] def fiprMaskedUnits {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) : Fin L → (ZMod q)ˣ :=
  fun j => if x j then r j * k.factors j else r j

/-- Sender's round-2 group element `(k.base * (∏ j, r j)⁻¹) • g`. -/
@[expose] def fiprSenderMsg {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) : G :=
  (k.base * (((∏ j : Fin L, r j)⁻¹ : (ZMod q)ˣ) : ZMod q)) • g

/-- Received transcript of party `i` along `fiprBatchOTSchedule G q L`. -/
@[expose] def fiprReceived {G : Type} {q L : ℕ} (z : Fin L → (ZMod q)ˣ) (h : G) (i : Fin 2) :
    (fiprBatchOTSchedule G q L).Received i :=
  (Round.deliverOracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ()) (Function.Embedding.refl _)
      (Fin.cases (motive := (batchOTSpec L (ZMod q)ˣ).Answer ()) () (fun _ => z)) i,
    (Round.deliverMessage (spec := batchOTSpec L (ZMod q)ˣ) (sender := 0) (receiver := 1) h i, ()))

private theorem fipr_prod_masked {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) :
    (∏ j : Fin L, fiprMaskedUnits k r x j) =
      (∏ j : Fin L, r j) * ∏ j : Fin L, if x j then k.factors j else 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by cases hx : x j <;> simp [fiprMaskedUnits, hx]

private theorem fipr_prod_key_val {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) :
    (((∏ j : Fin L, if x j then k.factors j else 1 : (ZMod q)ˣ) : ZMod q)) =
      ∏ i : Fin L, if x i then (k.factors i : ZMod q) else 1 := by
  change (Units.coeHom (ZMod q)) (∏ j : Fin L, if x j then k.factors j else 1) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by cases x j <;> simp

private theorem fipr_correctness_scalar {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) :
    unitsProdScalar (fiprMaskedUnits k r x) * (k.base * unitsProdInvScalar r) = nrUnitExp k x := by
  unfold unitsProdScalar unitsProdInvScalar nrUnitExp
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j) * (∏ j : Fin L, r j)⁻¹ =
      ∏ j : Fin L, if x j then k.factors j else 1 := by
    rw [fipr_prod_masked, mul_right_comm, mul_inv_cancel, one_mul]
  rw [← fipr_prod_key_val, ← hprod, Units.val_mul]
  ring

private theorem fipr_senderMsg_eq_inv_smul_eval {G : Type} [AddCommGroup G] {q L : ℕ}
    [Module (ZMod q) G] (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) (x : BitString L) :
    fiprSenderMsg g k r = unitsProdInvScalar (fiprMaskedUnits k r x) • nrUnitEval g k x := by
  unfold fiprSenderMsg nrUnitEval unitsProdInvScalar nrUnitExp
  rw [smul_smul, ← fipr_prod_key_val]
  congr 1
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j)⁻¹ *
      (∏ j : Fin L, if x j then k.factors j else 1) = (∏ j : Fin L, r j)⁻¹ := by
    rw [fipr_prod_masked, mul_inv_rev, mul_comm (∏ j : Fin L, if x j then k.factors j else 1)⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [← hprod, Units.val_mul]
  ring

section FIPRProtocol

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G]

/-- FIPR OPRF protocol (motivated by [FreedmanIshaiPinkasReingold2005]) in the
`batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
noncomputable def fiprOPRFBatchProtocol :
    Protocol 2 (batchOTSpec L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) where
  sampleCoins := fun i => match i with
    | ⟨0, _⟩ => ProbComp.uniform (Fin L → (ZMod q)ˣ)
    | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with
        | ⟨0, _⟩ => fun ⟨k, r⟩ j b => if b then r j * k.factors j else r j
        | ⟨1, _⟩ => fun ⟨x, _⟩ => x)
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := G)
        (fun ⟨⟨k, r⟩, _⟩ => fiprSenderMsg g k r)
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun ⟨⟨_, ot⟩, msg⟩ => unitsProdScalar (ot 1 rfl) • msg rfl))

/-- Exact execution law and unconditional correctness of `fiprOPRFBatchProtocol` in
`batchOTWorld L (ZMod q)ˣ` (no primality or nonzero-key assumptions). -/
theorem evalWith_fiprOPRFBatch
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    (fiprOPRFBatchProtocol g q L).evalWith (batchOTWorld L (ZMod q)ˣ) x =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fun r =>
        (fun i => ⟨x i, fiprCoinsOf r i,
            fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩,
          oprfAnswer (nrUnitEval g) x) := by
  have hfin : ∀ i : Fin 2, Finite (FIPRCoins q L i) := fun i => by
    fin_cases i
    · change Finite (Fin L → (ZMod q)ˣ)
      infer_instance
    · change Finite Unit
      infer_instance
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (fiprOPRFBatchProtocol g q L).sampleCoins) =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fiprCoinsOf := by
    ext c
    have hc : c = fiprCoinsOf (c 0) := by
      funext i
      fin_cases i
      · rfl
      · cases c 1
        rfl
    rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
    change (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ))) (c 0) *
        (ProbComp.eval (pure () : ProbComp Unit)) (c 1) = _
    have hc1 : c 1 = () := by
      cases c 1
      rfl
    rw [ProbComp.eval_uniform, ProbComp.eval_pure, hc1, PMF.pure_apply, ite_eq_left rfl, mul_one,
      tsum_eq_single (c 0)]
    · rw [ite_eq_left hc]
    · intro r hr
      exact ite_eq_right fun h => hr (congrFun h 0).symm
  rw [hpi, PMF.bind_map, PMF.map]
  congr 1
  funext r
  have hsteps : (fiprOPRFBatchProtocol g q L).steps.evalWith (batchOTWorld L (ZMod q)ˣ)
        (fun i => (x i, fiprCoinsOf r i)) =
      PMF.pure (fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r)) := by
    dsimp only [fiprOPRFBatchProtocol]
    rw [Steps.evalWith_oracle]
    simp only [batchOTWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]
  rw [hsteps, PMF.pure_map]
  congr 1
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · change unitsProdScalar (fiprMaskedUnits (x 0) r (x 1)) •
        (((x 0).base * unitsProdInvScalar r) • g) = nrUnitExp (x 0) (x 1) • g
    rw [smul_smul]
    exact congrArg (· • g) (fipr_correctness_scalar (x 0) r (x 1))

/-- Exact all-coalition simulator for `fiprOPRFBatchProtocol` covering all four coalitions. -/
noncomputable def fiprOPRFBatchSim (I : Finset (Fin 2)) :
    CoalitionSimulator (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => do
      let z ← ProbComp.uniform (Fin L → (ZMod q)ˣ)
      let y : G := yI ⟨1, by simp⟩
      return fun i => ⟨xI i, fiprCoinsOf z i.val, fiprReceived z (unitsProdInvScalar z • y) i.val⟩
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => do
      let r ← ProbComp.uniform (Fin L → (ZMod q)ˣ)
      return fun i => ⟨xI i, fiprCoinsOf r i.val, fiprReceived (fun _ => 1) 0 i.val⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => do
      let r ← ProbComp.uniform (Fin L → (ZMod q)ˣ)
      let k := xI ⟨0, Finset.mem_univ _⟩
      let xv := xI ⟨1, Finset.mem_univ _⟩
      return fun i => ⟨xI i, fiprCoinsOf r i.val,
        fiprReceived (fiprMaskedUnits k r xv) (fiprSenderMsg g k r) i.val⟩
  else
    (show I = ∅ by revert I h1 h0 hu; decide) ▸ fun _ _ => pure fun i => nomatch i.property

/-- Exact zero-error semi-honest privacy of `fiprOPRFBatchProtocol` in `batchOTWorld L (ZMod q)ˣ`
for all four static coalitions `I : Finset (Fin 2)` (motivated by
[FreedmanIshaiPinkasReingold2005]). -/
theorem perfectSemiHonestPrivate_fiprOPRFBatch :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol g q L)
      (batchOTWorld L (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g))
      (fiprOPRFBatchSim g q L) := by
  intro I x
  have hI : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = Finset.univ := by
    revert I
    decide
  rcases hI with rfl | rfl | rfl | rfl <;>
    rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch] <;>
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
  · rw [dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {0}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)]
    simp only [pmf_norm]
    have hconst : (fun r => Prod.map (∅ : Finset (Fin 2)).restrict id
        (fun i => (⟨x i, fiprCoinsOf r i,
          fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩ :
          PartyView _ _ _ i), oprfAnswer (nrUnitEval g) x)) =
        fun _ => ((fun i : (∅ : Finset (Fin 2)) => nomatch i.property),
          oprfAnswer (nrUnitEval g) x) :=
      funext fun _ => Prod.ext (funext fun i => nomatch i.property) rfl
    simp only [hconst, PMF.map, Function.comp_def, PMF.bind_const]
  · rw [dite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    congr 1
    funext r
    refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun s hs => ?_)
      (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl))
    fin_cases s
    · rfl
    · simp at hs
  · rw [dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    symm
    relabel_uniform (fun r : Fin L → (ZMod q)ˣ => fiprMaskedUnits (x 0) r (x 1)) with z
    · intro r₁ r₂ h
      funext j
      have hj := congrFun h j
      cases hx : x 1 j <;> simp only [fiprMaskedUnits, hx, ↓reduceIte, Bool.false_eq_true] at hj
      · exact hj
      · exact mul_right_cancel hj
    · refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
      obtain rfl : i = 1 := Finset.mem_singleton.mp hi
      refine PartyView.ext rfl rfl ?_
      change fiprReceived (fiprMaskedUnits (x 0) z (x 1)) (fiprSenderMsg g (x 0) z) 1 =
        fiprReceived (fiprMaskedUnits (x 0) z (x 1))
          (unitsProdInvScalar (fiprMaskedUnits (x 0) z (x 1)) • nrUnitEval g (x 0) (x 1)) 1
      rw [fipr_senderMsg_eq_inv_smul_eval g (x 0) z (x 1)]
  · rw [dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {0}), dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    rfl

/-- FIPR OPRF protocol in the single-transfer `otSpec (ZMod q)ˣ`-hybrid model. -/
noncomputable def fiprOPRFSeqOTProtocol :=
  (fiprOPRFBatchProtocol g q L).compose (fun _ => seqBatchOT L (ZMod q)ˣ)

/-- All-coalition simulator for `fiprOPRFSeqOTProtocol`. -/
noncomputable def fiprOPRFSeqOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFBatchProtocol g q L) (fiprOPRFBatchSim g q L I)
    (fun _ => seqBatchOTSim L (ZMod q)ˣ)

/-- Exact zero-error semi-honest privacy of `fiprOPRFSeqOTProtocol` in `otWorld (ZMod q)ˣ`. -/
theorem perfectSemiHonestPrivate_fiprOPRFSeqOT :
    PerfectSemiHonestPrivate (fiprOPRFSeqOTProtocol g q L)
      (otWorld (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g)) (fiprOPRFSeqOTSim g q L) :=
  (perfectSemiHonestPrivate_fiprOPRFBatch g q L).compose
    (fun _ => perfectSemiHonestPrivate_seqBatchOT L (ZMod q)ˣ)

end FIPRProtocol

/-! ### Computable `(ZMod q)ˣ`-OT bridge and `otSpec G`-hybrid FIPR OPRF -/

/-- Computable `B`-bit encoding of `(ZMod q)ˣ` via `BitString.equivFin B`. -/
@[expose] def zmodUnitsToBits (q B : ℕ) (u : (ZMod q)ˣ) : BitString B :=
  (BitString.equivFin B).symm ⟨(u : ZMod q).val % 2 ^ B, Nat.mod_lt _ (by positivity)⟩

/-- Computable decoder from `BitString B` to `(ZMod q)ˣ` via `BitString.equivFin B` and
`ZMod.unitOfCoprime` (returning `1` on non-units). -/
@[expose] def bitsToZModUnits (q B : ℕ) (b : BitString B) : (ZMod q)ˣ :=
  let m := (BitString.equivFin B b).val
  if h : Nat.Coprime m q then ZMod.unitOfCoprime m h else 1

/-- Whenever `q ≤ 2 ^ B`, `bitsToZModUnits q B` is a left inverse of `zmodUnitsToBits q B`. -/
theorem bitsToZModUnits_leftInverse (q B : ℕ) [NeZero q] (hq : q ≤ 2 ^ B) :
    Function.LeftInverse (bitsToZModUnits q B) (zmodUnitsToBits q B) := by
  intro u
  have hm : (BitString.equivFin B (zmodUnitsToBits q B u)).val = (u : ZMod q).val := by
    simp only [zmodUnitsToBits, Equiv.apply_symm_apply,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hq)]
  have hcop : Nat.Coprime (u : ZMod q).val q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  ext
  dsimp only [bitsToZModUnits]
  rw [hm, dite_eq_left hcop]
  simp [ZMod.coe_unitOfCoprime]

/-- Computable reduction realizing `otFunctionality (ZMod q)ˣ` from `B` calls to `otSpec G`. -/
def zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) (q B : ℕ) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G)
      (OTIn (ZMod q)ˣ) (fun _ => Unit) (OTOut (ZMod q)ˣ) :=
  encodedBitOTOfGroupOT g B (zmodUnitsToBits q B) (bitsToZModUnits q B)

/-- Exact all-coalition simulator for `zmodUnitsOTOfGroupOT`. -/
def zmodUnitsOTOfGroupOTSim {G : Type} [Zero G] (g : G) (q B : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn (ZMod q)ˣ) (fun _ => Unit)
      (OTOut (ZMod q)ˣ) I :=
  encodedBitOTOfGroupOTSim g B (zmodUnitsToBits q B) I

/-- Exact zero-error semi-honest privacy of `zmodUnitsOTOfGroupOT` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q B : ℕ} [NeZero q] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (zmodUnitsOTOfGroupOT g q B) (otWorld G)
      (otFunctionality (ZMod q)ˣ) (zmodUnitsOTOfGroupOTSim g q B) :=
  perfectSemiHonestPrivate_encodedBitOTOfGroupOT hg B (zmodUnitsToBits q B)
    (bitsToZModUnits q B) (bitsToZModUnits_leftInverse q B hq)

/-- Schedule of `fiprOPRFGroupOTProtocol`: `L * B` calls to `otSpec G` plus one `G` message. -/
abbrev fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule B G)
    (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod q)ˣ) (fiprBatchOTSchedule G q L))

/-- Static oracle-round count of `fiprOPRFGroupOTSchedule G q L B` is `L * B`. -/
theorem oracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    (fiprOPRFGroupOTSchedule G q L B).oracleRounds = L * B := by
  unfold fiprOPRFGroupOTSchedule
  rw [Schedule.oracleRounds_compose_const _ _ B (fun _ => oracleRounds_seqBatchOTSchedule B G),
    Schedule.oracleRounds_compose_const _ _ L
      (fun _ => oracleRounds_seqBatchOTSchedule L (ZMod q)ˣ)]
  simp only [Schedule.oracleRounds, mul_one, zero_add]
  exact mul_comm B L

/-- FIPR OPRF protocol in the `otSpec G`-hybrid model (`L * B` calls to `otSpec G`). -/
noncomputable def fiprOPRFGroupOTProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] :
    Protocol 2 (otSpec G) (fiprOPRFGroupOTSchedule G q L B)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ())
      (Schedule.ComposedCoins (fun _ => fun _ => Unit)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) (FIPRCoins q L)
          (fiprBatchOTSchedule G q L))
        (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)))
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) :=
  (fiprOPRFSeqOTProtocol g q L).compose (fun _ => zmodUnitsOTOfGroupOT g q B)

/-- Exact all-coalition simulator for `fiprOPRFGroupOTProtocol`. -/
noncomputable def fiprOPRFGroupOTSim {G : Type} [AddCommGroup G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] (I : Finset (Fin 2)) :
    CoalitionSimulator (fiprOPRFGroupOTSchedule G q L B)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ())
      (Schedule.ComposedCoins (fun _ => fun _ => Unit)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) (FIPRCoins q L)
          (fiprBatchOTSchedule G q L))
        (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)))
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) I :=
  composeSim (fiprOPRFSeqOTProtocol g q L) (fiprOPRFSeqOTSim g q L I)
    (fun _ => zmodUnitsOTOfGroupOTSim g q B)

/-- Exact zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_fiprOPRFGroupOT {G : Type} [AddCommGroup G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q L B : ℕ} [NeZero q] [Module (ZMod q) G] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol g q L B) (otWorld G)
      (oprfFunctionality (nrUnitEval g)) (fiprOPRFGroupOTSim g q L B) :=
  (perfectSemiHonestPrivate_fiprOPRFSeqOT g q L).compose
    (fun _ => perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT hg hq)

/-- Exact zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol` whenever `c ↦ c • g` is
injective (covering both `q ≥ 2` via `g ≠ 0` and the trivial `q = 1` group where `(ZMod 1)ˣ` is a
subsingleton). -/
theorem perfectSemiHonestPrivate_fiprOPRFGroupOT_of_injective {G : Type} [AddCommGroup G]
    [DecidableEq G] {g : G} {q L B : ℕ} [NeZero q] [Module (ZMod q) G]
    (hinj : Function.Injective fun c : ZMod q => c • g) (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol g q L B) (otWorld G)
      (oprfFunctionality (nrUnitEval g)) (fiprOPRFGroupOTSim g q L B) := by
  by_cases hq1 : q = 1
  · subst hq1
    exact (perfectSemiHonestPrivate_fiprOPRFSeqOT g 1 L).compose fun _ =>
      perfectSemiHonestPrivate_encodedBitOTOfGroupOT_of_subsingleton g B
        (zmodUnitsToBits 1 B) (bitsToZModUnits 1 B)
  · have : Fact (1 < q) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩⟩
    have hg : g ≠ 0 := fun h0 => one_ne_zero (hinj (by simp [h0]))
    exact perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq

end Cslib.Crypto.Protocols.OPRF.FIPR
