/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.Internal.Oracle.Exponential
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Quasipolynomial and subexponential deterministic time relative to an oracle (`QP^NP`, `SubexpNP`)

This module defines canonical deterministic quasipolynomial and root-power exponential oracle time
classes on `Turing.MultiTapePTM.runOracle`, mirroring
`CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential`:

* **`QP^NP` (`Cslib.Complexity.QPNP`)**: languages decided by a finite-control deterministic oracle
  machine running within a quasipolynomial clock `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` relative
  to some `A ∈ NP encBits` (with request lengths bounded by the same clock).
* **`SubexpNP t` (`Cslib.Complexity.SubexpNP t`)**: languages decided within a root-power clock
  `c * 2 ^ (d * Nat.nthRoot t n)` relative to some `A ∈ NP encBits`. For `t ≥ 2`, this is strictly
  subexponential (`2 ^ O(n^{1/t})`). At the boundaries: `t = 1` has `Nat.nthRoot 1 n = n`, so
  `SubexpNP 1` coincides with `E ^ NP` (`Cslib.Complexity.ENP`), whereas at `t = 0`, Lean's
  `Nat.nthRoot 0 n = 0` collapses `SubexpNP 0` to a constant-time clock (which is why
  `IsOraclePPTOn.isOracleSubexpTimeOn`, `PWithOracle_subset_SubexpWithOracle`, and
  `P_subset_SubexpNP` carry the sharp guard `1 ≤ t`).

Both classes share the clock-parametric preprocessing theorem
`Cslib.Probability.IsOraclePPTOn.exists_computesTidily_preprocess_two_pow` in
`CslibFrontier.Computability.Probabilistic.Internal.Oracle.Exponential`, yielding
`P_subset_QPNP`, `P_subset_SubexpNP`, `preimage_mem_QPWithOracle`,
`preimage_mem_SubexpWithOracle`, `preimage_witnessBit_mem_QPNP`, and
`preimage_witnessBit_mem_SubexpNP`.

## Main definitions

* `Cslib.Probability.IsOracleQuasiPolyTimeOn`, `Cslib.Probability.IsOracleSubexpTimeOn`:
  quasipolynomial and `2 ^ O(n^{1/t})` oracle-clock contracts.
* `Cslib.Complexity.ComputableInQuasiPolyTimeWithOracle`, `Cslib.Complexity.QPWithOracle`,
  `Cslib.Complexity.QPNP`: `QP` relative to an oracle and `QP ^ NP`.
* `Cslib.Complexity.ComputableInSubexpTimeWithOracle`, `Cslib.Complexity.SubexpWithOracle`,
  `Cslib.Complexity.SubexpNP`: `DTIME(2 ^ O(n^{1/t}))` relative to an oracle and to `NP`.

## Main results

* `Cslib.Complexity.PWithOracle_subset_QPWithOracle`, `Cslib.Complexity.P_subset_QPNP`.
* `Cslib.Complexity.PWithOracle_subset_SubexpWithOracle`, `Cslib.Complexity.P_subset_SubexpNP`.
* `Cslib.Complexity.preimage_mem_QPWithOracle`, `Cslib.Complexity.preimage_witnessBit_mem_QPNP`.
* `Cslib.Complexity.preimage_mem_SubexpWithOracle`,
  `Cslib.Complexity.preimage_witnessBit_mem_SubexpNP`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, JACM 2014][Williams2014]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
-/

@[expose] public section

namespace Cslib

namespace Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapePTM.Internal.Oracle Filter

/-- One finite machine and a quasipolynomial clock `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` in the
input length `n` preserve the full interaction with every shared stateful oracle. -/
def IsOracleQuasiPolyTimeOn {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → FunctionOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (numTapes : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM numTapes Bool Control Operation) (c d k : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (Nat.log 2 ((input a).length + 2)) ^ k)) (input a)) s

/-- One finite machine and a root-power clock `c * 2 ^ (d * Nat.nthRoot t n)` in the input
length `n` preserve the full interaction with every shared stateful oracle. Strictly
subexponential for `t ≥ 2`; coincides with `IsOracleExpTimeOn` (`2 ^ O(n)`) at `t = 1` and
collapses to a constant clock at `t = 0` (`Nat.nthRoot 0 n = 0`). -/
def IsOracleSubexpTimeOn (t : ℕ) {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → FunctionOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (numTapes : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM numTapes Bool Control Operation) (c d : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * Nat.nthRoot t (input a).length)) (input a)) s

/-- Every strict oracle PPT certificate is quasipolynomial oracle time. -/
theorem IsOraclePPTOn.isOracleQuasiPolyTimeOn {Operation α γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → FunctionOracleComp Operation γ}
    (h : IsOraclePPTOn input output program) : IsOracleQuasiPolyTimeOn input output program := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, hmachine⟩ := h.oraclePhase
  refine ⟨hops, k, Control, hfinite, machine, c, 2 * d, 1, fun a _ oracle s => ?_⟩
  have hle : (input a).length.succ ^ d ≤ 2 ^ (2 * d * (Nat.log 2 ((input a).length + 2)) ^ 1) := by
    simpa only [pow_one] using succ_pow_le_two_pow_two_mul_log (input a).length d
  exact (((hmachine a).mono (Nat.mul_le_mul_left c hle)).runOracle oracle s).symm

/-- Every strict oracle PPT certificate is `2 ^ O(n^{1/t})` oracle time for any `t ≥ 1` (the guard
`1 ≤ t` is sharp because `Nat.nthRoot 0 n = 0` collapses `t = 0` to constant time). -/
theorem IsOraclePPTOn.isOracleSubexpTimeOn {t : ℕ} (ht : 1 ≤ t)
    {Operation α γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → FunctionOracleComp Operation γ}
    (h : IsOraclePPTOn input output program) : IsOracleSubexpTimeOn t input output program := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, hmachine⟩ := h.oraclePhase
  have hqb : QuasipolynomiallyBounded fun n => (n + 1) ^ d := .of_polynomiallyBounded (by fun_prop)
  obtain ⟨C, hC⟩ := hqb.exists_le_mul_two_pow_nthRoot (by omega : 0 < t)
  refine ⟨hops, k, Control, hfinite, machine, c * C, 1, fun a _ oracle s => ?_⟩
  refine (((hmachine a).mono ?_).runOracle oracle s).symm
  rw [one_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (hC (input a).length)

/-- Quasipolynomial preparation followed by a strict oracle PPT program runs in quasipolynomial
oracle time. -/
theorem IsOraclePPTOn.preprocess_quasipoly {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → FunctionOracleComp Operation γ} {prepare : α → β} {S : α → ℕ} {d k : ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle
      (fun a => 2 ^ (d * (Nat.log 2 ((input a).length + 2)) ^ k)) S) :
    IsOracleQuasiPolyTimeOn input output (fun a => program (prepare a)) := by
  obtain ⟨hops, nt, Control, hfin, machine, C_out, D_out, htidy⟩ :=
    hprogram.exists_computesTidily_preprocess_two_pow hprepare
  refine ⟨hops, nt, Control, hfin, machine, C_out, D_out * d, k, fun a _ oracle s => ?_⟩
  exact (((htidy a).mono (le_of_eq (by rw [mul_assoc]))).runOracle oracle s).symm

/-- Subexponential `2 ^ O(n^{1/t})` preparation followed by a strict oracle PPT program runs in
`2 ^ O(n^{1/t})` oracle time. -/
theorem IsOraclePPTOn.preprocess_subexp {t : ℕ} {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → FunctionOracleComp Operation γ} {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle
      (fun a => 2 ^ (d * Nat.nthRoot t (input a).length)) S) :
    IsOracleSubexpTimeOn t input output (fun a => program (prepare a)) := by
  obtain ⟨hops, nt, Control, hfin, machine, C_out, D_out, htidy⟩ :=
    hprogram.exists_computesTidily_preprocess_two_pow hprepare
  refine ⟨hops, nt, Control, hfin, machine, C_out, D_out * d, fun a _ oracle s => ?_⟩
  exact (((htidy a).mono (le_of_eq (by rw [mul_assoc]))).runOracle oracle s).symm

end Probability

namespace Complexity

open Probability Turing.MultiTapeTM Cslib.Logic.PL

variable {α β γ : Type}

/-- `f` is computable in quasipolynomial time `2 ^ O((log₂ n)^k)` relative to oracle `A`. -/
def ComputableInQuasiPolyTimeWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOracleQuasiPolyTimeOn input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- Quasipolynomial time `QP` relative to an oracle language `A`. -/
def QPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInQuasiPolyTimeWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

/-- **`QP ^ NP`**: problems decidable in quasipolynomial time `2 ^ O((log₂ n)^k)` relative to
some oracle language in `NP encBits`. -/
def QPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, QPWithOracle A enc

theorem mem_QPNP {enc : α ↪ List Bool} {L : Set α} :
    L ∈ QPNP enc ↔ ∃ A ∈ NP encBits, L ∈ QPWithOracle A enc := by
  simp only [QPNP, Set.mem_iUnion, exists_prop]

theorem PWithOracle_subset_QPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ QPWithOracle A enc :=
  fun _ ⟨f, ⟨prog, hcert, hprog⟩, hf⟩ => ⟨f, ⟨prog, hcert.isOracleQuasiPolyTimeOn, hprog⟩, hf⟩

theorem P_subset_QPNP (enc : α ↪ List Bool) : P enc ⊆ QPNP enc := fun _ hL =>
  mem_QPNP.2 ⟨∅, P_subset_NP empty_mem_P,
    PWithOracle_subset_QPWithOracle ∅ enc (P_subset_PWithOracle ∅ enc hL)⟩

/-- Quasipolynomial-time preprocessing followed by a `P ^ A` decision lies in `QP ^ A`. -/
theorem preimage_mem_QPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool}
    {middle : β ↪ List Bool} {M : Set β} {prepare : α → β} {S : α → ℕ} {d k : ℕ}
    (hM : M ∈ PWithOracle A middle)
    (hprepare : ComputableInO prepare enc middle
      (fun a => 2 ^ (d * (Nat.log 2 ((enc a).length + 2)) ^ k)) S) :
    prepare ⁻¹' M ∈ QPWithOracle A enc := by
  obtain ⟨g, ⟨prog, hcert, hprog⟩, hg⟩ := hM
  exact ⟨g ∘ prepare, ⟨fun a => prog (prepare a), hcert.preprocess_quasipoly hprepare,
    fun a => hprog (prepare a)⟩, fun a => hg (prepare a)⟩

/-- Witness bits of quasipolynomially prepared formulas lie in `QP ^ NP`. -/
theorem preimage_witnessBit_mem_QPNP {enc : α ↪ List Bool} {prepare : α → CNF ℕ × ℕ}
    {S : α → ℕ} {d k : ℕ}
    (hprepare : ComputableInO prepare enc (encProd encCNF encNat)
      (fun a => 2 ^ (d * (Nat.log 2 ((enc a).length + 2)) ^ k)) S) :
    {a | SAT.witnessBit (prepare a) = true} ∈ QPNP enc :=
  mem_QPNP.2 ⟨encCNF '' SAT, image_SAT_mem_NP,
    preimage_mem_QPWithOracle (M := {p | SAT.witnessBit p = true})
      ⟨SAT.witnessBit, SAT.computableInPolyTimeWithOracle_witnessBit, fun _ => Iff.rfl⟩ hprepare⟩

/-- `f` is computable in root-power time `2 ^ O(n^{1/t})` relative to oracle `A` (strictly
subexponential for `t ≥ 2`; coincides with `2 ^ O(n)` at `t = 1` and constant time at `t = 0`). -/
def ComputableInSubexpTimeWithOracle (t : ℕ) (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOracleSubexpTimeOn t input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- Deterministic time `DTIME(2 ^ O(n^{1/t}))` relative to an oracle `A` (strictly subexponential
for `t ≥ 2`; coincides with `EWithOracle A` at `t = 1` and constant time at `t = 0`). -/
def SubexpWithOracle (t : ℕ) (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInSubexpTimeWithOracle t A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

/-- **`DTIME^{NP}(2 ^ O(n^{1/t}))`**: problems decidable in time `2 ^ O(n^{1/t})` relative to
some oracle language in `NP encBits`. Strictly subexponential for `t ≥ 2`; coincides with `E ^ NP`
(`Cslib.Complexity.ENP`) at `t = 1` and collapses to constant time at `t = 0`
(`Nat.nthRoot 0 n = 0`). -/
def SubexpNP (t : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, SubexpWithOracle t A enc

theorem mem_SubexpNP {t : ℕ} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ SubexpNP t enc ↔ ∃ A ∈ NP encBits, L ∈ SubexpWithOracle t A enc := by
  simp only [SubexpNP, Set.mem_iUnion, exists_prop]

theorem PWithOracle_subset_SubexpWithOracle {t : ℕ} (ht : 1 ≤ t) (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ SubexpWithOracle t A enc :=
  fun _ ⟨f, ⟨prog, hcert, hprog⟩, hf⟩ =>
    ⟨f, ⟨prog, hcert.isOracleSubexpTimeOn ht, hprog⟩, hf⟩

theorem P_subset_SubexpNP {t : ℕ} (ht : 1 ≤ t) (enc : α ↪ List Bool) :
    P enc ⊆ SubexpNP t enc := fun _ hL =>
  mem_SubexpNP.2 ⟨∅, P_subset_NP empty_mem_P,
    PWithOracle_subset_SubexpWithOracle ht ∅ enc (P_subset_PWithOracle ∅ enc hL)⟩

/-- Subexponential-time preprocessing followed by a `P ^ A` decision lies in `SubexpWithOracle`. -/
theorem preimage_mem_SubexpWithOracle {t : ℕ} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {middle : β ↪ List Bool} {M : Set β} {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hM : M ∈ PWithOracle A middle)
    (hprepare : ComputableInO prepare enc middle
      (fun a => 2 ^ (d * Nat.nthRoot t (enc a).length)) S) :
    prepare ⁻¹' M ∈ SubexpWithOracle t A enc := by
  obtain ⟨g, ⟨prog, hcert, hprog⟩, hg⟩ := hM
  exact ⟨g ∘ prepare, ⟨fun a => prog (prepare a), hcert.preprocess_subexp hprepare,
    fun a => hprog (prepare a)⟩, fun a => hg (prepare a)⟩

/-- Witness bits of `2 ^ O(n^{1/t})`-prepared formulas lie in `SubexpNP t`. -/
theorem preimage_witnessBit_mem_SubexpNP {t : ℕ} {enc : α ↪ List Bool}
    {prepare : α → CNF ℕ × ℕ} {S : α → ℕ} {d : ℕ}
    (hprepare : ComputableInO prepare enc (encProd encCNF encNat)
      (fun a => 2 ^ (d * Nat.nthRoot t (enc a).length)) S) :
    {a | SAT.witnessBit (prepare a) = true} ∈ SubexpNP t enc :=
  mem_SubexpNP.2 ⟨encCNF '' SAT, image_SAT_mem_NP,
    preimage_mem_SubexpWithOracle (M := {p | SAT.witnessBit p = true})
      ⟨SAT.witnessBit, SAT.computableInPolyTimeWithOracle_witnessBit, fun _ => Iff.rfl⟩ hprepare⟩

end Complexity

end Cslib
