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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasipolynomial and subexponential deterministic time relative to an oracle (`QP^NP`, `SubexpNP`)

This module defines canonical deterministic oracle time classes strictly below `E ^ NP`
(`Cslib.Complexity.ENP`) on `Turing.MultiTapePTM.runOracle`, mirroring
`CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential`:

* **`QP^NP` (`Cslib.Complexity.QPNP`)**: languages decided by a finite-control deterministic oracle
  machine running within a quasipolynomial clock `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` relative
  to some `A ∈ NP encBits` (with request lengths bounded by the same clock).
* **`SubexpNP t` (`Cslib.Complexity.SubexpNP t`)**: languages decided within a subexponential
  root-power clock `c * 2 ^ (d * Nat.nthRoot t n)` relative to some `A ∈ NP encBits`.

Both classes share one clock-parametric preprocessing theorem (`preprocess_clock`), yielding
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
    (program : α → WordOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (numTapes : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM numTapes Bool Control Operation) (c d k : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (Nat.log 2 ((input a).length + 2)) ^ k)) (input a)) s

/-- One finite machine and a subexponential clock `c * 2 ^ (d * Nat.nthRoot t n)` in the input
length `n` preserve the full interaction with every shared stateful oracle. -/
def IsOracleSubexpTimeOn (t : ℕ) {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → WordOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (numTapes : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM numTapes Bool Control Operation) (c d : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * Nat.nthRoot t (input a).length)) (input a)) s

private theorem exists_tidyComp_clock {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → WordOracleComp Operation γ} {prepare : α → β} {E S : α → ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle (fun a => 2 ^ E a) S) :
    Finite Operation ∧ ∃ (numTapes : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM numTapes Bool Control Operation) (C_out D_out : ℕ),
      ∀ a, machine.ComputesTidily (input a) (C_out * 2 ^ (D_out * E a))
        (output <$> program (prepare a)) := by
  classical
  obtain ⟨hops, k₂, Control₂, hfinite₂, target, c₂, d₂, htarget⟩ := hprogram.oraclePhase
  obtain ⟨C, ⟨k₁, State₁, hfinite₁, tm, htm⟩, -⟩ := Internal.NormalForm.inO hprepare
  let source : MultiTapePTM k₁ Bool State₁ Operation := ofDeterministic tm
  let firstTime : α → ℕ := fun a => C * (2 ^ E a + 1)
  have hsource (a : α) : source.ComputesTidily (input a) (firstTime a)
      (pure (middle (prepare a))) :=
    ComputesTidily.of_deterministic (htm a)
  let continuation : List Bool → WordOracleComp Operation (List Bool) :=
    Function.extend middle (fun b => output <$> program b) (fun _ => pure [])
  have hcontinuation (b : β) : continuation (middle b) = output <$> program b :=
    middle.injective.extend_apply _ _ b
  refine ⟨hops, _, _, inferInstance, target.tidyComp source true,
    5 * (2 * C) + c₂ * (2 * C + 1) ^ d₂ + 9, d₂ + 1, fun a => ?_⟩
  have htime : 5 * firstTime a + c₂ * (firstTime a + 1) ^ d₂ + 9 ≤
      (5 * (2 * C) + c₂ * (2 * C + 1) ^ d₂ + 9) * 2 ^ ((d₂ + 1) * E a) := by
    have hX : 1 ≤ 2 ^ E a := Nat.one_le_two_pow
    have hpow : (2 ^ E a) ^ (d₂ + 1) = 2 ^ ((d₂ + 1) * E a) := by
      rw [← Nat.pow_mul, mul_comm (E a)]
    rw [← hpow]
    have h1 : 1 ≤ (2 ^ E a) ^ (d₂ + 1) := Nat.one_le_pow _ _ hX
    have h2 : 2 ^ E a ≤ (2 ^ E a) ^ (d₂ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have h3 : (firstTime a + 1) ^ d₂ ≤ (2 * C + 1) ^ d₂ * (2 ^ E a) ^ (d₂ + 1) := by
      have hbase : firstTime a + 1 ≤ (2 * C + 1) * 2 ^ E a := by
        dsimp only [firstTime]
        nlinarith
      exact (Nat.pow_le_pow_left hbase d₂).trans <| by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.le_succ _))
    have h4 : c₂ * (firstTime a + 1) ^ d₂ ≤ c₂ * (2 * C + 1) ^ d₂ * (2 ^ E a) ^ (d₂ + 1) :=
      (Nat.mul_le_mul_left c₂ h3).trans_eq (Nat.mul_assoc _ _ _).symm
    have h5 : 5 * firstTime a ≤ 5 * (2 * C) * (2 ^ E a) ^ (d₂ + 1) := by
      dsimp only [firstTime]
      nlinarith [Nat.mul_le_mul_left C hX, Nat.mul_le_mul_left (10 * C) h2]
    nlinarith
  have hcomp := (hsource a).comp true (prog₂ := continuation)
    (t₂ := c₂ * (firstTime a + 1) ^ d₂)
    (fun word State oracle s s' hword => by
      have hlen := (hsource a).length_output_le oracle s hword
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hword
      obtain ⟨rfl, -⟩ := hword
      rw [hcontinuation]
      exact (htarget (prepare a)).mono (Nat.mul_le_mul_left c₂
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d₂)))
  have hcomp' : (target.tidyComp source true).ComputesTidily (input a)
      (5 * firstTime a + c₂ * (firstTime a + 1) ^ d₂ + 9) (output <$> program (prepare a)) := by
    simpa only [LawfulMonad.pure_bind, hcontinuation] using hcomp
  exact hcomp'.mono htime

private theorem succ_pow_le_two_pow_mul_log (n d : ℕ) :
    (n + 1) ^ d ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hpow : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 (n + 2) + 1)) := by
    simpa only [← pow_mul, mul_comm] using Nat.pow_le_pow_left hn1 d
  refine hpow.trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)
  rw [pow_one]
  nlinarith

/-- Every strict oracle PPT certificate is quasipolynomial oracle time. -/
theorem IsOraclePPTOn.isOracleQuasiPolyTimeOn {Operation α γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → WordOracleComp Operation γ}
    (h : IsOraclePPTOn input output program) : IsOracleQuasiPolyTimeOn input output program := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, hmachine⟩ := h.oraclePhase
  refine ⟨hops, k, Control, hfinite, machine, c, 2 * d, 1, fun a _ oracle s => ?_⟩
  exact (((hmachine a).mono
    (Nat.mul_le_mul_left c (succ_pow_le_two_pow_mul_log _ d))).runOracle oracle s).symm

/-- Any quasipolynomial bound `2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is bounded by a constant multiple
of `2 ^ Nat.nthRoot t n` for every `t ≥ 1`. -/
theorem exists_two_pow_mul_log_pow_le_two_pow_nthRoot (d k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ C * 2 ^ Nat.nthRoot t n := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 k
    (K := (d + 1 : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (t : ℝ)⁻¹)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hlog
  let C_fin : ℕ := 2 ^ (d * (Nat.log 2 (M₀ + 2)) ^ k)
  refine ⟨C_fin + 1, Nat.succ_pos _, fun n => ?_⟩
  by_cases hn : M₀ ≤ n
  · have hln := hM₀ n hn
    have hpow_nn : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ^ k := by positivity
    have hmono : (Nat.log 2 (n + 2) : ℝ) ^ k ≤ ((Nat.log 2 (n + 2) : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
    have hreal : ((d * (Nat.log 2 (n + 2)) ^ k : ℕ) : ℝ) + 1 ≤ (n : ℝ) ^ ((t : ℝ)⁻¹) := by
      have h1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ^ k := by
        have hlg : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
          exact_mod_cast (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
        exact one_le_pow₀ hlg
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      push_cast at hln ⊢
      nlinarith only [hln, hmono, hpow_nn, h1, hd_nn]
    have hlt := Real.rpow_lt_natCast_nthRoot_add_one t n (by omega)
    have hle : d * (Nat.log 2 (n + 2)) ^ k ≤ Nat.nthRoot t n :=
      (Nat.cast_lt (α := ℝ)).mp (by linarith) |>.le
    exact (Nat.pow_le_pow_right Nat.one_lt_two.le hle).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · have h1 : 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ C_fin :=
      Nat.pow_le_pow_right Nat.one_lt_two.le
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) k))
    have h2 : 1 ≤ 2 ^ Nat.nthRoot t n := Nat.one_le_two_pow
    nlinarith

/-- Every strict oracle PPT certificate is `2 ^ O(n^{1/t})` oracle time for any `t ≥ 1`. -/
theorem IsOraclePPTOn.isOracleSubexpTimeOn {t : ℕ} (ht : 1 ≤ t)
    {Operation α γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → WordOracleComp Operation γ}
    (h : IsOraclePPTOn input output program) : IsOracleSubexpTimeOn t input output program := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, hmachine⟩ := h.oraclePhase
  obtain ⟨C, _, hC⟩ := exists_two_pow_mul_log_pow_le_two_pow_nthRoot (2 * d) 1 ht
  refine ⟨hops, k, Control, hfinite, machine, c * C, 1, fun a _ oracle s => ?_⟩
  refine (((hmachine a).mono ?_).runOracle oracle s).symm
  rw [one_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_left c ((succ_pow_le_two_pow_mul_log _ d).trans (hC _))

/-- Quasipolynomial preparation followed by a strict oracle PPT program runs in quasipolynomial
oracle time. -/
theorem IsOraclePPTOn.preprocess_quasipoly {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → WordOracleComp Operation γ} {prepare : α → β} {S : α → ℕ} {d k : ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle
      (fun a => 2 ^ (d * (Nat.log 2 ((input a).length + 2)) ^ k)) S) :
    IsOracleQuasiPolyTimeOn input output (fun a => program (prepare a)) := by
  obtain ⟨hops, nt, Control, hfin, machine, C_out, D_out, htidy⟩ :=
    exists_tidyComp_clock hprogram hprepare
  refine ⟨hops, nt, Control, hfin, machine, C_out, D_out * d, k, fun a _ oracle s => ?_⟩
  have hm := htidy a
  rw [← mul_assoc] at hm
  exact (hm.runOracle oracle s).symm

/-- Subexponential `2 ^ O(n^{1/t})` preparation followed by a strict oracle PPT program runs in
`2 ^ O(n^{1/t})` oracle time. -/
theorem IsOraclePPTOn.preprocess_subexp {t : ℕ} {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → WordOracleComp Operation γ} {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle
      (fun a => 2 ^ (d * Nat.nthRoot t (input a).length)) S) :
    IsOracleSubexpTimeOn t input output (fun a => program (prepare a)) := by
  obtain ⟨hops, nt, Control, hfin, machine, C_out, D_out, htidy⟩ :=
    exists_tidyComp_clock hprogram hprepare
  refine ⟨hops, nt, Control, hfin, machine, C_out, D_out * d, fun a _ oracle s => ?_⟩
  have hm := htidy a
  rw [← mul_assoc] at hm
  exact (hm.runOracle oracle s).symm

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

/-- `f` is computable in subexponential time `2 ^ O(n^{1/t})` relative to oracle `A`. -/
def ComputableInSubexpTimeWithOracle (t : ℕ) (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOracleSubexpTimeOn t input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- Deterministic subexponential time `DTIME(2 ^ O(n^{1/t}))` relative to an oracle `A`. -/
def SubexpWithOracle (t : ℕ) (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInSubexpTimeWithOracle t A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

/-- **`DTIME^{NP}(2 ^ O(n^{1/t}))`**: problems decidable in time `2 ^ O(n^{1/t})` relative to
some oracle language in `NP encBits`. -/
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
