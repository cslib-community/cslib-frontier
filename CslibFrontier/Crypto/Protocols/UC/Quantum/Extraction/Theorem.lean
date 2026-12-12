/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ExtractableOracle
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleStartState
import CslibFrontier.Probability.PMF.Expect

/-! # Online extraction for the machines: E1 and E2

This module proves early extraction for the target relation `f(x,h) = h`. The client's first
classical extraction request fixes a single target. The client can use coherent queries and
classical reads, and `forget` hides the extraction reply. From any initial caller and reference
state, a client making at most `q` queries and reads in total, including at most `r` reads:

* **E1**: tells `forget` of the extractable oracle from `forget` of the table oracle with advantage
  at most `ε₁ = 8 q √(2 / 2ⁿ)`.
* **E2**: ends with `bad` raised in the extractable oracle's bookkeeping with probability at most
  `ε₂ = ε₁ + 2 r / 2ⁿ + (32/9) q³ / 2ⁿ`.

These are machine-level variants of the two guarantees in [DonFehrMajenzSchaffner2022],
Corollary 4.7 (arXiv:2103.03085v2, §4.4). That proof uses the interface properties of Theorem 4.3
to move extraction to the end, then Proposition 4.5 to bound disagreement. Here `bad` records a
disagreement at any post-extraction read that returns the target. The bound charges reads during
the execution as in Remark 4.6 and uses the collision bound proved for these machines.

The route:

* **The recording oracle is the table oracle** (`run_forget_recording_eq_table`), exactly, for
  every program: the handler transfer `couples_runFrom` and the bridge `Couples.law_eq` of
  `Bridge.lean`, at the start state of the program next to the empty database.
* **Start states.** Zero-extending a pure state `ψ` of the program's wires by a machine's register
  is the pure state of `ψ` with the machine's wires at `0` (`zeroExtend_pureDeviceState`). That
  vector is `0` on every wire of the machine (`MachineZero`), which is all that the bounds of
  `ExtractableOracle.lean` and `Final.lean` use of `|0⟩`. Runs and runs with the final state are
  affine in the start state (`runState_mixture`), so mixed start states reduce to pure ones.
* **`bad` is sticky** under reads and `extract` (`Book.bad_read`, `Book.bad_extract`), so consumers
  can use it as an identical-until-bad flag.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.extractErr₁`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.extractErr₂`: the errors of E1 and E2.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.zeroExtVec`: a vector with fresh wires at `0`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.MachineZero`: a vector of the joint register whose
  machine wires are `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.runState_mapReply`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.runState_forget`: mapping the replies, with the
  final state.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.runState_mixture`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.runState_eq_bind_pure`: `runState` is affine in
  the start state.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.zeroExtend_pureDeviceState`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.sum_run_pure`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.sum_runState_map_pure`: runs from pure states as
  path functionals.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.run_forget_recording_eq_table`: the recording
  oracle is the table oracle.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.advantage_forget_extractable_table_le` (E1),
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.advantage_forget_extractable_recording_le`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_sum_run_forget_extractable_table_le`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.succProbability_bad_le` (E2).
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Book.bad_read`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Book.bad_extract`: `bad` is sticky.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
  Matrix Finset
open scoped Kronecker NNReal ENNReal

/-! ### The errors -/

section Errors

/-- **The error of E1**: `q · 8 √(2 / 2ⁿ)`. -/
noncomputable def extractErr₁ (n q : ℕ) : ℝ≥0 :=
  q * (8 * NNReal.sqrt (2 / 2 ^ n))

/-- **The error of E2**: `ε₁ + 2 r / 2ⁿ + (32/9) q³ / 2ⁿ`. -/
noncomputable def extractErr₂ (n q r : ℕ) : ℝ≥0 :=
  extractErr₁ n q + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n)

theorem coe_extractErr₁ (n q : ℕ) : (extractErr₁ n q : ℝ) = q * (8 * √(2 / 2 ^ n)) := by
  simp [extractErr₁, Real.coe_sqrt]

theorem coe_extractErr₂ (n q r : ℕ) :
    (extractErr₂ n q r : ℝ) =
      q * (8 * √(2 / 2 ^ n)) + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n) := by
  rw [extractErr₂, NNReal.coe_add, coe_extractErr₁]
  push_cast
  rfl

end Errors

/-! ### Runs with the final state -/

section RunState

variable {O ιE : Type} {LE : ιE → Type} {E E' : ιE → Type} {WZ α : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Mapping the replies in the machine or in its caller gives the same joint law of the output
and the final machine state. -/
theorem runState_mapReply (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (f : (q : ιE) → E q → E' q) (Z : ProbOracleComp (QPorts WZ LE E') α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.mapReply f).runState Z ρ = M.runState (liftReply f Z) ρ := by
  rw [QMachine.runState, QMachine.runState]
  exact congrArg (fun Y => PMF.map Prod.fst (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (ProbOracleComp.sample M.init >>= Y) (zeroExtend ρ (Wires.card O))))
    (funext fun s => runFrom_mapReply M f Z s)

/-- **`forget` with the final state**: the run of a blind program against `forget M`, with the
final state, is the run of the lifted program against `M`. -/
theorem runState_forget {X : Type} {n a : ℕ} (M : QMachine O (fun _ : Empty => Empty)
    OracleSpec.empty (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply)
    (Z₀ : ProbOracleComp (BlindPorts X n a WZ) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (forget M).runState Z₀ ρ = M.runState (liftReply OraclePort.forgetReply Z₀) ρ :=
  runState_mapReply M _ Z₀ ρ

/-- **Running with the final state is affine in the start state** of the program's wires. -/
theorem runState_mixture (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {ι : Type} [Fintype ι] (p : PMF ι)
    (t : ι → DeviceState (Wires.card WZ) Ref Unit) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hρ : ρ.density = ∑ i, (p i).toReal • (t i).density) :
    M.runState Z ρ = p.bind fun i => M.runState Z (t i) := by
  unfold QMachine.runState
  refine map_fst_runWith_closedHandler_mixture _ p _ _ ?_
  change densityConj _ ρ.density = ∑ i, (p i).toReal • densityConj _ (t i).density
  rw [hρ, map_sum]
  simp only [LinearMap.map_smul_of_tower]

/-- **Running with the final state from pure states**: one mixture of pure states of the program's
wires serves every machine and every program on those wires. -/
theorem runState_eq_bind_pure (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∃ (p : PMF ((Fin (Wires.card WZ) → Bool) × Ref))
      (φ : (Fin (Wires.card WZ) → Bool) × Ref →
        EuclideanSpace ℂ ((Fin (Wires.card WZ) → Bool) × Ref))
      (hφ : ∀ i, ‖φ i‖ = 1),
      ∀ {O' ιE' β : Type} [Wires O'] {LE' : ιE' → Type} {E' : ιE' → Type}
        (M : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty LE' E')
        (Z : ProbOracleComp (QPorts WZ LE' E') β),
        M.runState Z ρ = p.bind fun i => M.runState Z (pureDeviceState (φ i) (hφ i)) := by
  obtain ⟨p, φ, hφ, hρ⟩ := exists_density_eq_sum_pureDeviceState ρ
  exact ⟨p, φ, hφ, fun M Z => runState_mixture M Z p _ ρ hρ⟩

end RunState

/-! ### Start states -/

section Start

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The fresh wires of a vector are `0`. -/
theorem zeroExtVec_apply_of_natAdd {a b : ℕ} (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref))
    {z : Fin (a + b) → Bool} (r : Ref) (j : Fin b) (hj : z (Fin.natAdd a j) = true) :
    (zeroExtVec b ψ).ofLp (z, r) = 0 := by
  refine embedVec_apply_of_not ψ ?_
  rintro ⟨⟨x, r'⟩, h⟩
  have h1 : zeroIndex b x (Fin.natAdd a j) = z (Fin.natAdd a j) :=
    congrArg (fun p => p.1 (Fin.natAdd a j)) h
  rw [hj] at h1
  simp [zeroIndex] at h1

omit [DecidableEq Ref] in
theorem pureDeviceState_congr {N : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℂ ((Fin N → Bool) × Ref)}
    (h : ψ₁ = ψ₂) (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    pureDeviceState ψ₁ h₁ = pureDeviceState ψ₂ h₂ := by
  subst h
  rfl

/-! #### The machine's wires at `0` -/

variable {WZ O : Type} [Wires WZ] [Wires O]

/-- **The machine's wires are `0`**: a vector of the joint register `WZ ⊕ O` that vanishes on the
basis states with a wire of `O` at `1`. -/
def MachineZero (φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ O) Ref)) : Prop :=
  ∀ z : ClosedDev (WZ ⊕ O) Ref, (∃ o : O, z.1 (Wires.equiv (Sum.inr o)) = true) → φ.ofLp z = 0

/-- **Zero-extending by a machine's register puts the machine's wires at `0`.** -/
theorem machineZero_zeroExtVec (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) :
    MachineZero (O := O) (zeroExtVec (Wires.card O) ψ) := by
  rintro ⟨z, r⟩ ⟨o, ho⟩
  exact zeroExtVec_apply_of_natAdd ψ r (Wires.equiv o) (by rwa [wires_equiv_inr] at ho)

omit [Fintype Ref] [DecidableEq Ref] in
/-- Wires of the machine at `0` are `0`. -/
theorem MachineZero.wiresZero {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ O) Ref)}
    (hφ : MachineZero φ) {p : ℕ} (w : Fin p ↪ WZ ⊕ O) (hw : ∀ i, ∃ o, w i = Sum.inr o) :
    WiresZero w φ := by
  intro z hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨o, ho⟩ := hw i
  refine hφ z ⟨o, ?_⟩
  have h := Bool.eq_true_of_ne_false hi
  simp only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    ho] at h
  exact h

variable {X : Type} [Fintype X] {n : ℕ}

omit [Fintype Ref] [DecidableEq Ref] in
/-- The database of the extractable oracle's register at `0`. -/
theorem MachineZero.dbZero {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)}
    (hφ : MachineZero φ) (z : ClosedDev (WZ ⊕ OracleWires X n) Ref)
    (hz : (jointLayout WZ).dbWires z.1 ≠ fun _ _ => false) : φ.ofLp z = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact hφ z ⟨oracleLayout.db (x, i), Bool.eq_true_of_ne_false hi⟩

omit [Fintype Ref] [DecidableEq Ref] in
/-- The scratch of the extractable oracle's register at `0`. -/
theorem MachineZero.scrZero {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)}
    (hφ : MachineZero φ) : (jointLayout (X := X) (n := n) WZ).ScrZero Ref φ := by
  intro z hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact hφ z ⟨oracleLayout.scr i, Bool.eq_true_of_ne_false hi⟩

omit [Fintype Ref] [DecidableEq Ref] in
/-- The extraction ancilla at `0`. -/
theorem MachineZero.wiresZero_jointAnc
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : MachineZero φ) :
    WiresZero (jointAnc WZ) φ :=
  hφ.wiresZero _ fun _ => ⟨_, rfl⟩

end Start

/-! ### Runs from pure states as path functionals -/

section PathForm

variable {O ιE : Type} {LE Rp : ιE → Type} [Wires O] {WZ : Type} [Wires WZ] {α : Type}
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **A machine with a fixed initial state, run from a pure state**: the expected score of the
output of `M.run` is the path functional of the hosted run from `ψ` with the machine's wires at
`0`. -/
theorem sum_run_pure [Fintype α] (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp)
    (s₀ : M.State) (hM : M.init = pure s₀) (Z : ProbOracleComp (QPorts WZ LE Rp) α)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) (s : α → ℝ) :
    ∑ b, s b * (M.run Z (pureDeviceState ψ hψ) b).toReal =
      histMass ((M.host WZ).runFrom Z s₀) (zeroExtVec (Wires.card O) ψ) fun o => s o.1 := by
  rw [QMachine.run_of_init_pure M Z _ s₀ hM, zeroExtend_pureDeviceState _ ψ hψ,
    ← histMass_eq_sum_runWith, histMass_map]
  rfl

/-- **The same with the final state**: the expected score of a finite readout `g` of the output and
the machine's final state is the path functional of the hosted run, scored by `s ∘ g`. -/
theorem sum_runState_map_pure (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp)
    (s₀ : M.State) (hM : M.init = pure s₀) (Z : ProbOracleComp (QPorts WZ LE Rp) α)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) {γ : Type} [Fintype γ]
    (g : α × M.State → γ) (s : γ → ℝ) :
    ∑ c, s c * ((M.runState Z (pureDeviceState ψ hψ)).map g c).toReal =
      histMass ((M.host WZ).runFrom Z s₀) (zeroExtVec (Wires.card O) ψ) fun o => s (g o) := by
  refine Eq.trans ?_ (histMass_map g _ _ s)
  rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, hM, ProbComp.eval_pure,
    PMF.pure_bind, zeroExtend_pureDeviceState _ ψ hψ, PMF.map_comp,
    histMass_eq_sum_runWith (V := WZ ⊕ O) _ _ ((norm_zeroExtVec (Wires.card O) ψ).trans hψ),
    ProbOracleComp.runWith_map,
    PMF.map_comp]
  rfl

end PathForm

/-! ### The bound of `Final.lean` from the database at `0` -/

section DBZero

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}
  (L : DBLayout V X n) {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **A vector with the database at `0` is compressed** (`compressed_zeroVec`, for any such
vector). -/
theorem compressed_of_dbZero {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hdb : ∀ z : ClosedDev V Ref, L.dbWires z.1 ≠ (fun _ _ => false) → φ.ofLp z = 0) :
    L.Compressed Ref φ := by
  intro x
  ext z
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, WithLp.ofLp_zero,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases h0 : L.dbWires z'.1 = fun _ _ => false
  · have hw : L.dbWires z'.1 x = regEmbed n none := by
      rw [regEmbed_none, h0]
    have hb : L.badOp Ref x z z' = 0 := by
      rw [DBLayout.badOp, DBLayout.regOp, DBLayout.dbOp_apply, TableRegister.tableOp_apply, hw,
        blockEmbed_plusProj_apply_none]
      split_ifs <;> rfl
    rw [hb, zero_mul]
  · rw [hdb z' h0, mul_zero]

omit [LinearOrder X] [Fintype Ref] [DecidableEq Ref] in
/-- **A vector with the database at `0` is `0`-sparse.** -/
theorem cSparse_of_dbZero {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hdb : ∀ z : ClosedDev V Ref, L.dbWires z.1 ≠ (fun _ _ => false) → φ.ofLp z = 0) :
    L.CSparse Ref 0 φ := by
  intro z hz
  refine hdb z fun h0 => ?_
  have hd : dbDec (L.dbWires z.1) = fun _ => none := by
    funext x
    have hx : L.dbWires z.1 x = fun _ => false := by
      rw [h0]
    simp [dbDec, hx, regDec]
  rw [hd] at hz
  simp [dbSize] at hz

/-- **A vector with the database at `0` has no collision.** -/
theorem colProj_of_dbZero {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hdb : ∀ z : ClosedDev V Ref, L.dbWires z.1 ≠ (fun _ _ => false) → φ.ofLp z = 0) :
    (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin φ = 0 :=
  DBLayout.colProj_apply_eq_zero_of_cSparse_one fun z hz =>
    cSparse_of_dbZero L hdb z (by omega)

variable {L} {α : Type} {cutOf : α → Option (Fin n → Bool)} {log : α → Finset X}

/-- **DFMS Prop 4.5 (game `G1`) from any vector with the database and the scratch at `0`**: the
bound of `Logged.sum_firstHit_le`, which `Final.lean` states from `|0⟩`, scaled by `‖φ‖²`. -/
theorem Logged.sum_firstHit_le_of_dbZero {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (hY : Logged L cutOf log none ∅ q r Y) {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hdb : ∀ z : ClosedDev V Ref, L.dbWires z.1 ≠ (fun _ _ => false) → φ.ofLp z = 0)
    (hs : L.ScrZero Ref φ) :
    ∑ h : History Y, History.weight Y h *
        ∑ ξ, (if ∃ x ∈ log (History.output Y h), ξ ≠ some x then (1 : ℝ) else 0) *
          ‖(L.firstHitMeas Ref ((cutOf (History.output Y h)).getD fun _ => false) ξ).toEuclideanLin
            ((placedKraus Ref Y h).toEuclideanLin φ)‖ ^ 2 ≤
      (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n) * ‖φ‖ ^ 2 := by
  have h3 := hY.sum_norm_sq_one_sub_valueIs_le (compressed_of_dbZero L hdb) hs (by simp)
  have h4 := hY.dbLocal.sum_norm_sq_colProj_le (cSparse_of_dbZero L hdb) (colProj_of_dbZero L hdb)
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at h3
  refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (sum_firstHitMeas_le L _ _ _) (History.weight_nonneg Y h)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact (add_le_add h4 h3).trans_eq (by ring)

end DBZero

/-! ### Budgets -/

section Budget

/-- **Every program with finite replies has a budget**, for every cost. -/
theorem exists_isCostBounded {ι : Type} {spec : ι → Type} {α : Type} (cost : ι → ℕ)
    (hfin : ∀ q, Finite (spec q)) (Z : OracleComp spec α) :
    ∃ k, OracleComp.IsCostBounded cost Z k := by
  induction Z using PFunctor.FreeM.rec with
  | pure a => exact ⟨0, .pure a 0⟩
  | liftBind q cont ih =>
    choose k hk using ih
    have := hfin q
    obtain ⟨K, hK⟩ := Finite.exists_le k
    refine ⟨K + cost q, OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_add_left _ _,
      fun i => ?_⟩⟩
    rw [Nat.add_sub_cancel]
    exact (hk i).mono (hK i)

variable {X : Type} {n a : ℕ} {WZ : Type}

/-- The replies of the oracles' ports, and of the device, are finite. -/
theorem finite_oraclePorts [Finite X]
    (qq : ℕ ⊕ (QOp WZ ⊕ (Σ q : OraclePort X n, OraclePort.Lend a q ↪ WZ))) :
    Finite (probOracleSpec (OraclePorts X n a WZ) qq) := by
  rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
  · exact (inferInstance : Finite (Fin (k + 1)))
  · exact (inferInstance : Finite Unit)
  · exact (inferInstance : Finite (Fin k → Bool))
  · cases p with
    | query => exact (inferInstance : Finite Unit)
    | read x => exact (inferInstance : Finite (Fin n → Bool))
    | extract t => exact (inferInstance : Finite (Option X))

end Budget

/-! ### The recording oracle is the table oracle -/

section Exact

variable {W V : Type} [Wires W] [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}
  {α γ : Type}

omit [Wires W] in
/-- **A coupling maps through the outputs.** -/
theorem Couples.map {L : DBLayout V X n} {ι : W ↪ V} {q r : ℕ}
    {Y : TableRegister.Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts W) α}
    {Y' : ProbOracleComp (ClosedPorts V) α} (f : α → γ) (h : Couples L ι q r Y Y') :
    Couples L ι q r (fun T => f <$> Y T) (f <$> Y') := by
  induction h with
  | pure a => exact .pure (f a)
  | mono hq hr _ ih => exact .mono hq hr ih
  | sample k cont cont' _ ih =>
    exact .sample k (fun T i => f <$> cont T i) (fun i => f <$> cont' i) ih
  | measure w cont cont' _ ih =>
    exact .measure w (fun T x => f <$> cont T x) (fun x => f <$> cont' x) ih
  | same w U cont cont' _ ih =>
    exact .same w U (fun T x => f <$> cont T x) (fun x => f <$> cont' x) ih
  | query aw ow hq addr cont cont' _ ih =>
    exact .query aw ow hq addr (fun T x => f <$> cont T x) (fun x => f <$> cont' x) ih
  | read x cont cont' _ ih =>
    exact .read x (fun v T => f <$> cont v T) (fun v => f <$> cont' v) ih

variable {a : ℕ} (addr : (Fin a → Bool) → Option X) {WZ : Type} [Wires WZ] {β : Type}
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

omit [LinearOrder X] in
/-- The program's wires of the table oracle's joint register sit first in the extractable
oracle's. -/
theorem progPos_progEmb (i : Fin (Wires.card WZ)) :
    progPos (progEmb (X := X) (n := n) WZ) (Fin.castAdd 0 i) =
      Fin.castAdd (Wires.card (OracleWires X n)) i := by
  have h1 : Wires.equiv (W := WZ ⊕ Empty) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) =
      Fin.castAdd 0 i := by
    rw [wires_equiv_inl, Equiv.apply_symm_apply]
    rfl
  rw [← h1, progPos_equiv]
  change Wires.equiv (W := WZ ⊕ OracleWires X n) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) = _
  rw [wires_equiv_inl, Equiv.apply_symm_apply]

omit [LinearOrder X] [Fintype Ref] [DecidableEq Ref] in
/-- **The program's register alone, in the extractable oracle's joint register**: its wires
first, every other wire `0`. -/
theorem devEmb_progEmb (zW : Fin (Wires.card (WZ ⊕ Empty)) → Bool) (r : Ref) :
    DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ) (zW, r) =
      (zeroIndex (Wires.card (OracleWires X n))
        (fun i : Fin (Wires.card WZ) => zW (Fin.castAdd 0 i)), r) := by
  refine Prod.ext ?_ rfl
  funext j
  change DBLayout.assemble (jointLayout WZ) (progEmb WZ) zW (dbEmbed X n fun _ => none) j = _
  induction j using Fin.addCases with
  | left i =>
    have h := DBLayout.assemble_progPos (jointLayout (X := X) (n := n) WZ) (progEmb WZ) zW
      (dbEmbed X n fun _ => none) (Fin.castAdd 0 i)
    rw [progPos_progEmb] at h
    rw [h]
    exact (Fin.append_left (fun i => zW (Fin.castAdd 0 i)) (fun _ => false) i).symm
  | right k =>
    by_cases hdb : ∃ p, (jointLayout (X := X) (n := n) WZ).dbPos p = Fin.natAdd _ k
    · obtain ⟨p, hp⟩ := hdb
      rw [← hp, (avoids_progEmb WZ).assemble_dbPos, hp]
      simp [zeroIndex]
    · rw [DBLayout.assemble_of_not _ _ _ _ _ hdb]
      · simp [zeroIndex]
      · rintro ⟨i, hi⟩
        rw [show i = Fin.castAdd 0 (i : Fin (Wires.card WZ)) from rfl, progPos_progEmb] at hi
        exact absurd (congrArg Fin.val hi) (by simp; omega)

omit [LinearOrder X] in
/-- **The bridge's start state is the extractable oracle's**: the program's state with the table
oracle's (empty) register, embedded with every other wire `0`, is the program's state with the
extractable oracle's register at `0`. -/
theorem embedVec_devEmb_zeroExtVec (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) :
    embedVec (DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ))
        (zeroExtVec (Wires.card Empty) ψ) =
      zeroExtVec (Wires.card (OracleWires X n)) ψ := by
  ext ⟨z, r⟩
  by_cases hz : ∃ x, zeroIndex (Wires.card (OracleWires X n)) x = z
  · obtain ⟨x, rfl⟩ := hz
    have h1 : ((zeroIndex (Wires.card (OracleWires X n)) x, r) :
        ClosedDev (WZ ⊕ OracleWires X n) Ref) =
        DBLayout.devEmb Ref (avoids_progEmb (X := X) (n := n) WZ)
          (zeroIndex (Wires.card Empty) x, r) := by
      rw [devEmb_progEmb]
      congr 2
      funext i
      exact (Fin.append_left x (fun _ => false) i).symm
    have hR : (zeroExtVec (Wires.card (OracleWires X n)) ψ).ofLp
        (zeroIndex (Wires.card (OracleWires X n)) x, r) = ψ.ofLp (x, r) :=
      embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
    rw [hR, h1, embedVec_apply_embed]
    exact embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
  · rw [embedVec_apply_of_not, zeroExtVec, embedVec_apply_of_not]
    · rintro ⟨⟨x, r'⟩, h⟩
      exact hz ⟨x, congrArg Prod.fst h⟩
    · rintro ⟨⟨zW, r'⟩, h⟩
      rw [devEmb_progEmb] at h
      exact hz ⟨_, congrArg Prod.fst h⟩

/-- **The recording oracle is the table oracle from a pure state**, for every program. -/
theorem run_recording_eq_table_pure [Finite β] (Z : ProbOracleComp (OraclePorts X n a WZ) β)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) :
    (RecordingOracle n addr).run Z (pureDeviceState ψ hψ) =
      (TableOracle n addr).run Z (pureDeviceState ψ hψ) := by
  obtain ⟨q, hq⟩ := exists_isCostBounded (portCost OraclePort.cost) finite_oraclePorts Z
  have hc := (couples_runFrom addr hq (isCostBounded_readCost hq) Book.init).map Prod.fst
  have hT : (fun T => Prod.fst <$> ((fun x => (x.1, x.2.2)) <$>
      ((TableOracle n addr).host WZ).runFrom Z (T, Book.init))) =
      fun T => Prod.fst <$> ((TableOracle n addr).host WZ).runFrom Z (T, Book.init) :=
    funext fun T => by rw [Functor.map_map]
  rw [hT] at hc
  have hψ' := (norm_zeroExtVec (Wires.card Empty) ψ).trans hψ
  have hlaw := fun b => hc.law_eq Ref (avoids_progEmb WZ) hψ' b
  simp only [pureDeviceState_congr (by rw [DBLayout.bridge_allPlus, embedVec_devEmb_zeroExtVec])
    (DBLayout.norm_bridge_allPlus Ref (avoids_progEmb WZ) hψ')
    ((norm_zeroExtVec (Wires.card (OracleWires X n)) ψ).trans hψ)] at hlaw
  rw [QMachine.run_of_init_pure _ Z _ Book.init rfl,
    QMachine.run_of_init_map _ Z _ (ProbComp.uniform _) (fun T => (T, Book.init)) rfl,
    zeroExtend_pureDeviceState, zeroExtend_pureDeviceState]
  ext b
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun T _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]
  exact (hlaw b).symm

/-- **The recording oracle is the table oracle**, exactly: for every blind program with finite
outputs and every start state of its wires, `forget` of the recording oracle (`G1`) and `forget`
of the table oracle have the same output law. -/
theorem run_forget_recording_eq_table [Finite β] (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (forget (RecordingOracle n addr)).run Z₀ ρ = (forget (TableOracle n addr)).run Z₀ ρ := by
  rw [forget, forget, run_mapReply, run_mapReply]
  obtain ⟨p, φ, hφ, hρ⟩ := QMachine.run_eq_bind_pure ρ
  rw [hρ (RecordingOracle n addr), hρ (TableOracle n addr)]
  exact congrArg p.bind (funext fun i => run_recording_eq_table_pure addr _ (hφ i))

end Exact

/-! ### Mixtures -/

section Mixture

variable {ι β : Type}

/-- The expected score of a mixture is the mixture of the expected scores. -/
theorem sum_bind_toReal [Fintype ι] [Fintype β] (p : PMF ι) (L : ι → PMF β) (s : β → ℝ) :
    ∑ z, s z * ((p.bind L) z).toReal = ∑ i, (p i).toReal * ∑ z, s z * (L i z).toReal := by
  simpa only [mul_comm] using Cslib.Probability.PMF.sum_bind_mul p L s

/-- **Expected scores of two mixtures** with the same weights are as close as the components. -/
theorem abs_sum_bind_sub_le [Finite ι] [Fintype β] (p : PMF ι) (L₁ L₂ : ι → PMF β) (s : β → ℝ)
    {ε : ℝ} (h : ∀ i, |∑ z, s z * (L₁ i z).toReal - ∑ z, s z * (L₂ i z).toReal| ≤ ε) :
    |∑ z, s z * ((p.bind L₁) z).toReal - ∑ z, s z * ((p.bind L₂) z).toReal| ≤ ε := by
  have := Fintype.ofFinite ι
  rw [sum_bind_toReal, sum_bind_toReal, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |(p i).toReal * ∑ z, s z * (L₁ i z).toReal -
        (p i).toReal * ∑ z, s z * (L₂ i z).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (p i).toReal * ε := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **A success probability bounded on every component** is bounded on the mixture. -/
theorem succProbability_bind_le (p : PMF ι) (L : ι → Game) {ε : ℝ≥0}
    (h : ∀ i, Game.succProbability (L i) ≤ ε) : Game.succProbability (p.bind L) ≤ ε := by
  have h' : ∀ i, L i true ≤ ε := fun i => by
    rw [← ENNReal.coe_toNNReal ((L i).apply_ne_top true)]
    exact ENNReal.coe_le_coe.mpr (h i)
  have hb : (p.bind L) true ≤ ε := by
    rw [PMF.bind_apply]
    calc ∑' i, p i * L i true ≤ ∑' i, p i * (ε : ℝ≥0∞) :=
          tsum_le_tsum fun i => by gcongr; exact h' i
      _ = ε := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hb).trans_eq (ENNReal.toNNReal_coe _)

end Mixture

/-! ### E1 -/

section E1

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (addr : (Fin a → Bool) → Option X)
  {WZ : Type} [Wires WZ] {β : Type} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **E1's swap from a pure state**: `abs_sum_run_forget_sub_le` from every unit vector of the
program's wires and the reference. -/
theorem abs_sum_run_forget_sub_le_of_pure [Fintype β] (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (s : β → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) :
    |∑ z, s z * ((forget (ExtractableOracle n addr)).run Z₀ (pureDeviceState ψ hψ) z).toReal -
      ∑ z, s z * ((forget (RecordingOracle n addr)).run Z₀ (pureDeviceState ψ hψ) z).toReal| ≤
      extractErr₁ n q := by
  rw [forget, forget, run_mapReply, run_mapReply,
    sum_run_pure (ExtractableOracle n addr) Book.init rfl _ hψ,
    sum_run_pure (RecordingOracle n addr) Book.init rfl _ hψ, coe_extractErr₁]
  have h := abs_histMass_extractable_sub_recording_le addr Ref Z₀
    (isCostBounded_liftReply _ _ hZ) s hs0 hs1
    (machineZero_zeroExtVec ψ).wiresZero_jointAnc
  rwa [norm_zeroExtVec, hψ, one_pow, mul_one] at h

/-- **E1, scores, against the recording oracle**: for a blind program with at most `q` queries and
reads, a score with values in `[0, 1]` and every start state, the expected scores of the output
against `forget` of the extractable oracle and of the recording oracle differ by at most `ε₁`. -/
theorem abs_sum_run_forget_extractable_recording_le [Fintype β]
    (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (s : β → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    |∑ z, s z * ((forget (ExtractableOracle n addr)).run Z₀ ρ z).toReal -
      ∑ z, s z * ((forget (RecordingOracle n addr)).run Z₀ ρ z).toReal| ≤ extractErr₁ n q := by
  obtain ⟨p, φ, hφ, hρ⟩ := QMachine.run_eq_bind_pure ρ
  rw [hρ (forget (ExtractableOracle n addr)), hρ (forget (RecordingOracle n addr))]
  exact abs_sum_bind_sub_le p _ _ s fun i =>
    abs_sum_run_forget_sub_le_of_pure addr Z₀ hZ s hs0 hs1 (hφ i)

/-- **E1, scores**: for a blind program with at most `q` queries and reads, a score with values in
`[0, 1]` and every start state, the expected scores of the output against `forget` of the
extractable oracle and of the table oracle differ by at most `ε₁`. -/
theorem abs_sum_run_forget_extractable_table_le [Fintype β]
    (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (s : β → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    |∑ z, s z * ((forget (ExtractableOracle n addr)).run Z₀ ρ z).toReal -
      ∑ z, s z * ((forget (TableOracle n addr)).run Z₀ ρ z).toReal| ≤ extractErr₁ n q := by
  rw [← run_forget_recording_eq_table]
  exact abs_sum_run_forget_extractable_recording_le addr Z₀ hZ s hs0 hs1 ρ

/-- **E1 against the recording oracle**: for a blind program with at most `q` queries and reads
and every start state, `forget` of the extractable oracle and of the recording oracle are told
apart with advantage at most `ε₁`. -/
theorem advantage_forget_extractable_recording_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) Bool)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.advantage ((forget (ExtractableOracle n addr)).run Z₀ ρ)
      ((forget (RecordingOracle n addr)).run Z₀ ρ) ≤ extractErr₁ n q := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability]
  have h := abs_sum_run_forget_extractable_recording_le addr Z₀ hZ (fun b => if b then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num) ρ
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
    add_zero] using h

/-- For the identity target relation, a Boolean client with a hidden extraction reply distinguishes
the extractable and table oracles with advantage at most `8 q √(2 / 2ⁿ)`. Here `q` bounds the
total number of coherent queries and classical reads. This is the first guarantee of this
module's variant of [DonFehrMajenzSchaffner2022], Corollary 4.7. -/
theorem advantage_forget_extractable_table_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) Bool)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.advantage ((forget (ExtractableOracle n addr)).run Z₀ ρ)
      ((forget (TableOracle n addr)).run Z₀ ρ) ≤ extractErr₁ n q := by
  rw [← run_forget_recording_eq_table]
  exact advantage_forget_extractable_recording_le addr Z₀ hZ ρ

end E1

/-! ### E2 -/

section E2

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (addr : (Fin a → Bool) → Option X)
  {WZ : Type} [Wires WZ] {β : Type} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The bad event of the extractable oracle from any vector with the oracle's register at `0`**:
`histMass_bad_le`, from every unit vector whose machine wires are `0`. -/
theorem histMass_bad_le_of_machineZero (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost)
      (liftReply OraclePort.forgetReply Z₀) r)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ0 : MachineZero φ)
    (hφ : ‖φ‖ = 1) :
    histMass (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ
        (fun o => if o.2.bad then 1 else 0) ≤
      q * (8 * √(2 / 2 ^ n)) + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n) := by
  have h1 := abs_histMass_bad_sub_le addr Ref Z₀ hZ hφ0.wiresZero_jointAnc
  have h2 := (logged_runFrom addr hZ hZr Book.init fun _ => rfl).sum_firstHit_le_of_dbZero
    hφ0.dbZero hφ0.scrZero
  rw [hφ, one_pow, mul_one] at h1 h2
  have h3 := (abs_sub_le_iff.mp h1).1
  calc _ = _ - _ + _ := (sub_add_cancel _ _).symm
    _ ≤ _ := add_le_add h3 h2

/-- **E2 from a pure state.** -/
theorem succProbability_bad_le_of_pure (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost) Z₀ r)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) :
    Game.succProbability (((forget (ExtractableOracle n addr)).runState Z₀
      (pureDeviceState ψ hψ)).map fun x => x.2.bad) ≤ extractErr₂ n q r := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, coe_extractErr₂, runState_forget]
  have h := sum_runState_map_pure (ExtractableOracle n addr) Book.init rfl
    (liftReply OraclePort.forgetReply Z₀) hψ (fun x => x.2.bad) (fun b => if b then 1 else 0)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
    add_zero] at h
  refine h.le.trans ?_
  exact histMass_bad_le_of_machineZero addr Z₀ (isCostBounded_liftReply _ _ hZ)
    (isCostBounded_liftReply _ _ hZr) (machineZero_zeroExtVec ψ)
    ((norm_zeroExtVec (Wires.card (OracleWires X n)) ψ).trans hψ)

/-- For the identity target relation and a hidden extraction reply, the probability of a
post-extraction read returning the target at an address different from the extracted address
is at most `extractErr₂ n q r`. The client makes at most `q` queries and reads, including at
most `r` reads. This specializes the failure event in [DonFehrMajenzSchaffner2022],
Corollary 4.7 to the reads tracked in `Book.bad`. -/
theorem succProbability_bad_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z₀ q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost) Z₀ r)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.succProbability (((forget (ExtractableOracle n addr)).runState Z₀ ρ).map
      fun x => x.2.bad) ≤ extractErr₂ n q r := by
  obtain ⟨p, φ, hφ, hρ⟩ := runState_eq_bind_pure ρ
  rw [hρ (forget (ExtractableOracle n addr)), PMF.map_bind]
  exact succProbability_bind_le p _ fun i =>
    succProbability_bad_le_of_pure addr Z₀ hZ hZr (hφ i)

end E2

/-! ### `bad` is sticky -/

namespace Book

variable {X : Type} [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
/-- `extract` keeps `bad`. -/
@[simp] theorem extract_bad (b : Book X n) (t : Fin n → Bool) (xh : Option X) :
    (b.extract t xh).bad = b.bad := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | c <;> rfl

/-- **A read keeps `bad` raised.** -/
theorem bad_read {b : Book X n} (hb : b.bad = true) (x : X) (v : Fin n → Bool) :
    (b.read x v).bad = true := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · exact hb
  · change bad = true at hb
    by_cases hv : v = t
    · simp [Book.read, hv, hb]
    · simp [Book.read, hv, hb]

omit [DecidableEq X] in
/-- **`extract` keeps `bad` raised.** -/
theorem bad_extract {b : Book X n} (hb : b.bad = true) (t : Fin n → Bool) (xh : Option X) :
    (b.extract t xh).bad = true := by
  rw [extract_bad]
  exact hb

end Book

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
