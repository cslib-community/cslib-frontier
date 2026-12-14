/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.WirePos
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Program

/-!
# Lowering typed quantum programs to device words

A typed quantum program `ProbOracleComp (QPorts V LI I) α` acts on a register whose wires are named
by `V`, by device operations `QOp V` and by calls of a quantum port that lend wires. cslib's native
quantum device (`Cslib.Quantum.DeviceRequest`, `Cslib.Quantum.deviceWordHandler`) is a word oracle
with three channels (gate, query, measure): gate payloads are `encPhaseGateCode`, wire indices are
unary, and a measurement reads one wire. `qLowerWith` is the parallel of
`ProbOracleComp.lowerWith`: it places the register at the word positions `pos : WirePos V` and
lowers the program by `ProbOracleComp.simulate`, one typed call at a time.

## Modelling decisions

* **Partial lowering.** A unitary of a typed program is an arbitrary `Gate k`. It is lowered to one
  gate request when some elementary gate code denotes it at the positions of its wires
  (`CodeDenotes`), and to no request otherwise. To preserve semantics, the caller must
  establish `IsElementaryReq` for each request so that no unitary is skipped. Any elementary gate
  is denoted at every list of distinct positions (`Elementary.exists_codeDenotes`).
* **Gate codes.** The code of a unitary at given positions is explicit in the positions: one
  reference code per gate, chosen once at the positions `0, …, k - 1` (`refGateCode`), with its
  wires moved to the positions (`gateCodeAt`, by `remapCode`). The choice depends on the gate only,
  so moving a fixed gate requires only remapping its wire indices.
* **Measurements.** A `k`-wire measurement is lowered to `k` single-wire measure requests, in the
  order of its wires (`measureBits`).
* **Port calls.** A port call sends the classical query word and the list of the lent wires'
  positions, each in unary, in the lending order `lend i : LI i ≃ Fin (lendCard i)`. Its reply is
  truncated to `limit` bits and decoded, as in `WordInterface.lowerQuery`.

## Main definitions

* `Elementary`, `CodeDenotes`: elementary gates, and a code denoting a gate at given positions.
* `refGateCode`, `gateCodeAt`: the code of a gate, at reference and at given positions.
* `measureBits`, `lowerOp`: one device operation as device words.
* `qLowerQuery`, `qLowerWith`: the lowering of a typed quantum program.
* `IsElementaryReq`: the side condition of the semantic bridge.

## Main results

* `qLowerWith_pure`, `qLowerWith_sample`, `qLowerWith_bind`, `qLowerWith_option_elim`,
  `qLowerWith_ite`, `support_qLowerWith_subset`: as `ProbOracleComp.lowerWith_*`.
* `Elementary.exists_codeDenotes`, `CodeDenotes.exists_toPlacedGate?`: elementary gates at any
  distinct positions, decoded on any register containing them.
* `codeDenotes_gateCodeAt`, `lowerOp_unitary`: an elementary unitary is lowered to the gate request
  of `gateCodeAt` at its wires' positions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Elementary gates and their codes -/

/-- **Elementary gates**: the gates denoted by cslib's well-formed gate codes with phase gates
(`PhaseGateCode`): Hadamard, NOT, CNOT, Toffoli, the phase gate `S`, its controlled form, and
their inverses. -/
@[expose]
def Elementary {k : ℕ} (U : Gate k) : Prop :=
  ∃ (N : ℕ) (c : PhaseGateCode) (g : PlacedGate N),
    PhaseGateCode.toPlacedGate? N c = some g ∧ (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨k, U⟩

/-- The gate code `c` denotes the gate `U` on the wires at the positions `wires`, in order. -/
@[expose]
def CodeDenotes {k : ℕ} (c : PhaseGateCode) (wires : Fin k → ℕ) (U : Gate k) : Prop :=
  ∃ (N : ℕ) (g : PlacedGate N), PhaseGateCode.toPlacedGate? N c = some g ∧
    (⟨g.arity, (g.gate, fun i => (g.wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
      ⟨k, (U, wires)⟩

/-- Move the wires of a gate code along `φ`. -/
@[expose]
def remapCode (φ : ℕ → ℕ) : PhaseGateCode → PhaseGateCode
  | ⟨b, h, t, cs⟩ => ⟨b, h, φ t, cs.map φ⟩

@[simp] theorem remapCode_id (c : PhaseGateCode) : remapCode id c = c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp [remapCode]

/-- Two gates with positions agree once their arities, gates and positions do. -/
private theorem sigma_eq_of_fin {a : ℕ} (U : Gate a) {p q : Fin a → ℕ} (h : ∀ i, p i = q i) :
    (⟨a, (U, p)⟩ : Σ a, Gate a × (Fin a → ℕ)) = ⟨a, (U, q)⟩ :=
  congrArg (fun r => (⟨a, (U, r)⟩ : Σ a, Gate a × (Fin a → ℕ))) (funext h)

/-- A controlled phase gate placed at `e` acts on every wire of `e`. (`PlacedGate.ctrlPhase` is not
exposed; this follows from its matrix entries.) -/
private theorem ctrlPhase_wires_surj {m k : ℕ} (inv : Bool) (e : Fin k ↪ Fin m) (j : Fin k) :
    ∃ i, (PlacedGate.ctrlPhase inv e).wires i = e j := by
  by_contra hne
  simp only [not_exists] at hne
  let x : Fin m → Bool := fun _ => true
  let x' : Fin m → Bool := Function.update x (e j) false
  have hw : x' ∘ (PlacedGate.ctrlPhase inv e).wires = x ∘ (PlacedGate.ctrlPhase inv e).wires := by
    funext i
    simp only [Function.comp_apply, x', Function.update_of_ne (hne i)]
  have key : ((PlacedGate.ctrlPhase inv e).matrix : Matrix _ _ ℂ) x' x' =
      ((PlacedGate.ctrlPhase inv e).matrix : Matrix _ _ ℂ) x x := by
    rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply, ite_eq_left (fun _ _ => rfl),
      ite_eq_left (fun _ _ => rfl), hw]
  have hx' : ¬ ∀ i, x' (e i) = true := fun h => by simpa [x'] using h j
  rw [PlacedGate.ctrlPhase_matrix_apply, PlacedGate.ctrlPhase_matrix_apply, ite_eq_left rfl,
    ite_eq_left rfl, ite_eq_right hx', ite_eq_left (fun _ => rfl)] at key
  cases inv <;> simp [Complex.ext_iff] at key

/-- A controlled phase gate at `A` is the one at the identity, moved along `A`. -/
private theorem ctrlPhase_eq_mapWires {m k : ℕ} (inv : Bool) (A : Fin k ↪ Fin m) :
    PlacedGate.ctrlPhase inv A =
      (PlacedGate.ctrlPhase inv (Function.Embedding.refl (Fin k))).mapWires A := by
  rw [PlacedGate.mapWires_ctrlPhase, Function.Embedding.refl_trans]

/-- Controlled phase gates at `A` and at `A'` have the same gate, at positions moved by `φ`. -/
private theorem ctrlPhase_sigma {m m' k : ℕ} (inv : Bool) (A : Fin k ↪ Fin m) (A' : Fin k ↪ Fin m')
    (φ : ℕ → ℕ) (h : ∀ j, (A' j : ℕ) = φ (A j)) :
    (⟨(PlacedGate.ctrlPhase inv A').arity, ((PlacedGate.ctrlPhase inv A').gate,
        fun i => ((PlacedGate.ctrlPhase inv A').wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
      ⟨(PlacedGate.ctrlPhase inv A).arity, ((PlacedGate.ctrlPhase inv A).gate,
        fun i => φ ((PlacedGate.ctrlPhase inv A).wires i))⟩ := by
  rw [ctrlPhase_eq_mapWires inv A, ctrlPhase_eq_mapWires inv A']
  exact congrArg (fun r => (⟨_, (_, r)⟩ : Σ a, Gate a × (Fin a → ℕ))) (funext fun i => h _)

/-- Bounds and distinctness on the wires of a controlled phase gate are those on its placement. -/
private theorem ctrlPhase_bounds {m₀ m₁ k : ℕ} {inv : Bool} {e : Fin k ↪ Fin m₀} {φ : ℕ → ℕ}
    (hinj : ∀ i j, φ ((PlacedGate.ctrlPhase inv e).wires i) =
      φ ((PlacedGate.ctrlPhase inv e).wires j) → i = j)
    (hlt : ∀ i, φ ((PlacedGate.ctrlPhase inv e).wires i) < m₁) :
    (∀ j, φ (e j) < m₁) ∧ ∀ j j', φ (e j) = φ (e j') → j = j' := by
  refine ⟨fun j => ?_, fun j j' h => ?_⟩
  · obtain ⟨i, hi⟩ := ctrlPhase_wires_surj inv e j
    have := hlt i
    rwa [hi] at this
  · obtain ⟨i, hi⟩ := ctrlPhase_wires_surj inv e j
    obtain ⟨i', hi'⟩ := ctrlPhase_wires_surj inv e j'
    have hii := hinj i i' (by rw [hi, hi']; exact h)
    rw [hii, hi'] at hi
    exact e.injective hi.symm

/-- **Moving the wires of a gate code**: a code that decodes on `m₀` wires, moved along a map
that keeps its wires distinct and below `m₁`, decodes on `m₁` wires to the same gate at the moved
positions. -/
theorem toPlacedGate?_remapCode {m₀ m₁ : ℕ} {c : PhaseGateCode} {g : PlacedGate m₀}
    (hg : PhaseGateCode.toPlacedGate? m₀ c = some g) (φ : ℕ → ℕ)
    (hinj : ∀ i j, φ (g.wires i) = φ (g.wires j) → i = j) (hlt : ∀ i, φ (g.wires i) < m₁) :
    ∃ g' : PlacedGate m₁, PhaseGateCode.toPlacedGate? m₁ (remapCode φ c) = some g' ∧
      (⟨g'.arity, (g'.gate, fun i => (g'.wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
        ⟨g.arity, (g.gate, fun i => φ (g.wires i))⟩ := by
  obtain ⟨b, h, t, cs⟩ := c
  cases b with
  | false =>
    match cs, h, hg with
    | [], h, hg =>
      -- A Hadamard gate and a NOT gate both occupy just the target wire.
      cases h
      all_goals
        simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?] at hg
        split_ifs at hg with h0
        obtain rfl := Option.some.inj hg
        have h1 : φ t < m₁ := hlt ⟨0, Nat.lt_of_sub_eq_succ rfl⟩
        simp only [remapCode, List.map_nil, PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?]
        rw [dite_eq_left h1]
        exact ⟨_, rfl, sigma_eq_of_fin _ fun i => by fin_cases i; rfl⟩
    | [c₁], false, hg =>
      simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?] at hg
      split_ifs at hg with h0
      obtain rfl := Option.some.inj hg
      have h1 : φ c₁ < m₁ ∧ φ t < m₁ ∧ φ c₁ ≠ φ t :=
        ⟨hlt ⟨0, Nat.lt_of_sub_eq_succ rfl⟩, hlt ⟨1, Nat.lt_of_sub_eq_succ rfl⟩,
         fun h => absurd (Fin.mk.inj_iff.mp
           (hinj ⟨0, Nat.lt_of_sub_eq_succ rfl⟩ ⟨1, Nat.lt_of_sub_eq_succ rfl⟩ h)) (by decide)⟩
      simp only [remapCode, List.map_cons, List.map_nil, PhaseGateCode.toPlacedGate?,
        GateCode.toPlacedGate?]
      rw [dite_eq_left h1]
      exact ⟨_, rfl, sigma_eq_of_fin _ fun i => by fin_cases i <;> rfl⟩
    | [c₁, c₂], false, hg =>
      simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?] at hg
      split_ifs at hg with h0
      obtain rfl := Option.some.inj hg
      have l0 : 0 < 3 := by decide
      have l1 : 1 < 3 := by decide
      have l2 : 2 < 3 := by decide
      have h1 : φ c₁ < m₁ ∧ φ c₂ < m₁ ∧ φ t < m₁ ∧ φ c₁ ≠ φ c₂ ∧ φ c₁ ≠ φ t ∧ φ c₂ ≠ φ t :=
        ⟨hlt ⟨0, l0⟩, hlt ⟨1, l1⟩, hlt ⟨2, l2⟩,
         fun h => absurd (Fin.mk.inj_iff.mp (hinj ⟨0, l0⟩ ⟨1, l1⟩ h)) (by decide),
         fun h => absurd (Fin.mk.inj_iff.mp (hinj ⟨0, l0⟩ ⟨2, l2⟩ h)) (by decide),
         fun h => absurd (Fin.mk.inj_iff.mp (hinj ⟨1, l1⟩ ⟨2, l2⟩ h)) (by decide)⟩
      simp only [remapCode, List.map_cons, List.map_nil, PhaseGateCode.toPlacedGate?,
        GateCode.toPlacedGate?]
      rw [dite_eq_left h1]
      exact ⟨_, rfl, sigma_eq_of_fin _ fun i => by fin_cases i <;> rfl⟩
    | _ :: _, true, hg | _ :: _ :: _ :: _, false, hg =>
      simp [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?] at hg
  | true =>
    match cs, hg with
    | [], hg =>
      simp only [PhaseGateCode.toPlacedGate?] at hg
      split_ifs at hg with h0
      obtain rfl := Option.some.inj hg
      have h1 : φ t < m₁ := (ctrlPhase_bounds hinj hlt).1 0
      simp only [remapCode, List.map_nil, PhaseGateCode.toPlacedGate?]
      rw [dite_eq_left h1]
      exact ⟨_, rfl, ctrlPhase_sigma h _ _ φ fun j => by fin_cases j; rfl⟩
    | [c₁], hg =>
      simp only [PhaseGateCode.toPlacedGate?] at hg
      split_ifs at hg with h0
      obtain rfl := Option.some.inj hg
      have hb := ctrlPhase_bounds hinj hlt
      have h1 : φ c₁ < m₁ ∧ φ t < m₁ ∧ φ c₁ ≠ φ t :=
        ⟨hb.1 0, hb.1 1, fun he => absurd (hb.2 0 1 he) (by decide)⟩
      simp only [remapCode, List.map_cons, List.map_nil, PhaseGateCode.toPlacedGate?]
      rw [dite_eq_left h1]
      exact ⟨_, rfl, ctrlPhase_sigma h _ _ φ fun j => by fin_cases j <;> rfl⟩
    | _ :: _ :: _, hg => simp [PhaseGateCode.toPlacedGate?] at hg

/-- **A code decodes on every register containing its positions**, to the gate it denotes. -/
theorem CodeDenotes.exists_toPlacedGate? {k m : ℕ} {c : PhaseGateCode} {wires : Fin k → ℕ}
    {U : Gate k} (h : CodeDenotes c wires U) (hm : ∀ i, wires i < m) :
    ∃ g : PlacedGate m, PhaseGateCode.toPlacedGate? m c = some g ∧
      (⟨g.arity, (g.gate, fun i => (g.wires i : ℕ))⟩ : Σ a, Gate a × (Fin a → ℕ)) =
        ⟨k, (U, wires)⟩ := by
  obtain ⟨N, g, hg, he⟩ := h
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hGW⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hGW)
  obtain ⟨g', hg', he'⟩ := toPlacedGate?_remapCode hg id
    (fun i j hij => W.injective (Fin.ext hij)) hm
  exact ⟨g', by simpa only [remapCode_id] using hg', he'⟩

/-- **An elementary gate is denoted at every list of distinct positions.** -/
theorem Elementary.exists_codeDenotes {k : ℕ} {U : Gate k} (hU : Elementary U)
    (p : Fin k ↪ ℕ) : ∃ c, CodeDenotes c p U := by
  classical
  obtain ⟨N, c, g, hg, he⟩ := hU
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hG⟩ := Sigma.mk.inj_iff.mp he
  obtain rfl := eq_of_heq hG
  let embed : Fin a → ℕ := fun i => W i
  have hinj : Function.Injective embed := fun _ _ h => W.injective (Fin.ext h)
  let φ := Function.extend embed p (fun _ => 0)
  have hφ : ∀ i, φ (W i) = p i := fun i => hinj.extend_apply _ _ i
  obtain ⟨g', hg', he'⟩ := toPlacedGate?_remapCode (m₁ := (Finset.univ.sup fun i => p i) + 1)
    hg φ (fun i j hij => p.injective (by simpa only [hφ] using hij))
    (fun i => by
      rw [hφ]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => p i) (Finset.mem_univ i)))
  refine ⟨remapCode φ c, _, g', hg', he'.trans ?_⟩
  exact sigma_eq_of_fin _ hφ

/-- **A gate denoted by some code is elementary.** -/
theorem CodeDenotes.elementary {k : ℕ} {c : PhaseGateCode} {wires : Fin k → ℕ} {U : Gate k}
    (h : CodeDenotes c wires U) : Elementary U := by
  obtain ⟨N, g, hg, he⟩ := h
  exact ⟨N, c, g, hg,
    congrArg (fun x : Σ a, Gate a × (Fin a → ℕ) => (⟨x.1, x.2.1⟩ : Σ k, Gate k)) he⟩

/-- The reference code of a gate: a code denoting it at the positions `0, …, k - 1`, chosen once
per gate, when one exists. -/
noncomputable def refGateCode {k : ℕ} (U : Gate k) : PhaseGateCode :=
  open Classical in
  if h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => (i : ℕ)) U then Classical.choose h
  else ⟨false, false, 0, []⟩

/-- The reference code of an elementary gate denotes it at the positions `0, …, k - 1`. -/
theorem codeDenotes_refGateCode {k : ℕ} {U : Gate k} (hU : Elementary U) :
    CodeDenotes (refGateCode U) (fun i => (i : ℕ)) U := by
  classical
  have h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => (i : ℕ)) U :=
    hU.exists_codeDenotes Fin.valEmbedding
  unfold refGateCode
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The gate code of `U` at the positions `p`: the reference code of `U` with its wire `i` moved to
`p i` (`remapCode`; positions outside `Fin k` go to `0` and do not occur). The choice depends on
`U` only; the positions enter through `remapCode`, so the code is an explicit function of `p`. -/
@[expose]
noncomputable def gateCodeAt {k : ℕ} (U : Gate k) (p : Fin k → ℕ) : PhaseGateCode :=
  remapCode (fun n => if h : n < k then p ⟨n, h⟩ else 0) (refGateCode U)

/-- **The code of an elementary gate at distinct positions denotes it there.** -/
theorem codeDenotes_gateCodeAt {k : ℕ} {U : Gate k} (hU : Elementary U) (p : Fin k ↪ ℕ) :
    CodeDenotes (gateCodeAt U p) p U := by
  obtain ⟨N, g, hg, he⟩ := codeDenotes_refGateCode hU
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hGW⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, hW⟩ := Prod.mk.inj (eq_of_heq hGW)
  let φ : ℕ → ℕ := fun n => if h : n < a then p ⟨n, h⟩ else 0
  have hφ : ∀ i, φ (W i : ℕ) = p i := by
    intro i
    have hi : (W i : ℕ) = i := congrFun hW i
    simp only [φ, hi, i.isLt, dite_true]
  obtain ⟨g', hg', he'⟩ := toPlacedGate?_remapCode (m₁ := (Finset.univ.sup fun i => p i) + 1)
    hg φ (fun i j hij => p.injective (by
      have h' : φ (W i) = φ (W j) := hij
      rwa [hφ, hφ] at h'))
    (fun i => by
      change φ (W i) < _
      rw [hφ]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => p i) (Finset.mem_univ i)))
  refine ⟨_, g', hg', he'.trans ?_⟩
  exact congrArg (fun r => (⟨a, (G, r)⟩ : Σ a, Gate a × (Fin a → ℕ))) (funext hφ)

/-! ### One device operation as device words -/

/-- Measure the wires at the positions `p 0, …, p (k - 1)`, one single-wire request each, in
order. -/
@[expose]
def measureBits {Ch : Type} : (k : ℕ) → (Fin k → ℕ) →
    FunctionOracleComp (DeviceOperation ⊕ Ch) (Fin k → Bool)
  | 0, _ => pure Fin.elim0
  | k + 1, p => do
    let b ← DeviceProgram.requestBit (Operation := Ch) (.inl .measure) (encUnary (p 0))
    let rest ← measureBits k (fun i => p i.succ)
    pure (Fin.cons b rest : Fin (k + 1) → Bool)

/-- The gate code of a unitary at the positions of its wires: `gateCodeAt`. -/
@[expose]
noncomputable def lowerCode {V : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    PhaseGateCode :=
  gateCodeAt U (fun i => pos (w i))

/-- The code denotes the gate, when some code does. -/
theorem codeDenotes_lowerCode {V : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) {U : Gate k}
    (h : ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U) :
    CodeDenotes (lowerCode pos w U) (fun i => pos (w i)) U := by
  obtain ⟨c, hc⟩ := h
  exact codeDenotes_gateCodeAt hc.elementary (w.trans pos)

/-- One device operation of the register placed at `pos`, as device words: a unitary is one gate
request when a code denotes it at its wires' positions (and no request otherwise); a `k`-wire
measurement is `k` single-wire measure requests, in order. -/
@[expose]
noncomputable def lowerOp {V Ch : Type} (pos : WirePos V) :
    (op : QOp V) → FunctionOracleComp (DeviceOperation ⊕ Ch) (QDevice V op)
  | ⟨_, w, .unitary U⟩ =>
      open Classical in
      if ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U then
        DeviceProgram.gate (Operation := Ch) (lowerCode pos w U)
      else pure ()
  | ⟨k, w, .measure⟩ => measureBits k (fun i => pos (w i))

/-- **An elementary unitary is lowered to one gate request**, carrying `gateCodeAt` at the positions
of its wires. -/
theorem lowerOp_unitary {V Ch : Type} (pos : WirePos V) {k : ℕ} (w : Fin k ↪ V) {U : Gate k}
    (hU : Elementary U) :
    lowerOp (Ch := Ch) pos ⟨k, w, .unitary U⟩ =
      DeviceProgram.gate (Operation := Ch) (gateCodeAt U (fun i => pos (w i))) := by
  have hex : ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U :=
    hU.exists_codeDenotes (w.trans pos)
  simp only [lowerOp, hex, ↓reduceIte, lowerCode]

/-! ### The lowering -/

/-- The positions of the wires lent by a call lending `e`, in the lending order `lend`. -/
@[expose]
def lentPositions {V L : Type} (pos : WirePos V) {n : ℕ} (lend : L ≃ Fin n) (e : L ↪ V) :
    List ℕ :=
  List.ofFn fun j : Fin n => pos (e (lend.symm j))

/-- The lent wires of a frame, re-lent in the frame's own lending order, are at `0 … L - 1`. -/
theorem lentPositions_frame_inr {O Λ : Type} (own : WirePos O) {L : ℕ}
    (lend : Λ ≃ Fin L) :
    lentPositions (WirePos.frame own L lend) lend Function.Embedding.inr = List.range L := by
  apply List.ext_getElem <;> simp [lentPositions]

/-- Lower one typed call of a quantum program: a device operation by `lowerOp`; a port call by its
channel request, carrying the query word and the lent positions in unary, in the lending order,
with the reply truncated to `limit` bits and decoded. -/
@[expose]
noncomputable def qLowerQuery {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ) :
    (q : QOp V ⊕ (Σ i : ιI, LI i ↪ V)) →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (QPorts V LI I q)
  | .inl op => lowerOp pos op
  | .inr ⟨i, e⟩ => iI.decodeReply i <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
        List Bool)
        (.inr (iI.channel i),
          encProd encBits (encList encUnary) (iI.request i, lentPositions pos (lend i) e)))

/-- Library construction (no cited definition): lower a typed quantum program on the register
placed at `pos` to a word program over the device channels and `iI.Channel`, via
`ProbOracleComp.simulate (qLowerQuery iI lend pos limit)`, keeping private samples private and
truncating each port reply to `limit` bits before decoding. The parallel of
`ProbOracleComp.lowerWith`. -/
@[expose]
noncomputable def qLowerWith {ιI V α : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (program : ProbOracleComp (QPorts V LI I) α) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) α :=
  ProbOracleComp.simulate (qLowerQuery iI lend pos limit) program

section Simp

variable {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I) {lendCard : ιI → ℕ}
  (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)

/-- Library infrastructure (no cited result): lowering preserves deterministic `pure` outputs. -/
@[simp] theorem qLowerWith_pure {α : Type} (a : α) :
    qLowerWith iI lend pos limit (pure a) = pure a := rfl

/-- Library infrastructure (no cited result): lowering preserves private coin draws. -/
@[simp] theorem qLowerWith_sample {α : Type} (p : ProbComp α) :
    qLowerWith iI lend pos limit (ProbOracleComp.sample p) = ProbOracleComp.sample p :=
  ProbOracleComp.simulate_sample _ _

/-- Library infrastructure (no cited result): lowering distributes across sequential
composition. -/
@[simp] theorem qLowerWith_bind {α β : Type} (program : ProbOracleComp (QPorts V LI I) α)
    (next : α → ProbOracleComp (QPorts V LI I) β) :
    qLowerWith iI lend pos limit (program >>= next) =
      (qLowerWith iI lend pos limit program >>= fun a => qLowerWith iI lend pos limit (next a)) :=
  ProbOracleComp.simulate_bind _ _ _

/-- Library infrastructure (no cited result): lowering distributes over `Option.elim`. -/
@[simp] theorem qLowerWith_option_elim {α β : Type} (o : Option α)
    (n : ProbOracleComp (QPorts V LI I) β) (s : α → ProbOracleComp (QPorts V LI I) β) :
    qLowerWith iI lend pos limit (o.elim n s) =
      o.elim (qLowerWith iI lend pos limit n) (fun a => qLowerWith iI lend pos limit (s a)) := by
  cases o <;> rfl

/-- Library infrastructure (no cited result): lowering distributes over `ite`. -/
@[simp] theorem qLowerWith_ite {α : Type} (p : Prop) [Decidable p]
    (a b : ProbOracleComp (QPorts V LI I) α) :
    qLowerWith iI lend pos limit (if p then a else b) =
      if p then qLowerWith iI lend pos limit a else qLowerWith iI lend pos limit b :=
  apply_ite _ _ _ _

/-- Library infrastructure (no cited result): lowering a typed quantum program to words does not
enlarge its set of possible results. -/
theorem support_qLowerWith_subset {α : Type} (prog : ProbOracleComp (QPorts V LI I) α) :
    OracleComp.support (qLowerWith iI lend pos limit prog) ⊆ OracleComp.support prog := by
  rw [qLowerWith, ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

end Simp

theorem qLowerWith_query_inl {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (op : QOp V) :
    qLowerWith iI lend pos limit (ProbOracleComp.query (spec := QPorts V LI I) (.inl op)) =
      lowerOp pos op :=
  ProbOracleComp.simulate_query _ _

theorem qLowerWith_query_inr {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (i : ιI) (e : LI i ↪ V) :
    qLowerWith iI lend pos limit (ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩)) =
      iI.decodeReply i <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
          List Bool)
          (.inr (iI.channel i),
            encProd encBits (encList encUnary) (iI.request i, lentPositions pos (lend i) e))) :=
  ProbOracleComp.simulate_query _ _

theorem qLowerWith_map {ιJ V α β : Type} {LJ J : ιJ → Type} (iJ : WordInterface J)
    {lendCard : ιJ → ℕ} (lend : ∀ j, LJ j ≃ Fin (lendCard j)) (pos : WirePos V) (limit : ℕ)
    (f : α → β) (program : ProbOracleComp (QPorts V LJ J) α) :
    qLowerWith iJ lend pos limit (f <$> program) = f <$> qLowerWith iJ lend pos limit program :=
  ProbOracleComp.simulate_map _ _ _

/-- The side condition of the semantic bridge, the parallel of `hfit`: every unitary that the
program applies is elementary. Samples and port calls are unconstrained. -/
@[expose]
def IsElementaryReq {V ιI : Type} {LI : ιI → Type} :
    ℕ ⊕ (QOp V ⊕ (Σ i : ιI, LI i ↪ V)) → Prop
  | .inr (.inl ⟨_, _, .unitary U⟩) => Elementary U
  | _ => True

/-- The outer word translation, seen through `compWires`, where `QMachine.comp` puts the wires of
an outer activation: `outerShift_frame`. -/
theorem outerShift_frame_compWires {OA OP Λ : Type} (ownA : WirePos OA) (ownP : WirePos OP)
    (L : ℕ) (lend : Λ ≃ Fin L) (x : OA ⊕ Λ) :
    outerShift L (WirePos.frame ownA L lend x) =
      WirePos.frame (WirePos.interleave ownA ownP) L lend (compWires (OP := OP) x) := by
  rw [outerShift_frame ownA ownP]
  rcases x with a | l <;> rfl

end Cslib.Crypto.Protocols.UC.Quantum
