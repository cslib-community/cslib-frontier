/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.KetBraCompilation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.FiniteField.KetBraCompilation`

Strict-`module` client tests (no `import all`, no `sorry`, no `native_decide`) exercising:
* `multiQubitCount`, `activeWires` (exact active-wire set `{0, 1}` excluding inactive ancilla `2`),
  `activeFusedCircuit`, and `fuseOneQubit_length` on a 3-qubit circuit with an inactive ancilla gate
  and a 2-qubit `gateSqrtSWAP`;
* `compiledKetBraNetwork` looplessness and `MaxDegreeLE` over
  `cliffordToF17 : cliffordRing →+* ZMod 17`;
* `compileExactQuantumCircuit` on a 3-qubit (`1 + 2`) Clifford+T circuit with an inactive ancilla
  gate, `compileExactQuantumCircuit_normalized` on a `p = 1, α = 1/2` postselected circuit, the
  `r = 0` degree boundary, and global-phase invariance (`projProb_smul_unit`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.KetBraCompilation

open Cslib.Quantum Cslib.Quantum.FiniteField

/-- Embedding of wire `0` into `Fin (1 + 2)`. -/
@[expose] def wire0 : Fin 1 ↪ Fin (1 + 2) :=
  ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩

/-- Embedding of ancilla wire `2` into `Fin (1 + 2)`. -/
@[expose] def wire2 : Fin 1 ↪ Fin (1 + 2) :=
  ⟨fun _ => 2, fun a b _ => Subsingleton.elim a b⟩

/-- Embedding of wires `(0, 1)` into `Fin (1 + 2)`. -/
@[expose] def wire01 : Fin 2 ↪ Fin (1 + 2) :=
  ⟨fun i => if i = 0 then 0 else 1, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Sample 3-qubit circuit with a 2-qubit `gateSqrtSWAP` and an inactive ancilla `Gate.phaseT`. -/
@[expose] noncomputable def sampleMultiCircuit : Circuit (1 + 2) :=
  [⟨1, Gate.hadamard, wire0⟩, ⟨2, gateSqrtSWAP, wire01⟩, ⟨1, Gate.phaseT, wire2⟩]

theorem sampleMultiCircuit_hasEntriesIn :
    ∀ g ∈ sampleMultiCircuit,
      HasEntriesIn cliffordRing (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
  intro g hg
  simp only [sampleMultiCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hasEntriesIn_cliffordRing_hadamard
  · exact hasEntriesIn_cliffordRing_gateSqrtSWAP
  · exact hasEntriesIn_cliffordRing_phaseT

/-- `multiQubitCount`, exact `activeWires` (excluding inactive ancilla `2`), concrete
`activeFusedCircuit` length, and `compiledKetBraNetwork` looplessness and degree bound on
`sampleMultiCircuit`. -/
theorem sampleMultiCircuit_compilation_bounds :
    multiQubitCount sampleMultiCircuit = 1 ∧
    activeWires sampleMultiCircuit {0} = {0, 1} ∧
    (activeWires sampleMultiCircuit {0}).card = 2 ∧
    (2 : Fin (1 + 2)) ∉ activeWires sampleMultiCircuit {0} ∧
    (activeFusedCircuit sampleMultiCircuit {0}).length = 3 ∧
    (compiledKetBraNetwork sampleMultiCircuit (padAncilla 1 2 (fun _ => false)) {0}
      (fun _ => false) star_mem_cliffordRing sampleMultiCircuit_hasEntriesIn
      cliffordToF17).Loopless ∧
    (compiledKetBraNetwork sampleMultiCircuit (padAncilla 1 2 (fun _ => false)) {0}
      (fun _ => false) star_mem_cliffordRing sampleMultiCircuit_hasEntriesIn
      cliffordToF17).MaxDegreeLE (2 * 2) := by
  have hr : ∀ g ∈ sampleMultiCircuit, g.arity ≤ 2 := by
    intro g hg
    simp only [sampleMultiCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  have hcnt : multiQubitCount sampleMultiCircuit = 1 := by
    rw [multiQubitCount_eq, sampleMultiCircuit]
    decide
  have hact : activeWires sampleMultiCircuit {0} = {0, 1} := by
    ext q
    rw [mem_activeWires_iff]
    simp only [sampleMultiCircuit, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨g, rfl | rfl | rfl, h2, i, rfl⟩ | rfl)
      · exact absurd h2 (by decide)
      · fin_cases i <;> simp [wire01]
      · exact absurd h2 (by decide)
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl ⟨_, Or.inr (Or.inl rfl), le_rfl, 1, rfl⟩
  have hcard : (activeWires sampleMultiCircuit {0}).card = 2 := by
    rw [hact]
    decide
  have hnot2 : (2 : Fin (1 + 2)) ∉ activeWires sampleMultiCircuit {0} := by
    rw [hact]
    decide
  have hlen : (activeFusedCircuit sampleMultiCircuit {0}).length = 3 := by
    have hmulti : multiQubitWires sampleMultiCircuit ⊆ activeWires sampleMultiCircuit {0} := by
      rw [activeWires_eq]
      exact Finset.subset_union_left
    rw [activeFusedCircuit_def,
      fuseOneQubit_length (restrictCircuit_arity_pos (activeWires sampleMultiCircuit {0}) _),
      restrictCircuit_multiQubitCount _ hmulti, hcnt, hcard]
  exact ⟨hcnt, hact, hcard, hnot2, hlen,
    loopless_compiledKetBraNetwork _ _ _ _ star_mem_cliffordRing _ cliffordToF17,
    maxDegreeLE_compiledKetBraNetwork (by decide) _ hr _ _ _ star_mem_cliffordRing _
      cliffordToF17⟩

/-- End-to-end exact compilation of a 3-qubit (`1 + 2`) Clifford+T circuit with an inactive ancilla
gate via `compileExactQuantumCircuit`. -/
theorem exact_ancilla_circuit_compiled :
    let Q : Circuit (1 + 2) := [⟨1, Gate.phaseT, wire2⟩]
    let measWires : Fin 1 ⊕ Fin 0 ↪ Fin (1 + 2) :=
      ⟨Sum.elim (fun _ => 0) Fin.elim0, by
        rintro (a | a) (b | b) _h
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact Fin.elim0 b
        · exact Fin.elim0 a
        · exact Fin.elim0 a⟩
    let O := Finset.univ.image measWires
    (activeWires Q O).card ≤ 1 * multiQubitCount Q + (1 + 0) ∧
    ∀ x y,
      let target := glue measWires (Sum.elim y Fin.elim0) (fun _ => false)
      let hQ : ∀ g ∈ Q,
          HasEntriesIn cliffordRing
            (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
        fun g hg => by
          simp only [Q, List.mem_singleton] at hg; subst hg; exact hasEntriesIn_cliffordRing_phaseT
      let N := compiledKetBraNetwork Q (padAncilla 1 2 x) O target
        star_mem_cliffordRing hQ cliffordToF17
      N.Loopless ∧ N.MaxDegreeLE (2 * 1) ∧
        N.contraction = cliffordToF17 1 * (if y = x then 1 else 0) := by
  intro Q measWires O
  have hr : ∀ g ∈ Q, g.arity ≤ 1 := fun g hg => by
    simp only [Q, List.mem_singleton] at hg; subst hg; decide
  have hQ : ∀ g ∈ Q,
      HasEntriesIn cliffordRing (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
    fun g hg => by
      simp only [Q, List.mem_singleton] at hg; subst hg; exact hasEntriesIn_cliffordRing_phaseT
  have hexact : ∀ x y,
      projProb Q (padAncilla 1 2 x) O (glue measWires (Sum.elim y Fin.elim0) (fun _ => false)) =
        ((1 : cliffordRing) : ℂ) * (if y = x then 1 else 0) := by
    intro x y
    have hmulti : multiQubitWires Q ⊆ O := fun q hq => by
      rw [mem_multiQubitWires_iff] at hq
      obtain ⟨g, hg, h2, _⟩ := hq
      simp only [Q, List.mem_singleton] at hg; subst hg; contradiction
    have hproj : projProb Q (padAncilla 1 2 x) O
        (glue measWires (Sum.elim y Fin.elim0) (fun _ => false)) =
        projProb (Q.filter (isActiveGate O)) (padAncilla 1 2 x) O
          (glue measWires (Sum.elim y Fin.elim0) (fun _ => false)) :=
      projProb_filter_active Q (padAncilla 1 2 x) O O _ Finset.Subset.rfl hmulti
    have hact_false : isActiveGate O ⟨1, Gate.phaseT, wire2⟩ = false := by
      rw [isActiveGate_eq, decide_eq_false_iff_not]
      intro ⟨_, hw⟩
      have h0 : (2 : Fin (1 + 2)) ∈ O := hw 0
      simp only [O, Finset.mem_image, Finset.mem_univ, true_and] at h0
      obtain ⟨a | a, ha⟩ := h0
      · simp [measWires] at ha
      · exact Fin.elim0 a
    have hfilt : Q.filter (isActiveGate O) = [] := by
      simp [Q, hact_false]
    rw [hproj, hfilt, projProb_eq]
    have hsum : (∑ z : Fin (1 + 2) → Bool,
        if ∀ q ∈ O, z q = glue measWires (Sum.elim y Fin.elim0) (fun _ => false) q then
          star ((Circuit.matrix ([] : Circuit (1 + 2)) :
            Matrix (Fin (1 + 2) → Bool) (Fin (1 + 2) → Bool) ℂ) z (padAncilla 1 2 x)) *
            (Circuit.matrix ([] : Circuit (1 + 2)) :
              Matrix (Fin (1 + 2) → Bool) (Fin (1 + 2) → Bool) ℂ) z (padAncilla 1 2 x)
        else 0) = if y = x then 1 else 0 := by
      rw [Finset.sum_eq_single (padAncilla 1 2 x)]
      · simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply, ↓reduceIte,
          star_one, mul_one]
        have hiff : (∀ q ∈ O, padAncilla 1 2 x q =
            glue measWires (Sum.elim y Fin.elim0) (fun _ => false) q) ↔ y = x := by
          simp only [O, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
            forall_apply_eq_imp_iff, glue_apply_emb, funext_iff]
          constructor
          · intro h i
            rw [Fin.eq_zero i]
            simpa [measWires, padAncilla_apply] using (h (Sum.inl 0)).symm
          · rintro h (i | i)
            · rw [Fin.eq_zero i]
              simp [measWires, padAncilla_apply, h 0]
            · exact Fin.elim0 i
        exact if_congr hiff rfl rfl
      · intro z _ hz
        simp [Circuit.matrix_nil, hz]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simpa using hsum
  obtain ⟨hcard, _, _, hrest⟩ := compileExactQuantumCircuit (by decide) Q hr measWires Fin.elim0
    star_mem_cliffordRing hQ cliffordToF17 1 id hexact
  exact ⟨hcard, hrest⟩

/-- Boundary witness at `r = 0`: an empty circuit's `ketBraNetwork` has `MaxDegreeLE 0`. -/
theorem empty_circuit_ketBraNetwork_maxDegree_zero :
    (ketBraNetwork ([] : Circuit 2) (fun _ => false) {0} (fun _ => false)
      star_mem_cliffordRing (fun _ hg => by cases hg) cliffordToF17).MaxDegreeLE (2 * 0) :=
  maxDegreeLE_ketBraNetwork ([] : Circuit 2) (fun _ hg => by cases hg) _ _ _
    star_mem_cliffordRing _ cliffordToF17

/-- Genuine uniform postselection witness (`p = 1`, `α = 1 / 2`, `cliffordToF17 (1 / 2) = 9 ≠ 0`)
exercising `compileExactQuantumCircuit_normalized` on a 2-qubit (`1 + 1`) Clifford+T circuit. -/
theorem postselected_half_circuit_compiled_normalized :
    let wire1 : Fin 1 ↪ Fin (1 + 1) := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩
    let Q : Circuit (1 + 1) := [⟨1, Gate.hadamard, wire1⟩]
    let measWires : Fin 1 ⊕ Fin 1 ↪ Fin (1 + 1) :=
      ⟨Sum.elim (fun _ => 0) (fun _ => 1), by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · simp at h
        · simp at h
        · exact congrArg Sum.inr (Subsingleton.elim a b)⟩
    let hQ : ∀ g ∈ Q,
        HasEntriesIn cliffordRing (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
      fun g hg => by
        simp only [Q, List.mem_singleton] at hg; subst hg; exact hasEntriesIn_cliffordRing_hadamard
    let α : cliffordRing := ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩
    ∀ x y,
      (cliffordToF17 α)⁻¹ *
        (compiledKetBraNetwork Q (padAncilla 1 1 x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y (fun _ => true)) (fun _ => false))
          star_mem_cliffordRing hQ cliffordToF17).contraction =
        if y = x then 1 else 0 := by
  intro wire1 Q measWires hQ α
  have hα : cliffordToF17 α ≠ 0 := by
    rw [show cliffordToF17 α = 9 from cliffordToF17_half]
    decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine compileExactQuantumCircuit_normalized Q measWires (fun _ => true)
    star_mem_cliffordRing hQ cliffordToF17 hα id fun x y => ?_
  rw [projProb_eq]
  let z₀ : Fin (1 + 1) → Bool := glue measWires (Sum.elim y (fun _ => true)) (fun _ => false)
  rw [Finset.sum_eq_single z₀]
  · have hcond : ∀ q ∈ Finset.univ.image measWires, z₀ q = z₀ q := fun _ _ => rfl
    rw [ite_eq_left hcond]
    have hwire1 : ∀ i : Fin 1, wire1 i = 1 := fun _ => rfl
    simp only [Q, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, place_apply,
      hwire1]
    have hagree : (∀ j : Fin (1 + 1), (¬∃ i : Fin 1, (1 : Fin (1 + 1)) = j) →
        z₀ j = padAncilla 1 1 x j) ↔ y = x := by
      constructor
      · intro h
        funext i
        rw [Fin.eq_zero i]
        have h0 := h 0 (by rintro ⟨_, h1⟩; exact absurd h1 (by decide))
        have hz0 : z₀ 0 = y 0 := glue_apply_emb measWires _ _ (Sum.inl 0)
        simpa [hz0, padAncilla_apply] using h0
      · rintro rfl j hj
        have hj0 : j = 0 := by
          fin_cases j
          · rfl
          · exact absurd ⟨0, rfl⟩ hj
        subst hj0
        have hz0 : z₀ 0 = y 0 := glue_apply_emb measWires _ _ (Sum.inl 0)
        simp [hz0, padAncilla_apply]
    rw [if_congr hagree rfl rfl]
    by_cases hyx : y = x
    · have hz1 : z₀ 1 = true := glue_apply_emb measWires _ _ (Sum.inr 0)
      have hx1 : padAncilla 1 1 x 1 = false := by simp [padAncilla_apply]
      simp only [hyx, id_eq, ↓reduceIte, Gate.hadamard_apply, Function.comp_apply, hwire1, hz1,
        hx1, Bool.and_false, Bool.false_eq_true, one_mul, Complex.star_def, α, mul_one]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [hyx]
  · intro z _ hz
    refine ite_eq_right fun h => hz (funext fun q => ?_)
    have hmem : q ∈ Finset.univ.image measWires := by
      fin_cases q
      · exact Finset.mem_image.mpr ⟨Sum.inl 0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr 0, Finset.mem_univ _, rfl⟩
    exact h q hmem
  · intro h
    exact absurd (Finset.mem_univ z₀) h

/-- Global-phase invariance witness for `projProb_smul_unit` under the scalar `i` on
`Gate.hadamard`. -/
example (x target : Fin 1 → Bool) (O : Finset (Fin 1)) :
    let iH : Gate 1 :=
      ⟨Complex.I • (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
        rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact Matrix.mem_unitaryGroup_iff.mp Gate.hadamard.property⟩
    projProb ([⟨1, iH, Function.Embedding.refl _⟩] : Circuit 1) x O target =
      projProb ([⟨1, Gate.hadamard, Function.Embedding.refl _⟩] : Circuit 1) x O target := by
  intro iH
  refine projProb_smul_unit (z := Complex.I) ?_ x O target
  ext y x'
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, place_apply,
    Function.Embedding.refl_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomp : ∀ z : Fin 1 → Bool, z ∘ ⇑(Function.Embedding.refl (Fin 1)) = z := fun _ => rfl
  simp [hcomp, iH]

/-- Concrete downstream check of `KetBraVertex`, `instFintypeKetBraVertex`, `activeEmb`,
`fuseOneQubit`, `multiQubitCount_fuseOneQubit`, `ketBraNetwork` structural accessors,
`ketBraNetwork_eq_map`, `activeFusedCircuit_hasEntriesIn`, and `compiledKetBraNetwork_eq`. -/
example :
    Fintype.card (KetBraVertex 1 1) = 3 ∧
    (Finset.univ : Finset (KetBraVertex 1 1)).card = 3 ∧
    activeEmb ({0, 2} : Finset (Fin 3)) ⟨0, by decide⟩ <
      activeEmb ({0, 2} : Finset (Fin 3)) ⟨1, by decide⟩ ∧
    (fuseOneQubit ([] : Circuit 2)).length = 2 ∧
    multiQubitCount (fuseOneQubit ([⟨1, Gate.hadamard, singleWireEmb 0⟩] : Circuit 2)) = 0 := by
  refine ⟨by decide, by decide, activeEmb_strictMono _ (by decide), ?_, ?_⟩
  · rw [fuseOneQubit_nil, singleLayerCircuit_eq, List.length_map, List.length_finRange]
  · rw [multiQubitCount_fuseOneQubit]
    rfl

example (target : Fin 1 → Bool) (w : KetBraEdge ([] : Circuit 1) → Bool) :
    let hstar : ∀ {z : ℂ}, z ∈ (⊤ : Subring ℂ) → star z ∈ (⊤ : Subring ℂ) :=
      fun _ => Subring.mem_top _
    let hC : ∀ g ∈ ([] : Circuit 1),
        HasEntriesIn (⊤ : Subring ℂ)
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
      fun _ h => absurd h (List.not_mem_nil)
    let net := ketBraNetwork ([] : Circuit 1) (fun _ => true) ({0} : Finset (Fin 1)) target
      hstar hC (RingHom.id (⊤ : Subring ℂ))
    net.src = ketBraSrc ∧
    net.tgt = ketBraTgt ∧
    net.tensor (.glue 0) w = (if target 0 = true then 1 else 0) := by
  intro hstar hC net
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [net]
  rw [ketBraNetwork_tensor_glue]
  simp only [Finset.mem_singleton, true_implies]
  have hfin : ∀ b : KetEdge ([] : Circuit 1) → Bool,
      ketFinalBits ([] : Circuit 1) (fun _ => true) b 0 = true := fun _ => rfl
  rw [hfin, hfin]
  simp only [true_and, eq_comm]

example :
    let Q : Circuit 1 := [⟨1, Gate.hadamard, Function.Embedding.refl _⟩]
    let O : Finset (Fin 1) := {0}
    let hstar : ∀ {z : ℂ}, z ∈ (⊤ : Subring ℂ) → star z ∈ (⊤ : Subring ℂ) :=
      fun _ => Subring.mem_top _
    let hQ : ∀ g ∈ Q,
        HasEntriesIn (⊤ : Subring ℂ)
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
      fun _ _ _ _ => Subring.mem_top _
    let net := compiledKetBraNetwork Q (fun _ => false) O (fun _ => true) hstar hQ
      (RingHom.id (⊤ : Subring ℂ))
    net = ketBraNetwork (activeFusedCircuit Q O)
      ((fun _ => false) ∘ activeEmb (activeWires Q O))
      (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
      ((fun _ => true) ∘ activeEmb (activeWires Q O))
      hstar (activeFusedCircuit_hasEntriesIn O hQ) (RingHom.id (⊤ : Subring ℂ)) ∧
    net = (net.map (RingHom.id (⊤ : Subring ℂ))) := by
  intro Q O hstar hQ net
  refine ⟨compiledKetBraNetwork_eq Q _ O _ hstar hQ _, ?_⟩
  simpa [net, compiledKetBraNetwork_eq] using
    ketBraNetwork_eq_map (activeFusedCircuit Q O) _ _ _ hstar
      (activeFusedCircuit_hasEntriesIn O hQ) (RingHom.id (⊤ : Subring ℂ))

end CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.KetBraCompilation
