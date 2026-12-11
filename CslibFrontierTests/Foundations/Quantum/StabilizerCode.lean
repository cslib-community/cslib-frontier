/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.StabilizerCode
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for `StabilizerCode`

Concrete finite-dimensional witnesses exercising `Cslib.Quantum.StabilizerCode`,
`sympOrth_pauliSupportedOn`, `cleaning_lemma`, `logicalDim_le_card_of_correctable_pair`,
`quantum_singleton_bound`, `isCorrectable_union_of_decoupled`,
`isCorrectable_union_of_boundary_lt`, and the `CSSCode.toStabilizerCode` bridge on the
`[[4, 2, 2]]` four-qubit CSS code, a non-degenerate `[[3, 1]]` decoupled stabilizer code, and an
overlapping boundary-cleaning witness on `[[2, 1, 1]]`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.StabilizerCode

open Cslib.Quantum

/-- The `[[4, 2, 2]]` four-qubit CSS code with all-ones `X` and `Z` checks. -/
@[expose] def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

private lemma parity_weight_ge_two :
    ∀ v : Fin 4 → Bool, v ≠ 0 → v ⬝ᵥ (fun _ => true) = false → 2 ≤ hammingNorm v := by
  decide

private lemma code422_hasDistanceZ : code422.HasDistanceZ 2 := by
  intro z hz hn
  have hne : z ≠ 0 := fun h => hn (h ▸ code422.stabX.zero_mem)
  have hdot : z ⬝ᵥ (fun _ => true) = false := by
    rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hz 0
  exact parity_weight_ge_two z hne hdot

private lemma code422_hasDistanceX : code422.HasDistanceX 2 := by
  intro x hx hn
  have hne : x ≠ 0 := fun h => hn (h ▸ code422.stabZ.zero_mem)
  have hdot : x ⬝ᵥ (fun _ => true) = false := by
    rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hx 0
  exact parity_weight_ge_two x hne hdot

/-- `code422.toStabilizerCode` has `logicalDim = 2`, `HasDistance 2`, tight quantum Singleton
bound (`logicalDim + 2 * (d - 1) = 4`), tight tripartition bound on `{2, 3}`, and cleanable
single-qubit regions `{q}` for every `q : Fin 4`. -/
theorem code422_stabilizer_witness :
    let S := code422.toStabilizerCode
    S.logicalDim = 2 ∧
      S.HasDistance 2 ∧
      S.logicalDim + 2 * (2 - 1) = 4 ∧
      S.logicalDim = ({2, 3} : Finset (Fin 4)).card ∧
      (∀ q : Fin 4, ∀ p ∈ S.centralizer,
        ∃ s ∈ S.stab, pauliSupp (p + s) ⊆ ({q} : Finset (Fin 4))ᶜ) := by
  intro S
  have hD : S.HasDistance 2 :=
    (code422.toStabilizerCode_hasDistance_iff 2).mpr ⟨code422_hasDistanceZ, code422_hasDistanceX⟩
  have hq : ∀ q : Fin 4, S.IsCorrectable {q} := fun q =>
    S.isCorrectable_of_card_lt hD (by simp)
  have hcov : ∀ i : Fin 4,
      i ∈ ({0} : Finset (Fin 4)) ∨ i ∈ ({1} : Finset (Fin 4)) ∨ i ∈ ({2, 3} : Finset (Fin 4)) := by
    intro i; fin_cases i <;> decide
  have hk_ge : 2 ≤ S.logicalDim := by
    rw [code422.toStabilizerCode_logicalDim]
    have hle := code422.n_sub_mX_sub_mZ_le_logicalDim
    omega
  have hsing : S.logicalDim + 2 * (2 - 1) ≤ 4 := S.quantum_singleton_bound (by omega) hD
  have htri : S.logicalDim ≤ ({2, 3} : Finset (Fin 4)).card :=
    S.logicalDim_le_card_of_correctable_pair (hq 0) (hq 1) hcov
  have hcard23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  exact ⟨by omega, hD, le_antisymm hsing (by omega), le_antisymm htri (by omega),
    fun q _ hp => S.cleaning_lemma (hq q) hp⟩

private lemma span_fst_zero {n : ℕ} {G : Finset (PauliVec n)} (hG : ∀ g ∈ G, g.fst = 0)
    {v : PauliVec n} (hv : v ∈ Submodule.span (ZMod 2) (G : Set (PauliVec n))) : v.fst = 0 :=
  Submodule.span_induction (fun x hx => hG x hx) rfl
    (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h => by simp [h]) hv

private lemma span_snd_apply_zero {n : ℕ} {G : Finset (PauliVec n)} {k : Fin n}
    (hG : ∀ g ∈ G, g.snd k = 0) {v : PauliVec n}
    (hv : v ∈ Submodule.span (ZMod 2) (G : Set (PauliVec n))) : v.snd k = 0 :=
  Submodule.span_induction (fun x hx => hG x hx) rfl
    (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h => by simp [h]) hv

private lemma isCorrectable_singleton_of_Z_mem {n : ℕ} {C : StabilizerCode n} {i : Fin n}
    (hgi : (0, Pi.single i (1 : ZMod 2)) ∈ C.stab) : C.IsCorrectable {i} := by
  intro p ⟨hpC, hpM⟩
  have hpi : p.fst i = 0 := by
    have h0 := hpC _ hgi
    unfold pauliSymp at h0
    rw [Finset.sum_eq_single i] at h0
    · simp only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, add_zero] at h0
      exact h0
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hps : p.fst = 0 := funext fun j => by
    by_cases hji : j = i
    · exact hji ▸ hpi
    · by_contra hne
      exact hji (Finset.mem_singleton.mp (hpM (mem_pauliSupp.mpr (Or.inl hne))))
  have hcoeff : p = p.snd i • (0, Pi.single i (1 : ZMod 2)) := by
    refine Prod.ext (by ext j; simp [hps]) (by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · have hj0 : p.snd j = 0 := by
          by_contra hne
          exact hji (Finset.mem_singleton.mp (hpM (mem_pauliSupp.mpr (Or.inr hne))))
        simp [hj0, hji])
  rw [hcoeff]
  exact C.stab.smul_mem _ hgi

private lemma one_le_logicalDim_of_exists_nontrivial {n : ℕ} {C : StabilizerCode n}
    {p : PauliVec n} (hpC : p ∈ C.centralizer) (hpS : p ∉ C.stab) : 1 ≤ C.logicalDim := by
  have hle : C.stab ≤ C.centralizer := fun x hx y hy => C.isotropic x hx y hy
  have hlt : Module.finrank (ZMod 2) C.stab < Module.finrank (ZMod 2) C.centralizer := by
    by_contra hge
    have hfin := le_antisymm (Submodule.finrank_mono hle) (not_lt.mp hge)
    exact hpS ((Submodule.eq_of_le_of_finrank_eq hle hfin).symm ▸ hpC)
  have hsum := finrank_sympOrth_add_finrank C.stab
  change Module.finrank (ZMod 2) C.centralizer + Module.finrank (ZMod 2) C.stab = 2 * n at hsum
  rw [StabilizerCode.logicalDim]
  omega

/-- Union Lemma and symplectic support duality on the non-degenerate `[[3, 1]]` three-qubit
stabilizer code generated by `Z₀` and `Z₁` (`logicalDim = 1`, qubit `{2}` uncorrectable, and
decoupled single-qubit regions `{0}` and `{1}` whose union `{0} ∪ {1}` is correctable). -/
theorem decoupled_two_qubit_witness :
    let g₀ : PauliVec 3 := (0, Pi.single 0 1)
    let g₁ : PauliVec 3 := (0, Pi.single 1 1)
    let G : Finset (PauliVec 3) := {g₀, g₁}
    let C : StabilizerCode 3 :=
      { stab := Submodule.span (ZMod 2) (G : Set (PauliVec 3))
        isotropic := fun p hp q hq => by
          have hGfst : ∀ g ∈ G, g.fst = 0 := fun g hg => by
            rcases Finset.mem_insert.mp hg with rfl | hg1
            · rfl
            · rw [Finset.mem_singleton.mp hg1]
          unfold pauliSymp
          simp [span_fst_zero hGfst hp, span_fst_zero hGfst hq] }
    sympOrth (pauliSupportedOn ({0} : Finset (Fin 3))) = pauliSupportedOn ({0} : Finset (Fin 3))ᶜ ∧
      C.logicalDim = 1 ∧
      ¬ C.IsCorrectable ({2} : Finset (Fin 3)) ∧
      C.IsCorrectable ({0} ∪ {1}) := by
  intro g₀ g₁ G C
  have hGfst : ∀ g ∈ G, g.fst = 0 := fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · rfl
    · rw [Finset.mem_singleton.mp hg1]
  have hGsnd2 : ∀ g ∈ G, g.snd 2 = 0 := fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · simp [g₀]
    · rw [Finset.mem_singleton.mp hg1]; simp [g₁]
  have hcorr0 : C.IsCorrectable {0} :=
    isCorrectable_singleton_of_Z_mem (Submodule.subset_span (Finset.mem_insert_self g₀ _))
  have hcorr1 : C.IsCorrectable {1} :=
    isCorrectable_singleton_of_Z_mem
      (Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_singleton_self g₁)))
  have hdec : IsDecoupled G {0} {1} := by
    refine ⟨by decide, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · exact Or.inr (by decide)
    · rw [Finset.mem_singleton.mp hg1]; exact Or.inl (by decide)
  have hcorr01 : C.IsCorrectable ({0} ∪ {1}) :=
    C.isCorrectable_union_of_decoupled rfl hcorr0 hcorr1 hdec
  let z₂ : PauliVec 3 := (0, Pi.single 2 1)
  have hz₂C : z₂ ∈ C.centralizer := fun q hq => by
    unfold pauliSymp; simp [z₂, span_fst_zero hGfst hq]
  have hz₂S : z₂ ∉ C.stab := fun h => by
    have h2 := span_snd_apply_zero hGsnd2 h
    simp [z₂] at h2
  have hnot2 : ¬ C.IsCorrectable ({2} : Finset (Fin 3)) := fun h2 =>
    hz₂S (h2 ⟨hz₂C, by change pauliSupp z₂ ⊆ {2}; decide⟩)
  have hk_ge : 1 ≤ C.logicalDim := one_le_logicalDim_of_exists_nontrivial hz₂C hz₂S
  have hk_le : C.logicalDim ≤ 1 := by
    have hcov : ∀ i : Fin 3, i ∈ ({0} ∪ {1} : Finset (Fin 3)) ∨
        i ∈ (∅ : Finset (Fin 3)) ∨ i ∈ ({2} : Finset (Fin 3)) := by
      intro i; fin_cases i <;> decide
    simpa only [Finset.card_singleton] using
      C.logicalDim_le_card_of_correctable_pair hcorr01 C.isCorrectable_empty hcov
  exact ⟨sympOrth_pauliSupportedOn {0}, by omega, hnot2, hcorr01⟩

/-- Overlapping boundary-cleaning witness on the `[[2, 1, 1]]` code generated by `Z₀` with
`M = S = {0}`: `((S ∪ B) \ M).card = 0 < 1` so `isCorrectable_union_of_boundary_lt` applies,
whereas `(S ∪ (B \ M)).card = 1 ≮ 1` overcounted `S ∩ M`. -/
theorem boundary_cleaning_overlap_witness :
    let g₀ : PauliVec 2 := (0, Pi.single 0 1)
    let G : Finset (PauliVec 2) := {g₀}
    let C : StabilizerCode 2 :=
      { stab := Submodule.span (ZMod 2) (G : Set (PauliVec 2))
        isotropic := fun p hp q hq => by
          have hGfst : ∀ g ∈ G, g.fst = 0 := fun g hg => by rw [Finset.mem_singleton.mp hg]
          unfold pauliSymp
          simp [span_fst_zero hGfst hp, span_fst_zero hGfst hq] }
    let M : Finset (Fin 2) := {0}
    let S : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := (G.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp
    C.logicalDim = 1 ∧
      C.HasDistance 1 ∧
      ((S ∪ B) \ M).card < 1 ∧
      ¬ (S ∪ (B \ M)).card < 1 ∧
      C.IsCorrectable (M ∪ S) := by
  intro g₀ G C M S B
  have hGfst : ∀ g ∈ G, g.fst = 0 := fun g hg => by rw [Finset.mem_singleton.mp hg]
  have hGsnd1 : ∀ g ∈ G, g.snd 1 = 0 := fun g hg => by rw [Finset.mem_singleton.mp hg]; simp [g₀]
  have hD : C.HasDistance 1 := fun p _ hpS => by
    by_contra h0
    have hemp : pauliSupp p = ∅ := Finset.card_eq_zero.mp (by unfold pauliVecWeight at h0; omega)
    exact hpS ((pauliVec_eq_zero_of_supp_empty hemp.subset).symm ▸ C.stab.zero_mem)
  have hM : C.IsCorrectable M :=
    isCorrectable_singleton_of_Z_mem (Submodule.subset_span (Finset.mem_singleton_self g₀))
  have hbd : ((S ∪ B) \ M).card < 1 := by decide
  have hover : ¬ (S ∪ (B \ M)).card < 1 := by decide
  have hcorr : C.IsCorrectable (M ∪ S) :=
    C.isCorrectable_union_of_boundary_lt rfl hD hM hbd
  let z₁ : PauliVec 2 := (0, Pi.single 1 1)
  have hz₁C : z₁ ∈ C.centralizer := fun q hq => by
    unfold pauliSymp; simp [z₁, span_fst_zero hGfst hq]
  have hz₁S : z₁ ∉ C.stab := fun h => by
    have h1 := span_snd_apply_zero hGsnd1 h
    simp [z₁] at h1
  have hk_ge : 1 ≤ C.logicalDim := one_le_logicalDim_of_exists_nontrivial hz₁C hz₁S
  have hk_le : C.logicalDim ≤ 1 := by
    have hcov : ∀ i : Fin 2, i ∈ M ∨ i ∈ (∅ : Finset (Fin 2)) ∨ i ∈ ({1} : Finset (Fin 2)) := by
      intro i; fin_cases i <;> decide
    simpa only [Finset.card_singleton] using
      C.logicalDim_le_card_of_correctable_pair hM C.isCorrectable_empty hcov
  exact ⟨by omega, hD, hbd, hover, hcorr⟩

/-- Incomparable-subspace (`¬ (U ≤ V)`) witness exercising both `pauli_distance_le_n_of_finrank_lt`
and `finrank_le_finrank_add_two_mul_card_of_clean_cover` without an inclusion hypothesis. -/
theorem incomparable_subspaces_witness :
    let U : Submodule (ZMod 2) (PauliVec 3) := pauliSupportedOn ({0} : Finset (Fin 3))
    let V : Submodule (ZMod 2) (PauliVec 3) := pauliSupportedOn ({1, 2} : Finset (Fin 3))
    ¬ (U ≤ V) ∧
      (1 : ℕ) ≤ 3 ∧
      Module.finrank (ZMod 2) V ≤
        Module.finrank (ZMod 2) U + 2 * ({1, 2} : Finset (Fin 3)).card := by
  intro U V
  have hnotle : ¬ (U ≤ V) := fun hUV => by
    have hpU : ((0 : Fin 3 → ZMod 2), Pi.single (0 : Fin 3) (1 : ZMod 2)) ∈ U := by
      change pauliSupp _ ⊆ {0}; decide
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) :=
      hUV hpU (by decide : (0 : Fin 3) ∈ pauliSupp ((0 : Fin 3 → ZMod 2), Pi.single 0 1))
    revert h0; decide
  have hlt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) V := by
    rw [finrank_pauliSupportedOn, finrank_pauliSupportedOn]; decide
  have hD : ∀ p ∈ V, p ∉ U → 1 ≤ pauliVecWeight p := fun p _ hpU => by
    by_contra h0
    have hemp : pauliSupp p = ∅ := Finset.card_eq_zero.mp (by unfold pauliVecWeight at h0; omega)
    exact hpU ((pauliVec_eq_zero_of_supp_empty hemp.subset).symm ▸ U.zero_mem)
  have hclean : V ≤ U ⊔ pauliSupportedOn ({0} : Finset (Fin 3))ᶜ := fun p hp =>
    Submodule.mem_sup_right
      (hp.trans (by decide : ({1, 2} : Finset (Fin 3)) ⊆ ({0} : Finset (Fin 3))ᶜ))
  have hcov : ∀ i : Fin 3,
      i ∈ ({0} : Finset (Fin 3)) ∨ i ∈ ({0} : Finset (Fin 3)) ∨ i ∈ ({1, 2} : Finset (Fin 3)) := by
    intro i; fin_cases i <;> decide
  exact ⟨hnotle, pauli_distance_le_n_of_finrank_lt hlt hD,
    finrank_le_finrank_add_two_mul_card_of_clean_cover hclean inf_le_right hcov⟩

end CslibFrontierTests.Foundations.Quantum.StabilizerCode
