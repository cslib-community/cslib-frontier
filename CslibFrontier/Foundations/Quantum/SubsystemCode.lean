/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerCode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Pauli subsystem codes, Cleaning Lemma, Union Lemma, and Quantum Singleton Bound

This module generalizes `Cslib.Quantum.StabilizerCode` to arbitrary Pauli **subsystem codes**
([Poulin2005, Section II]) over the canonical symplectic Pauli space `Cslib.Quantum.PauliVec n`:

1. **Symplectic subsystem codes and exact dimension law (`SubsystemCode`, `stab`, `bareLogical`,
   `dressedLogical`, `logicalDim`, `two_mul_logicalDim_add_finrank_gauge_add_finrank_stab`):**
   A subsystem code is specified by an arbitrary `𝔽₂`-subspace `gauge ≤ PauliVec n` (not required
   to be isotropic). Its stabilizer center is `stab = gauge ⊓ sympOrth gauge`, its bare logical
   subspace is `bareLogical = sympOrth gauge`, and its dressed logical subspace is
   `dressedLogical = sympOrth stab = gauge ⊔ bareLogical`. Nondegeneracy and alternation of
   `pauliSymp` imply that `finrank V - finrank (V ⊓ sympOrth V)` is always even
   (`even_finrank_sub_radical`), giving the exact dimension law
   `2 * logicalDim + finrank gauge + finrank stab = 2 * n` ([Poulin2005, Section II]).
2. **Dressed and bare correctability, Cleaning Lemmas, Union Lemma, and Expansion Lemma
   (`HasDistance`, `IsCorrectable`, `IsBareCorrectable`, `cleaning_lemma_iff`, `cleaning_lemma`,
   `bare_cleaning_lemma_iff`, `bare_cleaning_lemma`, `isBareCorrectable_union_of_decoupled`,
   `isBareCorrectable_biUnion_of_pairwise_decoupled`,
   `isBareCorrectable_union_of_boundary_lt`):**
   A region `M` is dressed-correctable (`IsCorrectable`) when `dressedLogical ⊓ P(M) ≤ gauge`,
   which is symplectically dual to cleaning every bare logical off `M` by a stabilizer
   (subsystem generalization of [BravyiTerhal2009, Lemma 1]; [Bravyi2011, Section VI]). Dually,
   `M` is bare-correctable (`IsBareCorrectable`) when `bareLogical ⊓ P(M) ≤ stab`, equivalent to
   cleaning every dressed logical off `M` by a gauge operator ([Bravyi2011, Section VI]). Bare
   correctability satisfies both the Union Lemma (subsystem generalization of
   [BravyiPoulinTerhal2010, Lemma 2]; [Bravyi2011, Section VI]) and the local-cleaning Expansion
   Lemma with respect to any generating set of `gauge`.
3. **Complement, Tripartition, and Subsystem Quantum Singleton Bounds
   (`logicalDim_le_card_compl_of_isBareCorrectable`,
   `logicalDim_le_card_of_bare_and_correctable`, `logicalDim_le_card_of_correctable_pair`,
   `quantum_singleton_bound`):**
   Any bare-correctable region `M` satisfies `logicalDim ≤ |Mᶜ|`; any cover `A ∪ B ∪ R = univ`
   with `A` bare-correctable and `B` dressed-correctable satisfies `logicalDim ≤ |R|`
   ([Bravyi2011, Sections VI–VII]), yielding the subsystem quantum Singleton bound
   `logicalDim + 2 * (d - 1) ≤ n`.
4. **Stabilizer-code embedding (`StabilizerCode.toSubsystemCode`):**
   Every `StabilizerCode n` embeds canonically into `SubsystemCode n` with `gauge = stab`,
   preserving `stab`, `logicalDim`, `HasDistance`, and correctability.

## Main definitions

* `Cslib.Quantum.SubsystemCode`, `Cslib.Quantum.SubsystemCode.stab`,
  `Cslib.Quantum.SubsystemCode.bareLogical`, `Cslib.Quantum.SubsystemCode.dressedLogical`,
  `Cslib.Quantum.SubsystemCode.logicalDim`, `Cslib.Quantum.SubsystemCode.HasDistance`,
  `Cslib.Quantum.SubsystemCode.IsCorrectable`, `Cslib.Quantum.SubsystemCode.IsBareCorrectable`:
  Pauli subsystem codes, parameters, and dressed/bare correctability.
* `Cslib.Quantum.StabilizerCode.toSubsystemCode`: canonical embedding of stabilizer codes.

## Main results

* `Cslib.Quantum.even_finrank_sub_radical`: even symplectic corank of any Pauli subspace.
* `Cslib.Quantum.SubsystemCode.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab`:
  exact subsystem dimension law `2 * k + dim G + dim S = 2 * n` ([Poulin2005, Section II]).
* `Cslib.Quantum.SubsystemCode.cleaning_lemma_iff`,
  `Cslib.Quantum.SubsystemCode.bare_cleaning_lemma_iff`: subsystem Cleaning Lemmas
  (subsystem generalization of [BravyiTerhal2009, Lemma 1]; [Bravyi2011, Section VI]).
* `Cslib.Quantum.SubsystemCode.isBareCorrectable_union_of_decoupled`,
  `Cslib.Quantum.SubsystemCode.isBareCorrectable_biUnion_of_pairwise_decoupled`,
  `Cslib.Quantum.SubsystemCode.isBareCorrectable_union_of_boundary_lt`:
  gauge-generator Union and Expansion Lemmas for bare-correctable regions
  ([Bravyi2011, Section VI]).
* `Cslib.Quantum.SubsystemCode.logicalDim_le_card_compl_of_isBareCorrectable`,
  `Cslib.Quantum.SubsystemCode.logicalDim_le_card_of_bare_and_correctable`,
  `Cslib.Quantum.SubsystemCode.logicalDim_le_card_of_correctable_pair`,
  `Cslib.Quantum.SubsystemCode.quantum_singleton_bound`:
  subsystem complement, tripartition, and quantum Singleton bounds
  ([Bravyi2011, Sections VI–VII]).

## References

* [D. Poulin, *Stabilizer Formalism for Operator Quantum Error Correction*][Poulin2005]
* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
* [S. Bravyi, *Subsystem codes with spatially local generators*][Bravyi2011]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### 1. Alternating corank parity -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- Because `pauliSymp` is alternating over `𝔽₂`, the quotient of any subspace `V ≤ PauliVec n` by
its radical `V ⊓ sympOrth V` carries a nondegenerate alternating form and therefore has even
dimension. -/
theorem even_finrank_sub_radical {n : ℕ} (V : Submodule (ZMod 2) (PauliVec n)) :
    Even (Module.finrank (ZMod 2) V -
      Module.finrank (ZMod 2) (V ⊓ sympOrth V : Submodule (ZMod 2) (PauliVec n))) := by
  suffices h : ∀ m : ℕ, ∀ U : Submodule (ZMod 2) (PauliVec n),
      Module.finrank (ZMod 2) U -
        Module.finrank (ZMod 2) (U ⊓ sympOrth U : Submodule (ZMod 2) (PauliVec n)) = m →
      Even m from h _ V rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hm
    let R : Submodule (ZMod 2) (PauliVec n) := U ⊓ sympOrth U
    by_cases hUR : U ≤ R
    · have heq : U = R := le_antisymm hUR inf_le_left
      have hmR : Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) R = m := hm
      have hm0 : m = 0 := by rw [← hmR, heq, Nat.sub_self]
      rw [hm0]
      exact Even.zero
    · have hex : ∃ u ∈ U, u ∉ R := by
        by_contra hall
        push Not at hall
        exact hUR hall
      rcases hex with ⟨u, huU, huR⟩
      have hu_not_orth : u ∉ sympOrth U := fun h => huR ⟨huU, h⟩
      rw [mem_sympOrth] at hu_not_orth
      push Not at hu_not_orth
      rcases hu_not_orth with ⟨v, hvU, huv_ne⟩
      have huv : pauliSymp u v = 1 := zmod2_eq_one_of_ne_zero huv_ne
      let H : Submodule (ZMod 2) (PauliVec n) := Submodule.span (ZMod 2) ({u, v} : Set (PauliVec n))
      let U' : Submodule (ZMod 2) (PauliVec n) := U ⊓ sympOrth H
      have hH_le : H ≤ U := Submodule.span_le.mpr (Set.pair_subset huU hvU)
      have hmem_H : ∀ x ∈ H, ∃ a b : ZMod 2, x = a • u + b • v := by
        intro x hx
        rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
        exact ⟨a, b, rfl⟩
      have hH_dim : Module.finrank (ZMod 2) H = 2 := by
        let e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] H :=
          { toFun := fun p =>
              ⟨p.fst • u + p.snd • v,
                Submodule.add_mem _
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
                  (Submodule.smul_mem _ _
                    (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))⟩
            invFun := fun x => (pauliSymp x.val v, pauliSymp x.val u)
            map_add' := fun p q => Subtype.ext (by
              simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul]
              abel)
            map_smul' := fun c p => Subtype.ext (by
              simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
                smul_add, smul_smul, smul_eq_mul])
            left_inv := fun ⟨a, b⟩ => by
              refine Prod.ext ?_ ?_
              · change pauliSymp (a • u + b • v) v = a
                rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                  huv, pauliSymp_self, mul_one, mul_zero, add_zero]
              · change pauliSymp (a • u + b • v) u = b
                rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                  pauliSymp_self, pauliSymp_comm v u, huv, mul_zero, mul_one, zero_add]
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              rcases hmem_H x hx with ⟨a, b, rfl⟩
              have h1 : pauliSymp (a • u + b • v) v = a := by
                rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                  huv, pauliSymp_self, mul_one, mul_zero, add_zero]
              have h2 : pauliSymp (a • u + b • v) u = b := by
                rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                  pauliSymp_self, pauliSymp_comm v u, huv, mul_zero, mul_one, zero_add]
              change pauliSymp (a • u + b • v) v • u + pauliSymp (a • u + b • v) u • v =
                a • u + b • v
              rw [h1, h2] }
        rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]
      have hHU'_inf : H ⊓ U' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hxH, _, hxO⟩
        rcases hmem_H x hxH with ⟨a, b, rfl⟩
        have h1 : pauliSymp (a • u + b • v) v = 0 :=
          hxO v (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v)))
        have h2 : pauliSymp (a • u + b • v) u = 0 :=
          hxO u (Submodule.subset_span (Set.mem_insert u {v}))
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
          huv, pauliSymp_self, mul_one, mul_zero, add_zero] at h1
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
          pauliSymp_self, pauliSymp_comm v u, huv, mul_zero, mul_one, zero_add] at h2
        rw [h1, h2, zero_smul, zero_smul, add_zero]
      have hHU'_sup : H ⊔ U' = U := by
        apply le_antisymm
        · exact sup_le hH_le inf_le_left
        · intro w hwU
          let a : ZMod 2 := pauliSymp w v
          let b : ZMod 2 := pauliSymp w u
          let hpart : PauliVec n := a • u + b • v
          have hhH : hpart ∈ H :=
            Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
          have hw'_mem : w + hpart ∈ U' := by
            refine ⟨U.add_mem hwU (hH_le hhH), fun q hqH => ?_⟩
            rcases hmem_H q hqH with ⟨c, d, rfl⟩
            have hwu : pauliSymp (w + hpart) u = 0 := by
              rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                pauliSymp_self, pauliSymp_comm v u, huv, mul_zero, mul_one, zero_add]
              exact zmod2_add_self (pauliSymp w u)
            have hwv : pauliSymp (w + hpart) v = 0 := by
              rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left,
                huv, pauliSymp_self, mul_one, mul_zero, add_zero]
              exact zmod2_add_self (pauliSymp w v)
            rw [pauliSymp_add_right, pauliSymp_smul_right, pauliSymp_smul_right, hwu, hwv,
              mul_zero, mul_zero, add_zero]
          have hdecomp : hpart + (w + hpart) = w := by
            rw [add_comm hpart (w + hpart), pauliVec_add_cancel_right]
          rw [← hdecomp]
          exact Submodule.add_mem_sup hhH hw'_mem
      have hrad_eq : (U' ⊓ sympOrth U' : Submodule (ZMod 2) (PauliVec n)) = R := by
        apply le_antisymm
        · intro x ⟨⟨hxU, hxOH⟩, hxOU'⟩
          refine ⟨hxU, ?_⟩
          rw [← hHU'_sup, sympOrth_sup]
          exact ⟨hxOH, hxOU'⟩
        · intro x ⟨hxU, hxOU⟩
          refine ⟨⟨hxU, sympOrth_antitone hH_le hxOU⟩, sympOrth_antitone inf_le_left hxOU⟩
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq H U'
      rw [hHU'_sup, hHU'_inf, hH_dim, finrank_bot, add_zero] at hmod
      have hR_le_U' : Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) U' := by
        rw [← hrad_eq]
        exact Submodule.finrank_mono inf_le_left
      have hmR : Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) R = m := hm
      have hsub_eq : Module.finrank (ZMod 2) U' -
          Module.finrank (ZMod 2) (U' ⊓ sympOrth U' : Submodule (ZMod 2) (PauliVec n)) = m - 2 := by
        rw [hrad_eq]
        omega
      have hm_ge : 2 ≤ m := by omega
      have hev := ih (m - 2) (by omega) U' hsub_eq
      rcases hev with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-! ### 2. Symplectic Pauli subsystem codes and exact dimension law -/

/-- A Pauli **subsystem code** on `n` qubits ([Poulin2005]), specified by an arbitrary
`𝔽₂`-subspace `gauge ≤ PauliVec n` (the unsigned gauge group modulo phases). -/
structure SubsystemCode (n : ℕ) where
  /-- The unsigned gauge subspace `G ≤ (𝔽₂)^n × (𝔽₂)^n` (not necessarily isotropic). -/
  gauge : Submodule (ZMod 2) (PauliVec n)

namespace SubsystemCode

variable {n : ℕ}

/-- The stabilizer subspace `S = G ⊓ G^⊥` (the center of the gauge group modulo phases). -/
@[expose] def stab (C : SubsystemCode n) : Submodule (ZMod 2) (PauliVec n) :=
  C.gauge ⊓ sympOrth C.gauge

/-- The bare logical subspace `C(G) = G^⊥` of operators commuting with all gauge operators. -/
@[expose] def bareLogical (C : SubsystemCode n) : Submodule (ZMod 2) (PauliVec n) :=
  sympOrth C.gauge

/-- The dressed logical subspace `C(S) = S^⊥` of operators commuting with all stabilizers. -/
@[expose] def dressedLogical (C : SubsystemCode n) : Submodule (ZMod 2) (PauliVec n) :=
  sympOrth C.stab

/-- The dressed logical subspace decomposes as the join of gauge and bare logical operators:
`C(S) = G ⊔ C(G)`. -/
theorem dressedLogical_eq_gauge_sup_bareLogical (C : SubsystemCode n) :
    C.dressedLogical = C.gauge ⊔ C.bareLogical := by
  rw [dressedLogical, stab, sympOrth_inf, bareLogical, sympOrth_sympOrth, sup_comm]

/-- Every stabilizer lies in the gauge subspace: `S ≤ G`. -/
theorem stab_le_gauge (C : SubsystemCode n) : C.stab ≤ C.gauge :=
  inf_le_left

/-- Every stabilizer is a bare logical operator: `S ≤ C(G)`. -/
theorem stab_le_bareLogical (C : SubsystemCode n) : C.stab ≤ C.bareLogical :=
  inf_le_right

/-- Every gauge operator is a dressed logical operator: `G ≤ C(S)`. -/
theorem gauge_le_dressedLogical (C : SubsystemCode n) : C.gauge ≤ C.dressedLogical := by
  rw [C.dressedLogical_eq_gauge_sup_bareLogical]
  exact le_sup_left

/-- Every bare logical operator is a dressed logical operator: `C(G) ≤ C(S)`. -/
theorem bareLogical_le_dressedLogical (C : SubsystemCode n) :
    C.bareLogical ≤ C.dressedLogical := by
  rw [C.dressedLogical_eq_gauge_sup_bareLogical]
  exact le_sup_right

/-- The number of encoded logical qubits `k = (dim C(G) - dim S) / 2`. -/
@[expose] noncomputable def logicalDim (C : SubsystemCode n) : ℕ :=
  (Module.finrank (ZMod 2) C.bareLogical - Module.finrank (ZMod 2) C.stab) / 2

/-- Exact bare logical dimension: `dim C(G) = dim S + 2 * k`. -/
theorem finrank_bareLogical_eq (C : SubsystemCode n) :
    Module.finrank (ZMod 2) C.bareLogical =
      Module.finrank (ZMod 2) C.stab + 2 * C.logicalDim := by
  have hrad : (C.bareLogical ⊓ sympOrth C.bareLogical : Submodule (ZMod 2) (PauliVec n)) =
      C.stab := by
    rw [bareLogical, sympOrth_sympOrth, inf_comm, stab]
  have hev := even_finrank_sub_radical C.bareLogical
  rw [hrad] at hev
  have hle : Module.finrank (ZMod 2) C.stab ≤ Module.finrank (ZMod 2) C.bareLogical :=
    Submodule.finrank_mono C.stab_le_bareLogical
  rcases hev with ⟨r, hr⟩
  rw [logicalDim]
  omega

/-- **Exact Subsystem Code Dimension Law** ([Poulin2005, Section II]):
`2 * k + dim G + dim S = 2 * n`. -/
theorem two_mul_logicalDim_add_finrank_gauge_add_finrank_stab (C : SubsystemCode n) :
    2 * C.logicalDim + Module.finrank (ZMod 2) C.gauge + Module.finrank (ZMod 2) C.stab =
      2 * n := by
  have hdual := finrank_sympOrth_add_finrank C.gauge
  have hbare := C.finrank_bareLogical_eq
  change Module.finrank (ZMod 2) C.bareLogical + Module.finrank (ZMod 2) C.gauge = 2 * n at hdual
  omega

/-- Exact dressed logical dimension: `dim C(S) = dim G + 2 * k`. -/
theorem finrank_dressedLogical_eq (C : SubsystemCode n) :
    Module.finrank (ZMod 2) C.dressedLogical =
      Module.finrank (ZMod 2) C.gauge + 2 * C.logicalDim := by
  have hdual := finrank_sympOrth_add_finrank C.stab
  have hlaw := C.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
  change Module.finrank (ZMod 2) C.dressedLogical + Module.finrank (ZMod 2) C.stab = 2 * n at hdual
  omega

/-- The logical dimension is at most the number of physical qubits `n`. -/
theorem logicalDim_le (C : SubsystemCode n) : C.logicalDim ≤ n := by
  have hlaw := C.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
  omega

/-! ### 3. Dressed distance, correctability, Cleaning Lemmas, Union and Expansion Lemmas -/

/-- `C` has dressed quantum distance at least `d` if every nontrivial dressed logical operator
`p ∈ C(S) \ G` has Pauli weight at least `d`. -/
@[expose] def HasDistance (C : SubsystemCode n) (d : ℕ) : Prop :=
  ∀ p ∈ C.dressedLogical, p ∉ C.gauge → d ≤ pauliVecWeight p

/-- If `0 < C.logicalDim` and `C.HasDistance d`, then `d ≤ n`. -/
theorem distance_le_n (C : SubsystemCode n) {d : ℕ}
    (hk : 0 < C.logicalDim) (hD : C.HasDistance d) : d ≤ n := by
  have hne : C.gauge ≠ C.dressedLogical := fun heq => by
    have hdim := C.finrank_dressedLogical_eq; rw [heq] at hdim; omega
  have hex : ∃ p ∈ C.dressedLogical, p ∉ C.gauge := by
    by_contra h; push Not at h; exact hne (le_antisymm C.gauge_le_dressedLogical fun p hp => h p hp)
  rcases hex with ⟨p, hpC, hpG⟩
  exact (hD p hpC hpG).trans (pauliVecWeight_le p)

/-- A qubit region `M` is **dressed-correctable** (`IsCorrectable`) if it supports no nontrivial
dressed logical operator: `C(S) ⊓ P(M) ≤ G`. -/
@[expose] def IsCorrectable (C : SubsystemCode n) (M : Finset (Fin n)) : Prop :=
  C.dressedLogical ⊓ pauliSupportedOn M ≤ C.gauge

/-- A qubit region `M` is **bare-correctable** (`IsBareCorrectable`) if it supports no nontrivial
bare logical operator: `C(G) ⊓ P(M) ≤ S`. -/
@[expose] def IsBareCorrectable (C : SubsystemCode n) (M : Finset (Fin n)) : Prop :=
  C.bareLogical ⊓ pauliSupportedOn M ≤ C.stab

/-- Dressed correctability implies bare correctability. -/
theorem isBareCorrectable_of_isCorrectable (C : SubsystemCode n) {M : Finset (Fin n)}
    (hM : C.IsCorrectable M) : C.IsBareCorrectable M :=
  fun _ ⟨hpB, hpM⟩ => ⟨hM ⟨C.bareLogical_le_dressedLogical hpB, hpM⟩, hpB⟩

/-- Any region of cardinality strictly less than the dressed distance is dressed-correctable. -/
theorem isCorrectable_of_card_lt (C : SubsystemCode n) {d : ℕ} (hD : C.HasDistance d)
    {M : Finset (Fin n)} (hM : M.card < d) : C.IsCorrectable M := by
  intro p ⟨hpC, hpM⟩
  by_contra hnot
  have hwt : d ≤ pauliVecWeight p := hD p hpC hnot
  have hle : pauliVecWeight p ≤ M.card := Finset.card_le_card hpM
  omega

/-- Any region of cardinality strictly less than the dressed distance is bare-correctable. -/
theorem isBareCorrectable_of_card_lt (C : SubsystemCode n) {d : ℕ} (hD : C.HasDistance d)
    {M : Finset (Fin n)} (hM : M.card < d) : C.IsBareCorrectable M :=
  C.isBareCorrectable_of_isCorrectable (C.isCorrectable_of_card_lt hD hM)

/-- Subsets of dressed-correctable regions are dressed-correctable. -/
theorem isCorrectable_mono (C : SubsystemCode n) {M₁ M₂ : Finset (Fin n)}
    (hsub : M₁ ⊆ M₂) (hM₂ : C.IsCorrectable M₂) : C.IsCorrectable M₁ :=
  fun _ ⟨hpC, hp1⟩ => hM₂ ⟨hpC, hp1.trans hsub⟩

/-- Subsets of bare-correctable regions are bare-correctable. -/
theorem isBareCorrectable_mono (C : SubsystemCode n) {M₁ M₂ : Finset (Fin n)}
    (hsub : M₁ ⊆ M₂) (hM₂ : C.IsBareCorrectable M₂) : C.IsBareCorrectable M₁ :=
  fun _ ⟨hpB, hp1⟩ => hM₂ ⟨hpB, hp1.trans hsub⟩

/-- The empty region is always dressed-correctable. -/
theorem isCorrectable_empty (C : SubsystemCode n) : C.IsCorrectable ∅ := fun _ ⟨_, hp⟩ => by
  rw [pauliVec_eq_zero_of_supp_empty hp]; exact C.gauge.zero_mem

/-- The empty region is always bare-correctable. -/
theorem isBareCorrectable_empty (C : SubsystemCode n) : C.IsBareCorrectable ∅ :=
  C.isBareCorrectable_of_isCorrectable C.isCorrectable_empty

/-- **Subsystem Cleaning Lemma (bare-by-stabilizer form)** (subsystem generalization of
[BravyiTerhal2009, Lemma 1]; [Bravyi2011, Section VI]):
`M` is dressed-correctable iff every bare logical operator decomposes as a stabilizer plus an
operator supported outside `M`. -/
theorem cleaning_lemma_iff (C : SubsystemCode n) (M : Finset (Fin n)) :
    C.IsCorrectable M ↔ C.bareLogical ≤ C.stab ⊔ pauliSupportedOn Mᶜ := by
  constructor
  · intro hcorr
    have h := sympOrth_antitone hcorr
    rw [sympOrth_inf, dressedLogical, sympOrth_sympOrth, sympOrth_pauliSupportedOn] at h
    exact h
  · intro hclean
    have h := sympOrth_antitone hclean
    rw [sympOrth_sup, bareLogical, sympOrth_sympOrth, sympOrth_pauliSupportedOn, compl_compl] at h
    exact h

/-- **Subsystem Cleaning Lemma (bare-by-stabilizer witness)** (subsystem generalization of
[BravyiTerhal2009, Lemma 1]; [Bravyi2011, Section VI]):
if `M` is dressed-correctable, every bare logical `p ∈ C(G)` has a stabilizer-equivalent
representative `p + s` (`s ∈ S`) supported outside `M`. -/
theorem cleaning_lemma (C : SubsystemCode n) {M : Finset (Fin n)} (hM : C.IsCorrectable M)
    {p : PauliVec n} (hp : p ∈ C.bareLogical) :
    ∃ s ∈ C.stab, pauliSupp (p + s) ⊆ Mᶜ := by
  have hmem := (C.cleaning_lemma_iff M).mp hM hp
  rcases Submodule.mem_sup.mp hmem with ⟨s, hs, q, hq, rfl⟩
  refine ⟨s, hs, ?_⟩
  have hsum : s + q + s = q := by rw [add_comm s q, pauliVec_add_cancel_right]
  rw [hsum]
  exact hq

/-- **Subsystem Cleaning Lemma (dressed-by-gauge form)** ([Bravyi2011, Section VI]):
`M` is bare-correctable iff every dressed logical operator decomposes as a gauge operator plus an
operator supported outside `M`. -/
theorem bare_cleaning_lemma_iff (C : SubsystemCode n) (M : Finset (Fin n)) :
    C.IsBareCorrectable M ↔ C.dressedLogical ≤ C.gauge ⊔ pauliSupportedOn Mᶜ := by
  constructor
  · intro hcorr
    have h := sympOrth_antitone hcorr
    rw [sympOrth_inf, bareLogical, sympOrth_sympOrth, sympOrth_pauliSupportedOn] at h
    exact h
  · intro hclean
    have h := sympOrth_antitone hclean
    rw [sympOrth_sup, dressedLogical, sympOrth_sympOrth, sympOrth_pauliSupportedOn,
      compl_compl] at h
    exact h

/-- **Subsystem Cleaning Lemma (dressed-by-gauge witness)** ([Bravyi2011, Section VI]):
if `M` is bare-correctable, every dressed logical `p ∈ C(S)` has a gauge-equivalent
representative `p + g` (`g ∈ G`) supported outside `M`. -/
theorem bare_cleaning_lemma (C : SubsystemCode n) {M : Finset (Fin n)}
    (hM : C.IsBareCorrectable M) {p : PauliVec n} (hp : p ∈ C.dressedLogical) :
    ∃ g ∈ C.gauge, pauliSupp (p + g) ⊆ Mᶜ := by
  have hmem := (C.bare_cleaning_lemma_iff M).mp hM hp
  rcases Submodule.mem_sup.mp hmem with ⟨g, hg, q, hq, rfl⟩
  refine ⟨g, hg, ?_⟩
  have hsum : g + q + g = q := by rw [add_comm g q, pauliVec_add_cancel_right]
  rw [hsum]
  exact hq

/-- **Subsystem Union Lemma (two regions)** (subsystem generalization of
[BravyiPoulinTerhal2010, Lemma 2]; [Bravyi2011, Section VI]):
if `M₁` and `M₂` are bare-correctable and decoupled with respect to a generating set `G` of
`C.gauge`, then `M₁ ∪ M₂` is bare-correctable. -/
theorem isBareCorrectable_union_of_decoupled (C : SubsystemCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.gauge)
    {M₁ M₂ : Finset (Fin n)} (h₁ : C.IsBareCorrectable M₁) (h₂ : C.IsBareCorrectable M₂)
    (hdec : IsDecoupled G M₁ M₂) :
    C.IsBareCorrectable (M₁ ∪ M₂) := by
  intro p ⟨hpB, hpU⟩
  let p₁ := pauliRestrict M₁ p
  let p₂ := pauliRestrict M₂ p
  have hsplit : p₁ + p₂ = p := pauliRestrict_add_eq_of_subset_union hdec.1 hpU
  have hp1S : p₁ ∈ C.stab :=
    h₁ ⟨pauliRestrict_mem_sympOrth_of_isDecoupled hG hdec hpB hpU,
      pauliSupp_pauliRestrict_subset M₁ p⟩
  have hp2B : p₂ ∈ C.bareLogical := by
    have hp2eq : p₂ = p + p₁ := by rw [← hsplit, add_comm p₁ p₂, pauliVec_add_cancel_right]
    rw [hp2eq]
    exact C.bareLogical.add_mem hpB (C.stab_le_bareLogical hp1S)
  have hp2S : p₂ ∈ C.stab := h₂ ⟨hp2B, pauliSupp_pauliRestrict_subset M₂ p⟩
  rw [← hsplit]
  exact C.stab.add_mem hp1S hp2S

/-- **Subsystem Union Lemma (finite family)** (subsystem generalization of
[BravyiPoulinTerhal2010, Lemma 2]; [Bravyi2011, Section VI]):
the union of any finite family of pairwise decoupled bare-correctable regions (with respect to a
generating set of `C.gauge`) is bare-correctable. -/
theorem isBareCorrectable_biUnion_of_pairwise_decoupled {ι : Type*}
    (C : SubsystemCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.gauge)
    (s : Finset ι) (R : ι → Finset (Fin n))
    (hcorr : ∀ i ∈ s, C.IsBareCorrectable (R i))
    (hdec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsDecoupled G (R i) (R j)) :
    C.IsBareCorrectable (s.biUnion R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty]; exact C.isBareCorrectable_empty
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    exact C.isBareCorrectable_union_of_decoupled hG (hcorr a (Finset.mem_insert_self a t))
      (ih (fun i hi => hcorr i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdec i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij))
      (isDecoupled_biUnion_right fun j hj =>
        hdec a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) fun h => ha (h ▸ hj))

/-- **Subsystem Local-Cleaning Expansion Lemma** ([Bravyi2011, Section VI]):
if `M` is bare-correctable and the union of `S` with the exterior gauge-generator boundary of `M`
has cardinality strictly less than the dressed distance `d`, then `M ∪ S` is bare-correctable. -/
theorem isBareCorrectable_union_of_boundary_lt (C : SubsystemCode n) {G : Finset (PauliVec n)}
    (hG : Submodule.span (ZMod 2) (G : Set (PauliVec n)) = C.gauge)
    {d : ℕ} (hD : C.HasDistance d) {M S : Finset (Fin n)}
    (hM : C.IsBareCorrectable M)
    (hbd : (S ∪ ((G.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp \ M)).card < d) :
    C.IsBareCorrectable (M ∪ S) := by
  intro p ⟨hpB, hpMS⟩
  obtain ⟨g, hg, hclean⟩ := C.bare_cleaning_lemma hM (C.bareLogical_le_dressedLogical hpB)
  obtain ⟨gIn, hgIn_gauge, hpIn_bd⟩ := exists_boundary_cleaning_of_span hG hpMS hg hclean
  have hpIn_D : p + gIn ∈ C.dressedLogical :=
    C.dressedLogical.add_mem (C.bareLogical_le_dressedLogical hpB)
      (C.gauge_le_dressedLogical hgIn_gauge)
  have hpIn_G : p + gIn ∈ C.gauge := by
    by_contra hnot
    have hwt := hD (p + gIn) hpIn_D hnot
    have hle := Finset.card_le_card hpIn_bd
    change pauliVecWeight (p + gIn) ≤ _ at hle
    omega
  have hp_G : p ∈ C.gauge := by
    rw [← pauliVec_add_cancel_right p gIn]
    exact C.gauge.add_mem hpIn_G hgIn_gauge
  exact ⟨hp_G, hpB⟩

/-! ### 4. Complement, Tripartition, and Subsystem Quantum Singleton Bounds -/

/-- **Mixed Subsystem Tripartition Bound** ([Bravyi2011, Sections VI–VII]):
if `Fin n` is covered by `A ∪ B ∪ R` with `A` bare-correctable and `B` dressed-correctable, then
`C.logicalDim ≤ R.card`. -/
theorem logicalDim_le_card_of_bare_and_correctable (C : SubsystemCode n)
    {A B R : Finset (Fin n)} (hA : C.IsBareCorrectable A) (hB : C.IsCorrectable B)
    (hcov : ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) :
    C.logicalDim ≤ R.card := by
  have hbound := finrank_le_finrank_add_two_mul_card_of_clean_cover C.gauge_le_dressedLogical
    ((C.bare_cleaning_lemma_iff A).mp hA) hB hcov
  have hdim := C.finrank_dressedLogical_eq
  omega

/-- **Bare-Complement Dimension Bound** ([Bravyi2011, Sections VI–VII]):
if `M` is bare-correctable, then `C.logicalDim ≤ Mᶜ.card`. -/
theorem logicalDim_le_card_compl_of_isBareCorrectable (C : SubsystemCode n)
    {M : Finset (Fin n)} (hM : C.IsBareCorrectable M) :
    C.logicalDim ≤ Mᶜ.card :=
  C.logicalDim_le_card_of_bare_and_correctable hM C.isCorrectable_empty fun i => by
    by_cases hi : i ∈ M
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Finset.mem_compl.mpr hi))

/-- **Subsystem Tripartition Bound** ([Bravyi2011, Sections VI–VII]):
if `Fin n` is covered by `A ∪ B ∪ R` with both `A` and `B` dressed-correctable, then
`C.logicalDim ≤ R.card`. -/
theorem logicalDim_le_card_of_correctable_pair (C : SubsystemCode n)
    {A B R : Finset (Fin n)} (hA : C.IsCorrectable A) (hB : C.IsCorrectable B)
    (hcov : ∀ i : Fin n, i ∈ A ∨ i ∈ B ∨ i ∈ R) :
    C.logicalDim ≤ R.card :=
  C.logicalDim_le_card_of_bare_and_correctable (C.isBareCorrectable_of_isCorrectable hA) hB hcov

/-- **Subsystem Quantum Singleton Bound** (subsystem generalization of the quantum Singleton bound):
for any Pauli subsystem code on `n` qubits with `0 < logicalDim` and dressed distance at least
`d`, `logicalDim + 2 * (d - 1) ≤ n`. -/
theorem quantum_singleton_bound (C : SubsystemCode n) {d : ℕ}
    (hk : 0 < C.logicalDim) (hD : C.HasDistance d) :
    C.logicalDim + 2 * (d - 1) ≤ n := by
  by_cases hd : d ≤ 1
  · have hle := C.logicalDim_le; omega
  · have hdn := C.distance_le_n hk hD
    obtain ⟨A, B, R, hA, hB, hR, hcov⟩ := exists_tripartition_of_le n (d - 1)
    have hkR := C.logicalDim_le_card_of_correctable_pair
      (C.isCorrectable_of_card_lt hD (by omega))
      (C.isCorrectable_of_card_lt hD (by omega)) hcov
    omega

end SubsystemCode

/-! ### 5. Canonical embedding from `StabilizerCode` to `SubsystemCode` -/

namespace StabilizerCode

variable {n : ℕ}

/-- Every stabilizer code embeds canonically into `SubsystemCode n` with trivial gauge qubits
(`gauge = stab`). -/
@[expose] def toSubsystemCode (C : StabilizerCode n) : SubsystemCode n where
  gauge := C.stab

/-- The stabilizer center of `C.toSubsystemCode` is `C.stab`. -/
theorem toSubsystemCode_stab (C : StabilizerCode n) :
    C.toSubsystemCode.stab = C.stab :=
  inf_eq_left.mpr fun p hp q hq => C.isotropic p hp q hq

/-- `C.toSubsystemCode` preserves the logical dimension `k = n - dim S`. -/
theorem toSubsystemCode_logicalDim (C : StabilizerCode n) :
    C.toSubsystemCode.logicalDim = C.logicalDim := by
  have hlaw := C.toSubsystemCode.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
  rw [C.toSubsystemCode_stab] at hlaw
  change 2 * C.toSubsystemCode.logicalDim + Module.finrank (ZMod 2) C.stab +
    Module.finrank (ZMod 2) C.stab = 2 * n at hlaw
  rw [StabilizerCode.logicalDim]
  omega

/-- `C.toSubsystemCode` has the same distance predicate as `C`. -/
theorem toSubsystemCode_hasDistance_iff (C : StabilizerCode n) (d : ℕ) :
    C.toSubsystemCode.HasDistance d ↔ C.HasDistance d := by
  rw [SubsystemCode.HasDistance, StabilizerCode.HasDistance, SubsystemCode.dressedLogical,
    C.toSubsystemCode_stab, StabilizerCode.centralizer]
  rfl

/-- `C.toSubsystemCode` has the same dressed-correctability predicate as `C`. -/
theorem toSubsystemCode_isCorrectable_iff (C : StabilizerCode n) (M : Finset (Fin n)) :
    C.toSubsystemCode.IsCorrectable M ↔ C.IsCorrectable M := by
  rw [SubsystemCode.IsCorrectable, StabilizerCode.IsCorrectable, SubsystemCode.dressedLogical,
    C.toSubsystemCode_stab, StabilizerCode.centralizer]
  rfl

/-- On a stabilizer code, bare correctability coincides with dressed correctability. -/
theorem toSubsystemCode_isBareCorrectable_iff (C : StabilizerCode n) (M : Finset (Fin n)) :
    C.toSubsystemCode.IsBareCorrectable M ↔ C.IsCorrectable M := by
  rw [SubsystemCode.IsBareCorrectable, StabilizerCode.IsCorrectable, SubsystemCode.bareLogical,
    C.toSubsystemCode_stab, StabilizerCode.centralizer]
  rfl

end StabilizerCode

end Cslib.Quantum
