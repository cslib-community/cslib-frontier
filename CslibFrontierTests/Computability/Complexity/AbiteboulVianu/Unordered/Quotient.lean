/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient

/-!
# Tests for canonical `k`-pebble quotient structure `I_k(M)` and `FO(PFP)` translation
-/

open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Quotient.Tests

/-- Concrete strict weak order on `Bool × Bool` comparing only the first coordinate: checks
`IsStrictWeakOrder`, `incomp` (both holding and failing), and `IsStrictWeakOrder.exists_rank`. -/
example :
    let fstLt : Bool × Bool → Bool × Bool → Prop := fun p q => p.1 = false ∧ q.1 = true
    incomp fstLt (false, false) (false, true) ∧
      ¬ incomp fstLt (false, false) (true, false) ∧
      ∃ (q : ℕ) (rank : Bool × Bool → Fin q), Function.Surjective rank ∧
        (∀ x y, fstLt x y ↔ rank x < rank y) ∧ (∀ x y, incomp fstLt x y ↔ rank x = rank y) := by
  intro fstLt
  have hwo : IsStrictWeakOrder fstLt :=
    { irrefl := fun p h => by cases p.1 <;> simp [fstLt] at h
      trans := fun _ _ _ hpq hqr => ⟨hpq.1, hqr.2⟩
      cotrans := fun _ _ r hpq => by
        cases hr : r.1
        · exact Or.inr ⟨hr, hpq.2⟩
        · exact Or.inl ⟨hpq.1, hr⟩ }
  exact ⟨⟨fun h => Bool.false_ne_true h.2, fun h => Bool.false_ne_true h.2⟩,
    fun h => h.1 ⟨rfl, rfl⟩, hwo.exists_rank⟩

/-- End-to-end check on `Fin 2` over the empty relational vocabulary: exercises
`ltInf_isStrictWeakOrder`, `eqvInf_iff_pebbleWinsForever`, `pebbleWinsForever_comp`,
`exists_lfp_ltInf`, `two_le_quotSize`, `realize_quotRelF`, and `realize_translatePFPSentence`. -/
example :
    letI : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
    let v : Cslib.Logic.Vocabulary Language.empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩
    let φ : PFP.Formula Language.empty [] Empty :=
      .ex (.ex (.neg (.ofFO ((Term.var (some none)).equal (.var none)))))
    let k := max 2 (pfpDepth φ)
    ∃ (q : ℕ) (hq : 2 ≤ q) (rank : (Fin k → Fin 2) → Fin q),
      letI := quotStructure v rank
      letI : Fact (2 ≤ q) := ⟨hq⟩
      (∀ u : Fin k → Fin 2, eqvInf v k u u) ∧
      (∀ {r} (R : (quotLang v k).Relations r),
        ∃ ltF : LFP.Formula Language.empty [] (Fin k ⊕ Fin k),
          ∀ env, (quotRelF v ltF R).Realize ScopedEnv.empty env ↔
            (quotStructure v rank).RelMap R (fun i => rank (fun j => env (i, j)))) ∧
      (translatePFPSentence v φ (Nat.le_max_right 2 _)).Realize
        (M := Fin q) PFP.interpretation ScopedEnv.empty Empty.elim := by
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
  intro v φ k
  have hwo : IsStrictWeakOrder (ltInf v k (M := Fin 2)) := ltInf_isStrictWeakOrder v k
  obtain ⟨q, rank, hsurj, hlt, heqv⟩ := hwo.exists_rank
  have hq : 2 ≤ q := two_le_quotSize (Nat.le_max_left 2 _) (a := (0 : Fin 2)) (b := 1)
    (by decide) heqv
  obtain ⟨ltF, hltF⟩ := exists_lfp_ltInf v k
  have hr : Pullback.RankSpec ltF rank :=
    ⟨hsurj, fun u w => (hltF u w).trans (hlt u w)⟩
  refine ⟨q, hq, rank, ?_, ?_, ?_⟩
  · intro u
    have hself : eqvInf v k u u := (heqv u u).mpr rfl
    exact (eqvInf_iff_pebbleWinsForever v k u u).mpr
      (pebbleWinsForever_comp ((eqvInf_iff_pebbleWinsForever v k u u).mp hself) id)
  · intro _ R
    exact ⟨ltF, fun env => realize_quotRelF hr heqv R env⟩
  · exact (realize_translatePFPSentence hq hsurj heqv φ (Nat.le_max_right 2 _)).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩

end Cslib.Logic.FO.Unordered.Quotient.Tests
