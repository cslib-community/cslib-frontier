/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Automata.NA.Basic
public import CslibFrontier.Init
import Cslib.Computability.Languages.OmegaRegularLanguage
import CslibFrontier.Computability.Automata.NA.OmegaHierarchy

/-!
# Finite-Width König's Lemma and Büchi Run-Segment Stitching

Shared combinatorial lemmas for ω-automata determinization and complementation
(`McNaughton`, `KupfermanVardiAndMichel`, `PitermanDeterminization`):

* `Cslib.Automata.Omega.nat_antitone_eventually_const`: every nonincreasing sequence `ℕ → ℕ` is
  eventually constant.
* `Cslib.Automata.Omega.exists_inf_chain`: finite-width König's lemma — an infinite sequence of
  nonempty subsets of a finite type `Q` with backward predecessors admits an infinite forward chain.
* `Cslib.Automata.Omega.HasRunSeg`, `Cslib.Automata.Omega.HasAccSeg`, and
  `Cslib.Automata.Omega.run_of_inf_accSegs`: finite run segments and segment stitching for
  `Cslib.Automata.NA.Buchi` using `Nat.segment`.
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.ωSequence Cslib.Automata Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Omega

/-- Every nonincreasing sequence `f : ℕ → ℕ` is eventually constant. -/
theorem nat_antitone_eventually_const {f : ℕ → ℕ} (hf : ∀ k, f (k + 1) ≤ f k) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, f k = f k₀ := by
  classical
  have hle : Antitone f := antitone_nat_of_succ_le hf
  have hex : ∃ m : ℕ, ∃ k : ℕ, f k = m := ⟨f 0, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex
  refine ⟨k₀, fun k hk => le_antisymm (hle hk) ?_⟩
  by_contra hlt
  exact Nat.find_min hex (hk₀ ▸ not_le.mp hlt) ⟨k, rfl⟩

/-- **Finite-width König's lemma**: an infinite sequence of nonempty subsets `L j ⊆ Q` of a finite
type `Q` where every element of `L (j + 1)` has an `E j`-predecessor in `L j` admits an infinite
forward chain `q : ℕ → Q` with `q j ∈ L j` and `E j (q j) (q (j + 1))`. -/
theorem exists_inf_chain {Q : Type*} [Finite Q] {L : ℕ → Set Q} {E : ℕ → Q → Q → Prop}
    (hne : ∀ j, (L j).Nonempty)
    (hpred : ∀ j q', q' ∈ L (j + 1) → ∃ q ∈ L j, E j q q') :
    ∃ q : ℕ → Q, (∀ j, q j ∈ L j) ∧ ∀ j, E j (q j) (q (j + 1)) := by
  obtain ⟨ρ, hL, hE⟩ :=
    ({ Tr := fun q j q' => E j q q' } : LTS Q ℕ).exists_omegaExecution_in_pred_closed
      ⟨id⟩ L hne hpred
  exact ⟨fun j => ρ j, hL, hE⟩

/-- Finite run segment of a Büchi automaton `A` on `xs` from time `t₁` to `t₂`. -/
@[expose] def HasRunSeg {Q Symbol : Type*} (A : NA.Buchi Q Symbol)
    (xs : ωSequence Symbol) (t₁ t₂ : ℕ) (q₁ q₂ : Q) : Prop :=
  ∃ r : ℕ → Q, r t₁ = q₁ ∧ r t₂ = q₂ ∧
    ∀ t, t₁ ≤ t → t < t₂ → A.Tr (r t) (xs t) (r (t + 1))

/-- Finite run segment of a Büchi automaton `A` on `xs` from `t₁` to `t₂` visiting `A.accept` at
some time `s ∈ (t₁, t₂]`. -/
@[expose] def HasAccSeg {Q Symbol : Type*} (A : NA.Buchi Q Symbol)
    (xs : ωSequence Symbol) (t₁ t₂ : ℕ) (q₁ q₂ : Q) : Prop :=
  ∃ r : ℕ → Q, r t₁ = q₁ ∧ r t₂ = q₂ ∧
    (∀ t, t₁ ≤ t → t < t₂ → A.Tr (r t) (xs t) (r (t + 1))) ∧
    ∃ s, t₁ < s ∧ s ≤ t₂ ∧ r s ∈ A.accept

/-- Zero-length run segment at time `t`. -/
theorem hasRunSeg_refl {Q Symbol : Type*} (A : NA.Buchi Q Symbol)
    (xs : ωSequence Symbol) (t : ℕ) (q : Q) : HasRunSeg A xs t t q q :=
  ⟨fun _ => q, rfl, rfl, fun _ h1 h2 => by omega⟩

private theorem runSeg_extend {Q Symbol : Type*} {A : NA.Buchi Q Symbol}
    {xs : ωSequence Symbol} {r : ℕ → Q} {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂)
    (hr1 : r t₁ = q₁) (hr2 : r t₂ = q₂)
    (hstep : ∀ t, t₁ ≤ t → t < t₂ → A.Tr (r t) (xs t) (r (t + 1)))
    (htr : A.Tr q₂ (xs t₂) q₃) :
    let r' : ℕ → Q := fun t => if t = t₂ + 1 then q₃ else r t
    r' t₁ = q₁ ∧ r' (t₂ + 1) = q₃ ∧
      (∀ t, t₁ ≤ t → t < t₂ + 1 → A.Tr (r' t) (xs t) (r' (t + 1))) ∧
      ∀ s ≤ t₂, r' s = r s := by
  refine ⟨by simp only [show t₁ ≠ t₂ + 1 by omega, ↓reduceIte, hr1],
    by simp only [↓reduceIte], fun t ht1 ht2 => ?_,
    fun s hs => by simp only [show s ≠ t₂ + 1 by omega, ↓reduceIte]⟩
  by_cases ht : t = t₂
  · subst ht
    simp only [show t ≠ t + 1 by omega, ↓reduceIte, hr2]
    exact htr
  · simp only [show t ≠ t₂ + 1 by omega, show t + 1 ≠ t₂ + 1 by omega, ↓reduceIte]
    exact hstep t ht1 (by omega)

/-- Extend a finite run segment by one transition step. -/
theorem hasRunSeg_step {Q Symbol : Type*} {A : NA.Buchi Q Symbol}
    {xs : ωSequence Symbol} {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂)
    (h : HasRunSeg A xs t₁ t₂ q₁ q₂) (htr : A.Tr q₂ (xs t₂) q₃) :
    HasRunSeg A xs t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨r, hr1, hr2, hstep⟩ := h
  obtain ⟨h1, h2, h3, _⟩ := runSeg_extend hle hr1 hr2 hstep htr
  exact ⟨_, h1, h2, h3⟩

/-- Extend an accepting run segment by one transition step. -/
theorem hasAccSeg_step {Q Symbol : Type*} {A : NA.Buchi Q Symbol}
    {xs : ωSequence Symbol} {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q}
    (h : HasAccSeg A xs t₁ t₂ q₁ q₂) (htr : A.Tr q₂ (xs t₂) q₃) :
    HasAccSeg A xs t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨r, hr1, hr2, hstep, s, hs1, hs2, hsacc⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := runSeg_extend (by omega) hr1 hr2 hstep htr
  exact ⟨_, h1, h2, h3, s, hs1, by omega, by
    change (fun t => if t = t₂ + 1 then q₃ else r t) s ∈ A.accept
    rw [h4 s hs2]
    exact hsacc⟩

/-- Turn a finite run segment followed by an accepting transition into an accepting segment. -/
theorem hasAccSeg_of_run_step {Q Symbol : Type*} {A : NA.Buchi Q Symbol}
    {xs : ωSequence Symbol} {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂)
    (h : HasRunSeg A xs t₁ t₂ q₁ q₂) (htr : A.Tr q₂ (xs t₂) q₃) (hacc : q₃ ∈ A.accept) :
    HasAccSeg A xs t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨r, hr1, hr2, hstep⟩ := hasRunSeg_step hle h htr
  exact ⟨r, hr1, hr2, hstep, t₂ + 1, by omega, le_rfl, hr2.symm ▸ hacc⟩

/-- Stitch an initial run segment `[0, m 0]` and an infinite chain of accepting run segments
`[m j, m (j + 1)]` into an accepting Büchi run of `A` on `xs`. -/
theorem run_of_inf_accSegs {Q Symbol : Type*} {A : NA.Buchi Q Symbol}
    {xs : ωSequence Symbol} {m : ℕ → ℕ} {q : ℕ → Q}
    {q₀ : Q} (hq₀ : q₀ ∈ A.start)
    (hinit : HasRunSeg A xs 0 (m 0) q₀ (q 0))
    (hsegs : ∀ j, HasAccSeg A xs (m j) (m (j + 1)) (q j) (q (j + 1))) :
    xs ∈ language A := by
  classical
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun j => by
    obtain ⟨_, _, _, _, s, hs1, hs2, _⟩ := hsegs j
    omega
  obtain ⟨r₀, hr₀0, hr₀m, hstep₀⟩ := hinit
  choose rseg hr_l hr_r hr_step sacc hs1 hs2 hsacc using hsegs
  let ss : ωSequence Q := ⟨fun t => if t < m 0 then r₀ t else rseg (Nat.segment m t) t⟩
  have hss_m : ∀ j, ss (m j) = q j := fun j => by
    simp only [ss, ωSequence.get_fun, not_lt.mpr (hm.monotone (Nat.zero_le j)), ↓reduceIte,
      Nat.segment_idem hm, hr_l]
  refine ⟨ss, ⟨?_, fun t => ?_⟩, frequently_atTop.mpr fun N => ?_⟩
  · by_cases h0 : 0 < m 0
    · simpa only [ss, ωSequence.get_fun, h0, ↓reduceIte, hr₀0] using hq₀
    · have hm0 : m 0 = 0 := by omega
      have hss0 : ss 0 = q₀ := by rw [← hm0, hss_m 0, ← hr₀m, hm0, hr₀0]
      rwa [hss0]
  · by_cases ht : t < m 0
    · by_cases ht1 : t + 1 < m 0
      · simp only [ss, ωSequence.get_fun, ht, ht1, ↓reduceIte]
        exact hstep₀ t (Nat.zero_le t) ht
      · have hs1 : ss (t + 1) = r₀ (t + 1) := by
          rw [show t + 1 = m 0 by omega, hss_m 0, ← hr₀m]
        simp only [ss, ωSequence.get_fun, ht, ↓reduceIte] at hs1 ⊢
        rw [hs1]
        exact hstep₀ t (Nat.zero_le t) ht
    · have hge : m 0 ≤ t := not_lt.mp ht
      have hb1 := Nat.segment_lower_bound' hm hge
      have hb2 := Nat.segment_upper_bound' hm hge
      set j := Nat.segment m t
      have hge1 : ¬ t + 1 < m 0 := by omega
      by_cases ht1 : t + 1 < m (j + 1)
      · simp only [ss, ωSequence.get_fun, ht, hge1, ↓reduceIte,
          Nat.segment_range_val hm (by omega) ht1]
        exact hr_step j t hb1 hb2
      · have heq : t + 1 = m (j + 1) := by omega
        rw [heq, hss_m (j + 1)]
        simp only [ss, ωSequence.get_fun, ht, ↓reduceIte, ← hr_r j, ← heq]
        exact hr_step j t hb1 hb2
  · refine ⟨sacc N, le_trans (hm.id_le N) (le_of_lt (hs1 N)), ?_⟩
    by_cases hlt : sacc N < m (N + 1)
    · have hge : ¬ sacc N < m 0 :=
        not_lt.mpr (le_trans (hm.monotone (Nat.zero_le N)) (le_of_lt (hs1 N)))
      simp only [ss, ωSequence.get_fun, hge, ↓reduceIte,
        Nat.segment_range_val hm (le_of_lt (hs1 N)) hlt]
      exact hsacc N
    · have heq : sacc N = m (N + 1) := le_antisymm (hs2 N) (not_lt.mp hlt)
      rw [heq, hss_m (N + 1), ← hr_r N, ← heq]
      exact hsacc N

end Cslib.Automata.Omega
