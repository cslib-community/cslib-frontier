/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/OmegaRegularLanguage.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.DA.CoBuchi
public import CslibFrontier.Computability.Automata.NA.Map
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel
public import CslibFrontier.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage

/-!
# Regular ω-languages: closure, deterministic hierarchy, quotients, and effective decisions

Extends `Cslib.ωLanguage.IsRegular` and `Cslib.Automata.NA.Buchi` to map and close core gaps of
Chapter 6 ("ω-Languages") of *Handbook of Formal Languages*, Vol. 3 [Staiger1997], alongside
[Buchi1962], [Landweber1969], [MiyanoHayashi1984], and [Thomas1990]:

1. **Effective Boolean closure and decidability for finite `NA.Buchi`:** computable `NA.Buchi.union`
   and `NA.Buchi.interBuchi` (via `NA.GenBuchi.toBuchi`), together with computable
   `NA.Buchi.kvComplement` and `NA.Buchi.decideNonempty`, give computable universality
   (`decideUniv`), inclusion (`decideSubset`), and equivalence (`decideEq`) decision procedures over
   finite alphabets `[Fintype Symbol]`, while union, intersection, complementation, and co-Büchi
   determinization require no alphabet finiteness or nonemptiness assumptions.
2. **Alphabet-general closure of `ωLanguage.IsRegular`:** letter-map preimage
   (`IsRegular.preimage`), left quotient (`IsRegular.leftQuot`), finite prefix language
   (`IsRegular.prefixes`), topological closure (`IsRegular.closure`), and topological interior
   (`IsRegular.interior`), complementing `IsRegular.map` from `NA.OmegaHierarchy`, all
   universe-polymorphic over arbitrary alphabets `Symbol : Type*` (including empty and infinite
   types).
3. **ω-Power characterizations and lasso extensionality:** connects `ωSequence.cycle` to CSLib's
   `omegaPow` (`omegaPow_singleton_eq_cycle`), refines `IsRegular.eq_fin_iSup_hmul_omegaPow` to
   Büchi's idempotent normal form `U_i * V_i ≤ U_i`, `V_i * V_i ≤ V_i`
   (`IsRegular.eq_fin_iSup_hmul_omegaPow_idem`), gives an `[Inhabited Symbol]`-free factorization
   characterization valid over empty alphabets (`IsRegular.iff_fin_iSup_factorization`), and lifts
   bounded-lasso emptiness and lasso extensionality to `ωLanguage.IsRegular`.
4. **Landweber / Miyano–Hayashi deterministic hierarchy:** unrestricted `DA.Buchi` coincides with
   `G_δ` sets (`isGδ_iff_exists_da_buchi`); finite `DA.Buchi` coincides with ω-limits of regular
   languages (`exists_da_buchi_iff_exists_regular_omegaLim`); finite `NA.CoBuchi` coincides with
   finite `DA.CoBuchi` (`exists_na_coBuchi_iff_exists_da_coBuchi`) and complements of finite
   `DA.Buchi` (`exists_na_coBuchi_iff_compl_da_buchi`); open and closed ω-regular languages lie in
   both finite `DA.Buchi` and finite `DA.CoBuchi`; and an explicit ω-regular language separates
   `NA.Buchi` from `DA.Buchi ∪ NA.CoBuchi` (`exists_isRegular_not_da_buchi_not_na_coBuchi`).
5. **Left quotients (Myhill–Nerode failure for ω-languages):** every ω-regular language has
   finitely many left quotients (`IsRegular.finite_range_leftQuot`), whereas an explicit
   shift-invariant ω-language over `Bool` (arbitrarily long blocks of `true`) has a single left
   quotient yet is not ω-regular (`exists_finite_range_leftQuot_not_isRegular`).

## Main definitions

* `Cslib.Automata.NA.Buchi.union`, `Cslib.Automata.NA.Buchi.interBuchi`: computable union and
  intersection of nondeterministic Büchi automata.
* `Cslib.Automata.NA.Buchi.decideUniv`, `Cslib.Automata.NA.Buchi.decideSubset`,
  `Cslib.Automata.NA.Buchi.decideEq`: computable universality, inclusion, and equivalence decision
  procedures for finite NBAs over finite alphabets.

## Main results

* `Cslib.Automata.NA.Buchi.decideUniv_eq_true_iff`,
  `Cslib.Automata.NA.Buchi.decideSubset_eq_true_iff`,
  `Cslib.Automata.NA.Buchi.decideEq_eq_true_iff`: exact soundness and completeness of the NBA
  decision procedures [Buchi1962, Staiger1997].
* `Cslib.ωLanguage.IsRegular.preimage`, `Cslib.ωLanguage.IsRegular.leftQuot`,
  `Cslib.ωLanguage.IsRegular.prefixes`, `Cslib.ωLanguage.IsRegular.closure`,
  `Cslib.ωLanguage.IsRegular.interior`: closure of ω-regular languages over arbitrary alphabets
  [Staiger1997].
* `Cslib.ωLanguage.IsRegular.iff_fin_iSup_factorization`,
  `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow_idem`: inhabited-free and idempotent
  ω-power characterizations [Buchi1962, Staiger1997].
* `Cslib.ωLanguage.isGδ_iff_exists_da_buchi`,
  `Cslib.ωLanguage.exists_da_buchi_iff_exists_regular_omegaLim`,
  `Cslib.ωLanguage.exists_na_coBuchi_iff_exists_da_coBuchi`,
  `Cslib.ωLanguage.exists_isRegular_not_da_buchi_not_na_coBuchi`: topological and deterministic
  Büchi/co-Büchi hierarchy [Landweber1969, MiyanoHayashi1984, Staiger1997].
* `Cslib.ωLanguage.IsRegular.finite_range_leftQuot`,
  `Cslib.ωLanguage.exists_finite_range_leftQuot_not_isRegular`: finiteness of left quotients is
  necessary but not sufficient for ω-regularity [Staiger1997].

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [L. H. Landweber, *Decision Problems for ω-Automata*][Landweber1969]
* [S. Miyano and T. Hayashi, *Alternating Finite Automata on ω-Words*][MiyanoHayashi1984]
* [L. Staiger, *ω-Languages*][Staiger1997]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

/-! ### Part 1: Computable Boolean operations and decision procedures for `NA.Buchi` -/

namespace Cslib.Automata.NA.Buchi

open ωSequence ωLanguage ωAcceptor

section EffectiveClosure

variable {Q₁ Q₂ Symbol : Type*}

/-- Computable disjoint-union NBA accepting `language A ⊔ language B` over any alphabet. -/
@[expose] def union (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    NA.Buchi (Q₁ ⊕ Q₂) Symbol where
  Tr s a t := match s, t with
    | .inl s₁, .inl t₁ => A.Tr s₁ a t₁
    | .inr s₂, .inr t₂ => B.Tr s₂ a t₂
    | _, _ => False
  start := {s | match s with | .inl s₁ => s₁ ∈ A.start | .inr s₂ => s₂ ∈ B.start}
  accept := {s | match s with | .inl s₁ => s₁ ∈ A.accept | .inr s₂ => s₂ ∈ B.accept}

instance instDecidableMemStartUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.union B).start) := fun s =>
  match s with
  | .inl s₁ => decidable_of_iff (s₁ ∈ A.start) (by simp only [union, Set.mem_ofPred_eq])
  | .inr s₂ => decidable_of_iff (s₂ ∈ B.start) (by simp only [union, Set.mem_ofPred_eq])

instance instDecidableMemAcceptUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] :
    DecidablePred (· ∈ (A.union B).accept) := fun s =>
  match s with
  | .inl s₁ => decidable_of_iff (s₁ ∈ A.accept) (by simp only [union, Set.mem_ofPred_eq])
  | .inr s₂ => decidable_of_iff (s₂ ∈ B.accept) (by simp only [union, Set.mem_ofPred_eq])

instance instDecidableTrUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] [∀ s a t, Decidable (B.Tr s a t)]
    (s : Q₁ ⊕ Q₂) (a : Symbol) (t : Q₁ ⊕ Q₂) : Decidable ((A.union B).Tr s a t) :=
  match s, t with
  | .inl s₁, .inl t₁ => inferInstanceAs (Decidable (A.Tr s₁ a t₁))
  | .inr s₂, .inr t₂ => inferInstanceAs (Decidable (B.Tr s₂ a t₂))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

/-- `A.union B` accepts `language A ⊔ language B`. -/
@[simp]
theorem union_language_eq (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    language (A.union B) = language A ⊔ language B := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    have hstay : ∀ k, (ss k).isLeft = (ss 0).isLeft := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hs := htr k
        cases hk : ss k <;> cases hk1 : ss (k + 1)
        · simp only [hk, Sum.isLeft_inl] at ih ⊢; exact ih
        · rw [hk, hk1] at hs; exact False.elim hs
        · rw [hk, hk1] at hs; exact False.elim hs
        · simp only [hk, Sum.isLeft_inr] at ih ⊢; exact ih
    cases hs0 : ss 0 with
    | inl q₀ =>
      have hinl (k : ℕ) : ∃ q, ss k = .inl q := by
        cases hk : ss k with
        | inl q => exact ⟨q, rfl⟩
        | inr _ =>
          have h := hstay k
          simp only [hk, hs0, Sum.isLeft_inl, Sum.isLeft_inr] at h
          exact Bool.noConfusion h
      choose r hr using hinl
      refine Or.inl ⟨⟨r⟩, ⟨?_, fun k => ?_⟩, hinf.mono fun k hk => ?_⟩
      · have h := h0; rw [hr 0] at h; exact h
      · have hs := htr k; rwa [hr k, hr (k + 1)] at hs
      · rwa [hr k] at hk
    | inr q₀ =>
      have hinr (k : ℕ) : ∃ q, ss k = .inr q := by
        cases hk : ss k with
        | inl _ =>
          have h := hstay k
          simp only [hk, hs0, Sum.isLeft_inl, Sum.isLeft_inr] at h
          exact Bool.noConfusion h
        | inr q => exact ⟨q, rfl⟩
      choose r hr using hinr
      refine Or.inr ⟨⟨r⟩, ⟨?_, fun k => ?_⟩, hinf.mono fun k hk => ?_⟩
      · have h := h0; rw [hr 0] at h; exact h
      · have hs := htr k; rwa [hr k, hr (k + 1)] at hs
      · rwa [hr k] at hk
  · rintro (⟨r, ⟨h0, htr⟩, hinf⟩ | ⟨r, ⟨h0, htr⟩, hinf⟩)
    · exact ⟨r.map Sum.inl, ⟨h0, htr⟩, hinf⟩
    · exact ⟨r.map Sum.inr, ⟨h0, htr⟩, hinf⟩

/-- Product 2-condition generalized Büchi automaton of `A` and `B`. -/
@[expose] def interGenBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    NA.GenBuchi (Q₁ × Q₂) (Fin 2) Symbol where
  Tr s a t := A.Tr s.1 a t.1 ∧ B.Tr s.2 a t.2
  start := {s | s.1 ∈ A.start ∧ s.2 ∈ B.start}
  accept
    | ⟨0, _⟩ => {s | s.1 ∈ A.accept}
    | ⟨1, _⟩ => {s | s.2 ∈ B.accept}

instance instDecidableMemStartInterGenBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.interGenBuchi B).start) := fun s =>
  decidable_of_iff (s.1 ∈ A.start ∧ s.2 ∈ B.start)
    (by simp only [interGenBuchi, Set.mem_ofPred_eq])

instance instDecidableTrInterGenBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] [∀ s a t, Decidable (B.Tr s a t)]
    (s : Q₁ × Q₂) (a : Symbol) (t : Q₁ × Q₂) : Decidable ((A.interGenBuchi B).Tr s a t) :=
  inferInstanceAs (Decidable (A.Tr s.1 a t.1 ∧ B.Tr s.2 a t.2))

instance instDecidableMemAcceptInterGenBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] (i : Fin 2) :
    DecidablePred (· ∈ (A.interGenBuchi B).accept i) :=
  match i with
  | ⟨0, _⟩ => fun s => decidable_of_iff (s.1 ∈ A.accept)
      (by simp only [interGenBuchi, Set.mem_ofPred_eq])
  | ⟨1, _⟩ => fun s => decidable_of_iff (s.2 ∈ B.accept)
      (by simp only [interGenBuchi, Set.mem_ofPred_eq])

/-- Computable intersection NBA of `A` and `B`, compiled via `GenBuchi.toBuchi` on
`(Q₁ × Q₂) × Fin 3`, over any alphabet. -/
@[expose] def interBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    NA.Buchi ((Q₁ × Q₂) × Fin 3) Symbol :=
  (A.interGenBuchi B).toBuchi

instance instDecidableMemStartInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.interBuchi B).start) :=
  inferInstanceAs (DecidablePred (· ∈ (A.interGenBuchi B).toBuchi.start))

instance instDecidableMemAcceptInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    DecidablePred (· ∈ (A.interBuchi B).accept) :=
  inferInstanceAs (DecidablePred (· ∈ (A.interGenBuchi B).toBuchi.accept))

instance instDecidableTrInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] [∀ s a t, Decidable (B.Tr s a t)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)]
    (s : (Q₁ × Q₂) × Fin 3) (a : Symbol) (t : (Q₁ × Q₂) × Fin 3) :
    Decidable ((A.interBuchi B).Tr s a t) :=
  inferInstanceAs (Decidable ((A.interGenBuchi B).toBuchi.Tr s a t))

/-- `A.interBuchi B` accepts `language A ⊓ language B`. -/
@[simp]
theorem interBuchi_language_eq (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    language (A.interBuchi B) = language A ⊓ language B := by
  rw [interBuchi, GenBuchi.toBuchi_language_eq]
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_inf]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    exact ⟨⟨ss.map Prod.fst, ⟨h0.1, fun k => (htr k).1⟩, hinf ⟨0, by decide⟩⟩,
      ⟨ss.map Prod.snd, ⟨h0.2, fun k => (htr k).2⟩, hinf ⟨1, by decide⟩⟩⟩
  · rintro ⟨⟨s₁, ⟨h0₁, htr₁⟩, hinf₁⟩, ⟨s₂, ⟨h0₂, htr₂⟩, hinf₂⟩⟩
    refine ⟨⟨fun k => (s₁ k, s₂ k)⟩, ⟨⟨h0₁, h0₂⟩, fun k => ⟨htr₁ k, htr₂ k⟩⟩, fun i => ?_⟩
    fin_cases i
    · exact hinf₁
    · exact hinf₂

end EffectiveClosure

section Decidability

variable {Q₁ Q₂ Symbol : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Symbol]

/-- Computable universality decision procedure for a finite NBA over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideUniv (A : NA.Buchi Q₁ Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] : Bool :=
  !A.kvComplement.decideNonempty

/-- Exact soundness and completeness of `NA.Buchi.decideUniv` [Buchi1962, Staiger1997]. -/
theorem decideUniv_eq_true_iff (A : NA.Buchi Q₁ Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] :
    A.decideUniv = true ↔ language A = ⊤ := by
  rw [decideUniv, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNonempty_eq_true_iff,
    kvComplement_language_eq]
  constructor
  · intro h
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_top, iff_true]
    by_contra hw
    exact h ⟨w, hw⟩
  · rintro h ⟨w, hw⟩
    exact hw (h ▸ ωLanguage.mem_top w)

/-- Computable language-inclusion decision procedure for finite NBAs over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideSubset [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    Bool :=
  !(A.interBuchi B.kvComplement).decideNonempty

/-- Exact soundness and completeness of `NA.Buchi.decideSubset` [Buchi1962, Staiger1997]. -/
theorem decideSubset_eq_true_iff [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    A.decideSubset B = true ↔ language A ≤ language B := by
  rw [decideSubset, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNonempty_eq_true_iff,
    interBuchi_language_eq, kvComplement_language_eq]
  constructor
  · intro h w hwA
    by_contra hwB
    exact h ⟨w, hwA, hwB⟩
  · rintro h ⟨w, hwA, hwB⟩
    exact hwB (h hwA)

/-- Computable language-equivalence decision procedure for finite NBAs over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideEq [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    Bool :=
  A.decideSubset B && B.decideSubset A

/-- Exact soundness and completeness of `NA.Buchi.decideEq` [Buchi1962, Staiger1997]. -/
theorem decideEq_eq_true_iff [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    A.decideEq B = true ↔ language A = language B := by
  rw [decideEq, Bool.and_eq_true, decideSubset_eq_true_iff, decideSubset_eq_true_iff,
    le_antisymm_iff]

end Decidability

end Cslib.Automata.NA.Buchi

/-! ### Part 2: Alphabet-general closure, ω-power normal forms, and lasso extensionality -/

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor
open scoped Computability

variable {Symbol Symbol' : Type*}

/-- Closure of ω-regular languages under letter-map preimages over arbitrary alphabets
[Staiger1997]. -/
theorem IsRegular.preimage (f : Symbol' → Symbol) {p : ωLanguage Symbol} (h : p.IsRegular) :
    (p.preimage f).IsRegular := by
  obtain ⟨State, hfin, nba, rfl⟩ := h
  exact ⟨State, hfin, nba.preimage f, nba.preimage_language_eq f⟩

private theorem omegaExecution_split {State : Type*} {lts : LTS State Symbol}
    {r : ωSequence State} {u : List Symbol} {s : ωSequence Symbol}
    (hrexec : lts.OmegaExecution r (u ++ω s)) :
    lts.MTr (r 0) u (r u.length) ∧ lts.OmegaExecution (r.drop u.length) s := by
  refine ⟨?_, fun k => ?_⟩
  · have h := LTS.OmegaExecution.extract_mTr hrexec (Nat.zero_le u.length)
    rwa [extract_eq_take, take_append_of_le_length u.length u s le_rfl, List.take_length] at h
  · have hs := hrexec (u.length + k)
    rw [get_append_right] at hs
    simpa only [get_drop, Nat.add_assoc] using hs

private def shiftStart {State : Type*} (A : NA.Buchi State Symbol) (u : List Symbol) :
    NA.Buchi State Symbol where
  Tr := A.Tr
  start := {q | ∃ q₀ ∈ A.start, A.MTr q₀ u q}
  accept := A.accept

private theorem shiftStart_language_eq {State : Type*} (A : NA.Buchi State Symbol)
    (u : List Symbol) : language (shiftStart A u) = (language A).leftQuot u := by
  apply mem_ext
  intro s
  rw [mem_leftQuot]
  constructor
  · rintro ⟨ss, ⟨⟨q₀, hq₀, hmtr⟩, hexec⟩, hinf⟩
    obtain ⟨r, hrstep, hr0, _, hrend⟩ := LTS.OmegaExecution.append hmtr hexec rfl
    refine ⟨r, ⟨hr0 ▸ hq₀, hrstep⟩, (drop_frequently_iff_frequently u.length).mp ?_⟩
    rwa [hrend]
  · rintro ⟨r, ⟨hr0, hrexec⟩, hinf⟩
    obtain ⟨hmtr, hdrop⟩ := omegaExecution_split hrexec
    refine ⟨r.drop u.length, ⟨⟨r 0, hr0, by simpa only [get_drop, Nat.add_zero] using hmtr⟩,
      hdrop⟩, (drop_frequently_iff_frequently u.length).mpr hinf⟩

/-- Closure of ω-regular languages under left quotients by finite words [Staiger1997]. -/
theorem IsRegular.leftQuot (u : List Symbol) {p : ωLanguage Symbol} (h : p.IsRegular) :
    (p.leftQuot u).IsRegular := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  exact ⟨State, hfin, shiftStart A u, shiftStart_language_eq A u⟩

/-- The finite-word prefix language `p.prefixes` of an ω-regular language is regular, over any
alphabet [Staiger1997]. -/
theorem IsRegular.prefixes {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.prefixes.IsRegular := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  rw [Language.IsRegular.iff_nfa]
  let live : Set State :=
    {q | (language ({A with start := {q}} : NA.Buchi State Symbol)).toSet.Nonempty}
  refine ⟨State, hfin, ⟨A.toNA, live⟩, ?_⟩
  ext u
  rw [mem_prefixes]
  change (∃ s ∈ A.start, ∃ t ∈ live, A.MTr s u t) ↔ ∃ s, u ++ω s ∈ language A
  constructor
  · rintro ⟨q₀, hq₀, q, ⟨s, ss, ⟨hss0, hssexec⟩, hssinf⟩, hmtr⟩
    obtain rfl : ss 0 = q := hss0
    obtain ⟨r, hrstep, hr0, _, hrend⟩ := LTS.OmegaExecution.append hmtr hssexec rfl
    exact ⟨s, r, ⟨hr0 ▸ hq₀, hrstep⟩,
      (drop_frequently_iff_frequently u.length).mp (hrend.symm ▸ hssinf)⟩
  · rintro ⟨s, r, ⟨hr0, hrexec⟩, hinf⟩
    obtain ⟨hmtr, hdrop⟩ := omegaExecution_split hrexec
    exact ⟨r 0, hr0, r u.length, ⟨s, r.drop u.length,
      ⟨by simp only [get_drop, Nat.add_zero]; rfl, hdrop⟩,
      (drop_frequently_iff_frequently u.length).mpr hinf⟩, hmtr⟩

/-- Closure of ω-regular languages under topological closure in the Cantor topology
[Staiger1997]. -/
theorem IsRegular.closure {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.closure.IsRegular := by
  rw [closure_eq_prefixes_omegaLim]
  exact IsRegular.regular_omegaLim h.prefixes

/-- Closure of ω-regular languages under topological interior in the Cantor topology
[Staiger1997]. -/
theorem IsRegular.interior {p : ωLanguage Symbol} (h : p.IsRegular) :
    (⟨_root_.interior p.toSet⟩ : ωLanguage Symbol).IsRegular := by
  have heq : (⟨_root_.interior p.toSet⟩ : ωLanguage Symbol) = (pᶜ.closure)ᶜ := by
    ext : 1
    change _root_.interior p.toSet = (_root_.closure p.toSetᶜ)ᶜ
    rw [closure_compl, compl_compl]
  rw [heq]
  exact h.compl_kv.closure.compl_kv

/-- The ω-power of a singleton nonempty word `{v}` is the singleton `{ωSequence.cycle v hv}`. -/
theorem omegaPow_singleton_eq_cycle [Inhabited Symbol] {v : List Symbol} (hv : v ≠ []) :
    ({v} : Language Symbol)^ω = ⟨{ωSequence.cycle v hv}⟩ := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  apply mem_ext
  intro s
  rw [omegaPow_seq_prop]
  simp only [mem_def, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, hf0, hmem⟩
    have hfk : ∀ k, f k = k * v.length := fun k => by
      induction k with
      | zero => simp only [hf0, Nat.zero_mul]
      | succ k ih =>
        have heq : s.extract (f k) (f (k + 1)) = v := hmem k
        have hlen := congrArg List.length heq
        simp only [length_extract] at hlen
        have hlt := hf (Nat.lt_succ_self k)
        rw [ih] at hlen hlt
        rw [Nat.add_mul, Nat.one_mul]
        omega
    ext i
    rw [ωSequence.get_cycle]
    let q := i / v.length
    let r := i % v.length
    have hdiv : q * v.length + r = i := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i v.length
    have hr : r < v.length := Nat.mod_lt i hvpos
    have hget := congrArg (fun l => l[r]?) (hmem q)
    have hltq : r < f (q + 1) - f q := by
      rw [hfk q, hfk (q + 1), Nat.add_mul, Nat.one_mul]
      omega
    rw [List.getElem?_eq_getElem (by simp only [length_extract]; exact hltq),
      List.getElem?_eq_getElem hr, get_extract hltq, hfk q, hdiv] at hget
    exact Option.some.inj hget
  · rintro rfl
    refine ⟨fun k => k * v.length, fun a b hab => Nat.mul_lt_mul_of_pos_right hab hvpos,
      Nat.zero_mul _, fun k => ?_⟩
    apply List.ext_getElem
    · simp only [length_extract, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    · intro i hi1 hi2
      rw [get_extract (by simp only [length_extract] at hi1; exact hi1), ωSequence.get_cycle]
      have hmod : (k * v.length + i) % v.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
      simp only [hmod]

/-- **Idempotent ω-power normal form:** an ω-language over an inhabited alphabet is ω-regular iff
it is a finite union `⨆ i, l i * (m i)^ω` of regular languages satisfying `l i * m i ≤ l i` and
`m i * m i ≤ m i` [Buchi1962, Staiger1997]. -/
theorem IsRegular.eq_fin_iSup_hmul_omegaPow_idem [Inhabited Symbol] (p : ωLanguage Symbol) :
    p.IsRegular ↔ ∃ n : ℕ, ∃ l m : Fin n → Language Symbol,
      (∀ i, (l i).IsRegular ∧ (m i).IsRegular ∧ l i * m i ≤ l i ∧ m i * m i ≤ m i) ∧
      p = ⨆ i, (l i) * (m i)^ω := by
  constructor
  · rintro ⟨State, _, na, rfl⟩
    rw [NA.Buchi.language_eq_fin_iSup_hmul_omegaPow na]
    have eq := ((Finite.equivFin ↑na.start).prodCongr (Finite.equivFin ↑na.accept) |>.trans
      finProdFinEquiv).symm
    refine ⟨Nat.card ↑na.start * Nat.card ↑na.accept,
      fun i => na.pairLang (eq i).1 (eq i).2, fun i => na.pairLang (eq i).2 (eq i).2,
      fun i => ⟨LTS.pairLang_regular, LTS.pairLang_regular, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact LTS.pairLang_append hu hv
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact LTS.pairLang_append hu hv
    · apply mem_ext
      intro xs
      simp only [mem_iSup]
      refine ⟨?_, fun ⟨i, hi⟩ =>
        ⟨(eq i).1.val, (eq i).1.property, (eq i).2.val, (eq i).2.property, hi⟩⟩
      rintro ⟨s, hs, t, ht, hmem⟩
      refine ⟨eq.symm (⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
      simpa only [Equiv.apply_symm_apply] using hmem
  · rintro ⟨n, l, m, hreg, rfl⟩
    exact (IsRegular.eq_fin_iSup_hmul_omegaPow _).mpr
      ⟨n, l, m, fun i => ⟨(hreg i).1, (hreg i).2.1⟩, rfl⟩

/-- **Alphabet-unrestricted ω-power characterization:** removes `[Inhabited Symbol]` from CSLib's
`IsRegular.eq_fin_iSup_hmul_omegaPow` using the `StrictMono` factorization predicate, valid over
empty alphabets as well as arbitrary inhabited types [Buchi1962, Staiger1997]. -/
theorem IsRegular.iff_fin_iSup_factorization (p : ωLanguage Symbol) :
    p.IsRegular ↔ ∃ n : ℕ, ∃ l m : Fin n → Language Symbol,
      (∀ i, (l i).IsRegular ∧ (m i).IsRegular) ∧
      ∀ s : ωSequence Symbol, s ∈ p ↔
        ∃ (i : Fin n) (k : ℕ), s.take k ∈ l i ∧
          ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
            ∀ j, (s.drop k).extract (f j) (f (j + 1)) ∈ m i := by
  rcases isEmpty_or_nonempty Symbol with hE | hN
  · rw [eq_bot_ofIsEmpty p]
    refine ⟨fun _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0,
        fun s => (IsEmpty.false s).elim⟩,
      fun _ => IsRegular.bot⟩
  · have : Inhabited Symbol := Classical.inhabited_of_nonempty hN
    rw [IsRegular.eq_fin_iSup_hmul_omegaPow]
    refine exists_congr fun n => exists_congr fun l => exists_congr fun m =>
      and_congr Iff.rfl ?_
    constructor
    · rintro rfl s
      rw [mem_iSup]
      refine exists_congr fun i => ?_
      simp only [hmul_seq_prop, omegaPow_seq_prop, mem_def, Set.mem_ofPred_eq]
    · intro h
      apply mem_ext
      intro s
      rw [h s, mem_iSup]
      refine exists_congr fun i => ?_
      simp only [hmul_seq_prop, omegaPow_seq_prop, mem_def, Set.mem_ofPred_eq]

/-- Every nonempty ω-regular language contains an ultimately periodic lasso word `u ++ω v^ω`,
over any alphabet (without `[Inhabited Symbol]`) [Buchi1962, Staiger1997]. -/
theorem IsRegular.nonempty_iff_exists_lasso {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.toSet.Nonempty ↔
      ∃ (u v : List Symbol) (hv : v ≠ []), u ++ω ωSequence.cycle v hv ∈ p := by
  obtain ⟨State, _, A, rfl⟩ := h
  have : Fintype State := Fintype.ofFinite State
  constructor
  · intro hne
    obtain ⟨u, v, hv, _, _, hmem⟩ := (NA.Buchi.nonempty_iff_bounded_lasso A).mp hne
    exact ⟨u, v, hv, hmem⟩
  · rintro ⟨u, v, hv, hmem⟩
    exact ⟨u ++ω ωSequence.cycle v hv, hmem⟩

/-- **Büchi–McNaughton lasso extensionality:** two ω-regular languages coincide iff they contain
the same ultimately periodic words `u ++ω v^ω` [Buchi1962, Staiger1997]. -/
theorem IsRegular.eq_iff_lasso {p q : ωLanguage Symbol} (hp : p.IsRegular) (hq : q.IsRegular) :
    p = q ↔ ∀ (u v : List Symbol) (hv : v ≠ []),
      u ++ω ωSequence.cycle v hv ∈ p ↔ u ++ω ωSequence.cycle v hv ∈ q := by
  obtain ⟨Q₁, _, A₁, rfl⟩ := hp
  obtain ⟨Q₂, _, A₂, rfl⟩ := hq
  exact NA.Buchi.language_eq_iff_lasso A₁ A₂

/-! ### Part 3: Landweber and Miyano–Hayashi deterministic hierarchy -/

/-- **Unrestricted `DA.Buchi` = `G_δ`:** an ω-language is a `G_δ` set in the Cantor topology iff
it is accepted by some (not necessarily finite-state) deterministic Büchi automaton
[Landweber1969, Staiger1997]. -/
theorem isGδ_iff_exists_da_buchi.{u} {Symbol : Type u} (p : ωLanguage Symbol) :
    IsGδ p.toSet ↔ ∃ (State : Type u) (da : DA.Buchi State Symbol), language da = p := by
  rw [isGδ_iff_exists_omegaLim]
  constructor
  · rintro ⟨l, rfl⟩
    let da : DA.Buchi (List Symbol) Symbol :=
      { tr := fun u a => u ++ [a], start := [], accept := l }
    have hrun : ∀ (xs : ωSequence Symbol) (k : ℕ), da.run xs k = xs.extract 0 k := by
      intro xs k
      induction k with
      | zero => rfl
      | succ k ih => rw [DA.run_succ, ih, extract_succ_right (Nat.zero_le k)]
    refine ⟨List Symbol, da, mem_ext fun xs => ?_⟩
    change (∃ᶠ k in atTop, da.run xs k ∈ l) ↔ ∃ᶠ k in atTop, xs.extract 0 k ∈ l
    simp only [hrun]
  · rintro ⟨State, ⟨da, acc⟩, rfl⟩
    exact ⟨Acceptor.language (DA.FinAcc.mk da acc), DA.buchi_eq_finAcc_omegaLim⟩

/-- **Finite `DA.Buchi` = ω-limits of regular languages** [Landweber1969, Staiger1997]. -/
theorem exists_da_buchi_iff_exists_regular_omegaLim (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p) ↔
      ∃ l : Language Symbol, l.IsRegular ∧ p = l↗ω := by
  constructor
  · rintro ⟨State, hfin, ⟨da, acc⟩, rfl⟩
    exact ⟨Acceptor.language (DA.FinAcc.mk da acc),
      Language.IsRegular.iff_dfa.mpr ⟨State, hfin, DA.FinAcc.mk da acc, rfl⟩,
      DA.buchi_eq_finAcc_omegaLim⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨State, hfin, ⟨da, acc⟩, rfl⟩ := Language.IsRegular.iff_dfa.mp hl
    exact ⟨State, hfin, DA.Buchi.mk da acc, DA.buchi_eq_finAcc_omegaLim⟩

/-- **Miyano–Hayashi determinization:** finite nondeterministic co-Büchi automata accept the exact
same ω-languages as finite deterministic co-Büchi automata, over any alphabet
[MiyanoHayashi1984, Staiger1997]. -/
theorem exists_na_coBuchi_iff_exists_da_coBuchi (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Symbol), language na = p) ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.CoBuchi State Symbol), language da = p := by
  constructor
  · rintro ⟨State, _, na, rfl⟩
    classical
    have : Fintype State := Fintype.ofFinite State
    exact ⟨Finset State × Finset State, inferInstance, na.toDACoBuchi,
      NA.CoBuchi.toDACoBuchi_language_eq na⟩
  · rintro ⟨State, hfin, da, rfl⟩
    exact ⟨State, hfin, da.toNACoBuchi, DA.CoBuchi.toNACoBuchi_language_eq da⟩

/-- Finite nondeterministic co-Büchi languages are precisely the complements of finite
deterministic Büchi languages [Landweber1969, MiyanoHayashi1984, Staiger1997]. -/
theorem exists_na_coBuchi_iff_compl_da_buchi (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Symbol), language na = p) ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = pᶜ := by
  rw [exists_na_coBuchi_iff_exists_da_coBuchi]
  constructor
  · rintro ⟨State, hfin, da, rfl⟩
    exact ⟨State, hfin, da.compl, DA.CoBuchi.compl_language_eq da⟩
  · rintro ⟨State, hfin, da, hda⟩
    refine ⟨State, hfin, da.compl, ?_⟩
    rw [DA.Buchi.compl_language_eq, hda, compl_compl]

/-- An ω-regular language is open in the Cantor topology iff it equals `l * ⊤` for a regular
finite-word language `l` [Staiger1997]. -/
theorem IsRegular.isOpen_iff_exists_regular_hmul_top {p : ωLanguage Symbol} (hp : p.IsRegular) :
    IsOpen p.toSet ↔ ∃ l : Language Symbol, l.IsRegular ∧ p = l * (⊤ : ωLanguage Symbol) := by
  constructor
  · intro hopen
    exact ⟨(pᶜ.prefixes)ᶜ, hp.compl_kv.prefixes.compl,
      isOpen_eq_compl_prefixes_compl_hmul_top hopen⟩
  · rintro ⟨l, -, rfl⟩
    exact isOpen_hmul_top l

/-- Every open ω-regular language is accepted by a finite deterministic Büchi automaton
[Landweber1969, Staiger1997]. -/
theorem IsRegular.isOpen_exists_da_buchi {p : ωLanguage Symbol}
    (hp : p.IsRegular) (hopen : IsOpen p.toSet) :
    ∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p := by
  classical
  obtain ⟨l, hl, rfl⟩ := (IsRegular.isOpen_iff_exists_regular_hmul_top hp).mp hopen
  obtain ⟨State, hfin, ⟨da, acc⟩, hl_eq⟩ := Language.IsRegular.iff_dfa.mp hl
  let sinkDA : DA.Buchi (Option State) Symbol :=
    { tr := fun s a => match s with
        | none => none
        | some q => if da.tr q a ∈ acc then none else some (da.tr q a)
      start := if da.start ∈ acc then none else some da.start
      accept := {none} }
  have hstate : ∀ (xs : ωSequence Symbol) (n : ℕ),
      sinkDA.run xs n = none ∧ (∃ j ≤ n, xs.extract 0 j ∈ l) ∨
        (sinkDA.run xs n = some (da.run xs n) ∧ ∀ j ≤ n, xs.extract 0 j ∉ l) := by
    intro xs n
    induction n with
    | zero =>
      have h0 : xs.extract 0 0 ∈ l ↔ da.start ∈ acc := by rw [← hl_eq]; rfl
      by_cases hacc : da.start ∈ acc
      · exact Or.inl ⟨by simp only [DA.run_zero, sinkDA, hacc, ↓reduceIte],
          ⟨0, le_rfl, h0.mpr hacc⟩⟩
      · exact Or.inr ⟨by simp only [DA.run_zero, sinkDA, hacc, ↓reduceIte],
          fun j hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact mt h0.mp hacc⟩
    | succ n ih =>
      have hsucc : xs.extract 0 (n + 1) ∈ l ↔ da.tr (da.run xs n) (xs n) ∈ acc := by
        rw [← hl_eq]
        change da.mtr da.start (xs.extract 0 (n + 1)) ∈ acc ↔ _
        rw [DA.mtr_extract_eq_run, DA.run_succ]
      rcases ih with ⟨hnone, ⟨j, hjn, hj⟩⟩ | ⟨hsome, hnone⟩
      · exact Or.inl ⟨by simp only [DA.run_succ, hnone, sinkDA], ⟨j, Nat.le_succ_of_le hjn, hj⟩⟩
      · by_cases hacc : da.tr (da.run xs n) (xs n) ∈ acc
        · exact Or.inl ⟨by simp only [DA.run_succ, hsome, sinkDA, hacc, ↓reduceIte],
            ⟨n + 1, le_rfl, hsucc.mpr hacc⟩⟩
        · refine Or.inr ⟨by simp only [DA.run_succ, hsome, sinkDA, hacc, ↓reduceIte, DA.run_succ],
            fun j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hnone j (Nat.lt_succ_iff.mp hlt)
          · exact mt hsucc.mp hacc
  have hsink_none (xs : ωSequence Symbol) (k : ℕ) :
      sinkDA.run xs k = none ↔ ∃ j ≤ k, xs.extract 0 j ∈ l := by
    rcases hstate xs k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false (by rw [h1]; exact Option.some_ne_none _) fun ⟨j, hj, hm⟩ => h2 j hj hm
  refine ⟨Option State, inferInstance, sinkDA, mem_ext fun xs => ?_⟩
  rw [hmul_seq_prop, mem_def, Set.mem_ofPred_eq]
  change (∃ᶠ k in atTop, sinkDA.run xs k = none) ↔
    ∃ k, xs.take k ∈ l ∧ xs.drop k ∈ (⊤ : ωLanguage Symbol)
  simp only [hsink_none, mem_top, and_true, frequently_atTop]
  constructor
  · intro h
    obtain ⟨k, -, j, -, hj⟩ := h 0
    exact ⟨j, by rwa [← extract_eq_take]⟩
  · rintro ⟨j, hj⟩ N
    exact ⟨max N j, le_max_left N j, j, le_max_right N j, by rwa [extract_eq_take]⟩

/-- Every closed (safety) ω-regular language is accepted by both a finite deterministic Büchi
automaton and a finite deterministic co-Büchi automaton [Landweber1969, Staiger1997]. -/
theorem IsRegular.isClosed_exists_da_buchi_and_da_coBuchi {p : ωLanguage Symbol}
    (hp : p.IsRegular) (hclosed : IsClosed p.toSet) :
    (∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p) ∧
    (∃ (State : Type) (_ : Finite State) (da : DA.CoBuchi State Symbol), language da = p) := by
  constructor
  · rw [exists_da_buchi_iff_exists_regular_omegaLim]
    exact ⟨p.prefixes, hp.prefixes, (isClosed_iff_eq_prefixes_omegaLim p).mp hclosed⟩
  · obtain ⟨State, hfin, da, hda⟩ :=
      IsRegular.isOpen_exists_da_buchi hp.compl_kv hclosed.isOpen_compl
    refine ⟨State, hfin, da.compl, ?_⟩
    rw [DA.Buchi.compl_language_eq, hda, compl_compl]

private theorem da_buchi_leftQuot {State : Type*} (da : DA.Buchi State Symbol) (u : List Symbol) :
    ∃ da' : DA.Buchi State Symbol, language da' = (language da).leftQuot u := by
  let da' : DA.Buchi State Symbol :=
    { tr := da.tr, start := da.mtr da.start u, accept := da.accept }
  have hrun : ∀ (s : ωSequence Symbol) (k : ℕ), da'.run s k = da.run (u ++ω s) (u.length + k) := by
    intro s k
    induction k with
    | zero =>
      rw [DA.run_zero, Nat.add_zero, ← DA.mtr_extract_eq_run, extract_eq_take,
        take_append_of_le_length u.length u s le_rfl, List.take_length]
    | succ k ih =>
      rw [DA.run_succ, ih, ← Nat.add_assoc, DA.run_succ, get_append_right]
  refine ⟨da', mem_ext fun s => ?_⟩
  rw [mem_leftQuot]
  change (∃ᶠ k in atTop, da'.run s k ∈ da.accept) ↔ ∃ᶠ k in atTop, da.run (u ++ω s) k ∈ da.accept
  conv_rhs => rw [← drop_frequently_iff_frequently u.length]
  simp only [get_drop, hrun]

private theorem na_coBuchi_leftQuot {State : Type*} (C : NA.CoBuchi State Symbol)
    (u : List Symbol) :
    ∃ C' : NA.CoBuchi State Symbol, language C' = (language C).leftQuot u := by
  let C' : NA.CoBuchi State Symbol :=
    { Tr := C.Tr, start := {q | ∃ q₀ ∈ C.start, C.MTr q₀ u q}, safe := C.safe }
  refine ⟨C', mem_ext fun s => ?_⟩
  rw [mem_leftQuot]
  constructor
  · rintro ⟨ss, ⟨⟨q₀, hq₀, hmtr⟩, hexec⟩, hsafe⟩
    obtain ⟨r, hrstep, hr0, _, hrend⟩ := LTS.OmegaExecution.append hmtr hexec rfl
    refine ⟨r, ⟨hr0 ▸ hq₀, hrstep⟩, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsafe
    refine eventually_atTop.mpr ⟨u.length + N, fun k hk => ?_⟩
    have hsub : r k = ss (k - u.length) := by
      have h := congrArg (fun seq => seq (k - u.length)) hrend
      simpa only [get_drop, Nat.add_sub_of_le (show u.length ≤ k by omega)] using h
    rw [hsub]
    exact hN (k - u.length) (by omega)
  · rintro ⟨r, ⟨hr0, hrexec⟩, hsafe⟩
    obtain ⟨hmtr, hdrop⟩ := omegaExecution_split hrexec
    refine ⟨r.drop u.length, ⟨⟨r 0, hr0, by simpa only [get_drop, Nat.add_zero] using hmtr⟩,
      hdrop⟩, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsafe
    exact eventually_atTop.mpr ⟨N, fun k hk => by
      simpa only [get_drop] using hN (u.length + k) (by omega)⟩

private theorem evFalse_not_da_buchi :
    ¬ ∃ (State : Type) (da : DA.Buchi State Bool),
      language da = ⟨{xs | ∀ᶠ k in atTop, xs k = false}⟩ := by
  rintro ⟨State, da, hda⟩
  let f : Fin 2 → Bool := fun i => decide (i = 1)
  let daFin : DA.Buchi State (Fin 2) :=
    { tr := fun q a => da.tr q (f a), start := da.start, accept := da.accept }
  have hrunFin : ∀ (xs : ωSequence (Fin 2)) (k : ℕ), daFin.run xs k = da.run (xs.map f) k := by
    intro xs k
    induction k with
    | zero => rfl
    | succ k ih => rw [DA.run_succ, DA.run_succ, ih]; rfl
  have hlangFin : language daFin = Example.eventuallyZero := by
    apply mem_ext
    intro xs
    have h1 : xs ∈ language daFin ↔ xs.map f ∈ language da := by
      change (∃ᶠ k in atTop, daFin.run xs k ∈ da.accept) ↔
        ∃ᶠ k in atTop, da.run (xs.map f) k ∈ da.accept
      simp only [hrunFin]
    rw [h1, hda]
    change (∀ᶠ k in atTop, f (xs k) = false) ↔ ∀ᶠ k in atTop, xs k = 0
    exact eventually_congr (Eventually.of_forall fun k => by
      generalize xs k = x; fin_cases x <;> decide)
  exact Example.eventuallyZero_not_omegaLim
    ⟨Acceptor.language (DA.FinAcc.mk daFin.toDA daFin.accept),
      DA.buchi_eq_finAcc_omegaLim.symm.trans hlangFin⟩

/-- **Strict inclusion `DA.Buchi ∪ NA.CoBuchi ⊊ NA.Buchi`:** over `Bool`, the ω-regular language
`[false] · {infinitely many true} ⊔ [true] · {eventually always false}` is accepted by a finite
`NA.Buchi`, yet by neither any `DA.Buchi` (even infinite-state) nor any finite `NA.CoBuchi`
[Landweber1969, Staiger1997]. -/
theorem exists_isRegular_not_da_buchi_not_na_coBuchi :
    ∃ p : ωLanguage Bool, p.IsRegular ∧
      (¬ ∃ (State : Type) (da : DA.Buchi State Bool), language da = p) ∧
      (¬ ∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Bool), language na = p) := by
  let infTrue : ωLanguage Bool := ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩
  let evFalse : ωLanguage Bool := ⟨{xs | ∀ᶠ k in atTop, xs k = false}⟩
  let p : ωLanguage Bool :=
    ({[false]} : Language Bool) * infTrue ⊔ ({[true]} : Language Bool) * evFalse
  have hinfReg : infTrue.IsRegular := by
    obtain ⟨D, hD⟩ := coBuchi_strict_separation.{0}.1
    change (⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩ : ωLanguage Bool).IsRegular
    rw [← hD]
    exact IsRegular.of_da_buchi D
  have hevReg : evFalse.IsRegular := by
    have heq : evFalse = infTrueᶜ := by
      apply mem_ext
      intro xs
      change (∀ᶠ k in atTop, xs k = false) ↔ ¬ ∃ᶠ k in atTop, xs k = true
      rw [Filter.not_frequently]
      exact eventually_congr (Eventually.of_forall fun k => by cases xs k <;> decide)
    exact heq ▸ hinfReg.compl_kv
  have hpReg : p.IsRegular :=
    (IsRegular.hmul (Language.IsRegular.char false) hinfReg).sup
      (IsRegular.hmul (Language.IsRegular.char true) hevReg)
  have hqFalse : p.leftQuot [false] = infTrue := by
    apply mem_ext
    intro s
    simp only [p, mem_leftQuot, mem_sup, mem_hmul]
    constructor
    · rintro (⟨u, hu, t, ht, heq⟩ | ⟨u, hu, t, _, heq⟩)
      · obtain rfl : u = [false] := hu
        exact (append_right_injective [false] t s heq) ▸ ht
      · obtain rfl : u = [true] := hu
        exact Bool.noConfusion (congrArg (fun w => w 0) heq)
    · intro hs
      exact Or.inl ⟨[false], rfl, s, hs, rfl⟩
  have hqTrue : p.leftQuot [true] = evFalse := by
    apply mem_ext
    intro s
    simp only [p, mem_leftQuot, mem_sup, mem_hmul]
    constructor
    · rintro (⟨u, hu, t, _, heq⟩ | ⟨u, hu, t, ht, heq⟩)
      · obtain rfl : u = [false] := hu
        exact Bool.noConfusion (congrArg (fun w => w 0) heq)
      · obtain rfl : u = [true] := hu
        exact (append_right_injective [true] t s heq) ▸ ht
    · intro hs
      exact Or.inr ⟨[true], rfl, s, hs, rfl⟩
  refine ⟨p, hpReg, ?_, ?_⟩
  · rintro ⟨State, da, hda⟩
    obtain ⟨da', hda'⟩ := da_buchi_leftQuot da [true]
    rw [hda, hqTrue] at hda'
    exact evFalse_not_da_buchi ⟨State, da', hda'⟩
  · rintro ⟨State, hfin, C, hC⟩
    obtain ⟨C', hC'⟩ := na_coBuchi_leftQuot C [false]
    rw [hC, hqFalse] at hC'
    exact coBuchi_strict_separation.2 State C' hC'

/-! ### Part 4: Finite left quotients and Myhill–Nerode failure for ω-languages -/

/-- Every ω-regular language has only finitely many left quotients `p.leftQuot u` [Staiger1997]. -/
theorem IsRegular.finite_range_leftQuot {p : ωLanguage Symbol} (h : p.IsRegular) :
    (Set.range fun u : List Symbol => p.leftQuot u).Finite := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  let reach (u : List Symbol) : Set State := {q | ∃ q₀ ∈ A.start, A.MTr q₀ u q}
  let langOf (S : Set State) : ωLanguage Symbol :=
    language ({A with start := S} : NA.Buchi State Symbol)
  have hfactor : ∀ u : List Symbol, (language A).leftQuot u = langOf (reach u) := fun u =>
    (shiftStart_language_eq A u).symm
  have hsub : Set.range (fun u : List Symbol => (language A).leftQuot u) ⊆ Set.range langOf := by
    rintro _ ⟨u, rfl⟩
    exact ⟨reach u, (hfactor u).symm⟩
  exact (Set.finite_range langOf).subset hsub

private def arbTrueBlocks : ωLanguage Bool :=
  ⟨{w | ∀ n : ℕ, ∃ k : ℕ, ∀ i < n, w (k + i) = true}⟩

private theorem arbTrueBlocks_leftQuot (u : List Bool) :
    arbTrueBlocks.leftQuot u = arbTrueBlocks := by
  apply mem_ext
  intro w
  change (∀ n, ∃ k, ∀ i < n, (u ++ω w) (k + i) = true) ↔
    ∀ n, ∃ k, ∀ i < n, w (k + i) = true
  constructor
  · intro h n
    obtain ⟨k, hk⟩ := h (u.length + n)
    by_cases hku : k < u.length
    · refine ⟨0, fun i hi => ?_⟩
      have h1 := hk (u.length - k + i) (by omega)
      have h2 : k + (u.length - k + i) = u.length + i := by omega
      rw [h2, get_append_right] at h1
      simpa only [Nat.zero_add] using h1
    · refine ⟨k - u.length, fun i hi => ?_⟩
      have h1 := hk i (by omega)
      have h2 : k + i = u.length + (k - u.length + i) := by omega
      rwa [h2, get_append_right] at h1
  · intro h n
    obtain ⟨k, hk⟩ := h n
    refine ⟨u.length + k, fun i hi => ?_⟩
    rw [Nat.add_assoc, get_append_right]
    exact hk i hi

private theorem arbTrueBlocks_lasso_iff_evTrue (u v : List Bool) (hv : v ≠ []) :
    u ++ω ωSequence.cycle v hv ∈ arbTrueBlocks ↔
      u ++ω ωSequence.cycle v hv ∈ (⟨{w | ∀ᶠ k in atTop, w k = true}⟩ : ωLanguage Bool) := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  constructor
  · intro hmem
    by_cases hall : ∀ j : Fin v.length, v[j] = true
    · refine eventually_atTop.mpr ⟨u.length, fun k hk => ?_⟩
      rw [get_append_right' hk, ωSequence.get_cycle]
      exact hall ⟨(k - u.length) % v.length, Nat.mod_lt _ hvpos⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hjf : v[j.val] = false := Bool.eq_false_iff.mpr hj
      obtain ⟨k, hk⟩ := hmem (u.length + v.length)
      let r := (max k u.length - u.length) % v.length
      let off := (j.val + v.length - r) % v.length
      have hoff : off < v.length := Nat.mod_lt _ hvpos
      have htrue := hk (max k u.length - k + off) (by omega)
      have hpos : k + (max k u.length - k + off) = max k u.length + off := by omega
      rw [hpos, get_append_right' (by omega), ωSequence.get_cycle] at htrue
      have hmod : (max k u.length + off - u.length) % v.length = j.val := by
        have h1 : max k u.length + off - u.length = (max k u.length - u.length) + off := by omega
        rw [h1, Nat.add_mod, show (max k u.length - u.length) % v.length = r from rfl,
          Nat.mod_eq_of_lt hoff]
        have hrlt : r < v.length := Nat.mod_lt _ hvpos
        have h2 : (r + (j.val + v.length - r) % v.length) % v.length =
            (r + (j.val + v.length - r)) % v.length :=
          Nat.ModEq.add_left r (Nat.mod_modEq _ _)
        have h3 : (r + (j.val + v.length - r)) % v.length = j.val := by
          have hsum : r + (j.val + v.length - r) = j.val + v.length := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        exact h2.trans h3
      simp only [hmod, hjf] at htrue
      exact Bool.noConfusion htrue
  · intro hev n
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun i _ => hN (N + i) (Nat.le_add_right N i)⟩

private theorem arbTrueBlocks_ne_evTrue :
    arbTrueBlocks ≠ (⟨{w | ∀ᶠ k in atTop, w k = true}⟩ : ωLanguage Bool) := by
  classical
  intro hpeq
  let w : ωSequence Bool :=
    ⟨fun k => if ∀ m : ℕ, k ≠ m * (m + 1) / 2 then true else false⟩
  have hw_p : w ∈ arbTrueBlocks := by
    intro n
    refine ⟨n * (n + 1) / 2 + 1, fun i hi => ?_⟩
    have hne : ∀ m : ℕ, n * (n + 1) / 2 + 1 + i ≠ m * (m + 1) / 2 := by
      intro m hm
      by_cases hmn : m ≤ n
      · have hdiv : m * (m + 1) / 2 ≤ n * (n + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hmn (Nat.succ_le_succ hmn))
        omega
      · have hge : n + 1 ≤ m := by omega
        have hstep : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
          have h2 : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) := by
            calc n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := (Nat.add_mul n 2 (n + 1)).symm
              _ = (n + 1) * (n + 2) := Nat.mul_comm _ _
          rw [← h2, Nat.add_mul_div_left _ _ Nat.two_pos]
        have hdiv : (n + 1) * (n + 2) / 2 ≤ m * (m + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hge (Nat.succ_le_succ hge))
        omega
    simp only [w, get_fun]
    split_ifs
    rfl
  have hw_ev : w ∈ (⟨{w | ∀ᶠ k in atTop, w k = true}⟩ : ωLanguage Bool) := hpeq ▸ hw_p
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw_ev
  have htri : N + 1 ≤ (N + 1) * (N + 2) / 2 := by
    have : 2 * (N + 1) ≤ (N + 1) * (N + 2) := by
      rw [Nat.mul_comm 2 (N + 1)]
      exact Nat.mul_le_mul_left (N + 1) (Nat.le_add_left 2 N)
    omega
  have ht := hN ((N + 1) * (N + 2) / 2) (by omega)
  have hnot : ¬ ∀ m : ℕ, (N + 1) * (N + 2) / 2 ≠ m * (m + 1) / 2 := fun h => h (N + 1) rfl
  simp only [w, get_fun, hnot, ↓reduceIte] at ht
  exact Bool.false_ne_true ht

/-- **Myhill–Nerode failure for ω-languages:** an explicit shift-invariant ω-language over `Bool`
(words containing arbitrarily long contiguous blocks of `true`) has only one left quotient yet is
not ω-regular [Staiger1997]. -/
theorem exists_finite_range_leftQuot_not_isRegular :
    ∃ p : ωLanguage Bool, (Set.range fun u : List Bool => p.leftQuot u).Finite ∧ ¬ p.IsRegular := by
  refine ⟨arbTrueBlocks, ?_, ?_⟩
  · have hsub : Set.range (fun u : List Bool => arbTrueBlocks.leftQuot u) ⊆ {arbTrueBlocks} := by
      rintro _ ⟨u, rfl⟩
      exact arbTrueBlocks_leftQuot u
    exact (Set.finite_singleton arbTrueBlocks).subset hsub
  · intro hpReg
    let evTrue : ωLanguage Bool := ⟨{w | ∀ᶠ k in atTop, w k = true}⟩
    have hevReg : evTrue.IsRegular := by
      obtain ⟨D, hD⟩ := coBuchi_strict_separation.{0}.1
      have hinfReg : (⟨{w : ωSequence Bool | ∃ᶠ k in atTop, w k = true}⟩ :
          ωLanguage Bool).IsRegular := hD ▸ IsRegular.of_da_buchi D
      have heq : evTrue = ((⟨{w : ωSequence Bool | ∃ᶠ k in atTop, w k = true}⟩ :
          ωLanguage Bool).preimage Bool.not)ᶜ := by
        apply mem_ext
        intro w
        change (∀ᶠ k in atTop, w k = true) ↔ ¬ ∃ᶠ k in atTop, !(w k) = true
        rw [Filter.not_frequently]
        exact eventually_congr (Eventually.of_forall fun k => by cases w k <;> decide)
      exact heq ▸ (hinfReg.preimage Bool.not).compl_kv
    exact arbTrueBlocks_ne_evTrue
      ((IsRegular.eq_iff_lasso hpReg hevReg).mpr arbTrueBlocks_lasso_iff_evTrue)

/-! ### Boundary and computable decision witnesses -/

private def emptyNBA : NA.Buchi Empty Bool where
  Tr s _ _ := s.elim
  start := ∅
  accept := ∅

private instance : DecidablePred (· ∈ emptyNBA.start) := fun s => s.elim
private instance : DecidablePred (· ∈ emptyNBA.accept) := fun s => s.elim
private instance (s : Empty) (a : Bool) (t : Empty) : Decidable (emptyNBA.Tr s a t) := s.elim

private def unitUnivNBA : NA.Buchi Unit Bool where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ unitUnivNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ unitUnivNBA.accept) := fun _ => isTrue trivial
private instance (s : Unit) (a : Bool) (t : Unit) : Decidable (unitUnivNBA.Tr s a t) :=
  isTrue trivial

private def unitAllTrueNBA : NA.Buchi Unit Bool where
  Tr _ a _ := a = true
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ unitAllTrueNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ unitAllTrueNBA.accept) := fun _ => isTrue trivial
private instance (s : Unit) (a : Bool) (t : Unit) : Decidable (unitAllTrueNBA.Tr s a t) :=
  inferInstanceAs (Decidable (a = true))

private example :
    emptyNBA.decideUniv = false ∧
    emptyNBA.decideSubset emptyNBA = true ∧
    emptyNBA.decideEq emptyNBA = true := by decide

private example : unitUnivNBA.decideUniv = true := by
  rw [NA.Buchi.decideUniv_eq_true_iff]
  apply mem_ext
  intro w
  simp only [mem_top, iff_true]
  exact ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
    Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩

private example :
    unitAllTrueNBA.decideSubset unitUnivNBA = true ∧
    unitUnivNBA.decideSubset unitAllTrueNBA = false ∧
    unitAllTrueNBA.decideEq unitAllTrueNBA = true := by
  refine ⟨(NA.Buchi.decideSubset_eq_true_iff _ _).mpr fun w _ =>
      ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
        Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩,
    Bool.eq_false_iff.mpr fun h => ?_,
    (NA.Buchi.decideEq_eq_true_iff _ _).mpr rfl⟩
  have hsub := (NA.Buchi.decideSubset_eq_true_iff _ _).mp h
  have hmem : (⟨fun _ => false⟩ : ωSequence Bool) ∈ language unitAllTrueNBA :=
    hsub ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
      Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩
  obtain ⟨ss, ⟨_, htr⟩, _⟩ := hmem
  exact Bool.false_ne_true (htr 0)

private example : (⊥ : ωLanguage Empty).IsRegular :=
  (IsRegular.iff_fin_iSup_factorization ⊥).mpr
    ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun s => (IsEmpty.false s).elim⟩

end Cslib.ωLanguage
