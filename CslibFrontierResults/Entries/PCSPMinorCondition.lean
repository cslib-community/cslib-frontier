/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.PCSP.Basic

/-!
# Collected results: algebraic characterizations of PCSP minion homomorphisms
-/

register_result "bbko21-minion-hom-minor-conditions-pp-constructibility" where
  title := "Algebraic characterizations of PCSP minion homomorphisms via bipartite minor \
    conditions, free structures, and pp-constructibility"
  topic := "structural complexity"
  sources := [
    { paper := BartoBulinKrokhinOprsal2021,
      theorem := "Theorem 4.12 ((1) ↔ (2), (1) ↔ (3), and (1) ↔ (6) via (4)–(5))",
      locator := "arXiv:1811.00970v3 (73 pp., printed pp. 1–73 match PDF pagination; SHA-256 \
        9c2c8d16c804c440cb7bbd15d8be68fce8b212722f5db284a4633b7d92bc1394), Definition 2.23 \
        (p. 14), Definition 3.2 (p. 15), Lemma 3.14(2) (p. 20), Lemmas 4.3–4.4 (p. 24), \
        Definitions 4.6–4.9, Lemma 4.8, Corollary 4.10, Lemma 4.11, and Theorem 4.12 (pp. 25–27)" }
  ]
  theorems := [
    Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_all_finite_bmc,
    Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_all_bmc,
    Cslib.Complexity.PCSP.nonempty_minionHom_iff_satisfies_canonicalBMC_freeStruct,
    Cslib.Complexity.PCSP.nonempty_minionHom_iff_ppConstructible
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Computability/Complexity/Problems/PCSP/Basic.lean \
    against pinned BartoBulinKrokhinOprsal2021 arXiv:1811.00970v3 (SHA-256 \
    9c2c8d16c804c440cb7bbd15d8be68fce8b212722f5db284a4633b7d92bc1394, Definition 3.2 p. 15 and \
    Theorem 4.12 p. 27); awaiting separate source check and not human-reviewed."
  scope := "Algebraic characterizations of minion homomorphisms from BartoBulinKrokhinOprsal2021 \
    Theorem 4.12 (arXiv:1811.00970v3, SHA-256 \
    9c2c8d16c804c440cb7bbd15d8be68fce8b212722f5db284a4633b7d92bc1394, Definition 3.2 p. 15 and \
    Theorem 4.12 p. 27), using standard Lean axioms only (propext, Classical.choice, Quot.sound). \
    (1) Finite vs. arbitrary bipartite minor conditions (Theorem 4.12 (1) ↔ (2)): \
    nonempty_minionHom_iff_satisfies_all_finite_bmc formalizes the exact finite bipartite \
    minor-condition equivalence of Definition 3.2 (p. 15) and Theorem 4.12 (1) ↔ (2) (p. 27), \
    quantifying over finite symbol types [Finite U] (U : Type u) and [Finite V] \
    (V : Type (max u v)), which automatically implies mc.identities.Finite; it assumes an \
    arbitrary minion M₁ : Minion.{u}, template T₂ : PCSPTemplate Rel₂ arity₂ A₂ B₂ with \
    [Finite Rel₂] and [Finite A₂], and arity-specific finiteness \
    hM₁ : ∀ n : ℕ+, (n : ℕ) = Nat.card A₂ → Finite (M₁.ops n) (discharged by Subtype.finite when \
    M₁ = polMinion T₁ for finite A₁ and B₁), without requiring Finite B₂, Nonempty A₂ (empty A₂ \
    is handled directly by a terminal morphism into polMinion T₂), or positive relation arities. \
    By contrast, nonempty_minionHom_iff_satisfies_all_bmc is the arbitrary-minion, \
    arbitrary-condition generalization for arbitrary M₁ : Minion.{u} and M₂ : Minion.{v} without \
    [Finite A₂] or any finiteness restriction on U, V, mc.identities, or minion operations \
    (proved directly via the diagram condition of M₁ over Σ n : ℕ+, M₁.ops n). \
    (2) Canonical free-structure minor condition (Theorem 4.12 (1) ↔ (3)): \
    nonempty_minionHom_iff_satisfies_canonicalBMC_freeStruct proves \
    Nonempty (MinionHom M₁ (polMinion T₂)) ↔ (polMinion T₂).Satisfies (canonicalBMC T₂.src \
    (freeStruct M₁ T₂.src) (freeStruct_rel_nonempty_imp M₁ T₂.src)) via \
    satisfies_canonicalBMC_freeStruct (Lemma 4.3), nonempty_relHom_of_satisfies_canonicalBMC \
    (Lemma 3.14(2)), and Cslib.Logic.PCSP.minionHomEquivRelHomFreeStruct (Lemma 4.4, supplying \
    (1) ↔ (4)); it assumes an arbitrary minion M₁ : Minion and template T₂ with [Fintype A₂] and \
    [Nonempty A₂] (needed for positive arity cardPNat A₂ : ℕ+ and equivFinPNat A₂), with no \
    finiteness hypothesis on Rel₂, B₂, or M₁.ops and no relation-nonemptiness hypothesis on \
    T₂.src (freeStruct_rel_nonempty_imp supplies the active-relation nonemptiness implication for \
    canonicalBMC). \
    (3) PP-constructibility equivalence (Theorem 4.12 (1) ↔ (6), via (4)–(5)): \
    nonempty_minionHom_iff_ppConstructible proves Nonempty (MinionHom (polMinion T₁) \
    (polMinion T₂)) ↔ PPConstructible T₁ T₂, routing (1) → (4) → (5) → (6) through \
    minionHomEquivRelHomFreeStruct and exists_ppPower_homRelaxation_freeStruct (Lemma 4.11) and \
    (6) → (1) through PPConstructible.nonempty_minionHom (Corollary 4.10 / Lemma 4.8); item (5) \
    is produced inside the forward proof rather than exposed as a separate named equivalence. \
    Its exact Lean hypotheses are shared universes Rel₁ Rel₂ : Type u and A₁ B₁ A₂ B₂ : Type v, \
    finiteness [Finite Rel₁], [Finite A₁], [Finite A₂] (needed for finite quantifier/atom lists \
    in ppPowerFreeFormula and finite exponent |A₁|^{|A₂|}; Rel₂, B₁, and B₂ need not be finite, \
    and nullary relations arity R = 0 are allowed), nonemptiness [Nonempty A₂] (needed for \
    cardPNat A₂ : ℕ+ and freeStruct; A₁, B₁, and B₂ carry no nonemptiness hypothesis), and \
    nonempty source relations hR : ∀ R : Rel₂, (T₂.src.rel R).Nonempty. The nonempty source \
    relation hypothesis hR is required because PPFormula models existentially quantified finite \
    conjunctions of equality and relational atoms without a falsity constant ⊥ (Definition 2.23, \
    p. 14): over a template T₁ where every relation is nonempty on a singleton domain (e.g., \
    A₁ = B₁ = Unit with full relations), every PPFormula is satisfiable, so every pp-power of T₁ \
    has nonempty target relations and homomorphic relaxations preserve nonemptiness of target \
    relations, preventing any template T₂ with an empty relation (T₂.src.rel R = T₂.tgt.rel R = ∅) \
    from being PPConstructible from T₁ even when MinionHom (polMinion T₁) (polMinion T₂) exists; \
    in addition, the free-structure construction in exists_ppPower_homRelaxation_freeStruct \
    indexes quantified polymorphism variables by positive arity \
    m R = cardPNat {t // t ∈ T₂.src.rel R} : ℕ+, which requires (T₂.src.rel R).Nonempty (and \
    empty T₂.src.rel R forces (freeStruct (polMinion T₁) T₂.src).rel R = ∅). \
    (4) Outside this layer's claim: log-space reductions between PCSPs and promise minor condition \
    problems (BartoBulinKrokhinOprsal2021 Theorem 3.1 p. 15, Theorem 3.12 pp. 18–19, and the p. 26 \
    log-space reduction remark for pp-constructions) are not claimed here; elsewhere in \
    PCSP/Basic.lean, only native polynomial-time identity reductions are proved for \
    HomRelaxation.polyTimeReducible (Definition 4.6) and \
    PromiseMinorCondition.polyTimeReducible_of_minionHom (Remark 3.11), and those reductions are \
    outside this algebraic Theorem 4.12 entry."
