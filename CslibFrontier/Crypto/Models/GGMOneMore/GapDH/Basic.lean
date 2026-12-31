/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.GGMOneMore.Core
public import CslibFrontier.Crypto.Models.GGMOneMore.GapDH.Relabel
public import CslibFrontier.Languages.Probabilistic.RandomOracle.ImageCollision
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Symbolic polynomial table and lazy-permutation coupling for adaptive One-More Gap-DH

This module builds the internal lazy-permutation symbolic polynomial table (`GapDdhTriple`,
`GapSt`, `GapPrim`, `gapSymStep`, `gapRealStep`, `gapSymOracle`, `GapBadEvent`, `gapPrimGame`)
and proves `Internal.gapRealStep_agree`, `Internal.gapSymStep_map_fst`,
`Internal.gapSymFlag_preserve`, and `Internal.detGapGame_eq_real`, used by
`CslibFrontier.Crypto.Models.GGMOneMore.GapDH`.
-/

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp RandomOracle

namespace Internal

section GapDhSymbolic

variable {k q : ℕ}

public section

/-- A recorded DDH-check triple `(lhs, rhs, prod)` of symbolic polynomials. -/
structure GapDdhTriple (k q : ℕ) where
  /-- Left factor polynomial `P1`. -/
  lhs : GapPoly k q
  /-- Right factor polynomial `P2`. -/
  rhs : GapPoly k q
  /-- Candidate product polynomial `P3`. -/
  prod : GapPoly k q

/-- Symbolic One-More Gap-DH oracle state: polynomial table, DDH checks, and `.dhEval` vectors. -/
structure GapSt (k q : ℕ) where
  /-- Association list mapping symbolic polynomials to `ZMod q` handles. -/
  tab : List (GapPoly k q × ZMod q)
  /-- Nonzero symbolic DDH-check triples recorded during execution. -/
  ddhChecks : List (GapDdhTriple k q)
  /-- `gapCoeffYX` vectors added by `.dhEval` queries. -/
  dhVecs : List (Fin k → ZMod q)

/-- Primitive table queries used in the lazy-permutation One-More Gap-DH hybrid. -/
inductive GapPrim (k q : ℕ) where
  /-- Forward lookup/assignment of a handle for polynomial `P`. -/
  | fwd (P : GapPoly k q)
  /-- Inverse lookup/assignment of a polynomial for handle `ell`. -/
  | inv (ℓ : ZMod q)
  /-- DDH check testing `P3 = P1 * P2`. -/
  | ddhCheck (P₁ P₂ P₃ : GapPoly k q)
  /-- Multiply `P` by `gapVarY`, record its `gapCoeffYX` vector, and return its handle. -/
  | dhMul (P : GapPoly k q)

/-- Reply types of primitive One-More Gap-DH queries. -/
abbrev GapPrimSpec (k q : ℕ) : OracleSpec (GapPrim k q)
  | .fwd _ => ZMod q
  | .inv _ => GapPoly k q
  | .ddhCheck _ _ _ => Bool
  | .dhMul _ => ZMod q

/-- Table-growth cost of a primitive One-More Gap-DH query. -/
@[expose] def gapPrimTabCost : GapPrim k q → ℕ
  | .fwd _ => 1
  | .inv _ => 1
  | .ddhCheck _ _ _ => 0
  | .dhMul _ => 1

/-- DDH-check cost of a primitive One-More Gap-DH query. -/
@[expose] def gapPrimDdhCost : GapPrim k q → ℕ
  | .ddhCheck _ _ _ => 1
  | _ => 0

/-- DH-evaluation cost of a primitive One-More Gap-DH query. -/
@[expose] def gapPrimDhCost : GapPrim k q → ℕ
  | .dhMul _ => 1
  | _ => 0

/-- Look up the symbolic polynomial associated with handle `ell`. -/
@[expose] noncomputable def gapKeyOf (tab : List (GapPoly k q × ZMod q)) (ℓ : ZMod q) :
    Option (GapPoly k q) :=
  (tab.map Prod.swap).lookup ℓ

/-- Unused `ZMod q` handles not yet present in `tab`. -/
@[expose] noncomputable def gapFreshLabels [NeZero q] (tab : List (GapPoly k q × ZMod q)) :
    Finset (ZMod q) :=
  Finset.univ.filter fun ℓ => ℓ ∉ tab.map Prod.snd

/-- Unused constant polynomials `C b` not yet present as keys in `tab`. -/
@[expose] noncomputable def gapFreshConsts [NeZero q] (tab : List (GapPoly k q × ZMod q)) :
    Finset (ZMod q) :=
  Finset.univ.filter fun b => MvPolynomial.C b ∉ tab.map Prod.fst

end

/-- Evaluate a symbolic polynomial handle table at `z` to obtain a lazy-permutation cache. -/
private noncomputable def gapRep (z : Option (Fin k) → ZMod q)
    (tab : List (GapPoly k q × ZMod q)) : List (ZMod q × ZMod q) :=
  tab.map fun e => (MvPolynomial.eval z e.1, e.2)

/-- Scalar values in `ZMod q` not yet taken at `z` by any polynomial in `tab`. -/
private noncomputable def gapFreshValues [NeZero q] (z : Option (Fin k) → ZMod q)
    (tab : List (GapPoly k q × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun y => y ∉ tab.map fun e => MvPolynomial.eval z e.1

/-- Collision predicate: some key of `tab` other than `P` evaluates to `eval z P`. -/
private def GapClash (z : Option (Fin k) → ZMod q) (tab : List (GapPoly k q × ZMod q))
    (P : GapPoly k q) : Prop :=
  ∃ e ∈ tab, e.1 ≠ P ∧ MvPolynomial.eval z e.1 = MvPolynomial.eval z P

/-- Flagged symbolic step for One-More Gap-DH. -/
public noncomputable def gapSymStep [NeZero q] (z : Option (Fin k) → ZMod q) :
    (p : GapPrim k q) → GapSt k q → PMF (GapPrimSpec k q p × (GapSt k q × Bool))
  | .fwd P, st =>
    open Classical in
    match st.tab.lookup P with
    | some ℓ => PMF.pure (ℓ, st, false)
    | none => (draw (gapFreshLabels st.tab)).map fun ℓ =>
        (ℓ, { st with tab := (P, ℓ) :: st.tab },
          ((gapRep z st.tab).lookup (MvPolynomial.eval z P)).isSome)
  | .inv ℓ, st =>
    open Classical in
    match gapKeyOf st.tab ℓ with
    | some P => PMF.pure (P, st, false)
    | none => (draw (gapFreshConsts st.tab)).map fun b =>
        (MvPolynomial.C b, { st with tab := (MvPolynomial.C b, ℓ) :: st.tab },
          decide (GapClash z st.tab (MvPolynomial.C b)))
  | .ddhCheck P₁ P₂ P₃, st =>
    open Classical in
    let checks' := if P₃ = P₁ * P₂ then st.ddhChecks else ⟨P₁, P₂, P₃⟩ :: st.ddhChecks
    let bad := decide (P₃ ≠ P₁ * P₂ ∧
      MvPolynomial.eval z P₃ = MvPolynomial.eval z P₁ * MvPolynomial.eval z P₂)
    PMF.pure (decide (P₃ = P₁ * P₂), { st with ddhChecks := checks' }, bad)
  | .dhMul P, st =>
    open Classical in
    let Q := gapVarY * P
    let vecs' := gapCoeffYX Q :: st.dhVecs
    match st.tab.lookup Q with
    | some ℓ => PMF.pure (ℓ, { st with dhVecs := vecs' }, false)
    | none => (draw (gapFreshLabels st.tab)).map fun ℓ =>
        (ℓ, { st with tab := (Q, ℓ) :: st.tab, dhVecs := vecs' },
          ((gapRep z st.tab).lookup (MvPolynomial.eval z Q)).isSome)

/-- Flagged real step for One-More Gap-DH matching the lazy permutation. -/
public noncomputable def gapRealStep [NeZero q] (z : Option (Fin k) → ZMod q) :
    (p : GapPrim k q) → GapSt k q → PMF (GapPrimSpec k q p × (GapSt k q × Bool))
  | .fwd P, st =>
    open Classical in
    match st.tab.lookup P with
    | some ℓ => PMF.pure (ℓ, st, false)
    | none =>
      match (gapRep z st.tab).lookup (MvPolynomial.eval z P) with
      | some ℓ => PMF.pure (ℓ, st, true)
      | none => (draw (gapFreshLabels st.tab)).map fun ℓ =>
          (ℓ, { st with tab := (P, ℓ) :: st.tab }, false)
  | .inv ℓ, st =>
    open Classical in
    match gapKeyOf st.tab ℓ with
    | some P => PMF.pure (P, st, false)
    | none => (draw (gapFreshConsts st.tab)).bind fun b =>
        if GapClash z st.tab (MvPolynomial.C b) then
          (draw (gapFreshValues z st.tab)).map fun b' =>
            (MvPolynomial.C b', { st with tab := (MvPolynomial.C b', ℓ) :: st.tab }, true)
        else
          PMF.pure (MvPolynomial.C b, { st with tab := (MvPolynomial.C b, ℓ) :: st.tab }, false)
  | .ddhCheck P₁ P₂ P₃, st =>
    open Classical in
    let checks' := if P₃ = P₁ * P₂ then st.ddhChecks else ⟨P₁, P₂, P₃⟩ :: st.ddhChecks
    let bad := decide (P₃ ≠ P₁ * P₂ ∧
      MvPolynomial.eval z P₃ = MvPolynomial.eval z P₁ * MvPolynomial.eval z P₂)
    PMF.pure (decide (MvPolynomial.eval z P₃ = MvPolynomial.eval z P₁ * MvPolynomial.eval z P₂),
      { st with ddhChecks := checks' }, bad)
  | .dhMul P, st =>
    open Classical in
    let Q := gapVarY * P
    let vecs' := gapCoeffYX Q :: st.dhVecs
    match st.tab.lookup Q with
    | some ℓ => PMF.pure (ℓ, { st with dhVecs := vecs' }, false)
    | none =>
      match (gapRep z st.tab).lookup (MvPolynomial.eval z Q) with
      | some ℓ => PMF.pure (ℓ, { st with dhVecs := vecs' }, true)
      | none => (draw (gapFreshLabels st.tab)).map fun ℓ =>
          (ℓ, { st with tab := (Q, ℓ) :: st.tab, dhVecs := vecs' }, false)

public section

/-- Unflagged `z`-independent symbolic handler for One-More Gap-DH. -/
@[expose] noncomputable def gapSymOracle [NeZero q] :
    (p : GapPrim k q) → StateT (GapSt k q) PMF (GapPrimSpec k q p)
  | .fwd P => fun st =>
    open Classical in
    match st.tab.lookup P with
    | some ℓ => PMF.pure (ℓ, st)
    | none => (draw (gapFreshLabels st.tab)).map fun ℓ => (ℓ, { st with tab := (P, ℓ) :: st.tab })
  | .inv ℓ => fun st =>
    open Classical in
    match gapKeyOf st.tab ℓ with
    | some P => PMF.pure (P, st)
    | none => (draw (gapFreshConsts st.tab)).map fun b =>
        (MvPolynomial.C b, { st with tab := (MvPolynomial.C b, ℓ) :: st.tab })
  | .ddhCheck P₁ P₂ P₃ => fun st =>
    open Classical in
    let checks' := if P₃ = P₁ * P₂ then st.ddhChecks else ⟨P₁, P₂, P₃⟩ :: st.ddhChecks
    PMF.pure (decide (P₃ = P₁ * P₂), { st with ddhChecks := checks' })
  | .dhMul P => fun st =>
    open Classical in
    let Q := gapVarY * P
    let vecs' := gapCoeffYX Q :: st.dhVecs
    match st.tab.lookup Q with
    | some ℓ => PMF.pure (ℓ, { st with dhVecs := vecs' })
    | none => (draw (gapFreshLabels st.tab)).map fun ℓ =>
        (ℓ, { st with tab := (Q, ℓ) :: st.tab, dhVecs := vecs' })

end

public theorem gapRealStep_agree [NeZero q] (z : Option (Fin k) → ZMod q) (p : GapPrim k q)
    (st : GapSt k q) (a : GapPrimSpec k q p) (st' : GapSt k q) :
    gapRealStep z p st (a, (st', false)) = gapSymStep z p st (a, (st', false)) := by
  classical
  cases p with
  | fwd P =>
    cases h₁ : st.tab.lookup P with
    | some ℓ => simp only [gapRealStep, gapSymStep, h₁]
    | none =>
      cases h₂ : (gapRep z st.tab).lookup (MvPolynomial.eval z P) <;>
        simp [gapRealStep, gapSymStep, h₁, h₂]
  | inv ℓ =>
    cases h : gapKeyOf st.tab ℓ with
    | some P => simp only [gapRealStep, gapSymStep, h]
    | none =>
      simp only [gapRealStep, gapSymStep, h]
      rw [PMF.bind_apply, ← PMF.bind_pure_comp _ (draw (gapFreshConsts st.tab)), PMF.bind_apply]
      exact tsum_congr fun b => congrArg _ (by
        by_cases hcl : GapClash z st.tab (MvPolynomial.C b) <;> simp [hcl])
  | ddhCheck P₁ P₂ P₃ =>
    simp only [gapRealStep, gapSymStep, PMF.pure_apply]
    by_cases hpeq : P₃ = P₁ * P₂
    · subst hpeq; simp
    · by_cases hev : MvPolynomial.eval z P₃ = MvPolynomial.eval z P₁ * MvPolynomial.eval z P₂ <;>
        simp [hpeq, hev]
  | dhMul P =>
    cases h₁ : st.tab.lookup (gapVarY * P) with
    | some ℓ => simp only [gapRealStep, gapSymStep, h₁]
    | none =>
      cases h₂ : (gapRep z st.tab).lookup (MvPolynomial.eval z (gapVarY * P)) with
      | none => simp only [gapRealStep, gapSymStep, h₁, h₂, Option.isSome_none]
      | some ℓ =>
        simp only [gapRealStep, gapSymStep, h₁, h₂, Option.isSome_some, PMF.pure_apply,
          PMF.map_apply, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, tsum_zero]

public theorem gapSymStep_map_fst [NeZero q] (z : Option (Fin k) → ZMod q) (p : GapPrim k q)
    (st : GapSt k q) :
    (gapSymStep z p st).map (Prod.map id Prod.fst) = gapSymOracle p st := by
  classical
  cases p with
  | fwd P => cases h : st.tab.lookup P <;> simp [gapSymStep, gapSymOracle, h, pmf_norm]
  | inv ℓ => cases h : gapKeyOf st.tab ℓ <;> simp [gapSymStep, gapSymOracle, h, pmf_norm]
  | ddhCheck P₁ P₂ P₃ => simp [gapSymStep, gapSymOracle, pmf_norm]
  | dhMul P =>
    cases h : st.tab.lookup (gapVarY * P) <;> simp [gapSymStep, gapSymOracle, h, pmf_norm]

public section

/-- Bad event of a symbolic One-More Gap-DH state: table collision or DDH false positive at `z`. -/
@[expose] def GapBadEvent (z : Option (Fin k) → ZMod q) (st : GapSt k q) : Prop :=
  HasImageCollision (MvPolynomial.eval z) st.tab ∨
    ∃ t ∈ st.ddhChecks, t.prod ≠ t.lhs * t.rhs ∧
      MvPolynomial.eval z t.prod = MvPolynomial.eval z t.lhs * MvPolynomial.eval z t.rhs

end

private theorem gapSymStep_support [NeZero q] {z : Option (Fin k) → ZMod q} {st : GapSt k q}
    (p : GapPrim k q) {y : GapPrimSpec k q p × (GapSt k q × Bool)}
    (hy : y ∈ (gapSymStep z p st).support) :
    (st.tab ⊆ y.2.1.tab ∧ st.ddhChecks ⊆ y.2.1.ddhChecks) ∧
      (y.2.2 = true → GapBadEvent z y.2.1) := by
  classical
  cases p with
  | fwd P =>
    cases h₁ : st.tab.lookup P with
    | some ℓ => supp_cases hy [gapSymStep, h₁]; exact ⟨⟨fun _ => id, fun _ => id⟩, by simp⟩
    | none =>
      supp_cases hy [gapSymStep, h₁] with ⟨ℓ, -, rfl⟩
      refine ⟨⟨fun _ => .tail _, fun _ => id⟩, fun hf => Or.inl ?_⟩
      obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hf
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some hm)
      exact ⟨e, .tail _ he, (P, ℓ), .head _,
        (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h₁ e he)).symm, (Prod.mk.inj heq).1⟩
  | inv ℓ =>
    cases h : gapKeyOf st.tab ℓ with
    | some P => supp_cases hy [gapSymStep, h]; exact ⟨⟨fun _ => id, fun _ => id⟩, by simp⟩
    | none =>
      supp_cases hy [gapSymStep, h] with ⟨b, -, rfl⟩
      refine ⟨⟨fun _ => .tail _, fun _ => id⟩, fun hf => Or.inl ?_⟩
      obtain ⟨e, he, hne, heq⟩ := of_decide_eq_true hf
      exact ⟨e, .tail _ he, (MvPolynomial.C b, ℓ), .head _, hne, heq⟩
  | ddhCheck P₁ P₂ P₃ =>
    supp_cases hy [gapSymStep]
    refine ⟨⟨fun _ => id, fun t ht => ?_⟩, fun hf => Or.inr ?_⟩
    · split_ifs
      · exact ht
      · exact .tail _ ht
    · obtain ⟨hne, hev⟩ := of_decide_eq_true hf
      refine ⟨⟨P₁, P₂, P₃⟩, ?_, hne, hev⟩
      simp [hne]
  | dhMul P =>
    cases h₁ : st.tab.lookup (gapVarY * P) with
    | some ℓ => supp_cases hy [gapSymStep, h₁]; exact ⟨⟨fun _ => id, fun _ => id⟩, by simp⟩
    | none =>
      supp_cases hy [gapSymStep, h₁] with ⟨ℓ, -, rfl⟩
      refine ⟨⟨fun _ => .tail _, fun _ => id⟩, fun hf => Or.inl ?_⟩
      obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hf
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some hm)
      exact ⟨e, .tail _ he, (gapVarY * P, ℓ), .head _,
        (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h₁ e he)).symm, (Prod.mk.inj heq).1⟩

public theorem gapSymFlag_preserve [NeZero q] (z : Option (Fin k) → ZMod q) (p : GapPrim k q)
    (s : GapSt k q × Bool) (hs : s.2 = true → GapBadEvent z s.1) (a : GapPrimSpec k q p)
    (s' : GapSt k q × Bool) (h : (a, s') ∈ (withBadFlag (gapSymStep z) p s).support) :
    s'.2 = true → GapBadEvent z s'.1 := by
  supp_cases h [withBadFlag, Prod.map, id] with ⟨y, hy, -, rfl⟩
  obtain ⟨⟨hsubT, hsubD⟩, hflag⟩ := gapSymStep_support p hy
  refine fun hb => (Bool.or_eq_true_iff.mp hb).elim (fun hs' => ?_) hflag
  rcases hs hs' with hcol | ⟨t, ht, hne, hev⟩
  · exact Or.inl (hcol.mono hsubT)
  · exact Or.inr ⟨t, hsubD ht, hne, hev⟩

public section

/-- Initial polynomial for generator (`none`), public key (`some none`), and challenges
(`some (some i)`). -/
@[expose] noncomputable def gapStartKey : Option (Option (Fin k)) → GapPoly k q
  | none => MvPolynomial.C 1
  | some none => gapVarY
  | some (some i) => gapVarX i

/-- Compile one `OmGapDhQuery` into primitive `GapPrim` queries. -/
@[expose] noncomputable def gapToPrim : (query : OmGapDhQuery q (ZMod q)) →
    OracleComp (GapPrimSpec k q) (OmGapDhOracleSpec q (ZMod q) query)
  | .group (.label β) => OracleComp.query (spec := GapPrimSpec k q) (.fwd (MvPolynomial.C β))
  | .group (.op ℓ₁ ℓ₂ c₁ c₂) => do
    let P₁ ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ₁)
    let P₂ ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ₂)
    let ℓ ← OracleComp.query (spec := GapPrimSpec k q)
      (.fwd (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂))
    return some ℓ
  | .ddh ℓ₁ ℓ₂ ℓ₃ => do
    let P₁ ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ₁)
    let P₂ ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ₂)
    let P₃ ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ₃)
    OracleComp.query (spec := GapPrimSpec k q) (.ddhCheck P₁ P₂ P₃)
  | .dhEval ℓ => do
    let P ← OracleComp.query (spec := GapPrimSpec k q) (.inv ℓ)
    let ℓ' ← OracleComp.query (spec := GapPrimSpec k q) (.dhMul P)
    return some ℓ'

/-- Primitive-query translation of a deterministic One-More Gap-DH adversary `D`. -/
@[expose] noncomputable def gapPrimGame {qD : ℕ}
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    OracleComp (GapPrimSpec k q) (Option (Fin (qD + 1) → Fin k × GapPoly k q)) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := GapPrimSpec k q) (.fwd (gapStartKey o)))
    (Finset.univ : Finset (Option (Option (Fin k)))).toList
  let out ← OracleComp.interpret gapToPrim (D (u none) (u (some none)) fun i => u (some (some i)))
  match out with
  | none => return none
  | some f =>
    let Q ← tabulateM (R := GapPoly k q)
      (fun r => OracleComp.query (spec := GapPrimSpec k q) (.inv (f r).2))
      (Finset.univ : Finset (Fin (qD + 1))).toList
    return some fun r => ((f r).1, Q r)

end

/-! ### Private lazy-permutation bridge proving `detGapGame_eq_real` -/

/-- Consistency invariant: `gapRep z tab` is a partial bijection. -/
private def GapConsistent (z : Option (Fin k) → ZMod q) (tab : List (GapPoly k q × ZMod q)) :
    Prop :=
  RandomPermutation.IsPartialBijection (gapRep z tab)

theorem invLookup_gapRep (z : Option (Fin k) → ZMod q) (tab : List (GapPoly k q × ZMod q))
    (ℓ : ZMod q) :
    RandomPermutation.invLookup (gapRep z tab) ℓ = (gapKeyOf tab ℓ).map (MvPolynomial.eval z) := by
  unfold RandomPermutation.invLookup gapRep gapKeyOf
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨P, m⟩ := e
    simp only [List.map_cons, Prod.swap_prod_mk, List.lookup_cons]
    cases ℓ == m <;> simp only [ih, Option.map_some]

theorem lookup_gapRep_of_lookup {z : Option (Fin k) → ZMod q}
    {tab : List (GapPoly k q × ZMod q)} (hcon : GapConsistent z tab) {P : GapPoly k q}
    {ℓ : ZMod q} (h : tab.lookup P = some ℓ) :
    (gapRep z tab).lookup (MvPolynomial.eval z P) = some ℓ := by
  classical
  obtain ⟨π, hπ⟩ := hcon
  have hmem : (MvPolynomial.eval z P, ℓ) ∈ gapRep z tab :=
    List.mem_map.mpr ⟨(P, ℓ), List.mem_of_lookup_eq_some h, rfl⟩
  cases hlu : (gapRep z tab).lookup (MvPolynomial.eval z P) with
  | none => exact absurd rfl (RandomPermutation.lookup_eq_none_iff.mp hlu _ hmem)
  | some m => exact congrArg some ((hπ.apply_of_lookup_eq_some hlu).symm.trans (hπ _ hmem))

theorem gapFreshValues_subset_freshConsts [NeZero q] (z : Option (Fin k) → ZMod q)
    (tab : List (GapPoly k q × ZMod q)) : gapFreshValues z tab ⊆ gapFreshConsts tab := by
  intro y hy
  simp only [gapFreshValues, gapFreshConsts, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_map] at hy ⊢
  exact fun ⟨e, he, heq⟩ => hy ⟨e, he, by rw [heq, MvPolynomial.eval_C]⟩

theorem gapClash_iff_notMem_freshValues [NeZero q] {z : Option (Fin k) → ZMod q}
    {tab : List (GapPoly k q × ZMod q)} {b : ZMod q} (hb : b ∈ gapFreshConsts tab) :
    GapClash z tab (MvPolynomial.C b) ↔ b ∉ gapFreshValues z tab := by
  simp only [GapClash, gapFreshConsts, gapFreshValues, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not, List.mem_map] at hb ⊢
  exact ⟨fun ⟨e, he, _, heq⟩ => ⟨e, he, by rw [heq, MvPolynomial.eval_C]⟩,
    fun ⟨e, he, heq⟩ => ⟨e, he, fun hP => hb ⟨e, he, hP⟩, by rw [heq, MvPolynomial.eval_C]⟩⟩

theorem unusedRange_gapRep [NeZero q] (z : Option (Fin k) → ZMod q)
    (tab : List (GapPoly k q × ZMod q)) :
    RandomPermutation.unusedRange (gapRep z tab) = gapFreshLabels tab := by
  ext y
  simp only [RandomPermutation.unusedRange, gapFreshLabels, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.invLookup_eq_none_iff, gapRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

theorem unusedDomain_gapRep [NeZero q] (z : Option (Fin k) → ZMod q)
    (tab : List (GapPoly k q × ZMod q)) :
    RandomPermutation.unusedDomain (gapRep z tab) = gapFreshValues z tab := by
  ext y
  simp only [RandomPermutation.unusedDomain, gapFreshValues, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.lookup_eq_none_iff, gapRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

theorem gapRealStep_fwd_map [NeZero q] {z : Option (Fin k) → ZMod q} {st : GapSt k q}
    (hcon : GapConsistent z st.tab) (P : GapPoly k q) :
    (gapRealStep z (.fwd P) st).map (fun y => (y.1, gapRep z y.2.1.tab)) =
      RandomPermutation.answer (.forward (MvPolynomial.eval z P)) (gapRep z st.tab) := by
  classical
  cases h₁ : st.tab.lookup P with
  | none =>
    cases h₂ : (gapRep z st.tab).lookup (MvPolynomial.eval z P) with
    | none =>
      simp only [gapRealStep, h₁, h₂, PMF.map_comp,
        RandomPermutation.answer_forward_of_none h₂, unusedRange_gapRep]
      rfl
    | some ℓ =>
      simp only [gapRealStep, h₁, h₂, PMF.pure_map, RandomPermutation.answer_forward_of_some h₂]
  | some ℓ =>
    simp only [gapRealStep, h₁, PMF.pure_map,
      RandomPermutation.answer_forward_of_some (lookup_gapRep_of_lookup hcon h₁)]

theorem gapRealStep_dhMul_map [NeZero q] {z : Option (Fin k) → ZMod q} {st : GapSt k q}
    (hcon : GapConsistent z st.tab) (P : GapPoly k q) :
    (gapRealStep z (.dhMul P) st).map (fun y => (y.1, gapRep z y.2.1.tab)) =
      RandomPermutation.answer (.forward (z none * MvPolynomial.eval z P)) (gapRep z st.tab) := by
  classical
  have hev : MvPolynomial.eval z (gapVarY * P) = z none * MvPolynomial.eval z P := by
    simp [gapVarY]
  rw [← hev]
  cases h₁ : st.tab.lookup (gapVarY * P) with
  | none =>
    cases h₂ : (gapRep z st.tab).lookup (MvPolynomial.eval z (gapVarY * P)) with
    | none =>
      simp only [gapRealStep, h₁, h₂, PMF.map_comp,
        RandomPermutation.answer_forward_of_none h₂, unusedRange_gapRep]
      rfl
    | some ℓ =>
      simp only [gapRealStep, h₁, h₂, PMF.pure_map, RandomPermutation.answer_forward_of_some h₂]
  | some ℓ =>
    simp only [gapRealStep, h₁, PMF.pure_map,
      RandomPermutation.answer_forward_of_some (lookup_gapRep_of_lookup hcon h₁)]

theorem gapRealStep_inv_map [NeZero q] {z : Option (Fin k) → ZMod q} {st : GapSt k q}
    (hcon : GapConsistent z st.tab) (ℓ : ZMod q) :
    (gapRealStep z (.inv ℓ) st).map (fun y => (MvPolynomial.eval z y.1, gapRep z y.2.1.tab)) =
      RandomPermutation.answer (.inverse ℓ) (gapRep z st.tab) := by
  classical
  cases h : gapKeyOf st.tab ℓ with
  | none =>
    have hinv : RandomPermutation.invLookup (gapRep z st.tab) ℓ = none := by
      simp [invLookup_gapRep, h]
    have hv : (gapFreshValues z st.tab).Nonempty :=
      unusedDomain_gapRep z st.tab ▸ hcon.unusedDomain_nonempty hinv
    have hsub := gapFreshValues_subset_freshConsts z st.tab
    have hc : (gapFreshConsts st.tab).Nonempty := hv.mono hsub
    rw [RandomPermutation.answer_inverse_of_none hinv, unusedDomain_gapRep, dite_eq_left hv,
      ← PMF.unifOn_rehash_eq hsub hc hv, PMF.map_bind]
    simp only [gapRealStep, h, draw, hc, ↓reduceDIte, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => by
      rw [PMF.mem_support_uniformOfFinset_iff] at hb
      by_cases hbv : b ∈ gapFreshValues z st.tab <;>
        simp [hbv, gapClash_iff_notMem_freshValues hb, hv, pmf_norm, gapRep]
  | some P =>
    simp only [gapRealStep, h, PMF.pure_map,
      RandomPermutation.answer_inverse_of_some (by rw [invLookup_gapRep z st.tab ℓ, h]; rfl)]

theorem gapConsistent_of_mem_support_realStep [NeZero q] {z : Option (Fin k) → ZMod q}
    {st : GapSt k q} (hcon : GapConsistent z st.tab) (p : GapPrim k q)
    {y : GapPrimSpec k q p × (GapSt k q × Bool)} (hy : y ∈ (gapRealStep z p st).support) :
    GapConsistent z y.2.1.tab := by
  cases p with
  | fwd P =>
    exact RandomPermutation.answer_preserve_isPartialBijection
      (.forward (MvPolynomial.eval z P)) _ hcon y.1 _
      (gapRealStep_fwd_map hcon P ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)
  | inv ℓ =>
    exact RandomPermutation.answer_preserve_isPartialBijection
      (.inverse ℓ) _ hcon (MvPolynomial.eval z y.1) _
      (gapRealStep_inv_map hcon ℓ ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)
  | ddhCheck P₁ P₂ P₃ =>
    supp_cases hy [gapRealStep]; exact hcon
  | dhMul P =>
    exact RandomPermutation.answer_preserve_isPartialBijection
      (.forward (z none * MvPolynomial.eval z P)) _ hcon y.1 _
      (gapRealStep_dhMul_map hcon P ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)

/-- Initial scalar value for generator (`none`), public key (`some none`), and challenges
(`some (some i)`) at `z`. -/
def gapStartVal (z : Option (Fin k) → ZMod q) : Option (Option (Fin k)) → ZMod q
  | none => 1
  | some o => z o

theorem eval_gapStartKey (z : Option (Fin k) → ZMod q) (o : Option (Option (Fin k))) :
    MvPolynomial.eval z (gapStartKey o) = gapStartVal z o := by
  cases o with
  | none => simp [gapStartKey, gapStartVal]
  | some o' => cases o' <;> simp [gapStartKey, gapStartVal, gapVarY, gapVarX]

/-- Compile one `OmGapDhQuery` into bidirectional permutation oracle queries. -/
def gapToPerm (sk : ZMod q) : (query : OmGapDhQuery q (ZMod q)) →
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q)) (OmGapDhOracleSpec q (ZMod q) query)
  | .group (.label β) =>
      OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.forward β)
  | .group (.op ℓ₁ ℓ₂ c₁ c₂) => do
    let y₁ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ
  | .ddh ℓ₁ ℓ₂ ℓ₃ => do
    let y₁ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₂)
    let y₃ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₃)
    return decide (y₃ = y₁ * y₂)
  | .dhEval ℓ => do
    let y ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ)
    let ℓ' ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (sk * y))
    return some ℓ'

/-- Lazy-permutation translation of a deterministic One-More Gap-DH adversary `D` at `z`. -/
noncomputable def gapPermGame {qD : ℕ} (z : Option (Fin k) → ZMod q)
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q))
      (Option (Fin (qD + 1) → Fin k × ZMod q)) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (gapStartVal z o)))
    (Finset.univ : Finset (Option (Option (Fin k)))).toList
  let out ← OracleComp.interpret (gapToPerm (z none))
    (D (u none) (u (some none)) fun i => u (some (some i)))
  match out with
  | none => return none
  | some f =>
    let v ← tabulateM (R := ZMod q)
      (fun r => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
        (.inverse (f r).2))
      (Finset.univ : Finset (Fin (qD + 1))).toList
    return some fun r => ((f r).1, v r)

theorem interpret_evalPerm_gapToPerm (σ : Equiv.Perm (ZMod q)) (sk : ZMod q)
    (query : OmGapDhQuery q (ZMod q)) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p))
      (gapToPerm sk query) = PMF.pure (omGapDhAnswer σ sk query) := by
  have hσ : ∀ ℓ, Function.partialInv (σ : ZMod q → ZMod q) ℓ = some (σ.symm ℓ) := fun ℓ =>
    (σ.injective.isPartialInv _ _).mpr (by simp)
  cases query with
  | group gq =>
    cases gq with
    | label β => simp [gapToPerm, omGapDhAnswer]
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      obtain ⟨β₁, rfl⟩ := σ.surjective ℓ₁
      obtain ⟨β₂, rfl⟩ := σ.surjective ℓ₂
      simp [gapToPerm, omGapDhAnswer, answer_op_label σ.injective, pmf_norm]
  | ddh ℓ₁ ℓ₂ ℓ₃ => simp [gapToPerm, omGapDhAnswer, hσ, pmf_norm]
  | dhEval ℓ => simp [gapToPerm, omGapDhAnswer, hσ, pmf_norm]

theorem interpret_evalPerm_gapPermGame {qD : ℕ} (σ : Equiv.Perm (ZMod q))
    (z : Option (Fin k) → ZMod q)
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p))
      (gapPermGame z D) =
      (OracleComp.interpret (fun query => PMF.pure (omGapDhAnswer σ (z none) query))
        (D (σ 1) (σ (z none)) fun i => σ (z (some i)))).map
          fun out => out.map fun f r => ((f r).1, σ.symm (f r).2) := by
  rw [gapPermGame]
  simp only [interp_norm, pmf_norm, OracleComp.interpret_interpret, interpret_evalPerm_gapToPerm]
  rw [interpret_tabulateM_pure (spec := RandomPermutation.PermOracleSpec (ZMod q)) (R := ZMod q) _
    (fun o => OracleComp.query (.forward (gapStartVal z o))) (fun o => σ (gapStartVal z o))
    (fun _ => by simp)]
  simp only [pmf_norm, Finset.mem_toList, Finset.mem_univ, ite_true, gapStartVal]
  refine (congrArg (PMF.bind _) (funext fun out => ?_)).trans (PMF.bind_pure_comp _ _)
  cases out with
  | none => simp [interp_norm]
  | some f =>
    simp only [interp_norm, pmf_norm]
    rw [interpret_tabulateM_pure (spec := RandomPermutation.PermOracleSpec (ZMod q)) (R := ZMod q) _
      (fun r => OracleComp.query (.inverse (f r).2)) (fun r => σ.symm (f r).2) (fun _ => by simp)]
    simp [pmf_norm]

theorem gapConsistent_withBadFlag [NeZero q] (z : Option (Fin k) → ZMod q) (p : GapPrim k q)
    (s : GapSt k q × Bool) (hs : GapConsistent z s.1.tab) (a : GapPrimSpec k q p)
    (s' : GapSt k q × Bool) (h : (a, s') ∈ (withBadFlag (gapRealStep z) p s).support) :
    GapConsistent z s'.1.tab := by
  supp_cases h [withBadFlag] with ⟨y, hy, heq⟩
  exact (show y.2.1 = s'.1 from congrArg (fun r => r.2.1) heq) ▸
    gapConsistent_of_mem_support_realStep hs p hy

private theorem withBadFlag_map_state {I Q Q' B : Type} {spec : I → Type}
    (step : (i : I) → Q → PMF (spec i × (Q × Bool))) (i : I) (s : Q × Bool) (φ : spec i → B)
    (r : Q → Q') {m : PMF (B × Q')}
    (h : ((step i s.1).map fun y => (φ y.1, r y.2.1)) = m) :
    ((withBadFlag step i).run s).map (fun y => (φ y.1, r y.2.1)) = m := by
  simpa only [StateT.run, withBadFlag, PMF.map_comp, Function.comp_def, Prod.map_fst,
    Prod.map_snd, id_eq] using h

private theorem withBadFlag_gapRealStep_fwd_map [NeZero q] {z : Option (Fin k) → ZMod q}
    {s : GapSt k q × Bool} (hs : GapConsistent z s.1.tab) (P : GapPoly k q) :
    ((withBadFlag (gapRealStep z) (GapPrim.fwd P)).run s).map
        (fun y => (y.1, gapRep z y.2.1.tab)) =
      (RandomPermutation.answer (.forward (MvPolynomial.eval z P))).run (gapRep z s.1.tab) :=
  withBadFlag_map_state (gapRealStep z) (GapPrim.fwd P) s id (gapRep z ·.tab)
    (gapRealStep_fwd_map hs P)

private theorem withBadFlag_gapRealStep_inv_map [NeZero q] {z : Option (Fin k) → ZMod q}
    {s : GapSt k q × Bool} (hs : GapConsistent z s.1.tab) (ℓ : ZMod q) :
    ((withBadFlag (gapRealStep z) (GapPrim.inv ℓ)).run s).map
        (fun y => (MvPolynomial.eval z y.1, gapRep z y.2.1.tab)) =
      (RandomPermutation.answer (.inverse ℓ)).run (gapRep z s.1.tab) :=
  withBadFlag_map_state (gapRealStep z) (GapPrim.inv ℓ) s (MvPolynomial.eval z) (gapRep z ·.tab)
    (gapRealStep_inv_map hs ℓ)

private theorem gapInv_bind_eq [NeZero q] {B B' : Type} (z : Option (Fin k) → ZMod q)
    (ℓ : ZMod q) (s : GapSt k q × Bool) (hs : GapConsistent z s.1.tab)
    (f : GapPoly k q × (GapSt k q × Bool) → PMF (B × (GapSt k q × Bool)))
    (f' : ZMod q × List (ZMod q × ZMod q) → PMF (B' × List (ZMod q × ZMod q))) (ψ : B → B')
    (hf : ∀ P s₁, GapConsistent z s₁.1.tab →
      (f (P, s₁)).map (fun x => (ψ x.1, gapRep z x.2.1.tab)) =
        f' (MvPolynomial.eval z P, gapRep z s₁.1.tab)) :
    (((withBadFlag (gapRealStep z) (GapPrim.inv ℓ)).run s).bind f).map
        (fun x => (ψ x.1, gapRep z x.2.1.tab)) =
      ((RandomPermutation.answer (.inverse ℓ)).run (gapRep z s.1.tab)).bind f' :=
  map_bind_eq_of_step (MvPolynomial.eval z) ψ
    (fun st : GapSt k q × Bool => gapRep z st.1.tab)
    (fun st : GapSt k q × Bool => GapConsistent z st.1.tab)
    (withBadFlag_gapRealStep_inv_map hs ℓ) (gapConsistent_withBadFlag z (.inv ℓ) s hs) _ _ hf

/-- One-query simulation equivalence between `gapRealStep z` and `RandomPermutation.answer`. -/
theorem gapRealStep_query_map [NeZero q] (z : Option (Fin k) → ZMod q)
    (query : OmGapDhQuery q (ZMod q)) (s : GapSt k q × Bool) (hs : GapConsistent z s.1.tab) :
    ((OracleComp.interpret (withBadFlag (gapRealStep z)) (gapToPrim query)).run s).map
        (fun ⟨a, st, _⟩ => (a, gapRep z st.tab)) =
      (OracleComp.interpret RandomPermutation.answer (gapToPerm (z none) query)).run
        (gapRep z s.1.tab) := by
  let r (st : GapSt k q × Bool) := gapRep z st.1.tab
  cases query with
  | group gq =>
    cases gq with
    | label β =>
      simpa only [gapToPrim, gapToPerm, OracleComp.interpret_query, MvPolynomial.eval_C] using
        withBadFlag_gapRealStep_fwd_map hs (MvPolynomial.C β)
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      simp only [gapToPrim, gapToPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure]
      refine gapInv_bind_eq z ℓ₁ s hs _ _ id fun P₁ s₁ hs₁ =>
        gapInv_bind_eq z ℓ₂ s₁ hs₁ _ _ id fun P₂ s₂ hs₂ =>
        map_bind_eq_of_step id id r (fun _ => True) ?_ (fun _ _ _ => trivial) _ _
          fun _ _ _ => by simp only [PMF.pure_map, id]
      have hev : MvPolynomial.eval z (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) =
          c₁ * MvPolynomial.eval z P₁ + c₂ * MvPolynomial.eval z P₂ := by simp
      exact hev ▸ withBadFlag_gapRealStep_fwd_map hs₂
        (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂)
  | ddh ℓ₁ ℓ₂ ℓ₃ =>
    simp only [gapToPrim, gapToPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact gapInv_bind_eq z ℓ₁ s hs _ _ id fun P₁ s₁ hs₁ =>
      gapInv_bind_eq z ℓ₂ s₁ hs₁ _ _ id fun P₂ s₂ hs₂ =>
      gapInv_bind_eq z ℓ₃ s₂ hs₂ _ _ id fun P₃ s₃ _ => by
        simp [StateT.run, withBadFlag, gapRealStep, pmf_norm]
  | dhEval ℓ =>
    simp only [gapToPrim, gapToPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact gapInv_bind_eq z ℓ s hs _ _ id fun P s₁ hs₁ =>
      map_bind_eq_of_step id id r (fun _ => True)
        (withBadFlag_map_state (gapRealStep z) (GapPrim.dhMul P) s₁ id (gapRep z ·.tab)
          (gapRealStep_dhMul_map hs₁ P))
        (fun _ _ _ => trivial) _ _ fun _ _ _ => by simp only [PMF.pure_map, id]

/-- Full-program simulation equivalence between `gapRealStep z` and `RandomPermutation.answer`. -/
theorem gapReal_eq_lazy [NeZero q] {qD : ℕ} (z : Option (Fin k) → ZMod q)
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    ((OracleComp.interpret (withBadFlag (gapRealStep z)) (gapPrimGame D)).run
        (⟨[], [], []⟩, false)).map
        (fun ⟨out, st, _⟩ => (out.map fun f r => ((f r).1, MvPolynomial.eval z (f r).2),
          gapRep z st.tab)) =
      (OracleComp.interpret RandomPermutation.answer (gapPermGame z D)).run [] := by
  let r (st : GapSt k q × Bool) := gapRep z st.1.tab
  let I (st : GapSt k q × Bool) : Prop := GapConsistent z st.1.tab
  let ψ (o : Option (Fin (qD + 1) → Fin k × GapPoly k q)) :=
    o.map fun f r => ((f r).1, MvPolynomial.eval z (f r).2)
  have hinv {α : Type} (p : OracleComp (GapPrimSpec k q) α) s (hs : I s) :=
    OracleComp.run_interpret_invariant _ I (gapConsistent_withBadFlag z) p s hs
  simp only [gapPrimGame, gapPermGame, interp_norm, Probability.PMF.monad_bind_eq_bind]
  refine map_bind_eq_of_step (fun (t : Option (Option (Fin k)) → ZMod q) o => id (t o)) ψ r I
    (map_run_tabulateM _ _ _ _ id rfl r I (gapConsistent_withBadFlag z)
      (fun o s hs => by simpa [OracleComp.interpret_query, eval_gapStartKey] using
        withBadFlag_gapRealStep_fwd_map hs (gapStartKey o))
      _ (⟨[], [], []⟩, false) RandomPermutation.isPartialBijection_nil)
    (hinv _ _ RandomPermutation.isPartialBijection_nil) _ _ fun u s₁ hs₁ =>
    map_bind_eq_of_step id ψ r I (by
      rw [OracleComp.interpret_interpret, OracleComp.interpret_interpret]
      exact OracleComp.run_interpret_map_state_of_invariant _ _ r I
        (fun q => hinv (gapToPrim q)) (gapRealStep_query_map z)
        (D (u none) (u (some none)) fun i => u (some (some i))) s₁ hs₁)
      (hinv _ s₁ hs₁) _ _ fun out s₂ hs₂ => ?_
  cases out with
  | none => simp [ψ, interp_norm, pmf_norm]
  | some f =>
    dsimp only [id_eq]
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    exact map_bind_eq_of_step (fun (t : Fin (qD + 1) → GapPoly k q) r => MvPolynomial.eval z (t r))
      ψ r I
      (map_run_tabulateM (R := GapPoly k q) (R' := ZMod q) (withBadFlag (gapRealStep z))
        RandomPermutation.answer
        (fun j => OracleComp.query (spec := GapPrimSpec k q) (.inv (f j).2))
        (fun j => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
          (.inverse (f j).2))
        (MvPolynomial.eval z) (by simp) r I (gapConsistent_withBadFlag z)
        (fun j s hs => by simpa [OracleComp.interpret_query] using
          withBadFlag_gapRealStep_inv_map hs (f j).2) _ s₂ hs₂)
      (hinv _ s₂ hs₂) _ _ fun _ _ _ => by simp [ψ, pmf_norm]

public theorem detGapGame_eq_real [NeZero q] {qD : ℕ}
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    detGapGame k qD D =
      (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
        ((OracleComp.interpret (withBadFlag (gapRealStep z)) (gapPrimGame D)).run
          (⟨[], [], []⟩, false)).bind fun r =>
            PMF.pure (truncWin z (r.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2))) := by
  unfold detGapGame
  pmf_swap with z
  have hlazy := RandomPermutation.uniform_interpret_eq_lazy (gapPermGame z D)
  simp_rw [interpret_evalPerm_gapPermGame] at hlazy
  have hmap := congrArg (PMF.map Prod.fst) (gapReal_eq_lazy z D)
  simp only [PMF.map_comp, Function.comp_def] at hmap
  have heq := hlazy.trans hmap.symm
  simpa only [pmf_norm] using congrArg (·.bind fun out => PMF.pure (truncWin z out)) heq

end GapDhSymbolic

end Internal

end Cslib.Crypto.Models.GGMOneMore
