/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.PartialBlindness
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind

/-!
# Unsalted Separation, Tag-Isolation Necessity, and Concrete Tag Family

This module establishes two sharp necessity witnesses and one concrete finite-group instantiation
for salted partially blind signatures:

1. **Unsalted vs. Salted Separation (`Salt = Unit` vs. `Salt = BitString 16`)**:
   Without a per-key public salt, whenever `|PK -> G| <= 2 ^ S`, an offline preprocessing adversary
   precomputes `(f pk info0).symm (H <(), info0, m0>)` for every `pk` and forges both OMUF and KOA
   with exact probability `1` using `0` online random-oracle queries and `0` signing queries. In
   contrast, with `Salt = BitString 16`, every `(8, 0)`-`AI-ROM` adversary achieves probability
   strictly below `1 / 8`.
2. **Tag-Isolation Necessity (Cross-Tag Forgery Attack)**:
   If two distinct public info tags `info0 != info1` share the same group automorphism
   (`forall pk, f pk info0 = f pk info1`), then a deterministic `1`-RO-query, `1`-signing-query
   adversary with zero advice breaks tag-isolated OMUF with exact probability `1` for every `Salt`
   and every `q >= 1`: it hashes `<a, info1, m0>`, queries the blind signer on tag `info0`, and
   outputs the resulting preimage as an unissued forgery under tag `info1`.
3. **Concrete Nontrivial Tag-Isolated Family (`ZMod 7`)**:
   `zmod7TagFamily : Unit -> Bool -> (ZMod 7 ~+ ZMod 7)` maps `false` to the identity and `true` to
   multiplication by `2` (inverse multiplication by `4`), separating the two tag automorphisms and
   satisfying exact blind-signing correctness and unconditional partial blindness.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Forgery Attacks and Salted Separation -/

/-- Zero-RO-query OMUF preprocessing adversary against unsalted (`Salt = Unit`) partially blind
signatures: whenever `|PK -> G| <= 2 ^ S`, `preprocess H` stores
`pk |-> (f pk info0).symm (H <(), info0, m0>)` and `online` outputs the precomputed forgery. -/
public noncomputable def unsaltedPbsForgeAdversary {PK Info M G State : Type}
    [Fintype PK] [DecidableEq PK] [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    SaltedPBSAdversary PK Unit Info M G State S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe _ hS fun pk => (f pk info₀).symm (H ⟨(), info₀, m₀⟩)
  online σ c :=
    pure (.forge info₀
      [⟨m₀, ⟨(), info₀, Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.pk⟩⟩])

/-- Zero-RO-query KOA preprocessing adversary against unsalted (`Salt = Unit`) partially blind
signatures. -/
public noncomputable def unsaltedPbsKoaForgeAdversary {PK Info M G : Type}
    [Fintype PK] [DecidableEq PK] [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    SaltedPBSKoaAdversary PK Unit Info M G S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe _ hS fun pk => (f pk info₀).symm (H ⟨(), info₀, m₀⟩)
  online σ c :=
    pure ⟨info₀, m₀, ⟨(), info₀, Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.1⟩⟩

/-- `unsaltedPbsForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPbsForgeAdversary {PK Info M G State : Type}
    [Fintype PK] [DecidableEq PK] [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    (unsaltedPbsForgeAdversary (State := State) f info₀ m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedPbsKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPbsKoaForgeAdversary {PK Info M G : Type}
    [Fintype PK] [DecidableEq PK] [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    (unsaltedPbsKoaForgeAdversary f info₀ m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted OMUF Forgery Break.** Without salt (`Salt = Unit`), whenever `|PK -> G| <= 2 ^ S`,
`unsaltedPbsForgeAdversary` wins tag-isolated OMUF with exact probability `1` for every `q`. -/
public theorem succProbability_unsaltedPbsForgeAdversary_eq_one {PK Info M G State : Type}
    [Fintype PK] [Nonempty PK] [DecidableEq PK]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (q : ℕ) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    Game.succProbability (saltedPbsOmufGame (Salt := Unit) f q
      (unsaltedPbsForgeAdversary (State := State) f info₀ m₀ hS)) = 1 := by
  have hgame : saltedPbsOmufGame (Salt := Unit) f q
      (unsaltedPbsForgeAdversary (State := State) f info₀ m₀ hS) = PMF.pure true := by
    unfold saltedPbsOmufGame airomGame saltedPbsOmufExperiment unsaltedPbsForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedPbsOmufLoop]
    simp only [pure_bind, List.length_cons, List.length_nil, List.count_nil,
      List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_self, ↓reduceIte, run_saltedPbsVerifyItems, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (PK → G) hS).injective]
    simp [saltedPbsSigMatches]
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted KOA Forgery Break.** Without salt (`Salt = Unit`), whenever `|PK -> G| <= 2 ^ S`,
`unsaltedPbsKoaForgeAdversary` breaks key-only unforgeability with exact probability `1`. -/
public theorem succProbability_unsaltedPbsKoaForgeAdversary_eq_one {PK Info M G : Type}
    [Fintype PK] [Nonempty PK] [DecidableEq PK]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (info₀ : Info) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    Game.succProbability (saltedPbsKoaGame (Salt := Unit) f
      (unsaltedPbsKoaForgeAdversary f info₀ m₀ hS)) = 1 := by
  have hgame : saltedPbsKoaGame (Salt := Unit) f
      (unsaltedPbsKoaForgeAdversary f info₀ m₀ hS) = PMF.pure true := by
    unfold saltedPbsKoaGame airomGame saltedPbsKoaExperiment unsaltedPbsKoaForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (PK → G) hS).injective]
    simp [saltedPbsSigMatches]
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Separation Witness.** For every tag-indexed automorphism family
`f : Unit -> Bool -> (BitString 8 ~+ BitString 8)` with `M = BitString 8`, `S = 8`, `q = 1`, and
`T = 0` online RO queries: unsalted (`Salt = Unit`) OMUF is broken with probability `1` by
`unsaltedPbsForgeAdversary`, whereas every `(8, 0)`-`AI-ROM` adversary with `Salt = BitString 16`
has OMUF probability strictly below `1 / 8`. -/
public theorem salted_vs_unsalted_pbs_separation
    (f : Unit → Bool → (BitString 8 ≃+ BitString 8)) :
    (∃ (hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8),
      (unsaltedPbsForgeAdversary (M := BitString 8) (State := Unit) f false
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedPbsOmufGame (Salt := Unit) f 1
        (unsaltedPbsForgeAdversary (M := BitString 8) (State := Unit) f false
          (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedPBSAdversary Unit (BitString 16) Bool (BitString 8) (BitString 8) State 8),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedPbsOmufGame f 1 A) : ℝ) < 1 / 8) := by
  constructor
  · have hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8 := by simp [BitString]
    exact ⟨hS, isQueryBounded_unsaltedPbsForgeAdversary f false (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedPbsForgeAdversary_eq_one f 1 false (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have h := airom_saltedPbsOmuf_le_two_of_omInv_le (q := 1) (T := 0) (P := 24) (slack := 4)
      (eps_inv := 0) f A hA (by norm_num) (by norm_num) fun O σ => by simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hG : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hG, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Tag-Isolation Necessity: Cross-Tag Forgery Attack -/

/-- Online `1`-RO-query, `1`-signing-query cross-tag attacker: queries `y <- H <salt, info1, m0>`,
asks the blind signing oracle for a preimage of `y` under tag `info0`, and submits the returned
preimage as a forgery under tag `info1`. -/
@[expose] public noncomputable def crossTagForgeOnline {PK Salt Info M G : Type}
    (info₀ info₁ : Info) (m₀ : M) : SaltedPBSOnline PK Salt Info M G Unit :=
  fun c =>
    match c.reply with
    | none => do
      let y ← ProbOracleComp.query ⟨c.salt, info₁, m₀⟩
      return .sign info₀ y ()
    | some (_, x) =>
      return .forge info₁ [⟨m₀, ⟨c.salt, info₁, x⟩⟩]

/-- Zero-advice `AI-ROM` adversary wrapping `crossTagForgeOnline`. -/
@[expose] public noncomputable def crossTagForgeAdversary {PK Salt Info M G : Type}
    (info₀ info₁ : Info) (m₀ : M) (S : ℕ) :
    SaltedPBSAdversary PK Salt Info M G Unit S where
  preprocess _ _ := false
  online _ := crossTagForgeOnline info₀ info₁ m₀

/-- `crossTagForgeAdversary` makes at most `1` online random-oracle query per round. -/
@[simp] public theorem isQueryBounded_crossTagForgeAdversary {PK Salt Info M G : Type}
    (info₀ info₁ : Info) (m₀ : M) (S : ℕ) :
    (crossTagForgeAdversary (PK := PK) (Salt := Salt) (G := G) info₀ info₁ m₀ S).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    unfold crossTagForgeAdversary crossTagForgeOnline
    cases h : c.reply with
    | none =>
      dsimp only
      rw [h]
      exact (IsQueryBounded.query (spec := fun _ : SaltedPBSDomain Salt Info M => G)
        ⟨c.salt, info₁, m₀⟩).bind (m := 0) fun _ => .pure _ 0
    | some _ =>
      dsimp only
      rw [h]
      exact .pure _ 1

/-- **Tag-Isolation Necessity (Cross-Tag Forgery Break).** Whenever two distinct public info tags
`info0 != info1` share the same group automorphism (`forall pk, f pk info0 = f pk info1`), the
zero-advice `1`-query adversary `crossTagForgeAdversary` wins tag-isolated OMUF with exact
probability `1` for every `Salt`, every `S`, and every `q >= 1`. -/
public theorem succProbability_crossTagForgeAdversary_eq_one {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) {info₀ info₁ : Info} (hne : info₀ ≠ info₁)
    (hshare : ∀ pk, f pk info₀ = f pk info₁) (m₀ : M) {q : ℕ} (hq : 1 ≤ q) (S : ℕ) :
    Game.succProbability (saltedPbsOmufGame (Salt := Salt) f q
      (crossTagForgeAdversary info₀ info₁ m₀ S)) = 1 := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hgame : saltedPbsOmufGame (Salt := Salt) f (q' + 1)
      (crossTagForgeAdversary info₀ info₁ m₀ S) = PMF.pure true := by
    unfold saltedPbsOmufGame airomGame saltedPbsOmufExperiment crossTagForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedPbsOmufLoop]
    simp only [crossTagForgeOnline, run_bind, run_query, run_pure, pure_bind]
    rw [saltedPbsOmufLoop]
    simp [crossTagForgeOnline, hne, hshare pk, run_saltedPbsVerifyItems, saltedPbsSigMatches]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Nontrivial Tag-Isolated Family (`ZMod 7`) -/

/-- Concrete tag-isolated additive automorphism family on `ZMod 7`: tag `false` applies the
identity and tag `true` multiplies by `2` (inverse multiplication by `4`). -/
@[expose] public def zmod7TagFamily : Unit → Bool → (ZMod 7 ≃+ ZMod 7)
  | _, false => AddEquiv.refl (ZMod 7)
  | _, true =>
    { toFun := fun x => 2 * x
      invFun := fun x => 4 * x
      left_inv := fun x => by
        have h42 : (4 * 2 : ZMod 7) = 1 := by decide
        calc 4 * (2 * x) = (4 * 2 : ZMod 7) * x := by ring
          _ = 1 * x := by rw [h42]
          _ = x := one_mul x
      right_inv := fun x => by
        have h24 : (2 * 4 : ZMod 7) = 1 := by decide
        calc 2 * (4 * x) = (2 * 4 : ZMod 7) * x := by ring
          _ = 1 * x := by rw [h24]
          _ = x := one_mul x
      map_add' := fun x y => mul_add 2 x y }

/-- The two tag automorphisms in `zmod7TagFamily` are distinct. -/
public theorem zmod7TagFamily_distinct :
    zmod7TagFamily () false ≠ zmod7TagFamily () true := by
  intro heq
  have h1 : (zmod7TagFamily () false) (1 : ZMod 7) = (zmod7TagFamily () true) (1 : ZMod 7) :=
    congrArg (fun e : ZMod 7 ≃+ ZMod 7 => e 1) heq
  revert h1
  decide

/-- Closed sanity witness combining exact correctness, unconditional equal-`info` partial
blindness, and distinct-`info` advantage-`1` refutation on `zmod7TagFamily`. -/
private example (H : SaltedPBSDomain (BitString 8) Bool (BitString 4) → ZMod 7)
    (a : BitString 8) (info : Bool) (m : BitString 4) (r : ZMod 7) :
    saltedPbsVerify (fun p i x => zmod7TagFamily p i x) H () a info m
      (saltedPbsUnblind a info
        (saltedPbsBlindSign zmod7TagFamily () info
          (saltedPbsBlind (fun p i x => zmod7TagFamily p i x) H () a info m r)) r) = true ∧
    Game.advantage
      (saltedPbsPartialBlindnessGame (PK := Unit) (Salt := BitString 8) (Info := Bool)
        (M := BitString 4) (G := ZMod 7) (S := 0) zmod7TagFamily false false
        (fun _ => false) (fun _ => true) (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner zmod7TagFamily pk)
        (fun _ _ _ _ => diffInfoDistinguisher false) false)
      (saltedPbsPartialBlindnessGame (PK := Unit) (Salt := BitString 8) (Info := Bool)
        (M := BitString 4) (G := ZMod 7) (S := 0) zmod7TagFamily false false
        (fun _ => false) (fun _ => true) (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner zmod7TagFamily pk)
        (fun _ _ _ _ => diffInfoDistinguisher false) true) = 0 ∧
    Game.advantage
      (saltedPbsPartialBlindnessGame (PK := Unit) (Salt := BitString 8) (Info := Bool)
        (M := BitString 4) (G := ZMod 7) (S := 0) zmod7TagFamily false true
        (fun _ => false) (fun _ => false) (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner zmod7TagFamily pk)
        (fun _ _ _ _ => diffInfoDistinguisher false) false)
      (saltedPbsPartialBlindnessGame (PK := Unit) (Salt := BitString 8) (Info := Bool)
        (M := BitString 4) (G := ZMod 7) (S := 0) zmod7TagFamily false true
        (fun _ => false) (fun _ => false) (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner zmod7TagFamily pk)
        (fun _ _ _ _ => diffInfoDistinguisher false) true) = 1 :=
  ⟨saltedPbsVerify_unblind_blindSign_blind zmod7TagFamily H () a info m r,
    advantage_saltedPbsPartialBlindnessGame_eq_zero zmod7TagFamily false _ _ _ _ _,
    advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one zmod7TagFamily
      Bool.false_ne_true _ _⟩

end Cslib.Crypto.AIROM.SaltedPartBlindSig
