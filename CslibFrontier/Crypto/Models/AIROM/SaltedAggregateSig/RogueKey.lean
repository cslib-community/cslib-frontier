/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime

/-!
# Rogue-Key and Duplicate-Entry Necessity Counterexamples for Aggregate Signatures

Demonstrates why both safeguards in `SaltedAggregateSig` are strictly necessary:

1. **Omitting public-key domain separation (`H (a, m)` instead of `H (a, (pk, m))`):** Even when
   duplicate `(pk, m)` entries are forbidden (`items.Nodup`) and arbitrarily large public salts are
   used, a zero-advice (`S = 0`), zero-RO-query (`T = 0`), zero-signing-query adversary chooses the
   rogue key `pk2 = -pk1` and outputs `[(pk1, m0), (-pk1, m0)]` with `sig = (a, 0)`. Whenever
   `pk1 != -pk1` (e.g., odd characteristic with `g1 != 0`), the entries are pairwise distinct and
   the raw aggregate verification equation holds identically (`rawAggVerify_rogueKey`), breaking
   `rawAggKoaGame` with exact probability `1` (`succProbability_rogueKeyAdversary_eq_one`).
2. **Omitting entry distinctness (`items.Nodup`) even with `(pk, m)` domain separation:**
   In characteristic `2`, `[(pk1, m0), (pk1, m0)]` with `sig = (a, 0)` passes unchecked
   verification identically on any unqueried message `m0` (`uncheckedAggVerify_dup_charTwo`), and
   in any characteristic doubling a single valid signature forges the repeated-entry aggregate
   `[(pk1, m0), (pk1, m0)]` (`uncheckedAggVerify_dup_malleability`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAggregateSig.rawAggVerify`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.rawAggKoaExp`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.rawAggKoaGame`: unsafeguarded aggregate verification and
  key-only forgery game omitting `pk` from the random-oracle input `H (a, m)`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.rogueKeyAdversary`: zero-advice, zero-RO-query rogue-key
  forger outputting `[(c.pk, m0), (-c.pk, m0)]` with `(c.salt, 0)`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.uncheckedAggVerify`: `(pk, m)`-domain-separated aggregate
  verification omitting `items.Nodup`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.rawAggVerify_rogueKey`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_rogueKeyAdversary`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_rogueKeyAdversary_eq_one`: exact
  probability-`1` rogue-key break when `pk` is omitted from `H`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.uncheckedAggVerify_dup_charTwo`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.uncheckedAggVerify_dup_malleability`: duplicate-entry
  forgery and malleability when `items.Nodup` is omitted.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Rogue-Key Break Without `(pk, m)` Domain Separation -/

section RogueKeyHelpers

/-- Query `H (a, e.msg)` for every entry `e` in `items` in the raw (no-`pk`-binding) model. -/
@[expose] public def rawAggQueryList {G₀ G₁ Salt M : Type} (a : Salt) :
    List (SaltedAggEntry G₁ M) →
      ProbOracleComp (fun _ : Salt × M => G₀) (List (SaltedAggEntry G₁ M × G₀))
  | [] => pure []
  | e :: rest => do
    let h ← ProbOracleComp.query (a, e.msg)
    let hs ← rawAggQueryList a rest
    return (e, h) :: hs

/-- Zero-advice (`S = 0`), zero-RO-query (`T = 0`) rogue-key adversary against `rawAggKoaGame`:
given challenge `(pk1, a)`, chooses rogue key `-pk1` and outputs `[(pk1, m0), (-pk1, m0)]` with
zero signature `(a, 0)`. -/
public def rogueKeyAdversary {G₀ G₁ Salt M : Type} [Zero G₀] [Neg G₁] (m0 : M) :
    AIROMAdversary (Salt × M) G₀ 0 (SaltedAggKoaChallenge G₁ Salt)
      (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀) where
  preprocess _ := Fin.elim0
  online _ c := pure ([⟨c.pk, m0⟩, ⟨-c.pk, m0⟩], ⟨c.salt, 0⟩)

/-- `rogueKeyAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_rogueKeyAdversary {G₀ G₁ Salt M : Type} [Zero G₀] [Neg G₁]
    (m0 : M) :
    (rogueKeyAdversary (G₀ := G₀) (G₁ := G₁) (Salt := Salt) m0).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

end RogueKeyHelpers

section RogueKey

variable {F G₀ G₁ Gₜ Salt M : Type}
  [CommSemiring F]
  [AddCommMonoid G₀] [Module F G₀]
  [AddCommMonoid G₁] [Module F G₁]
  [AddCommMonoid Gₜ] [Module F Gₜ]

/-- Raw aggregate verification omitting `pk` from the hash input (`H (a, e.msg)` instead of
`H (a, e)`), while still enforcing `items.Nodup` and `sig.salt = a`. -/
@[expose] public def rawAggVerify [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀) (a : Salt)
    (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) : Bool :=
  decide (items.Nodup ∧ sig.salt = a ∧
    pair sig.elem g₁ = (items.map fun e => pair (H (a, e.msg)) e.pk).sum)

/-- Key-only (`EUF-KOA`) aggregate forgery experiment for the raw scheme omitting `pk` from `H`,
with max aggregate size `maxAgg` and `items.Nodup` still enforced. -/
@[expose] public noncomputable def rawAggKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (B : SaltedAggKoaChallenge G₁ Salt →
      ProbOracleComp (fun _ : Salt × M => G₀)
        (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀)) :
    ProbOracleComp (fun _ : Salt × M => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk₁ := (sk : F) • g₁
  let (items, sig) ← B ⟨pk₁, a⟩
  if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a ∧
      (saltedAggFindTarget pk₁ [] items).isSome then
    let hs ← rawAggQueryList a items
    return decide (pair sig.elem g₁ = (hs.map fun (e, h) => pair h e.pk).sum)
  else return false

/-- `AI-ROM` key-only aggregate forgery game for the raw scheme omitting `pk` from `H`. -/
@[expose] public noncomputable def rawAggKoaGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (maxAgg : ℕ)
    (A : AIROMAdversary (Salt × M) G₀ S (SaltedAggKoaChallenge G₁ Salt)
      (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀)) : Game :=
  airomGame (rawAggKoaExp pair g₁ maxAgg) A

section RogueKeyBreak

variable {F G₀ G₁ Gₜ Salt M : Type}
  [CommSemiring F]
  [AddCommMonoid G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- **Algebraic Rogue-Key Verification Witness.** Whenever `pk1 != -pk1`, the zero signature
`(a, 0)` passes `rawAggVerify` on `[(pk1, m0), (-pk1, m0)]` for every oracle `H` and salt `a`. -/
public theorem rawAggVerify_rogueKey [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀)
    (a : Salt) (pk₁ : G₁) (m0 : M) (hne : pk₁ ≠ -pk₁) :
    rawAggVerify pair g₁ H a [⟨pk₁, m0⟩, ⟨-pk₁, m0⟩] ⟨a, 0⟩ = true := by
  simp [rawAggVerify, hne]

/-- **Exact Probability-1 Rogue-Key Break.** Omitting `pk` from `H` allows the zero-advice,
zero-RO-query adversary `rogueKeyAdversary` to win `rawAggKoaGame` with exact probability `1`
for any salt space `Salt` and any `2 <= maxAgg`, whenever every nonzero key satisfies
`sk * g1 != -(sk * g1)`. -/
public theorem succProbability_rogueKeyAdversary_eq_one [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G₁]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) {maxAgg : ℕ} (hmax : 2 ≤ maxAgg)
    (hne : ∀ sk : Fˣ, (sk : F) • g₁ ≠ -((sk : F) • g₁)) (m0 : M) :
    Game.succProbability (rawAggKoaGame (Salt := Salt) pair g₁ maxAgg
      (rogueKeyAdversary (G₁ := G₁) m0)) = 1 := by
  have hgame : rawAggKoaGame (Salt := Salt) pair g₁ maxAgg
      (rogueKeyAdversary (G₁ := G₁) m0) = PMF.pure true := by
    unfold rawAggKoaGame airomGame rawAggKoaExp rogueKeyAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    have hnodup : ([⟨(sk : F) • g₁, m0⟩, ⟨-((sk : F) • g₁), m0⟩] :
        List (SaltedAggEntry G₁ M)).Nodup := by
      simp [hne sk]
    have hcond : ([⟨(sk : F) • g₁, m0⟩, ⟨-((sk : F) • g₁), m0⟩] :
        List (SaltedAggEntry G₁ M)).length ≤ maxAgg ∧
        ([⟨(sk : F) • g₁, m0⟩, ⟨-((sk : F) • g₁), m0⟩] :
          List (SaltedAggEntry G₁ M)).Nodup ∧
        True ∧
        (saltedAggFindTarget ((sk : F) • g₁) []
          [⟨(sk : F) • g₁, m0⟩, ⟨-((sk : F) • g₁), m0⟩]).isSome :=
      ⟨by simpa using hmax, hnodup, trivial, by simp [saltedAggFindTarget]⟩
    rw [ite_eq_left hcond]
    simp only [rawAggQueryList, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_zero,
      LinearMap.zero_apply, map_neg, add_neg_cancel, decide_true]
  rw [hgame]
  simp [Game.succProbability]

end RogueKeyBreak

/-! ### Duplicate-Entry Break Without `items.Nodup` -/

/-- `(pk, m)`-domain-separated aggregate verification omitting the `items.Nodup` check. -/
@[expose] public def uncheckedAggVerify [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × SaltedAggEntry G₁ M → G₀)
    (a : Salt) (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) : Bool :=
  decide (sig.salt = a ∧ pair sig.elem g₁ = (items.map fun e => pair (H (a, e)) e.pk).sum)

/-- **Characteristic-2 Duplicate-Entry Forgery Witness.** Even with `(pk, m)` domain separation,
omitting `items.Nodup` lets the zero signature `(a, 0)` verify on `[(pk1, m0), (pk1, m0)]` for
every oracle `H`, public key `pk1`, and unqueried message `m0` whenever `CharP F 2`. -/
public theorem uncheckedAggVerify_dup_charTwo [DecidableEq Salt] [DecidableEq Gₜ] [CharP F 2]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × SaltedAggEntry G₁ M → G₀)
    (a : Salt) (pk₁ : G₁) (m0 : M) :
    uncheckedAggVerify pair g₁ H a [⟨pk₁, m0⟩, ⟨pk₁, m0⟩] ⟨a, 0⟩ = true := by
  simp only [uncheckedAggVerify, decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_zero, LinearMap.zero_apply, true_and]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsum : pair (H (a, ⟨pk₁, m0⟩)) pk₁ + pair (H (a, ⟨pk₁, m0⟩)) pk₁ =
      (2 : F) • pair (H (a, ⟨pk₁, m0⟩)) pk₁ := by rw [two_smul]
  rw [hsum, h2, zero_smul]

/-- **Duplicate-Entry Malleability Witness.** In any characteristic, omitting `items.Nodup` lets a
single verified signature `sig1` on `[e]` be doubled to `(a, sig1.elem + sig1.elem)` verifying on
`[e, e]`. -/
public theorem uncheckedAggVerify_dup_malleability [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt) (e : SaltedAggEntry G₁ M)
    (sig₁ : SaltedAggSig Salt G₀) (h₁ : saltedAggVerify pair g₁ H a [e] sig₁ = true) :
    uncheckedAggVerify pair g₁ H a [e, e] ⟨a, sig₁.elem + sig₁.elem⟩ = true := by
  simp only [saltedAggVerify, decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h₁
  rcases h₁ with ⟨_, _, hpair⟩
  simp only [uncheckedAggVerify, decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_add, LinearMap.add_apply, hpair, true_and]

end RogueKey

/-! ### Closed Concrete Rogue-Key Witness -/

/- Closed concrete rogue-key break on `ZMod 17` with `Salt = BitString 12`, `S = 0`, `T = 0`,
`maxAgg = 2`: omitting `pk` from `H` breaks `rawAggKoaGame` with exact probability `1`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    Game.succProbability (rawAggKoaGame (F := ZMod 17) (Salt := BitString 12) (M := Unit)
      (LinearMap.mul (ZMod 17) (ZMod 17)) (1 : ZMod 17) 2
      (rogueKeyAdversary (G₁ := ZMod 17) ())) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine succProbability_rogueKeyAdversary_eq_one (F := ZMod 17) (Salt := BitString 12)
    (LinearMap.mul (ZMod 17) (ZMod 17)) (1 : ZMod 17) le_rfl (fun sk heq => ?_) ()
  have h' : (sk : ZMod 17) = -(sk : ZMod 17) := by simpa [smul_eq_mul] using heq
  have h1 : (sk : ZMod 17) + (sk : ZMod 17) = 0 := by
    calc (sk : ZMod 17) + (sk : ZMod 17) = -(sk : ZMod 17) + (sk : ZMod 17) := by rw [← h']
      _ = 0 := neg_add_cancel _
  have h2 : (2 : ZMod 17) * (sk : ZMod 17) = 0 := (two_mul (sk : ZMod 17)).trans h1
  have h2ne : (2 : ZMod 17) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod 17) = ((2 : ℕ) : ZMod 17) by norm_num, ZMod.natCast_eq_zero_iff]
    omega
  exact sk.ne_zero ((mul_eq_zero.mp h2).resolve_left h2ne)

end Cslib.Crypto.AIROM.SaltedAggregateSig
