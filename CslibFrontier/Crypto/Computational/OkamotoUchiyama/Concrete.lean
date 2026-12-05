/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OkamotoUchiyama
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security, Rerandomization Hiding, and 1-Query IND-CCA2 Attack for Okamoto–Uchiyama

Resource-indexed concrete security guarantees (`Game.IndistinguishableWithin`, `Game.SuccWithin`)
and an explicit `1`-query IND-CCA2 homomorphic-malleability attack for
`CslibFrontier/Crypto/Computational/OkamotoUchiyama.lean`:

1. **Additive/scalar homomorphic consistency**: deterministic ciphertexts `enc` and subgroup
   ciphertexts `encSubgroup` decrypt additively (`dec_mul_enc`, `dec_of_mem_support_encSubgroup`,
   `succWithin_ouSubgroupAddMismatch_zero`, `succWithin_ouSubgroupPowMismatch_zero`) and induce
   `0`-error homomorphic decryption equivalence (`indistinguishableWithin_ouAddDecGame`).
2. **Subgroup-hiding rerandomization (`0` error)**: `rerandSubgroup` invariance hides both fresh
   vs. rerandomized ciphertexts (`indistinguishableWithin_ouRerandGame`) and distinct initial
   subgroup randomness `u₀` vs. `u₁` (`indistinguishableWithin_ouRerandFixedGame`) with exact
   advantage `0`, while preserving the encrypted plaintext (`dec_of_mem_support_rerandSubgroup`).
3. **1-query IND-CCA2 homomorphic-malleability attack**: given challenge ciphertext
   `c* = enc p q g h m_b r` (or `c* ← encSubgroup`), `ouMaulCCAAdversary` queries the
   challenge-excluding decryption oracle once on `c* * enc p q g h 1 0`, recovers
   `(m_b : ZMod p) + 1`, and distinguishes `m₀ ≠ m₁` (`mod p`) with exact advantage `1`, refuting
   `Game.IndistinguishableWithin` below `1` over any `Within` predicate admitting the `1`-query
   adversary (`isQueryBounded_ouMaulCCAAdversary`, `not_indistinguishableWithin_ouCCAGame`,
   `not_indistinguishableWithin_ouSubgroupCCAGame`).

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.ouAddDecGame`, `Cslib.Crypto.OkamotoUchiyama.ouDirectDecGame`,
  `Cslib.Crypto.OkamotoUchiyama.ouSubgroupAddMismatchGame`,
  `Cslib.Crypto.OkamotoUchiyama.ouSubgroupPowMismatchGame`: concrete homomorphic decryption
  equivalence and consistency games.
* `Cslib.Crypto.OkamotoUchiyama.ouRerandFreshGame`,
  `Cslib.Crypto.OkamotoUchiyama.ouRerandTwiceGame`,
  `Cslib.Crypto.OkamotoUchiyama.ouRerandFixedGame`: concrete subgroup rerandomization hiding
  games.
* `Cslib.Crypto.OkamotoUchiyama.OUDecSpec`, `Cslib.Crypto.OkamotoUchiyama.ouCCADecOracle`,
  `Cslib.Crypto.OkamotoUchiyama.ouCCAGameWith`, `Cslib.Crypto.OkamotoUchiyama.ouSubgroupCCAGame`,
  `Cslib.Crypto.OkamotoUchiyama.ouMaulCCAAdversary`: single-challenge `1`-query IND-CCA2
  decryption oracle game and homomorphic increment adversary.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.indistinguishableWithin_ouAddDecGame`,
  `Cslib.Crypto.OkamotoUchiyama.succWithin_ouSubgroupAddMismatch_zero`,
  `Cslib.Crypto.OkamotoUchiyama.succWithin_ouSubgroupPowMismatch_zero`: exact `0`-error homomorphic
  decryption equivalence and subgroup-ciphertext consistency.
* `Cslib.Crypto.OkamotoUchiyama.dec_of_mem_support_rerandSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.indistinguishableWithin_ouRerandGame`,
  `Cslib.Crypto.OkamotoUchiyama.indistinguishableWithin_ouRerandFixedGame`: plaintext preservation
  and `0`-error subgroup-randomness hiding.
* `Cslib.Crypto.OkamotoUchiyama.isQueryBounded_ouMaulCCAAdversary`,
  `Cslib.Crypto.OkamotoUchiyama.advantage_ouCCAGameWith_maul_eq_one`,
  `Cslib.Crypto.OkamotoUchiyama.not_indistinguishableWithin_ouCCAGame`,
  `Cslib.Crypto.OkamotoUchiyama.not_indistinguishableWithin_ouSubgroupCCAGame`: certified
  `1`-query IND-CCA2 homomorphic-malleability refutation.
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open Cslib.Probability
open scoped ENNReal NNReal

section HomomorphismConsistency

variable {p q : ℕ} [Fact p.Prime]

private theorem pow_sub_one_val_mod_enc (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) (m r : ℕ) :
    (reducePSq p q (enc p q g (publicH p q g) m r) ^ (p - 1)).val % p = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1 := reducePSq_pow_sub_one_val_mod hq0 hg
  have hcast1 : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      (reducePSq p q g ^ (p - 1)) = 1 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, h1]
  have hcastm : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      ((reducePSq p q g ^ (p - 1)) ^ m) = 1 := by
    rw [map_pow, hcast1, one_pow]
  rw [reducePSq_enc_pow_sub_one hq0 hg m r]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hcastm
  exact hcastm

private theorem mem_zpowers_publicHUnit_eq {p q : ℕ}
    (gUnit : (ZMod (modulus p q))ˣ) (u : Subgroup.zpowers (publicHUnit p q gUnit)) :
    ∃ k : ℕ, (u.val : ZMod (modulus p q)) =
      (publicH p q (gUnit : ZMod (modulus p q))) ^ k := by
  obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (publicHUnit p q gUnit)).mem_powers_iff_mem_zpowers.mpr
    u.prop
  refine ⟨k, ?_⟩
  rw [← hk, Units.val_pow_eq_pow_val, publicHUnit, Units.val_pow_eq_pow_val, publicH]

private theorem mem_support_encSubgroup_invariant [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    {m : ZMod p} {c : ZMod (modulus p q)}
    (hc : c ∈ (ProbComp.eval
      (encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m)).support) :
    (reducePSq p q c ^ (p - 1)).val % p = 1 ∧
      dec p q (gUnit : ZMod (modulus p q)) c = m := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (modulus p q)))
  have hdec := dec_of_mem_support_encSubgroup hvalid hc
  simp only [encSubgroup, rerandSubgroup, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff] at hc
  obtain ⟨u, rfl⟩ := hc
  obtain ⟨k, hcoe⟩ := mem_zpowers_publicHUnit_eq gUnit u
  rw [hcoe] at hdec ⊢
  exact ⟨pow_sub_one_val_mod_enc hq0 hvalid.left m.val k, hdec⟩

/-- Game passing `dec p q g (enc ... m₁ r₁ * enc ... m₂ r₂)` to distinguisher `D`. -/
@[expose] noncomputable def ouAddDecGame (p q : ℕ) (g : ZMod (modulus p q))
    (m₁ m₂ r₁ r₂ : ℕ) (D : ℕ → ZMod p → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (D secParam
    (dec p q g (enc p q g (publicH p q g) m₁ r₁ * enc p q g (publicH p q g) m₂ r₂)))

/-- Game passing `dec p q g (enc ... (m₁ + m₂) r₃)` to distinguisher `D`. -/
@[expose] noncomputable def ouDirectDecGame (p q : ℕ) (g : ZMod (modulus p q))
    (m₁ m₂ r₃ : ℕ) (D : ℕ → ZMod p → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (D secParam (dec p q g (enc p q g (publicH p q g) (m₁ + m₂) r₃)))

/-- **Concrete `0`-error additive-homomorphic decryption equivalence**: decrypting `c₁ * c₂` is
identical to decrypting a direct encryption of `m₁ + m₂`, yielding `0` advantage for any
`Within`. -/
theorem indistinguishableWithin_ouAddDecGame (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m₁ m₂ r₁ r₂ r₃ : ℕ)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → ZMod p → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (ouAddDecGame p q g m₁ m₂ r₁ r₂)
      (ouDirectDecGame p q g m₁ m₂ r₃) Within (fun _ _ => 0) := by
  intro secParam _ D _
  have heq : ouAddDecGame p q g m₁ m₂ r₁ r₂ D secParam =
      ouDirectDecGame p q g m₁ m₂ r₃ D secParam := by
    rw [ouAddDecGame, ouDirectDecGame, dec_mul_enc hq0 hvalid m₁ m₂ r₁ r₂,
      dec_enc hq0 hvalid (m₁ + m₂) r₃, Nat.cast_add]
  rw [heq, Game.advantage_self]

/-- Homomorphic addition consistency game over two fresh `encSubgroup` ciphertexts: succeeds iff
`dec (c₁ * c₂) ≠ m₁ + m₂`. -/
@[expose] noncomputable def ouSubgroupAddMismatchGame [NeZero (modulus p q)]
    (gUnit : (ZMod (modulus p q))ˣ) (m₁ m₂ : ZMod p) (_A : Unit) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c₁ ← encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m₁
    let c₂ ← encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m₂
    return decide (dec p q (gUnit : ZMod (modulus p q)) (c₁ * c₂) ≠ m₁ + m₂))

/-- **Concrete `0`-error subgroup additive homomorphism consistency**: two fresh `encSubgroup`
ciphertexts fail additive decryption with exact probability `0`. -/
theorem succWithin_ouSubgroupAddMismatch_zero [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    (m₁ m₂ : ZMod p) {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (ouSubgroupAddMismatchGame gUnit m₁ m₂) Within (fun _ _ => 0) := by
  intro secParam _ _ _
  have hpure : ouSubgroupAddMismatchGame gUnit m₁ m₂ () secParam = PMF.pure false := by
    rw [ouSubgroupAddMismatchGame, ProbComp.eval_bind,
      Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false), PMF.bind_const]
    intro c₁ hc₁
    rw [ProbComp.eval_bind,
      Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false), PMF.bind_const]
    intro c₂ hc₂
    obtain ⟨hi₁, hd₁⟩ := mem_support_encSubgroup_invariant hvalid hc₁
    obtain ⟨hi₂, hd₂⟩ := mem_support_encSubgroup_invariant hvalid hc₂
    have heq : dec p q (gUnit : ZMod (modulus p q)) (c₁ * c₂) = m₁ + m₂ := by
      rw [dec_mul hi₁ hi₂, hd₁, hd₂]
    simp only [ProbComp.eval_pure, heq, ne_eq, not_true_eq_false, decide_false]
  rw [hpure]
  simp [Game.succProbability]

/-- Scalar-multiplication consistency game over a fresh `encSubgroup` ciphertext: succeeds iff
`dec (c ^ k) ≠ k * m`. -/
@[expose] noncomputable def ouSubgroupPowMismatchGame [NeZero (modulus p q)]
    (gUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) (k : ℕ) (_A : Unit) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c ← encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m
    return decide (dec p q (gUnit : ZMod (modulus p q)) (c ^ k) ≠ (k : ZMod p) * m))

/-- **Concrete `0`-error subgroup scalar homomorphism consistency**: raising a fresh `encSubgroup`
ciphertext to power `k` fails scalar decryption with exact probability `0`. -/
theorem succWithin_ouSubgroupPowMismatch_zero [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    (m : ZMod p) (k : ℕ) {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (ouSubgroupPowMismatchGame gUnit m k) Within (fun _ _ => 0) := by
  intro secParam _ _ _
  have hpure : ouSubgroupPowMismatchGame gUnit m k () secParam = PMF.pure false := by
    rw [ouSubgroupPowMismatchGame, ProbComp.eval_bind,
      Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false), PMF.bind_const]
    intro c hc
    obtain ⟨hi, hd⟩ := mem_support_encSubgroup_invariant hvalid hc
    have heq : dec p q (gUnit : ZMod (modulus p q)) (c ^ k) = (k : ZMod p) * m := by
      rw [dec_pow hi k, hd]
    simp only [ProbComp.eval_pure, heq, ne_eq, not_true_eq_false, decide_false]
  rw [hpure]
  simp [Game.succProbability]

end HomomorphismConsistency

section SubgroupRerandomizationHiding

variable {p q : ℕ} [NeZero (modulus p q)]

/-- Plaintext preservation under subgroup rerandomization: every ciphertext in the support of
`rerandSubgroup (publicHUnit p q gUnit) (gUnit ^ m.val * u₀.val)` decrypts to `m`. -/
theorem dec_of_mem_support_rerandSubgroup [Fact p.Prime] {gUnit : (ZMod (modulus p q))ˣ}
    (hvalid : ValidKey p q (gUnit : ZMod (modulus p q))) (m : ZMod p)
    (u₀ : Subgroup.zpowers (publicHUnit p q gUnit)) {c : ZMod (modulus p q)}
    (hc : c ∈ (ProbComp.eval (rerandSubgroup (publicHUnit p q gUnit)
      ((gUnit : ZMod (modulus p q)) ^ m.val * (u₀.val : ZMod (modulus p q))))).support) :
    dec p q (gUnit : ZMod (modulus p q)) c = m := by
  rw [eval_rerandSubgroup_of_mem (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m u₀] at hc
  exact dec_of_mem_support_encSubgroup hvalid hc

/-- Fresh `encSubgroup` ciphertext game passing `c` to distinguisher `D`. -/
@[expose] noncomputable def ouRerandFreshGame (p q : ℕ) [NeZero (modulus p q)]
    (g : ZMod (modulus p q)) (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p)
    (D : ℕ → ZMod (modulus p q) → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c ← encSubgroup g hUnit m
    D secParam c)

/-- Twice-rerandomized `encSubgroup` game passing `c' ← rerandSubgroup hUnit c` to `D`. -/
@[expose] noncomputable def ouRerandTwiceGame (p q : ℕ) [NeZero (modulus p q)]
    (g : ZMod (modulus p q)) (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p)
    (D : ℕ → ZMod (modulus p q) → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c ← encSubgroup g hUnit m
    let c' ← rerandSubgroup hUnit c
    D secParam c')

/-- **Concrete `0`-error rerandomization invariance**: fresh `encSubgroup` ciphertexts are
`0`-indistinguishable from rerandomized ciphertexts over any `Within` predicate. -/
theorem indistinguishableWithin_ouRerandGame (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ZMod (modulus p q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (ouRerandFreshGame p q g hUnit m)
      (ouRerandTwiceGame p q g hUnit m) Within (fun _ _ => 0) := by
  intro secParam _ D _
  have heq : ouRerandFreshGame p q g hUnit m D secParam =
      ouRerandTwiceGame p q g hUnit m D secParam := by
    have hstep := congrArg (fun law => law.bind fun c => ProbComp.eval (D secParam c))
      (eval_rerandSubgroup_encSubgroup g hUnit m)
    simpa only [ouRerandFreshGame, ouRerandTwiceGame, ProbComp.eval_bind, PMF.bind_bind] using
      hstep.symm
  rw [heq, Game.advantage_self]

/-- Fixed-randomness rerandomization game: rerandomizes `g ^ m.val * u₀.val` via
`rerandSubgroup hUnit`. -/
@[expose] noncomputable def ouRerandFixedGame (p q : ℕ) [NeZero (modulus p q)]
    (g : ZMod (modulus p q)) (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p)
    (u₀ : Subgroup.zpowers hUnit)
    (D : ℕ → ZMod (modulus p q) → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c ← rerandSubgroup hUnit (g ^ m.val * (u₀.val : ZMod (modulus p q)))
    D secParam c)

/-- **Concrete `0`-error subgroup-randomness hiding**: multiplying fixed-randomness ciphertexts
`g ^ m.val * u₀` and `g ^ m.val * u₁` by uniform `u ∈ Subgroup.zpowers hUnit` yields identical
distributions with `0` advantage over any `Within`. -/
theorem indistinguishableWithin_ouRerandFixedGame (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) (u₀ u₁ : Subgroup.zpowers hUnit)
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ZMod (modulus p q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (ouRerandFixedGame p q g hUnit m u₀)
      (ouRerandFixedGame p q g hUnit m u₁) Within (fun _ _ => 0) := by
  intro secParam _ D _
  have heq : ouRerandFixedGame p q g hUnit m u₀ D secParam =
      ouRerandFixedGame p q g hUnit m u₁ D secParam := by
    simp only [ouRerandFixedGame, ProbComp.eval_bind, eval_rerandSubgroup_of_mem g hUnit m u₀,
      eval_rerandSubgroup_of_mem g hUnit m u₁]
  rw [heq, Game.advantage_self]

end SubgroupRerandomizationHiding

section OneQueryCCAAttack

variable {p q : ℕ}

/-- Single-challenge Okamoto–Uchiyama CCA2 decryption oracle signature: queries take a candidate
ciphertext `c : ZMod (modulus p q)` and return `Option (ZMod p)`. -/
abbrev OUDecSpec (p q : ℕ) : ZMod (modulus p q) → Type :=
  fun _ => Option (ZMod p)

/-- Challenge-excluding decryption oracle handler returning `none` when queried on `challenge` and
`some (dec p q g c)` otherwise. -/
@[expose] noncomputable def ouCCADecOracle (p q : ℕ) (g challenge : ZMod (modulus p q)) :
    (c : ZMod (modulus p q)) → StateT Unit PMF (OUDecSpec p q c) :=
  fun c _ => PMF.pure (if c = challenge then none else some (dec p q g c), ())

/-- Single-challenge IND-CCA2 game for Okamoto–Uchiyama over an arbitrary randomness sampler
`randDist : PMF ℕ`: challenger samples `r ← randDist`, forms
`c* = enc p q g (publicH p q g) (if bit then m₁ else m₀) r`, and runs `A secParam c*` with
decryption oracle `ouCCADecOracle p q g c*`. -/
@[expose] noncomputable def ouCCAGameWith (p q : ℕ) (g : ZMod (modulus p q))
    (randDist : PMF ℕ) (m₀ m₁ : ℕ) (bit : Bool)
    (A : ℕ → ZMod (modulus p q) → ProbOracleComp (OUDecSpec p q) Bool)
    (secParam : ℕ) : Game :=
  randDist.bind fun r =>
    let challenge := enc p q g (publicH p q g) (if bit then m₁ else m₀) r
    (ProbOracleComp.runWith (ouCCADecOracle p q g challenge) (A secParam challenge) ()).map
      Prod.fst

/-- Single-challenge IND-CCA2 game with idealized subgroup challenge encryption `encSubgroup`. -/
@[expose] noncomputable def ouSubgroupCCAGame (p q : ℕ) [NeZero (modulus p q)]
    (gUnit : (ZMod (modulus p q))ˣ) (m₀ m₁ : ZMod p) (bit : Bool)
    (A : ℕ → ZMod (modulus p q) → ProbOracleComp (OUDecSpec p q) Bool)
    (secParam : ℕ) : Game :=
  (ProbComp.eval (encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit)
    (if bit then m₁ else m₀))).bind fun challenge =>
      (ProbOracleComp.runWith (ouCCADecOracle p q (gUnit : ZMod (modulus p q)) challenge)
        (A secParam challenge) ()).map Prod.fst

/-- **1-query homomorphic-malleability adversary**: given challenge `c*`, queries the decryption
oracle once on `c* * enc p q g (publicH p q g) 1 0` and tests whether the reply equals
`some ((m₁ : ZMod p) + 1)`. -/
@[expose] noncomputable def ouMaulCCAAdversary (p q : ℕ) (g : ZMod (modulus p q)) (m₁ : ℕ) :
    ℕ → ZMod (modulus p q) → ProbOracleComp (OUDecSpec p q) Bool :=
  fun _ challenge => do
    let decReply ← ProbOracleComp.query (challenge * enc p q g (publicH p q g) 1 0)
    return decide (decReply = some ((m₁ : ZMod p) + 1))

/-- `ouMaulCCAAdversary` makes at most `1` decryption-oracle query on every execution. -/
theorem isQueryBounded_ouMaulCCAAdversary (p q : ℕ) (g : ZMod (modulus p q)) (m₁ : ℕ)
    (secParam : ℕ) (challenge : ZMod (modulus p q)) :
    (ouMaulCCAAdversary p q g m₁ secParam challenge).IsQueryBounded 1 := by
  rw [ouMaulCCAAdversary]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem mul_enc_one_zero_ne [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g) (m r : ℕ) :
    enc p q g (publicH p q g) m r * enc p q g (publicH p q g) 1 0 ≠
      enc p q g (publicH p q g) m r := by
  intro heq
  have hdec := congrArg (dec p q g) heq
  rw [enc_mul_enc, dec_enc hq0 hvalid (m + 1) (r + 0), dec_enc hq0 hvalid m r,
    Nat.cast_add, Nat.cast_one, add_eq_left] at hdec
  exact one_ne_zero hdec

private theorem ouMaul_step_eval [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m₀ m₁ : ℕ) (hm : (m₀ : ZMod p) ≠ (m₁ : ZMod p)) (bit : Bool)
    (r : ℕ) (secParam : ℕ) :
    let challenge := enc p q g (publicH p q g) (if bit then m₁ else m₀) r
    (ProbOracleComp.runWith (ouCCADecOracle p q g challenge)
      (ouMaulCCAAdversary p q g m₁ secParam challenge) ()).map Prod.fst = PMF.pure bit := by
  intro challenge
  have hne : challenge * enc p q g (publicH p q g) 1 0 ≠ challenge :=
    mul_enc_one_zero_ne hq0 hvalid _ r
  have hdec : dec p q g (challenge * enc p q g (publicH p q g) 1 0) =
      ((if bit then m₁ else m₀ : ℕ) : ZMod p) + 1 := by
    rw [show challenge = enc p q g (publicH p q g) (if bit then m₁ else m₀) r from rfl,
      enc_mul_enc, dec_enc hq0 hvalid _ (r + 0), Nat.cast_add, Nat.cast_one]
  simp only [ouMaulCCAAdversary, ouCCADecOracle, runWith_norm, pmf_norm, hne, ↓reduceIte, hdec]
  cases bit <;> simp [hm]

private theorem ouCCAGameWith_maul_world_eq [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g) (randDist : PMF ℕ)
    {m₀ m₁ : ℕ} (hm : (m₀ : ZMod p) ≠ (m₁ : ZMod p)) (bit : Bool) (secParam : ℕ) :
    ouCCAGameWith p q g randDist m₀ m₁ bit (ouMaulCCAAdversary p q g m₁) secParam =
      PMF.pure bit := by
  rw [ouCCAGameWith]
  have hconst : (fun r => (ProbOracleComp.runWith (ouCCADecOracle p q g
      (enc p q g (publicH p q g) (if bit then m₁ else m₀) r))
      (ouMaulCCAAdversary p q g m₁ secParam
        (enc p q g (publicH p q g) (if bit then m₁ else m₀) r)) ()).map Prod.fst) =
      fun _ => PMF.pure bit := funext fun r =>
    ouMaul_step_eval hq0 hvalid m₀ m₁ hm bit r secParam
  exact hconst ▸ PMF.bind_const randDist _

/-- **Exact `1` IND-CCA2 malleability advantage (`enc m_b r`)**: whenever `(m₀ : ZMod p) ≠ m₁`,
`ouMaulCCAAdversary` achieves exact advantage `1` in `ouCCAGameWith`. -/
theorem advantage_ouCCAGameWith_maul_eq_one [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g) (randDist : PMF ℕ)
    {m₀ m₁ : ℕ} (hm : (m₀ : ZMod p) ≠ (m₁ : ZMod p)) (secParam : ℕ) :
    Game.advantage
      (ouCCAGameWith p q g randDist m₀ m₁ false (ouMaulCCAAdversary p q g m₁) secParam)
      (ouCCAGameWith p q g randDist m₀ m₁ true (ouMaulCCAAdversary p q g m₁) secParam) = 1 := by
  rw [ouCCAGameWith_maul_world_eq hq0 hvalid randDist hm false secParam,
    ouCCAGameWith_maul_world_eq hq0 hvalid randDist hm true secParam,
    Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **Concrete `1`-query IND-CCA2 malleability refutation**: over any `Within` predicate
admitting the `1`-query `ouMaulCCAAdversary`, no error `< 1` holds for `ouCCAGameWith`. -/
theorem not_indistinguishableWithin_ouCCAGame [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g) (randDist : PMF ℕ)
    {m₀ m₁ : ℕ} (hm : (m₀ : ZMod p) ≠ (m₁ : ZMod p))
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → ZMod (modulus p q) → ProbOracleComp (OUDecSpec p q) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {secParam : ℕ} {res : Resource}
    (hA : Within secParam res (ouMaulCCAAdversary p q g m₁))
    (hε : ε secParam res < 1) :
    ¬ Game.IndistinguishableWithin
      (ouCCAGameWith p q g randDist m₀ m₁ false)
      (ouCCAGameWith p q g randDist m₀ m₁ true) Within ε := by
  intro hind
  have hadv := hind secParam res (ouMaulCCAAdversary p q g m₁) hA
  rw [advantage_ouCCAGameWith_maul_eq_one hq0 hvalid randDist hm secParam] at hadv
  exact not_lt_of_ge hadv hε

private theorem ouSubgroupMaul_world_eq [Fact p.Prime] [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    {m₀ m₁ : ZMod p} (hm : m₀ ≠ m₁) (bit : Bool) (secParam : ℕ) :
    ouSubgroupCCAGame p q gUnit m₀ m₁ bit
      (ouMaulCCAAdversary p q (gUnit : ZMod (modulus p q)) m₁.val) secParam =
      PMF.pure bit := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (modulus p q)))
  rw [ouSubgroupCCAGame,
    Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit), PMF.bind_const]
  intro challenge hch
  simp only [encSubgroup, rerandSubgroup, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff] at hch
  obtain ⟨u, rfl⟩ := hch
  obtain ⟨k, hcoe⟩ := mem_zpowers_publicHUnit_eq gUnit u
  have hm' : ((m₀.val : ℕ) : ZMod p) ≠ ((m₁.val : ℕ) : ZMod p) := by
    simpa only [ZMod.natCast_zmod_val] using hm
  rw [hcoe]
  have hcoe' : (gUnit : ZMod (modulus p q)) ^ (if bit then m₁ else m₀).val *
      publicH p q (gUnit : ZMod (modulus p q)) ^ k =
      enc p q (gUnit : ZMod (modulus p q)) (publicH p q (gUnit : ZMod (modulus p q)))
        (if bit then m₁.val else m₀.val) k := by
    rw [apply_ite ZMod.val]
    rfl
  rw [hcoe']
  exact ouMaul_step_eval hq0 hvalid m₀.val m₁.val hm' bit k secParam

/-- **Exact `1` IND-CCA2 malleability advantage over idealized subgroup challenges
`encSubgroup`**: whenever `m₀ ≠ m₁`, `ouMaulCCAAdversary` achieves exact advantage `1` in
`ouSubgroupCCAGame`. -/
theorem not_indistinguishableWithin_ouSubgroupCCAGame [Fact p.Prime] [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    {m₀ m₁ : ZMod p} (hm : m₀ ≠ m₁)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → ZMod (modulus p q) → ProbOracleComp (OUDecSpec p q) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {secParam : ℕ} {res : Resource}
    (hA : Within secParam res (ouMaulCCAAdversary p q (gUnit : ZMod (modulus p q)) m₁.val))
    (hε : ε secParam res < 1) :
    ¬ Game.IndistinguishableWithin
      (ouSubgroupCCAGame p q gUnit m₀ m₁ false)
      (ouSubgroupCCAGame p q gUnit m₀ m₁ true) Within ε := by
  intro hind
  have hadv := hind secParam res
    (ouMaulCCAAdversary p q (gUnit : ZMod (modulus p q)) m₁.val) hA
  rw [ouSubgroupMaul_world_eq hvalid hm false secParam,
    ouSubgroupMaul_world_eq hvalid hm true secParam, Game.advantage_pure_false_left] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hadv
  exact not_lt_of_ge hadv hε

end OneQueryCCAAttack

end Cslib.Crypto.OkamotoUchiyama
