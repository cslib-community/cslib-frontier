/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.MerkleDamgard.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, Merkle–Damgård composition, and sharpness for hash-and-sign

Original concrete-security infrastructure (`#4088`, `#5285`) building on
`CslibFrontier.Crypto.Computational.HashAndSign`,
`CslibFrontier.Crypto.Computational.CollisionResistant.Concrete`, and
`CslibFrontier.Crypto.Computational.MerkleDamgard.Concrete`:

1. **Query preservation, concrete `Game.SuccWithin` transfers, and finite-control unpacking:**
   * `withinAllQueries_baseForger`: `HashAndSign.baseForger` preserves `Game.WithinAllQueries`
     query budgets (`q ↦ q`).
   * `succWithin_eufCmaGame_of_within`, `succWithin_eufCmaGame_lt_one_of_add_lt_one`: general
     concrete `Game.SuccWithin` composition combining signature EUF-CMA and hash collision bounds,
     with `< 1` operating-regime conditions. Note (`#5285`) that `SigWithin` must constrain
     computational complexity (not `Game.WithinAllQueries` alone) for non-trivial signature
     bounds.
   * `exists_controlProfile_collisionFinder`, `exists_succProbability_eufCmaGame_le_of_control`,
     `wordEUFCMA_of_concrete`: extract a single `n`-independent `ControlTime.ControlProfile`
     witness for `HashAndSign.collisionFinder` via
     `ControlTime.exists_withinControlProfile_of_isPPTOn` and recover asymptotic
     `WordSignatureScheme.EUFCMA` from concrete bounds (via
     `collisionResistantForOn_of_controlWithin`).
2. **Concrete Merkle–Damgård composition (`merkleDamgard h`, `2 ≤ n`):**
   * `succProbability_eufCmaGame_merkleDamgard_le`,
     `exists_withinControlProfile_merkleDamgardWrapper`,
     `exists_succProbability_eufCmaGame_merkleDamgard_le_of_control`,
     `wordEUFCMA_merkleDamgard_of_concrete`: compose `HashAndSign.succProbability_eufCmaGame_le`
     with `succProbability_collisionGame_merkleDamgard_le` and fixed finite-control wrapper
     overheads `ControlTime.wrapControlProfile` for `2 ≤ n`.
3. **`1`-query colliding-hash breaks, `n = 0` boundary, and sharpness witnesses:**
   * `withinAllQueries_fixedPairForger`, `eval_eufCmaGame_fixedCollisionForger_at`,
     `succProbability_eufCmaGame_fixedCollisionForger_at`, `not_succWithin_eufCmaGame_of_collision`:
     at any parameter `n`, a single `n`-bit-key collision `(m₀, m₁)` yields a `1`-query break
     winning with exact law `PMF.pure true` (probability `1`), refuting any `Game.SuccWithin`
     bound `< 1` even when `S` is `EUFCMA`-secure.
   * `succProbability_eufCmaGame_zero`, `not_succWithin_eufCmaGame_zero`: at `n = 0`, any
     length-preserving hash `H` maps every message to `[]`, so `WordSignatureScheme.fixedPairForger`
     wins with probability `1` using `1` query for every `(S, H)`. Non-trivial `< 1` bounds
     for `HashAndSign.scheme` therefore require `1 ≤ n`.

## Main results

* `Cslib.Crypto.HashAndSign.withinAllQueries_baseForger`: exact query preservation for
  `baseForger`.
* `Cslib.Crypto.HashAndSign.succWithin_eufCmaGame_of_within`,
  `Cslib.Crypto.HashAndSign.succWithin_eufCmaGame_lt_one_of_add_lt_one`: concrete `SuccWithin`
  composition and `< 1` operating-regime check.
* `Cslib.Crypto.HashAndSign.exists_controlProfile_collisionFinder`,
  `Cslib.Crypto.HashAndSign.exists_succProbability_eufCmaGame_le_of_control`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_of_concrete`: finite-control collision bound unpacking and
  asymptotic `EUFCMA` recovery.
* `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_merkleDamgard_le`,
  `Cslib.Crypto.HashAndSign.exists_withinControlProfile_merkleDamgardWrapper`,
  `Cslib.Crypto.HashAndSign.exists_succProbability_eufCmaGame_merkleDamgard_le_of_control`,
  `Cslib.Crypto.HashAndSign.wordEUFCMA_merkleDamgard_of_concrete`: concrete Merkle–Damgård
  hash-and-sign composition (`2 ≤ n`).
* `Cslib.Crypto.HashAndSign.withinAllQueries_fixedPairForger`,
  `Cslib.Crypto.HashAndSign.eval_eufCmaGame_fixedCollisionForger_at`,
  `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_fixedCollisionForger_at`,
  `Cslib.Crypto.HashAndSign.not_succWithin_eufCmaGame_of_collision`,
  `Cslib.Crypto.HashAndSign.succProbability_eufCmaGame_zero`,
  `Cslib.Crypto.HashAndSign.not_succWithin_eufCmaGame_zero`: `1`-query collision breaks, `n = 0`
  boundary, and concrete sharpness refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 8.1, 8.4 (Theorem 8.3, printed p. 297; `merkleDamgard` uses one-bit-per-block encoding
  rather than `lengthStrengthenedMD`), and 13.1–13.2 (Theorem 13.1, p. 533).
* Background on `HashAndSign` via [J. Katz, Y. Lindell][KatzLindell2020].
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

namespace HashAndSign

section ConcreteReduction

/-! ### Query preservation, concrete `SuccWithin` bounds, and finite-control unpacking -/

/-- `baseForger` preserves input-uniform query budgets (`Game.WithinAllQueries n q`) without adding
any extra signing queries. -/
theorem withinAllQueries_baseForger (H : List Bool → List Bool → List Bool) (bound : ℕ → ℕ)
    {adversary : Forger} {n q : ℕ} (h : Game.WithinAllQueries n q adversary) :
    Game.WithinAllQueries n q (baseForger H bound adversary) := fun pk₀ =>
  isQueryBounded_baseForger H bound adversary fun s _ =>
    h (encProd encBits encBits (pk₀, s))

/-- **Concrete `Game.SuccWithin` reduction for `HashAndSign.scheme`:** any signature resource map
`mapSig` admitting `baseForger` and collision resource map `mapCol` admitting `collisionFinder`
combine additively into a `Game.SuccWithin` bound for `(scheme S H hH hlen).eufCmaGame`.

Per `#5285`, instantiate `SigWithin` with a computational signature resource class (not
`Game.WithinAllQueries` alone) so `εSig` is non-trivial. -/
theorem succWithin_eufCmaGame_of_within
    {TargetResource SigResource ColResource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {ColWithin : ℕ → ColResource → CollisionFinder → Prop}
    {εSig : ℕ → SigResource → ℝ≥0} {εCol : ℕ → ColResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m)) ColWithin εCol)
    (mapSig : ℕ → TargetResource → SigResource)
    (mapCol : ℕ → TargetResource → ColResource)
    (hmapSig : ∀ n r A, TargetWithin n r A → SigWithin n (mapSig n r) (baseForger H bound A))
    (hmapCol : ∀ n r A, TargetWithin n r A →
      ColWithin n (mapCol n r) (collisionFinder S H hH hlen A)) :
    Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m))
      TargetWithin (fun n r => εSig n (mapSig n r) + εCol n (mapCol n r)) := by
  intro n r adversary hw
  exact (succProbability_eufCmaGame_le S H hH hlen hbound adversary n).trans
    (add_le_add
      (hSig n (mapSig n r) (baseForger H bound adversary) (hmapSig n r adversary hw))
      (hCol n (mapCol n r) (collisionFinder S H hH hlen adversary) (hmapCol n r adversary hw)))

/-- **`< 1` operating-regime corollary for `HashAndSign.scheme`:** under the concrete bounds of
`succWithin_eufCmaGame_of_within`, every `(n, r)` with
`εSig n (mapSig n r) + εCol n (mapCol n r) < 1` keeps the EUF-CMA success probability strictly
below `1` (necessarily requiring `1 ≤ n` when `Within` admits `1`-query breaks; see
`not_succWithin_eufCmaGame_zero`). -/
theorem succWithin_eufCmaGame_lt_one_of_add_lt_one
    {TargetResource SigResource ColResource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {ColWithin : ℕ → ColResource → CollisionFinder → Prop}
    {εSig : ℕ → SigResource → ℝ≥0} {εCol : ℕ → ColResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m)) ColWithin εCol)
    (mapSig : ℕ → TargetResource → SigResource)
    (mapCol : ℕ → TargetResource → ColResource)
    (hmapSig : ∀ n r A, TargetWithin n r A → SigWithin n (mapSig n r) (baseForger H bound A))
    (hmapCol : ∀ n r A, TargetWithin n r A →
      ColWithin n (mapCol n r) (collisionFinder S H hH hlen A))
    {n : ℕ} {r : TargetResource} {adversary : Forger}
    (hw : TargetWithin n r adversary) (hlt : εSig n (mapSig n r) + εCol n (mapCol n r) < 1) :
    Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) < 1 :=
  (succWithin_eufCmaGame_of_within S H hH hlen hbound hSig hCol mapSig mapCol hmapSig hmapCol
    n r adversary hw).trans_lt hlt

/-- Every uniform `IsOraclePPT` forger induces a single `n`-independent polynomially bounded
finite-control `ControlProfile` for `collisionFinder S H hH hlen adversary`. -/
theorem exists_controlProfile_collisionFinder (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCollisionControl encBits n B (collisionFinder S H hH hlen adversary) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_collisionFinder S H hH hlen hadversary)

/-- **Existential finite-control concrete reduction bound for `HashAndSign.scheme`:** given any
`Game.SuccWithin` bound `εCol` against finite-control collision finders and any `IsOraclePPT`
forger `adversary`, there exists a polynomially bounded `ControlProfile` `B` (depending only on
`S`, `H`, and `adversary`, not on `εCol` or `n`) bounding the collision error term by `εCol n B`.
-/
theorem exists_succProbability_eufCmaGame_le_of_control (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εCol : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
          (WithinCollisionControl encBits) εCol →
        ∀ n,
          Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame adversary n)) ≤
            Game.succProbability
              (ProbComp.eval (S.eufCmaGame (baseForger H bound adversary) n)) + εCol n B := by
  obtain ⟨B, hB, hw⟩ := exists_controlProfile_collisionFinder S H hH hlen hadversary
  refine ⟨B, hB, fun {εCol} hCol n => ?_⟩
  exact (succProbability_eufCmaGame_le S H hH hlen hbound adversary n).trans
    (add_le_add le_rfl (hCol n B (collisionFinder S H hH hlen adversary) (hw n)))

/-- Asymptotic `CollisionResistantOn` recovery from finite-control `WithinCollisionControl encBits`
bounds on `collisionGame`. -/
theorem collisionResistantOn_of_controlWithin {H : List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m))
      (WithinCollisionControl encBits) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    CollisionResistantOn H valid := by
  refine collisionResistantForOn_of_controlWithin (fun n B A hw => ?_) hneg
  simpa only [collisionGameFor_sampleList_eq] using hCR n B A hw

/-- **Concrete-to-asymptotic `EUFCMA` recovery for `HashAndSign.scheme`:** if every `IsOraclePPT`
forger against `S` stays eventually within a negligible schedule under `(SigWithin, εSig)`, and
`H` satisfies a finite-control `WithinCollisionControl encBits` bound `εCol` that is negligible on
every polynomially bounded step profile, then `(scheme S H hH hlen).EUFCMA` holds. -/
theorem wordEUFCMA_of_concrete {SigResource : Type*}
    {S : SignatureScheme} {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {SigWithin : ℕ → SigResource → Forger → Prop} {εSig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hSigAsymp : ∀ F : Forger, IsOraclePPT (encProd encBits encBits) F →
      ∃ r : ℕ → SigResource,
        (∀ᶠ n in Filter.atTop, SigWithin n (r n) F) ∧ Negligible fun n => εSig n (r n))
    {εCol : ℕ → ControlProfile → ℝ≥0}
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
      (WithinCollisionControl encBits) εCol)
    (hColNeg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εCol n B) :
    (scheme S H hH hlen).EUFCMA := by
  have hS : S.EUFCMA := SignatureScheme.EUFCMA.of_negligible fun F hF => by
    obtain ⟨r, hwithin, hneg⟩ := hSigAsymp F hF
    refine negligible_of_eventually_le hneg (hwithin.mono fun n hn => hSig n (r n) F hn)
  exact hS.wordEUFCMA_hashAndSign (collisionResistantOn_of_controlWithin hCol hColNeg) hH hlen

end ConcreteReduction

section MerkleDamgardComposition

/-! ### Concrete Merkle–Damgård hash-and-sign composition (`2 ≤ n`) -/

/-- **Concrete Merkle–Damgård hash-and-sign reduction (`2 ≤ n`):** composes
`HashAndSign.succProbability_eufCmaGame_le` with `succProbability_collisionGame_merkleDamgard_le`,
reducing EUF-CMA against `HashAndSign.scheme S (merkleDamgard h)` directly to EUF-CMA against `S`
and `2n → n` compression collision finding against `h`. -/
theorem succProbability_eufCmaGame_merkleDamgard_le (S : SignatureScheme)
    (h : List Bool → List Bool → List Bool)
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    (adversary : Forger) {n : ℕ} (hn : 2 ≤ n) :
    Game.succProbability
        (ProbComp.eval
          ((scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
            (fun k _ => length_merkleDamgard (hlen k))).eufCmaGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame (baseForger (merkleDamgard h) bound adversary) n)) +
      Game.succProbability
        (ProbComp.eval
          (collisionGame h validCompressionInput
            (merkleDamgardWrapper h
              (collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
                (fun k _ => length_merkleDamgard (hlen k)) adversary)) n)) := by
  refine (succProbability_eufCmaGame_le S (merkleDamgard h)
    (computableInPolyTime_merkleDamgard hh hlen) (fun k _ => length_merkleDamgard (hlen k))
    hbound adversary n).trans ?_
  refine add_le_add le_rfl ?_
  exact succProbability_collisionGame_merkleDamgard_le
    (fun k x hk hx => hlen k x (hk ▸ hx) |>.trans hk) _ hn

/-- Fixed reduction overheads `(kGlue, sGlue, c, d)` depending only on `h` lift any finite-control
`WithinCollisionControl encBits` collision finder through `merkleDamgardWrapper h` at profile
`ControlTime.wrapControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_merkleDamgardWrapper
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : CollisionFinder),
        WithinCollisionControl encBits n B adversary →
        WithinCollisionControl encBits n (wrapControlProfile kGlue sGlue c d B)
          (merkleDamgardWrapper h adversary) := by
  have hcompExt := computableInPolyTime_extractMerkleDamgardCollision hh hlen
  let post : (ℕ × List Bool) × (List Bool × List Bool) → List Bool × List Bool :=
    fun p => extractMerkleDamgardCollision h p.1.2 p.2.1 p.2.2
  have hpost : ComputableInPolyTime post
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) (encProd encBits encBits) := by
    have hp := hcompExt
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_wrap (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
      hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw => ?_⟩
  refine (hwrap n B (fun p => adversary p.1 p.2) hw).congr fun p => ?_
  simp only [merkleDamgardWrapper, post, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  rfl

/-- **Finite-control Merkle–Damgård hash-and-sign bound (`2 ≤ n`):** extracts a single
`n`-independent polynomially bounded `ControlProfile` `B` witnessing the `2n → n` compression
collision term across all `n ≥ 2` against `WithinCollisionControl encBits`. -/
theorem exists_succProbability_eufCmaGame_merkleDamgard_le_of_control (S : SignatureScheme)
    (h : List Bool → List Bool → List Bool)
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εh : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun A m => ProbComp.eval (collisionGame h validCompressionInput A m))
          (WithinCollisionControl encBits) εh →
        ∀ {n : ℕ}, 2 ≤ n →
          Game.succProbability
              (ProbComp.eval
                ((scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
                  (fun k _ => length_merkleDamgard (hlen k))).eufCmaGame adversary n)) ≤
            Game.succProbability
              (ProbComp.eval
                (S.eufCmaGame (baseForger (merkleDamgard h) bound adversary) n)) + εh n B := by
  have hcolPPT : IsPPT (encProd encBits encBits)
      (merkleDamgardWrapper h
        (collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
          (fun k _ => length_merkleDamgard (hlen k)) adversary)) :=
    isPPT_merkleDamgardWrapper hh hlen
      (isPPT_collisionFinder S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
        (fun k _ => length_merkleDamgard (hlen k)) hadversary)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hcolPPT
  refine ⟨B, hB, fun {εh} hComp {n} hn => ?_⟩
  exact (succProbability_eufCmaGame_merkleDamgard_le S h hh hlen hbound adversary hn).trans
    (add_le_add le_rfl (hComp n B _ (hw n)))

/-- **Concrete-to-asymptotic Merkle–Damgård `EUFCMA` recovery:** recovers asymptotic `EUFCMA`
of `HashAndSign.scheme S (merkleDamgard h)` from concrete signature security on `S` and
finite-control `WithinCollisionControl encBits` bounds on the `2n → n` compression function `h`. -/
theorem wordEUFCMA_merkleDamgard_of_concrete {SigResource : Type*}
    {S : SignatureScheme} {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {SigWithin : ℕ → SigResource → Forger → Prop} {εSig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εSig)
    (hSigAsymp : ∀ F : Forger, IsOraclePPT (encProd encBits encBits) F →
      ∃ r : ℕ → SigResource,
        (∀ᶠ n in Filter.atTop, SigWithin n (r n) F) ∧ Negligible fun n => εSig n (r n))
    {εh : ℕ → ControlProfile → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame h validCompressionInput A m))
      (WithinCollisionControl encBits) εh)
    (hCompNeg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εh n B) :
    (scheme S (merkleDamgard h) (computableInPolyTime_merkleDamgard hh hlen)
      (fun k _ => length_merkleDamgard (hlen k))).EUFCMA := by
  have hS : S.EUFCMA := SignatureScheme.EUFCMA.of_negligible fun F hF => by
    obtain ⟨r, hwithin, hneg⟩ := hSigAsymp F hF
    exact negligible_of_eventually_le hneg (hwithin.mono fun n hn => hSig n (r n) F hn)
  have hcf : CompressionFamily h := ⟨hh, hlen, collisionResistantOn_of_controlWithin hComp hCompNeg⟩
  exact hS.wordEUFCMA_merkleDamgard hcf

end MerkleDamgardComposition

section SharpnessAndAttacks

/-! ### `1`-query colliding-hash breaks, `n = 0` boundary, and sharpness witnesses -/

/-- `WordSignatureScheme.fixedPairForger bound m₀ m₁` satisfies `Game.WithinAllQueries n 1`. -/
theorem withinAllQueries_fixedPairForger (bound : ℕ → ℕ) (m₀ m₁ : List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (WordSignatureScheme.fixedPairForger bound m₀ m₁) := fun pk =>
  WordSignatureScheme.isQueryBounded_fixedPairForger bound m₀ m₁ n pk

/-- At parameter `n`, any distinct message pair `(m₀, m₁)` colliding under every `n`-bit key `s`
makes `WordSignatureScheme.fixedPairForger bound m₀ m₁` win `(scheme S H hH hlen).eufCmaGame` with
exact distribution `PMF.pure true` (for any `bound n` covering signature lengths at `n`). -/
theorem eval_eufCmaGame_fixedCollisionForger_at (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {n : ℕ} {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀)
    (hcoll : ∀ s : List Bool, s.length = n → H s m₀ = H s m₁) :
    ProbComp.eval
      ((scheme S H hH hlen).eufCmaGame (WordSignatureScheme.fixedPairForger bound m₀ m₁) n) =
      PMF.pure true := by
  simp only [WordSignatureScheme.eufCmaGame, WordSignatureScheme.fixedPairForger,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, ↓reduceIte, scheme, keyGen, sign_encProd, verify_encProd,
    BitString.eval_sampleList, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  have hlen_s : s.length = n := BitString.length_of_mem_support_uniformList hs
  have hlen_H0 : (H s m₀).length = n := (hlen s m₀).trans hlen_s
  refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)
  rw [List.take_of_length_le (hbound keys hkeys (H s m₀) hlen_H0 sig hsig)]
  have hver : S.verify keys.1 (H s m₁) sig = true :=
    hcoll s hlen_s ▸ S.verify_sign n keys hkeys (H s m₀) hlen_H0 sig hsig
  simp [hne, hver]

/-- Parameter-`n` quantitative collision break: `WordSignatureScheme.fixedPairForger bound m₀ m₁`
achieves success probability `1` at `n` using `1` query whenever every `n`-bit key collides on
`m₀ ≠ m₁`. -/
theorem succProbability_eufCmaGame_fixedCollisionForger_at (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {n : ℕ} {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀)
    (hcoll : ∀ s : List Bool, s.length = n → H s m₀ = H s m₁) :
    Game.succProbability (ProbComp.eval
      ((scheme S H hH hlen).eufCmaGame (WordSignatureScheme.fixedPairForger bound m₀ m₁) n)) =
      1 := by
  simp only [eval_eufCmaGame_fixedCollisionForger_at S H hH hlen hbound hne hcoll,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Concrete `Game.SuccWithin` sharpness refutation:** if `(m₀, m₁)` collides under every `n`-bit
hash key `s` and `Within n r` admits `WordSignatureScheme.fixedPairForger bound m₀ m₁`, no concrete
bound `ε n r < 1` can hold for `HashAndSign.scheme S H hH hlen` (even when `S` is `EUFCMA`-secure).
-/
theorem not_succWithin_eufCmaGame_of_collision {Resource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    (n : ℕ) {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource) {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀)
    (hcoll : ∀ s : List Bool, s.length = n → H s m₀ = H s m₁)
    (hadmit : Within n r (WordSignatureScheme.fixedPairForger bound m₀ m₁))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (WordSignatureScheme.fixedPairForger bound m₀ m₁) hadmit <| by
    rw [succProbability_eufCmaGame_fixedCollisionForger_at S H hH hlen hbound hne hcoll]
    exact hε

/-- **Unconditional `n = 0` boundary (`= 1` with `1` query):** for every `(S, H)` satisfying `hlen`,
at `n = 0` every `0`-bit key hashes every word to `[]`, so there exists a `1`-query `IsOraclePPT`
forger achieving EUF-CMA success probability `1` at `n = 0`. -/
theorem succProbability_eufCmaGame_zero (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      Game.WithinAllQueries 0 1 A ∧
      Game.succProbability (ProbComp.eval ((scheme S H hH hlen).eufCmaGame A 0)) = 1 := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.exists_sign_length_bound_of_length_eq
  refine ⟨WordSignatureScheme.fixedPairForger bound [false] [true],
    WordSignatureScheme.isOraclePPT_fixedPairForger hboundPoly [false] [true],
    withinAllQueries_fixedPairForger bound [false] [true] 0, ?_⟩
  refine succProbability_eufCmaGame_fixedCollisionForger_at S H hH hlen (hbound 0)
    (by decide) fun s hs => ?_
  have h0 : (H s [false]).length = 0 := (hlen s [false]).trans hs
  have h1 : (H s [true]).length = 0 := (hlen s [true]).trans hs
  rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h1]

/-- **Concrete `n = 0` refutation:** for every `(S, H)` satisfying `hlen`, no concrete bound
`ε 0 r < 1` can hold whenever `Within 0 r` admits `WordSignatureScheme.fixedPairForger` on `[false]`
and `[true]`. Non-trivial concrete bounds `< 1` for `HashAndSign.scheme` therefore require
`1 ≤ n`. -/
theorem not_succWithin_eufCmaGame_zero {Resource : Type*}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen 0)).support,
      ∀ msg : List Bool, msg.length = 0 →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound 0)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource)
    (hadmit : Within 0 r (WordSignatureScheme.fixedPairForger bound [false] [true]))
    (hε : ε 0 r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((scheme S H hH hlen).eufCmaGame A m)) Within ε :=
  not_succWithin_eufCmaGame_of_collision S H hH hlen 0 hbound r (by decide)
    (fun s hs => by
      have h0 : (H s [false]).length = 0 := (hlen s [false]).trans hs
      have h1 : (H s [true]).length = 0 := (hlen s [true]).trans hs
      rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h1])
    hadmit hε

end SharpnessAndAttacks

end HashAndSign

end Cslib.Crypto
