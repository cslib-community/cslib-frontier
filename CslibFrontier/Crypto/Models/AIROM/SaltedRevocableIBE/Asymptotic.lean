/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Budget Asymptotic `AI-ROM` Lifts for Salted Revocable IBE

Lifts the concrete `(S, T)`-`AI-ROM` adaptive `IND-RID-CPA` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds` to sharp `Filter.Eventually`
`Negligible` statements via `Cslib.Crypto.AIROM.negligible_of_airom_poly` along the
polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q1 n) (q2 n) (T n)`
(completely independent of `|Salt n|`), with no redundant `2 ^ n <= |Salt n|` or
`2 ^ n <= |G2 n|` assumptions.

Also includes closed `T = 1` concrete (`ZMod 257`, `Salt = BitString 16`) and closed asymptotic
(`Nat.exists_infinite_primes`) non-vacuity witnesses exercising the `BF-ROM`, `AI-ROM`, pure-ROM,
and asymptotic `Negligible` theorems end-to-end.

**Scope disclosure (tracking issue #25914):** Every conditional `*_of_bdh_le` theorem assumes an
upper bound `epsBdh d n` directly on `saltedRevIbeBDHGame` instantiated with `A.online sigma`,
without an adversary efficiency class or reduction efficiency certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_real_rand_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_lr_of_bdh_le`
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.ProbOracleComp
open scoped NNReal

/-! ### Sharp `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F Salt Id Epoch G₁ G₂ Gₜ State : ℕ → Type} {mLen q₁ q₂ S T : ℕ → ℕ}
  {epsBdh : ℕ → ℕ → ℝ≥0}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Id n)] [∀ n, DecidableEq (Id n)]
  [∀ n, Fintype (Epoch n)] [∀ n, DecidableEq (Epoch n)]
  [∀ n, LE (Epoch n)] [∀ n, DecidableLE (Epoch n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (F n) (G₂ n)] [∀ n, Fintype (G₂ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)]
  [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]

/-- **Sharp Asymptotic `AI-ROM` Real-vs-Random Lift.** Assuming `q1, q2, T` are polynomially
bounded, `S n / |Salt n|` is negligible, `epsBdh d` is negligible for every degree `d`, and
eventually `k |-> k * g2 n` is bijective, `A n` is `T n`-query bounded, and `saltedRevIbeBDHGame`
is bounded by `epsBdh d n` at the polynomial-factor budget
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q1 n) (q2 n) (T n)`, the adaptive
`IND-RID-CPA` Real-vs-Random advantage is negligible. Requires no `2 ^ n <= |Salt n|` assumption
(tracking issue #25914). -/
public theorem negligible_airom_saltedRevIbe_real_rand_of_bdh_le
    (hq₁ : PolynomiallyBounded q₁) (hq₂ : PolynomiallyBounded q₂) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : ∀ d, Negligible (epsBdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ᶠ n in Filter.atTop, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
      (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n))
          (RevIbeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
          O ((A n).online σ)) : ℝ) ≤ (epsBdh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage
        (saltedRevIbeRealGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) (A n))
        (saltedRevIbeRandGame (F := F n) (g₁ n) (q₁ n) (q₂ n) (A n)) := by
  have hQ : PolynomiallyBounded fun n => revIbeAdvQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeAdvQueries] using ((hq₁.add hq₂).add (.const 2)).mul hT
  have hExp : PolynomiallyBounded fun n => revIbeExpQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeExpQueries] using
      (((hq₁.add hq₂).add (.const 2)).mul (hT.add (.const 1))).add (.const 3)
  refine negligible_of_airom_poly (T_exp := fun n => revIbeExpQueries (q₁ n) (q₂ n) (T n)) (c := 2)
    (ε := fun d n => (((revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
      revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh d n)
    hExp (fun _ => Nat.succ_pos _) hSaltS
    (fun d => (hBdhNeg d).polynomiallyBounded_mul ((hQ.add (.const 1)).mul hQ))
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hg₂, hA, hBdh d] with n hg₂n hAn hBdhn hS0
    have hzero {s : ℕ}
        (An : RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
          (BitString (mLen n)) (mLen n) s) (hAn' : An.IsQueryBounded (T n))
        (hBn' : ∀ (O : BitFixingOracle _ _
            ((n + 1) ^ (d + 1) * (s + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)))
          (σ : BitString s),
          (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
            O (An.online σ)) : ℝ) ≤ (epsBdh d n : ℝ))
        (hs0 : s = 0) :
        (Game.advantage
          (saltedRevIbeRealGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) An)
          (saltedRevIbeRandGame (F := F n) (g₁ n) (q₁ n) (q₂ n) An) : ℝ) ≤
          ((2 : ℝ≥0) : ℝ) *
            (((((revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
              revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh d n : ℝ≥0) : ℝ) := by
      subst hs0
      let v₀ : RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n) →
          RevIbeRange (G₂ n) (mLen n) := fun _ => (0, fun _ => false)
      let O₀ : BitFixingOracle _ _ 0 := ⟨∅, le_rfl, v₀⟩
      let OP : BitFixingOracle _ _
          ((n + 1) ^ (d + 1) * (0 + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)) :=
        ⟨∅, Nat.zero_le _, v₀⟩
      refine (airom_saltedRevIbe_real_rand_pure_le_of_bdh_le (pair n) (g₁ n) (g₂ n) hg₂n
        (q₁ n) (q₂ n) O₀ An hAn' (epsBdh := (epsBdh d n : ℝ)) (by
          rw [saltedRevIbeBDHGame_congr_empty (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
            (O₁ := O₀) (O₂ := OP) rfl rfl]
          exact hBn' OP Fin.elim0)).trans_eq ?_
      push_cast
      ring
    exact hzero (A n) hAn hBdhn hS0
  · filter_upwards [hg₂, hA, hBdh d] with n hg₂n hAn hBdhn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n) :=
      Nat.succ_le_of_lt (by positivity)
    refine (airom_saltedRevIbe_real_rand_le_of_bdh_le (pair n) (g₁ n) (g₂ n) hg₂n
      (q₁ n) (q₂ n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn).trans_eq ?_
    push_cast
    ring

/-- **Sharp Asymptotic `AI-ROM` Left-vs-Right Lift.** Assuming `q1, q2, T` are polynomially
bounded, `S n / |Salt n|` is negligible, `epsBdh d` is negligible for every degree `d`, and
eventually `k |-> k * g2 n` is bijective, `A n` is `T n`-query bounded, and `saltedRevIbeBDHGame`
is bounded by `epsBdh d n` at the polynomial-factor budget
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q1 n) (q2 n) (T n)`, the adaptive
`IND-RID-CPA` Left-vs-Right advantage is negligible. Requires no `2 ^ n <= |Salt n|` assumption
(tracking issue #25914). -/
public theorem negligible_airom_saltedRevIbe_lr_of_bdh_le
    (hq₁ : PolynomiallyBounded q₁) (hq₂ : PolynomiallyBounded q₂) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : ∀ d, Negligible (epsBdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ᶠ n in Filter.atTop, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n))
          (RevIbeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
          O ((A n).online σ)) : ℝ) ≤ (epsBdh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage
        (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) false (A n))
        (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) true (A n)) := by
  have hQ : PolynomiallyBounded fun n => revIbeAdvQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeAdvQueries] using ((hq₁.add hq₂).add (.const 2)).mul hT
  have hExp : PolynomiallyBounded fun n => revIbeExpQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeExpQueries] using
      (((hq₁.add hq₂).add (.const 2)).mul (hT.add (.const 1))).add (.const 3)
  refine negligible_of_airom_poly (T_exp := fun n => revIbeExpQueries (q₁ n) (q₂ n) (T n)) (c := 4)
    (ε := fun d n => (((revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
      revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh d n)
    hExp (fun _ => Nat.succ_pos _) hSaltS
    (fun d => (hBdhNeg d).polynomiallyBounded_mul ((hQ.add (.const 1)).mul hQ))
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hg₂, hA, hBdh d] with n hg₂n hAn hBdhn hS0
    have hzero {s : ℕ}
        (An : RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
          (BitString (mLen n) × BitString (mLen n)) (mLen n) s) (hAn' : An.IsQueryBounded (T n))
        (hBn' : ∀ (O : BitFixingOracle _ _
            ((n + 1) ^ (d + 1) * (s + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)))
          (σ : BitString s),
          (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
            O (An.online σ)) : ℝ) ≤ (epsBdh d n : ℝ))
        (hs0 : s = 0) :
        (Game.advantage
          (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) false An)
          (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) true An) : ℝ) ≤
          ((4 : ℝ≥0) : ℝ) *
            (((((revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
              revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh d n : ℝ≥0) : ℝ) := by
      subst hs0
      let v₀ : RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n) →
          RevIbeRange (G₂ n) (mLen n) := fun _ => (0, fun _ => false)
      let O₀ : BitFixingOracle _ _ 0 := ⟨∅, le_rfl, v₀⟩
      let OP : BitFixingOracle _ _
          ((n + 1) ^ (d + 1) * (0 + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n)) :=
        ⟨∅, Nat.zero_le _, v₀⟩
      refine (airom_saltedRevIbe_lr_pure_le_of_bdh_le (pair n) (g₁ n) (g₂ n) hg₂n
        (q₁ n) (q₂ n) O₀ An hAn' (epsBdh := (epsBdh d n : ℝ)) (by
          rw [saltedRevIbeBDHGame_congr_empty (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
            (O₁ := O₀) (O₂ := OP) rfl rfl]
          exact hBn' OP Fin.elim0)).trans_eq ?_
      push_cast
      ring
    exact hzero (A n) hAn hBdhn hS0
  · filter_upwards [hg₂, hA, hBdh d] with n hg₂n hAn hBdhn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q₁ n) (q₂ n) (T n) :=
      Nat.succ_le_of_lt (by positivity)
    refine (airom_saltedRevIbe_lr_le_of_bdh_le (pair n) (g₁ n) (g₂ n) hg₂n
      (q₁ n) (q₂ n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn).trans_eq ?_
    push_cast
    ring

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem zmod_smul_one_bijective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  have heq : (fun k : ZMod p => k • (1 : ZMod p)) = id := funext fun k => by simp
  rw [heq]
  exact Function.bijective_id

private theorem zmod_mul_one_one_injective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Injective fun k : ZMod p => k • LinearMap.mul (ZMod p) (ZMod p) 1 1 := by
  have heq : (fun k : ZMod p => k • LinearMap.mul (ZMod p) (ZMod p) 1 1) = id :=
    funext fun k => by simp
  rw [heq]
  exact Function.injective_id

private def constPadOnline {Salt G₁ G₂ Gₜ Req : Type} {mLen : ℕ}
    (req₀ : Req) (u₀ : G₁) (k₀ : Gₜ) :
    RevIbeOnline Salt Unit Unit G₁ G₂ Gₜ Unit Req mLen := fun inp =>
  match inp.reply with
  | .init => pure (.challenge () () req₀ ())
  | _ => ProbOracleComp.query (inp.salt, .padHash () () u₀ k₀) >>= fun _ => pure (.guess false)

private theorem isQueryBounded_constPadOnline {Salt G₁ G₂ Gₜ Req : Type} {mLen : ℕ}
    (req₀ : Req) (u₀ : G₁) (k₀ : Gₜ) :
    ∀ c, (constPadOnline (Salt := Salt) (G₂ := G₂) (mLen := mLen) req₀ u₀ k₀ c).IsQueryBounded 1 :=
  fun inp => by
    dsimp only [constPadOnline]
    cases inp.reply
    · exact OracleComp.IsCostBounded.pure _ 1
    all_goals
      exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Unit Unit G₁ Gₜ =>
        RevIbeRange G₂ mLen) _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Closed `T = 1` concrete non-vacuity witness at `F = G1 = G2 = Gt = ZMod 257`,
`Salt = BitString 16`, `S = 4`, `P = 2048`, `slack = 4`: the concrete `BF-ROM`, `AI-ROM`, and
pure-ROM (`S = 0`) bounds are all strictly below `1 / 4` (hence non-vacuously `< 1`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let B₁ := constPadOnline (Salt := BitString 16) (G₂ := ZMod 257) (mLen := 1)
      (fun _ : Fin 1 => false) (0 : ZMod 257) (0 : ZMod 257)
    let B₂ := constPadOnline (Salt := BitString 16) (G₂ := ZMod 257) (mLen := 1)
      ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) (0 : ZMod 257) (0 : ZMod 257)
    let A₁ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1) 1 4 := ⟨fun _ => fun _ => false, fun _ => B₁⟩
    let A₂ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1 × BitString 1) 1 4 := ⟨fun _ => fun _ => false, fun _ => B₂⟩
    let A₀ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1) 1 0 := ⟨fun _ => Fin.elim0, fun _ => B₁⟩
    let O₂ : BitFixingOracle (RevIbeDomain (BitString 16) Unit Unit (ZMod 257) (ZMod 257))
        (RevIbeRange (ZMod 257) 1) 2048 := ⟨∅, Nat.zero_le _, fun _ => (0, fun _ => false)⟩
    (Game.advantage
      (bfromGame O₂ (saltedRevIbeRealExp (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0) B₁)
      (bfromGame O₂ (saltedRevIbeRandExp (F := ZMod 257) (1 : ZMod 257) 0 0) B₁) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeRealGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 A₁)
      (saltedRevIbeRandGame (F := ZMod 257) (1 : ZMod 257) 0 0 A₁) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeLRGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 false A₂)
      (saltedRevIbeLRGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 true A₂) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeRealGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 A₀)
      (saltedRevIbeRandGame (F := ZMod 257) (1 : ZMod 257) 0 0 A₀) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro B₁ B₂ A₁ A₂ A₀ O₂
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hbf := bfrom_saltedRevIbe_real_rand_le_of_bdh_le O₂ (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 (B := B₁)
    (isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
      (zmod_mul_one_one_injective 257) 0 0 1 O₂ () () (fun _ : Fin 1 => false) 0 0)
  have hai1 := airom_saltedRevIbe_real_rand_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 A₁
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (P := 2048) (by norm_num) (slack := 4) (by norm_num) fun O _ =>
      succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
        (zmod_mul_one_one_injective 257) 0 0 1 O () () (fun _ : Fin 1 => false) 0 0
  have hai2 := airom_saltedRevIbe_lr_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 A₂
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0)
    (P := 2048) (by norm_num) (slack := 4) (by norm_num) fun O _ =>
      succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
        (zmod_mul_one_one_injective 257) 0 0 1 O () ()
        ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0
  let O₀ : BitFixingOracle (RevIbeDomain (BitString 16) Unit Unit (ZMod 257) (ZMod 257))
      (RevIbeRange (ZMod 257) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  have hpure := airom_saltedRevIbe_real_rand_pure_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 O₀ A₀
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
      (zmod_mul_one_one_injective 257) 0 0 1 O₀ () () (fun _ : Fin 1 => false) 0 0)
  simp only [revIbeAdvQueries, revIbeExpQueries, ZMod.card, hSalt, h2pow] at hbf hai1 hai2 hpure
  norm_num at hbf hai1 hai2 hpure ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed `T = 1` asymptotic non-vacuity witness using `Nat.exists_infinite_primes (2 ^ n)`,
`Salt n = BitString (n + 1)`, `S n = n`, `T n = 1`, `q1 n = q2 n = 0`, exercising both
`negligible_airom_saltedRevIbe_real_rand_of_bdh_le` and
`negligible_airom_saltedRevIbe_lr_of_bdh_le`. -/
private example :
    let p : ℕ → ℕ := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose
    haveI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
    let A₁ : ∀ n, RevIbeAdversary (BitString (n + 1)) Unit Unit (ZMod (p n)) (ZMod (p n))
        (ZMod (p n)) Unit (BitString 1) 1 n := fun _ =>
      ⟨fun _ => fun _ => false, fun _ => constPadOnline (fun _ : Fin 1 => false) 0 0⟩
    let A₂ : ∀ n, RevIbeAdversary (BitString (n + 1)) Unit Unit (ZMod (p n)) (ZMod (p n))
        (ZMod (p n)) Unit (BitString 1 × BitString 1) 1 n := fun _ =>
      ⟨fun _ => fun _ => false, fun _ =>
        constPadOnline ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0⟩
    (Negligible fun n =>
      Game.advantage
        (saltedRevIbeRealGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 (A₁ n))
        (saltedRevIbeRandGame (F := ZMod (p n)) (1 : ZMod (p n)) 0 0 (A₁ n))) ∧
    (Negligible fun n =>
      Game.advantage
        (saltedRevIbeLRGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 false (A₂ n))
        (saltedRevIbeLRGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 true (A₂ n))) := by
  intro p A₁ A₂
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
    ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
  have hp_ge : ∀ n, 2 ^ n ≤ p n := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose_spec.1
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) := by
    have hcard : ∀ n, (Fintype.card (BitString (n + 1)) : ℝ≥0) = (2 : ℝ≥0) ^ (n + 1) := fun n => by
      simp [BitString]
    simp_rw [hcard, div_eq_mul_inv]
    exact (by negligible : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹).polynomiallyBounded_mul
      PolynomiallyBounded.id
  have hBdhNeg : Negligible fun n => ((p n : ℝ≥0)⁻¹) := by
    refine negligible_of_eventually_le (by negligible : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    exact inv_anti₀ hpos (by exact_mod_cast hp_ge n)
  refine ⟨?_, ?_⟩
  · refine negligible_airom_saltedRevIbe_real_rand_of_bdh_le (epsBdh := fun _ n => (p n : ℝ≥0)⁻¹)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1)
      hSaltS (fun _ => hBdhNeg) (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
      (fun _ => 1) (fun _ => 1)
      (Filter.Eventually.of_forall fun n => zmod_smul_one_bijective (p n)) A₁
      (Filter.Eventually.of_forall fun _ =>
        AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_constPadOnline _ _ _)
      (fun _ => Filter.Eventually.of_forall fun n O _ => ?_)
    have hb := succProbability_saltedRevIbeBDHGame_const_pad_le
      (LinearMap.mul (ZMod (p n)) (ZMod (p n))) 1 1 (zmod_mul_one_one_injective (p n)) 0 0 1
      O () () (fun _ : Fin 1 => false) 0 0
    rw [ZMod.card, one_div] at hb
    exact hb
  · refine negligible_airom_saltedRevIbe_lr_of_bdh_le (epsBdh := fun _ n => (p n : ℝ≥0)⁻¹)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1)
      hSaltS (fun _ => hBdhNeg) (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
      (fun _ => 1) (fun _ => 1)
      (Filter.Eventually.of_forall fun n => zmod_smul_one_bijective (p n)) A₂
      (Filter.Eventually.of_forall fun _ =>
        AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_constPadOnline _ _ _)
      (fun _ => Filter.Eventually.of_forall fun n O _ => ?_)
    have hb := succProbability_saltedRevIbeBDHGame_const_pad_le
      (LinearMap.mul (ZMod (p n)) (ZMod (p n))) 1 1 (zmod_mul_one_one_injective (p n)) 0 0 1
      O () () ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0
    rw [ZMod.card, one_div] at hb
    exact hb

end Cslib.Crypto.AIROM.SaltedRevocableIBE
