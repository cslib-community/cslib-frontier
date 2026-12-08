/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS.Concrete
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LucasLehmer

/-!
# Tests of the security threshold of bivariate key predistribution

The tests are proved over `ZMod p` for any prime `p` and any threshold `t` and are then read at
`p = 7`, `t = 2` and at the Mersenne prime `p = 2 ^ 127 - 1`, `t = 1000`. Every parameter is
instantiated and no security hypothesis is assumed: the field, its primality (by `decide` for `7`,
by the Lucas–Lehmer test for `2 ^ 127 - 1`), the helpers `0, …, t` and the target pair `t + 1`,
`t + 2` of the attack.

An adversary with at most `q ≤ t` adaptive requests has advantage `0` (`kps_secure`). At `t + 1`
requests no error below `1 - 1 / p` holds (`kps_sharp`), where `CorruptMatch corrupt` restricts
admitted adversaries to the per-party request kind prescribed by `corrupt`; in particular the
threshold cannot be raised to `t + 1` (`kps_threshold`), including purely key-leak (`Sum.isRight`)
and purely corruption (`Sum.isLeft`) classes. This needs `t + 3 ≤ p`, so that the helpers and the
target are distinct parties.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteBlundoKps

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Parameters -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ^ 127 - 1` is prime, by the Lucas–Lehmer test. -/
local instance : Fact (Nat.Prime (2 ^ 127 - 1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

/-- Randomized adaptive adversaries against the scheme over `ZMod p`. -/
abbrev KpsAdversary (p : ℕ) : Type := ℕ → PMF (BlundoKPS.Strategy (ZMod p))

/-- The key-indistinguishability game over `ZMod p` with threshold `t`. -/
noncomputable abbrev kpsGame (p t : ℕ) [Fact p.Prime] (real : Bool) (A : KpsAdversary p)
    (κ : ℕ) : Game :=
  BlundoKPS.keyGame t real (A κ)

/-- Predicate on requests admitting `Sum.inl x` only when `corrupt x = true` and `Sum.inr (x, _)`
only when `corrupt x = false`. -/
abbrev CorruptMatch {p : ℕ} (corrupt : ZMod p → Bool) : BlundoKPS.Request (ZMod p) → Prop
  | .inl x => corrupt x = true
  | .inr q => corrupt q.1 = false

/-- Adversaries with at most `q` requests, all satisfying `reqPred`. -/
abbrev KpsWithin (p : ℕ) (reqPred : BlundoKPS.Request (ZMod p) → Prop)
    (κ q : ℕ) (A : KpsAdversary p) : Prop :=
  ∀ P ∈ (A κ).support,
    BlundoKPS.IsRequestBounded P q ∧
      ∀ k, OracleComp.QueriesSatisfy reqPred (P >>= fun g => g.test k)

/-- The helper parties `0, …, t`. -/
private def helpers (p t : ℕ) : List (ZMod p) := (List.range (t + 1)).map Nat.cast

private theorem natCast_inj_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) :
    a = b := by
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, h]

private theorem helpers_length (p t : ℕ) : (helpers p t).length = t + 1 := by
  simp [helpers]

private theorem helpers_nodup {p t : ℕ} (ht : t < p) : (helpers p t).Nodup :=
  List.nodup_range.map_on fun a ha b hb h =>
    natCast_inj_of_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) h

private theorem natCast_notMem_helpers {p t n : ℕ} (htn : t < n) (hn : n < p) :
    (n : ZMod p) ∉ helpers p t := fun h => by
  obtain ⟨a, ha, hab⟩ := List.mem_map.mp h
  have hat := List.mem_range.mp ha
  have := natCast_inj_of_lt (by omega) hn hab
  omega

/-! ### The threshold -/

/-- At most `t` adaptive requests satisfying `reqPred` give advantage `0`. -/
theorem kps_secure (p t : ℕ) [Fact p.Prime] (reqPred : BlundoKPS.Request (ZMod p) → Prop) :
    Game.IndistinguishableWithin (kpsGame p t true) (kpsGame p t false)
      (KpsWithin p reqPred) (fun _ q => if q ≤ t then 0 else 1) := by
  intro κ q A hA
  exact BlundoKPS.keyGame_indistinguishableWithin (F := fun _ => ZMod p) (fun _ => t) κ q A
    fun P hP => (hA P hP).1

/-- No error below `1 - 1 / p` holds at `t + 1` requests: `interpolationAttack corrupt` reaches it
with the helpers `0, …, t` on the pair `t + 1`, `t + 2`, within the request class
`KpsWithin p (CorruptMatch corrupt)`. -/
theorem kps_sharp (p t : ℕ) [Fact p.Prime] (ht : t + 3 ≤ p) (corrupt : ZMod p → Bool)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε 0 (t + 1) < 1 - (p : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (kpsGame p t true) (kpsGame p t false)
        (KpsWithin p (CorruptMatch corrupt)) ε :=
  fun H => by
    have hadv := BlundoKPS.advantage_keyGame_interpolationAttack (t := t) corrupt
      (helpers_nodup (p := p) (t := t) (by omega)) (helpers_length p t).ge
      (natCast_notMem_helpers (n := t + 1) (by omega) (by omega))
      (natCast_notMem_helpers (n := t + 2) (by omega) (by omega))
    rw [ZMod.card] at hadv
    have hle := H 0 (t + 1) (fun _ => PMF.pure (BlundoKPS.interpolationAttack corrupt
      (helpers p t) ((t + 1 : ℕ) : ZMod p) ((t + 2 : ℕ) : ZMod p))) fun P hP => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hP
        subst hP
        refine ⟨?_, ?_⟩
        · have hb := BlundoKPS.isRequestBounded_interpolationAttack corrupt (helpers p t)
            ((t + 1 : ℕ) : ZMod p) ((t + 2 : ℕ) : ZMod p)
          rwa [helpers_length] at hb
        · refine fun k => BlundoKPS.queriesSatisfy_interpolationAttack corrupt (fun x _ => ?_) k
          cases hc : corrupt x <;> simp [CorruptMatch, hc]
    exact absurd (hadv.ge.trans hle) (not_le.mpr hε)

/-- The threshold cannot be raised to `t + 1` requests for the class
`KpsWithin p (CorruptMatch corrupt)`. -/
theorem kps_threshold (p t : ℕ) [Fact p.Prime] (ht : t + 3 ≤ p) (corrupt : ZMod p → Bool) :
    ¬ Game.IndistinguishableWithin (kpsGame p t true) (kpsGame p t false)
        (KpsWithin p (CorruptMatch corrupt)) (fun _ q => if q ≤ t + 1 then 0 else 1) :=
  kps_sharp p t ht corrupt (by
    rw [ite_eq_left le_rfl]
    exact tsub_pos_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < p by omega))))

/-! ### The instances `p = 7`, `t = 2` and `p = 2 ^ 127 - 1`, `t = 1000` -/

example :
    Game.IndistinguishableWithin (kpsGame 7 2 true) (kpsGame 7 2 false)
      (KpsWithin 7 fun _ => True) (fun _ q => if q ≤ 2 then 0 else 1) :=
  kps_secure 7 2 _

/-- Three leaked keys and no corruption break the threshold `2`. -/
example :
    ¬ Game.IndistinguishableWithin (kpsGame 7 2 true) (kpsGame 7 2 false)
        (KpsWithin 7 fun r => r.isRight = true) (fun _ q => if q ≤ 2 + 1 then 0 else 1) :=
  fun H => kps_threshold 7 2 (by norm_num) (fun _ => false) fun κ q A hA => H κ q A fun P hP =>
    ⟨(hA P hP).1, fun k => ((hA P hP).2 k).mono fun r hr => by
      cases r <;> simp [CorruptMatch] at hr ⊢⟩

example :
    Game.IndistinguishableWithin (kpsGame (2 ^ 127 - 1) 1000 true)
      (kpsGame (2 ^ 127 - 1) 1000 false) (KpsWithin (2 ^ 127 - 1) fun _ => True)
      (fun _ q => if q ≤ 1000 then 0 else 1) :=
  kps_secure _ 1000 _

/-- A coalition of `1001` corrupted parties breaks the threshold `1000`. -/
example :
    ¬ Game.IndistinguishableWithin (kpsGame (2 ^ 127 - 1) 1000 true)
        (kpsGame (2 ^ 127 - 1) 1000 false) (KpsWithin (2 ^ 127 - 1) fun r => r.isLeft = true)
        (fun _ q => if q ≤ 1000 + 1 then 0 else 1) :=
  fun H => kps_threshold _ 1000 (by norm_num) (fun _ => true) fun κ q A hA => H κ q A fun P hP =>
    ⟨(hA P hP).1, fun k => ((hA P hP).2 k).mono fun r hr => by
      cases r <;> simp [CorruptMatch] at hr ⊢⟩

end CslibFrontierTests.Crypto.ConcreteBlundoKps
