/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.RoundProtocol
public import CslibFrontier.Computability.Communication.TopDown.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korten's top-down adversary

A protocol with `d` messages of at most `m` bits cannot separate a density rectangle of small
rate: by induction on the messages, each message leaves a density rectangle, at the end no
coordinate separates it, and the deficits grow as `194 ^ i k` and the rates as
`(32768 · 194 ^ d k) ^ i p` (`RoundProtocol.not_solves_bounded_density`)
[Korten, Sections 2 to 4][Korten2026]. When the starting sets are density limits of each other,
the first message needs no mirror step, which saves one round
(`RoundProtocol.not_solves_bilateral_density`).

## Main results

* `Cslib.Communication.RoundProtocol.not_solves_density`: the adversary, for general parameters.
* `Cslib.Communication.RoundProtocol.not_solves_bounded_density`: with explicit parameters.
* `Cslib.Communication.RoundProtocol.not_solves_bilateral_split`: from split mutual density limits,
  with the triangular `194 ^ (d * (d - 1) / 2)` exponent.
* `Cslib.Communication.RoundProtocol.not_solves_bilateral_density`: from mutual density limits,
  with one more message.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
-/

public section

namespace Cslib.Communication.RoundProtocol

open Cslib.BitString

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]

omit [Fintype ι] [DecidableEq ι] [Fintype M] in
/-- If Alice's message is the constant `a` on `X' ⊆ X`, then the continuation after `a` solves the
game on `X' × Y`. -/
private theorem solves_next_of_alice {d : ℕ} {send : (ι → Bool) → M}
    {next : M → KWRoundProtocol ι M d} {X X' Y : Finset (ι → Bool)}
    (hsol : (RoundProtocol.alice send next).Solves DiffersAt X Y) (hsub : X' ⊆ X) {a : M}
    (hsend : ∀ x ∈ X', send x = a) : (next a).Solves DiffersAt X' Y :=
  fun x hx y hy => by simpa only [run, hsend x hx] using hsol x (hsub hx) y hy

omit [Fintype ι] [DecidableEq ι] [Fintype M] in
/-- If Bob's message is the constant `a` on `Y' ⊆ Y`, then the continuation after `a` solves the
game on `X × Y'`. -/
private theorem solves_next_of_bob {d : ℕ} {send : (ι → Bool) → M}
    {next : M → KWRoundProtocol ι M d} {X Y Y' : Finset (ι → Bool)}
    (hsol : (RoundProtocol.bob send next).Solves DiffersAt X Y) (hsub : Y' ⊆ Y) {a : M}
    (hsend : ∀ y ∈ Y', send y = a) : (next a).Solves DiffersAt X Y' :=
  fun x hx y hy => by simpa only [run, hsend y hy] using hsol x hx y (hsub hy)

/-- **Korten's adversary**: a protocol with `d` messages of at most `m` bits does not separate a
density rectangle of rate `p 0` and deficit `k 0` when the parameters grow fast enough,
`1 ≤ k i`, `k (i + 1) ≥ max (194 k i) (2 k i + 2 + m)` and `p (i + 1) ≥ 32768 k i p i`, and the
rates stay at most `1 / 4`. -/
theorem not_solves_density {d : ℕ} (P : KWRoundProtocol ι M d)
    {X Y : Finset (ι → Bool)} {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m)
    (k p : ℕ → ℝ)
    (hstep : ∀ i < d, 1 ≤ k i ∧ 194 * k i ≤ k (i + 1) ∧
      2 * k i + 2 + m ≤ k (i + 1) ∧ 32768 * k i * p i ≤ p (i + 1))
    (hcap : ∀ i ≤ d, p i ≤ 1 / 4) (h : DensityRectangle X Y (p 0) (k 0)) :
    ¬ P.Solves DiffersAt X Y := by
  intro hsol
  induction d generalizing X Y k p with
  | zero =>
    cases P with
    | output i => exact h.not_separated (by linarith [hcap 0 (by omega)]) i hsol
  | succ d ih =>
    cases P with
    | output i => exact h.not_separated (by linarith [hcap 0 (by omega)]) i hsol
    | alice send next =>
      have hs := hstep 0 (by omega)
      obtain ⟨a, X', hsub, hsend, hnew⟩ := h.select_left_message send hM
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (hcap 1 (by omega))
      exact ih (next a) (fun i => k (i + 1)) (fun i => p (i + 1))
        (fun i hi => hstep (i + 1) (by omega))
        (fun i hi => hcap (i + 1) (by omega)) hnew (solves_next_of_alice hsol hsub hsend)
    | bob send next =>
      have hs := hstep 0 (by omega)
      obtain ⟨a, Y', hsub, hsend, hnew⟩ := h.swap.select_left_message send hM
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (hcap 1 (by omega))
      exact ih (next a) (fun i => k (i + 1)) (fun i => p (i + 1))
        (fun i hi => hstep (i + 1) (by omega))
        (fun i hi => hcap (i + 1) (by omega)) hnew.swap (solves_next_of_bob hsol hsub hsend)

private theorem tri_succ (i : ℕ) : (i + 1) * i / 2 = i * (i - 1) / 2 + i := by
  cases i with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem tri_mono {i j : ℕ} (h : i ≤ j) : i * (i - 1) / 2 ≤ j * (j - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem triangular_le_bounded_budget (d : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * k) ^ d ≤ (32768 * (194 : ℝ) ^ d * k) ^ d := by
  have htri : d * (d - 1) / 2 ≤ d * d :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left d (Nat.sub_le d 1))
  calc (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * k) ^ d
      ≤ (194 : ℝ) ^ (d * d) * (32768 * k) ^ d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) htri) (by positivity)
    _ = ((194 : ℝ) ^ d) ^ d * (32768 * k) ^ d := by rw [pow_mul]
    _ = (32768 * (194 : ℝ) ^ d * k) ^ d := by rw [← mul_pow]; congr 1; ring

private theorem not_solves_triangular_density {d : ℕ} (P : KWRoundProtocol ι M d)
    {X Y : Finset (ι → Bool)} {m k p : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hk : 1 ≤ k) (hmk : m + 1 ≤ k)
    (hbudget : (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * k) ^ d * p ≤ 1 / 4)
    (h : DensityRectangle X Y p k) : ¬ P.Solves DiffersAt X Y := by
  let K (i : ℕ) : ℝ := (194 : ℝ) ^ i * k
  let B (i : ℕ) : ℝ := (194 : ℝ) ^ (i * (i - 1) / 2) * (32768 * k) ^ i * p
  have hp : 0 ≤ p := let ⟨_, hr, hrp, _⟩ := h.2.2.2.2; hr.le.trans hrp
  have hK (i : ℕ) : k ≤ K i := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hKsucc (i : ℕ) : K (i + 1) = 194 * K i := by dsimp [K]; rw [pow_succ]; ring
  have hBsucc (i : ℕ) : B (i + 1) = 32768 * K i * B i := by
    dsimp [B, K]
    rw [tri_succ, pow_add, pow_succ]
    ring
  apply P.not_solves_density hM K B
  · intro i _
    refine ⟨hk.trans (hK i), (hKsucc i).ge, by linarith [hKsucc i, hK i], (hBsucc i).ge⟩
  · intro i hi
    have h1 : (194 : ℝ) ^ (i * (i - 1) / 2) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) :=
      pow_le_pow_right₀ (by norm_num) (tri_mono hi)
    have h2 : (32768 * k) ^ i ≤ (32768 * k) ^ d :=
      pow_le_pow_right₀ (by linarith) hi
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (by positivity) (by positivity)) hp).trans hbudget
  · simpa only [K, B, zero_mul, Nat.zero_div, pow_zero, one_mul] using h

/-- Korten's adversary with explicit parameters: a protocol with `d` messages of at most `m` bits
does not separate a density rectangle of rate `p` and deficit `k ≥ max 1 (m + 1)` when
`(32768 · 194 ^ d k) ^ d p ≤ 1 / 4`. -/
theorem not_solves_bounded_density {d : ℕ} (P : KWRoundProtocol ι M d)
    {X Y : Finset (ι → Bool)} {m k p : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hk : 1 ≤ k) (hmk : m + 1 ≤ k)
    (hbudget : (32768 * (194 : ℝ) ^ d * k) ^ d * p ≤ 1 / 4)
    (h : DensityRectangle X Y p k) : ¬ P.Solves DiffersAt X Y :=
  have hp : 0 ≤ p := let ⟨_, hr, hrp, _⟩ := h.2.2.2.2; hr.le.trans hrp
  P.not_solves_triangular_density hM hk hmk
    ((mul_le_mul_of_nonneg_right (triangular_le_bounded_budget d (by linarith)) hp).trans hbudget) h

/-- **Korten's bilateral adversary with split limit subsets and triangular exponent**:
if `X ⊆ A₀` and `Y ⊆ A₁` are nonempty sets of deficit at most `k` such that every point of
`X` is a `(p, k)`-limit of `A₁` and every point of `Y` is a `(p, k)`-limit of `A₀` (with `p > 0`),
then no `(d + 1)`-round protocol over an alphabet of size at most `2 ^ m` (`m ≥ 0`) separates
`A₀ × A₁` whenever `194 ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d * p ≤ 1 / 4`. -/
theorem not_solves_bilateral_split {d : ℕ} (P : KWRoundProtocol ι M (d + 1))
    {A₀ A₁ X Y : Finset (ι → Bool)} {m p k : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m) (hp : 0 < p)
    (hXA₀ : X ⊆ A₀) (hYA₁ : Y ⊆ A₁) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXdef : uniformDeficit X ≤ k) (hYdef : uniformDeficit Y ≤ k)
    (hXlim : ∀ x ∈ X, IsDensityLimit A₁ p k x) (hYlim : ∀ y ∈ Y, IsDensityLimit A₀ p k y)
    (hbudget : (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d * p ≤ 1 / 4) :
    ¬ P.Solves DiffersAt A₀ A₁ := by
  classical
  by_cases hk : 1 ≤ k
  · have hA₀ne : A₀.Nonempty := hXne.mono hXA₀
    have hA₁ne : A₁.Nonempty := hYne.mono hYA₁
    have hA₀def : uniformDeficit A₀ ≤ k := (uniformDeficit_le_iff hA₀ne).mpr <|
      ((uniformDeficit_le_iff hXne).mp hXdef).trans (Nat.cast_le.mpr (Finset.card_le_card hXA₀))
    have hA₁def : uniformDeficit A₁ ≤ k := (uniformDeficit_le_iff hA₁ne).mpr <|
      ((uniformDeficit_le_iff hYne).mp hYdef).trans (Nat.cast_le.mpr (Finset.card_le_card hYA₁))
    have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
    have hC : (1 : ℝ) ≤ (32768 * (m + k)) ^ d := one_le_pow₀ (by linarith)
    have hcap : p ≤ 1 / 4 :=
      (le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le h194 hC)).trans hbudget
    have halice (A B X' : Finset (ι → Bool)) (hXA : X' ⊆ A) (hX'ne : X'.Nonempty)
        (hBne : B.Nonempty) (hX'def : uniformDeficit X' ≤ k) (hBdef : uniformDeficit B ≤ k)
        (hlim : ∀ x ∈ X', IsDensityLimit B p k x) (send : (ι → Bool) → M)
        (next : M → KWRoundProtocol ι M d)
        (hsol' : (RoundProtocol.alice send next).Solves DiffersAt A B) : False := by
      obtain ⟨a, hne, hdef⟩ := exists_uniformDeficit_fiber_le X' hX'ne send hM
      exact (next a).not_solves_triangular_density hM (k := m + k) (by linarith) (by linarith)
        hbudget
        ⟨hne, hBne, by linarith, by linarith, p, hp, le_rfl, Or.inl fun x hx =>
          (hlim x (Finset.mem_filter.mp hx).1).mono_right hp.le (by linarith) (by linarith)⟩
        (solves_next_of_alice hsol' ((Finset.filter_subset _ X').trans hXA)
          fun _ hx => (Finset.mem_filter.mp hx).2)
    intro hsol
    cases P with
    | output i =>
      exact DensityRectangle.not_separated ⟨hXne, hA₁ne, hXdef, hA₁def, p, hp, le_rfl, Or.inl hXlim⟩
        (by linarith) i fun x hx y hy => hsol x (hXA₀ hx) y hy
    | alice send next =>
      exact halice A₀ A₁ X hXA₀ hXne hA₁ne hXdef hA₁def hXlim send next hsol
    | bob send next =>
      exact halice A₁ A₀ Y hYA₁ hYne hA₀ne hYdef hA₀def hYlim send (fun a => (next a).swapPlayers)
        (fun y hy x hx => by
          simpa only [RoundProtocol.run_alice, RoundProtocol.run_bob,
            RoundProtocol.run_swapPlayers, DiffersAt] using (hsol x hx y hy).symm)
  · intro hsol
    have hlt (Z : Finset (ι → Bool)) (hZne : Z.Nonempty) (hZdef : uniformDeficit Z ≤ k) :
        (Fintype.card (ι → Bool) : ℝ) < 2 * Z.card := by
      have h1 : (2 : ℝ) ^ ((Fintype.card ι : ℝ) - 1) < Z.card :=
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)).trans_le
          ((uniformDeficit_le_iff hZne).mp hZdef)
      have h2 : (2 : ℝ) ^ ((Fintype.card ι : ℝ) - 1) = (Fintype.card (ι → Bool) : ℝ) / 2 := by
        rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_one,
          Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    have hsum : Fintype.card (ι → Bool) < X.card + Y.card := by
      have hx := hlt X hXne hXdef
      have hy := hlt Y hYne hYdef
      exact_mod_cast (by linarith : (Fintype.card (ι → Bool) : ℝ) < X.card + Y.card)
    have hinter : (X ∩ Y).Nonempty := Finset.card_pos.mp <| by
      have hu := Finset.card_le_univ (X ∪ Y)
      have hci := Finset.card_union_add_card_inter X Y
      omega
    obtain ⟨z, hz⟩ := hinter
    obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
    exact hsol z (hXA₀ hzX) z (hYA₁ hzY) rfl

/-- **Korten's adversary from mutual limits**: if `X` and `Y` are nonempty of deficit at most
`k ≥ 1` and their points are `(p, k)`-limits of each other for a rate `p > 0`, then a protocol with
`d + 1` messages of at most `m ≥ 0` bits does not separate them when
`(32768 · 194 ^ d (m + k)) ^ d p ≤ 1 / 4`. -/
theorem not_solves_bilateral_density {d : ℕ} (P : KWRoundProtocol ι M (d + 1))
    {X Y : Finset (ι → Bool)} {m p k : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m) (hk : 1 ≤ k) (hp : 0 < p)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdX : uniformDeficit X ≤ k) (hdY : uniformDeficit Y ≤ k)
    (hleft : ∀ x ∈ X, IsDensityLimit Y p k x) (hright : ∀ y ∈ Y, IsDensityLimit X p k y)
    (hbudget : (32768 * (194 : ℝ) ^ d * (m + k)) ^ d * p ≤ 1 / 4) :
    ¬ P.Solves DiffersAt X Y :=
  P.not_solves_bilateral_split hM hm hp Finset.Subset.rfl Finset.Subset.rfl hX hY hdX hdY
    hleft hright <|
    (mul_le_mul_of_nonneg_right (triangular_le_bounded_budget d (by linarith)) hp.le).trans hbudget

end Cslib.Communication.RoundProtocol
