/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Table-Potential Martingale for `fvoprf`

This internal helper module proves a sharp adaptive upper bound on the probability that any
`tS`-call-bounded simulator `S` interacting with `fvoprf gen outBits` at `C = {0}` produces a
single key `pk : Key` whose lazy random-oracle table `s'.table` matches all `m >= 1` distinct
`(x, y)` target pairs.

The proof assigns each touched, alive key `pk` weight `p ^ rem`, where
`p = (2 ^ outBits kappa)^(-1)` and `rem` is the number of unmatched target inputs for `pk`.
Every fresh `evalTable` call on `(some pk, x)` preserves expected weight for existing keys and
contributes at most `p ^ m` when `pk` is touched for the first time, giving an exact upper bound
of `(b * tS) * p ^ m` after at most `b` adversary activations of budget `tS`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded`: counts only adversary-port queries (ignoring
  private random draws and party-port queries) in an `execSpec` program.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.mono`: monotonicity of `AdvBounded` in the bound.
* `Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.sample_bind`,
  `Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.bind`: closure under private sampling and sequencing.
* `Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_true_le_of_matchesTargets`: concrete
  `NNReal` bound `(b * tS) * (2 ^ outBits kappa)^(-1) ^ targets.length` on any event implying a
  single-key table match of all distinct targets.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

/-! ### Adversary-port query counting -/

/-- Upper bound on the number of adversary-port queries (`.inr (.inr _)`) executed by a
`ProbOracleComp (execSpec ...)` program; private random draws and party-port queries are free. -/
@[expose] def AdvBounded {n : ℕ} {In Out AdvQ AdvR α : Type} (b : ℕ) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) α → Prop
  | .pure _ => True
  | .liftBind (Sum.inl _) k => ∀ r, AdvBounded b (k r)
  | .liftBind (Sum.inr (Sum.inl _)) k => ∀ r, AdvBounded b (k r)
  | .liftBind (Sum.inr (Sum.inr _)) k => 0 < b ∧ ∀ r, AdvBounded (b - 1) (k r)

/-- Monotonicity of `AdvBounded` in the adversary-query budget. -/
theorem AdvBounded.mono {n : ℕ} {In Out AdvQ AdvR α : Type} {b₁ b₂ : ℕ}
    (hle : b₁ ≤ b₂) : ∀ {prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α},
      AdvBounded b₁ prog → AdvBounded b₂ prog
  | .pure _, _ => trivial
  | .liftBind (Sum.inl _) _, h => fun r => AdvBounded.mono hle (h r)
  | .liftBind (Sum.inr (Sum.inl _)) _, h => fun r => AdvBounded.mono hle (h r)
  | .liftBind (Sum.inr (Sum.inr _)) _, ⟨hpos, h⟩ =>
    ⟨lt_of_lt_of_le hpos hle, fun r => AdvBounded.mono (Nat.sub_le_sub_right hle 1) (h r)⟩

/-- Private sampling consumes zero adversary-port queries. -/
theorem AdvBounded.sample_bind {n : ℕ} {In Out AdvQ AdvR α β : Type} {b : ℕ}
    (p : ProbComp α) (k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β)
    (hk : ∀ a, AdvBounded b (k a)) :
    AdvBounded b (ProbOracleComp.sample p >>= k) := by
  induction p with
  | pure a => exact hk a
  | liftBind _ _ ih => exact fun r => ih r

/-- Sequential composition adds adversary-port query budgets. -/
theorem AdvBounded.bind {n : ℕ} {In Out AdvQ AdvR α β : Type} {b₁ b₂ : ℕ}
    (p : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β)
    (hp : AdvBounded b₁ p) (hk : ∀ a, AdvBounded b₂ (k a)) :
    AdvBounded (b₁ + b₂) (p >>= k) := by
  induction p generalizing b₁ with
  | pure a => exact AdvBounded.mono (Nat.le_add_left _ _) (hk a)
  | liftBind q _ ih =>
    rcases q with _ | qE
    · exact fun r => ih r (hp r)
    · rcases qE with _ | _
      · exact fun r => ih r (hp r)
      · rcases hp with ⟨hpos, hr⟩
        exact ⟨by omega, fun r => AdvBounded.mono (by omega) (ih r (hr r))⟩

/-! ### Private `ENNReal` expectation and lookup helpers -/

private theorem tsum_pmf_pure {α : Type} (a : α) (f : α → ℝ≥0∞) :
    ∑' x, PMF.pure a x * f x = f a := by
  classical
  have h : ∀ x, PMF.pure a x * f x = if x = a then f a else 0 := fun x => by
    by_cases hx : x = a <;> simp [PMF.pure_apply, hx]
  simp_rw [h]
  exact tsum_ite_eq a (fun _ => f a)

private theorem tsum_pmf_map {α β : Type} (m : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' y, m.map g y * f y = ∑' x, m x * f (g x) := by
  classical
  have h : ∀ y, m.map g y * f y = ∑' x, if y = g x then m x * f (g x) else 0 := fun y => by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hy : y = g x <;> simp [hy]
  simp_rw [h]
  rw [tsum_comm]
  exact tsum_congr fun x => tsum_ite_eq (g x) (fun _ => m x * f (g x))

private theorem tsum_pmf_bind {α β : Type} (m : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' y, m.bind k y * f y = ∑' x, m x * ∑' y, k x y * f y := by
  have h1 : ∀ y, m.bind k y * f y = ∑' x, m x * (k x y * f y) := fun y => by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => mul_assoc _ _ _
  simp_rw [h1]
  rw [tsum_comm]
  exact tsum_congr fun x => ENNReal.tsum_mul_left

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {tab : List (α × β)} {k : α} {v : β} (h : tab.lookup k = some v) : (k, v) ∈ tab := by
  induction tab with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨ek, ev⟩
    simp only [List.lookup_cons] at h
    by_cases heq : k = ek
    · rw [beq_iff_eq.mpr heq] at h
      have hv : ev = v := Option.some.inj h
      subst heq hv
      exact List.mem_cons_self
    · rw [beq_false_of_ne heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_cons_of_ne {α β : Type} [BEq α] [LawfulBEq α]
    (k k' : α) (v : β) (tab : List (α × β)) (hne : k' ≠ k) :
    ((k, v) :: tab).lookup k' = tab.lookup k' := by
  simp [List.lookup_cons, beq_false_of_ne hne]

/-! ### Private `ENNReal` table-potential martingale -/

private def keyTouched {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : Bool :=
  ts.any fun pair => (tab.lookup (some pk, pair.1)).isSome

private def keyAlive {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : Bool :=
  ts.all fun pair =>
    match tab.lookup (some pk, pair.1) with
    | none => true
    | some v => v == pair.2

private def keyRem {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : ℕ :=
  (ts.filter fun pair => (tab.lookup (some pk, pair.1)).isNone).length

private noncomputable def keyWeight {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key)
    (tab : List ((Option Key × List Bool) × ℕ)) : ℝ≥0∞ :=
  if keyTouched ts pk tab && keyAlive ts pk tab then p ^ keyRem ts pk tab else 0

private def tableKeys {Key : Type} [DecidableEq Key]
    (tab : List ((Option Key × List Bool) × ℕ)) : Finset Key :=
  (tab.filterMap fun entry => entry.1.1).toFinset

private noncomputable def tablePotential {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ))
    (tab : List ((Option Key × List Bool) × ℕ)) : ℝ≥0∞ :=
  ∑ pk ∈ tableKeys tab, keyWeight p ts pk tab

private theorem nodup_fst_unique {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    {p₁ p₂ : List Bool × ℕ} (h₁ : p₁ ∈ ts) (h₂ : p₂ ∈ ts) (hfst : p₁.1 = p₂.1) :
    p₁ = p₂ := by
  induction ts with
  | nil => cases h₁
  | cons _ _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, htail⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨p₂, h₂', hfst.symm⟩) hnot
    · exact absurd (List.mem_map.mpr ⟨p₁, h₁', hfst⟩) hnot
    · exact ih htail h₁' h₂'

private theorem list_any_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _ => rfl
  | x :: _, h => by
    simp [h x List.mem_cons_self, list_any_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: _, h => by
    simp [h x List.mem_cons_self, list_all_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem list_filter_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filter f = xs.filter g
  | [], _ => rfl
  | x :: _, h => by
    have hx := h x List.mem_cons_self
    have hrest := list_filter_congr fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons, hx, hrest]

private theorem keyWeight_cons_other_key {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (ok : Option Key) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) (hne : ok ≠ some pk) :
    keyWeight p ts pk (((ok, x), y) :: tab) = keyWeight p ts pk tab := by
  have hlu : ∀ x' : List Bool, (((ok, x), y) :: tab).lookup (some pk, x') =
      tab.lookup (some pk, x') := fun x' =>
    lookup_cons_of_ne (ok, x) (some pk, x') y tab fun heq => hne (congrArg Prod.fst heq).symm
  have ht : keyTouched ts pk (((ok, x), y) :: tab) = keyTouched ts pk tab :=
    list_any_congr fun pair _ => by rw [hlu pair.1]
  have ha : keyAlive ts pk (((ok, x), y) :: tab) = keyAlive ts pk tab :=
    list_all_congr fun pair _ => by rw [hlu pair.1]
  have hr : keyRem ts pk (((ok, x), y) :: tab) = keyRem ts pk tab := by
    simp only [keyRem]
    congr 1
    exact list_filter_congr fun pair _ => by rw [hlu pair.1]
  simp only [keyWeight, ht, ha, hr]

private theorem keyWeight_cons_not_mem {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) (hnot : x ∉ ts.map Prod.fst) :
    keyWeight p ts pk (((some pk, x), y) :: tab) = keyWeight p ts pk tab := by
  have hlu : ∀ pair ∈ ts, (((some pk, x), y) :: tab).lookup (some pk, pair.1) =
      tab.lookup (some pk, pair.1) := fun pair hp =>
    lookup_cons_of_ne _ _ y tab fun heq => hnot (List.mem_map.mpr ⟨pair, hp, congrArg Prod.snd heq⟩)
  have ht : keyTouched ts pk (((some pk, x), y) :: tab) = keyTouched ts pk tab :=
    list_any_congr fun pair hp => by rw [hlu pair hp]
  have ha : keyAlive ts pk (((some pk, x), y) :: tab) = keyAlive ts pk tab :=
    list_all_congr fun pair hp => by rw [hlu pair hp]
  have hr : keyRem ts pk (((some pk, x), y) :: tab) = keyRem ts pk tab := by
    simp only [keyRem]
    congr 1
    exact list_filter_congr fun pair hp => by rw [hlu pair hp]
  simp only [keyWeight, ht, ha, hr]

private theorem keyAlive_cons_of_mem {Key : Type} [DecidableEq Key]
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyAlive ts pk (((some pk, x), y) :: tab) = (keyAlive ts pk tab && (y == y0)) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [keyAlive, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun pair hp => ?_, by simpa [List.lookup_cons] using h (x, y0) hmem⟩
    by_cases hx : pair.1 = x
    · have hp_eq := nodup_fst_unique hnodup hp hmem hx
      rw [hp_eq]
      simp [hnone]
    · have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
      have hstep := h pair hp
      rwa [lookup_cons_of_ne _ _ y tab hne] at hstep
  · rintro ⟨halive, rfl⟩ pair hp
    by_cases hx : pair.1 = x
    · rw [nodup_fst_unique hnodup hp hmem hx]
      simp
    · have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
      rw [lookup_cons_of_ne _ _ y tab hne]
      exact halive pair hp

private theorem keyRem_cons_succ {Key : Type} [DecidableEq Key]
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyRem ts pk tab = keyRem ts pk (((some pk, x), y) :: tab) + 1 := by
  induction ts with
  | nil => cases hmem
  | cons hd tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, htail⟩
    rcases List.mem_cons.mp hmem with hhead | hmem'
    · subst hhead
      have hsame : tail.filter (fun pair =>
            ((((some pk, x), y) :: tab).lookup (some pk, pair.1)).isNone) =
          tail.filter (fun pair => (tab.lookup (some pk, pair.1)).isNone) :=
        list_filter_congr fun pair hp => by
          have hx : pair.1 ≠ x := fun heq => hnot (List.mem_map.mpr ⟨pair, hp, heq⟩)
          have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
          rw [lookup_cons_of_ne _ _ y tab hne]
      simp [keyRem, hnone, hsame]
    · have hx : hd.1 ≠ x := fun heq => hnot (List.mem_map.mpr ⟨(x, y0), hmem', heq.symm⟩)
      have hne : (some pk, hd.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
      have ih' := ih htail hmem'
      rw [keyRem, keyRem] at ih' ⊢
      rw [List.filter_cons, List.filter_cons, lookup_cons_of_ne _ _ y tab hne]
      cases tab.lookup (some pk, hd.1) with
      | none => simp only [Option.isNone_none, ↓reduceIte, List.length_cons]; omega
      | some _ => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; exact ih'

private theorem keyWeight_cons_eq_ite {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyWeight p ts pk (((some pk, x), y) :: tab) =
      if y = y0 then
        (if keyAlive ts pk tab then p ^ keyRem ts pk (((some pk, x), y0) :: tab) else 0)
      else 0 := by
  have ht_y : keyTouched ts pk (((some pk, x), y) :: tab) = true :=
    List.any_eq_true.mpr ⟨(x, y0), hmem, by simp⟩
  have ha_y := keyAlive_cons_of_mem hnodup pk x y0 y tab hmem hnone
  have hr_y : keyRem ts pk (((some pk, x), y) :: tab) =
      keyRem ts pk (((some pk, x), y0) :: tab) := by
    have h1 := keyRem_cons_succ hnodup pk x y0 y tab hmem hnone
    have h2 := keyRem_cons_succ hnodup pk x y0 y0 tab hmem hnone
    omega
  simp only [keyWeight, ht_y, ha_y, Bool.true_and, hr_y]
  by_cases hy : y = y0
  · subst hy
    simp
  · simp [hy]

private theorem keyWeight_cons_expected_le {Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    ∑' y : ℕ, (dyadicSample outBits κ).eval y *
      keyWeight (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts pk (((some pk, x), y) :: tab) ≤
      keyWeight (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts pk tab +
        (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  have hsingle := fun y => keyWeight_cons_eq_ite p hnodup pk x y0 y tab hmem hnone
  have hstep1 : ∑' y : ℕ, (dyadicSample outBits κ).eval y *
      keyWeight p ts pk (((some pk, x), y) :: tab) ≤
      p * (if keyAlive ts pk tab then p ^ keyRem ts pk (((some pk, x), y0) :: tab) else 0) := by
    have hsum : ∑' y : ℕ, (dyadicSample outBits κ).eval y *
        keyWeight p ts pk (((some pk, x), y) :: tab) =
        (dyadicSample outBits κ).eval y0 *
          (if keyAlive ts pk tab then p ^ keyRem ts pk (((some pk, x), y0) :: tab) else 0) := by
      simp_rw [hsingle, mul_ite, mul_zero]
      exact tsum_ite_eq y0 _
    rw [hsum]
    exact mul_le_mul_left (eval_dyadicSample_le outBits κ y0) _
  refine hstep1.trans ?_
  cases hal : keyAlive ts pk tab
  · simp
  · simp only [↓reduceIte, ← pow_succ', ← keyRem_cons_succ hnodup pk x y0 y0 tab hmem hnone]
    by_cases htc : keyTouched ts pk tab = true
    · simp only [keyWeight, htc, hal, Bool.and_self, ↓reduceIte]
      exact le_self_add
    · have hno : ∀ pair ∈ ts, (tab.lookup (some pk, pair.1)).isNone = true := by
        intro pair hp
        have hfalse : (tab.lookup (some pk, pair.1)).isSome = false := by
          by_contra h
          exact htc (List.any_eq_true.mpr ⟨pair, hp, Bool.eq_true_of_not_eq_false h⟩)
        cases hlu : tab.lookup (some pk, pair.1) <;> simp_all
      have hrem_all : keyRem ts pk tab = ts.length := by
        simp [keyRem, List.filter_eq_self.mpr hno]
      simp only [hrem_all]
      exact le_add_self

private theorem tablePotential_cons_other_key {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts (((none, x), y) :: tab) = tablePotential p ts tab := by
  have hk : tableKeys (((none, x), y) :: tab) = tableKeys tab := by simp [tableKeys]
  rw [tablePotential, tablePotential, hk]
  exact Finset.sum_congr rfl fun pk _ => keyWeight_cons_other_key p ts none pk x y tab (by simp)

private theorem tablePotential_cons_some {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts (((some pk, x), y) :: tab) =
      keyWeight p ts pk (((some pk, x), y) :: tab) +
        ∑ pk' ∈ (tableKeys tab).erase pk, keyWeight p ts pk' tab := by
  have hk : tableKeys (((some pk, x), y) :: tab) = insert pk (tableKeys tab) := by
    ext k
    simp [tableKeys]
  rw [tablePotential, hk]
  by_cases hmem : pk ∈ tableKeys tab
  · rw [Finset.insert_eq_of_mem hmem, ← Finset.add_sum_erase _ _ hmem]
    congr 1
    exact Finset.sum_congr rfl fun pk' hpk' =>
      keyWeight_cons_other_key p ts (some pk) pk' x y tab fun heq =>
        (Finset.mem_erase.mp hpk').1 (Option.some.inj heq).symm
  · rw [Finset.sum_insert hmem, Finset.erase_eq_of_notMem hmem]
    congr 1
    exact Finset.sum_congr rfl fun pk' hpk' =>
      keyWeight_cons_other_key p ts (some pk) pk' x y tab fun heq =>
        hmem ((Option.some.inj heq).symm ▸ hpk')

private theorem tablePotential_eq_add_erase {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts tab =
      keyWeight p ts pk tab + ∑ pk' ∈ (tableKeys tab).erase pk, keyWeight p ts pk' tab := by
  by_cases hmem : pk ∈ tableKeys tab
  · rw [tablePotential, ← Finset.add_sum_erase _ _ hmem]
  · have hnt : keyTouched ts pk tab = false := by
      by_contra h
      obtain ⟨pair, _, hsome⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false h)
      cases hlu : tab.lookup (some pk, pair.1) with
      | none => simp [hlu] at hsome
      | some v =>
        exact hmem (by
          simp only [tableKeys, List.mem_toFinset, List.mem_filterMap]
          exact ⟨((some pk, pair.1), v), mem_of_lookup_eq_some hlu, rfl⟩)
    simp [keyWeight, hnt, Finset.erase_eq_of_notMem hmem, tablePotential]

private theorem evalTable_expected_tablePotential_cons_some_le {Param Key : Type}
    [DecidableEq Key] (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)}
    (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (s : VOPRFState Param Key)
    (hlu : s.table.lookup (some pk, x) = none) :
    let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹
    ∑' y : ℕ, (dyadicSample outBits s.secParam).eval y *
      tablePotential p ts (((some pk, x), y) :: s.table) ≤
      tablePotential p ts s.table + p ^ ts.length := by
  intro p
  by_cases hmem : x ∈ ts.map Prod.fst
  · obtain ⟨pair, hp, hfst⟩ := List.mem_map.mp hmem
    have hpair : (x, pair.2) ∈ ts := by
      rcases pair with ⟨pf, ps⟩
      simp only at hfst
      subst hfst
      exact hp
    simp_rw [tablePotential_cons_some p ts pk x _ s.table, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      tablePotential_eq_add_erase p ts pk s.table]
    have hkw := keyWeight_cons_expected_le outBits s.secParam hnodup pk x pair.2 s.table hpair hlu
    calc
      (∑' y, (dyadicSample outBits s.secParam).eval y *
          keyWeight p ts pk (((some pk, x), y) :: s.table)) +
        ∑ pk' ∈ (tableKeys s.table).erase pk, keyWeight p ts pk' s.table
        ≤ (keyWeight p ts pk s.table + p ^ ts.length) +
          ∑ pk' ∈ (tableKeys s.table).erase pk, keyWeight p ts pk' s.table :=
          add_le_add_left hkw _
      _ = keyWeight p ts pk s.table +
          (∑ pk' ∈ (tableKeys s.table).erase pk, keyWeight p ts pk' s.table) +
          p ^ ts.length := by ac_rfl
  · have hconst : ∀ y : ℕ,
        tablePotential p ts (((some pk, x), y) :: s.table) = tablePotential p ts s.table :=
      fun y => by
        rw [tablePotential_cons_some, keyWeight_cons_not_mem p ts pk x y s.table hmem,
          ← tablePotential_eq_add_erase]
    simp_rw [hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact le_self_add

private theorem evalTable_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) :
    ∑' y : ℕ × VOPRFState Param Key, (evalTable outBits key s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table +
        (if key.1.isSome then (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ^ ts.length else 0) := by
  cases hlu : s.table.lookup key with
  | some v =>
    have hev : (evalTable outBits key s).eval = PMF.pure (v, s) := by
      simp [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run,
        memoize_of_some _ _ _ _ hlu]
    rw [hev, tsum_pmf_pure]
    exact le_self_add
  | none =>
    have hev : (evalTable outBits key s).eval =
        (dyadicSample outBits s.secParam).eval.map fun y =>
          (y, { s with table := (key, y) :: s.table }) := by
      unfold evalTable evalRandomOracleOn evalRandomOracle memoize
      simp only [StateT.run, hlu, pure_bind, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [hev, tsum_pmf_map]
    rcases key with ⟨ok, x⟩
    cases ok with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero,
        tablePotential_cons_other_key, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
    | some pk =>
      simpa using evalTable_expected_tablePotential_cons_some_le outBits hnodup pk x s hlu

private theorem fvoprfOnInput_flags {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key)
    (hκ : s.secParam = κ) (hcc : s.clientCorrupt = false)
    {out : Option (VOPRFOutput Param Key)} {s' : VOPRFState Param Key}
    (hm : (out, s') ∈ (fvoprfOnInput outBits i x s).eval.support) :
    s'.secParam = κ ∧ s'.clientCorrupt = false :=
  fvoprfOnInput_inv outBits (fun t => t.secParam = κ ∧ t.clientCorrupt = false)
    (fun _ h => h) (fun _ h _ => h) (fun _ _ h => h)
    (fun _ k' _ _ ht _ hm' => (evalTable_mem_support outBits k' _ hm').elim fun _ heq => heq ▸ ht)
    i x s ⟨hκ, hcc⟩ hm

private theorem fvoprfOnBackdoor_flags {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) (qb : VOPRFBackQ Key) (s : VOPRFState Param Key)
    (hκ : s.secParam = κ) (hcc : s.clientCorrupt = false)
    {out : VOPRFBackR Param Key} {s' : VOPRFState Param Key}
    (hm : (out, s') ∈ (fvoprfOnBackdoor outBits qb s).eval.support) :
    s'.secParam = κ ∧ s'.clientCorrupt = false :=
  fvoprfOnBackdoor_inv outBits (fun t => t.secParam = κ ∧ t.clientCorrupt = false)
    (fun _ _ h _ => h)
    (fun _ _ pk _ _ ht _ _ hm' =>
      (evalTable_mem_support outBits (some pk, _) _ hm').elim fun _ heq => heq ▸ ht)
    (fun _ _ _ _ _ ht _ _ _ hm' =>
      (evalTable_mem_support outBits (none, _) _ hm').elim fun _ heq => heq ▸ ht)
    (fun _ pk _ _ _ ht _ hm' =>
      (evalTable_mem_support outBits (some pk, _) _ hm').elim fun _ heq => heq ▸ ht)
    qb s ⟨hκ, hcc⟩ hm

private theorem fvoprfOnInput_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key) (hcc : s.clientCorrupt = false) :
    ∑' y, (fvoprfOnInput outBits i x s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table := by
  by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte]
  · cases x with
    | serverEval inp =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_pmf_bind]
      simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, tsum_pmf_pure]
        using evalTable_expected_tablePotential_le outBits hnodup (none, inp) s
    | _ => exact (tsum_pmf_pure _ _).le
  · cases x with
    | eval _ =>
      simp only [hcc, Bool.false_eq_true, ↓reduceIte]
      cases s.pending <;> exact (tsum_pmf_pure _ _).le
    | _ => exact (tsum_pmf_pure _ _).le

private theorem fvoprfOnBackdoor_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (q : VOPRFBackQ Key) (s : VOPRFState Param Key) :
    ∑' y, (fvoprfOnBackdoor outBits q s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table +
        (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ^ ts.length := by
  cases q with
  | status => exact (tsum_pmf_pure _ _).le.trans le_self_add
  | registerKey _ =>
    dsimp only [fvoprfOnBackdoor]
    split_ifs <;> exact (tsum_pmf_pure _ _).le.trans le_self_add
  | deliver =>
    dsimp only [fvoprfOnBackdoor]
    cases s.pending with
    | none => exact (tsum_pmf_pure _ _).le.trans le_self_add
    | some inp =>
      cases hck : s.committedKey with
      | none => exact (tsum_pmf_pure _ _).le.trans le_self_add
      | some pk =>
        split_ifs
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_pmf_bind, tsum_pmf_pure]
          have h := evalTable_expected_tablePotential_le outBits hnodup (some pk, inp)
            { s with committedKey := some pk, pending := none }
          have hs_eq : ({ s with committedKey := some pk, pending := none } : VOPRFState Param Key)
              = { s with pending := none } := by cases s; simp_all
          simpa only [Option.isSome_some, ↓reduceIte, hs_eq] using h
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_pmf_bind, tsum_pmf_pure]
          have h := evalTable_expected_tablePotential_le outBits hnodup (none, inp)
            { s with committedKey := some pk, pending := none, used := s.used + 1 }
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at h
          exact h.trans le_self_add
        · exact (tsum_pmf_pure _ _).le.trans le_self_add
  | offlineEval pk inp =>
    dsimp only [fvoprfOnBackdoor]
    split_ifs
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_pmf_bind]
      have h := evalTable_expected_tablePotential_le outBits hnodup (some pk, inp) s
      simpa only [Option.isSome_some, ↓reduceIte, tsum_pmf_pure] using h
    · exact (tsum_pmf_pure _ _).le.trans le_self_add

private theorem corruptRouter_fvoprf_queryNet_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup) (κ : ℕ)
    (qn : RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
    (s : VOPRFState Param Key) (hκ : s.secParam = κ) (hcc : s.clientCorrupt = false) :
    let M := corruptRouter ({0} : Finset (Fin 2))
      ((fvoprf (Key := Key) gen outBits).toProtocol κ ({0} : Finset (Fin 2)))
    let dist := Machine.closeEval (M.runFrom (ProbOracleComp.query (.inr qn)) s)
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
        (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length) ∧
      ∀ z ∈ dist.support, z.2.secParam = κ ∧ z.2.clientCorrupt = false := by
  intro M dist
  rcases qn with ⟨i, x⟩ | qb
  · have hstep := closeEval_ideal_queryNet_inl (fvoprf gen outBits) κ {0} i x s
    constructor
    · by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · have hstep' : dist = (fvoprfOnInput outBits i x s).eval.map
            (fun (p : Option (VOPRFOutput Param Key) × VOPRFState Param Key) =>
              (Sum.inl p.1, p.2)) := hstep.trans (ite_eq_left hi)
        calc
          ∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table
            = ∑' (z : (Option (VOPRFOutput Param Key) ⊕ VOPRFBackR Param Key) ×
                VOPRFState Param Key),
                ((fvoprfOnInput outBits i x s).eval.map
                  (fun p => (Sum.inl p.1, p.2))) z *
                  tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table := by
                refine tsum_congr fun z => congrArg (· * _) ?_
                exact congrFun (congrArg DFunLike.coe hstep') z
          _ = ∑' p, (fvoprfOnInput outBits i x s).eval p *
                tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts p.2.table := tsum_pmf_map _ _ _
          _ ≤ tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
                (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
                have hle := fvoprfOnInput_expected_tablePotential_le outBits hnodup i x s hcc
                rw [hκ] at hle
                exact hle.trans le_self_add
      · have hstep' : dist = PMF.pure (Sum.inl none, s) := hstep.trans (ite_eq_right hi)
        calc
          ∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table
            = ∑' (z : (Option (VOPRFOutput Param Key) ⊕ VOPRFBackR Param Key) ×
                VOPRFState Param Key),
                (PMF.pure (Sum.inl none, s)) z *
                  tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table := by
                refine tsum_congr fun z => congrArg (· * _) ?_
                exact congrFun (congrArg DFunLike.coe hstep') z
          _ = tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table := tsum_pmf_pure _ _
          _ ≤ tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
                (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := le_self_add
    · intro z hz
      by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · have hstep' : dist = (fvoprfOnInput outBits i x s).eval.map
            (fun (p : Option (VOPRFOutput Param Key) × VOPRFState Param Key) =>
              (Sum.inl p.1, p.2)) := hstep.trans (ite_eq_left hi)
        have hmem : z ∈ ((fvoprfOnInput outBits i x s).eval.map
            (fun (p : Option (VOPRFOutput Param Key) × VOPRFState Param Key) =>
              (Sum.inl p.1, p.2))).support :=
          (PMF.mem_support_iff _ _).mpr fun h0 =>
            (PMF.mem_support_iff _ _).mp hz ((congrFun (congrArg DFunLike.coe hstep') z).trans h0)
        rw [PMF.support_map] at hmem
        obtain ⟨⟨out, s'⟩, hm, rfl⟩ := hmem
        exact fvoprfOnInput_flags outBits κ i x s hκ hcc hm
      · have hstep' : dist = PMF.pure (Sum.inl none, s) := hstep.trans (ite_eq_right hi)
        have hmem : z ∈ (PMF.pure ((Sum.inl none :
            Option (VOPRFOutput Param Key) ⊕ VOPRFBackR Param Key), s)).support :=
          (PMF.mem_support_iff _ _).mpr fun h0 =>
            (PMF.mem_support_iff _ _).mp hz ((congrFun (congrArg DFunLike.coe hstep') z).trans h0)
        have hzeq : z = ((Sum.inl none :
            Option (VOPRFOutput Param Key) ⊕ VOPRFBackR Param Key), s) :=
          (PMF.mem_support_pure_iff _ _).mp hmem
        subst hzeq
        exact ⟨hκ, hcc⟩
  · have hstep : dist = (fvoprfOnBackdoor outBits qb s).eval.map
        (fun (p : VOPRFBackR Param Key × VOPRFState Param Key) => (Sum.inr p.1, p.2)) :=
      closeEval_ideal_queryNet_inr (fvoprf gen outBits) κ {0} qb s
    constructor
    · calc
        ∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table
          = ∑' (z : (Option (VOPRFOutput Param Key) ⊕ VOPRFBackR Param Key) ×
              VOPRFState Param Key),
              ((fvoprfOnBackdoor outBits qb s).eval.map
                (fun p => (Sum.inr p.1, p.2))) z *
                tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table := by
              refine tsum_congr fun z => congrArg (· * _) ?_
              exact congrFun (congrArg DFunLike.coe hstep) z
        _ = ∑' p, (fvoprfOnBackdoor outBits qb s).eval p *
              tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts p.2.table := tsum_pmf_map _ _ _
        _ ≤ tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
              (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
              simpa [hκ] using fvoprfOnBackdoor_expected_tablePotential_le outBits hnodup qb s
    · intro z hz
      have hmem : z ∈ ((fvoprfOnBackdoor outBits qb s).eval.map
          (fun (p : VOPRFBackR Param Key × VOPRFState Param Key) =>
            (Sum.inr p.1, p.2))).support :=
        (PMF.mem_support_iff _ _).mpr fun h0 =>
          (PMF.mem_support_iff _ _).mp hz ((congrFun (congrArg DFunLike.coe hstep) z).trans h0)
      rw [PMF.support_map] at hmem
      obtain ⟨⟨out, s'⟩, hm, rfl⟩ := hmem
      exact fvoprfOnBackdoor_flags outBits κ qb s hκ hcc hm

private theorem corruptRouter_fvoprf_expected_tablePotential_le {Param Key : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ : ℕ) {α : Type} :
    ∀ (t : ℕ)
      (prog : ProbOracleComp
        (netSpec (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
          (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
      (s : VOPRFState Param Key),
      prog.IsQueryBounded t → s.secParam = κ → s.clientCorrupt = false →
      ∑' y, (Machine.closeEval
        ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom
          (liftNet prog) s)) y * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts y.2.table ≤
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
          (t : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let M := corruptRouter ({0} : Finset (Fin 2))
    ((fvoprf (Key := Key) gen outBits).toProtocol κ ({0} : Finset (Fin 2)))
  intro t prog s hq hκ hcc
  induction prog generalizing t s with
  | pure a =>
    let st : M.State := s
    change ∑' y, (Machine.closeEval (M.runFrom (pure a) st)) y *
        tablePotential p ts y.2.table ≤ tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length
    rw [Machine.runFrom_pure, Machine.closeEval_pure, tsum_pmf_pure]
    exact le_self_add
  | liftBind q k ih =>
    let sp := protocolSpec 2 VOPRFInput (VOPRFOutput Param Key)
      (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
      (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))
    rcases q with kUnif | qn
    · have ⟨_, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
      let st : M.State := s
      have hlift : liftNet (PFunctor.FreeM.liftBind (Sum.inl kUnif) k) =
          (OracleComp.query (spec := probOracleSpec sp) (.inl kUnif)) >>=
            fun r => liftNet (k r) := by
        simp only [liftNet, Machine.liftRightProgram]
        rfl
      change ∑' y, (Machine.closeEval
          (M.runFrom (liftNet (PFunctor.FreeM.liftBind (Sum.inl kUnif) k)) st)) y *
          tablePotential p ts y.2.table ≤
        tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length
      rw [hlift, Machine.runFrom_bind, Machine.runFrom_query_inl, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, tsum_pmf_bind]
      calc
        ∑' r, (ProbComp.unifFin kUnif).eval r *
            ∑' y, Machine.closeEval (M.runFrom (liftNet (k r)) st) y * tablePotential p ts y.2.table
          ≤ ∑' r, (ProbComp.unifFin kUnif).eval r *
              (tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length) :=
            tsum_le_tsum fun r =>
              mul_le_mul_right (ih r t s ((hk r).mono (Nat.sub_le t 1)) hκ hcc) _
        _ = tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · have ⟨hpos, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
      have ht_eq : (t : ℝ≥0∞) = ((t - 1 : ℕ) : ℝ≥0∞) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hpos).symm
      let st : M.State := s
      have hlift : liftNet (PFunctor.FreeM.liftBind (Sum.inr qn) k) =
          (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) >>=
            fun r => liftNet (k r) := by
        simp only [liftNet, Machine.liftRightProgram]
        rfl
      have ⟨hstep, hflags⟩ := corruptRouter_fvoprf_queryNet_step gen outBits hnodup κ qn s hκ hcc
      change ∑' y, (Machine.closeEval
          (M.runFrom (liftNet (PFunctor.FreeM.liftBind (Sum.inr qn) k)) st)) y *
          tablePotential p ts y.2.table ≤
        tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length
      rw [hlift, Machine.runFrom_bind, Machine.closeEval_bind, tsum_pmf_bind]
      calc
        ∑' z, Machine.closeEval
              (M.runFrom (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) st) z *
            ∑' y, Machine.closeEval (M.runFrom (liftNet (k z.1)) z.2) y *
              tablePotential p ts y.2.table
          ≤ ∑' z, Machine.closeEval
                (M.runFrom (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) st) z *
              (tablePotential p ts z.2.table + ((t - 1 : ℕ) : ℝ≥0∞) * p ^ ts.length) := by
            refine tsum_le_tsum fun z => ?_
            by_cases hz : Machine.closeEval
              (M.runFrom (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) st) z = 0
            · rw [hz, zero_mul, zero_mul]
            · have ⟨hzκ, hzcc⟩ := hflags z ((PMF.mem_support_iff _ _).mpr hz)
              exact mul_le_mul_right (ih z.1 (t - 1) z.2 (hk z.1) hzκ hzcc) _
        _ = (∑' z, Machine.closeEval
              (M.runFrom (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) st) z *
              tablePotential p ts z.2.table) + ((t - 1 : ℕ) : ℝ≥0∞) * p ^ ts.length := by
            simp_rw [mul_add]
            rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ (tablePotential p ts s.table + p ^ ts.length) +
              ((t - 1 : ℕ) : ℝ≥0∞) * p ^ ts.length := add_le_add_left hstep _
        _ = tablePotential p ts s.table + (t : ℝ≥0∞) * p ^ ts.length := by
            rw [ht_eq, add_mul, one_mul]
            ac_rfl

private theorem corruptRouter_fvoprf_flags_runFrom {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (sF : VOPRFState Param Key) (hκ : sF.secParam = κ) (hcc : sF.clientCorrupt = false)
    {y : α × VOPRFState Param Key}
    (hy : y ∈ (Machine.closeEval
      ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom prog sF)).support) :
    y.2.secParam = κ ∧ y.2.clientCorrupt = false :=
  corruptRouter_invariant_of_mem_support_runFrom {0} ((fvoprf gen outBits).toProtocol κ {0})
    (fun s1 s2 => s1.secParam = κ ∧ s1.clientCorrupt = false →
      s2.secParam = κ ∧ s2.clientCorrupt = false)
    (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1))
    (fun q0 s1 y0 hy0 ⟨hs1κ, hs1cc⟩ => by
      rcases q0 with ⟨i0, x0⟩ | q0b
      · change y0 ∈ (Machine.closeEval
          (ProbOracleComp.sample (fvoprfOnInput outBits i0 x0 s1))).support at hy0
        rw [Machine.closeEval_sample] at hy0
        exact fvoprfOnInput_flags outBits κ i0 x0 s1 hs1κ hs1cc hy0
      · change y0 ∈ (Machine.closeEval
          (ProbOracleComp.sample (fvoprfOnBackdoor outBits q0b s1))).support at hy0
        rw [Machine.closeEval_sample] at hy0
        exact fvoprfOnBackdoor_flags outBits κ q0b s1 hs1κ hs1cc hy0)
    prog sF hy ⟨hκ, hcc⟩

private theorem execMachine_fvoprf_party_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ : ℕ) (i : Fin 2) (x : VOPRFInput)
    (sA : (liftAdversary (S κ {0})).State)
    (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State)
    (hκ : sF.secParam = κ) (hcc : sF.clientCorrupt = false) :
    let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
    let dist := Machine.closeEval (E.runFrom (queryParty i x) (sA, sF))
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table) ∧
      ∀ z ∈ dist.support, z.2.2.secParam = κ ∧ z.2.2.clientCorrupt = false := by
  intro E dist
  by_cases hi : i = 0
  · subst hi
    have h0 : dist = PMF.pure (none, (sA, sF)) := by
      have h := execMachine_handle_inl_of_mem (fvoprf gen outBits).toProtocol S κ {0}
        (Finset.mem_singleton_self 0) x
      change Machine.closeEval ((E.handle (.inl (0, x))).run (sA, sF)) = _
      rw [h]
      exact Machine.closeEval_pure _
    rw [h0]
    refine ⟨(tsum_pmf_pure _ _).le, fun z hz => ?_⟩
    have hzeq : z = (none, (sA, sF)) := by
      exact (PMF.mem_support_pure_iff _ _).mp hz
    subst hzeq
    exact ⟨hκ, hcc⟩
  · have hnot : i ∉ ({0} : Finset (Fin 2)) := fun hm => hi (Finset.mem_singleton.mp hm)
    have h1 : dist = (fvoprfOnInput outBits i x sF).eval.map fun (r, sF') => (r, (sA, sF')) := by
      let st : E.State := (sA, sF)
      have hq : dist = Machine.closeEval ((E.handle (.inl (i, x))).run st) :=
        congrArg Machine.closeEval (Machine.runFrom_query E (.inl (i, x)) st)
      rw [hq, execMachine_handle_inl_of_notMem _ _ _ _ hnot x st, Machine.closeEval_map]
      exact congrArg (PMF.map _) (Machine.closeEval_sample _)
    rw [h1]
    constructor
    · rw [tsum_pmf_map]
      simpa [hκ] using fvoprfOnInput_expected_tablePotential_le outBits hnodup i x sF hcc
    · intro z hz
      rw [PMF.support_map] at hz
      obtain ⟨⟨out, sF'⟩, hm, rfl⟩ := hz
      exact fvoprfOnInput_flags outBits κ i x sF hκ hcc hm

private theorem execMachine_fvoprf_adv_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ tS : ℕ) (hS : (S κ {0}).IsBounded tS) (qa : AdvQ)
    (sA : (liftAdversary (S κ {0})).State)
    (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State)
    (hκ : sF.secParam = κ) (hcc : sF.clientCorrupt = false) :
    let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
    let dist := Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF))
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table +
        (tS : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length) ∧
      ∀ z ∈ dist.support, z.2.2.secParam = κ ∧ z.2.2.clientCorrupt = false := by
  intro E dist
  have hstep : dist =
      (Machine.closeEval ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom
        (liftNet (((S κ {0}).handle qa).run sA)) sF)).map fun ((r, sA'), sF') =>
          (r, (sA', sF')) := by
    let st : E.State := (sA, sF)
    have hq : dist = Machine.closeEval ((E.handle (.inr qa)).run st) :=
      congrArg Machine.closeEval (Machine.runFrom_query E (.inr qa) st)
    rw [hq, execMachine_handle_inr (fvoprf gen outBits).toProtocol S κ {0} qa st,
      Machine.closeEval_map]
  rw [hstep]
  constructor
  · rw [tsum_pmf_map]
    exact corruptRouter_fvoprf_expected_tablePotential_le gen outBits hnodup κ tS
      (((S κ {0}).handle qa).run sA) sF (hS.2 qa sA) hκ hcc
  · intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨⟨⟨r', sA'⟩, sF'⟩, hm, rfl⟩ := hz
    exact corruptRouter_fvoprf_flags_runFrom gen outBits κ _ sF hκ hcc
      (y := ((r', sA'), sF')) hm

private theorem execMachine_fvoprf_expected_tablePotential_le {Param Key : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ tS : ℕ) (hS : (S κ {0}).IsBounded tS) {α : Type} :
    ∀ (b : ℕ)
      (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
      (sA : (liftAdversary (S κ {0})).State)
      (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State),
      AdvBounded b prog → sF.secParam = κ → sF.clientCorrupt = false →
      ∑' y, (Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))) y *
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts y.2.2.table ≤
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table +
          ((b * tS : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
  intro b prog sA sF hb hκ hcc
  induction prog generalizing b sA sF with
  | pure _ => exact (tsum_pmf_pure _ _).le.trans le_self_add
  | liftBind q k ih =>
    rcases q with kU | qE
    · let st : E.State := (sA, sF)
      change ∑' y, (Machine.closeEval (E.runFrom
          ((OracleComp.query (spec := probOracleSpec (execSpec 2 VOPRFInput
            (VOPRFOutput Param Key) AdvQ AdvR)) (.inl kU)) >>= k) st)) y *
          tablePotential p ts y.2.2.table ≤
        tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length
      rw [Machine.runFrom_bind, Machine.runFrom_query_inl,
        Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
        tsum_pmf_bind]
      calc
        ∑' r, (ProbComp.unifFin kU).eval r *
            ∑' y, Machine.closeEval (E.runFrom (k r) st) y * tablePotential p ts y.2.2.table
          ≤ ∑' r, (ProbComp.unifFin kU).eval r *
              (tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length) :=
            tsum_le_tsum fun r => mul_le_mul_right (ih r b sA sF (hb r) hκ hcc) _
        _ = tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · rcases qE with ⟨i, x⟩ | qa
      · have ⟨hstep, hflags⟩ := execMachine_fvoprf_party_step gen outBits S hnodup κ i x sA sF
          hκ hcc
        let st : E.State := (sA, sF)
        change ∑' y, (Machine.closeEval (E.runFrom (queryParty i x >>= k) st)) y *
            tablePotential p ts y.2.2.table ≤
          tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length
        rw [Machine.runFrom_bind, Machine.closeEval_bind, tsum_pmf_bind]
        calc
          ∑' z, Machine.closeEval (E.runFrom (queryParty i x) st) z *
              ∑' y, Machine.closeEval (E.runFrom (k z.1) z.2) y * tablePotential p ts y.2.2.table
            ≤ ∑' z, Machine.closeEval (E.runFrom (queryParty i x) st) z *
                (tablePotential p ts z.2.2.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length) := by
              refine tsum_le_tsum fun z => ?_
              by_cases hz : Machine.closeEval (E.runFrom (queryParty i x) st) z = 0
              · rw [hz, zero_mul, zero_mul]
              · have ⟨hzκ, hzcc⟩ := hflags z ((PMF.mem_support_iff _ _).mpr hz)
                exact mul_le_mul_right (ih z.1 b z.2.1 z.2.2 (hb z.1) hzκ hzcc) _
          _ = (∑' z, Machine.closeEval (E.runFrom (queryParty i x) st) z *
                tablePotential p ts z.2.2.table) + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := by
              simp_rw [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length :=
              add_le_add_left hstep _
      · rcases hb with ⟨hpos, hr⟩
        have hb_eq : ((b * tS : ℕ) : ℝ≥0∞) = (tS : ℝ≥0∞) + (((b - 1) * tS : ℕ) : ℝ≥0∞) := by
          have hnat : b * tS = tS + (b - 1) * tS := by
            conv_lhs => rw [show b = 1 + (b - 1) by omega]
            rw [add_mul, one_mul]
          exact_mod_cast hnat
        have ⟨hstep, hflags⟩ := execMachine_fvoprf_adv_step gen outBits S hnodup κ tS hS qa sA sF
          hκ hcc
        let st : E.State := (sA, sF)
        change ∑' y, (Machine.closeEval (E.runFrom (queryAdv qa >>= k) st)) y *
            tablePotential p ts y.2.2.table ≤
          tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length
        rw [Machine.runFrom_bind, Machine.closeEval_bind, tsum_pmf_bind]
        calc
          ∑' z, Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF)) z *
              ∑' y, Machine.closeEval (E.runFrom (k z.1) z.2) y * tablePotential p ts y.2.2.table
            ≤ ∑' z, Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF)) z *
                (tablePotential p ts z.2.2.table +
                  (((b - 1) * tS : ℕ) : ℝ≥0∞) * p ^ ts.length) := by
              refine tsum_le_tsum fun z => ?_
              by_cases hz : Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF)) z = 0
              · simp [hz]
              · have ⟨hzκ, hzcc⟩ := hflags z ((PMF.mem_support_iff _ _).mpr hz)
                exact mul_le_mul_right (ih z.1 (b - 1) z.2.1 z.2.2 (hr z.1) hzκ hzcc) _
          _ = (∑' z, Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF)) z *
                tablePotential p ts z.2.2.table) +
                (((b - 1) * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := by
              simp_rw [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ (tablePotential p ts sF.table + (tS : ℝ≥0∞) * p ^ ts.length) +
                (((b - 1) * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := add_le_add_left hstep _
          _ = tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := by
              rw [hb_eq, add_mul]
              ac_rfl

private theorem matchesTargets_imp_one_le_tablePotential {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) {ts : List (List Bool × ℕ)} (hne : ts ≠ [])
    (tab : List ((Option Key × List Bool) × ℕ))
    (hmatch : ∃ pk : Key, ∀ pair ∈ ts, tab.lookup (some pk, pair.1) = some pair.2) :
    (1 : ℝ≥0∞) ≤ tablePotential p ts tab := by
  obtain ⟨pk, hpk⟩ := hmatch
  obtain ⟨pair0, hpair0⟩ := List.exists_mem_of_ne_nil ts hne
  have hmemKey : pk ∈ tableKeys tab := by
    simp only [tableKeys, List.mem_toFinset, List.mem_filterMap]
    exact ⟨((some pk, pair0.1), pair0.2), mem_of_lookup_eq_some (hpk pair0 hpair0), rfl⟩
  have htc : keyTouched ts pk tab = true :=
    List.any_eq_true.mpr ⟨pair0, hpair0, by simp [hpk pair0 hpair0]⟩
  have hal : keyAlive ts pk tab = true :=
    List.all_eq_true.mpr fun pair hp => by simp [hpk pair hp]
  have hnil : ts.filter (fun pair => (tab.lookup (some pk, pair.1)).isNone) = [] :=
    List.filter_eq_nil_iff.mpr fun pair hp => by simp [hpk pair hp]
  have hrem : keyRem ts pk tab = 0 := by simp [keyRem, hnil]
  rw [tablePotential, show (1 : ℝ≥0∞) = keyWeight p ts pk tab by simp [keyWeight, htc, hal, hrem]]
  exact Finset.single_le_sum (f := fun k => keyWeight p ts k tab) (fun _ _ => zero_le) hmemKey

/-- **Adaptive table-potential upper bound for `fvoprf` at `C = {0}`:** starting from an empty
table with `sF.secParam = kappa` and `sF.clientCorrupt = false`, any `AdvBounded b` program running
against `(fvoprf gen outBits, S)` (with `(S kappa {0}).IsBounded tS`) can output `true` only with
probability at most
`((b * tS : Nat) : NNReal) * ((2 : NNReal) ^ outBits kappa)^(-1) ^ targets.length` whenever
returning `true` implies some key `pk : Key` matches every entry of the nonempty distinct-input
target list `targets`. -/
theorem execMachine_fvoprf_true_le_of_matchesTargets {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {targets : List (List Bool × ℕ)} (hnodup : (targets.map Prod.fst).Nodup) (hne : targets ≠ [])
    (κ b tS : ℕ) (hS : (S κ {0}).IsBounded tS)
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Bool)
    (sA : (liftAdversary (S κ {0})).State) (sF : VOPRFState Param Key)
    (hb : AdvBounded b prog) (hκ : sF.secParam = κ) (hcc : sF.clientCorrupt = false)
    (htab : sF.table = [])
    (himp : ∀ sA' sF',
      (true, (sA', sF')) ∈
        (Machine.closeEval
          ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))).support →
      ∃ pk : Key, ∀ pair ∈ targets, sF'.table.lookup (some pk, pair.1) = some pair.2) :
    Game.succProbability
      ((Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))).map
          Prod.fst) ≤
      ((b * tS : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ targets.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let dist := Machine.closeEval
    ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))
  have hmarkov : dist.map Prod.fst true ≤
      ∑' y, dist y * tablePotential p targets y.2.2.table := by
    rw [PMF.map_apply]
    refine tsum_le_tsum fun ⟨bv, sA', sF'⟩ => ?_
    cases bv
    · simp
    · by_cases hpos : dist (true, (sA', sF')) = 0
      · simp [hpos]
      · have hpot := matchesTargets_imp_one_le_tablePotential p hne sF'.table
          (himp sA' sF' ((PMF.mem_support_iff _ _).mpr hpos))
        simpa using mul_le_mul_right hpot (dist (true, (sA', sF')))
  have hmart := execMachine_fvoprf_expected_tablePotential_le gen outBits S hnodup κ tS hS
    b prog sA sF hb hκ hcc
  have hzero : tablePotential p targets sF.table = 0 := by simp [tablePotential, tableKeys, htab]
  have hle : dist.map Prod.fst true ≤ ((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length := by
    calc dist.map Prod.fst true ≤ _ := hmarkov
      _ ≤ tablePotential p targets sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length := hmart
      _ = ((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length := by rw [hzero, zero_add]
  have hne_top : ((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))))
  have hto := ENNReal.toNNReal_mono hne_top hle
  have hrhs : (((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length).toNNReal =
      ((b * tS : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ targets.length := by
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat]
  exact (show Game.succProbability (dist.map Prod.fst) = (dist.map Prod.fst true).toNNReal from rfl)
    ▸ hto.trans_eq hrhs

end Cslib.Crypto.Protocols.UC.VOPRF

end
