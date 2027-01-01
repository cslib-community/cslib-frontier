/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Time–space separations for bounded-guess alternating and bounded-randomness time

Combining Williams's square-root-space simulation of deterministic time
(`Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision`, [Williams2025]) with
space-reusing block enumeration (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.anyWith` and
`.majorityWith`) collapses both bounded-guess alternating time
(`Cslib.Complexity.SigmaKTIMEGUESS`) and bounded-randomness probabilistic time
(`Cslib.Complexity.BPTIMERAND`) into deterministic space, and separates both strictly from
deterministic space via `Cslib.Complexity.DSPACE_ssubset_DSPACE`.

For a deterministic verifier `V` on encoded instance-witness pairs `(a, w)` clocked at time
`O(t n)` in the **instance length** `n = |enc a|` (not the combined pair length
`2 * n + 1 + |w|`):
* `SigmaKTIMEGUESS k enc t g`: `k` alternating quantifiers (`Cslib.Complexity.Alternation`) over
  `g n`-bit blocks passed to `V` via `Cslib.Complexity.interleaveBlocks` (round-robin bit
  interleaving, the identity at `k = 1`, giving `NTIMEGUESS(t, g)`), where `V` is suffix-padding
  invariant past length `k * g n`.
* `BPTIMERAND enc t r`: two-sided bounded error `≥ 2/3` over uniform `r n`-bit strings
  (`Cslib.Complexity.acceptCount`), where `V` is suffix-padding invariant past length `r n`.

Suffix-padding invariance (together with round-robin bit interleaving for `k ≥ 2`) prevents `V`
from detecting `g n` or `r n` via trailing blanks or inter-block offsets, ensuring unconditional
monotonicity in `g` and `r` and blocking unary-length advice leaks even for arbitrary uncomputable
bounds.

For space-constructible `g` (resp. `r`), simulating `V` via Williams's driver and absorbing the
encoded pair length `2 * n + 1 + k * g n` into `g n` places these classes in
`DSPACE(g n + √(n' log₂ n'))` (resp. `DSPACE(r n + √(n' log₂ n'))`) where `n' = max n (t n)`,
yielding strict separations from `DSPACE(n)` whenever `g, r = o(n)` and `t(n) = ⌊n ^ (2 - ε)⌋₊`
(`ε > 0`) or `t(n) = n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2`. Moreover, combining suffix-padding invariance
with time-prefix locality shows that linear-time `SigmaKTIMEGUESS k` and `BPTIMERAND` stay inside
`DSPACE(n)` for **every** guess or randomness bound `g, r : ℕ → ℕ` (without any constructibility or
growth assumption).

## Main definitions

* `Cslib.Complexity.interleaveBlocks`: round-robin bit interleaving of `k` witness blocks.
* `Cslib.Complexity.SigmaKTIMEGUESS`: `k`-alternation bounded-guess time `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND`: bounded-randomness two-sided-error time `BPTIMERAND(t, r)`.

## Main results

* `Cslib.Complexity.SigmaKTIMEGUESS_mono_guess`, `Cslib.Complexity.BPTIMERAND_mono_rand`:
  unconditional monotonicity in the guess and randomness bounds.
* `Cslib.Complexity.SigmaKTIMEGUESS_subset_DSPACE`: space collapse for `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND_subset_DSPACE`: space collapse for `BPTIMERAND(t, r)`.
* `Cslib.Complexity.SigmaKTIMEGUESS_id_subset_DSPACE_id`,
  `Cslib.Complexity.BPTIMERAND_id_subset_DSPACE_id`: linear-time `SigmaKTIMEGUESS k` and
  `BPTIMERAND` collapse inside `DSPACE(n)` for arbitrary (even uncomputable) bounds `g, r`.
* `Cslib.Complexity.SigmaKTIMEGUESS_ssubset_DSPACE`, `Cslib.Complexity.BPTIMERAND_ssubset_DSPACE`:
  general strict separations from constructible deterministic space.
* `Cslib.Complexity.SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id`,
  `Cslib.Complexity.BPTIMERAND_rpow_sub_ssubset_DSPACE_id`: strict containment in `DSPACE(n)` at
  time `⌊n ^ (2 - ε)⌋₊` with `o(n)` guesses or random bits.
* `Cslib.Complexity.SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id`,
  `Cslib.Complexity.BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id`: `n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2`
  linear-space separations with `o(n)` guesses or random bits.

## References

* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
* [R. Williams, *Simulating Time With Square-Root Space*, Theorem 1.1][Williams2025]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Filter

/-! ### Bounded-guess alternating and bounded-randomness time classes -/

/-- Round-robin bit interleaving of `k` concatenated witness blocks of length `L`: bit `j` of
block `i` (index `i * L + j` in `w`) is placed at index `j * k + i`. For `k = 1` and
`w.length = L`, this is the identity (`Cslib.Complexity.interleaveBlocks_one_eq`); padding every
block by `d` bits corresponds to appending `k * d` bits to the interleaved string, preventing
inter-block boundaries from leaking `L`. -/
@[expose] def interleaveBlocks (k L : ℕ) (w : List Bool) : List Bool :=
  (List.range L).flatMap fun j => (List.range k).map fun i => w.getD (i * L + j) false

/-- `interleaveBlocks k L w` has exact length `k * L`. -/
@[simp]
theorem length_interleaveBlocks (k L : ℕ) (w : List Bool) :
    (interleaveBlocks k L w).length = k * L := by
  simp only [interleaveBlocks, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Interleaving zero blocks always yields the empty list. -/
@[simp]
theorem interleaveBlocks_zero (L : ℕ) (w : List Bool) : interleaveBlocks 0 L w = [] := by
  simp [interleaveBlocks]

/-- Interleaving a single block of length `L` is the identity. -/
theorem interleaveBlocks_one_eq {L : ℕ} {w : List Bool} (hw : w.length = L) :
    interleaveBlocks 1 L w = w := by
  have hmap : interleaveBlocks 1 L w = (List.range L).map fun j => w.getD j false := by
    simp only [interleaveBlocks, List.range_one, List.map_cons, List.map_nil, zero_mul, zero_add]
    induction List.range L with
    | nil => rfl
    | cons j js ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
  rw [hmap]
  refine List.ext_getElem
    (by simp only [List.length_map, List.length_range, hw]) fun j hj₁ hj₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]

/-- **Bounded-guess alternating time** `ΣₖTIMEGUESS(t, g)`: problems decided by a deterministic
verifier `V` running in time `O(t |enc a|)` on encoded instance-witness pairs `(a, w)` under `k`
alternating witness blocks of length `g |enc a|` supplied round-robin via `interleaveBlocks`
(`NTIMEGUESS(t, g)` at `k = 1`, see `Cslib.Complexity.mem_SigmaKTIMEGUESS_one_iff`).

`V` is required to be suffix-padding invariant past length `k * g |enc a|` so trailing blanks on
the input tape cannot leak `g |enc a|` as unary-length advice, and bit interleaving ensures block
ownership (`pos % k`) does not depend on `g |enc a|`. The verifier clock is evaluated at the
instance length `n = |enc a|` rather than the encoded pair length `2 * n + 1 + |w|`. -/
def SigmaKTIMEGUESS {α : Type} (k : ℕ) (enc : α ↪ List Bool) (t g : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
    (∀ a (w : List Bool), w.length = k * g (enc a).length → ∀ u : List Bool,
      V (a, w ++ u) = V (a, w)) ∧
    ∀ a, a ∈ A ↔
      Alternation true (List.replicate k (g (enc a).length))
        fun w => V (a, interleaveBlocks k (g (enc a).length) w) = true}

/-- **Bounded-randomness probabilistic time** `BPTIMERAND(t, r)`: problems decided by a
deterministic verifier `V` running in time `O(t |enc a|)` on encoded pairs `(a, w)` with
two-sided error `≤ 1/3` over uniform `r |enc a|`-bit strings.

`V` is required to be suffix-padding invariant past length `r |enc a|` so trailing blanks on the
input tape cannot leak `r |enc a|` as unary-length advice. The verifier clock is evaluated at the
instance length `n = |enc a|` rather than the encoded pair length `2 * n + 1 + |w|`. -/
def BPTIMERAND {α : Type} (enc : α ↪ List Bool) (t r : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
    (∀ a (w : List Bool), w.length = r (enc a).length → ∀ u : List Bool,
      V (a, w ++ u) = V (a, w)) ∧
    ∀ a, (a ∈ A → 2 * 2 ^ r (enc a).length ≤ 3 * acceptCount V a (r (enc a).length)) ∧
      (a ∉ A → 3 * acceptCount V a (r (enc a).length) ≤ 2 ^ r (enc a).length)}

/-- Unfold membership in `SigmaKTIMEGUESS k enc t g`. -/
theorem mem_SigmaKTIMEGUESS_iff {α : Type} {k : ℕ} {enc : α ↪ List Bool} {t g : ℕ → ℕ}
    {A : Set α} :
    A ∈ SigmaKTIMEGUESS k enc t g ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        (∀ a (w : List Bool), w.length = k * g (enc a).length → ∀ u : List Bool,
          V (a, w ++ u) = V (a, w)) ∧
        ∀ a, a ∈ A ↔
          Alternation true (List.replicate k (g (enc a).length))
            fun w => V (a, interleaveBlocks k (g (enc a).length) w) = true :=
  Iff.rfl

/-- `SigmaKTIMEGUESS 1 enc t g` is bounded-nondeterminism time `NTIMEGUESS(t, g)` with
suffix-padding invariance past `g |enc a|`. -/
theorem mem_SigmaKTIMEGUESS_one_iff {α : Type} {enc : α ↪ List Bool} {t g : ℕ → ℕ} {A : Set α} :
    A ∈ SigmaKTIMEGUESS 1 enc t g ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        (∀ a (w : List Bool), w.length = g (enc a).length → ∀ u : List Bool,
          V (a, w ++ u) = V (a, w)) ∧
        ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = g (enc a).length ∧ V (a, w) = true := by
  simp only [mem_SigmaKTIMEGUESS_iff, one_mul, List.replicate_one, alternation_singleton_true]
  refine exists_congr fun V => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => iff_congr Iff.rfl (exists_congr fun w => and_congr_right fun hw => ?_)
  rw [interleaveBlocks_one_eq hw]

/-- Unfold membership in `BPTIMERAND enc t r`. -/
theorem mem_BPTIMERAND_iff {α : Type} {enc : α ↪ List Bool} {t r : ℕ → ℕ} {A : Set α} :
    A ∈ BPTIMERAND enc t r ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        (∀ a (w : List Bool), w.length = r (enc a).length → ∀ u : List Bool,
          V (a, w ++ u) = V (a, w)) ∧
        ∀ a, (a ∈ A → 2 * 2 ^ r (enc a).length ≤ 3 * acceptCount V a (r (enc a).length)) ∧
          (a ∉ A → 3 * acceptCount V a (r (enc a).length) ≤ 2 ^ r (enc a).length) :=
  Iff.rfl

/-! ### Padding invariance, interleaving alignment, and monotonicity -/

private lemma interleaveBlocks_eq_append_of_agree {k L₁ L₂ : ℕ} (hle : L₁ ≤ L₂)
    {w₁ w₂ : List Bool}
    (hagree : ∀ i < k, ∀ j < L₁, w₂.getD (i * L₂ + j) false = w₁.getD (i * L₁ + j) false) :
    ∃ tail : List Bool, tail.length = k * (L₂ - L₁) ∧
      interleaveBlocks k L₂ w₂ = interleaveBlocks k L₁ w₁ ++ tail := by
  refine ⟨((List.range (L₂ - L₁)).map (L₁ + ·)).flatMap fun j =>
      (List.range k).map fun i => w₂.getD (i * L₂ + j) false, ?_, ?_⟩
  · simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  · unfold interleaveBlocks
    have hrange : List.range L₂ = List.range L₁ ++ (List.range (L₂ - L₁)).map (L₁ + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hle]
    rw [hrange, List.flatMap_append]
    congr 1
    refine List.flatMap_congr fun j hj => List.map_congr_left fun i hi => ?_
    exact hagree i (List.mem_range.mp hi) j (List.mem_range.mp hj)

private lemma getD_append_block {r L₁ L₂ : ℕ} (hle : L₁ ≤ L₂)
    {p₁ p₂ y x : List Bool} (hp₁ : p₁.length = r * L₁) (hp₂ : p₂.length = r * L₂)
    (hagree : ∀ i < r, ∀ j < L₁, p₂.getD (i * L₂ + j) false = p₁.getD (i * L₁ + j) false)
    (hblk : ∀ j < L₁, x.getD j false = y.getD j false) :
    ∀ i < r + 1, ∀ j < L₁,
      (p₂ ++ x).getD (i * L₂ + j) false = (p₁ ++ y).getD (i * L₁ + j) false := by
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · have h1 : i * L₁ + j < p₁.length := hp₁.symm ▸ by nlinarith
    have h2 : i * L₂ + j < p₂.length := hp₂.symm ▸ by nlinarith
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
      List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
    simpa only [List.getD_eq_getElem?_getD] using hagree i hlt j hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hp₂ ▸ Nat.le_add_right _ _), hp₂,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (hp₁ ▸ Nat.le_add_right _ _), hp₁, Nat.add_sub_cancel_left]
    simpa only [List.getD_eq_getElem?_getD] using hblk j hj

private lemma alternation_interleaveBlocks_iff_of_suffix_inv {k L₁ L₂ : ℕ} (hle : L₁ ≤ L₂)
    {P : List Bool → Prop}
    (hinv : ∀ u : List Bool, u.length = k * L₁ → ∀ v : List Bool, v.length = k * (L₂ - L₁) →
      (P (u ++ v) ↔ P u)) :
    ∀ (m : ℕ) (pol : Bool) (r : ℕ), r + m = k →
      ∀ (p₁ p₂ : List Bool), p₁.length = r * L₁ → p₂.length = r * L₂ →
      (∀ i < r, ∀ j < L₁, p₂.getD (i * L₂ + j) false = p₁.getD (i * L₁ + j) false) →
      (Alternation pol (List.replicate m L₂) (fun v => P (interleaveBlocks k L₂ (p₂ ++ v))) ↔
        Alternation pol (List.replicate m L₁) (fun v => P (interleaveBlocks k L₁ (p₁ ++ v)))) := by
  intro m
  induction m with
  | zero =>
    intro pol r hr p₁ p₂ _ _ hagree
    obtain rfl : r = k := by omega
    simp only [List.replicate_zero, alternation_nil, List.append_nil]
    obtain ⟨tail, htail, heq⟩ := interleaveBlocks_eq_append_of_agree hle hagree
    exact heq ▸ hinv _ (length_interleaveBlocks r L₁ p₁) tail htail
  | succ m ih =>
    intro pol r hr p₁ p₂ hp₁ hp₂ hagree
    have hstep (x y : List Bool) (hx : x.length = L₂) (hy : y.length = L₁)
        (hxy : ∀ j < L₁, x.getD j false = y.getD j false) := by
      simpa only [List.append_assoc] using ih (!pol) (r + 1) (by omega) (p₁ ++ y) (p₂ ++ x)
        (by rw [List.length_append, hp₁, hy, Nat.succ_mul])
        (by rw [List.length_append, hp₂, hx, Nat.succ_mul])
        (getD_append_block hle hp₁ hp₂ hagree hxy)
    have htake (x : List Bool) (hx : x.length = L₂) :
        (x.take L₁).length = L₁ ∧ ∀ j < L₁, x.getD j false = (x.take L₁).getD j false :=
      ⟨by simp only [List.length_take, hx, Nat.min_eq_left hle], fun j hj => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]⟩
    have hpad (y : List Bool) (hy : y.length = L₁) :
        (y ++ List.replicate (L₂ - L₁) false).length = L₂ ∧
        ∀ j < L₁, (y ++ List.replicate (L₂ - L₁) false).getD j false = y.getD j false :=
      ⟨by simp only [List.length_append, hy, List.length_replicate, Nat.add_sub_of_le hle],
        fun j hj => by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hy ▸ hj)]⟩
    cases pol
    · simp only [List.replicate_succ, alternation_false_cons]
      refine ⟨fun hall y hy => (hstep _ y (hpad y hy).1 hy (hpad y hy).2).mp (hall _ (hpad y hy).1),
        fun hall x hx => (hstep x _ hx (htake x hx).1 (htake x hx).2).mpr (hall _ (htake x hx).1)⟩
    · simp only [List.replicate_succ, alternation_true_cons]
      refine ⟨fun ⟨x, hx, h⟩ => ⟨_, (htake x hx).1,
          (hstep x _ hx (htake x hx).1 (htake x hx).2).mp h⟩,
        fun ⟨y, hy, h⟩ => ⟨_, (hpad y hy).1,
          (hstep _ y (hpad y hy).1 hy (hpad y hy).2).mpr h⟩⟩

/-- Suffix-padding invariance lifts `acceptCount` by `2 ^ (n - m)`. -/
theorem acceptCount_eq_two_pow_mul_of_suffix_inv {α : Type} {V : α × List Bool → Bool}
    {a : α} {m n : ℕ} (hle : m ≤ n)
    (hinv : ∀ w : List Bool, w.length = m → ∀ u : List Bool, V (a, w ++ u) = V (a, w)) :
    acceptCount V a n = 2 ^ (n - m) * acceptCount V a m := by
  rw [acceptCount, acceptCount, ← Cslib.BitString.card_filter_take hle fun w => V (a, w) = true]
  congr 1
  ext w
  have htake : ((List.ofFn w).take m).length = m := by
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hle]
  have heq : V (a, List.ofFn w) = V (a, (List.ofFn w).take m) := by
    conv_lhs => rw [← List.take_append_drop m (List.ofFn w)]
    exact hinv _ htake _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]

/-- `SigmaKTIMEGUESS` is unconditionally monotone in the guess bound `g`. -/
theorem SigmaKTIMEGUESS_mono_guess {α : Type} {k : ℕ} {enc : α ↪ List Bool} {t g₁ g₂ : ℕ → ℕ}
    (hg : ∀ n, g₁ n ≤ g₂ n) :
    SigmaKTIMEGUESS k enc t g₁ ⊆ SigmaKTIMEGUESS k enc t g₂ := by
  rintro A ⟨V, hV, hinv, hA⟩
  refine ⟨V, hV, fun a w hw u => ?_, fun a => ?_⟩
  · have hle : k * g₁ (enc a).length ≤ k * g₂ (enc a).length := Nat.mul_le_mul_left k (hg _)
    have htake : (w.take (k * g₁ (enc a).length)).length = k * g₁ (enc a).length := by
      simp only [List.length_take, hw, Nat.min_eq_left hle]
    conv_lhs => rw [← List.take_append_drop (k * g₁ (enc a).length) w, List.append_assoc]
    rw [hinv a _ htake, ← hinv a _ htake (w.drop (k * g₁ (enc a).length)), List.take_append_drop]
  · rw [hA a]
    simpa only [List.nil_append] using
      (alternation_interleaveBlocks_iff_of_suffix_inv (P := fun w => V (a, w) = true)
        (hg (enc a).length) (fun u hu v _ => by rw [hinv a u hu v]) k true 0 (zero_add k) [] []
        (by simp) (by simp) (fun _ hi => absurd hi (Nat.not_lt_zero _))).symm

/-- `BPTIMERAND` is unconditionally monotone in the randomness bound `r`. -/
theorem BPTIMERAND_mono_rand {α : Type} {enc : α ↪ List Bool} {t r₁ r₂ : ℕ → ℕ}
    (hr : ∀ n, r₁ n ≤ r₂ n) :
    BPTIMERAND enc t r₁ ⊆ BPTIMERAND enc t r₂ := by
  rintro A ⟨V, hV, hinv, hA⟩
  refine ⟨V, hV, fun a w hw u => ?_, fun a => ?_⟩
  · have htake : (w.take (r₁ (enc a).length)).length = r₁ (enc a).length := by
      simp only [List.length_take, hw, Nat.min_eq_left (hr _)]
    conv_lhs => rw [← List.take_append_drop (r₁ (enc a).length) w, List.append_assoc]
    rw [hinv a _ htake, ← hinv a _ htake (w.drop (r₁ (enc a).length)), List.take_append_drop]
  · have hle := hr (enc a).length
    have hcnt := acceptCount_eq_two_pow_mul_of_suffix_inv hle (hinv a)
    have hpow : 2 ^ r₂ (enc a).length =
        2 ^ (r₂ (enc a).length - r₁ (enc a).length) * 2 ^ r₁ (enc a).length := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, hcnt, Nat.mul_left_comm 2, Nat.mul_left_comm 3]
    exact ⟨fun ha => Nat.mul_le_mul_left _ ((hA a).1 ha),
      fun ha => Nat.mul_le_mul_left _ ((hA a).2 ha)⟩

/-! ### Bit-string enumeration and space-simulation helpers -/

/-- Space budget for `g n`-bit block enumeration plus Williams's `DTIME(t)` simulation clocked at
the instance length `n`. -/
private abbrev collapseBudget (t g : ℕ → ℕ) (n : ℕ) : ℕ :=
  g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + Nat.log2 n

/-- Since `n ≤ max n t`, `⌊log₂ n⌋ ≤ √(max n t · (⌊log₂ (max n t)⌋ + 1))`. -/
private theorem log2_le_sqrt_max_mul_log2_succ (n t : ℕ) :
    Nat.log2 n ≤ Nat.sqrt (max n t * (Nat.log2 (max n t) + 1)) := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.le_sqrt.mpr (Nat.mul_le_mul ((Nat.log_le_self 2 n).trans (le_max_left n t))
    ((Nat.log_mono_right (le_max_left n t)).trans (Nat.le_succ _)))

/-- A space-constructible `g` evaluated at `|enc a|` runs in space `g |enc a|`. -/
private theorem computableInSpace_of_spaceConstructible {α : Type} (enc : α ↪ List Bool)
    {g : ℕ → ℕ} (hg : SpaceConstructible g) :
    ComputableInSpaceWithOutput (fun a : α => g (enc a).length) enc encNat fun a =>
      g (enc a).length :=
  let ⟨_, hO⟩ := hg.computableInO
  (ComputableInSpaceWithOutput.of_inO hO).of_encIn_eq enc fun _ => rfl

/-- Form a fixed-width little-endian bit word in raw `encBits` encoding within a budget covering
its width. -/
@[local fun_prop]
private theorem budget_lowBits_bits {α : Type} {enc : α ↪ List Bool} {width value budget : α → ℕ}
    (hw : ComputableInSpaceWithOutput width enc encNat budget)
    (hv : ComputableInSpaceWithOutput value enc encNat budget) (hWidth : width ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => Cslib.BitString.lowBits (width x) (value x)) enc encBits budget :=
  ComputableInSpaceWithOutput.budget_comp_linear ComputableInSpaceWithOutput.listToBits
    (ComputableInSpaceWithOutput.budget_lowBits hw hv hWidth)

/-- Williams's square-root-space simulation for a verifier `V` clocked by the instance length
`|enc p.1|` rather than the pair length `|encProd enc encBits p|`. -/
private theorem verifier_inSpace {α : Type} (enc : α ↪ List Bool) {t : ℕ → ℕ}
    {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput V (encProd enc encBits) encBool fun p =>
      let x := max (encProd enc encBits p).length (t (enc p.1).length)
      Nat.sqrt (x * (Nat.log2 x + 1)) := by
  classical
  obtain ⟨c₁, c₂, _, k_m, Q, hfinite, M, hM⟩ := hV
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let x (p : α × List Bool) : ℕ := max (encProd enc encBits p).length (t (enc p.1).length)
  let clock (p : α × List Bool) : ℕ := c₁ * x p + c₂
  have hle (p : α × List Bool) : c₁ * t (enc p.1).length + c₂ ≤ clock p :=
    Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (le_max_right _ _)) c₂
  have hclock (p : α × List Bool) :
      (M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p)) (clock p)).Halted := by
    simpa only [Turing.MultiTapeNTM.initCfg] using ((hM p).runFrom_of_le (hle p)).1
  obtain ⟨simTime, simFactor, k', Q', hfinite', simulator, hsim⟩ :=
    Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision
      (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleEvaluator_correct M e)
      Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
      (encProd enc encBits) clock hclock
  obtain ⟨C, hC⟩ := williams_driver_space_le k_m (Fintype.card Q) Q c₁ c₂
  refine ⟨simTime, simFactor * C + 1, ⟨k', Q', hfinite', simulator, fun p => ?_⟩, fun p => ?_⟩
  · have h := hsim p
    have hsource := (hM p).runFrom_of_le (hle p)
    simp only [Turing.MultiTapeNTM.initCfg] at hsource
    have hout : decide ((M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p))
        (clock p)).output = [true]) = V p := by
      rw [hsource.2]
      cases hVp : V p <;> simp [indicator, hVp]
    refine ⟨by simpa only [hout] using h.1, h.2.1, h.2.2.mono ?_⟩
    have hmul := Nat.mul_le_mul_left simFactor
      (hC (encProd enc encBits p).length (x p) (le_max_left _ _))
    simp only [clock, x, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hmul ⊢
    omega
  · simp only [encBool_apply, List.length_singleton]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- Elementary upper bound `√(m · (⌊log₂ m⌋ + 1)) ≤ m + 1`. -/
private theorem sqrt_mul_log2_succ_le (m : ℕ) : Nat.sqrt (m * (Nat.log2 m + 1)) ≤ m + 1 := by
  have hlog : Nat.log2 m ≤ m := Nat.log2_eq_log_two ▸ Nat.log_le_self 2 m
  simpa only [Nat.sqrt_eq] using
    Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.le_succ m) (Nat.add_le_add_right hlog 1))

/-- On pairs of encoded length `m = 2 * n + 1 + k * gn`, `√(max m tn · (⌊log₂ (max m tn)⌋ + 1))`
is bounded linearly by `gn + √(max n tn · (⌊log₂ (max n tn)⌋ + 1))`. -/
private theorem sqrt_max_pairLen_le (k n tn gn : ℕ) :
    Nat.sqrt (max (2 * n + 1 + k * gn) tn *
      (Nat.log2 (max (2 * n + 1 + k * gn) tn) + 1)) ≤
      (2 * k + 5) * (gn + Nat.sqrt (max n tn * (Nat.log2 (max n tn) + 1))) + 5 := by
  set m := 2 * n + 1 + k * gn
  set u := max n tn
  by_cases htm : m ≤ tn
  · rw [show max m tn = u from (max_eq_right htm).trans (max_eq_right (by omega)).symm]
    exact (Nat.le_add_left _ gn).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))
  · rw [max_eq_left (by omega : tn ≤ m)]
    by_cases hg : k * gn ≤ 2 * n + 1
    · have hnu : n ≤ u := le_max_left n tn
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · have := sqrt_mul_log2_succ_le m
        omega
      · have hm6 : m ≤ 6 * u := by omega
        have hlog6 : Nat.log2 m ≤ Nat.log2 u + 3 :=
          Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr <| by
            have := Nat.lt_log2_self (n := u)
            rw [show (Nat.log2 u + 3).succ = (Nat.log2 u + 1) + 3 by omega, pow_add]
            omega)
        have hsqrt : Nat.sqrt (m * (Nat.log2 m + 1)) ≤
            5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) := by
          rw [← Nat.sqrt_eq (5 * _)]
          have hlt : u * (Nat.log2 u + 1) ≤ (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) ^ 2 :=
            Nat.le_of_lt (by simpa only [sq] using Nat.lt_succ_sqrt _)
          have hmul := Nat.mul_le_mul hm6 (show Nat.log2 m + 1 ≤ 4 * (Nat.log2 u + 1) by omega)
          exact Nat.sqrt_le_sqrt (by nlinarith)
        have := Nat.mul_le_mul (show 5 ≤ 2 * k + 5 by omega)
          (Nat.le_add_left (Nat.sqrt (u * (Nat.log2 u + 1))) gn)
        omega
    · have hsqrt := sqrt_mul_log2_succ_le m
      have hm_le : m ≤ (2 * k) * gn := Nat.mul_assoc 2 k gn ▸ by omega
      have := Nat.mul_le_mul (show 2 * k ≤ 2 * k + 5 by omega)
        (Nat.le_add_right gn (Nat.sqrt (u * (Nat.log2 u + 1))))
      omega

/-- One round of `interleaveBlocks`: for fixed `k`, extract bit `j` from each of the `k` blocks of
length `L` in `w` within space linear in the encoded input. -/
private theorem interleaveRow_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput
      (fun q : (List Bool × ℕ) × ℕ =>
        (List.range k).map fun i => q.1.1.getD (i * q.1.2 + q.2) false)
      (encProd (encProd encBits encNat) encNat) encBits
      fun q => (encProd (encProd encBits encNat) encNat q).length := by
  induction k with
  | zero =>
    change ComputableInSpaceWithOutput (fun _ : (List Bool × ℕ) × ℕ => ([] : List Bool)) _ _ _
    space
  | succ k ih =>
    have _ : ComputableInSpaceWithOutput
        (fun q : (List Bool × ℕ) × ℕ => [q.1.1.getD (k * q.1.2 + q.2) false])
        (encProd (encProd encBits encNat) encNat) encBits
        fun q => (encProd (encProd encBits encNat) encNat q).length :=
      (by space : ComputableInSpaceWithOutput
        (fun q : (List Bool × ℕ) × ℕ => q.1.1.getD (k * q.1.2 + q.2) false)
        (encProd (encProd encBits encNat) encNat) encBool
        fun q => (encProd (encProd encBits encNat) encNat q).length).of_enc_eq fun _ => rfl
    exact (by space : ComputableInSpaceWithOutput
      (fun q : (List Bool × ℕ) × ℕ =>
        ((List.range k).map fun i => q.1.1.getD (i * q.1.2 + q.2) false) ++
          [q.1.1.getD (k * q.1.2 + q.2) false])
      (encProd (encProd encBits encNat) encNat) encBits
      fun q => (encProd (encProd encBits encNat) encNat q).length).of_enc_eq fun q => by
        simp only [List.range_succ, List.map_append, List.map_singleton]

/-- Compute `interleaveBlocks k L w` in space `O(|w| + (k + 1) * L)`. -/
theorem interleaveBlocks_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun q : List Bool × ℕ => interleaveBlocks k q.2 q.1)
      (encProd encBits encNat) encBits fun q => q.1.length + (k + 1) * q.2 := by
  let encSt := encProd (encProd encBits encNat) (encProd encNat encBits)
  let step : (List Bool × ℕ) × (ℕ × List Bool) → (List Bool × ℕ) × (ℕ × List Bool) :=
    fun s => (s.1, (s.2.1 + 1,
      s.2.2 ++ (List.range k).map fun i => s.1.1.getD (i * s.1.2 + s.2.1) false))
  have _ := ComputableInSpaceWithOutput.budget_comp_linear (interleaveRow_inSpace k)
    (by space : ComputableInSpaceWithOutput
      (fun s : (List Bool × ℕ) × (ℕ × List Bool) => (s.1, s.2.1))
      encSt (encProd (encProd encBits encNat) encNat) fun s => (encSt s).length)
  have hstep : ComputableInSpaceWithOutput step encSt encSt fun s => (encSt s).length := by
    space [step]
  have hiter (q : List Bool × ℕ) : ∀ j,
      step^[j] (q, (0, [])) = (q, (j, (List.range j).flatMap fun r =>
        (List.range k).map fun i => q.1.getD (i * q.2 + r) false)) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hbd (q : List Bool × ℕ) (j : ℕ) (hj : j ≤ q.2) :
      (encSt (step^[j] (q, (0, [])))).length ≤ 16 * (q.1.length + (k + 1) * q.2) + 32 := by
    rw [hiter q j]
    simp only [encSt, length_encProd, encBits_apply, List.length_flatMap, List.length_map,
      List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    nlinarith [length_encNat_le_self j, length_encNat_le_self q.2, Nat.mul_le_mul_left k hj]
  have hit := ComputableInSpaceWithOutput.iterate (ComputableInSpaceWithOutput.snd encBits encNat)
    (by space : ComputableInSpaceWithOutput (fun q : List Bool × ℕ => (q, (0, ([] : List Bool))))
      (encProd encBits encNat) encSt fun q => (encProd encBits encNat q).length)
    hstep (Q := fun q => 16 * (q.1.length + (k + 1) * q.2) + 32)
    (B := fun q => 16 * (q.1.length + (k + 1) * q.2) + 32) hbd hbd
  refine ((ComputableInSpaceWithOutput.budget_comp_linear
    (by space : ComputableInSpaceWithOutput
      (fun s : (List Bool × ℕ) × (ℕ × List Bool) => s.2.2) encSt encBits fun s => (encSt s).length)
    hit).of_enc_eq fun q => hiter q q.2 ▸ rfl).weaken ⟨70, fun q => ?_⟩
  simp only [length_encProd, encBits_apply]
  nlinarith [length_encNat_le_self q.2]

/-- Guard an instance-clocked verifier directly on `p.1` by `p.1.length = k * g |enc a|` in
context space `|encBits w| + collapseBudget t g |enc a|`. -/
private theorem guardedPlainVerifier_inSpace {α : Type} (enc : α ↪ List Bool) (k : ℕ)
    {t g : ℕ → ℕ} (hg : SpaceConstructible g) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput
      (fun p : List Bool × α =>
        if p.1.length = k * g (enc p.2).length then V (p.2, p.1) else false)
      (encProd encBits enc) encBool
      fun p => (encBits p.1).length + collapseBudget t g (enc p.2).length := by
  let B (p : List Bool × α) : ℕ := (encBits p.1).length + collapseBudget t g (enc p.2).length
  have hctx : ComputableInSpaceWithOutput.CoversContext encBits enc B :=
    .of_le fun _ => Nat.add_le_add_left (Nat.le_add_left _ _) _
  have hV_flip := (verifier_inSpace enc hV).comp_logSpace
    (encIn := encProd encBits enc) (f := fun p : List Bool × α => (p.2, p.1)) (by logspace)
  have _ : ComputableInSpaceWithOutput (fun p : List Bool × α => p.1.length)
      (encProd encBits enc) encNat B :=
    ComputableInSpaceWithOutput.budget_comp_linear
      ((ComputableInSpaceWithOutput.inputLength encBits).mono_le fun w => Nat.log2_le_self _)
      (ComputableInSpaceWithOutput.budget_registers hctx)
  have _ := ComputableInSpaceWithOutput.budget_ofInput
    (computableInSpace_of_spaceConstructible enc hg) hctx
    (.of_le fun _ => ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_left _ _))
  have hcond : ComputableInSpaceWithOutput
      (fun p : List Bool × α => decide (p.1.length = k * g (enc p.2).length))
      (encProd encBits enc) encBool B := by space
  refine ((hcond.ite hV_flip (ComputableInSpaceWithOutput.constZero false)).of_enc_eq fun p => by
    by_cases h : p.1.length = k * g (enc p.2).length <;> simp [h]).weaken ⟨2 * k + 12, fun p => ?_⟩
  have hlogp := log2_length_encProd_le encBits enc p
  dsimp only [B, collapseBudget] at hlogp ⊢
  set u := g (enc p.2).length + Nat.sqrt (max (enc p.2).length (t (enc p.2).length) *
    (Nat.log2 (max (enc p.2).length (t (enc p.2).length)) + 1))
  by_cases h : p.1.length = k * g (enc p.2).length
  · have hpL : (encProd enc encBits (p.2, p.1)).length =
        2 * (enc p.2).length + 1 + k * g (enc p.2).length := by enc_len [h]
    have hsq := sqrt_max_pairLen_le k (enc p.2).length (t (enc p.2).length) (g (enc p.2).length)
    have hmul := Nat.mul_le_mul_left (2 * k + 5)
      (show u ≤ (encBits p.1).length + (u + Nat.log2 (enc p.2).length) + 1 by omega)
    simp only [h, decide_true, ↓reduceIte, hpL, u] at hmul ⊢
    nlinarith
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_mul]
    omega

/-- Evaluate an instance-clocked verifier on round-robin interleaved witness blocks in context
space `|encBits w| + collapseBudget t g |enc a|`. -/
private theorem guardedVerifier_inSpace {α : Type} (enc : α ↪ List Bool) (k : ℕ) {t g : ℕ → ℕ}
    (hg : SpaceConstructible g) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput
      (fun p : List Bool × α => V (p.2, interleaveBlocks k (g (enc p.2).length) p.1))
      (encProd encBits enc) encBool
      fun p => (encBits p.1).length + collapseBudget t g (enc p.2).length := by
  let B (p : List Bool × α) : ℕ := (encBits p.1).length + collapseBudget t g (enc p.2).length
  have hctx : ComputableInSpaceWithOutput.CoversContext encBits enc B :=
    .of_le fun _ => Nat.add_le_add_left (Nat.le_add_left _ _) _
  have _ := ComputableInSpaceWithOutput.budget_ofInput
    (computableInSpace_of_spaceConstructible enc hg) hctx
    (.of_le fun _ => ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_left _ _))
  have _ := ComputableInSpaceWithOutput.budget_registers hctx
  have hpair : ComputableInSpaceWithOutput
      (fun p : List Bool × α => (p.1, g (enc p.2).length))
      (encProd encBits enc) (encProd encBits encNat) B := by space
  have hint : ComputableInSpaceWithOutput
      (fun p : List Bool × α => interleaveBlocks k (g (enc p.2).length) p.1)
      (encProd encBits enc) encBits B :=
    ComputableInSpaceWithOutput.budget_comp
      (g := fun q : List Bool × ℕ => interleaveBlocks k q.2 q.1) (interleaveBlocks_inSpace k)
      hpair ⟨k + 2, fun p => by
        dsimp only [B, collapseBudget, encBits_apply]
        nlinarith⟩
  exact (ComputableInSpaceWithOutput.budget_let (S := fun a => collapseBudget t g (enc a).length)
    hint (guardedPlainVerifier_inSpace enc k hg hV) hctx
    (.of_le fun _ => Nat.le_add_left _ _)).of_enc_eq
    fun p => by simp only [length_interleaveBlocks, ↓reduceIte]

/-- Executable `j`-block width-`L` alternating quantifier evaluation from prefix `pre`. -/
private def evalAlt (pol : Bool) : ℕ → (List Bool → Bool) → ℕ → List Bool → Bool
  | 0, f, _, pre => f pre
  | j + 1, f, L, pre =>
    if pol then
      (List.range (2 ^ L)).any fun i => evalAlt false j f L (pre ++ Cslib.BitString.lowBits L i)
    else
      !((List.range (2 ^ L)).any fun i =>
        !evalAlt true j f L (pre ++ Cslib.BitString.lowBits L i))

/-- `evalAlt` decides `Alternation` over `j` blocks of width `L`. -/
private theorem evalAlt_eq_true_iff (pol : Bool) (j : ℕ) (f : List Bool → Bool) (L : ℕ)
    (pre : List Bool) :
    evalAlt pol j f L pre = true ↔
      Alternation pol (List.replicate j L) fun v => f (pre ++ v) = true := by
  induction j generalizing pol pre with
  | zero => simp [evalAlt]
  | succ j ih =>
    cases pol
    · simp only [evalAlt, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
        List.mem_range, Bool.not_eq_false, List.replicate_succ, alternation_false_cons]
      refine ⟨fun hall w hw => ?_, fun hall i _ => (ih true _).mpr ?_⟩
      · have h := (ih true _).mp (hall (Cslib.BitString.lsbValue w)
          (hw ▸ Cslib.BitString.lsbValue_lt w))
        simpa only [hw ▸ Cslib.BitString.lowBits_lsbValue w, List.append_assoc] using h
      · simpa only [List.append_assoc] using
          hall (Cslib.BitString.lowBits L i) (Cslib.BitString.length_lowBits L i)
    · simp only [evalAlt, ↓reduceIte, List.any_eq_true, List.mem_range, List.replicate_succ,
        alternation_true_cons]
      refine ⟨fun ⟨i, _, h⟩ => ⟨_, Cslib.BitString.length_lowBits L i,
        by simpa only [List.append_assoc] using (ih false _).mp h⟩, fun ⟨w, hw, h⟩ => ?_⟩
      refine ⟨Cslib.BitString.lsbValue w, hw ▸ Cslib.BitString.lsbValue_lt w, (ih false _).mpr ?_⟩
      simpa only [hw ▸ Cslib.BitString.lowBits_lsbValue w, List.append_assoc] using h

/-- Context-form space simulation of `evalAlt` by induction on the alternation depth `j`. -/
private theorem evalAlt_inSpace {α : Type} (enc : α ↪ List Bool) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) {S : α → ℕ}
    (hS : ∀ a, g (enc a).length + Nat.log2 (enc a).length ≤ S a)
    {F : List Bool × α → Bool}
    (hF : ComputableInSpaceWithOutput F (encProd encBits enc) encBool
      fun p => (encBits p.1).length + S p.2) :
    ∀ (j : ℕ) (pol : Bool),
      ComputableInSpaceWithOutput
        (fun p : List Bool × α =>
          evalAlt pol j (fun w => F (w, p.2)) (g (enc p.2).length) p.1)
        (encProd encBits enc) encBool
        fun p => (encBits p.1).length + S p.2
  | 0, _ => hF
  | j + 1, pol => by
    let encCtx := encProd encBits enc
    let SCtx (p : List Bool × α) : ℕ := (encBits p.1).length + S p.2
    let SQ (q : ℕ × (List Bool × α)) : ℕ := (encNat q.1).length + SCtx q.2
    have hlogCtx (p : List Bool × α) : Nat.log2 (encCtx p).length ≤ 3 * (SCtx p + 1) := by
      have := log2_length_encProd_le encBits enc p; have := hS p.2
      dsimp only [encCtx, SCtx]; omega
    have hctx : ComputableInSpaceWithOutput.CoversContext encBits enc SCtx :=
      .of_le fun p => by have := hS p.2; dsimp only [SCtx]; omega
    have hctxQ : ComputableInSpaceWithOutput.CoversContext encNat encCtx SQ :=
      ⟨3, fun q => by have := hlogCtx q.2; dsimp only [SQ]; omega⟩
    have hg_le : (fun p : List Bool × α => g (enc p.2).length) ≼ SCtx :=
      .of_le fun p => by have := hS p.2; dsimp only [SCtx]; omega
    have hg_ctx := ComputableInSpaceWithOutput.budget_ofInput
      (computableInSpace_of_spaceConstructible enc hg) hctx hg_le
    have hm := ComputableInSpaceWithOutput.budget_twoPow hg_ctx hg_le
    have _ :=
      ComputableInSpaceWithOutput.budget_ofInput
      (ComputableInSpaceWithOutput.budget_registers hctx) hctxQ
      (.of_le fun _ => Nat.le_add_left _ _)
    have _ :=
      ComputableInSpaceWithOutput.budget_ofInput hg_ctx hctxQ (.of_le fun _ => Nat.le_add_left _ _)
    have _ : (fun q : ℕ × (List Bool × α) => g (enc q.2.2).length) ≼ SQ :=
      .of_le fun q => by have := hS q.2.2; dsimp only [SQ, SCtx]; omega
    have hconcat : ComputableInSpaceWithOutput
        (fun q : ℕ × (List Bool × α) =>
          q.2.1 ++ Cslib.BitString.lowBits (g (enc q.2.2).length) q.1)
        (encProd encNat encCtx) encBits SQ := by space
    have hinner := (evalAlt_inSpace enc hg hS hF j (!pol)).comp_logSpace_context
      (f := fun r : List Bool × (List Bool × α) => (r.1, r.2.2))
      (S := fun p => 3 * (SCtx p + 1)) (by logspace)
      (.of_le fun _ => by dsimp only [SCtx]; omega) hlogCtx
    have hbody :=
      ComputableInSpaceWithOutput.budget_let (S := fun p => 3 * (SCtx p + 1)) hconcat hinner hctxQ
      ⟨3, fun _ => by dsimp only [SQ]; omega⟩
    have hwk : (fun p : List Bool × α => SCtx p + Nat.log2 (encCtx p).length) ≼ SCtx :=
      ⟨4, fun p => by have := hlogCtx p; dsimp only; omega⟩
    cases pol
    · exact ((ComputableInSpaceWithOutput.budget_boolNot
        (hm.anyWith (ComputableInSpaceWithOutput.budget_boolNot hbody))).of_enc_eq
        fun p => by simp [evalAlt]).weaken hwk
    · exact ((hm.anyWith hbody).of_enc_eq fun p => by simp [evalAlt]).weaken hwk

/-! ### Unconditional space collapses -/

/-- **Space collapse for `ΣₖTIMEGUESS(t, g)`**: `k` alternating `g n`-bit blocks with an
instance-clocked `O(t n)` verifier run in space `O(g n + √(n' log₂ n'))` (`n' = max n (t n)`). -/
theorem SigmaKTIMEGUESS_subset_DSPACE {α : Type} (enc : α ↪ List Bool) (k : ℕ)
    {t g : ℕ → ℕ} (hg : SpaceConstructible g) :
    SigmaKTIMEGUESS k enc t g ⊆
      DSPACE enc (fun n =>
        g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) := by
  rintro A ⟨V, hV, _, hA⟩
  let S (a : α) : ℕ := collapseBudget t g (enc a).length
  let F (p : List Bool × α) : Bool := V (p.2, interleaveBlocks k (g (enc p.2).length) p.1)
  have heval := evalAlt_inSpace enc hg (S := S) (fun _ => by dsimp only [S, collapseBudget]; omega)
    (guardedVerifier_inSpace enc k hg hV) k true
  have hdec : ComputableInSpaceWithOutput
      (fun a : α => evalAlt true k (fun w => F (w, a)) (g (enc a).length) []) enc encBool S :=
    (heval.comp_logSpace (f := fun a : α => ([], a)) (by logspace)).weaken
      ⟨2, fun _ => by dsimp only [S, collapseBudget]; enc_len⟩
  have hset : A = {a | evalAlt true k (fun w => F (w, a)) (g (enc a).length) [] = true} := by
    ext a
    simpa only [Set.mem_ofPred_eq, evalAlt_eq_true_iff, List.nil_append] using hA a
  rw [hset]
  exact DSPACE_mono_of_le_mul_add (C := 2) (fun n => by
    have hlog := log2_le_sqrt_max_mul_log2_succ n (t n)
    dsimp only [collapseBudget] at hlog ⊢
    omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t g) hdec fun _ => le_rfl)

/-- Majority-acceptance decider over `r |enc a|`-bit strings for any instance-clocked verifier `V`,
without requiring a promise gap. -/
private theorem majorityAcceptCount_inSpace {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpaceWithOutput
      (fun a : α => decide (2 ^ r (enc a).length < 2 * acceptCount V a (r (enc a).length)))
      enc encBool (fun a => collapseBudget t r (enc a).length) := by
  let S (a : α) : ℕ := collapseBudget t r (enc a).length
  let SQ (q : ℕ × α) : ℕ := (encNat q.1).length + S q.2
  have hS (a : α) : r (enc a).length + Nat.log2 (enc a).length ≤ S a := by
    dsimp only [S, collapseBudget]; omega
  have hctx : ComputableInSpaceWithOutput.CoversContext encNat enc SQ :=
    .of_le fun q => by have := hS q.2; dsimp only [SQ]; omega
  have hr_le : (fun a : α => r (enc a).length) ≼ S := .of_le fun a => by have := hS a; omega
  have hm := ComputableInSpaceWithOutput.budget_twoPow
    ((computableInSpace_of_spaceConstructible enc hr).weaken hr_le) hr_le
  have hrQ : (fun q : ℕ × α => r (enc q.2).length) ≼ SQ :=
    .of_le fun q => by have := hS q.2; dsimp only [SQ]; omega
  have _ := ComputableInSpaceWithOutput.budget_ofInput
    (computableInSpace_of_spaceConstructible enc hr) hctx hrQ
  have hlow : ComputableInSpaceWithOutput
      (fun q : ℕ × α => Cslib.BitString.lowBits (r (enc q.2).length) q.1)
      (encProd encNat enc) encBits SQ := by space
  have hp := ComputableInSpaceWithOutput.budget_let hlow (guardedPlainVerifier_inSpace enc 1 hr hV)
    hctx (.of_le fun _ => Nat.le_add_left _ _)
  refine ((hm.majorityWith hp).weaken
    ⟨2, fun a => by
      have := hS a
      dsimp only [S] at this ⊢
      omega⟩).of_enc_eq fun a => ?_
  refine congrArg (fun m => encBool (decide (2 ^ r (enc a).length < 2 * m))) ?_
  set L := r (enc a).length
  rw [List.countP_congr (q := fun i => V (a, Cslib.BitString.lowBits L i)) fun i _ => by simp [L],
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    show ((List.range (2 ^ L)).filter fun i => V (a, Cslib.BitString.lowBits L i)).toFinset =
      (Finset.range (2 ^ L)).filter fun i => V (a, Cslib.BitString.lowBits L i) = true by
      ext; simp, Finset.card_filter, ← Fin.sum_univ_eq_sum_range, acceptCount, Finset.card_filter]
  rw [← (Cslib.BitString.equivFin L).symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]

/-- **Space collapse for `BPTIMERAND(t, r)`**: two-sided bounded-error instance-clocked `O(t n)`
verifiers over `r n`-bit random strings run in space `O(r n + √(n' log₂ n'))`
(`n' = max n (t n)`). -/
theorem BPTIMERAND_subset_DSPACE {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) :
    BPTIMERAND enc t r ⊆
      DSPACE enc (fun n =>
        r n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) := by
  rintro A ⟨V, hV, _, hA⟩
  have hmaj := majorityAcceptCount_inSpace enc hr hV
  have hset : A = {a | decide (2 ^ r (enc a).length < 2 * acceptCount V a (r (enc a).length)) =
      true} := by
    ext a
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    have := Nat.two_pow_pos (r (enc a).length)
    exact ⟨fun ha => by have := (hA a).1 ha; omega,
      fun hlt => by by_contra hna; have := (hA a).2 hna; omega⟩
  rw [hset]
  exact DSPACE_mono_of_le_mul_add (C := 2) (fun n => by
    have := log2_le_sqrt_max_mul_log2_succ n (t n)
    dsimp only [collapseBudget] at this ⊢
    omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t r) hmaj fun _ => le_rfl)

/-! ### Prefix-locality bounds and unconditional linear-time collapses -/

/-- A verifier halting in `c₁ * t |enc a| + c₂` steps on `delimit (enc a) ++ w` depends only on
the first `c₁ * t |enc a| + c₂` bits of `w`. -/
theorem verifier_eq_take_of_time {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {V : α × List Bool → Bool} {c₁ c₂ : ℕ} {s : ℕ → ℕ}
    (hV : DecidableInTimeAndSpace {p : α × List Bool | V p = true}
      (encProd enc encBits) (fun p => c₁ * t (enc p.1).length + c₂)
      (fun p => s (encProd enc encBits p).length))
    (a : α) (w : List Bool) :
    V (a, w) = V (a, w.take (c₁ * t (enc a).length + c₂)) := by
  obtain ⟨k_m, Q, _, M, hM⟩ := hV
  set T := c₁ * t (enc a).length + c₂
  have h1 := (hM (a, w)).runFrom_of_le le_rfl
  have h2 := (hM (a, w.take T)).runFrom_of_le le_rfl
  have hsplit : encProd enc encBits (a, w) =
      encProd enc encBits (a, w.take T) ++ w.drop T := by
    simp only [encProd_apply, encBits_apply, List.append_assoc, List.take_append_drop]
  rcases le_or_gt w.length T with hle | hlt
  · rw [List.take_of_length_le hle]
  · have hlen : T ≤ (encProd enc encBits (a, w.take T)).length := by
      enc_len [List.length_take, Nat.min_eq_left hlt.le]
    have hmatch := Turing.MultiTapeTM.matches_runFrom_append M
      (encProd enc encBits (a, w.take T)) (w.drop T) hlen
    rw [← hsplit] at hmatch
    have hind := List.singleton_injective (h2.2.symm.trans (hmatch.output.trans h1.2))
    cases hVw : V (a, w) <;> cases hVt : V (a, w.take T) <;>
      simp [indicator, hVw, hVt] at hind ⊢

/-- Time-prefix locality lifts `acceptCount` from any `L ≥ c₁ * t |enc a| + c₂` up to `m ≥ L`. -/
theorem acceptCount_eq_two_pow_mul_of_time {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {V : α × List Bool → Bool} {c₁ c₂ : ℕ} {s : ℕ → ℕ}
    (hV : DecidableInTimeAndSpace {p : α × List Bool | V p = true}
      (encProd enc encBits) (fun p => c₁ * t (enc p.1).length + c₂)
      (fun p => s (encProd enc encBits p).length))
    {a : α} {L m : ℕ} (hT : c₁ * t (enc a).length + c₂ ≤ L) (hle : L ≤ m) :
    acceptCount V a m = 2 ^ (m - L) * acceptCount V a L := by
  rw [acceptCount, acceptCount, ← Cslib.BitString.card_filter_take hle fun w => V (a, w) = true]
  congr 1
  ext w
  have h1 := verifier_eq_take_of_time hV a (List.ofFn w)
  have h2 := verifier_eq_take_of_time hV a ((List.ofFn w).take L)
  rw [List.take_take, Nat.min_eq_left hT] at h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1.trans h2.symm]

/-- **Unconditional linear-time collapse for `SigmaKTIMEGUESS k`:** combining suffix-padding
invariance and time-prefix locality, every `SigmaKTIMEGUESS k encBits id g` language lies in
`DSPACE encBits (fun n => n)` for arbitrary (even uncomputable or `≤ 1`) guess bounds `g`. -/
theorem SigmaKTIMEGUESS_id_subset_DSPACE_id (k : ℕ) (g : ℕ → ℕ) :
    SigmaKTIMEGUESS k encBits id g ⊆ DSPACE encBits (fun n => n) := by
  rintro A ⟨V, ⟨c₁, c₂, s, hV⟩, hinv, hmem⟩
  let g' (n : ℕ) : ℕ := c₁ * n + c₂
  have hg'_sc : SpaceConstructible g' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hA_eq (x : List Bool) :
      x ∈ A ↔ Alternation true (List.replicate k (g' x.length))
        fun w => V (x, interleaveBlocks k (g' x.length) w) = true := by
    rw [hmem x]
    simp only [encBits_apply]
    rcases le_total (g x.length) (g' x.length) with hle | hle
    · simpa only [List.nil_append] using
        (alternation_interleaveBlocks_iff_of_suffix_inv (P := fun w => V (x, w) = true) hle
          (fun u hu v _ => by rw [hinv x u hu v]) k true 0 (zero_add k) [] []
          (by simp) (by simp) (fun _ hi => absurd hi (Nat.not_lt_zero _))).symm
    · cases k with
      | zero =>
        simp only [List.replicate_zero, alternation_nil, interleaveBlocks_zero]
      | succ k' =>
        have htake_inv (u : List Bool) (hu : u.length = (k' + 1) * g' x.length) (v : List Bool)
            (_ : v.length = (k' + 1) * (g x.length - g' x.length)) :
            V (x, u ++ v) = true ↔ V (x, u) = true := by
          have hT : g' x.length ≤ u.length := by
            rw [hu]
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k')
          have h1 := verifier_eq_take_of_time hV x (u ++ v)
          have h2 := verifier_eq_take_of_time hV x u
          simp only [id_eq, encBits_apply] at h1 h2
          rw [List.take_append_of_le_length hT] at h1
          rw [h1, ← h2]
        simpa only [List.nil_append] using
          alternation_interleaveBlocks_iff_of_suffix_inv (P := fun w => V (x, w) = true) hle
            htake_inv (k' + 1) true 0 (zero_add _) [] [] (by simp) (by simp)
            (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hA_mem : A ∈ SigmaKTIMEGUESS k encBits id g' := by
    refine ⟨V, ⟨c₁, c₂, s, hV⟩, fun x w hw u => ?_, hA_eq⟩
    cases k with
    | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      subst hw0
      exact hinv x [] (by simp) u
    | succ k' =>
      have hT : c₁ * x.length + c₂ ≤ w.length := by
        rw [hw]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k')
      have h1 := verifier_eq_take_of_time hV x (w ++ u)
      have h2 := verifier_eq_take_of_time hV x w
      simp only [id_eq, encBits_apply] at h1 h2
      rw [List.take_append_of_le_length hT] at h1
      exact h1.trans h2.symm
  refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 2) (fun n => ?_)
    (SigmaKTIMEGUESS_subset_DSPACE encBits k hg'_sc hA_mem)
  have hsqrt := sqrt_mul_log2_succ_le n
  simp only [id_eq, max_self, g', Nat.add_mul]
  omega

/-- **Unconditional linear-time collapse for `BPTIMERAND`:** combining suffix-padding invariance
and time-prefix locality, every `BPTIMERAND encBits id r` language lies in
`DSPACE encBits (fun n => n)` for arbitrary (even uncomputable or `≤ 1`) randomness bounds `r`. -/
theorem BPTIMERAND_id_subset_DSPACE_id (r : ℕ → ℕ) :
    BPTIMERAND encBits id r ⊆ DSPACE encBits (fun n => n) := by
  rintro A ⟨V, ⟨c₁, c₂, s, hV⟩, hinv, hmem⟩
  let r' (n : ℕ) : ℕ := c₁ * n + c₂
  have hr'_sc : SpaceConstructible r' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hA_mem : A ∈ BPTIMERAND encBits id r' := by
    refine ⟨V, ⟨c₁, c₂, s, hV⟩, fun x w hw u => ?_, fun x => ?_⟩
    · have h1 := verifier_eq_take_of_time hV x (w ++ u)
      have h2 := verifier_eq_take_of_time hV x w
      have hT : c₁ * x.length + c₂ ≤ w.length := by simpa [r'] using hw.ge
      simp only [id_eq, encBits_apply] at h1 h2
      rw [List.take_append_of_le_length hT] at h1
      exact h1.trans h2.symm
    · rcases le_total (r x.length) (r' x.length) with hle | hle
      · have hcnt := acceptCount_eq_two_pow_mul_of_suffix_inv hle (hinv x)
        have hpow : 2 ^ r' x.length = 2 ^ (r' x.length - r x.length) * 2 ^ r x.length := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [encBits_apply, hpow, hcnt, Nat.mul_left_comm 2, Nat.mul_left_comm 3]
        exact ⟨fun ha => Nat.mul_le_mul_left _ ((hmem x).1 ha),
          fun ha => Nat.mul_le_mul_left _ ((hmem x).2 ha)⟩
      · have hcnt := acceptCount_eq_two_pow_mul_of_time hV (a := x) (by simp [r']) hle
        have hpow : 2 ^ r x.length = 2 ^ (r x.length - r' x.length) * 2 ^ r' x.length := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hpos : 0 < 2 ^ (r x.length - r' x.length) := Nat.two_pow_pos _
        refine ⟨fun ha => ?_, fun hna => ?_⟩
        · have h1 := (hmem x).1 ha
          rw [encBits_apply, hpow, hcnt, Nat.mul_left_comm 2, Nat.mul_left_comm 3] at h1
          exact Nat.le_of_mul_le_mul_left h1 hpos
        · have h1 := (hmem x).2 hna
          rw [encBits_apply, hpow, hcnt, Nat.mul_left_comm 3] at h1
          exact Nat.le_of_mul_le_mul_left h1 hpos
  refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 2) (fun n => ?_)
    (BPTIMERAND_subset_DSPACE encBits hr'_sc hA_mem)
  have hsqrt := sqrt_mul_log2_succ_le n
  simp only [id_eq, max_self, r', Nat.add_mul]
  omega

/-! ### General and linear-space strict separations -/

/-- Shared space-hierarchy step separating
`DSPACE (g + √(max n (t n) · (⌊log₂ (max n (t n))⌋ + 1)))` from `DSPACE s`. -/
private theorem DSPACE_add_sqrt_ssubset_DSPACE {t g s : ℕ → ℕ}
    (hs : SpaceConstructible s)
    (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    DSPACE encBits (fun n => g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) ⊂
      DSPACE encBits s := by
  have hsqrt := eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom
  obtain ⟨c₀, hs', hlog', hEq⟩ := exists_shift_of_eventually_log2_le hs
    ((hsqrt 1).mono fun n _ => (log2_le_sqrt_max_mul_log2_succ n (t n)).trans (by omega))
  refine lt_of_lt_of_eq (DSPACE_ssubset_DSPACE hs' hlog' fun c => ?_) hEq
  filter_upwards [hg_dom (2 * c), hsqrt (2 * c)] with n hng hns
  rw [Nat.mul_add]
  rw [Nat.two_mul, Nat.add_mul] at hng hns
  omega

/-- **General strict separation for `ΣₖTIMEGUESS(t, g)`**: holds whenever `g, s` are
space-constructible, `g = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem SigmaKTIMEGUESS_ssubset_DSPACE {k : ℕ} {t g s : ℕ → ℕ}
    (hg : SpaceConstructible g) (hs : SpaceConstructible s)
    (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    SigmaKTIMEGUESS k encBits t g ⊂ DSPACE encBits s :=
  (SigmaKTIMEGUESS_subset_DSPACE encBits k hg).trans_ssubset
    (DSPACE_add_sqrt_ssubset_DSPACE hs hg_dom ht_dom)

/-- **General strict separation for `BPTIMERAND(t, r)`**: holds whenever `r, s` are
space-constructible, `r = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem BPTIMERAND_ssubset_DSPACE {t r s : ℕ → ℕ}
    (hr : SpaceConstructible r) (hs : SpaceConstructible s)
    (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    BPTIMERAND encBits t r ⊂ DSPACE encBits s :=
  (BPTIMERAND_subset_DSPACE encBits hr).trans_ssubset
    (DSPACE_add_sqrt_ssubset_DSPACE hs hr_dom ht_dom)

/-- **Linear-space separation for `ΣₖTIMEGUESS(⌊n ^ (2 - ε)⌋₊, g)`** (`ε > 0`,
space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    SigmaKTIMEGUESS k encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) g ⊂ DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_rpow_lt_two_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl)
      (sub_lt_self 2 hε))

/-- **Linear-space separation for `BPTIMERAND(⌊n ^ (2 - ε)⌋₊, r)`** (`ε > 0`,
space-constructible `r = o(n)`). -/
theorem BPTIMERAND_rpow_sub_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    BPTIMERAND encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) r ⊂ DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_rpow_lt_two_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl)
      (sub_lt_self 2 hε))

/-- **Linear-space separation for `ΣₖTIMEGUESS(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, g)`**
(space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n) :
    SigmaKTIMEGUESS k encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) g ⊂
      DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_sq_div_log2_sq_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl))

/-- **Linear-space separation for `BPTIMERAND(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, r)`**
(space-constructible `r = o(n)`). -/
theorem BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n) :
    BPTIMERAND encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) r ⊂
      DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_sq_div_log2_sq_mul_log2_le_sq (s := id) (Eventually.of_forall fun _ => le_rfl))

end Cslib.Complexity
