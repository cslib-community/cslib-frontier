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
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Williams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Finite.List

/-!
# Time–space separations for bounded-guess alternating and bounded-randomness time

Combining Williams's square-root-space simulation of deterministic time
(`Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision`, [Williams2025]) with
space-reusing block enumeration (`Turing.MultiTapeTM.ComputableInSpace.anyWith` and
`.majorityWith`) collapses both bounded-guess alternating time
(`Cslib.Complexity.SigmaKTIMEGUESS`) and bounded-randomness probabilistic time
(`Cslib.Complexity.BPTIMERAND`) into deterministic space, and separates both strictly from
deterministic space via `Cslib.Complexity.DSPACE_ssubset_DSPACE`.

For a deterministic verifier `V` on encoded instance–witness pairs `(a, w)` clocked at time
`O(t n)` in the **instance length** `n = |enc a|` (not the combined pair length
`2 * n + 1 + |w|`):
* `SigmaKTIMEGUESS k enc t g`: `k` alternating quantifiers (`Cslib.Complexity.Alternation`) over
  witness blocks of length `g n` (`NTIMEGUESS(t, g)` at `k = 1`).
* `BPTIMERAND enc t r`: two-sided bounded error `≥ 2/3` over uniform `r n`-bit strings
  (`Cslib.Complexity.acceptCount`).

For space-constructible `g` (resp. `r`), simulating `V` via Williams's driver and absorbing the
encoded pair length `2 * n + 1 + k * g n` into `g n` places these classes in
`DSPACE(g n + √(n' log₂ n'))` (resp. `DSPACE(r n + √(n' log₂ n'))`) where `n' = max n (t n)`,
yielding strict separations from `DSPACE(n)` whenever `g, r = o(n)` and `t(n) = ⌊n ^ (2 - ε)⌋₊`
(`ε > 0`) or `t(n) = n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2`. Moreover, because `V` is clocked at `O(t n)` on
the instance length `n`, linear-time `SigmaKTIMEGUESS 1` and `BPTIMERAND` cannot exploit more than
`O(n)` guess or random bits even when `g, r` grow arbitrarily fast (`2 ^ (2 ^ n)`), so both remain
inside `DSPACE(n)`.

## Main definitions

* `Cslib.Complexity.SigmaKTIMEGUESS`: `k`-alternation bounded-guess time `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND`: bounded-randomness two-sided-error time `BPTIMERAND(t, r)`.

## Main results

* `Cslib.Complexity.SigmaKTIMEGUESS_subset_DSPACE`: space collapse for `ΣₖTIMEGUESS(t, g)`.
* `Cslib.Complexity.BPTIMERAND_subset_DSPACE`: space collapse for `BPTIMERAND(t, r)`.
* `Cslib.Complexity.SigmaKTIMEGUESS_one_id_subset_DSPACE_id_of_eventually_le`,
  `Cslib.Complexity.BPTIMERAND_id_subset_DSPACE_id_of_eventually_le`: linear-time verifiers cannot
  smuggle extra time via superlinear guess/randomness bounds (e.g. `g(n) = r(n) = 2 ^ (2 ^ n)`).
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

/-- **Bounded-guess alternating time** `ΣₖTIMEGUESS(t, g)`: problems decided by a deterministic
verifier `V` running in time `O(t |enc a|)` on encoded instance–witness pairs `(a, w)` under `k`
alternating witness blocks of length `g |enc a|` (`NTIMEGUESS(t, g)` at `k = 1`, see
`Cslib.Complexity.mem_SigmaKTIMEGUESS_one_iff`).

The verifier clock is evaluated at the instance length `n = |enc a|` rather than the encoded pair
length `2 * n + 1 + |w|`. -/
def SigmaKTIMEGUESS {α : Type} (k : ℕ) (enc : α ↪ List Bool) (t g : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
    ∀ a, a ∈ A ↔ Alternation true (List.replicate k (g (enc a).length)) fun w => V (a, w) = true}

/-- **Bounded-randomness probabilistic time** `BPTIMERAND(t, r)`: problems decided by a
deterministic verifier `V` running in time `O(t |enc a|)` on encoded pairs `(a, w)` with
two-sided error `≤ 1/3` over uniform `r |enc a|`-bit strings.

The verifier clock is evaluated at the instance length `n = |enc a|` rather than the encoded pair
length `2 * n + 1 + |w|`. -/
def BPTIMERAND {α : Type} (enc : α ↪ List Bool) (t r : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ V : α × List Bool → Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) ∧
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
        ∀ a, a ∈ A ↔
          Alternation true (List.replicate k (g (enc a).length)) fun w => V (a, w) = true :=
  Iff.rfl

/-- `SigmaKTIMEGUESS 1 enc t g` is bounded-nondeterminism time `NTIMEGUESS(t, g)`. -/
theorem mem_SigmaKTIMEGUESS_one_iff {α : Type} {enc : α ↪ List Bool} {t g : ℕ → ℕ} {A : Set α} :
    A ∈ SigmaKTIMEGUESS 1 enc t g ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = g (enc a).length ∧ V (a, w) = true := by
  simp only [mem_SigmaKTIMEGUESS_iff, List.replicate_one, alternation_singleton_true]

/-- Unfold membership in `BPTIMERAND enc t r`. -/
theorem mem_BPTIMERAND_iff {α : Type} {enc : α ↪ List Bool} {t r : ℕ → ℕ} {A : Set α} :
    A ∈ BPTIMERAND enc t r ↔
      ∃ V : α × List Bool → Bool,
        (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
          DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => s (encProd enc encBits p).length)) ∧
        ∀ a, (a ∈ A → 2 * 2 ^ r (enc a).length ≤ 3 * acceptCount V a (r (enc a).length)) ∧
          (a ∉ A → 3 * acceptCount V a (r (enc a).length) ≤ 2 ^ r (enc a).length) :=
  Iff.rfl

/-! ### Bit-string enumeration and space-simulation helpers -/

/-- Space budget for `g n`-bit block enumeration plus Williams's `DTIME(t)` simulation clocked at
the instance length `n`. -/
private abbrev collapseBudget (t g : ℕ → ℕ) (n : ℕ) : ℕ :=
  g n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + Nat.log2 n

/-- Since `n ≤ m ≤ max m t`, `⌊log₂ n⌋ ≤ √(max m t · (⌊log₂ (max m t)⌋ + 1))`. -/
private theorem log2_le_sqrt_max_mul_log2_succ (n m t : ℕ) (hnm : n ≤ m) :
    Nat.log2 n ≤ Nat.sqrt (max m t * (Nat.log2 (max m t) + 1)) := by
  have hle : n ≤ max m t := hnm.trans (le_max_left m t)
  simp only [Nat.log2_eq_log_two]
  exact Nat.le_sqrt.mpr (Nat.mul_le_mul ((Nat.log_le_self 2 n).trans hle)
    ((Nat.log_mono_right hle).trans (Nat.le_succ _)))

/-- Counting accepted `L`-bit strings via `List.range (2 ^ L)` and `lowBits L` matches
`acceptCount`. -/
private theorem countP_range_two_pow_lowBits {α : Type} (V : α × List Bool → Bool) (a : α)
    (L : ℕ) :
    (List.range (2 ^ L)).countP (fun i => V (a, Cslib.BitString.lowBits L i)) =
      acceptCount V a L := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    acceptCount]
  refine Finset.card_bij (fun i hi => (Cslib.BitString.equivFin L).symm
      ⟨i, List.mem_range.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hi))⟩)
    (fun i hi => ?_) (fun _ _ _ _ h => congrArg Fin.val
      ((Cslib.BitString.equivFin L).symm.injective h)) (fun w hw => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Cslib.BitString.lowBits_eq_ofFn_equivFin_symm] at hi ⊢
    exact hi.2
  · refine ⟨(Cslib.BitString.equivFin L w).val, ?_,
      (Cslib.BitString.equivFin L).symm_apply_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_range] at hw ⊢
    refine ⟨(Cslib.BitString.equivFin L w).isLt, ?_⟩
    rwa [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm, Equiv.symm_apply_apply]

/-- A space-constructible `g` evaluated at `|enc a|` runs in space `g |enc a|`. -/
private theorem computableInSpace_of_spaceConstructible {α : Type} (enc : α ↪ List Bool)
    {g : ℕ → ℕ} (hg : SpaceConstructible g) :
    ComputableInSpace (fun a : α => g (enc a).length) enc encNat fun a => g (enc a).length := by
  obtain ⟨_, hO⟩ := hg.computableInO
  exact (ComputableInSpace.of_inO hO).of_encIn_eq enc fun _ => rfl

/-- Bound Williams's driver space when the input has length `N` and the source machine halts in
`c₁ * t_n + c₂` steps (clocked by instance length, not pair length). -/
private theorem driver_space_le_sqrt_max (k s : ℕ) (Q : Type) (c₁ c₂ : ℕ) :
    ∃ C, ∀ N t_n : ℕ,
      let x := max N t_n
      Turing.MultiTapePTM.BlockComputation.Driver.space k
        (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleAllowance k s Q)
        Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
        N (c₁ * t_n + c₂) ≤
        C * Nat.sqrt (x * (Nat.log2 x + 1)) + C := by
  obtain ⟨c, hc⟩ := Turing.MultiTapePTM.BlockComputation.Driver.space_sq_le k s Q
  let a := c₁ + c₂ + 2
  let K := 2 * a * (a.size + 2)
  refine ⟨c * K + 1, fun N t_n => ?_⟩
  set x := max N t_n
  have hNx : N ≤ x := le_max_left N t_n
  have htx : t_n ≤ x := le_max_right N t_n
  let y := max (N + 1) (c₁ * t_n + c₂)
  have hy : y ≤ a * (x + 1) :=
    max_le
      ((Nat.add_le_add_right hNx 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      ((Nat.add_le_add_right (Nat.mul_le_mul_left c₁ htx) c₂).trans (by
        dsimp only [a]
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega))
  have hsize : y.size ≤ (a.size + 2) * (Nat.log2 x + 1) := by
    have h1 := (Nat.size_le_size hy).trans (Nat.size_mul_le a (x + 1))
    have hsucc : (x + 1).size ≤ x.size + 1 := Nat.size_le.mpr <| by
      rw [pow_succ]
      have := Nat.lt_size_self x
      omega
    have hxsize : x.size ≤ Nat.log2 x + 1 := by
      simpa only [length_encNat_eq_size] using length_encNat_le_log2 (j := x) le_rfl
    have hge : a.size + (Nat.log2 x + 2) ≤ (a.size + 2) * (Nat.log2 x + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have hround : (x + 1) * (Nat.log2 x + 1) ≤ 2 * (x * (Nat.log2 x + 1) + 1) := by
    rcases eq_or_ne x 0 with hx | hx
    · rw [hx]
      decide
    · exact (Nat.mul_le_mul_right _ (show x + 1 ≤ 2 * x by omega)).trans (by
        rw [Nat.mul_assoc]
        omega)
  have hy_prod : y * y.size ≤ K * (x * (Nat.log2 x + 1) + 1) :=
    (Nat.mul_le_mul hy hsize).trans <|
      (by ring : a * (x + 1) * ((a.size + 2) * (Nat.log2 x + 1)) =
        a * (a.size + 2) * ((x + 1) * (Nat.log2 x + 1))) ▸
      (Nat.mul_le_mul_left _ hround).trans_eq
        (show a * (a.size + 2) * (2 * (x * (Nat.log2 x + 1) + 1)) =
          2 * a * (a.size + 2) * (x * (Nat.log2 x + 1) + 1) by ring)
  have hsq : (Turing.MultiTapePTM.BlockComputation.Driver.space k
      (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleAllowance k s Q)
      Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
      N (c₁ * t_n + c₂)) ^ 2 ≤ (c * K) * (x * (Nat.log2 x + 1) + 1) := by
    have h := (hc N (c₁ * t_n + c₂)).trans (Nat.mul_le_mul_left c hy_prod)
    rwa [← Nat.mul_assoc] at h
  have hsq2 : (Turing.MultiTapePTM.BlockComputation.Driver.space k
      (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleAllowance k s Q)
      Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
      N (c₁ * t_n + c₂)) ^ 2 ≤
      ((c * K + 1) * (Nat.sqrt (x * (Nat.log2 x + 1)) + 1)) ^ 2 := by
    calc _ ≤ (c * K) * (x * (Nat.log2 x + 1) + 1) := hsq
      _ ≤ (c * K + 1) ^ 2 * (Nat.sqrt (x * (Nat.log2 x + 1)) + 1) ^ 2 :=
        Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
          (Nat.succ_le_of_lt (by simpa only [sq] using Nat.lt_succ_sqrt _))
      _ = _ := by ring
  have hlin := (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq2
  rw [Nat.mul_add, Nat.mul_one] at hlin
  omega

/-- Williams's square-root-space simulation for a verifier `V` clocked by the instance length
`|enc p.1|` rather than the pair length `|encProd enc encBits p|`. -/
private theorem verifier_inSpace {α : Type} (enc : α ↪ List Bool) {t : ℕ → ℕ}
    {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpace V (encProd enc encBits) encBool fun p =>
      let x := max (encProd enc encBits p).length (t (enc p.1).length)
      Nat.sqrt (x * (Nat.log2 x + 1)) := by
  classical
  obtain ⟨c₁, c₂, _, k_m, Q, hfinite, M, hM⟩ := hV
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let clock : α × List Bool → ℕ := fun p => c₁ * t (enc p.1).length + c₂
  have hclock (p : α × List Bool) :
      (M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p)) (clock p)).Halted := by
    simpa only [Turing.MultiTapeNTM.initCfg] using ((hM p).runFrom_of_le le_rfl).1
  obtain ⟨simTime, simFactor, k', Q', hfinite', simulator, hsim⟩ :=
    Turing.MultiTapePTM.BlockComputation.Driver.computableInSpace_decision
      (Turing.MultiTapePTM.BlockComputation.InitializedEvaluator.scheduleEvaluator_correct M e)
      Turing.MultiTapePTM.BlockComputation.BalancedParameters.parameters
      (encProd enc encBits) clock hclock
  obtain ⟨C, hC⟩ := driver_space_le_sqrt_max k_m (Fintype.card Q) Q c₁ c₂
  refine ⟨simTime, simFactor * C + 1, ⟨k', Q', hfinite', simulator, fun p => ?_⟩, fun p => ?_⟩
  · have h := hsim p
    have hsource := (hM p).runFrom_of_le le_rfl
    simp only [Turing.MultiTapeNTM.initCfg] at hsource
    have hout : decide ((M.runFrom (Turing.Cfg.init M.q₀ (encProd enc encBits p))
        (clock p)).output = [true]) = V p := by
      rw [hsource.2]
      cases hVp : V p <;> simp [indicator, hVp]
    have hcompute := h.1
    dsimp only at hcompute
    rw [hout] at hcompute
    refine ⟨hcompute, h.2.1, h.2.2.mono ?_⟩
    have hsp := hC (encProd enc encBits p).length (t (enc p.1).length)
    have hmul := Nat.mul_le_mul_left simFactor hsp
    dsimp only [clock] at hmul ⊢
    rw [Nat.mul_add simFactor, ← Nat.mul_assoc] at hmul
    rw [Nat.mul_add (simFactor * C + 1), Nat.mul_one, Nat.add_mul (simFactor * C) 1, Nat.one_mul]
    omega
  · dsimp only
    simp only [encBool_apply, List.length_singleton]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- On pairs of encoded length `m = 2 * n + 1 + k * gn`, `√(max m tn · (⌊log₂ (max m tn)⌋ + 1))`
is bounded linearly by `gn + √(max n tn · (⌊log₂ (max n tn)⌋ + 1))`. -/
private theorem sqrt_max_pairLen_le (k n tn gn : ℕ) :
    Nat.sqrt (max (2 * n + 1 + k * gn) tn *
      (Nat.log2 (max (2 * n + 1 + k * gn) tn) + 1)) ≤
      (2 * k + 5) * (gn + Nat.sqrt (max n tn * (Nat.log2 (max n tn) + 1))) + 5 := by
  set m := 2 * n + 1 + k * gn
  set x := max m tn
  set u := max n tn
  by_cases htm : m ≤ tn
  · have hxu : x = u := by
      have hx : x = tn := max_eq_right htm
      have hu : u = tn := max_eq_right (by dsimp only [m] at htm; omega)
      omega
    rw [hxu]
    have := Nat.le_mul_of_pos_left (Nat.sqrt (u * (Nat.log2 u + 1))) (show 0 < 2 * k + 5 by omega)
    rw [Nat.mul_add (2 * k + 5)]
    omega
  · have hxm : x = m := max_eq_left (by omega)
    rw [hxm]
    by_cases hg : k * gn ≤ 2 * n + 1
    · have hm_le : m ≤ 4 * u + 2 := by
        have : n ≤ u := le_max_left n tn
        dsimp only [m]; omega
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · have hm2 : m ≤ 2 := by omega
        have hlogm : Nat.log2 m ≤ 2 := by
          rw [Nat.log2_eq_log_two]
          exact (Nat.log_le_self 2 m).trans hm2
        have hsq : m * (Nat.log2 m + 1) ≤ 5 * 5 :=
          (Nat.mul_le_mul hm2 (Nat.add_le_add_right hlogm 1)).trans (by decide)
        have hsqrt := Nat.sqrt_le_sqrt hsq
        rw [Nat.sqrt_eq] at hsqrt
        omega
      · have hm6 : m ≤ 6 * u := by omega
        have hlog6 : Nat.log2 m ≤ Nat.log2 u + 3 := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          have hlt : m < 2 ^ (Nat.log 2 u + 4) := by
            have hu_lt : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self one_lt_two u
            have hpow : 2 ^ (Nat.log 2 u + 4) = 8 * 2 ^ (Nat.log 2 u + 1) := by
              rw [show Nat.log 2 u + 4 = (Nat.log 2 u + 1) + 3 by omega, pow_add]; ring
            omega
          have hlog_lt := Nat.log_lt_of_lt_pow (by dsimp only [m]; omega) hlt
          omega
        have hprod : m * (Nat.log2 m + 1) ≤ 24 * (u * (Nat.log2 u + 1)) := by
          calc m * (Nat.log2 m + 1)
              ≤ (6 * u) * (Nat.log2 u + 4) := Nat.mul_le_mul hm6 (by omega)
            _ ≤ (6 * u) * (4 * (Nat.log2 u + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 24 * (u * (Nat.log2 u + 1)) := by ring
        have hsq : m * (Nat.log2 m + 1) ≤
            (5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1)) *
              (5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1)) := by
          calc m * (Nat.log2 m + 1)
              ≤ 24 * (u * (Nat.log2 u + 1)) := hprod
            _ ≤ 25 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) ^ 2 := by
              have hlt : u * (Nat.log2 u + 1) < (Nat.sqrt (u * (Nat.log2 u + 1)) + 1) ^ 2 := by
                simpa [sq] using Nat.lt_succ_sqrt (u * (Nat.log2 u + 1))
              omega
            _ = (5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1)) *
                (5 * (Nat.sqrt (u * (Nat.log2 u + 1)) + 1)) := by ring
        have hsqrt := Nat.sqrt_le_sqrt hsq
        rw [Nat.sqrt_eq] at hsqrt
        have := Nat.mul_le_mul (show 5 ≤ 2 * k + 5 by omega)
          (show Nat.sqrt (u * (Nat.log2 u + 1)) ≤ gn + Nat.sqrt (u * (Nat.log2 u + 1)) by omega)
        omega
    · have hm_le : m ≤ 2 * k * gn := by
        dsimp only [m] at hg ⊢
        rw [Nat.mul_assoc]
        omega
      have hlogm : Nat.log2 m ≤ m := by
        rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 m
      have hsq : m * (Nat.log2 m + 1) ≤ (m + 1) * (m + 1) :=
        Nat.mul_le_mul (Nat.le_succ m) (by omega)
      have hsqrt := Nat.sqrt_le_sqrt hsq
      rw [Nat.sqrt_eq] at hsqrt
      have := Nat.mul_le_mul (show 2 * k ≤ 2 * k + 5 by omega)
        (show gn ≤ gn + Nat.sqrt (u * (Nat.log2 u + 1)) by omega)
      omega

/-- Guard an instance-clocked verifier by `w.length = k * g |enc a|` in context space
`|encBits w| + collapseBudget t g |enc a|`. -/
private theorem guardedVerifier_inSpace {α : Type} (enc : α ↪ List Bool) (k : ℕ) {t g : ℕ → ℕ}
    (hg : SpaceConstructible g) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpace
      (fun p : List Bool × α =>
        if p.1.length = k * g (enc p.2).length then V (p.2, p.1) else false)
      (encProd encBits enc) encBool
      fun p => (encBits p.1).length + collapseBudget t g (enc p.2).length := by
  have hV_flip := (verifier_inSpace enc hV).comp_logSpace
    (ComputableInLogSpace.pair (.snd encBits enc) (.fst encBits enc))
  have hlog (a : α) : Nat.log2 (enc a).length ≤ collapseBudget t g (enc a).length := by
    dsimp only [collapseBudget]; omega
  have hlen_w := (ComputableInSpace.of_inO ComputableInO.lengthNat).comp_logSpace_context
    (ComputableInLogSpace.fst encBits enc) (.of_le fun _ => by simp only [encBits_apply]; omega)
    hlog
  have hg_p := (computableInSpace_of_spaceConstructible enc hg).comp_logSpace_context
    (ComputableInLogSpace.snd encBits enc) (.of_le fun _ => by dsimp only [collapseBudget]; omega)
    hlog
  refine (((ComputableInSpace.budget_natEq hlen_w
    (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const k) hg_p)).ite
    hV_flip (ComputableInSpace.constZero false)).of_enc_eq fun p => by
      by_cases h : p.1.length = k * g (enc p.2).length <;> simp [h]).weaken
    ⟨2 * k + 12, fun p => ?_⟩
  dsimp only
  have hlogp := log2_length_encProd_le encBits enc p
  by_cases h : p.1.length = k * g (enc p.2).length
  · have hpL : (encProd enc encBits (p.2, p.1)).length =
        2 * (enc p.2).length + 1 + k * g (enc p.2).length := by
      simp only [length_encProd, encBits_apply, h]
    have hsq := sqrt_max_pairLen_le k (enc p.2).length (t (enc p.2).length) (g (enc p.2).length)
    simp only [h, decide_true, ↓reduceIte, hpL]
    dsimp only [collapseBudget] at *
    have hmul_le := Nat.mul_le_mul_left (2 * k + 5)
      (show g (enc p.2).length + Nat.sqrt (max (enc p.2).length (t (enc p.2).length) *
          (Nat.log2 (max (enc p.2).length (t (enc p.2).length)) + 1)) ≤
        (encBits p.1).length + (g (enc p.2).length +
          Nat.sqrt (max (enc p.2).length (t (enc p.2).length) *
            (Nat.log2 (max (enc p.2).length (t (enc p.2).length)) + 1)) +
          Nat.log2 (enc p.2).length) + 1 by omega)
    rw [show 2 * k + 12 = (2 * k + 5) + 7 by omega, Nat.add_mul (2 * k + 5) 7]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    dsimp only [collapseBudget] at *
    rw [Nat.add_mul (2 * k) 12]
    omega

/-- Compute `2 ^ g |enc a|` in space `S a` when `g |enc a| ≤ S a`. -/
private theorem two_pow_constructible_inSpace {α : Type} (enc : α ↪ List Bool)
    {g : ℕ → ℕ} (hg : SpaceConstructible g) {S : α → ℕ}
    (hS : ∀ a, g (enc a).length ≤ S a) :
    ComputableInSpace (fun a : α => 2 ^ g (enc a).length) enc encNat S := by
  refine ComputableInSpace.budget_natPow_variable (ComputableInSpace.budget_const 2)
    ((computableInSpace_of_spaceConstructible enc hg).mono_le hS) ⟨4, fun a => ?_⟩
  have h2 : (encNat 2).length = 2 := by decide
  have := length_encNat_le_self (g (enc a).length)
  have := hS a
  dsimp only; rw [h2]; omega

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

/-- `evalAlt` evaluates `f` only on strings of length `pre.length + j * L`. -/
private theorem evalAlt_congr {pol : Bool} {j L : ℕ} {f₁ f₂ : List Bool → Bool}
    (pre : List Bool) (h : ∀ w, w.length = pre.length + j * L → f₁ w = f₂ w) :
    evalAlt pol j f₁ L pre = evalAlt pol j f₂ L pre := by
  induction j generalizing pol pre with
  | zero => exact h pre (by omega)
  | succ j ih =>
    have hstep (pol' : Bool) (i : ℕ) :=
      ih (pol := pol') (pre ++ Cslib.BitString.lowBits L i) fun w hw => h w (by
        simp only [List.length_append, Cslib.BitString.length_lowBits] at hw; linarith)
    cases pol <;> simp only [evalAlt, Bool.false_eq_true, ↓reduceIte, hstep]

/-- Context-form space simulation of `evalAlt` by induction on the alternation depth `j`. -/
private theorem evalAlt_inSpace {α : Type} (enc : α ↪ List Bool) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) {S : α → ℕ}
    (hS : ∀ a, g (enc a).length + Nat.log2 (enc a).length ≤ S a)
    {F : List Bool × α → Bool}
    (hF : ComputableInSpace F (encProd encBits enc) encBool
      fun p => (encBits p.1).length + S p.2) :
    ∀ (j : ℕ) (pol : Bool),
      ComputableInSpace
        (fun p : List Bool × α =>
          evalAlt pol j (fun w => F (w, p.2)) (g (enc p.2).length) p.1)
        (encProd encBits enc) encBool
        fun p => (encBits p.1).length + S p.2
  | 0, _ => hF
  | j + 1, pol => by
    let encCtx := encProd encBits enc
    let SCtx (p : List Bool × α) : ℕ := (encBits p.1).length + S p.2
    have hlogA (a : α) : Nat.log2 (enc a).length ≤ S a := by have := hS a; omega
    have hlogCtx (p : List Bool × α) : Nat.log2 (encCtx p).length ≤ 3 * (SCtx p + 1) := by
      have := log2_length_encProd_le encBits enc p; have := hlogA p.2
      dsimp only [encCtx, SCtx]; omega
    have hm : ComputableInSpace (fun p : List Bool × α => 2 ^ g (enc p.2).length)
        encCtx encNat SCtx :=
      (two_pow_constructible_inSpace enc hg (S := S) fun a => by
        have := hS a; omega).comp_logSpace_context (ComputableInLogSpace.snd encBits enc)
        (.of_le fun _ => Nat.le_add_left _ _) hlogA
    let SQ (q : ℕ × (List Bool × α)) : ℕ := (encNat q.1).length + SCtx q.2
    have hqi : ComputableInSpace (fun q : ℕ × (List Bool × α) => q.1)
        (encProd encNat encCtx) encNat SQ :=
      ((ComputableInLogSpace.fst encNat encCtx).inSpace_context
        (.of_le fun _ => Nat.le_add_right _ _)).weaken ⟨3, fun q => by
          have := hlogCtx q.2; dsimp only [SQ]; omega⟩
    have hqpre : ComputableInSpace (fun q : ℕ × (List Bool × α) => q.2.1)
        (encProd encNat encCtx) encBits SQ :=
      ((ComputableInSpace.budget_id (enc := encBits) (.refl _)).comp_logSpace_context
        (f := fun q : ℕ × (List Bool × α) => q.2.1) (S := fun p => 3 * (SCtx p + 1))
        ((ComputableInLogSpace.fst encBits enc).comp (ComputableInLogSpace.snd encNat encCtx))
        (.of_le fun _ => by dsimp only [SCtx]; omega) hlogCtx).weaken
        ⟨4, fun _ => by dsimp only [SQ]; omega⟩
    have hqg : ComputableInSpace (fun q : ℕ × (List Bool × α) => g (enc q.2.2).length)
        (encProd encNat encCtx) encNat SQ :=
      ((computableInSpace_of_spaceConstructible enc hg).comp_logSpace_context
        (f := fun q : ℕ × (List Bool × α) => q.2.2) (S := fun p => 3 * (SCtx p + 1))
        ((ComputableInLogSpace.snd encBits enc).comp (ComputableInLogSpace.snd encNat encCtx))
        (.of_le fun q => by have := hS q.2.2; dsimp only [SCtx]; omega) hlogCtx).weaken
        ⟨3, fun _ => by dsimp only [SQ]; omega⟩
    have hlow : ComputableInSpace
        (fun q : ℕ × (List Bool × α) => Cslib.BitString.lowBits (g (enc q.2.2).length) q.1)
        (encProd encNat encCtx) encBits SQ :=
      ComputableInSpace.budget_comp_linear ComputableInSpace.listToBits
        (ComputableInSpace.budget_comp ComputableInSpace.lowBits_inSpace
          (ComputableInSpace.budget_prod hqg hqi) ⟨3, fun q => by
            simp only [SQ, SCtx, length_encProd]
            have := length_encNat_le_self (g (enc q.2.2).length); have := hS q.2.2; omega⟩)
    have hconcat : ComputableInSpace
        (fun q : ℕ × (List Bool × α) =>
          q.2.1 ++ Cslib.BitString.lowBits (g (enc q.2.2).length) q.1)
        (encProd encNat encCtx) encBits SQ :=
      (hqpre.append hlow fun _ => rfl).weaken (.add (.refl _) (.refl _))
    have hlogQ (q : ℕ × (List Bool × α)) :
        Nat.log2 (encProd encNat encCtx q).length ≤ 6 * (SQ q + 1) := by
      have := log2_length_encProd_le encNat encCtx q; have := hlogCtx q.2
      dsimp only [SQ]; omega
    have hinner := (evalAlt_inSpace enc hg hS hF j (!pol)).comp_logSpace_context
      (f := fun r : List Bool × (ℕ × (List Bool × α)) => (r.1, r.2.2.2))
      (S := fun q => 6 * (SQ q + 1))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encBits enc).comp
          ((ComputableInLogSpace.snd encNat encCtx).comp (ComputableInLogSpace.snd _ _))))
      (.of_le fun _ => by dsimp only [SQ, SCtx]; omega) hlogQ
    have hbody : ComputableInSpace
        (fun q : ℕ × (List Bool × α) =>
          evalAlt (!pol) j (fun w => F (w, q.2.2)) (g (enc q.2.2).length)
            (q.2.1 ++ Cslib.BitString.lowBits (g (enc q.2.2).length) q.1))
        (encProd encNat encCtx) encBool SQ :=
      (ComputableInSpace.bindWith (Sh := SQ) (Sg := fun q => 6 * (SQ q + 1)) hconcat hinner).weaken
        ⟨14, fun q => by have := hlogQ q; dsimp only; omega⟩
    have hwk : ∃ C, ∀ p : List Bool × α, SCtx p + Nat.log2 (encCtx p).length ≤ C * SCtx p + C :=
      ⟨4, fun p => by have := hlogCtx p; omega⟩
    cases pol
    · exact ((ComputableInSpace.budget_finite (encC := encBool) not
        (hm.anyWith (ComputableInSpace.budget_finite not hbody))).of_enc_eq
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
  rintro A ⟨V, hV, hA⟩
  let S (a : α) : ℕ := collapseBudget t g (enc a).length
  let F (p : List Bool × α) : Bool :=
    if p.1.length = k * g (enc p.2).length then V (p.2, p.1) else false
  have heval := evalAlt_inSpace enc hg (S := S) (fun _ => by dsimp only [S, collapseBudget]; omega)
    (guardedVerifier_inSpace enc k hg hV) k true
  have hdec : ComputableInSpace
      (fun a : α => evalAlt true k (fun w => F (w, a)) (g (enc a).length) []) enc encBool S :=
    (heval.comp_logSpace (ComputableInLogSpace.pair (.const []) .id)).weaken ⟨2, fun _ => by
      dsimp only [S, collapseBudget, encBits_apply, List.length_nil]; omega⟩
  have hset : A = {a | evalAlt true k (fun w => F (w, a)) (g (enc a).length) [] = true} := by
    ext a
    change a ∈ A ↔ evalAlt true k (fun w => F (w, a)) (g (enc a).length) [] = true
    rw [hA a, evalAlt_congr [] (f₂ := fun w => V (a, w)) fun w hw => by
      simp only [List.length_nil, zero_add] at hw; simp [F, hw], evalAlt_eq_true_iff]
    simp only [List.nil_append]
  rw [hset]
  exact DSPACE_mono_of_le_mul_add (C := 2) (fun n => by
    have hlog := log2_le_sqrt_max_mul_log2_succ n n (t n) le_rfl
    dsimp only [collapseBudget] at hlog ⊢; omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t g) hdec fun _ => le_rfl)

/-- Majority-acceptance decider over `r |enc a|`-bit strings for any instance-clocked verifier `V`,
without requiring a promise gap. -/
private theorem majorityAcceptCount_inSpace {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) {V : α × List Bool → Bool}
    (hV : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace {p : α × List Bool | V p = true} (encProd enc encBits)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => s (encProd enc encBits p).length)) :
    ComputableInSpace
      (fun a : α => decide (2 ^ r (enc a).length < 2 * acceptCount V a (r (enc a).length)))
      enc encBool (fun a => collapseBudget t r (enc a).length) := by
  let S (a : α) : ℕ := collapseBudget t r (enc a).length
  let F (p : List Bool × α) : Bool :=
    if p.1.length = 1 * r (enc p.2).length then V (p.2, p.1) else false
  have hS (a : α) : r (enc a).length + Nat.log2 (enc a).length ≤ S a := by
    dsimp only [S, collapseBudget]; omega
  have hF := guardedVerifier_inSpace enc 1 hr hV
  have hm : ComputableInSpace (fun a : α => 2 ^ r (enc a).length) enc encNat S :=
    two_pow_constructible_inSpace enc hr fun a => by have := hS a; omega
  let SQ (q : ℕ × α) : ℕ := (encNat q.1).length + S q.2
  have hqi : ComputableInSpace (fun q : ℕ × α => q.1) (encProd encNat enc) encNat SQ :=
    ((ComputableInLogSpace.fst encNat enc).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun q => by
        have := hS q.2; dsimp only [SQ]; omega
  have hqr : ComputableInSpace (fun q : ℕ × α => r (enc q.2).length)
      (encProd encNat enc) encNat SQ :=
    (computableInSpace_of_spaceConstructible enc hr).comp_logSpace_context
      (ComputableInLogSpace.snd encNat enc)
      (.of_le fun q => by have := hS q.2; omega) fun a => by have := hS a; omega
  have hlow : ComputableInSpace
      (fun q : ℕ × α => Cslib.BitString.lowBits (r (enc q.2).length) q.1)
      (encProd encNat enc) encBits SQ :=
    ComputableInSpace.budget_comp_linear ComputableInSpace.listToBits
      (ComputableInSpace.budget_comp ComputableInSpace.lowBits_inSpace
        (ComputableInSpace.budget_prod hqr hqi) ⟨3, fun q => by
          simp only [SQ, length_encProd]
          have := length_encNat_le_self (r (enc q.2).length); have := hS q.2; omega⟩)
  have hlogQ (q : ℕ × α) : Nat.log2 (encProd encNat enc q).length ≤ 3 * (SQ q + 1) := by
    have := log2_length_encProd_le encNat enc q; have := hS q.2; dsimp only [SQ]; omega
  have hinner := hF.comp_logSpace_context
    (f := fun p : List Bool × (ℕ × α) => (p.1, p.2.2)) (S := fun q => 3 * (SQ q + 1))
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
      ((ComputableInLogSpace.snd encNat enc).comp (ComputableInLogSpace.snd _ _)))
    (.of_le fun _ => by dsimp only [SQ, S]; omega) hlogQ
  have hp : ComputableInSpace
      (fun q : ℕ × α => F (Cslib.BitString.lowBits (r (enc q.2).length) q.1, q.2))
      (encProd encNat enc) encBool SQ :=
    (ComputableInSpace.bindWith (Sh := SQ) (Sg := fun q => 3 * (SQ q + 1)) hlow hinner).weaken
      ⟨8, fun q => by have := hlogQ q; dsimp only; omega⟩
  have hmaj : ComputableInSpace
      (fun a : α => decide (2 ^ r (enc a).length < 2 * (List.range (2 ^ r (enc a).length)).countP
        fun i => F (Cslib.BitString.lowBits (r (enc a).length) i, a))) enc encBool S :=
    (hm.majorityWith hp).weaken ⟨2, fun a => by dsimp only; have := hS a; omega⟩
  refine hmaj.of_enc_eq fun a => ?_
  congr 1
  refine congrArg (fun m => decide (2 ^ r (enc a).length < 2 * m)) ?_
  rw [List.countP_congr (q := fun i => V (a, Cslib.BitString.lowBits (r (enc a).length) i))
    fun i _ => by simp [F], countP_range_two_pow_lowBits]

/-- **Space collapse for `BPTIMERAND(t, r)`**: two-sided bounded-error instance-clocked `O(t n)`
verifiers over `r n`-bit random strings run in space `O(r n + √(n' log₂ n'))`
(`n' = max n (t n)`). -/
theorem BPTIMERAND_subset_DSPACE {α : Type} (enc : α ↪ List Bool)
    {t r : ℕ → ℕ} (hr : SpaceConstructible r) :
    BPTIMERAND enc t r ⊆
      DSPACE enc (fun n =>
        r n + Nat.sqrt (max n (t n) * (Nat.log2 (max n (t n)) + 1))) := by
  rintro A ⟨V, hV, hA⟩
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
    have := log2_le_sqrt_max_mul_log2_succ n n (t n) le_rfl
    dsimp only [collapseBudget] at this ⊢; omega)
    (setOf_mem_DSPACE_of_computableInSpace (s := collapseBudget t r) hmaj fun _ => le_rfl)

/-! ### Prefix-locality bounds ruling out superlinear witness/randomness smuggling -/

/-- A verifier halting in `c₁ * t |x| + c₂` steps on `frame x ++ w` depends only on the first
`c₁ * t |x| + c₂` bits of `w`. -/
private theorem verifier_eq_take_of_time {t : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {c₁ c₂ : ℕ} {s : ℕ → ℕ}
    (hV : DecidableInTimeAndSpace {p : List Bool × List Bool | V p = true}
      (encProd encBits encBits) (fun p => c₁ * t (encBits p.1).length + c₂)
      (fun p => s (encProd encBits encBits p).length))
    (x w : List Bool) :
    V (x, w) = V (x, w.take (c₁ * t x.length + c₂)) := by
  obtain ⟨k_m, Q, _, M, hM⟩ := hV
  set T := c₁ * t x.length + c₂
  have h1 := (hM (x, w)).runFrom_of_le le_rfl
  have h2 := (hM (x, w.take T)).runFrom_of_le le_rfl
  have hsplit : encProd encBits encBits (x, w) =
      encProd encBits encBits (x, w.take T) ++ w.drop T := by
    simp only [encProd_apply, encBits_apply, List.append_assoc, List.take_append_drop]
  rcases le_or_gt w.length T with hle | hlt
  · rw [List.take_of_length_le hle]
  · have hlen : T ≤ (encProd encBits encBits (x, w.take T)).length := by
      simp only [length_encProd, encBits_apply, List.length_take, Nat.min_eq_left hlt.le]
      omega
    have hmatch := Turing.MultiTapeTM.matches_runFrom_append M
      (encProd encBits encBits (x, w.take T)) (w.drop T) hlen
    rw [← hsplit] at hmatch
    have h1' : (M.runFrom (M.initCfg (encProd encBits encBits (x, w))) T).output =
        [indicator {p | V p = true} (x, w)] := h1.2
    have h2' : (M.runFrom (M.initCfg (encProd encBits encBits (x, w.take T))) T).output =
        [indicator {p | V p = true} (x, w.take T)] := h2.2
    have hout : [indicator {p | V p = true} (x, w.take T)] =
        [indicator {p | V p = true} (x, w)] := by
      rw [← h2', ← h1', hmatch.output]
    have hind := List.singleton_injective hout
    cases hVw : V (x, w) <;> cases hVt : V (x, w.take T) <;>
      simp [indicator, hVw, hVt] at hind ⊢

/-- If `V (x, w)` depends only on `w.take T` for `T ≤ L`, then `acceptCount` scales by
`2 ^ (L - T)`. -/
private theorem acceptCount_eq_mul_two_pow_of_take (V : List Bool × List Bool → Bool)
    (x : List Bool) {T L : ℕ} (hTL : T ≤ L)
    (hV : ∀ w : List Bool, w.length = L → V (x, w) = V (x, w.take T)) :
    acceptCount V x L = acceptCount V x T * 2 ^ (L - T) := by
  let split : (Fin L → Bool) ≃ (Fin T → Bool) × (Fin (L - T) → Bool) :=
    { toFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨T + j.val, by omega⟩)
      invFun := fun p i => if h : i.val < T then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - T, by omega⟩
      left_inv := fun f => by
        funext i
        by_cases h : i.val < T
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        apply Prod.ext <;> funext i
        · simp [i.isLt]
        · have hnot : ¬ T + i.val < T := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have htake (f : Fin L → Bool) : (List.ofFn f).take T = List.ofFn (split f).1 := by
    refine List.ext_getElem (by simp [hTL]) fun i hi1 hi2 => ?_
    simp [split]
  have hcard :
      acceptCount V x L =
        ((Finset.univ.filter fun u : Fin T → Bool => V (x, List.ofFn u) = true) ×ˢ
          (Finset.univ : Finset (Fin (L - T) → Bool))).card := by
    unfold acceptCount
    refine Finset.card_bij (fun f _ => split f) (fun f hf => ?_)
      (fun _ _ _ _ h => split.injective h) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hf ⊢
      rw [hV (List.ofFn f) (List.length_ofFn), htake] at hf
      exact hf
    · refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
      rw [hV (List.ofFn (split.symm p)) (List.length_ofFn), htake, split.apply_symm_apply]
      exact hp
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rfl

/-- `DSPACE encBits (fun n => n)` is closed under modifying finitely many inputs (all strings below
a fixed length `N₀`). -/
private theorem mem_DSPACE_id_of_eq_of_length_ge {A B : Set (List Bool)} {N₀ : ℕ}
    (hB : B ∈ DSPACE encBits (fun n => n))
    (heq : ∀ x : List Bool, N₀ ≤ x.length → (x ∈ A ↔ x ∈ B)) :
    A ∈ DSPACE encBits (fun n => n) := by
  classical
  have hfin : {x : List Bool | x.length < N₀ ∧ x ∈ A}.Finite :=
    (Set.finite_iUnion fun m : Fin N₀ => List.finite_length_eq Bool m.val).subset
      fun x hx => Set.mem_iUnion.mpr ⟨⟨x.length, hx.1⟩, rfl⟩
  let L : List (List Bool) := hfin.toFinset.toList
  have hmemL (x : List Bool) (hx : x.length < N₀) : x ∈ L ↔ x ∈ A := by
    simp [L, hx]
  have hL_inSpace : ∀ M : List (List Bool),
      ComputableInSpace (fun x : List Bool => decide (x ∈ M)) encBits encBool
        (fun x => x.length) := by
    intro M
    induction M with
    | nil =>
      exact (ComputableInSpace.constZero false).mono_le fun _ => Nat.zero_le _
    | cons w ws ih =>
      have hw : ComputableInSpace (fun _ : List Bool => w) encBits encBits
          (fun x => x.length) :=
        ComputableInSpace.budget_const (encB := encBits) w
      have heqw : ComputableInSpace (fun x : List Bool => decide (x = w)) encBits encBool
          (fun x => x.length) :=
        ComputableInSpace.budget_decideEq (ComputableInSpace.budget_id (.refl _)) hw
      exact (ComputableInSpace.budget_boolOr heqw ih).of_enc_eq fun x => by
        simp only [List.mem_cons, Bool.decide_or]
  have hlt : ComputableInSpace (fun x : List Bool => decide (x.length < N₀)) encBits encBool
      (fun x => x.length) :=
    ComputableInSpace.budget_natLt (ComputableInSpace.of_inO ComputableInO.lengthNat)
      (ComputableInSpace.budget_const N₀)
  have hdecB : ComputableInSpace (indicator B) encBits encBool (fun x => x.length) := by
    obtain ⟨_, hO⟩ := computableInO_indicator_of_mem_DSPACE hB
    exact ComputableInSpace.of_inO hO
  have hdecA : ComputableInSpace
      (fun x : List Bool => if x.length < N₀ then decide (x ∈ L) else indicator B x)
      encBits encBool (fun x => x.length) :=
    ComputableInSpace.budget_iteProp hlt (hL_inSpace L) hdecB
  have hset : A = {x | (if x.length < N₀ then decide (x ∈ L) else indicator B x) = true} := by
    ext x
    by_cases hx : x.length < N₀
    · simp [hx, hmemL x hx]
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, heq x (by omega), indicator]
      split_ifs with h <;> simp [h]
  rw [hset]
  exact setOf_mem_DSPACE_of_computableInSpace hdecA fun _ => le_rfl

/-- **No time smuggling in `SigmaKTIMEGUESS 1` (`NTIMEGUESS`):** a linear-time verifier clocked at
instance length `n` cannot exploit superlinear guess lengths `g` (such as `g n = 2 ^ (2 ^ n)`),
so `SigmaKTIMEGUESS 1 encBits id g ⊆ DSPACE encBits (fun n => n)`. -/
theorem SigmaKTIMEGUESS_one_id_subset_DSPACE_id_of_eventually_le {g : ℕ → ℕ}
    (hg : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * n + c₂ ≤ g n) :
    SigmaKTIMEGUESS 1 encBits id g ⊆ DSPACE encBits (fun n => n) := by
  rintro A hA
  obtain ⟨V, ⟨c₁, c₂, s, hV⟩, hmem⟩ := mem_SigmaKTIMEGUESS_one_iff.mp hA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg c₁ c₂)
  let g' (n : ℕ) : ℕ := c₁ * n + c₂
  let B : Set (List Bool) := {x | ∃ w : List Bool, w.length = g' x.length ∧ V (x, w) = true}
  have hB_mem : B ∈ SigmaKTIMEGUESS 1 encBits id g' :=
    mem_SigmaKTIMEGUESS_one_iff.mpr ⟨V, ⟨c₁, c₂, s, hV⟩, fun _ => Iff.rfl⟩
  have hg'_sc : SpaceConstructible g' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hB_sp : B ∈ DSPACE encBits (fun n => n) := by
    have hsub := SigmaKTIMEGUESS_subset_DSPACE encBits 1 hg'_sc hB_mem
    refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 2) (fun n => ?_) hsub
    have hlog : Nat.log2 n ≤ n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 n
    have hsqrt : Nat.sqrt (n * (Nat.log2 n + 1)) ≤ n + 1 := by
      simpa only [Nat.sqrt_eq] using
        Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.le_succ n) (Nat.add_le_add_right hlog 1))
    simp only [id_eq, max_self, g']
    rw [Nat.add_mul, Nat.add_mul]
    omega
  refine mem_DSPACE_id_of_eq_of_length_ge (N₀ := N₀) hB_sp fun x hx => ?_
  rw [hmem x]
  have hle : g' x.length ≤ g x.length := hN₀ x.length hx
  constructor
  · rintro ⟨w, hw, hVw⟩
    refine ⟨w.take (g' x.length),
      by simp only [List.length_take, hw, encBits_apply, Nat.min_eq_left hle], ?_⟩
    simpa [g', id_eq] using (verifier_eq_take_of_time hV x w).symm.trans hVw
  · rintro ⟨w', hw', hVw'⟩
    let w := w' ++ List.replicate (g x.length - g' x.length) false
    have hw_len : w.length = g x.length := by
      simp only [w, List.length_append, List.length_replicate, hw']; omega
    have htake : w.take (g' x.length) = w' := by
      simp only [w, ← hw', List.take_left]
    refine ⟨w, hw_len, ?_⟩
    have heq : V (x, w) = V (x, w') := by
      simpa only [g', id_eq, htake] using verifier_eq_take_of_time hV x w
    exact heq.trans hVw'

/-- **No time smuggling in `BPTIMERAND`:** a linear-time verifier clocked at instance length `n`
cannot exploit superlinear randomness lengths `r` (such as `r n = 2 ^ (2 ^ n)`), so
`BPTIMERAND encBits id r ⊆ DSPACE encBits (fun n => n)`. -/
theorem BPTIMERAND_id_subset_DSPACE_id_of_eventually_le {r : ℕ → ℕ}
    (hr : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * n + c₂ ≤ r n) :
    BPTIMERAND encBits id r ⊆ DSPACE encBits (fun n => n) := by
  rintro A ⟨V, ⟨c₁, c₂, s, hV⟩, hmem⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hr c₁ c₂)
  let r' (n : ℕ) : ℕ := c₁ * n + c₂
  have hr'_sc : SpaceConstructible r' :=
    (spaceConstructible_id.const_mul c₁).add (spaceConstructible_const c₂)
  have hmaj := majorityAcceptCount_inSpace encBits hr'_sc ⟨c₁, c₂, s, hV⟩
  let B : Set (List Bool) := {x | decide (2 ^ r' x.length < 2 * acceptCount V x (r' x.length)) =
      true}
  have hB_sp : B ∈ DSPACE encBits (fun n => n) := by
    have hB_cb : B ∈ DSPACE encBits (collapseBudget id r') :=
      setOf_mem_DSPACE_of_computableInSpace hmaj fun _ => le_rfl
    refine DSPACE_mono_of_le_mul_add (C := c₁ + c₂ + 3) (fun n => ?_) hB_cb
    have hlog : Nat.log2 n ≤ n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 n
    have hsqrt : Nat.sqrt (n * (Nat.log2 n + 1)) ≤ n + 1 := by
      simpa only [Nat.sqrt_eq] using
        Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.le_succ n) (Nat.add_le_add_right hlog 1))
    simp only [collapseBudget, id_eq, max_self, r']
    rw [Nat.add_mul, Nat.add_mul]
    omega
  refine mem_DSPACE_id_of_eq_of_length_ge (N₀ := N₀) hB_sp fun x hx => ?_
  have hle : r' x.length ≤ r x.length := hN₀ x.length hx
  have hcnt : acceptCount V x (r x.length) =
      acceptCount V x (r' x.length) * 2 ^ (r x.length - r' x.length) :=
    acceptCount_eq_mul_two_pow_of_take V x hle fun w _ => by
      simpa [r', id_eq] using verifier_eq_take_of_time hV x w
  have hpow : 2 ^ r x.length = 2 ^ r' x.length * 2 ^ (r x.length - r' x.length) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hpos : 0 < 2 ^ (r x.length - r' x.length) := Nat.two_pow_pos _
  have hpos' : 0 < 2 ^ r' x.length := Nat.two_pow_pos _
  simp only [B, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · intro ha
    have h1 := (hmem x).1 ha
    simp only [encBits_apply] at h1
    rw [hpow, hcnt] at h1
    have h2 : 2 * 2 ^ r' x.length ≤ 3 * acceptCount V x (r' x.length) := by
      have : (2 * 2 ^ r' x.length) * 2 ^ (r x.length - r' x.length) ≤
          (3 * acceptCount V x (r' x.length)) * 2 ^ (r x.length - r' x.length) := by
        linarith
      exact Nat.le_of_mul_le_mul_right this hpos
    omega
  · intro hlt
    by_contra hna
    have h1 := (hmem x).2 hna
    simp only [encBits_apply] at h1
    rw [hpow, hcnt] at h1
    have h2 : 3 * acceptCount V x (r' x.length) ≤ 2 ^ r' x.length := by
      have : (3 * acceptCount V x (r' x.length)) * 2 ^ (r x.length - r' x.length) ≤
          2 ^ r' x.length * 2 ^ (r x.length - r' x.length) := by
        linarith
      exact Nat.le_of_mul_le_mul_right this hpos
    omega

/-! ### Arithmetic helpers for strict separations -/

/-- Eventual domination in `g ^ 2` implies eventual domination of `Nat.sqrt f` in `g`. -/
private theorem eventually_mul_sqrt_add_le_of_mul_add_le_sq {f g : ℕ → ℕ}
    (h : ∀ c, ∀ᶠ n in atTop, c * f n + c ≤ g n ^ 2) :
    ∀ c, ∀ᶠ n in atTop, c * Nat.sqrt (f n) + c ≤ g n := by
  intro c
  filter_upwards [h (2 * c ^ 2)] with n hn
  refine (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp ?_
  have hsqrt : Nat.sqrt (f n) ^ 2 ≤ f n := by simpa only [sq] using Nat.sqrt_le (f n)
  have ha2 : (Nat.sqrt (f n) + 1) ^ 2 ≤ 2 * Nat.sqrt (f n) ^ 2 + 2 := by
    set a := Nat.sqrt (f n)
    have : 2 * a ≤ a ^ 2 + 1 := by
      cases a with
      | zero => decide
      | succ k =>
        rw [show (k + 1) ^ 2 = k * k + 2 * k + 1 by ring]
        omega
    rw [show (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 by ring]
    omega
  calc (c * Nat.sqrt (f n) + c) ^ 2
      = c ^ 2 * (Nat.sqrt (f n) + 1) ^ 2 := by ring
    _ ≤ c ^ 2 * (2 * Nat.sqrt (f n) ^ 2 + 2) := Nat.mul_le_mul_left _ ha2
    _ = 2 * c ^ 2 * Nat.sqrt (f n) ^ 2 + 2 * c ^ 2 := by ring
    _ ≤ 2 * c ^ 2 * f n + 2 * c ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsqrt) _
    _ ≤ g n ^ 2 := hn

/-- Combine two `o(s)` terms into one `o(s)` domination bound for their sum. -/
private theorem eventually_add_two_dom {a b s : ℕ → ℕ}
    (ha : ∀ c, ∀ᶠ n in atTop, c * a n + c ≤ s n)
    (hb : ∀ c, ∀ᶠ n in atTop, c * b n + c ≤ s n) :
    ∀ c, ∀ᶠ n in atTop, c * (a n + b n) + c ≤ s n := by
  intro c
  filter_upwards [ha (2 * c), hb (2 * c)] with n hna hnb
  rw [Nat.mul_add]
  rw [Nat.two_mul, Nat.add_mul] at hna hnb
  omega

/-- Shift a space-constructible bound with eventual `⌊log₂ n⌋ ≤ s n` so the logarithmic lower
bound holds pointwise without changing `DSPACE`. -/
private theorem spaceHierarchy_of_eventually_log2_le {f s : ℕ → ℕ}
    (hs : SpaceConstructible s) (hlog : ∀ᶠ n in atTop, Nat.log2 n ≤ s n)
    (hdom : ∀ c, ∀ᶠ n in atTop, c * f n + c ≤ s n) :
    DSPACE encBits f ⊂ DSPACE encBits s := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlog
  have hs' : SpaceConstructible fun n => s n + Nat.log2 N :=
    hs.add (spaceConstructible_const (Nat.log2 N))
  have hlog' (n : ℕ) : Nat.log2 n ≤ s n + Nat.log2 N := by
    rcases le_or_gt N n with hn | hn
    · exact (hN n hn).trans (Nat.le_add_right _ _)
    · simp only [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right hn.le).trans (Nat.le_add_left _ _)
  have hEq : DSPACE encBits (fun n => s n + Nat.log2 N) = DSPACE encBits s :=
    Set.Subset.antisymm
      (DSPACE_mono_of_le_mul_add (C := 1 + Nat.log2 N) fun n => by
        rw [Nat.add_mul, one_mul]; omega)
      (DSPACE_mono fun _ => Nat.le_add_right _ _)
  exact lt_of_lt_of_eq
    (DSPACE_ssubset_DSPACE hs' hlog' fun c =>
      (hdom c).mono fun _ h => h.trans (Nat.le_add_right _ _))
    hEq

/-- Any `v ≤ 16 * n ^ 2` (with `1 ≤ n`) satisfies `Nat.log2 v + 1 ≤ 2 * (Nat.log 2 n + 3)`. -/
private theorem log2_succ_le_of_le_sixteen_sq {v n : ℕ} (hn : 1 ≤ n) (hv : v ≤ 16 * n ^ 2) :
    Nat.log2 v + 1 ≤ 2 * (Nat.log 2 n + 3) := by
  rw [Nat.log2_eq_log_two]
  have hlt : 16 * n ^ 2 < 2 ^ (2 * Nat.log 2 n + 6) := by
    calc 16 * n ^ 2
        < 16 * (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) (by decide)) (by decide)
      _ = 2 ^ (2 * Nat.log 2 n + 6) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
          exact congrArg (2 ^ ·) (by ring)
  have hlog_le := Nat.log_mono_right (b := 2) hv
  have hlog_lt := Nat.log_lt_of_lt_pow
    (Nat.mul_ne_zero (by decide) (pow_ne_zero 2 (by omega))) hlt
  omega

/-- For `m n ≤ 4 * n` eventually and `ε > 0`, `t m = ⌊m ^ (2 - ε)⌋₊` satisfies
`max (m n) (t (m n)) * (Nat.log2 (max (m n) (t (m n))) + 1) = o(n ^ 2)`. -/
private theorem eventually_rpow_sub_of_le_four_mul {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m n ≤ 4 * n) {ε : ℝ} (hε : 0 < ε) :
    ∀ c, ∀ᶠ n in atTop,
      c * (max (m n) ⌊(m n : ℝ) ^ (2 - ε)⌋₊ *
        (Nat.log2 (max (m n) ⌊(m n : ℝ) ^ (2 - ε)⌋₊) + 1)) + c ≤ n ^ 2 := by
  intro c
  set α : ℝ := max 1 (2 - ε)
  have hα : 1 ≤ α ∧ α < 2 := ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
  let K : ℝ := (64 * c + 32 : ℕ)
  have hlog_rpow := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 3 1
    (show (0 : ℝ) < K by positivity) (sub_pos.mpr hα.2)
  filter_upwards [eventually_ge_atTop (c + 2), hm, hlog_rpow] with n hnc hmn hKbd
  have hKbd' : K * ((Nat.log 2 n : ℝ) + 3) ≤ (n : ℝ) ^ (2 - α) := by
    simpa only [add_zero, pow_one, Nat.cast_ofNat] using hKbd
  have hnR0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set v := max (m n) ⌊(m n : ℝ) ^ (2 - ε)⌋₊ with hv
  have hv_le_rpow : (v : ℝ) ≤ 16 * (n : ℝ) ^ α := by
    have hm_le : (m n : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hmn
    have h4pow : (4 * (n : ℝ)) ^ α ≤ 16 * (n : ℝ) ^ α := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.2.le).trans_eq (by norm_num))
        (Real.rpow_nonneg (by positivity) _)
    have hm_rpow := (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by linarith)).trans h4pow
    rw [hv, Nat.cast_max]
    refine max_le ((hm_le.trans_eq (Real.rpow_one _).symm).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) hα.1).trans h4pow))
      ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_)
    rcases Nat.eq_zero_or_pos (m n) with hm0 | hmpos
    · rw [hm0, Nat.cast_zero]
      have h0 : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
        by_cases h2e : 2 - ε = 0
        · rw [h2e, Real.rpow_zero]
        · rw [Real.zero_rpow h2e]; norm_num
      linarith [Real.one_le_rpow hnR1 (by linarith : (0 : ℝ) ≤ α)]
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmpos)
        (le_max_right 1 (2 - ε))).trans hm_rpow
  have hv_le_sq : v ≤ 16 * n ^ 2 := by
    suffices (v : ℝ) ≤ ((16 * n ^ 2 : ℕ) : ℝ) from mod_cast this
    push_cast
    exact hv_le_rpow.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR1 hα.2.le) (by norm_num)).trans_eq
        (by rw [Real.rpow_two]))
  have hlogR : ((Nat.log2 v : ℝ) + 1) ≤ 2 * ((Nat.log 2 n : ℝ) + 3) := by
    exact_mod_cast log2_succ_le_of_le_sixteen_sq (by omega) hv_le_sq
  have hK_le : (64 : ℝ) * (c : ℝ) ≤ K := by dsimp only [K]; push_cast; linarith
  have hnat_bd : 2 * c * (v * (Nat.log2 v + 1)) ≤ n ^ 2 := by
    suffices ((2 * c * (v * (Nat.log2 v + 1)) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) from mod_cast this
    push_cast
    calc (2 : ℝ) * c * ((v : ℝ) * ((Nat.log2 v : ℝ) + 1))
        ≤ 2 * c * ((16 * (n : ℝ) ^ α) * (2 * ((Nat.log 2 n : ℝ) + 3))) := by gcongr
      _ = (n : ℝ) ^ α * ((64 * (c : ℝ)) * ((Nat.log 2 n : ℝ) + 3)) := by ring
      _ ≤ (n : ℝ) ^ α * (K * ((Nat.log 2 n : ℝ) + 3)) := by gcongr
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (2 - α) := by gcongr
      _ = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hnR0, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
  have hc_le : c ≤ n ^ 2 := (by omega : c ≤ n).trans (Nat.le_self_pow (by decide) n)
  rcases Nat.eq_zero_or_pos (v * (Nat.log2 v + 1)) with hv0 | hvpos
  · rw [hv0, mul_zero, zero_add]; exact hc_le
  · have := Nat.le_mul_of_pos_right c hvpos
    rw [Nat.two_mul, Nat.add_mul] at hnat_bd
    omega

/-- For `m n` eventually in `[n, 4 * n]`, `t m = m ^ 2 / (Nat.log2 m + 1) ^ 2` satisfies
`max (m n) (t (m n)) * (Nat.log2 (max (m n) (t (m n))) + 1) = o(n ^ 2)`. -/
private theorem eventually_sq_div_log2_sq_of_between {m : ℕ → ℕ}
    (hlo : ∀ᶠ n in atTop, n ≤ m n) (hhi : ∀ᶠ n in atTop, m n ≤ 4 * n) :
    ∀ c, ∀ᶠ n in atTop,
      c * (max (m n) (m n ^ 2 / (Nat.log2 (m n) + 1) ^ 2) *
        (Nat.log2 (max (m n) (m n ^ 2 / (Nat.log2 (m n) + 1) ^ 2)) + 1)) + c ≤ n ^ 2 := by
  have hlog2 (k : ℕ) : ∀ᶠ n in atTop, k ≤ Nat.log2 n :=
    (Nat.eventually_le_log k one_lt_two).mono fun _ => by simp only [Nat.log2_eq_log_two, imp_self]
  have hsq_vs_log : ∀ᶠ n in atTop, (Nat.log2 n + 1) ^ 2 ≤ n := by
    filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 2
      one_pos one_pos] with n h'
    simp only [add_zero, one_mul, Real.rpow_one] at h'
    rw [Nat.log2_eq_log_two]
    exact_mod_cast h'
  intro c
  filter_upwards [eventually_ge_atTop 1, hlo, hhi, hlog2 (64 * c + 4), hsq_vs_log]
    with n hn1 hlo_n hhi_n hL hL2
  set L := Nat.log2 n + 1
  set Lm := Nat.log2 (m n) + 1
  set v := max (m n) (m n ^ 2 / Lm ^ 2)
  have hL_le_Lm : L ≤ Lm := by
    simp only [L, Lm, Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right hlo_n) 1
  have htm_le : m n ^ 2 / Lm ^ 2 ≤ 16 * n ^ 2 / L ^ 2 :=
    (Nat.div_le_div_right ((Nat.pow_le_pow_left hhi_n 2).trans_eq (by ring))).trans
      (Nat.div_le_div_left (Nat.pow_le_pow_left hL_le_Lm 2) (pow_pos (Nat.succ_pos _) 2))
  have hm_le_div : m n ≤ 16 * n ^ 2 / L ^ 2 :=
    (Nat.le_div_iff_mul_le (pow_pos (Nat.succ_pos _) 2)).mpr <|
      (Nat.mul_le_mul hhi_n hL2).trans (by rw [show 4 * n * n = 4 * n ^ 2 by ring]; omega)
  have hv_le : v ≤ 16 * n ^ 2 / L ^ 2 := max_le hm_le_div htm_le
  have hlogv : Nat.log2 v + 1 ≤ 3 * L := by
    have := log2_succ_le_of_le_sixteen_sq hn1 (hv_le.trans (Nat.div_le_self _ _))
    have : L = Nat.log 2 n + 1 := by dsimp only [L]; rw [Nat.log2_eq_log_two]
    omega
  set Q := 16 * n ^ 2 / L
  have hv_log : v * (Nat.log2 v + 1) ≤ 3 * Q := by
    calc v * (Nat.log2 v + 1) ≤ v * (3 * L) := Nat.mul_le_mul_left v hlogv
      _ = 3 * (v * L) := by ring
      _ ≤ 3 * ((16 * n ^ 2 / L ^ 2) * L) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right L hv_le)
      _ ≤ 3 * Q := Nat.mul_le_mul_left 3
          (by rw [sq L, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ L)
  have h1Q : 1 ≤ Q := Nat.div_pos
    (((Nat.le_self_pow (by decide : 2 ≠ 0) L).trans hL2).trans
      ((Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_left _ (by decide))))
    (Nat.succ_pos _)
  have hfinal : 16 * (c * (v * (Nat.log2 v + 1)) + c) ≤ 16 * n ^ 2 := by
    calc 16 * (c * (v * (Nat.log2 v + 1)) + c)
        ≤ 16 * (c * (3 * Q) + c * Q) :=
          Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.mul_le_mul_left c hv_log)
            (by simpa only [mul_one] using Nat.mul_le_mul_left c h1Q))
      _ = (64 * c) * Q := by ring
      _ ≤ L * Q := Nat.mul_le_mul_right Q (by omega)
      _ ≤ 16 * n ^ 2 := Nat.mul_div_le (16 * n ^ 2) L
  omega

/-! ### General and linear-space strict separations -/

/-- **General strict separation for `ΣₖTIMEGUESS(t, g)`**: holds whenever `g, s` are
space-constructible, `g = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem SigmaKTIMEGUESS_ssubset_DSPACE {k : ℕ} {t g s : ℕ → ℕ}
    (hg : SpaceConstructible g) (hs : SpaceConstructible s)
    (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    SigmaKTIMEGUESS k encBits t g ⊂ DSPACE encBits s :=
  (SigmaKTIMEGUESS_subset_DSPACE encBits k hg).trans_ssubset
    (spaceHierarchy_of_eventually_log2_le hs
      ((eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom 1).mono fun n _ => by
        have := log2_le_sqrt_max_mul_log2_succ n n (t n) le_rfl
        omega)
      (eventually_add_two_dom hg_dom (eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom)))

/-- **General strict separation for `BPTIMERAND(t, r)`**: holds whenever `r, s` are
space-constructible, `r = o(s)`, and `max n (t n) · (⌊log₂ (max n (t n))⌋ + 1) = o(s ^ 2)`. -/
theorem BPTIMERAND_ssubset_DSPACE {t r s : ℕ → ℕ}
    (hr : SpaceConstructible r) (hs : SpaceConstructible s)
    (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ s n)
    (ht_dom : ∀ c, ∀ᶠ n in atTop,
      c * (max n (t n) * (Nat.log2 (max n (t n)) + 1)) + c ≤ s n ^ 2) :
    BPTIMERAND encBits t r ⊂ DSPACE encBits s :=
  (BPTIMERAND_subset_DSPACE encBits hr).trans_ssubset
    (spaceHierarchy_of_eventually_log2_le hs
      ((eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom 1).mono fun n _ => by
        have := log2_le_sqrt_max_mul_log2_succ n n (t n) le_rfl
        omega)
      (eventually_add_two_dom hr_dom (eventually_mul_sqrt_add_le_of_mul_add_le_sq ht_dom)))

/-- **Linear-space separation for `ΣₖTIMEGUESS(⌊n ^ (2 - ε)⌋₊, g)`** (`ε > 0`,
space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    SigmaKTIMEGUESS k encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) g ⊂ DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_rpow_sub_of_le_four_mul (Eventually.of_forall fun _ => by omega) hε)

/-- **Linear-space separation for `BPTIMERAND(⌊n ^ (2 - ε)⌋₊, r)`** (`ε > 0`,
space-constructible `r = o(n)`). -/
theorem BPTIMERAND_rpow_sub_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    BPTIMERAND encBits (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) r ⊂ DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_rpow_sub_of_le_four_mul (Eventually.of_forall fun _ => by omega) hε)

/-- **Linear-space separation for `ΣₖTIMEGUESS(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, g)`**
(space-constructible `g = o(n)`). -/
theorem SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id (k : ℕ) {g : ℕ → ℕ}
    (hg : SpaceConstructible g) (hg_dom : ∀ c, ∀ᶠ n in atTop, c * g n + c ≤ n) :
    SigmaKTIMEGUESS k encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) g ⊂
      DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_ssubset_DSPACE hg spaceConstructible_id hg_dom
    (eventually_sq_div_log2_sq_of_between (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => by omega))

/-- **Linear-space separation for `BPTIMERAND(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, r)`**
(space-constructible `r = o(n)`). -/
theorem BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id {r : ℕ → ℕ}
    (hr : SpaceConstructible r) (hr_dom : ∀ c, ∀ᶠ n in atTop, c * r n + c ≤ n) :
    BPTIMERAND encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) r ⊂
      DSPACE encBits (fun n => n) :=
  BPTIMERAND_ssubset_DSPACE hr spaceConstructible_id hr_dom
    (eventually_sq_div_log2_sq_of_between (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => by omega))

end Cslib.Complexity
