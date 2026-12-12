/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ExactlyNMulti.MultiCorner
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.NOF.ExactlyNUpperBound
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.NatLog

/-!
# `k`-player Exactly-N: CFL converse, Behrend upper bound, and `k ≥ 3` vs. `k = 2` separation

Proves the `k`-player Chandra–Furst–Lipton coloring converse (for both cube and simplex
`IsMultiCornerFree` colorings), derives the `k`-independent `O(√(log N))` Behrend upper bound for
all `k ≥ 3` [Behrend1946], [ChandraFurstLipton1983] directly from the cube-coloring converse on
`d = 2` active players, and proves the tight `k = 2` complexity bracket and strict `k ≥ 3` vs.
`k = 2` separation.

## Main results

* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_cube_coloring`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_simplex_coloring`: `k`-player CFL
  converse from multidimensional corner-free colorings.
* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_behrend`: `k`-independent
  `O(√(log N))` Behrend upper bound for all `k ≥ 3`.
* `Cslib.Communication.NOF.ExactlyN.clog_le_ecomplexityFun_multi_two`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_two_le`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_lt_two`: `k = 2` complexity up to one bit
  and strict `k ≥ 3` vs. `k = 2` separation.

## References

* [F. A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical
  Progression*][Behrend1946]
* [A. K. Chandra, M. L. Furst, and R. J. Lipton, *Multi-Party Protocols*][ChandraFurstLipton1983]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
-/

open Finset

public section

namespace Cslib.Communication.NOF.ExactlyN

/-! ### `k`-player Chandra–Furst–Lipton converse (uniformly over `d + 1 ≤ k` players) -/

/-- Embedding of the `d` active axis players `{0, …, d - 1}` into `Fin k` for `d + 1 ≤ k`. -/
private def activePlayer {d k : ℕ} (hdk : d + 1 ≤ k) (j : Fin d) : Fin k :=
  ⟨j.val, by omega⟩

private theorem activePlayer_injective {d k : ℕ} (hdk : d + 1 ≤ k) :
    Function.Injective (activePlayer hdk) :=
  fun _ _ h => Fin.ext (by simpa [activePlayer] using congrArg Fin.val h)

/-- The leader player `d` who broadcasts the color of the `d` active foreheads. -/
private def leaderPlayer {d k : ℕ} (hdk : d + 1 ≤ k) : Fin k :=
  ⟨d, by omega⟩

private theorem activePlayer_ne_leaderPlayer {d k : ℕ} (hdk : d + 1 ≤ k) (j : Fin d) :
    activePlayer hdk j ≠ leaderPlayer hdk :=
  fun h => by have := congrArg Fin.val h; dsimp [activePlayer, leaderPlayer] at this; omega

/-- Sum of all `k` players' inputs other than `activePlayer hdk j₀`, computable from that player's
view. -/
private def otherSum {d k N : ℕ} (hdk : d + 1 ≤ k) (j₀ : Fin d)
    (v : View (fun _ : Fin k => Fin (N + 1)) (activePlayer hdk j₀)) : ℕ :=
  ∑ i : Fin k, if h : i = activePlayer hdk j₀ then 0 else (v ⟨i, h⟩ : ℕ)

private theorem otherSum_add_self {d k N : ℕ} (hdk : d + 1 ≤ k) (x : Fin k → Fin (N + 1))
    (j₀ : Fin d) :
    otherSum hdk j₀ (view (activePlayer hdk j₀) x) + (x (activePlayer hdk j₀) : ℕ) =
      ∑ i : Fin k, (x i : ℕ) := by
  classical
  have h1 := Finset.add_sum_erase univ (fun i : Fin k => (x i : ℕ)) (mem_univ (activePlayer hdk j₀))
  have h2 : otherSum hdk j₀ (view (activePlayer hdk j₀) x) =
      ∑ i ∈ univ.erase (activePlayer hdk j₀), (x i : ℕ) := by
    dsimp only [otherSum]
    rw [← Finset.sum_erase_add _ _ (mem_univ (activePlayer hdk j₀))]
    simp only [↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ activePlayer hdk j₀ := Finset.ne_of_mem_erase hi
    simp [hne]
  rw [h2]
  omega

/-- Reconstruct `Function.update (fun j => (x (activePlayer hdk j) : ℕ)) j₀ val` from player
`activePlayer hdk j₀`'s view. -/
private def updateFromView {d k N : ℕ} (hdk : d + 1 ≤ k) (j₀ : Fin d)
    (v : View (fun _ : Fin k => Fin (N + 1)) (activePlayer hdk j₀)) (val : ℕ) : Fin d → ℕ :=
  fun j => if h : j = j₀ then val
    else (v ⟨activePlayer hdk j, fun hc => h (activePlayer_injective hdk hc)⟩ : ℕ)

private theorem updateFromView_eq {d k N : ℕ} (hdk : d + 1 ≤ k) (x : Fin k → Fin (N + 1))
    (j₀ : Fin d) (val : ℕ) :
    updateFromView hdk j₀ (view (activePlayer hdk j₀) x) val =
      Function.update (fun j : Fin d => (x (activePlayer hdk j) : ℕ)) j₀ val := by
  funext j
  by_cases h : j = j₀
  · subst h
    simp [updateFromView]
  · simp [updateFromView, h]

private def validColoringCheck {d k N C m : ℕ} (hdk : d + 1 ≤ k) (χ : (Fin d → ℕ) → Fin C)
    (bits : BitString m) (j : Fin d)
    (v : View (fun _ : Fin k => Fin (N + 1)) (activePlayer hdk j)) : Bool :=
  let s := otherSum hdk j v
  decide (s ≤ N ∧ (χ (updateFromView hdk j v (N - s))).val = (Cslib.BitString.equivFin m bits).val)

private def validColoringProtocol {d k N C m : ℕ} (hdk : d + 1 ≤ k) (χ : (Fin d → ℕ) → Fin C)
    (encode : View (fun _ : Fin k => Fin (N + 1)) (leaderPlayer hdk) → BitString m)
    (valid : BitString m → Bool) :
    Protocol (fun _ : Fin k => Fin (N + 1)) Bool :=
  ViewProtocol.sendBits (leaderPlayer hdk) m encode fun bits =>
    if valid bits then
      ViewProtocol.sendEach d (activePlayer hdk) (validColoringCheck hdk χ bits) fun resp =>
        ViewProtocol.output (decide (∀ j : Fin d, resp j = true))
    else
      ViewProtocol.output false

private theorem depth_validColoringProtocol_le {d k N C m : ℕ} (hdk : d + 1 ≤ k)
    (χ : (Fin d → ℕ) → Fin C)
    (encode : View (fun _ : Fin k => Fin (N + 1)) (leaderPlayer hdk) → BitString m)
    (valid : BitString m → Bool) :
    (validColoringProtocol hdk χ encode valid).depth ≤ m + d := by
  refine ViewProtocol.depth_sendBits_le fun _ => ?_
  split_ifs
  · exact (ViewProtocol.depth_sendEach_le (d := 0) fun _ => by simp).trans (by omega)
  · simp

/-- Shared `k`-player CFL converse core (`1 ≤ d`, `d + 1 ≤ k`): given a domain predicate
`P ⊆ (Fin d → ℕ)` containing all yes-input active prefixes and closed under the axis partner shifts,
a `C`-coloring `χ` whose color classes within `P` are `IsMultiCornerFree`, and an `m`-bit encoder of
`χ a` together with a validity bit deciding `P`, `exactlyNMulti k N` has depth at most `m + d`
(independently of `k`). -/
private theorem ecomplexityFun_multi_le_of_valid_coloring {d k N C m : ℕ} (hd : 1 ≤ d)
    (hdk : d + 1 ≤ k) (χ : (Fin d → ℕ) → Fin C) (P : (Fin d → ℕ) → Prop)
    (hP_yes : ∀ x : Fin k → Fin (N + 1),
      ∑ i : Fin k, (x i : ℕ) = N → P fun j : Fin d => (x (activePlayer hdk j) : ℕ))
    (hP_shift : ∀ (x : Fin k → Fin (N + 1)) (j : Fin d),
      P (fun i : Fin d => (x (activePlayer hdk i) : ℕ)) →
      otherSum hdk j (view (activePlayer hdk j) x) ≤ N →
      P (Function.update (fun i : Fin d => (x (activePlayer hdk i) : ℕ)) j
        (N - otherSum hdk j (view (activePlayer hdk j) x))))
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | P a ∧ χ a = c})
    (encode : View (fun _ : Fin k => Fin (N + 1)) (leaderPlayer hdk) → BitString m)
    (valid : BitString m → Bool)
    (hvalid : ∀ x, valid (encode (view (leaderPlayer hdk) x)) = true ↔
      P fun j : Fin d => (x (activePlayer hdk j) : ℕ))
    (hcode : ∀ x, P (fun j : Fin d => (x (activePlayer hdk j) : ℕ)) →
      (Cslib.BitString.equivFin m (encode (view (leaderPlayer hdk) x))).val =
        (χ fun j : Fin d => (x (activePlayer hdk j) : ℕ)).val) :
    Protocol.ecomplexityFun (exactlyNMulti k N) ≤ ((m + d : ℕ) : ℕ∞) := by
  let proto := validColoringProtocol hdk χ encode valid
  have hrun : proto.run = exactlyNMulti k N := by
    funext x
    let a : Fin d → ℕ := fun j => (x (activePlayer hdk j) : ℕ)
    by_cases hP : P a
    · have hv : valid (encode (view (leaderPlayer hdk) x)) = true := (hvalid x).mpr hP
      have hbits : (Cslib.BitString.equivFin m (encode (view (leaderPlayer hdk) x))).val =
          (χ a).val := hcode x hP
      have hrun_eq : proto.run x =
          decide (∀ j : Fin d,
            validColoringCheck hdk χ (encode (view (leaderPlayer hdk) x)) j
              (view (activePlayer hdk j) x) = true) := by
        simp [proto, validColoringProtocol, hv]
      rw [hrun_eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, exactlyNMulti_eq_true_iff]
      simp only [validColoringCheck, hbits, updateFromView_eq, decide_eq_true_eq, ← Fin.ext_iff]
      constructor
      · intro hall
        let b : Fin d → ℕ := fun j => N - otherSum hdk j (view (activePlayer hdk j) x)
        have hcorner : IsMultiCorner {v : Fin d → ℕ | P v ∧ χ v = χ a} a b := by
          refine ⟨⟨hP, rfl⟩, fun j => ⟨hP_shift x j hP (hall j).1, (hall j).2⟩, fun j₁ j₂ => ?_⟩
          have h1 := otherSum_add_self hdk x j₁
          have h2 := otherSum_add_self hdk x j₂
          have hs1 := (hall j₁).1
          have hs2 := (hall j₂).1
          dsimp only [a, b]
          omega
        have hab : a = b := hχ (χ a) hcorner
        let j₀ : Fin d := ⟨0, hd⟩
        have h0 := congrFun hab j₀
        have hs0 := (hall j₀).1
        have hsum0 := otherSum_add_self hdk x j₀
        dsimp only [a, b] at h0
        omega
      · intro hsum j
        have hsumj := otherSum_add_self hdk x j
        have hsub : N - otherSum hdk j (view (activePlayer hdk j) x) = a j := by
          dsimp only [a]
          omega
        refine ⟨by omega, ?_⟩
        rw [hsub]
        exact congrArg χ (Function.update_eq_self j a)
    · have hv : valid (encode (view (leaderPlayer hdk) x)) = false :=
        Bool.eq_false_iff.mpr (mt (hvalid x).mp hP)
      have hproto : proto.run x = false := by simp [proto, validColoringProtocol, hv]
      have hfalse : exactlyNMulti k N x = false :=
        Bool.eq_false_iff.mpr fun ht => hP (hP_yes x (exactlyNMulti_eq_true_iff.mp ht))
      rw [hproto, hfalse]
  exact (ViewProtocol.ecomplexityFun_le_depth hrun).trans
    (Nat.cast_le.mpr (depth_validColoringProtocol_le hdk χ encode valid))

/-- `k`-player cube-coloring converse using `d + 1` active players (`1 ≤ d`, `d + 1 ≤ k`), with
depth `≤ ⌈log₂ C⌉ + d` independent of `k`. -/
private theorem ecomplexityFun_multi_le_of_cube_coloring_of_le {d k N C : ℕ} (hd : 1 ≤ d)
    (hdk : d + 1 ≤ k) (χ : (Fin d → ℕ) → Fin C)
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | (∀ j, a j ≤ N) ∧ χ a = c}) :
    Protocol.ecomplexityFun (exactlyNMulti k N) ≤ ((Nat.clog 2 C + d : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 C
  have hCm : C ≤ 2 ^ m := Nat.le_pow_clog (by omega) C
  refine ecomplexityFun_multi_le_of_valid_coloring hd hdk χ (fun a => ∀ j, a j ≤ N)
    (fun x _ j => Nat.le_of_lt_succ (x (activePlayer hdk j)).isLt)
    (fun x j hP _ i => by
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi, hP i])
    hχ
    (fun v =>
      let a : Fin d → ℕ := fun j => (v ⟨activePlayer hdk j, activePlayer_ne_leaderPlayer hdk j⟩ : ℕ)
      (Cslib.BitString.equivFin m).symm ⟨(χ a).val, lt_of_lt_of_le (χ a).isLt hCm⟩)
    (fun _ => true)
    (fun x => by simp [fun j : Fin d => Nat.le_of_lt_succ (x (activePlayer hdk j)).isLt])
    (fun x _ => by simp)

/-- **`k`-player Chandra–Furst–Lipton converse (cube coloring)** [ChandraFurstLipton1983]: for
every `d ≥ 1` (`k = d + 1` players), any `C`-coloring of `{0, …, N}^d` into `IsMultiCornerFree`
sets gives a deterministic `(d + 1)`-player NOF protocol for `exactlyNMulti (d + 1) N` of depth
at most `⌈log₂ C⌉ + d`. -/
theorem ecomplexityFun_multi_le_of_cube_coloring {d N C : ℕ} (hd : 1 ≤ d)
    (χ : (Fin d → ℕ) → Fin C)
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | (∀ j, a j ≤ N) ∧ χ a = c}) :
    Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) ≤ ((Nat.clog 2 C + d : ℕ) : ℕ∞) :=
  ecomplexityFun_multi_le_of_cube_coloring_of_le hd le_rfl χ hχ

/-- **`k`-player Chandra–Furst–Lipton converse (simplex coloring)** [ChandraFurstLipton1983]: for
every `d ≥ 1`, any `C`-coloring of the simplex `{∑ j, a j ≤ N}` into `IsMultiCornerFree` sets
gives a deterministic `(d + 1)`-player NOF protocol for `exactlyNMulti (d + 1) N` of depth at
most `⌈log₂ (C + 1)⌉ + d`. -/
theorem ecomplexityFun_multi_le_of_simplex_coloring {d N C : ℕ} (hd : 1 ≤ d)
    (χ : (Fin d → ℕ) → Fin C)
    (hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin d → ℕ | ∑ j, a j ≤ N ∧ χ a = c}) :
    Protocol.ecomplexityFun (exactlyNMulti (d + 1) N) ≤ ((Nat.clog 2 (C + 1) + d : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 (C + 1)
  have hCm : C + 1 ≤ 2 ^ m := Nat.le_pow_clog (by omega) (C + 1)
  have hact (x : Fin (d + 1) → Fin (N + 1)) :
      (fun j : Fin d => (x (activePlayer le_rfl j) : ℕ)) =
        fun j : Fin d => (x j.castSucc : ℕ) := rfl
  refine ecomplexityFun_multi_le_of_valid_coloring hd le_rfl χ (fun a => ∑ j, a j ≤ N)
    (fun x hsum => by
      rw [Fin.sum_univ_castSucc] at hsum
      dsimp only
      rw [hact]
      omega)
    (fun x j _ hsj => by
      have hsum_u := Finset.sum_apply_update_add_of_mem (mem_univ j) (fun _ x => x)
        (fun i : Fin d => (x (activePlayer le_rfl i) : ℕ))
        (N - otherSum le_rfl j (view (activePlayer le_rfl j) x))
      have hsum_j := otherSum_add_self le_rfl x j
      have htot_eq : ∑ i : Fin (d + 1), (x i : ℕ) =
          (∑ i : Fin d, (x (activePlayer le_rfl i) : ℕ)) + (x (Fin.last d) : ℕ) :=
        Fin.sum_univ_castSucc _
      omega)
    hχ
    (fun v =>
      let a : Fin d → ℕ :=
        fun j => (v ⟨activePlayer le_rfl j, activePlayer_ne_leaderPlayer le_rfl j⟩ : ℕ)
      if ∑ j, a j ≤ N then
        (Cslib.BitString.equivFin m).symm ⟨(χ a).val, lt_of_lt_of_le (by omega) hCm⟩
      else
        (Cslib.BitString.equivFin m).symm ⟨C, lt_of_lt_of_le (Nat.lt_succ_self C) hCm⟩)
    (fun bits => decide ((Cslib.BitString.equivFin m bits).val < C))
    (fun x => by
      by_cases ha : ∑ j : Fin d, (x (activePlayer le_rfl j) : ℕ) ≤ N
      · simp [ha, (χ _).isLt]
      · simp [ha])
    (fun x ha => by simp [ha])

/-! ### `k`-player Behrend `O(√(log N))` upper bound and `k ≥ 3` vs. `k = 2` separation -/

/-- **`k`-player Behrend `O(√(log N))` NOF upper bound** [Behrend1946],
[ChandraFurstLipton1983]: for every `k ≥ 3` and every `N : ℕ`, three active players jointly
observe the sum of the remaining `k - 3` foreheads and run the 3-player Behrend corner-free
coloring protocol (`exists_behrend_cornerFree_coloring`) on the residual target, giving
`Protocol.ecomplexityFun (exactlyNMulti k N) ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10`
independently of `k` (without attempting `k`-dependent improvements). -/
theorem ecomplexityFun_multi_le_behrend {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    Protocol.ecomplexityFun (exactlyNMulti k N) ≤
      ((4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10 : ℕ) : ℕ∞) := by
  obtain ⟨C, col, hC, hcol⟩ := exists_behrend_cornerFree_coloring (N + 1)
  have hlog : Nat.clog 2 C ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 8 := Nat.clog_le_of_le_pow hC
  let χ : (Fin 2 → ℕ) → Fin C := fun a => col (a 0, a 1)
  have hχ : ∀ c : Fin C, IsMultiCornerFree {a : Fin 2 → ℕ | (∀ j, a j ≤ N) ∧ χ a = c} := by
    intro c
    have hset : {a : Fin 2 → ℕ | (∀ j, a j ≤ N) ∧ χ a = c} =
        {a : Fin 2 → ℕ | (a 0, a 1) ∈ {ab : ℕ × ℕ | ab.1 < N + 1 ∧ ab.2 < N + 1 ∧ col ab = c}} := by
      ext a
      simp [χ, Fin.forall_fin_two, and_assoc]
    rw [hset]
    exact (isMultiCornerFree_two_iff _).mpr (hcol c)
  exact (ecomplexityFun_multi_le_of_cube_coloring_of_le (d := 2) (by omega) hk χ hχ).trans
    (Nat.cast_le.mpr (by omega))

/-- **Two-player lower bound for `exactlyNMulti 2 N`**: instantiating `isMultiCornerFree_leaf` at
`d = 1` shows each leaf holds at most one yes-input `(a, N - a)`, so
`⌈log₂(N + 1)⌉ ≤ Protocol.ecomplexityFun (exactlyNMulti 2 N)`. -/
theorem clog_le_ecomplexityFun_multi_two (N : ℕ) :
    (Nat.clog 2 (N + 1) : ℕ∞) ≤ Protocol.ecomplexityFun (exactlyNMulti 2 N) := by
  rw [ViewProtocol.le_ecomplexityFun_iff]
  intro (p : Protocol _ Bool) hp
  have hinj :
      Function.Injective (fun a : Fin (N + 1) => p.leaf (multiPoint 1 N fun _ => a.val)) := by
    intro a b hab
    have hcf := isMultiCornerFree_leaf (d := 1) p hp (p.leaf (multiPoint 1 N fun _ => a.val))
    have ha_le : (∑ _j : Fin 1, a.val) ≤ N := by simpa using Nat.le_of_lt_succ a.isLt
    have hb_le : (∑ _j : Fin 1, b.val) ≤ N := by simpa using Nat.le_of_lt_succ b.isLt
    have hcorner : IsMultiCorner
        {v : Fin 1 → ℕ |
          ∑ j, v j ≤ N ∧ p.leaf (multiPoint 1 N v) = p.leaf (multiPoint 1 N fun _ => a.val)}
        (fun _ => a.val) (fun _ => b.val) := by
      refine ⟨⟨ha_le, rfl⟩, fun j => ?_, fun j₁ j₂ => ?_⟩
      · have hupd : Function.update (fun _ : Fin 1 => a.val) j b.val = fun _ => b.val := by
          funext i
          rw [Subsingleton.elim i j, Function.update_self]
        rw [hupd]
        exact ⟨hb_le, hab.symm⟩
      · omega
    exact Fin.ext (congrFun (hcf hcorner) 0)
  have hcard : N + 1 ≤ p.leafCount := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hpow : N + 1 ≤ 2 ^ p.depth := hcard.trans p.leafCount_le_two_pow_depth
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow hpow)

/-- **Two-player upper bound for `exactlyNMulti 2 N`**: player `1` writes player `0`'s forehead in
`⌈log₂(N + 1)⌉` bits, and player `0` announces the answer. -/
theorem ecomplexityFun_multi_two_le (N : ℕ) :
    Protocol.ecomplexityFun (exactlyNMulti 2 N) ≤ ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℕ∞) := by
  set m := Nat.clog 2 (N + 1)
  have hNm : N + 1 ≤ 2 ^ m := Nat.le_pow_clog (by omega) (N + 1)
  have h := Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 2 => Fin (N + 1))
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (n := m)
    (fun v => (Cslib.BitString.equivFin m).symm
      ⟨(v ⟨0, by decide⟩ : ℕ), lt_of_lt_of_le (v ⟨0, by decide⟩).isLt hNm⟩)
    (fun bits => Fin.ofNat (N + 1) (Cslib.BitString.equivFin m bits).val)
    (fun x => by
      ext
      simp only [view_apply, Equiv.apply_symm_apply, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (x 0).isLt)
    (exactlyNMulti 2 N)
  exact_mod_cast h

private theorem four_mul_sqrt_log_add_ten_lt_clog {N : ℕ} (hN : 2 ^ 30 ≤ N) :
    4 * Nat.sqrt (Nat.log 2 (N + 1)) + 10 < Nat.clog 2 (N + 1) := by
  set L := Nat.log 2 (N + 1)
  set s := Nat.sqrt L
  have hclog31 : 30 < Nat.clog 2 (N + 1) := by nat_log
  have hL_le : L ≤ Nat.clog 2 (N + 1) := by nat_log
  by_cases hs : s ≤ 5
  · omega
  · have hsq : s * s ≤ L := Nat.sqrt_le L
    have h6s : 6 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega

/-- **Unconditional `k ≥ 3` vs. `k = 2` NOF separation for `Exactly-N`**: for every `k ≥ 3` and
every `N ≥ 2 ^ 30`, the `k`-player NOF complexity (`O(√(log N))`) is strictly smaller than the
two-player complexity (`≥ ⌈log₂(N + 1)⌉`). -/
theorem ecomplexityFun_multi_lt_two {k N : ℕ} (hk : 3 ≤ k) (hN : 2 ^ 30 ≤ N) :
    Protocol.ecomplexityFun (exactlyNMulti k N) < Protocol.ecomplexityFun (exactlyNMulti 2 N) :=
  (ecomplexityFun_multi_le_behrend hk N).trans_lt
    ((Nat.cast_lt.mpr (four_mul_sqrt_log_add_ten_lt_clog hN)).trans_le
      (clog_le_ecomplexityFun_multi_two N))

end Cslib.Communication.NOF.ExactlyN
