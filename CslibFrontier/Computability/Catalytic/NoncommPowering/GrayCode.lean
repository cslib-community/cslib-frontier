/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic

/-!
# Binary Reflected Gray Code

Defines the `d`-bit Binary Reflected Gray Code `grayCode d` as an explicit list of `2^d`
bit-vectors `Fin d → Bool` and proves its combinatorial properties without any algebra imports:
- Length and positivity (`grayCode_length`, `grayCode_pos`),
- Duplicate-freeness and index injectivity (`grayCode_nodup`, `grayCode_getElem_inj`),
- Initial all-`false` codeword (`grayCode_zero`) and non-zero witness at positive indices
  (`grayCode_nonzero_at_pos`),
- Exact half-index access equations (`grayCode_succ_getElem_left`, `grayCode_succ_getElem_right`)
  and single-coordinate `±1` step transitions (`grayCode_step_diff`).
-/

public section

namespace Cslib.Catalytic.NoncommPowering

/-- `d`-bit Binary Reflected Gray Code as an explicit list of `2^d` bit-vectors `Fin d → Bool`. -/
@[expose] def grayCode : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d + 1 =>
    (grayCode d).map (Fin.cons (α := fun _ => Bool) false) ++
      (grayCode d).reverse.map (Fin.cons (α := fun _ => Bool) true)

/-- The `d`-bit Binary Reflected Gray Code has exactly `2^d` codewords. -/
lemma grayCode_length : ∀ d : ℕ, (grayCode d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [grayCode, List.length_append, List.length_map, List.length_reverse,
      grayCode_length d, Nat.pow_succ]
    omega

/-- The `d`-bit Binary Reflected Gray Code is always nonempty. -/
lemma grayCode_pos (d : ℕ) : 0 < (grayCode d).length := by
  rw [grayCode_length]
  exact Nat.two_pow_pos d

private lemma finCons_bool_right_inj {d : ℕ} (b : Bool) :
    Function.Injective
      (Fin.cons (α := fun _ => Bool) b : (Fin d → Bool) → (Fin (d + 1) → Bool)) := by
  intro f g h
  ext i
  have hi := congrFun h i.succ
  simpa using hi

/-- All `2^d` codewords of `grayCode d` are pairwise distinct. -/
lemma grayCode_nodup : ∀ d : ℕ, (grayCode d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
    rw [grayCode, List.nodup_append]
    refine ⟨(grayCode_nodup d).map (finCons_bool_right_inj false),
      (List.nodup_reverse.mpr (grayCode_nodup d)).map (finCons_bool_right_inj true), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨f, _, rfl⟩
    rcases hy with ⟨g, _, rfl⟩
    have h0 := congrFun hxy 0
    simp at h0

/-- Left-half lookup in `grayCode (d + 1)`: indices `< (grayCode d).length` prepend `false`. -/
lemma grayCode_succ_getElem_left {d u : ℕ} (hu : u < (grayCode d).length)
    (hu' : u < (grayCode (d + 1)).length) :
    (grayCode (d + 1))[u]'hu' = Fin.cons (α := fun _ => Bool) false ((grayCode d)[u]'hu) := by
  simp only [grayCode]
  rw [List.getElem_append_left (by simpa using hu), List.getElem_map]

/-- Right-half lookup in `grayCode (d + 1)`: indices `≥ (grayCode d).length` prepend `true` to the
    reflected codeword. -/
lemma grayCode_succ_getElem_right {d u : ℕ} (hge : (grayCode d).length ≤ u)
    (hu' : u < (grayCode (d + 1)).length) :
    (grayCode (d + 1))[u]'hu' =
      Fin.cons (α := fun _ => Bool) true
        ((grayCode d)[(grayCode d).length - 1 - (u - (grayCode d).length)]'(by
          have hlen : (grayCode (d + 1)).length = (grayCode d).length + (grayCode d).length := by
            simp [grayCode]
          omega)) := by
  simp only [grayCode]
  have hge' : ((grayCode d).map (Fin.cons (α := fun _ => Bool) false)).length ≤ u := by
    simpa using hge
  rw [List.getElem_append_right hge', List.getElem_map, List.getElem_reverse]
  congr 2
  simp only [List.length_map]

/-- The initial codeword `(grayCode d)[0]` is the all-`false` bit-vector. -/
lemma grayCode_zero : ∀ d : ℕ, (grayCode d)[0]'(grayCode_pos d) = fun _ => false
  | 0 => by
    ext i
    exact Fin.elim0 i
  | d + 1 => by
    rw [grayCode_succ_getElem_left (grayCode_pos d) (grayCode_pos (d + 1)), grayCode_zero d]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Distinct indices in `grayCode d` yield distinct bit-vectors. -/
lemma grayCode_getElem_inj {d u v : ℕ} (hu : u < (grayCode d).length)
    (hv : v < (grayCode d).length)
    (heq : (grayCode d)[u]'hu = (grayCode d)[v]'hv) : u = v := by
  have hinj := List.nodup_iff_injective_get.mp (grayCode_nodup d)
  have hget : (grayCode d).get ⟨u, hu⟩ = (grayCode d).get ⟨v, hv⟩ := by
    simpa [List.get_eq_getElem] using heq
  exact congrArg Fin.val (hinj hget)

/-- Adjacent codewords in `grayCode d` differ in exactly one coordinate, by `±1`. -/
lemma grayCode_step_diff : ∀ (d : ℕ) (u : ℕ) (hu : u + 1 < (grayCode d).length),
    ∃ (j₀ : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin d,
        ((Bool.toNat (((grayCode d)[u + 1]'hu) j) : ℕ) : ℤ) =
          ((Bool.toNat (((grayCode d)[u]'(Nat.lt_of_succ_lt hu)) j) : ℕ) : ℤ) +
            if j = j₀ then σ else 0
  | 0, u, hu => by
    rw [grayCode_length] at hu
    omega
  | d + 1, u, hu => by
    have hlen_tot : (grayCode (d + 1)).length = (grayCode d).length + (grayCode d).length := by
      simp [grayCode]
    by_cases hu1 : u + 1 < (grayCode d).length
    · obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d u hu1
      refine ⟨j₀.succ, σ, hσ, fun j => ?_⟩
      rw [grayCode_succ_getElem_left hu1 hu,
        grayCode_succ_getElem_left (Nat.lt_of_succ_lt hu1) (Nat.lt_of_succ_lt hu)]
      refine Fin.cases ?_ (fun i => ?_) j
      · have hne : (0 : Fin (d + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
        simp [hne]
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact hj i
    · by_cases hueq : u + 1 = (grayCode d).length
      · have hu_lt : u < (grayCode d).length := by omega
        refine ⟨0, 1, Or.inl rfl, fun j => ?_⟩
        rw [grayCode_succ_getElem_right (by omega) hu,
          grayCode_succ_getElem_left hu_lt (Nat.lt_of_succ_lt hu)]
        have hidx : (grayCode d).length - 1 - (u + 1 - (grayCode d).length) = u := by omega
        simp only [hidx]
        refine Fin.cases (by simp) (fun i => ?_) j
        have hne : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
        simp [hne]
      · have hge_u : (grayCode d).length ≤ u := by omega
        let v := (grayCode d).length - 1 - (u + 1 - (grayCode d).length)
        have hv1 : v + 1 < (grayCode d).length := by omega
        obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d v hv1
        refine ⟨j₀.succ, -σ, by rcases hσ with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl],
          fun j => ?_⟩
        rw [grayCode_succ_getElem_right (by omega) hu,
          grayCode_succ_getElem_right hge_u (Nat.lt_of_succ_lt hu)]
        have hv_succ : (grayCode d).length - 1 - (u - (grayCode d).length) = v + 1 := by omega
        have hv_curr : (grayCode d).length - 1 - (u + 1 - (grayCode d).length) = v := rfl
        simp only [hv_succ, hv_curr]
        refine Fin.cases ?_ (fun i => ?_) j
        · have hne : (0 : Fin (d + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
          simp [hne]
        · simp only [Fin.cons_succ, Fin.succ_inj]
          have hi := hj i
          split_ifs at hi ⊢ <;> omega

/-- Every codeword at a positive index `k ≥ 1` has at least one `true` coordinate. -/
lemma grayCode_nonzero_at_pos {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (grayCode d).length) :
    ∃ j₁ : Fin d, ((grayCode d)[k]'hk_lt) j₁ = true := by
  by_contra hall
  have hall' : ∀ j : Fin d, ((grayCode d)[k]'hk_lt) j ≠ true := fun j hj => hall ⟨j, hj⟩
  have heq : (grayCode d)[k]'hk_lt = (grayCode d)[0]'(grayCode_pos d) := by
    rw [grayCode_zero]
    ext j
    cases hbj : ((grayCode d)[k]'hk_lt) j
    · rfl
    · exact (hall' j hbj).elim
  have hk0 : k = 0 := grayCode_getElem_inj hk_lt (grayCode_pos d) heq
  omega

end Cslib.Catalytic.NoncommPowering

end
