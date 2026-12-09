/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Input
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Ring

/-!
# Workspace layout, fitting lemmas, and initialized arborescence memory (internal)

Defines base offsets (`curAdjBase`, …, `frameRepAddr`, `wsSize`), `WsFits`, word-bound fitting
lemmas, and initial memory lemmas for `ArborescenceInput.encode`.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

public theorem sq_le_wordBound (n M₀ : ℕ) : 32 * (n + 1) * (n + 1) ≤ wordBound n M₀ := by
  have h : 32 * (n + 1) * (n + 1) = 32 * (n + 1) ^ 2 := by ring
  unfold wordBound
  omega

public theorem fits_signedEncode_add_one_of_wordBound {w n M₀ : ℕ} {z : ℤ}
    (hz : z.natAbs ≤ M₀) (hwb : Fits w (wordBound n M₀)) :
    Fits w (Signed.encode z + 1) := by
  simp only [Signed.encode, wordBound] at hwb ⊢
  split_ifs <;> fits

/-- Word-pair encoding of two `ℕ` values into two words. -/
public abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) :=
  appendWords wordWords wordWords

/-! ### Workspace layout -/

/-- Base address of the active working `n × n` adjacency table in the workspace. -/
public abbrev curAdjBase (ws _n : ℕ) : ℕ := ws
/-- Base address of the active working `n × n` signed cost table in the workspace. -/
public abbrev curCostBase (ws n : ℕ) : ℕ := ws + n * n
/-- Base address of the scratch `n × n` adjacency table used during contraction. -/
public abbrev nextAdjBase (ws n : ℕ) : ℕ := ws + 2 * (n * n)
/-- Base address of the scratch `n × n` signed cost table used during contraction. -/
public abbrev nextCostBase (ws n : ℕ) : ℕ := ws + 3 * (n * n)
/-- Base address of the `n`-word candidate feasibility mask array for argmin scans. -/
public abbrev candPredBase (ws n : ℕ) : ℕ := ws + 4 * (n * n)
/-- Base address of the `n`-word candidate cost array for argmin scans. -/
public abbrev candCostBase (ws n : ℕ) : ℕ := ws + 4 * (n * n) + n
/-- Base address of the active `n`-word parent array in the workspace. -/
public abbrev curParentBase (ws n : ℕ) : ℕ := ws + 4 * (n * n) + 2 * n
/-- Base address of the scratch `n`-word parent array used during expansion. -/
public abbrev nextParentBase (ws n : ℕ) : ℕ := ws + 4 * (n * n) + 3 * n
/-- Base address of contraction stack frame `k` (size `4 * n + 1` words). -/
public abbrev frameBase (ws n k : ℕ) : ℕ := ws + 4 * (n * n) + 4 * n + k * (4 * n + 1)
/-- Base address of frame `k`'s selected `n`-word parent table. -/
public abbrev frameParentBase (ws n k : ℕ) : ℕ := frameBase ws n k
/-- Base address of frame `k`'s `n`-word contracted-cycle membership mask. -/
public abbrev frameMaskBase (ws n k : ℕ) : ℕ := frameBase ws n k + n
/-- Base address of frame `k`'s `n`-word best-entry vertex array. -/
public abbrev frameBEntryBase (ws n k : ℕ) : ℕ := frameBase ws n k + 2 * n
/-- Base address of frame `k`'s `n`-word best-exit vertex array. -/
public abbrev frameBExitBase (ws n k : ℕ) : ℕ := frameBase ws n k + 3 * n
/-- Address storing frame `k`'s cycle representative vertex. -/
public abbrev frameRepAddr (ws n k : ℕ) : ℕ := frameBase ws n k + 4 * n
/-- Total word footprint of the dense Chu–Liu/Edmonds workspace for `n` vertices. -/
public abbrev wsSize (n : ℕ) : ℕ := 4 * (n * n) + 4 * n + n * (4 * n + 1)

/-- Uniform address-fit predicate covering all workspace offsets and small constants. -/
public abbrev WsFits (w ws n : ℕ) : Prop :=
  Fits w (ws + wsSize n + 8)

public theorem frame_le_frames {n k : ℕ} (hk : k < n) :
    k * (4 * n + 1) + (4 * n + 1) ≤ n * (4 * n + 1) := by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right (4 * n + 1) hk

/-- Reading an initial memory holding `hdr ++ (flattenBoolMatrix n adj ++ rest)` at entry `(u, v)`
returns the encoded adjacency bit `if adj u v then 1 else 0`. -/
public theorem init_mem_hdr_flattenBool_append (hdr rest : List ℕ) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    (Memory.State.init (hdr ++ (flattenBoolMatrix n adj ++ rest))).mem
      (hdr.length + 1 + (u.val * n + v.val)) = if adj u v then 1 else 0 := by
  rw [show hdr.length + 1 + (u.val * n + v.val) = (hdr.length + (u.val * n + v.val)) + 1 by omega]
  change (Data.init (r := 0) (hdr ++ (flattenBoolMatrix n adj ++ rest))).mem
    ((hdr.length + (u.val * n + v.val)) + 1) = _
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : u.val * n + v.val < (flattenBoolMatrix n adj).length := by
    rw [length_flattenBoolMatrix]
    exact List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  exact getD_flattenBoolMatrix n adj u v

/-- Reading an initial memory holding `hdr ++ (flattenBoolMatrix n adj ++ flattenSignedMatrix n wt)`
at entry `(u, v)` of the weight block returns `Signed.encode (wt u v)`. -/
public theorem init_mem_hdr_flattenBool_append_flattenSigned (hdr : List ℕ) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (wt : Fin n → Fin n → ℤ) (u v : Fin n) :
    (Memory.State.init (hdr ++ (flattenBoolMatrix n adj ++ flattenSignedMatrix n wt))).mem
      (hdr.length + 1 + n * n + (u.val * n + v.val)) = Signed.encode (wt u v) := by
  rw [show hdr.length + 1 + n * n + (u.val * n + v.val) =
    (hdr.length + (n * n + (u.val * n + v.val))) + 1 by omega]
  change (Data.init (r := 0) (hdr ++ (flattenBoolMatrix n adj ++ flattenSignedMatrix n wt))).mem
    ((hdr.length + (n * n + (u.val * n + v.val))) + 1) = _
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlen1 : (flattenBoolMatrix n adj).length = n * n := length_flattenBoolMatrix n adj
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]
  exact getD_flattenSignedMatrix n wt u v

public theorem init_mem_encode_arb_adj (I : ArborescenceInput) (u v : Fin I.n) :
    (Memory.State.init I.encode).mem (3 + (u.val * I.n + v.val)) = if I.adj u v then 1 else 0 :=
  init_mem_hdr_flattenBool_append [I.n, I.root.val] (flattenSignedMatrix I.n I.cost) I.adj u v

public theorem init_mem_encode_arb_cost (I : ArborescenceInput) (u v : Fin I.n) :
    (Memory.State.init I.encode).mem (3 + I.n * I.n + (u.val * I.n + v.val)) =
      Signed.encode (I.cost u v) :=
  init_mem_hdr_flattenBool_append_flattenSigned [I.n, I.root.val] I.adj I.cost u v

public theorem fits_mem_flatten_adj_signed {w n m M₀ : ℕ}
    (adj : Fin n → Fin n → Bool) (wt : Fin n → Fin n → ℤ)
    (hM : ∀ u v, (wt u v).natAbs ≤ M₀) (hwb : Fits w (wordBound m M₀))
    {x : ℕ} (hx : x ∈ flattenBoolMatrix n adj ++ flattenSignedMatrix n wt) :
    Fits w x := by
  unfold wordBound at hwb
  rcases List.mem_append.mp hx with hbool | hwt
  · simp only [flattenBoolMatrix, List.mem_flatMap, List.mem_finRange, List.mem_map,
      true_and] at hbool
    rcases hbool with ⟨u, v, rfl⟩
    split_ifs <;> fits
  · simp only [flattenSignedMatrix, List.mem_flatMap, List.mem_finRange, List.mem_map,
      true_and] at hwt
    rcases hwt with ⟨u, v, rfl⟩
    exact (fits_signedEncode_add_one_of_wordBound (hM u v) hwb).of_le (Nat.le_succ _)

public theorem inputFits_arb_encode {w M₀ : ℕ} (I : ArborescenceInput)
    (hM : ∀ u v, (I.cost u v).natAbs ≤ M₀) (hwb : Fits w (wordBound I.n M₀)) :
    Fits w (I.encode.length + 1) ∧ InputFits w I.encode := by
  unfold wordBound at hwb
  have hlen : I.encode.length = 2 + 2 * (I.n * I.n) := by
    simp [ArborescenceInput.encode, length_flattenBoolMatrix, length_flattenSignedMatrix]
    omega
  have hfit_len1 : Fits w (I.encode.length + 1) := by rw [hlen]; fits
  refine ⟨hfit_len1, by fits, fun x hx => ?_⟩
  simp only [ArborescenceInput.encode, List.mem_cons] at hx
  rcases hx with rfl | rfl | hrest
  · fits
  · fits [I.root.isLt]
  · exact fits_mem_flatten_adj_signed I.adj I.cost hM hwb hrest

end Cslib.Algorithms.WordRAM.Arborescence.Internal
