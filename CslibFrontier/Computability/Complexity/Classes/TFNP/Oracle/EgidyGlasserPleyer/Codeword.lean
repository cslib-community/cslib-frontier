/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.TimeBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.DropRight

/-!
# The codewords of the Egidy–Glaßer–Pleyer oracle construction

The oracle construction of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] records the first bit
of a solution of the computation `N_i(v)` by placing or not placing a *codeword* `code(i, v)` in the
oracle. The codeword is the pair `⟨i, v⟩`, a `1` and a block of zeros long enough that the
codeword's length is a stage and exceeds twice the running time `p_i(|v|)` of `N_i(v)`; so `N_i(v)`
cannot query its own codeword, and codewords occur only at the lengths of stages.

## Pairing

The source's pairing function of Definition 1 doubles the symbols of both words and has length
`2(|a| + |b| + 3)`. Here `⟨i, v⟩` is `encProd encNat encBits (i, v)`: the binary digits of `i`,
framed by `delimit`, followed by `v`. The proofs use only that this pairing is injective and that,
for fixed `i`, it is computable in polynomial time from `v`; its exact length does not matter.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.stageCeil`: the smallest stage at least `n`, the function
  of Claim 11.
* `Cslib.Complexity.EgidyGlasserPleyer.code`: `code(i, v)` [EgidyGlasserPleyer2026, Definition 12].
  The source's definition of the padding length `m` writes `⟨i, x⟩` for `⟨i, v⟩`, a typo.
* `Cslib.Complexity.EgidyGlasserPleyer.codewordsFor`, `.codewords`: the sets `C_j` and `C` of
  Definition 12.
* `Cslib.Complexity.EgidyGlasserPleyer.codeArgs`: recovers `(j, u)` from a codeword `code(j, u)`.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.isLeast_stageCeil`: `stageCeil n` is the smallest stage at
  least `n` (the specification of Claim 11; its linear-time bound is not formalized).
* `Cslib.Complexity.EgidyGlasserPleyer.code_injective`: Observation 13 (`code` is total, being a
  function).
* `Cslib.Complexity.EgidyGlasserPleyer.length_code_mem_stages`: Observation 14.
* `Cslib.Complexity.EgidyGlasserPleyer.timeBound_lt_length_code`: Observation 15, and
  `.two_mul_timeBound_lt_length_code`, the bound `2 p_i(|v|) ≤ |code(i, v)|` used in the proof of
  Claim 46.
* `Cslib.Complexity.EgidyGlasserPleyer.computableInPolyTime_code`: Claim 16, on multi-tape Turing
  machines. The source's linear-time bound of Claim 11 is not formalized.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### The smallest stage at least `n` -/

/-- The smallest stage `s ∈ S` with `n ≤ s`, the function computed in
[EgidyGlasserPleyer2026, Claim 11]: `s_k` for `k = ⌈log₂ ⌈log₂ n⌉⌉`. -/
@[expose] def stageCeil (n : ℕ) : ℕ := stage (Nat.clog 2 (Nat.clog 2 n))

/-- `n ≤ s_k` exactly when `⌈log₂ ⌈log₂ n⌉⌉ ≤ k`. -/
theorem le_stage_iff {n k : ℕ} : n ≤ stage k ↔ Nat.clog 2 (Nat.clog 2 n) ≤ k := by
  rw [stage, ← Nat.clog_le_iff_le_pow one_lt_two, ← Nat.clog_le_iff_le_pow one_lt_two]

/-- **Claim 11** [EgidyGlasserPleyer2026], without its time bound: `stageCeil n` is the smallest
stage at least `n`. -/
theorem isLeast_stageCeil (n : ℕ) : IsLeast {s ∈ stages | n ≤ s} (stageCeil n) := by
  refine ⟨⟨⟨_, rfl⟩, le_stage_iff.2 le_rfl⟩, ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (le_stage_iff.1 hk))

/-- The smallest stage at least `n` is at most `n ^ 2 + 2`, by Claim 8 (S1). -/
private theorem stageCeil_le (n : ℕ) : stageCeil n ≤ n ^ 2 + 2 := by
  unfold stageCeil
  rcases h : Nat.clog 2 (Nat.clog 2 n) with _ | k
  · simp [stage]
  · have hk : stage k < n := lt_of_not_ge fun hn => by have := le_stage_iff.1 hn; omega
    rw [stage_succ]
    nlinarith

/-- The smallest stage at least `n` is computable in polynomial time on unary numbers, by
iterated squaring as in [EgidyGlasserPleyer2026, Claim 11]. -/
private theorem computableInPolyTime_stageCeil :
    ComputableInPolyTime stageCeil encUnary encUnary := by
  obtain ⟨h, hspec⟩ := iterate_spec (count := fun n => Nat.clog 2 (Nat.clog 2 n))
    (init := fun _ => 2) (step := fun s => s * s) (encIn := encUnary) (encState := encUnary)
    ((unary_clog_const 2).comp (unary_clog_const 2)) (by fun_prop) (by fun_prop)
    (fun _ i s => s = stage i) (fun _ => rfl)
    (fun _ i _ _ h => by rw [h, stage_succ, sq])
    (size := fun n => n ^ 2 + 2) (polyBounded (by fun_prop)) (fun n i s hi h => by
      simp only [encUnary_apply, List.length_replicate, h]
      exact (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hi)).trans
        (stageCeil_le n))
  have : (fun n => (fun s => s * s)^[Nat.clog 2 (Nat.clog 2 n)] 2) = stageCeil := funext hspec
  exact this ▸ h

/-! ### Codewords -/

/-- The codeword `code(i, v) = ⟨i, v⟩ 1 0^(2 p_i(|v|) + m)` [EgidyGlasserPleyer2026,
Definition 12], where `m` is the least number making the length a stage: the word
`u = ⟨i, v⟩ 1 0^(2 p_i(|v|))` padded with zeros to the smallest stage at least `|u|`. The pair
`⟨i, v⟩` is `encProd encNat encBits (i, v)`, the framed binary digits of `i` followed by `v`. -/
@[expose] def code (i : ℕ) (v : List Bool) : List Bool :=
  let u := encProd encNat encBits (i, v) ++ true :: List.replicate (2 * timeBound i v.length) false
  u ++ List.replicate (stageCeil u.length - u.length) false

/-- The codewords `C_j = {code(j, v) | v ∈ Σ*}` for machine `j` [EgidyGlasserPleyer2026,
Definition 12]. -/
@[expose] def codewordsFor (j : ℕ) : Set (List Bool) := Set.range (code j)

/-- The codewords `C = ⋃_{j ≥ 1} C_j` [EgidyGlasserPleyer2026, Definition 12]. -/
@[expose] def codewords : Set (List Bool) := ⋃ j ≥ 1, codewordsFor j

/-- A word is a codeword exactly when it is `code(j, u)` for some `j ≥ 1` and some `u`. -/
theorem mem_codewords {w : List Bool} : w ∈ codewords ↔ ∃ j ≥ 1, ∃ u, w = code j u := by
  simp [codewords, codewordsFor, eq_comm]

/-- `code i v` is `⟨i, v⟩`, a `1` and zeros. -/
private theorem code_eq (i : ℕ) (v : List Bool) : ∃ a, code i v =
    encProd encNat encBits (i, v) ++ true :: List.replicate a false :=
  ⟨_, by simp only [code, List.append_assoc, List.cons_append, ← List.replicate_add]; rfl⟩

/-- Removing the trailing zeros and then the last bit recovers `x` from `x 1 0^a`. -/
private theorem dropLast_rdropWhile (x : List Bool) (a : ℕ) :
    ((x ++ true :: List.replicate a false).rdropWhile (· = false)).dropLast = x := by
  induction a with
  | zero => simp [List.rdropWhile_concat_neg]
  | succ a ih =>
    rwa [List.replicate_succ', ← List.cons_append, ← List.append_assoc,
      List.rdropWhile_concat_pos _ _ _ (by simp)]

/-- **Observation 13** [EgidyGlasserPleyer2026]: `code` is injective in both arguments jointly. -/
theorem code_injective : Function.Injective (Function.uncurry code) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  obtain ⟨a, ha⟩ := code_eq i v
  obtain ⟨b, hb⟩ := code_eq j w
  have h := congrArg (fun x => (x.rdropWhile (· = false)).dropLast) h
  simp only [Function.uncurry_apply_pair, ha, hb, dropLast_rdropWhile] at h
  exact (encProd encNat encBits).injective h

/-- **Observation 14** [EgidyGlasserPleyer2026]: the length of a codeword is a stage. -/
theorem length_code_mem_stages (i : ℕ) (v : List Bool) : (code i v).length ∈ stages := by
  simp only [code, List.length_append, List.length_replicate]
  rw [Nat.add_sub_cancel' (isLeast_stageCeil _).1.2]
  exact (isLeast_stageCeil _).1.1

/-- Twice the time bound of `N_i(v)` is less than the length of `code(i, v)`, as used in the proof
of [EgidyGlasserPleyer2026, Claim 46]. -/
theorem two_mul_timeBound_lt_length_code (i : ℕ) (v : List Bool) :
    2 * timeBound i v.length < (code i v).length := by
  simp only [code, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- **Observation 15** [EgidyGlasserPleyer2026]: `p_i(|v|) < |code(i, v)|`. -/
theorem timeBound_lt_length_code (i : ℕ) (v : List Bool) :
    timeBound i v.length < (code i v).length := by
  have := two_mul_timeBound_lt_length_code i v
  omega

/-- The arguments `(j, u)` of a codeword `code(j, u)`, by choice; unspecified on other words. -/
@[expose] noncomputable def codeArgs (w : List Bool) : ℕ × List Bool :=
  Function.invFun (Function.uncurry code) w

/-- `codeArgs` recovers the arguments of a codeword. -/
theorem codeArgs_code (i : ℕ) (v : List Bool) : codeArgs (code i v) = (i, v) :=
  Function.leftInverse_invFun code_injective (i, v)

/-- Every codeword is `code(j, u)` for `(j, u) = codeArgs w`. -/
theorem code_codeArgs {w : List Bool} (hw : w ∈ codewords) :
    code (codeArgs w).1 (codeArgs w).2 = w := by
  obtain ⟨j, -, u, rfl⟩ := mem_codewords.1 hw
  rw [codeArgs_code]

/-- **Claim 16** [EgidyGlasserPleyer2026]: for fixed `i`, `v ↦ code(i, v)` is computable in
polynomial time by a multi-tape Turing machine. The source's linear-time bound on finding the
stage (Claim 11) is not formalized. -/
theorem computableInPolyTime_code (i : ℕ) : ComputableInPolyTime (code i) encBits encBits := by
  have hu : ComputableInPolyTime (fun v : List Bool => encProd encNat encBits (i, v) ++
      true :: List.replicate (2 * timeBound i v.length) false) encBits encBits := by
    simp only [encProd_apply]
    polytime [timeBound]
  have := computableInPolyTime_stageCeil
  have hg : ComputableInPolyTime (fun u : List Bool =>
      u ++ List.replicate (stageCeil u.length - u.length) false) encBits encBits := by
    polytime
  exact hg.comp hu

end Cslib.Complexity.EgidyGlasserPleyer
