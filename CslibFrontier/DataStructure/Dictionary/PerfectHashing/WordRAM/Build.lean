/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildHelpers
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Existence
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Tactic.SuppCases

/-!
# Charged Randomized Word-RAM Las Vegas Builder for FKS Perfect Hashing

This file implements a **single fixed** randomized structured Word-RAM program
`buildCode : Code .exact 26` (lifted to `Basis.standard` via `.mapSimulates .exactStandard`) that
constructs a Fredman–Komlós–Szemerédi (FKS) two-level static perfect hash table
([FredmanKomlosSzemeredi1984], [CLRS2009] Section 11.5) using Dietzfelbinger's 1-word
multiply-shift hash family [DietzfelbingerHagerupKatajainenPenttonen1997] in **expected `O(n)`
Word-RAM instructions** and **`O(n)` words of total memory** (`buildSpace n = 41 * n + 9`).

No code is specialized on the key count `n`, universe bit-width `w₀`, base addresses `inBase` or
`outBase`, or machine word width `w`:

1. **Setup (`buildInitCode`):** initializes constants, `workBase = outBase + 28 * n + 6`, masks,
   and canonical `M₀ = topBits w₀ n`, `m₀ = 2 ^ M₀` via `clog2CapCode` in `≤ 32 * n + 46`
   deterministic instructions (avoiding any constant `> 6` so even `w = 4` when `n = 0` never
   overflows).
2. **Phase 1 — Top-level Las Vegas seed search & scattering (`topLevelPhaseCode`):** repeatedly
   samples `topSeed ∈ Fin (2 ^ (w₀ - 1))` (`1` `Code.rand` call) and runs `countAndCheckCode`
   until `∑ b_j² ≤ 4 * n`. By `toOuterMeasure_bad_topSeed_canonical_le` (exit probability `≥ 1/2`)
   and `ExecCodeDist.loop_geometric`, this completes almost surely in expected `O(n)` instructions,
   writes `[w₀, M₀, topSeed]` to `[outBase + 0..2]`, computes prefix sums, and scatters keys into
   contiguous bucket slices.
3. **Phase 2 — Per-bucket Las Vegas secondary construction (`buildBucketsCode`):** iterates
   `j = 0 .. m₀ - 1`, writing `[0, 0, 0]` for empty buckets and otherwise computing
   `M_j = secBits w₀ b_j`, repeatedly sampling `secSeed_j ∈ Fin (2 ^ (w₀ - 1))` via `secTrialCode`
   until `secTryInsertCode` reports zero collisions (exit probability `≥ 1/2` by
   `toOuterMeasure_bad_secSeed_le`), writing `[relOffset_j, M_j, secSeed_j]` to bucket header `j`,
   and advancing `relOff`. Composing inner `ExecCodeDist.loop_geometric` with outer
   `ExecCodeDist.loop_potential` sums expected times across buckets to `O(m₀ + ∑ 2 ^ M_j) = O(n)`.
4. **End-to-end compilation & lookup (`buildCode_execCodeDist`, `buildCode_program_halts`,
   `build_then_lookup`):** `buildCode` halts almost surely without faulting in expected
   `≤ buildExpectedTime n + 1 = 1328 * n + 215` flat Word-RAM instructions (in both `Basis.exact`
   and `Basis.standard`), preserves all memory outside `[outBase, outBase + buildSpace n)`, and on
   every supported output produces a `Table.Valid` FKS table at `[outBase, outBase + wordSize)`
   with `wordSize ≤ 28 * n + 6` on which `lookupCode` answers every `w`-bit membership query in
   `≤ 41` deterministic instructions.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildExpectedTime`: explicit linear
  expected instruction bound `1328 * n + 214` for `buildCode`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode`: single fixed exact-basis
  randomized Word-RAM FKS table builder.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_execCodeDist`: compositional
  `ExecCodeDist` certificate for `buildCode` (`expectedTime ≤ 1328 * n + 214`) producing a valid
  `Table w₀` with `T.StoredAt keys outBase y.mem` and frame preservation on every supported output.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_program_halts`,
  `buildCode_toStandard_program_halts`: compiled flat randomized Word-RAM expected time
  (`≤ 1328 * n + 215`), fault-freedom, and almost-sure halting over `Basis.exact` and
  `Basis.standard`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.build_then_lookup`: every supported
  output of `buildCode` satisfies `Rep` and supports `≤ 41`-instruction deterministic membership
  queries via `lookupCode` (both `Basis.exact` and `Basis.standard`).

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.WordRAM Cslib.Probability
open Reg BuildReg
open scoped Cslib.WordRAM ENNReal

/-- Explicit linear expected instruction bound `1328 * n + 214` for `buildCode`. -/
@[expose] def buildExpectedTime (n : ℕ) : ℕ :=
  1328 * n + 214

/-! ### Shared probability, randomized-sampling, and table-assembly helpers -/

private theorem sum_filter_lt_succ {m : ℕ} (f : Fin m → ℕ) (j : Fin m) :
    (∑ k : Fin m with k.val < j.val + 1, f k) =
      (∑ k : Fin m with k.val < j.val, f k) + f j := by
  let s := Finset.univ.filter fun k : Fin m => k.val < j.val
  have hfilt : (Finset.univ.filter fun k : Fin m => k.val < j.val + 1) = insert j s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, s]; omega
  rw [hfilt, Finset.sum_insert (by simp [s]), add_comm]

private theorem relOffset_eq_headerSize_add_sum_lt {w₀ : ℕ} (T : Table w₀)
    (keys : List (Fin (2 ^ w₀))) (j : Fin (2 ^ T.topBits)) :
    T.relOffset keys j =
      headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < j.val, T.width keys k := by
  unfold Table.relOffset; congr 1
  refine Finset.sum_congr (by
    ext k; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def])
    fun _ _ => rfl

private theorem sum_filter_length_range {α : Type*} (L : List α) {m : ℕ} (f : α → ℕ)
    (hf : ∀ x ∈ L, f x < m) :
    ∑ j ∈ Finset.range m, (L.filter (fun x => decide (f x = j))).length = L.length := by
  have hlen := (List.flatMap_filter_key_perm (keys := List.range m) (xs := L) f
    List.nodup_range fun x hx => List.mem_range.mpr (hf x hx)).length_eq
  rwa [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hlen

private theorem sum_filter_prefix_add_le {w₀ M₀ : ℕ} (hM₀ : M₀ ≤ w₀)
    (keys : List (Fin (2 ^ w₀))) (seed : Fin (2 ^ (w₀ - 1))) {j : ℕ} (hj : j < 2 ^ M₀) :
    (∑ t ∈ Finset.range j,
      (keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = t))).length) +
      (keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = j))).length ≤ keys.length := by
  have hsum_all := sum_filter_length_range keys (multiplyShift w₀ M₀ seed) fun x _ =>
    multiplyShift_lt hM₀ seed x
  rw [← hsum_all, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

private theorem half_le_toOuterMeasure_map_of_bad_le_half {w₀ : ℕ}
    {bad : Set (Fin (2 ^ (w₀ - 1)))}
    (hbad : (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure bad ≤ 2⁻¹)
    {α : Type*} {f : Fin (2 ^ (w₀ - 1) - 1 + 1) → α} {E : Set α}
    (hgood : ∀ k, finCongr (Nat.sub_add_cancel (Nat.one_le_two_pow (n := w₀ - 1))) k ∉ bad →
      f k ∈ E) :
    (2⁻¹ : ℝ≥0∞) ≤
      ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f).toOuterMeasure E := by
  classical
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  let μ₀ : PMF (Fin (2 ^ (w₀ - 1))) := PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))
  have hhalf : (2⁻¹ : ℝ≥0∞) ≤ μ₀.toOuterMeasure badᶜ := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ₀ bad
    have hle : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ≤ 2⁻¹ + μ₀.toOuterMeasure badᶜ := by
      rw [ENNReal.inv_two_add_inv_two, ← hcompl]; exact add_le_add hbad le_rfl
    exact (ENNReal.add_le_add_iff_left (by norm_num)).mp hle
  have hpush : μ₀.toOuterMeasure badᶜ ≤
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1) - 1 + 1))).map f).toOuterMeasure E := by
    have hμ : μ₀ = (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1) - 1 + 1))).map e :=
      (PMF.uniformOfFintype_map_equiv e).symm
    rw [hμ, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ fun k hk => hgood k hk
  rw [ProbComp.eval_unifFin]
  exact hhalf.trans hpush

private theorem div_inv_two_eq_two_mul (x : ℝ≥0∞) : x / (2⁻¹ : ℝ≥0∞) = 2 * x := by
  rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- Compose uniform `bSeed ← rand bSeedMax` with a deterministic continuation `code` taking
at most `T` steps for every sampled seed. -/
private theorem execCodeDist_rand_seed_seq {w w₀ T : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (code : Code .exact rBuild) {z : Data rBuild} (hsm : z.regs bSeedMax = 2 ^ (w₀ - 1) - 1)
    (f : Fin (2 ^ (w₀ - 1) - 1 + 1) → Data rBuild)
    (hf : ∀ k, ExecWithin w code (z.set bSeed k.val) (f k) T) :
    ExecCodeDist w (.seq (ram_exact[bSeed ← rand bSeedMax]) code) z
      ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f) ((T + 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hfit_sm : Fits w (2 ^ (w₀ - 1) - 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hrand_gen : ∀ m, z.regs bSeedMax = m → Fits w m →
      ExecCodeDist w (ram_exact[bSeed ← rand bSeedMax] : Code .exact rBuild) z
        ((ProbComp.unifFin m).eval.map fun k => z.set bSeed k.val) 1 := by
    rintro _ rfl hfm; exact ExecCodeDist.rand (B := .exact) (dst := bSeed) hfm
  have hrand := hrand_gen (2 ^ (w₀ - 1) - 1) hsm hfit_sm
  have hseq := ExecCodeDist.seq_const hrand
    (μ₂ := fun u => if h : ∃ k : Fin (2 ^ (w₀ - 1) - 1 + 1), u = z.set bSeed k.val then
      PMF.pure (f h.choose) else PMF.pure u)
    (T₂ := fun _ => (T : ℝ≥0∞)) (B₂ := (T : ℝ≥0∞))
    (fun u hu => by
      supp_cases hu with ⟨k, rfl⟩
      have hex : ∃ k' : Fin (2 ^ (w₀ - 1) - 1 + 1), z.set bSeed k.val = z.set bSeed k'.val :=
        ⟨k, rfl⟩
      have hk_eq : hex.choose = k := Fin.ext <| by
        simpa using (congrArg (fun d => d.regs bSeed) hex.choose_spec).symm
      simpa only [hex, ↓reduceDIte, hk_eq] using ExecCodeDist.of_execWithin (hf k))
    (fun _ _ => le_rfl)
  have hμ_eq : ((ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map fun k => z.set bSeed k.val).bind
      (fun u => if h : ∃ k : Fin (2 ^ (w₀ - 1) - 1 + 1), u = z.set bSeed k.val then
        PMF.pure (f h.choose) else PMF.pure u) =
      (ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f := by
    rw [PMF.bind_map, PMF.map]
    refine congrArg _ (funext fun k => ?_)
    have hex : ∃ k' : Fin (2 ^ (w₀ - 1) - 1 + 1), z.set bSeed k.val = z.set bSeed k'.val :=
      ⟨k, rfl⟩
    have hk_eq : hex.choose = k := Fin.ext <| by
      simpa using (congrArg (fun d => d.regs bSeed) hex.choose_spec).symm
    simp only [hex, ↓reduceDIte, hk_eq, Function.comp_def]
  exact hseq.congr_dist hμ_eq (by push_cast; rw [add_comm])

private theorem card_le_two_pow_secBits {w₀ : ℕ} {B : Finset (Fin (2 ^ w₀))} (hne : B.card ≠ 0) :
    B.card ≤ 2 ^ secBits w₀ B.card := by
  unfold secBits
  rcases le_total w₀ (Nat.clog 2 (2 * B.card * (B.card - 1))) with hle | hle
  · rw [min_eq_left hle]
    exact (Finset.card_le_univ B).trans_eq (by simp)
  · rw [min_eq_right hle]
    rcases le_or_gt B.card 1 with h1 | h2
    · have : B.card = 1 := by omega
      rw [this]; exact Nat.one_le_two_pow
    · have hclog := Nat.le_pow_clog Nat.one_lt_two (2 * B.card * (B.card - 1))
      have hb1 : 1 ≤ B.card - 1 := by omega
      nlinarith

private theorem exists_bucket_slot_of_lt_wordSize {w₀ : ℕ} (T : Table w₀)
    (keys : List (Fin (2 ^ w₀))) {off : ℕ}
    (hlo : headerSize T.topBits ≤ off) (hhi : off < T.wordSize keys) :
    ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s := by
  have haux : ∀ m ≤ 2 ^ T.topBits,
      off < headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k →
      ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s := by
    intro m; induction m with
    | zero => intro _ hlt; simp at hlt; omega
    | succ m ih =>
      intro hm hlt
      let jm : Fin (2 ^ T.topBits) := ⟨m, by omega⟩
      have hsplit : (∑ k : Fin (2 ^ T.topBits) with k.val < m + 1, T.width keys k) =
          (∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k) + T.width keys jm :=
        sum_filter_lt_succ (T.width keys) jm
      rw [hsplit, ← add_assoc] at hlt
      by_cases hprev : off < headerSize T.topBits +
          ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k
      · exact ih (by omega) hprev
      · have hrel : T.relOffset keys jm =
            headerSize T.topBits + ∑ k : Fin (2 ^ T.topBits) with k.val < m, T.width keys k :=
          relOffset_eq_headerSize_add_sum_lt T keys jm
        exact ⟨jm, off - T.relOffset keys jm, by rw [hrel]; omega, by rw [hrel]; omega⟩
  refine haux (2 ^ T.topBits) le_rfl ?_
  have huniv : (Finset.univ.filter fun k : Fin (2 ^ T.topBits) => k.val < 2 ^ T.topBits) =
      Finset.univ := by ext k; simp
  simpa only [Table.wordSize, huniv] using hhi

private theorem relSlot_ne_of_topHash_ne {w₀ : ℕ} (T : Table w₀) {keys : List (Fin (2 ^ w₀))}
    {x : Fin (2 ^ w₀)} (hx : x ∈ keys) {j : Fin (2 ^ T.topBits)} {s : ℕ}
    (hs : s < T.width keys j) (hne : T.topHash x ≠ j) :
    T.relSlot keys x ≠ T.relOffset keys j + s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := T.relSlot_lt_relOffset_add_width hx
    have := T.relOffset_add_width_le (keys := keys) hlt; omega
  · have := T.relOffset_add_width_le (keys := keys) hgt
    have : T.relOffset keys (T.topHash x) ≤ T.relSlot keys x := Nat.le_add_right _ _
    omega

private theorem slot_eq_wordAt_of_secTryInsert {w₀ : ℕ} (T : Table w₀)
    {keys : List (Fin (2 ^ w₀))} (j : Fin (2 ^ T.topBits)) {s : ℕ} (hs : s < T.width keys j)
    {val : ℕ}
    (h0 : val = 0 ↔
      ∀ x ∈ keys.filter (fun z => decide (multiplyShift w₀ T.topBits T.topSeed z = j.val)),
        multiplyShift w₀ (T.secBits j) (T.secSeed j) x ≠ s)
    (h1 : ∀ x ∈ keys.filter (fun z => decide (multiplyShift w₀ T.topBits T.topSeed z = j.val)),
      multiplyShift w₀ (T.secBits j) (T.secSeed j) x = s → val = x.val + 1) :
    val = T.wordAt keys (T.relOffset keys j + s) := by
  have hoff : headerSize T.topBits ≤ T.relOffset keys j + s :=
    (T.headerSize_le_relOffset keys j).trans (Nat.le_add_right _ _)
  rw [T.wordAt_of_headerSize_le hoff]
  have hmatch : ∀ x ∈ keys,
      (T.relSlot keys x = T.relOffset keys j + s) ↔
        (T.topHash x = j ∧ multiplyShift w₀ (T.secBits j) (T.secSeed j) x = s) := fun x hx => by
    constructor
    · intro heq
      have htop : T.topHash x = j := by
        by_contra hne; exact relSlot_ne_of_topHash_ne T hx hs hne heq
      refine ⟨htop, ?_⟩
      simp only [Table.relSlot, Table.secHash, htop] at heq
      omega
    · rintro ⟨htop, hsec⟩
      simp only [Table.relSlot, Table.secHash, htop, hsec]
  cases hf : keys.find? (fun x => decide (T.relSlot keys x = T.relOffset keys j + s)) with
  | some x =>
    have hxmem := List.mem_of_find?_eq_some hf
    obtain ⟨htop, hsec⟩ := (hmatch x hxmem).mp (by simpa using List.find?_some hf)
    exact h1 x (List.mem_filter.mpr ⟨hxmem, by simpa [Table.topHash] using congrArg Fin.val htop⟩)
      hsec
  | none =>
    refine h0.mpr fun x hxfilt => ?_
    obtain ⟨hxmem, hxtop⟩ := List.mem_filter.mp hxfilt
    have htop : T.topHash x = j := Fin.ext (by simpa [Table.topHash] using hxtop)
    have hne : T.relSlot keys x ≠ T.relOffset keys j + s := by
      simpa using List.find?_eq_none.mp hf x hxmem
    exact fun hsec => hne ((hmatch x hxmem).mpr ⟨htop, hsec⟩)

private theorem storedAt_of_parts {w₀ outBase : ℕ} (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    {mem : ℕ → ℕ}
    (h0 : mem outBase = w₀) (h1 : mem (outBase + 1) = T.topBits)
    (h2 : mem (outBase + 2) = T.topSeed.val)
    (hhdr : ∀ j : Fin (2 ^ T.topBits),
      mem (outBase + 3 + 3 * j.val) = T.wordAt keys (3 + 3 * j.val) ∧
      mem (outBase + 3 + 3 * j.val + 1) = T.wordAt keys (3 + 3 * j.val + 1) ∧
      mem (outBase + 3 + 3 * j.val + 2) = T.wordAt keys (3 + 3 * j.val + 2))
    (hblk : ∀ j : Fin (2 ^ T.topBits), ∀ s < T.width keys j,
      mem (outBase + T.relOffset keys j + s) = T.wordAt keys (T.relOffset keys j + s)) :
    T.StoredAt keys outBase mem := by
  intro off hoff
  by_cases ho0 : off = 0
  · subst ho0; simpa using h0
  by_cases ho1 : off = 1
  · subst ho1; simpa using h1
  by_cases ho2 : off = 2
  · subst ho2; simpa using h2
  by_cases hoh : off < headerSize T.topBits
  · let j : Fin (2 ^ T.topBits) := ⟨(off - 3) / 3, by unfold headerSize at hoh; omega⟩
    have hmod : (off - 3) % 3 = 0 ∨ (off - 3) % 3 = 1 ∨ (off - 3) % 3 = 2 := by omega
    rcases hmod with hr | hr | hr
    · have hoff_eq : off = 3 + 3 * j.val := by dsimp only [j]; omega
      rw [hoff_eq, ← add_assoc]; exact (hhdr j).1
    · have hoff_eq : off = 3 + 3 * j.val + 1 := by dsimp only [j]; omega
      rw [hoff_eq, show outBase + (3 + 3 * j.val + 1) = outBase + 3 + 3 * j.val + 1 by omega]
      exact (hhdr j).2.1
    · have hoff_eq : off = 3 + 3 * j.val + 2 := by dsimp only [j]; omega
      rw [hoff_eq, show outBase + (3 + 3 * j.val + 2) = outBase + 3 + 3 * j.val + 2 by omega]
      exact (hhdr j).2.2
  · obtain ⟨j, s, hs, rfl⟩ := exists_bucket_slot_of_lt_wordSize T keys (not_lt.mp hoh) hoff
    rw [← add_assoc]; exact hblk j s hs

/-! ### Stage 0: Deterministic setup (`buildInitCode`) -/

/-- Deterministic setup: initializes constants `0, 1, 2, 3`, `bWork = outBase + spaceBound n`
(computing `28 * n` by additions so no constant `> 6` is needed), `bMask = 2 ^ w₀ - 1`,
`bSeedMax = 2 ^ (w₀ - 1) - 1`, computes `M₀ = topBits w₀ n` and `m₀ = 2 ^ M₀` via `clog2CapCode`,
and writes `[w₀, M₀]` into `[outBase, outBase + 1]`. Runs in `≤ 32 * n + 46` instructions. -/
private def buildInitCode : Code .exact rBuild :=
  .seq (ram_exact[
    bZero ← #0; bOne ← #1; bTwo ← #2; bThree ← #3;
    bTmp ← bN + bN; bWork ← bTmp + bN; bWork ← bWork + bWork; bWork ← bWork + bN;
    bWork ← bWork + bWork; bWork ← bWork + bWork; bTmp ← #6; bWork ← bWork + bTmp;
    bWork ← bBase + bWork;
    bMask ← bOne <<< bW0; bMask ← bMask - bOne;
    bTmp ← bW0 - bOne; bSeedMax ← bOne <<< bTmp; bSeedMax ← bSeedMax - bOne;
    bTmp ← bN + bN])
    (.seq clog2CapCode
      (ram_exact[
        bTopBits ← bSecBits; bM0 ← bWidth; bShift ← bW0 - bTopBits;
        *bBase ← bW0; bAddr ← bBase + bOne; *bAddr ← bTopBits]))

private theorem buildInitCode_execWithin {w w₀ n inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit_out : Fits w (outBase + buildSpace n))
    {x : Data rBuild}
    (hin : x.regs bIn = inBase) (hn : x.regs bN = n)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ y, ExecWithin w buildInitCode x y (32 * n + 46) ∧
      y.regs bIn = inBase ∧ y.regs bN = n ∧ y.regs bW0 = w₀ ∧ y.regs bBase = outBase ∧
      y.regs bZero = 0 ∧ y.regs bOne = 1 ∧ y.regs bTwo = 2 ∧ y.regs bThree = 3 ∧
      y.regs bWork = outBase + spaceBound n ∧
      y.regs bMask = 2 ^ w₀ - 1 ∧ y.regs bSeedMax = 2 ^ (w₀ - 1) - 1 ∧
      y.regs bTopBits = topBits w₀ n ∧ y.regs bM0 = 2 ^ topBits w₀ n ∧
      y.regs bShift = w₀ - topBits w₀ n ∧
      y.mem outBase = w₀ ∧ y.mem (outBase + 1) = topBits w₀ n ∧
      (∀ a, a ≠ outBase → a ≠ outBase + 1 → y.mem a = x.mem a) := by
  have hfit_bs : Fits w (outBase + (41 * n + 9)) := hfit_out
  have hfit_6 : Fits w 6 := hfit_bs.of_le (by omega)
  have h1 : ∃ u₁, ExecWithin w
      (ram_exact[
        bZero ← #0; bOne ← #1; bTwo ← #2; bThree ← #3;
        bTmp ← bN + bN; bWork ← bTmp + bN; bWork ← bWork + bWork; bWork ← bWork + bN;
        bWork ← bWork + bWork; bWork ← bWork + bWork; bTmp ← #6; bWork ← bWork + bTmp;
        bWork ← bBase + bWork;
        bMask ← bOne <<< bW0; bMask ← bMask - bOne;
        bTmp ← bW0 - bOne; bSeedMax ← bOne <<< bTmp; bSeedMax ← bSeedMax - bOne;
        bTmp ← bN + bN] : Code .exact rBuild) x u₁ 19 ∧
      u₁.regs bIn = inBase ∧ u₁.regs bN = n ∧ u₁.regs bW0 = w₀ ∧ u₁.regs bBase = outBase ∧
      u₁.regs bZero = 0 ∧ u₁.regs bOne = 1 ∧ u₁.regs bTwo = 2 ∧ u₁.regs bThree = 3 ∧
      u₁.regs bWork = outBase + spaceBound n ∧ u₁.regs bMask = 2 ^ w₀ - 1 ∧
      u₁.regs bSeedMax = 2 ^ (w₀ - 1) - 1 ∧ u₁.regs bTmp = 2 * n ∧ u₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hin, hn, hw0, hbase, Nat.shiftLeft_eq, one_mul]
    exact ⟨by wram_simp [hin], by wram_simp [hn], by wram_simp [hw0], by wram_simp [hbase],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [spaceBound]; omega, by wram_simp, by wram_simp,
      by wram_simp; omega, rfl⟩
  obtain ⟨u₁, hu₁, h1in, h1n, h1w0, h1base, h1z, h1o, h1t, h1th, h1wk, h1mk, h1sm, h1tmp, h1m⟩ := h1
  obtain ⟨u₂, hu₂, h2m, h2w, h2mem, h2r⟩ := clog2CapCode_execWithin hw₀ hw
    (Or.inr (hfit_bs.of_le (by omega))) h1w0 h1tmp h1z h1o
  have hM_le : topBits w₀ n ≤ 4 * n + 1 :=
    Nat.lt_two_pow_self.le.trans (two_pow_topBits_le w₀ n)
  have htop_le : topBits w₀ n ≤ w₀ := topBits_le w₀ n
  have h3 : ∃ y, ExecWithin w
      (ram_exact[
        bTopBits ← bSecBits; bM0 ← bWidth; bShift ← bW0 - bTopBits;
        *bBase ← bW0; bAddr ← bBase + bOne; *bAddr ← bTopBits] : Code .exact rBuild) u₂ y 6 ∧
      y.regs bIn = inBase ∧ y.regs bN = n ∧ y.regs bW0 = w₀ ∧ y.regs bBase = outBase ∧
      y.regs bZero = 0 ∧ y.regs bOne = 1 ∧ y.regs bTwo = 2 ∧ y.regs bThree = 3 ∧
      y.regs bWork = outBase + spaceBound n ∧ y.regs bMask = 2 ^ w₀ - 1 ∧
      y.regs bSeedMax = 2 ^ (w₀ - 1) - 1 ∧ y.regs bTopBits = topBits w₀ n ∧
      y.regs bM0 = 2 ^ topBits w₀ n ∧ y.regs bShift = w₀ - topBits w₀ n ∧
      y.mem outBase = w₀ ∧ y.mem (outBase + 1) = topBits w₀ n ∧
      (∀ a, a ≠ outBase → a ≠ outBase + 1 → y.mem a = x.mem a) := by
    have h2w0 := (h2r bW0 (by decide) (by decide) (by decide)).trans h1w0
    have h2base := (h2r bBase (by decide) (by decide) (by decide)).trans h1base
    have h2o := (h2r bOne (by decide) (by decide) (by decide)).trans h1o
    refine WP.exists_execWithin ?_
    wram_exec [show u₂.regs bSecBits = topBits w₀ n from h2m,
      show u₂.regs bWidth = 2 ^ topBits w₀ n from h2w, h2w0, h2base, h2o]
    exact ⟨by wram_simp [(h2r bIn (by decide) (by decide) (by decide)).trans h1in],
      by wram_simp [(h2r bN (by decide) (by decide) (by decide)).trans h1n],
      by wram_simp [h2w0], by wram_simp [h2base],
      by wram_simp [(h2r bZero (by decide) (by decide) (by decide)).trans h1z],
      by wram_simp [h2o],
      by wram_simp [(h2r bTwo (by decide) (by decide) (by decide)).trans h1t],
      by wram_simp [(h2r bThree (by decide) (by decide) (by decide)).trans h1th],
      by wram_simp [(h2r bWork (by decide) (by decide) (by decide)).trans h1wk],
      by wram_simp [(h2r bMask (by decide) (by decide) (by decide)).trans h1mk],
      by wram_simp [(h2r bSeedMax (by decide) (by decide) (by decide)).trans h1sm],
      by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [show outBase ≠ outBase + 1 by omega], by wram_simp,
      fun a ha0 ha1 => by wram_simp [ha0, ha1, h2mem, h1m]⟩
  obtain ⟨y, hy, hrest⟩ := h3
  have hM_le' : min w₀ (Nat.clog 2 (2 * n)) ≤ 4 * n + 1 := hM_le
  exact ⟨y, (hu₁.seq (hu₂.seq hy)).mono (by omega), hrest⟩

/-! ### Stage 1: Top-level Las Vegas seed search & key scattering (`topLevelPhaseCode`) -/

/-- Single randomized Phase-1 trial: samples a uniform odd multiplier seed `b < 2 ^ (w₀ - 1)`
and runs `countAndCheckCode` to tally buckets and test `∑ b_j² ≤ 4 * n`. -/
private def topTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) countAndCheckCode

/-- Phase 1: repeatedly samples `topSeed` until `∑ b_j² ≤ 4 * n`, writes `topSeed` into
`outBase + 2`, computes bucket prefix sums, and scatters keys into contiguous bucket slices. -/
private def topLevelPhaseCode : Code .exact rBuild :=
  .seq (ram_exact[bOk ← #0])
    (.seq (ram_exact[while bOk = bZero do [ ⟪topTrialCode⟫ ]])
      (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
        (.seq prefixSumsCode scatterKeysCode)))

/-- Shared invariant for Phase-1 states (registers fixed and memory outside `counts` preserved). -/
private structure TopInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀))) (inBase outBase : ℕ)
    (mem₀ : ℕ → ℕ) (u : Data rBuild) : Prop where
  hin : u.regs bIn = inBase
  hn : u.regs bN = keys.length
  hw0 : u.regs bW0 = w₀
  hbase : u.regs bBase = outBase
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  h3 : u.regs bThree = 3
  hwork : u.regs bWork = outBase + spaceBound keys.length
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hseedMax : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1
  htopBits : u.regs bTopBits = topBits w₀ keys.length
  hm0 : u.regs bM0 = 2 ^ topBits w₀ keys.length
  hshift : u.regs bShift = w₀ - topBits w₀ keys.length
  hframe : ∀ a, a < outBase + spaceBound keys.length ∨
    outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length ≤ a → u.mem a = mem₀ a

private theorem TopInv.of_regs {w₀ inBase outBase : ℕ} {keys : List (Fin (2 ^ w₀))}
    {mem₀ : ℕ → ℕ} {z y : Data rBuild} (hz : TopInv keys inBase outBase mem₀ z)
    (hregs : ∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget → r ≠ bOk →
      r ≠ bSeed → y.regs r = z.regs r)
    (hframe : ∀ a, a < outBase + spaceBound keys.length ∨
      outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length ≤ a → y.mem a = mem₀ a) :
    TopInv keys inBase outBase mem₀ y where
  hin := by rw [hregs] <;> first | exact hz.hin | decide
  hn := by rw [hregs] <;> first | exact hz.hn | decide
  hw0 := by rw [hregs] <;> first | exact hz.hw0 | decide
  hbase := by rw [hregs] <;> first | exact hz.hbase | decide
  h0 := by rw [hregs] <;> first | exact hz.h0 | decide
  h1 := by rw [hregs] <;> first | exact hz.h1 | decide
  h2 := by rw [hregs] <;> first | exact hz.h2 | decide
  h3 := by rw [hregs] <;> first | exact hz.h3 | decide
  hwork := by rw [hregs] <;> first | exact hz.hwork | decide
  hmask := by rw [hregs] <;> first | exact hz.hmask | decide
  hseedMax := by rw [hregs] <;> first | exact hz.hseedMax | decide
  htopBits := by rw [hregs] <;> first | exact hz.htopBits | decide
  hm0 := by rw [hregs] <;> first | exact hz.hm0 | decide
  hshift := by rw [hregs] <;> first | exact hz.hshift | decide
  hframe := hframe

private theorem topTrialCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {z : Data rBuild} (hz : TopInv keys inBase outBase mem₀ z) :
    let M₀ := topBits w₀ keys.length
    ∃ μ, ExecCodeDist w topTrialCode z μ (82 * keys.length + 32 : ℕ) ∧
      (∀ y ∈ μ.support, TopInv keys inBase outBase mem₀ y ∧
        (∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget →
          r ≠ bOk → r ≠ bSeed → y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)), y.regs bSeed = seed.val ∧
          (∀ j < 2 ^ M₀, y.mem (outBase + spaceBound keys.length + j) =
            (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
          (y.regs bOk = 1 ↔
            ∑ j : Fin (2 ^ M₀),
              (keys.toFinset.filter fun x => multiplyShift w₀ M₀ seed x = j.val).card ^ 2 ≤
              4 * keys.length)) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := by
  classical
  intro M₀
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hwork_fit : Fits w (outBase + spaceBound keys.length + 2 ^ M₀) :=
    hfit_out.of_le (by unfold buildSpace spaceBound; dsimp only [M₀]; omega)
  have h4n_fit : Fits w (4 * keys.length) := hfit_out.of_le (by unfold buildSpace; omega)
  have hdisj' : inBase + keys.length ≤ outBase + spaceBound keys.length ∨
      outBase + spaceBound keys.length + 2 ^ M₀ ≤ inBase := by
    unfold buildSpace at hdisj; unfold spaceBound; dsimp only [M₀]; omega
  have hdet : ∀ k : Fin (2 ^ (w₀ - 1) - 1 + 1),
      ∃ y, ExecWithin w countAndCheckCode (z.set bSeed k.val) y (82 * keys.length + 31) ∧
        TopInv keys inBase outBase mem₀ y ∧
        (∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget →
          r ≠ bOk → r ≠ bSeed → y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧ y.regs bSeed = (e k).val ∧
        (∀ j < 2 ^ M₀, y.mem (outBase + spaceBound keys.length + j) =
          (keys.filter (fun x => decide (multiplyShift w₀ M₀ (e k) x = j))).length) ∧
        (y.regs bOk = 1 ↔
          ∑ j : Fin (2 ^ M₀),
            (keys.toFinset.filter fun x => multiplyShift w₀ M₀ (e k) x = j.val).card ^ 2 ≤
            4 * keys.length) := fun k => by
    obtain ⟨y, hy, hregs, hcnt, hfr, hok, hbit⟩ := countAndCheckCode_execWithin
      (d := z.set bSeed k.val) hw₀ (topBits_le w₀ _) hw (e k) hnd hfit_in hwork_fit h4n_fit hdisj'
      (fun i hi => (hz.hframe _ (by unfold buildSpace at hdisj; unfold spaceBound; omega)).trans
        (hkeys i hi))
      (by wram_simp [hz.hin]) (by wram_simp [hz.hn]) (by wram_simp [hz.hwork])
      (by wram_simp [hz.hm0]) (by wram_simp [hz.h0]) (by wram_simp [hz.h1])
      (by wram_simp [hz.h2]) (by wram_simp [hz.hmask]) (by wram_simp [hz.hshift])
      (by wram_simp [e]; rfl)
    rw [← Fin.sum_univ_eq_sum_range] at hok
    have hkeep : ∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget →
        r ≠ bOk → r ≠ bSeed → y.regs r = z.regs r := fun r h1 h2 h3 h4 h5 h6 h7 h8 =>
      (hregs r h1 h2 h3 h4 h5 h6 h7).trans (by wram_simp [h8])
    exact ⟨y, hy.mono (by omega),
      hz.of_regs hkeep (fun a ha => (hfr a ha).trans (hz.hframe a ha)), hkeep, hbit,
      (by rw [hregs] <;> first | (wram_simp [e]; rfl) | decide), hcnt, hok⟩
  choose f hf_exec hf_inv hf_keep hf_bit hf_seed hf_cnt hf_ok using hdet
  refine ⟨(ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f,
    execCodeDist_rand_seed_seq hw₀ hw countAndCheckCode hz.hseedMax f hf_exec,
    fun y hy => by
      supp_cases hy with ⟨k, rfl⟩
      exact ⟨hf_inv k, hf_keep k, hf_bit k, e k, hf_seed k, hf_cnt k, hf_ok k⟩, ?_⟩
  have hbad := toOuterMeasure_bad_topSeed_canonical_le (S := keys.toFinset) hw₀
    (List.toFinset_card_le keys)
  rw [List.toFinset_card_of_nodup hnd] at hbad
  exact half_le_toOuterMeasure_map_of_bad_le_half hbad fun k hnotbad => by
    have h1 := (hf_ok k).mpr (by simpa [Set.mem_ofPred_eq, not_lt, e] using hnotbad)
    simp [Cond.Holds, (hf_inv k).h0, h1]

/-- Deterministic post-loop stage of Phase 1: write `topSeed`, compute prefix sums, and scatter
`keys` into contiguous bucket slices (`≤ 60 * n + 23` instructions). -/
private theorem topLevelPhase_post {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))}
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {u : Data rBuild} (huI : TopInv keys inBase outBase mem₀ u)
    {seed : Fin (2 ^ (w₀ - 1))} (hsd : u.regs bSeed = seed.val)
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
      u.mem (outBase + spaceBound keys.length + j) =
        (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) seed k = j))).length) :
    let M₀ := topBits w₀ keys.length
    let m₀ := 2 ^ M₀
    let wb := outBase + spaceBound keys.length
    ∃ y, ExecWithin w
        (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
          (.seq prefixSumsCode scatterKeysCode)) u y (60 * keys.length + 23) ∧
      (∀ r, r ≠ bAddr → r ≠ bStart → r ≠ bJ → r ≠ bTmp → r ≠ bSecBits → r ≠ bWidth →
        r ≠ bI → r ≠ bKey → y.regs r = u.regs r) ∧
      y.mem (outBase + 2) = seed.val ∧
      (∀ j < m₀, y.mem (wb + j) =
        (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = j))).length) ∧
      (∀ j < m₀, y.mem (wb + m₀ + j) = ∑ t ∈ Finset.range j,
        (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = t))).length) ∧
      (∀ j < m₀, ∀ k (hk : k < (keys.filter
          (fun z => decide (multiplyShift w₀ M₀ seed z = j))).length),
        y.mem (wb + 3 * m₀ + (∑ t ∈ Finset.range j,
          (keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = t))).length) + k) =
          ((keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = j)))[k]'hk).val) ∧
      (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  intro M₀ m₀ wb
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hwr : ∃ u₁, ExecWithin w
      (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed] : Code .exact rBuild) u u₁ 2 ∧
      u₁.mem = Function.update u.mem (outBase + 2) seed.val ∧
      (∀ r, r ≠ bAddr → u₁.regs r = u.regs r) := by
    have : Fits w (outBase + 2) := hfit_out.of_le (by unfold buildSpace; omega)
    refine WP.exists_execWithin ?_; wram_exec [huI.hbase, huI.h2, hsd]
    exact ⟨rfl, fun r hr => by wram_simp [hr]⟩
  obtain ⟨u₁, hu₁, hu1m, hu1r⟩ := hwr
  have hsum_eq : ∑ j ∈ Finset.range m₀,
      (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = j))).length = keys.length :=
    sum_filter_length_range keys (multiplyShift w₀ M₀ seed) fun k _ =>
      multiplyShift_lt (topBits_le w₀ _) seed k
  obtain ⟨u₂, hu₂, hu2r, hu2st, hu2cu, hu2fr⟩ := prefixSumsCode_execWithin
    (hfit_out.of_le (by unfold buildSpace spaceBound; dsimp only [m₀, M₀]; omega))
    (hfit_out.of_le (by unfold buildSpace; omega))
    (fun j => (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = j))).length)
    hsum_eq.le
    (fun j hj => by
      rw [hu1m, Function.update_of_ne (by unfold spaceBound; omega)]; exact hcnt j hj)
    ((hu1r bWork (by decide)).trans huI.hwork) ((hu1r bM0 (by decide)).trans huI.hm0)
    ((hu1r bOne (by decide)).trans huI.h1)
  have hkeep2 : ∀ r, r ≠ bAddr → r ≠ bStart → r ≠ bJ → r ≠ bTmp → u₂.regs r = u.regs r :=
    fun r h1 h2 h3 h4 => (hu2r r h2 h3 h1 h4).trans (hu1r r h1)
  obtain ⟨y, hy, hyr, hysc, hyfr⟩ := scatterKeysCode_execWithin hw₀ (topBits_le w₀ _) hw seed keys
    hfit_in (hfit_out.of_le (by unfold buildSpace spaceBound; omega))
    (by unfold buildSpace at hdisj; unfold spaceBound; omega)
    (fun i hi => by
      rw [hu2fr _ (by unfold buildSpace at hdisj; unfold spaceBound; dsimp only [m₀, M₀]; omega),
        hu1m, Function.update_of_ne (by unfold buildSpace at hdisj; omega),
        huI.hframe _ (by unfold buildSpace at hdisj; unfold spaceBound; omega)]
      exact hkeys i hi)
    hu2cu
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hin)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hn)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hwork)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hm0)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.h1)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.h2)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hmask)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans huI.hshift)
    ((hkeep2 _ (by decide) (by decide) (by decide) (by decide)).trans hsd)
  refine ⟨y, (hu₁.seq (hu₂.seq hy)).mono (by dsimp only [m₀, M₀]; omega),
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => (hyr r h5 h6 h7 h1 h8 h4 h2).trans (hkeep2 r h1 h2 h3 h4),
    by rw [hyfr _ (by unfold spaceBound; omega), hu2fr _ (by unfold spaceBound; omega),
        hu1m, Function.update_self],
    fun j hj => by
      have hj' : j < 2 ^ topBits w₀ keys.length := hj
      rw [hyfr _ (by dsimp only [wb]; omega), hu2fr _ (by dsimp only [wb, m₀, M₀]; omega), hu1m,
        Function.update_of_ne (by dsimp only [wb]; unfold spaceBound; omega)]; exact hcnt j hj,
    fun j hj => by
      have hj' : j < 2 ^ topBits w₀ keys.length := hj
      rw [hyfr _ (by dsimp only [wb, m₀, M₀]; omega)]; exact hu2st j hj,
    hysc,
    fun a ha2 ha => by
      dsimp only [wb, m₀, M₀] at ha
      rw [hyfr a (by omega), hu2fr a (by dsimp only [m₀, M₀]; omega), hu1m,
        Function.update_of_ne ha2, huI.hframe a (by omega)]⟩

/-- Phase-1 `ExecCodeDist` certificate (`≤ 224 * n + 94` expected instructions). -/
private theorem topLevelPhaseCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {x : Data rBuild} (hx : TopInv keys inBase outBase mem₀ x) :
    let M₀ := topBits w₀ keys.length
    let m₀ := 2 ^ M₀
    let wb := outBase + spaceBound keys.length
    ∃ μ, ExecCodeDist w topLevelPhaseCode x μ (224 * keys.length + 94 : ℕ) ∧
      ∀ y ∈ μ.support,
        (∀ r, r ≠ bAddr → r ≠ bStart → r ≠ bJ → r ≠ bTmp → r ≠ bSecBits → r ≠ bWidth →
          r ≠ bI → r ≠ bKey → r ≠ bTarget → r ≠ bOk → r ≠ bSeed → y.regs r = x.regs r) ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)),
          y.mem (outBase + 2) = seed.val ∧
          (∑ j : Fin m₀,
            (keys.toFinset.filter fun k => multiplyShift w₀ M₀ seed k = j.val).card ^ 2 ≤
            4 * keys.length) ∧
          (∀ j < m₀, y.mem (wb + j) =
            (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = j))).length) ∧
          (∀ j < m₀, y.mem (wb + m₀ + j) = ∑ t ∈ Finset.range j,
            (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = t))).length) ∧
          (∀ j < m₀, ∀ k (hk : k < (keys.filter
              (fun z => decide (multiplyShift w₀ M₀ seed z = j))).length),
            y.mem (wb + 3 * m₀ + (∑ t ∈ Finset.range j,
              (keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = t))).length) + k) =
              ((keys.filter (fun z => decide (multiplyShift w₀ M₀ seed z = j)))[k]'hk).val) ∧
          (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  classical
  intro M₀ m₀ wb
  let I : Data rBuild → Prop := fun u => TopInv keys inBase outBase mem₀ u ∧
    ∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget → r ≠ bOk →
      r ≠ bSeed → u.regs r = x.regs r
  let Q : Data rBuild → Prop := fun y => I y ∧ ∃ seed : Fin (2 ^ (w₀ - 1)),
    y.regs bSeed = seed.val ∧
    (∀ j < m₀, y.mem (wb + j) =
      (keys.filter (fun k => decide (multiplyShift w₀ M₀ seed k = j))).length) ∧
    (∑ j : Fin m₀, (keys.toFinset.filter fun k => multiplyShift w₀ M₀ seed k = j.val).card ^ 2 ≤
      4 * keys.length)
  choose! μ_body h_dist h_supp h_half using fun z (hz : I z) =>
    topTrialCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hkeys hz.1
  have hinit : ExecCodeDist w (ram_exact[bOk ← #0] : Code .exact rBuild) x
      (PMF.pure (x.set bOk 0)) 1 :=
    (ExecCodeDist.of_exec (Exec.const (fits_zero w))).mono (by simp)
  have hx0_inv : I (x.set bOk 0) :=
    ⟨hx.of_regs (fun r _ _ _ _ _ _ h7 _ => by wram_simp [h7]) hx.hframe,
     fun r _ _ _ _ _ _ h7 _ => by wram_simp [h7]⟩
  have hinv_step : ∀ z, I z → (Cond.eq bOk bZero).Holds z →
      ∀ y ∈ (μ_body z).support, LoopStateInv (.eq bOk bZero) I Q y := fun z hz _ y hy => by
    obtain ⟨hyI, hykeep, hybit, seed, hsd, hcnt, hok⟩ := h_supp z hz y hy
    have hyr : ∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget →
        r ≠ bOk → r ≠ bSeed → y.regs r = x.regs r := fun r h1 h2 h3 h4 h5 h6 h7 h8 =>
      (hykeep r h1 h2 h3 h4 h5 h6 h7 h8).trans (hz.2 r h1 h2 h3 h4 h5 h6 h7 h8)
    rcases hybit with h0' | h1'
    · exact Or.inl ⟨by simp [Cond.Holds, hyI.h0, h0'], hyI, hyr⟩
    · exact Or.inr ⟨by simp [Cond.Holds, hyI.h0, h1'], ⟨hyI, hyr⟩, seed, hsd, hcnt, hok.mp h1'⟩
  have hloop := ExecCodeDist.loop_geometric I Q (p_exit := 2⁻¹) (by norm_num) (by norm_num)
    (μ_body := μ_body) (T_body := fun _ => ((82 * keys.length + 32 : ℕ) : ℝ≥0∞))
    (B_body := ((82 * keys.length + 32 : ℕ) : ℝ≥0∞))
    (fun z hz _ => h_dist z hz) (fun _ _ _ => le_rfl) hinv_step (fun z hz _ => h_half z hz)
    (Or.inl ⟨by wram_simp [Cond.Holds, hx.h0], hx0_inv⟩)
  have hq : ∀ u ∈ (loopExitPMF (.eq bOk bZero) μ_body (x.set bOk 0)).support, Q u := fun u hu =>
    (mem_support_loopExitPMF (by norm_num) (by norm_num) hinv_step (fun z hz _ => h_half z hz)
      (Or.inl ⟨by wram_simp [Cond.Holds, hx.h0], hx0_inv⟩) hu).1.2
  choose! seed hsd hcnt hsq using fun u (hu : u ∈ (loopExitPMF
      (.eq bOk bZero) μ_body (x.set bOk 0)).support) => (hq u hu).2
  choose! g hg_exec hg_r hg_2 hg_c hg_st hg_sc hg_fr using fun u (hu : u ∈ (loopExitPMF
      (.eq bOk bZero) μ_body (x.set bOk 0)).support) =>
    topLevelPhase_post hw₀ hw hfit_in hfit_out hdisj hkeys (hq u hu).1.1 (hsd u hu) (hcnt u hu)
  have hrest := ExecCodeDist.seq_const hloop
    (μ₂ := fun u => PMF.pure (g u)) (T₂ := fun _ => ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
    (B₂ := ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
    (fun u hu => ExecCodeDist.of_execWithin (hg_exec u hu)) (fun _ _ => le_rfl)
  refine ⟨(loopExitPMF (.eq bOk bZero) μ_body (x.set bOk 0)).bind (fun u => PMF.pure (g u)),
    (hinit.seq_pure hrest).mono (by rw [div_inv_two_eq_two_mul]; push_cast; ring_nf; exact le_rfl),
    fun y hy => by
      supp_cases hy with ⟨u, hu, rfl⟩
      exact ⟨fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
          (hg_r u hu r h1 h2 h3 h4 h5 h6 h7 h8).trans
            ((hq u hu).1.2 r h7 h3 h1 h8 h4 h9 h10 h11),
        seed u, hg_2 u hu, hsq u hu, hg_c u hu, hg_st u hu, hg_sc u hu, hg_fr u hu⟩⟩

/-! ### Stage 2: Per-bucket secondary Las Vegas construction (`buildBucketsCode`) -/

/-- Single randomized secondary trial for bucket `j`: samples `bSeed < 2 ^ (w₀ - 1)` and runs
`secTryInsertCode`. -/
private def secTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) secTryInsertCode

/-- Process one bucket `j`: writes `[0, 0, 0]` if empty, otherwise computes `M_j = secBits w₀ b_j`
and `w_j = 2 ^ M_j`, retries `secTrialCode` until collision-free, writes `[relOff, M_j, secSeed_j]`
to bucket header `j`, and advances `bRelOff += w_j`. -/
private def buildOneBucketCode : Code .exact rBuild :=
  .seq (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr])
    (.branch (.eq bTarget bZero)
      (ram_exact[
        bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
        *bAddr ← bZero; bAddr ← bAddr + bOne; *bAddr ← bZero;
        bAddr ← bAddr + bOne; *bAddr ← bZero])
      (.seq
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0])))
        (.seq (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]])
          (ram_exact[
            bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree;
            bAddr ← bAddr + bTmp;
            *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
            bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth]))))

/-- Phase 2: iterate `j = 0 .. m₀ - 1`, constructing every bucket header and secondary slot block.
-/
private def buildBucketsCode : Code .exact rBuild :=
  .seq (ram_exact[
    bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0; bRelOff ← bRelOff + bThree; bJ ← #0])
    (.loop (.lt bJ bM0) (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])))

private theorem secTrialCode_execCodeDist {w w₀ outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup) (hne : L.length ≠ 0)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ secBits w₀ L.length))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨
      outBase + relOff + 2 ^ secBits w₀ L.length ≤ sliceBase)
    {mem₀ : ℕ → ℕ}
    (hslice : ∀ k (hk : k < L.length), mem₀ (sliceBase + k) = L[k].val)
    {z : Data rBuild}
    (hbase : z.regs bBase = outBase) (hrel : z.regs bRelOff = relOff)
    (hstart : z.regs bStart = sliceBase) (htarg : z.regs bTarget = L.length)
    (hwidth : z.regs bWidth = 2 ^ secBits w₀ L.length)
    (h0 : z.regs bZero = 0) (h1 : z.regs bOne = 1) (h2 : z.regs bTwo = 2)
    (hmask : z.regs bMask = 2 ^ w₀ - 1) (hshift : z.regs bShift = w₀ - secBits w₀ L.length)
    (hsm : z.regs bSeedMax = 2 ^ (w₀ - 1) - 1)
    (hfr0 : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ secBits w₀ L.length ≤ a →
      z.mem a = mem₀ a) :
    let M := secBits w₀ L.length
    ∃ μ, ExecCodeDist w secTrialCode z μ (21 * 2 ^ M + 10 : ℕ) ∧
      (∀ y ∈ μ.support,
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → y.mem a = mem₀ a) ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)), y.regs bSeed = seed.val ∧
          (y.regs bOk = 1 →
            Set.InjOn (multiplyShift w₀ M seed) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
            ∀ s < 2 ^ M,
              (y.mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M seed x ≠ s) ∧
              (∀ x ∈ L, multiplyShift w₀ M seed x = s →
                y.mem (outBase + relOff + s) = x.val + 1))) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := by
  classical
  intro M
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hL_le : L.length ≤ 2 ^ M := by
    simpa only [hcard] using card_le_two_pow_secBits (B := L.toFinset) (by omega)
  have hdet : ∀ k : Fin (2 ^ (w₀ - 1) - 1 + 1),
      ∃ y, ExecWithin w secTryInsertCode (z.set bSeed k.val) y (21 * 2 ^ M + 9) ∧
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          y.regs r = z.regs r) ∧
        (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧ y.regs bSeed = (e k).val ∧
        (y.regs bOk = 1 ↔ Set.InjOn (multiplyShift w₀ M (e k)) (L.toFinset : Set (Fin (2 ^ w₀)))) ∧
        (y.regs bOk = 1 → ∀ s < 2 ^ M,
          (y.mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M (e k) x ≠ s) ∧
          (∀ x ∈ L, multiplyShift w₀ M (e k) x = s → y.mem (outBase + relOff + s) = x.val + 1)) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → y.mem a = mem₀ a) := fun k => by
    obtain ⟨y, hy, hregs, hok, hbit, hsl, hfr⟩ := secTryInsertCode_execWithin
      (d := z.set bSeed k.val) hw₀ (secBits_le w₀ _) hw (e k) hnd hfit_blk hfit_slice hdisj
      (fun i hi => (hfr0 _ (by omega)).trans (hslice i hi))
      (by wram_simp [hbase]) (by wram_simp [hrel]) (by wram_simp [hstart])
      (by wram_simp [htarg]) (by wram_simp [hwidth]) (by wram_simp [h0]) (by wram_simp [h1])
      (by wram_simp [h2]) (by wram_simp [hmask]) (by wram_simp [hshift]) (by wram_simp [e]; rfl)
    refine ⟨y, hy.mono (by dsimp only [M] at hL_le ⊢; omega),
      fun r h1' h2' h3' h4' h5' h6' =>
        (hregs r h1' h2' h3' h4' h5').trans (by wram_simp [h6']),
      hbit, (by rw [hregs] <;> first | (wram_simp [e]; rfl) | decide),
      hok, hsl, fun a ha => (hfr a ha).trans (hfr0 a ha)⟩
  choose f hf_exec hf_regs hf_bit hf_seed hf_ok hf_sl hf_fr using hdet
  refine ⟨(ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map f,
    execCodeDist_rand_seed_seq hw₀ hw secTryInsertCode hsm f hf_exec,
    fun y hy => by
      supp_cases hy with ⟨k, rfl⟩
      exact ⟨hf_regs k, hf_bit k, hf_fr k, e k, hf_seed k,
        fun h1' => ⟨(hf_ok k).mp h1', hf_sl k h1'⟩⟩, ?_⟩
  have hbad := toOuterMeasure_bad_secSeed_le hw₀ L.toFinset
  rw [hcard] at hbad
  exact half_le_toOuterMeasure_map_of_bad_le_half hbad fun k hnotbad => by
    have hinj : Set.InjOn (multiplyShift w₀ M (e k)) (L.toFinset : Set (Fin (2 ^ w₀))) := by
      simpa [Set.mem_ofPred_eq, e] using hnotbad
    have h1' := (hf_ok k).mpr hinj
    have h0' : (f k).regs bZero = 0 := by rw [hf_regs k] <;> first | exact h0 | decide
    simp [Cond.Holds, h0', h1']

/-- Canonical table constructed from `topSeed` and a per-bucket seed assignment `secSeeds`. -/
private abbrev canonicalTable {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) : Table w₀ where
  topBits := topBits w₀ keys.length
  topBits_le := topBits_le w₀ keys.length
  topSeed := topSeed
  secBits k := secBits w₀
    ((keys.filter
      (fun x => decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed x = k.val))).length)
  secBits_le _ := secBits_le w₀ _
  secSeed := secSeeds

private theorem canonicalTable_bucket_card {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (k : Fin (2 ^ topBits w₀ keys.length)) :
    ((canonicalTable keys topSeed secSeeds).bucket keys k).card =
      (keys.filter (fun x =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed x = k.val))).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1; ext x; simp [canonicalTable, Table.mem_bucket, Table.topHash, Fin.ext_iff]

private theorem canonicalTable_width_eq_of_ne {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (j : Fin (2 ^ topBits w₀ keys.length))
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val))).length ≠ 0) :
    (canonicalTable keys topSeed secSeeds).width keys j =
      2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val))).length := by
  unfold Table.width; rw [canonicalTable_bucket_card hnd, ite_eq_right hne]

private theorem canonicalTable_sum_width_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) :
    ∑ k : Fin (2 ^ topBits w₀ keys.length), (canonicalTable keys topSeed secSeeds).width keys k ≤
      16 * keys.length := by
  have hle1 : ∑ k : Fin (2 ^ topBits w₀ keys.length),
      (canonicalTable keys topSeed secSeeds).width keys k ≤
      4 * ∑ k : Fin (2 ^ topBits w₀ keys.length),
        ((canonicalTable keys topSeed secSeeds).bucket keys k).card ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := canonicalTable_bucket_card hnd topSeed secSeeds k
    unfold Table.width; split_ifs with hk0
    · exact Nat.zero_le _
    · rw [hc] at hk0 ⊢; exact two_pow_secBits_le hk0
  have hsq_eq : ∑ k : Fin (2 ^ topBits w₀ keys.length),
      ((canonicalTable keys topSeed secSeeds).bucket keys k).card ^ 2 ≤ 4 * keys.length := by
    refine le_trans (le_of_eq ?_) hsq
    refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (congrArg Finset.card ?_)
    ext x; rw [Table.mem_bucket]; simp [canonicalTable, Table.topHash, Fin.ext_iff]
  omega

/-- Phase-2 outer loop invariant at bucket index `j ≤ 2 ^ topBits w₀ n`. -/
private structure BucketInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (inBase outBase : ℕ) (mem₁ : ℕ → ℕ)
    (u : Data rBuild) : Prop where
  hin : u.regs bIn = inBase
  hn : u.regs bN = keys.length
  hw0 : u.regs bW0 = w₀
  hbase : u.regs bBase = outBase
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  h3 : u.regs bThree = 3
  hwork : u.regs bWork = outBase + spaceBound keys.length
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hseedMax : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1
  htopBits : u.regs bTopBits = topBits w₀ keys.length
  hm0 : u.regs bM0 = 2 ^ topBits w₀ keys.length
  hj_le : u.regs bJ ≤ 2 ^ topBits w₀ keys.length
  hglob : u.mem outBase = w₀ ∧ u.mem (outBase + 1) = topBits w₀ keys.length ∧
    u.mem (outBase + 2) = topSeed.val
  hframe : ∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → u.mem a = mem₁ a
  htable : ∃ secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)),
    let M₀ := topBits w₀ keys.length
    let T := canonicalTable keys topSeed secSeeds
    u.regs bRelOff = headerSize M₀ +
      ∑ k : Fin (2 ^ M₀) with k.val < u.regs bJ, T.width keys k ∧
    (∀ k : Fin (2 ^ M₀), k.val < u.regs bJ →
      Set.InjOn (T.secHash k) (T.bucket keys k) ∧
      u.mem (outBase + 3 + 3 * k.val) = T.wordAt keys (3 + 3 * k.val) ∧
      u.mem (outBase + 3 + 3 * k.val + 1) = T.wordAt keys (3 + 3 * k.val + 1) ∧
      u.mem (outBase + 3 + 3 * k.val + 2) = T.wordAt keys (3 + 3 * k.val + 2) ∧
      ∀ s < T.width keys k,
        u.mem (outBase + T.relOffset keys k + s) = T.wordAt keys (T.relOffset keys k + s))

private theorem BucketInv.of_regs {w₀ inBase outBase : ℕ} {keys : List (Fin (2 ^ w₀))}
    {topSeed : Fin (2 ^ (w₀ - 1))} {mem₁ : ℕ → ℕ} {u v : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hregs : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
      r ≠ bTarget → r ≠ bStart → r ≠ bSecBits → r ≠ bWidth → r ≠ bShift →
      r ≠ bRelOff → r ≠ bJ → v.regs r = u.regs r)
    (hj_le : v.regs bJ ≤ 2 ^ topBits w₀ keys.length)
    (hglob : v.mem outBase = w₀ ∧ v.mem (outBase + 1) = topBits w₀ keys.length ∧
      v.mem (outBase + 2) = topSeed.val)
    (hframe : ∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → v.mem a = mem₁ a)
    (htable : ∃ secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)),
      let M₀ := topBits w₀ keys.length
      let T := canonicalTable keys topSeed secSeeds
      v.regs bRelOff = headerSize M₀ +
        ∑ k : Fin (2 ^ M₀) with k.val < v.regs bJ, T.width keys k ∧
      (∀ k : Fin (2 ^ M₀), k.val < v.regs bJ →
        Set.InjOn (T.secHash k) (T.bucket keys k) ∧
        v.mem (outBase + 3 + 3 * k.val) = T.wordAt keys (3 + 3 * k.val) ∧
        v.mem (outBase + 3 + 3 * k.val + 1) = T.wordAt keys (3 + 3 * k.val + 1) ∧
        v.mem (outBase + 3 + 3 * k.val + 2) = T.wordAt keys (3 + 3 * k.val + 2) ∧
        ∀ s < T.width keys k,
          v.mem (outBase + T.relOffset keys k + s) = T.wordAt keys (T.relOffset keys k + s))) :
    BucketInv keys topSeed inBase outBase mem₁ v where
  hin := by rw [hregs] <;> first | exact hu.hin | decide
  hn := by rw [hregs] <;> first | exact hu.hn | decide
  hw0 := by rw [hregs] <;> first | exact hu.hw0 | decide
  hbase := by rw [hregs] <;> first | exact hu.hbase | decide
  h0 := by rw [hregs] <;> first | exact hu.h0 | decide
  h1 := by rw [hregs] <;> first | exact hu.h1 | decide
  h2 := by rw [hregs] <;> first | exact hu.h2 | decide
  h3 := by rw [hregs] <;> first | exact hu.h3 | decide
  hwork := by rw [hregs] <;> first | exact hu.hwork | decide
  hmask := by rw [hregs] <;> first | exact hu.hmask | decide
  hseedMax := by rw [hregs] <;> first | exact hu.hseedMax | decide
  htopBits := by rw [hregs] <;> first | exact hu.htopBits | decide
  hm0 := by rw [hregs] <;> first | exact hu.hm0 | decide
  hj_le := hj_le
  hglob := hglob
  hframe := hframe
  htable := htable

private theorem BucketInv.relOffset_add_width_le {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    {mem₁ : ℕ → ℕ} {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≠ 0) :
    u.regs bRelOff + 2 ^ secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≤
      spaceBound keys.length := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  obtain ⟨secSeeds, hrel, _⟩ := hu.htable
  let T₀ := canonicalTable keys topSeed secSeeds
  have hrel_eq : u.regs bRelOff = T₀.relOffset keys jFin :=
    hrel.trans (relOffset_eq_headerSize_add_sum_lt T₀ keys jFin).symm
  have hwj_eq := canonicalTable_width_eq_of_ne hnd topSeed secSeeds jFin hne
  have hws_le : T₀.wordSize keys ≤ spaceBound keys.length := by
    have hsw : ∑ k : Fin (2 ^ T₀.topBits), T₀.width keys k ≤ 16 * keys.length :=
      canonicalTable_sum_width_le hnd hsq secSeeds
    have htop : 2 ^ T₀.topBits ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
    unfold Table.wordSize headerSize spaceBound; omega
  rw [hrel_eq, ← hwj_eq]; exact (T₀.relOffset_add_width_le_wordSize keys jFin).trans hws_le

private theorem BucketInv.to_table {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    {mem₁ : ℕ → ℕ} {y : Data rBuild} (hy : BucketInv keys topSeed inBase outBase mem₁ y)
    (hyj : y.regs bJ = 2 ^ topBits w₀ keys.length) :
    ∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
      T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem := by
  obtain ⟨secSeeds, _, hprev⟩ := hy.htable
  let T := canonicalTable keys topSeed secSeeds
  have hvalid : T.Valid keys :=
    { topBuckets_le := two_pow_topBits_le w₀ keys.length
      sum_sq_le := by
        refine le_trans (le_of_eq ?_) hsq
        refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (congrArg Finset.card ?_)
        ext z; rw [Table.mem_bucket]; simp [T, canonicalTable, Table.topHash, Fin.ext_iff]
      secWidth_le := fun k hk => by
        have hc := canonicalTable_bucket_card hnd topSeed secSeeds k
        dsimp only [T] at hk ⊢; rw [hc] at hk ⊢; exact two_pow_secBits_le hk
      secondaryInjective := fun k => (hprev k (by rw [hyj]; exact k.isLt)).1 }
  exact ⟨T, hvalid, rfl, T.wordSize_le_of_valid hvalid,
    storedAt_of_parts T keys hy.hglob.1 hy.hglob.2.1 hy.hglob.2.2
      (fun k => let h := hprev k (by rw [hyj]; exact k.isLt); ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun k s hs => (hprev k (by rw [hyj]; exact k.isLt)).2.2.2.2 s hs)⟩

private theorem buildOneBucket_empty_step {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length, mem₁ (outBase + spaceBound keys.length + j) =
      (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j))).length)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hempty : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length = 0) :
    ∃ v, ExecWithin w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u v 13 ∧
      v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hmem_cnt : u.mem (outBase + spaceBound keys.length + u.regs bJ) = 0 := by
    rw [hu.hframe _ (by omega), hcnt _ hlt, hempty]
  have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) :=
    hfit_out.of_le (by unfold buildSpace spaceBound; omega)
  have hhdr_fit : Fits w (outBase + 3 + 3 * u.regs bJ + 2) :=
    hfit_out.of_le (by unfold buildSpace; omega)
  have hstep : ∃ v, ExecWithin w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u v 13 ∧
      v.regs bJ = u.regs bJ + 1 ∧
      (∀ r, r ≠ bAddr → r ≠ bTarget → r ≠ bTmp → r ≠ bJ → v.regs r = u.regs r) ∧
      v.mem = Function.update (Function.update (Function.update u.mem
        (outBase + 3 + 3 * u.regs bJ) 0) (outBase + 3 + 3 * u.regs bJ + 1) 0)
        (outBase + 3 + 3 * u.regs bJ + 2) 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [buildOneBucketCode, hu.hwork, hmem_cnt, hu.h0, hu.hbase, hu.h3, hu.h1,
      show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
      show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
    exact ⟨by wram_simp, fun r h1' h2' h3' h4' => by wram_simp [h1', h2', h3', h4'], rfl⟩
  obtain ⟨v, hv, hvj, hvr, hvm⟩ := hstep
  obtain ⟨secSeeds, hrel, hprev⟩ := hu.htable
  have hcard0 : ((canonicalTable keys topSeed secSeeds).bucket keys jFin).card = 0 := by
    rw [canonicalTable_bucket_card hnd]; exact hempty
  have hw0_j : (canonicalTable keys topSeed secSeeds).width keys jFin = 0 := by
    simp [Table.width, hcard0]
  have hup_out : ∀ a, a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a →
      v.mem a = u.mem a := fun a ha => by
    rw [hvm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hhdr_lt : 3 + 3 * u.regs bJ + 2 < headerSize (topBits w₀ keys.length) := by
    unfold headerSize; omega
  have hsp : outBase + 3 + 3 * u.regs bJ + 2 < outBase + spaceBound keys.length := by
    unfold spaceBound; omega
  refine ⟨v, hv, hvj, hu.of_regs (fun r _ h2 _ h4 _ _ h7 _ _ _ _ _ h13 => hvr r h4 h7 h2 h13)
    (by omega)
    ⟨(hup_out _ (by omega)).trans hu.hglob.1, (hup_out _ (by omega)).trans hu.hglob.2.1,
      (hup_out _ (by omega)).trans hu.hglob.2.2⟩
    (fun a ha => (hup_out a (by omega)).trans (hu.hframe a ha))
    ⟨secSeeds, by rw [hvr bRelOff (by decide) (by decide) (by decide) (by decide), hvj,
        sum_filter_lt_succ _ jFin, hw0_j, add_zero]; exact hrel, fun k hk => by
      rw [hvj] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
      · obtain ⟨hinj, hp0, hp1, hp2, hps⟩ := hprev k hklt
        have hrel_k : headerSize (topBits w₀ keys.length) ≤
            (canonicalTable keys topSeed secSeeds).relOffset keys k :=
          (canonicalTable keys topSeed secSeeds).headerSize_le_relOffset keys k
        exact ⟨hinj, (hup_out _ (by omega)).trans hp0, (hup_out _ (by omega)).trans hp1,
          (hup_out _ (by omega)).trans hp2, fun s hs => (hup_out _ (by omega)).trans (hps s hs)⟩
      · obtain rfl : k = jFin := Fin.ext hkeq
        exact ⟨fun x hx => absurd (Finset.card_pos.mpr ⟨x, hx⟩) (by omega),
          by rw [hvm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self, Table.wordAt_bucket_relOffset, ite_eq_left hcard0],
          by rw [hvm, Function.update_of_ne (by omega), Function.update_self,
              Table.wordAt_bucket_secBits, ite_eq_left hcard0],
          by rw [hvm, Function.update_self, Table.wordAt_bucket_secSeed, ite_eq_left hcard0],
          fun s hs => by rw [hw0_j] at hs; omega⟩⟩⟩

private theorem wordAt_slot_congr_update_secSeed {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    {k : Fin (2 ^ topBits w₀ keys.length)} (hkne : k ≠ jFin) {s : ℕ}
    (hs : s < (canonicalTable keys topSeed secSeeds).width keys k) :
    (canonicalTable keys topSeed (Function.update secSeeds jFin sd)).wordAt keys
        ((canonicalTable keys topSeed secSeeds).relOffset keys k + s) =
      (canonicalTable keys topSeed secSeeds).wordAt keys
        ((canonicalTable keys topSeed secSeeds).relOffset keys k + s) := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hrel_k : headerSize T₀.topBits ≤ T₀.relOffset keys k := T₀.headerSize_le_relOffset keys k
  have hoff0 : headerSize T₀.topBits ≤ T₀.relOffset keys k + s :=
    hrel_k.trans (Nat.le_add_right _ _)
  have hoff1 : headerSize T₁.topBits ≤ T₀.relOffset keys k + s := hoff0
  change T₁.wordAt keys (T₀.relOffset keys k + s) = T₀.wordAt keys (T₀.relOffset keys k + s)
  rw [T₁.wordAt_of_headerSize_le hoff1, T₀.wordAt_of_headerSize_le hoff0]
  congr 1; refine List.find?_congr rfl fun x hx => ?_
  by_cases hxk : T₀.topHash x = k
  · have hsec_eq : Function.update secSeeds jFin sd k = secSeeds k :=
      Function.update_of_ne hkne sd secSeeds
    have hslot : T₁.relSlot keys x = T₀.relSlot keys x := by
      have hxk1 : T₁.topHash x = k := hxk
      simp only [Table.relSlot, hxk, hxk1, Table.secHash]
      exact congrArg₂ (· + ·) rfl (by dsimp only [T₁, T₀, canonicalTable]; rw [hsec_eq])
    simp only [hslot]
  · have hne0 := relSlot_ne_of_topHash_ne T₀ hx hs hxk
    have hne1 : T₁.relSlot keys x ≠ T₀.relOffset keys k + s :=
      relSlot_ne_of_topHash_ne T₁ hx (show s < T₁.width keys k from hs)
        (show T₁.topHash x ≠ k from hxk)
    simp [hne0, hne1]

private theorem bucket_prev_preserved_of_update {w₀ outBase : ℕ}
    (keys : List (Fin (2 ^ w₀))) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    {mem_u mem_v : ℕ → ℕ}
    (hpres : ∀ a, a < outBase + (canonicalTable keys topSeed secSeeds).relOffset keys jFin →
      (a < outBase + 3 + 3 * jFin.val ∨ outBase + 3 + 3 * jFin.val + 2 < a) →
      mem_v a = mem_u a)
    {k : Fin (2 ^ topBits w₀ keys.length)} (hklt : k.val < jFin.val)
    (hp : Set.InjOn ((canonicalTable keys topSeed secSeeds).secHash k)
        ((canonicalTable keys topSeed secSeeds).bucket keys k) ∧
      mem_u (outBase + 3 + 3 * k.val) =
        (canonicalTable keys topSeed secSeeds).wordAt keys (3 + 3 * k.val) ∧
      mem_u (outBase + 3 + 3 * k.val + 1) =
        (canonicalTable keys topSeed secSeeds).wordAt keys (3 + 3 * k.val + 1) ∧
      mem_u (outBase + 3 + 3 * k.val + 2) =
        (canonicalTable keys topSeed secSeeds).wordAt keys (3 + 3 * k.val + 2) ∧
      ∀ s < (canonicalTable keys topSeed secSeeds).width keys k,
        mem_u (outBase + (canonicalTable keys topSeed secSeeds).relOffset keys k + s) =
          (canonicalTable keys topSeed secSeeds).wordAt keys
            ((canonicalTable keys topSeed secSeeds).relOffset keys k + s)) :
    let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
    Set.InjOn (T₁.secHash k) (T₁.bucket keys k) ∧
      mem_v (outBase + 3 + 3 * k.val) = T₁.wordAt keys (3 + 3 * k.val) ∧
      mem_v (outBase + 3 + 3 * k.val + 1) = T₁.wordAt keys (3 + 3 * k.val + 1) ∧
      mem_v (outBase + 3 + 3 * k.val + 2) = T₁.wordAt keys (3 + 3 * k.val + 2) ∧
      ∀ s < T₁.width keys k,
        mem_v (outBase + T₁.relOffset keys k + s) = T₁.wordAt keys (T₁.relOffset keys k + s) := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hkne : k ≠ jFin := fun h => by subst h; omega
  have hsec_eq : Function.update secSeeds jFin sd k = secSeeds k :=
    Function.update_of_ne hkne sd secSeeds
  obtain ⟨hp_inj, hp0, hp1, hp2, hps⟩ := hp
  have hblk_lt : T₀.relOffset keys k + T₀.width keys k ≤ T₀.relOffset keys jFin :=
    T₀.relOffset_add_width_le (keys := keys) (Fin.lt_def.mpr hklt)
  have hrel_j : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys jFin :=
    T₀.headerSize_le_relOffset keys jFin
  have hrel_k : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys k :=
    T₀.headerSize_le_relOffset keys k
  have hhdr_k : 3 + 3 * k.val + 2 < headerSize (topBits w₀ keys.length) := by
    unfold headerSize; have := k.isLt; omega
  have hhdr_j : 3 + 3 * jFin.val + 2 < headerSize (topBits w₀ keys.length) := by
    unfold headerSize; have := jFin.isLt; omega
  exact ⟨fun x hx y hy hxy => hp_inj hx hy (Fin.ext (by
      have hval := congrArg Fin.val hxy
      dsimp only [Table.secHash, T₁, T₀, canonicalTable] at hval ⊢; rwa [hsec_eq] at hval)),
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp0]
       exact (T₀.wordAt_bucket_relOffset (keys := keys) k).trans
         (T₁.wordAt_bucket_relOffset (keys := keys) k).symm,
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp1]
       exact (T₀.wordAt_bucket_secBits (keys := keys) k).trans
         (T₁.wordAt_bucket_secBits (keys := keys) k).symm,
    by rw [hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hp2,
         T₀.wordAt_bucket_secSeed (keys := keys) k, T₁.wordAt_bucket_secSeed (keys := keys) k]
       dsimp only [T₁, T₀, canonicalTable]; rw [hsec_eq]; rfl,
    fun s hs => by
      have hs0 : s < T₀.width keys k := hs
      rw [show T₁.relOffset keys k = T₀.relOffset keys k from rfl,
        hpres _ (by change _ < outBase + T₀.relOffset keys jFin; omega) (by omega), hps s hs0,
        wordAt_slot_congr_update_secSeed keys topSeed secSeeds jFin sd hkne hs0]⟩

private theorem bucket_curr_established_of_update {w₀ outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (jFin : Fin (2 ^ topBits w₀ keys.length)) (sd : Fin (2 ^ (w₀ - 1)))
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length ≠ 0)
    {mem_z mem_v : ℕ → ℕ}
    (hvm : mem_v = Function.update (Function.update (Function.update mem_z
      (outBase + 3 + 3 * jFin.val) ((canonicalTable keys topSeed secSeeds).relOffset keys jFin))
      (outBase + 3 + 3 * jFin.val + 1) (secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length))
      (outBase + 3 + 3 * jFin.val + 2) sd.val)
    (hinj : Set.InjOn (multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length) sd)
      (((keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).toFinset :
        Set (Fin (2 ^ w₀)))))
    (hsl : ∀ s < 2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length,
      (mem_z (outBase + (canonicalTable keys topSeed secSeeds).relOffset keys jFin + s) = 0 ↔
        ∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val)),
          multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
            decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length)
            sd x ≠ s) ∧
      (∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val)),
        multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length)
          sd x = s →
        mem_z (outBase + (canonicalTable keys topSeed secSeeds).relOffset keys jFin + s) =
          x.val + 1)) :
    let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
    Set.InjOn (T₁.secHash jFin) (T₁.bucket keys jFin) ∧
      mem_v (outBase + 3 + 3 * jFin.val) = T₁.wordAt keys (3 + 3 * jFin.val) ∧
      mem_v (outBase + 3 + 3 * jFin.val + 1) = T₁.wordAt keys (3 + 3 * jFin.val + 1) ∧
      mem_v (outBase + 3 + 3 * jFin.val + 2) = T₁.wordAt keys (3 + 3 * jFin.val + 2) ∧
      ∀ s < T₁.width keys jFin,
        mem_v (outBase + T₁.relOffset keys jFin + s) =
          T₁.wordAt keys (T₁.relOffset keys jFin + s) := by
  let T₀ := canonicalTable keys topSeed secSeeds
  let T₁ := canonicalTable keys topSeed (Function.update secSeeds jFin sd)
  have hcard_ne : (T₁.bucket keys jFin).card ≠ 0 := by
    dsimp only [T₁]; rw [canonicalTable_bucket_card hnd]; exact hne
  have hsec_sd : Function.update secSeeds jFin sd jFin = sd :=
    Function.update_self jFin sd secSeeds
  have hrel_j : headerSize (topBits w₀ keys.length) ≤ T₀.relOffset keys jFin :=
    T₀.headerSize_le_relOffset keys jFin
  have hhdr_lt : 3 + 3 * jFin.val + 2 < headerSize (topBits w₀ keys.length) := by
    unfold headerSize; have := jFin.isLt; omega
  have hbuck_eq : (T₁.bucket keys jFin : Set (Fin (2 ^ w₀))) =
      ((keys.filter (fun k => decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k =
        jFin.val))).toFinset : Set (Fin (2 ^ w₀))) := by
    ext x; simp [T₁, canonicalTable, Table.mem_bucket, Table.topHash, Fin.ext_iff]
  exact ⟨fun x hx y hy hxy => hinj (hbuck_eq ▸ hx) (hbuck_eq ▸ hy) (by
      have hval := congrArg Fin.val hxy
      dsimp only [Table.secHash, T₁, canonicalTable] at hval; rwa [hsec_sd] at hval),
    by rw [hvm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, T₁.wordAt_bucket_relOffset (keys := keys) jFin,
        ite_eq_right hcard_ne]; rfl,
    by rw [hvm, Function.update_of_ne (by omega), Function.update_self,
        T₁.wordAt_bucket_secBits (keys := keys) jFin, ite_eq_right hcard_ne],
    by rw [hvm, Function.update_self, T₁.wordAt_bucket_secSeed (keys := keys) jFin,
        ite_eq_right hcard_ne]; exact congrArg Fin.val hsec_sd.symm,
    fun s hs => by
      have hs' : s < 2 ^ secBits w₀ (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val))).length := by
        rwa [canonicalTable_width_eq_of_ne hnd topSeed _ jFin hne] at hs
      have hrel1 : T₁.relOffset keys jFin = T₀.relOffset keys jFin := rfl
      rw [hrel1, hvm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), ← hrel1]
      exact slot_eq_wordAt_of_secTryInsert T₁ jFin hs
        (by simpa [T₁, canonicalTable, hsec_sd, hrel1] using (hsl s hs').1)
        (by simpa [T₁, canonicalTable, hsec_sd, hrel1] using (hsl s hs').2)⟩

private theorem bucketInv_update_nonempty {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    {mem₁ : ℕ → ℕ} {u z v : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≠ 0)
    (hrel_bound : u.regs bRelOff + 2 ^ secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≤
      spaceBound keys.length)
    (hreg_uv : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
      r ≠ bTarget → r ≠ bStart → r ≠ bSecBits → r ≠ bWidth → r ≠ bShift →
      r ≠ bRelOff → r ≠ bJ → v.regs r = u.regs r)
    (hvj : v.regs bJ = u.regs bJ + 1)
    (hvrel : v.regs bRelOff = u.regs bRelOff + 2 ^ secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length)
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨ outBase + u.regs bRelOff +
      2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≤ a →
      z.mem a = u.mem a)
    {sd : Fin (2 ^ (w₀ - 1))}
    (hvm : v.mem = Function.update (Function.update (Function.update z.mem
      (outBase + 3 + 3 * u.regs bJ) (u.regs bRelOff))
      (outBase + 3 + 3 * u.regs bJ + 1) (secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length))
      (outBase + 3 + 3 * u.regs bJ + 2) sd.val)
    (hinj : Set.InjOn (multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length) sd)
      (((keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).toFinset :
        Set (Fin (2 ^ w₀)))))
    (hsl : ∀ s < 2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length,
      (z.mem (outBase + u.regs bRelOff + s) = 0 ↔
        ∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ)),
          multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
            decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k =
              u.regs bJ))).length) sd x ≠ s) ∧
      (∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ)),
        multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k =
            u.regs bJ))).length) sd x = s →
          z.mem (outBase + u.regs bRelOff + s) = x.val + 1)) :
    BucketInv keys topSeed inBase outBase mem₁ v := by
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨u.regs bJ, hlt⟩
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  obtain ⟨secSeeds, hrel, hprev⟩ := hu.htable
  let T₀ := canonicalTable keys topSeed secSeeds
  have hrel_eq : u.regs bRelOff = T₀.relOffset keys jFin :=
    hrel.trans (relOffset_eq_headerSize_add_sum_lt T₀ keys jFin).symm
  have hwj_eq := canonicalTable_width_eq_of_ne hnd topSeed secSeeds jFin hne
  have hhdr_lt_rel : outBase + 3 + 3 * u.regs bJ + 2 < outBase + u.regs bRelOff := by
    have h1' : headerSize (topBits w₀ keys.length) ≤ u.regs bRelOff :=
      hrel_eq ▸ T₀.headerSize_le_relOffset keys jFin
    unfold headerSize at h1'; omega
  have hup_out : ∀ a, a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a →
      v.mem a = z.mem a := fun a ha => by
    rw [hvm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hsp : outBase + 3 + 3 * u.regs bJ + 2 < outBase + spaceBound keys.length := by
    unfold spaceBound; omega
  refine hu.of_regs hreg_uv (by omega)
    ⟨(hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.1),
     (hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.2.1),
     (hup_out _ (by omega)).trans ((hzf _ (by omega)).trans hu.hglob.2.2)⟩
    (fun a ha => (hup_out a (by omega)).trans ((hzf a (by omega)).trans (hu.hframe a ha)))
    ⟨Function.update secSeeds jFin sd, by
        rw [hvrel, hvj, sum_filter_lt_succ _ jFin, hrel, add_assoc,
          canonicalTable_width_eq_of_ne hnd topSeed _ jFin hne]; rfl,
      fun k hk => by
        rw [hvj] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
        · exact bucket_prev_preserved_of_update keys topSeed secSeeds jFin sd
            (fun a ha1 ha2 => (hup_out a ha2).trans (hzf a (Or.inl (hrel_eq ▸ ha1))))
            hklt (hprev k hklt)
        · obtain rfl : k = jFin := Fin.ext hkeq
          exact bucket_curr_established_of_update hnd topSeed secSeeds jFin sd hne (mem_z := z.mem)
            (by simpa [jFin, T₀, ← hrel_eq] using hvm) hinj
            (by simpa [jFin, T₀, ← hrel_eq] using hsl)⟩

/-- Inner randomized loop for one nonempty bucket: retries `secTrialCode` until collision-free
in expected `≤ 42 * 2 ^ M + 26` instructions. -/
private theorem secBucketLoop_execCodeDist {w w₀ outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup) (hne : L.length ≠ 0)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ secBits w₀ L.length))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨
      outBase + relOff + 2 ^ secBits w₀ L.length ≤ sliceBase)
    {mem₀ : ℕ → ℕ} (hslice : ∀ k (hk : k < L.length), mem₀ (sliceBase + k) = L[k].val)
    {u₃ : Data rBuild}
    (hbase : u₃.regs bBase = outBase) (hrel : u₃.regs bRelOff = relOff)
    (hstart : u₃.regs bStart = sliceBase) (htarg : u₃.regs bTarget = L.length)
    (hwidth : u₃.regs bWidth = 2 ^ secBits w₀ L.length)
    (h0 : u₃.regs bZero = 0) (h1 : u₃.regs bOne = 1) (h2 : u₃.regs bTwo = 2)
    (hmask : u₃.regs bMask = 2 ^ w₀ - 1) (hshift : u₃.regs bShift = w₀ - secBits w₀ L.length)
    (hsm : u₃.regs bSeedMax = 2 ^ (w₀ - 1) - 1) (hok0 : u₃.regs bOk = 0)
    (hfr0 : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ secBits w₀ L.length ≤ a →
      u₃.mem a = mem₀ a) :
    let M := secBits w₀ L.length
    ∃ μ, ExecCodeDist w (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]]) u₃ μ
        (42 * 2 ^ M + 26 : ℕ) ∧
      ∀ z ∈ μ.support,
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          z.regs r = u₃.regs r) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a) ∧
        ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
          Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
          ∀ s < 2 ^ M,
            (z.mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M sd x ≠ s) ∧
            (∀ x ∈ L, multiplyShift w₀ M sd x = s → z.mem (outBase + relOff + s) = x.val + 1) := by
  classical
  intro M
  let Is : Data rBuild → Prop := fun z =>
    (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed → z.regs r = u₃.regs r) ∧
    (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a)
  let Qs : Data rBuild → Prop := fun z =>
    Is z ∧ ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
      Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
      ∀ s < 2 ^ M,
        (z.mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M sd x ≠ s) ∧
        (∀ x ∈ L, multiplyShift w₀ M sd x = s → z.mem (outBase + relOff + s) = x.val + 1)
  have htrial : ∀ z, Is z → ∃ μ, ExecCodeDist w secTrialCode z μ (21 * 2 ^ M + 10 : ℕ) ∧
      (∀ y ∈ μ.support, LoopStateInv (.eq bOk bZero) Is Qs y) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := fun z ⟨hzr, hzf⟩ => by
    obtain ⟨μ, hdist, hsupp, hhalf⟩ := secTrialCode_execCodeDist hw₀ hw hnd hne hfit_blk hfit_slice
      hdisj hslice
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrel)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstart)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans htarg)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwidth)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmask)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hshift)
      ((hzr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsm)
      hzf
    refine ⟨μ, hdist, fun y hy => ?_, hhalf⟩
    obtain ⟨hyr, hyb, hyf, sd, hsd, hyok⟩ := hsupp y hy
    have hyI : Is y := ⟨fun r h1' h2' h3' h4' h5' h6' => (hyr r h1' h2' h3' h4' h5' h6').trans
      (hzr r h1' h2' h3' h4' h5' h6'), hyf⟩
    have hy0 : y.regs bZero = 0 := by rw [hyI.1] <;> first | exact h0 | decide
    rcases hyb with h0' | h1'
    · exact Or.inl ⟨by simp [Cond.Holds, hy0, h0'], hyI⟩
    · obtain ⟨hinj, hsl⟩ := hyok h1'
      exact Or.inr ⟨by simp [Cond.Holds, hy0, h1'], hyI, sd, hsd, hinj, hsl⟩
  choose! μ_s h_sd h_si h_sh using htrial
  have hstart_inv : LoopStateInv (.eq bOk bZero) Is Qs u₃ :=
    Or.inl ⟨by simp [Cond.Holds, h0, hok0], fun _ _ _ _ _ _ _ => rfl, hfr0⟩
  have hloop := ExecCodeDist.loop_geometric Is Qs (p_exit := 2⁻¹) (by norm_num) (by norm_num)
    (μ_body := μ_s) (T_body := fun _ => ((21 * 2 ^ M + 10 : ℕ) : ℝ≥0∞))
    (B_body := ((21 * 2 ^ M + 10 : ℕ) : ℝ≥0∞))
    (fun z hz _ => h_sd z hz) (fun _ _ _ => le_rfl) (fun z hz _ => h_si z hz)
    (fun z hz _ => h_sh z hz) hstart_inv
  refine ⟨loopExitPMF (.eq bOk bZero) μ_s u₃,
    hloop.mono (by rw [div_inv_two_eq_two_mul]; push_cast; ring_nf; exact le_rfl), fun z hz => ?_⟩
  obtain ⟨⟨_, ⟨hzr, hzf⟩, sd, hsd, hinj, hsl⟩, _⟩ :=
    mem_support_loopExitPMF (by norm_num) (by norm_num) (fun w hw _ => h_si w hw)
      (fun w hw _ => h_sh w hw) hstart_inv hz
  exact ⟨hzr, hzf, sd, hsd, hinj, hsl⟩

private theorem bucket_mul_pred_le_of_sum_sq_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    {j : ℕ} (hlt : j < 2 ^ topBits w₀ keys.length) :
    let bj := (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j))).length
    bj * (bj - 1) ≤ 4 * keys.length := by
  intro bj
  let jFin : Fin (2 ^ topBits w₀ keys.length) := ⟨j, hlt⟩
  have hcard_eq : (keys.toFinset.filter fun k =>
      multiplyShift w₀ (topBits w₀ keys.length) topSeed k = jFin.val).card = bj := by
    dsimp only [bj, jFin]; rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext x; simp
  have hbj_sq : bj ^ 2 ≤ 4 * keys.length := hcard_eq ▸
    (Finset.single_le_sum (f := fun j : Fin (2 ^ topBits w₀ keys.length) =>
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ jFin)).trans hsq
  have hle : bj * (bj - 1) ≤ bj ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left bj (Nat.sub_le _ _)
  exact hle.trans hbj_sq

private theorem buildOneBucket_nonempty_prep {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hst : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
        ∑ t ∈ Finset.range j, (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = t))).length)
    {u u₀ : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≠ 0)
    (hu0t : u₀.regs bTarget = (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length)
    (hu0m : u₀.mem = u.mem)
    (hu0r : ∀ r, r ≠ bAddr → r ≠ bTarget → u₀.regs r = u.regs r) :
    let M₀ := topBits w₀ keys.length
    let m₀ := 2 ^ M₀
    let wb := outBase + spaceBound keys.length
    let bj := (keys.filter (fun k => decide (multiplyShift w₀ M₀ topSeed k = u.regs bJ))).length
    let stj := ∑ t ∈ Finset.range (u.regs bJ),
      (keys.filter (fun z => decide (multiplyShift w₀ M₀ topSeed z = t))).length
    ∃ u₃, ExecWithin w
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0]))) u₀ u₃
        (8 * 2 ^ secBits w₀ bj + 25) ∧
      u₃.regs bTarget = bj ∧ u₃.regs bStart = wb + 3 * m₀ + stj ∧
      u₃.regs bSecBits = secBits w₀ bj ∧ u₃.regs bWidth = 2 ^ secBits w₀ bj ∧
      u₃.regs bShift = w₀ - secBits w₀ bj ∧ u₃.regs bOk = 0 ∧ u₃.mem = u.mem ∧
      (∀ r, r ≠ bAddr → r ≠ bTarget → r ≠ bStart → r ≠ bTmp → r ≠ bSecBits →
        r ≠ bWidth → r ≠ bOk → r ≠ bShift → u₃.regs r = u.regs r) := by
  intro M₀ m₀ wb bj stj
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hbj_mul : bj * (bj - 1) ≤ 4 * keys.length := bucket_mul_pred_le_of_sum_sq_le hnd hsq hlt
  have hstj_le : stj + bj ≤ keys.length :=
    sum_filter_prefix_add_le (topBits_le w₀ _) keys topSeed hlt
  have hprep : ∃ u₁, ExecWithin w
      (ram_exact[
        bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
        bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
        bStart ← bAddr + bStart;
        bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp] :
        Code .exact rBuild) u₀ u₁ 10 ∧
      u₁.regs bStart = wb + 3 * m₀ + stj ∧ u₁.regs bTmp = 2 * bj * (bj - 1) ∧ u₁.mem = u.mem ∧
      (∀ r, r ≠ bAddr → r ≠ bStart → r ≠ bTmp → u₁.regs r = u₀.regs r) := by
    have hmem_s : u₀.mem
        (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + u.regs bJ) = stj := by
      rw [hu0m, hu.hframe _ (by omega)]; exact hst _ hlt
    have hfit_addr : Fits w (wb + 3 * m₀ + stj) :=
      hfit_out.of_le (by dsimp only [wb, m₀, M₀]; unfold buildSpace spaceBound; omega)
    have hfit_b1 : Fits w (bj - 1) := hfit_out.of_le (by unfold buildSpace; omega)
    have hfit_mul : Fits w (bj * (bj - 1)) := hfit_out.of_le (by unfold buildSpace; omega)
    have hfit_2m : Fits w (bj * (bj - 1) + bj * (bj - 1)) :=
      hfit_out.of_le (by unfold buildSpace; omega)
    dsimp only [bj, M₀] at hfit_b1 hfit_mul hfit_2m
    refine WP.exists_execWithin ?_
    wram_exec [(hu0r bWork (by decide) (by decide)).trans hu.hwork,
      (hu0r bM0 (by decide) (by decide)).trans hu.hm0, hu0r bJ (by decide) (by decide),
      (hu0r bOne (by decide) (by decide)).trans hu.h1, hu0t, hmem_s,
      show outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length +
          2 ^ topBits w₀ keys.length + 2 ^ topBits w₀ keys.length = wb + 3 * m₀ by
        dsimp only [wb, m₀, M₀]; omega,
      show bj * (bj - 1) + bj * (bj - 1) = 2 * bj * (bj - 1) by ring]
    exact ⟨by wram_simp [wb, m₀, M₀], by wram_simp [bj, M₀]; ring, hu0m,
      fun r h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
  obtain ⟨u₁, hu₁, hu1s, hu1tmp, hu1m, hu1r⟩ := hprep
  have hu1w0 : u₁.regs bW0 = w₀ := by rw [hu1r, hu0r] <;> first | exact hu.hw0 | decide
  obtain ⟨u₂, hu₂, hu2m, hu2w, hu2mem, hu2r⟩ := clog2CapCode_execWithin hw₀ hw
    (Or.inr (hfit_out.of_le (by unfold buildSpace; rw [Nat.mul_assoc]; omega))) hu1w0 hu1tmp
    (by rw [hu1r, hu0r] <;> first | exact hu.h0 | decide)
    (by rw [hu1r, hu0r] <;> first | exact hu.h1 | decide)
  have hsh : ∃ u₃, ExecWithin w (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0] : Code .exact rBuild)
      u₂ u₃ 2 ∧ u₃.regs bShift = w₀ - secBits w₀ bj ∧ u₃.regs bOk = 0 ∧ u₃.mem = u.mem ∧
      (∀ r, r ≠ bShift → r ≠ bOk → u₃.regs r = u₂.regs r) := by
    have hMj_le : secBits w₀ bj ≤ w₀ := secBits_le w₀ bj
    refine WP.exists_execWithin ?_
    wram_exec [(hu2r bW0 (by decide) (by decide) (by decide)).trans hu1w0, hu2m]
    exact ⟨by wram_simp [secBits], by wram_simp, hu2mem.trans hu1m,
      fun r h1 h2 => by wram_simp [h1, h2]⟩
  obtain ⟨u₃, hu₃, hu3sh, hu3ok, hu3m, hu3r⟩ := hsh
  have hMj_lt : min w₀ (Nat.clog 2 (2 * bj * (bj - 1))) ≤ 2 ^ secBits w₀ bj :=
    Nat.lt_two_pow_self.le
  refine ⟨u₃, (hu₁.seq (hu₂.seq hu₃)).mono (by omega),
    by rw [hu3r, hu2r, hu1r] <;> first | exact hu0t | decide,
    by rw [hu3r, hu2r] <;> first | exact hu1s | decide,
    by rw [hu3r] <;> first | exact hu2m | decide,
    by rw [hu3r] <;> first | exact hu2w | decide, hu3sh, hu3ok, hu3m,
    fun r h1 h2 h3 h4 h5 h6 h7 h8 =>
      (((hu3r r h8 h7).trans (hu2r r h5 h6 h7)).trans (hu1r r h1 h3 h4)).trans (hu0r r h1 h2)⟩

private theorem buildOneBucket_nonempty_hdr {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ} {u z : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≠ 0)
    (hrel_add_le : u.regs bRelOff + 2 ^ secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≤
      spaceBound keys.length)
    (hzk : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
      r ≠ bTarget → r ≠ bStart → r ≠ bSecBits → r ≠ bWidth → r ≠ bShift → z.regs r = u.regs r)
    (hzsb : z.regs bSecBits = secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length)
    (hzw : z.regs bWidth = 2 ^ secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length)
    {sd : Fin (2 ^ (w₀ - 1))} (hsd : z.regs bSeed = sd.val)
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨ outBase + u.regs bRelOff +
      2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≤ a →
      z.mem a = u.mem a)
    (hinj : Set.InjOn (multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length) sd)
      (((keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).toFinset :
        Set (Fin (2 ^ w₀)))))
    (hsl : ∀ s < 2 ^ secBits w₀ (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length,
      (z.mem (outBase + u.regs bRelOff + s) = 0 ↔
        ∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ)),
          multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
            decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k =
              u.regs bJ))).length) sd x ≠ s) ∧
      (∀ x ∈ keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ)),
        multiplyShift w₀ (secBits w₀ (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k =
            u.regs bJ))).length) sd x = s →
          z.mem (outBase + u.regs bRelOff + s) = x.val + 1)) :
    ∃ v₁, ExecWithin w
        (ram_exact[
          bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
          *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
          bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth] : Code .exact rBuild)
        z v₁ 10 ∧
      v₁.regs bJ = u.regs bJ ∧ v₁.regs bOne = 1 ∧
      BucketInv keys topSeed inBase outBase mem₁ (v₁.set bJ (v₁.regs bJ + 1)) := by
  let M₀ := topBits w₀ keys.length
  let bj := (keys.filter (fun k => decide (multiplyShift w₀ M₀ topSeed k = u.regs bJ))).length
  let Mj := secBits w₀ bj
  let wj := 2 ^ Mj
  have hm0_le : 2 ^ topBits w₀ keys.length ≤ 4 * keys.length + 1 :=
    two_pow_topBits_le w₀ keys.length
  have hfit_hdr : Fits w (outBase + 3 + 3 * u.regs bJ + 2) :=
    hfit_out.of_le (by unfold buildSpace; omega)
  have hfit_rel' : Fits w (u.regs bRelOff + wj) := by
    have hle : u.regs bRelOff + wj ≤ outBase + buildSpace keys.length := by
      unfold buildSpace; unfold spaceBound at hrel_add_le; dsimp only [wj, Mj, bj, M₀]; omega
    exact hfit_out.of_le hle
  have hwr : ∃ v₁, ExecWithin w
      (ram_exact[
        bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
        *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
        bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth] : Code .exact rBuild)
      z v₁ 10 ∧ v₁.regs bRelOff = u.regs bRelOff + wj ∧
      (∀ r, r ≠ bTmp → r ≠ bAddr → r ≠ bRelOff → v₁.regs r = z.regs r) ∧
      v₁.mem = Function.update (Function.update (Function.update z.mem
        (outBase + 3 + 3 * u.regs bJ) (u.regs bRelOff))
        (outBase + 3 + 3 * u.regs bJ + 1) Mj) (outBase + 3 + 3 * u.regs bJ + 2) sd.val := by
    have hzj : z.regs bJ = u.regs bJ := by rw [hzk] <;> decide
    have hzbase : z.regs bBase = outBase := by rw [hzk] <;> first | exact hu.hbase | decide
    have hz3 : z.regs bThree = 3 := by rw [hzk] <;> first | exact hu.h3 | decide
    have hz1 : z.regs bOne = 1 := by rw [hzk] <;> first | exact hu.h1 | decide
    have hzrel : z.regs bRelOff = u.regs bRelOff := by rw [hzk] <;> decide
    refine WP.exists_execWithin ?_
    wram_exec [hzj, hzbase, hz3, hz1, hzrel, hzsb, hsd, hzw,
      show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
      show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
    exact ⟨by wram_simp [wj, Mj, bj, M₀], fun r h1 h2 h3 => by wram_simp [h1, h2, h3], rfl⟩
  obtain ⟨v₁, hv₁, hv1rel, hv1r, hv1m⟩ := hwr
  have hv1j : v₁.regs bJ = u.regs bJ :=
    (hv1r bJ (by decide) (by decide) (by decide)).trans (by rw [hzk] <;> decide)
  have hv1one : v₁.regs bOne = 1 :=
    (hv1r bOne (by decide) (by decide) (by decide)).trans
      (by rw [hzk] <;> first | exact hu.h1 | decide)
  refine ⟨v₁, hv₁, hv1j, hv1one,
    bucketInv_update_nonempty hnd hu hlt hne hrel_add_le
      (fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
        rw [Data.set_regs, Function.update_of_ne h13]
        exact (hv1r r h2 h4 h12).trans (hzk r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11))
      (by wram_simp [hv1j]) (by wram_simp [hv1rel]; rfl) hzf hv1m hinj hsl⟩

private theorem buildOneBucket_nonempty_step {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length, mem₁ (outBase + spaceBound keys.length + j) =
      (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j))).length)
    (hst : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
        ∑ t ∈ Finset.range j, (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = t))).length)
    (hscat : ∀ j < 2 ^ topBits w₀ keys.length,
      ∀ k (hk : k < (keys.filter (fun z =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = j))).length),
        mem₁ (outBase + spaceBound keys.length + 3 * 2 ^ topBits w₀ keys.length +
          (∑ t ∈ Finset.range j,
            (keys.filter (fun z =>
              decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = t))).length) + k) =
          ((keys.filter (fun z =>
            decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = j)))[k]'hk).val)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (keys.filter (fun k =>
      decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = u.regs bJ))).length ≠ 0) :
    let M₀ := topBits w₀ keys.length
    let bj := (keys.filter (fun k => decide (multiplyShift w₀ M₀ topSeed k = u.regs bJ))).length
    ∃ μ, ExecCodeDist w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u μ
        (50 * 2 ^ secBits w₀ bj + 66 : ℕ) ∧
      ∀ v ∈ μ.support,
        v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  classical
  intro M₀ bj
  let L := keys.filter (fun k => decide (multiplyShift w₀ M₀ topSeed k = u.regs bJ))
  let wj := 2 ^ secBits w₀ bj
  let stj := ∑ t ∈ Finset.range (u.regs bJ),
    (keys.filter (fun z => decide (multiplyShift w₀ M₀ topSeed z = t))).length
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hstj_le := sum_filter_prefix_add_le (topBits_le w₀ _) keys topSeed hlt
  have hrel_add_le := hu.relOffset_add_width_le hnd hsq hlt hne
  obtain ⟨u₀, hu₀, hu0t, hu0m, hu0r⟩ : ∃ u₀, ExecWithin w
      (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr] : Code .exact rBuild) u u₀ 2 ∧
      u₀.regs bTarget = bj ∧ u₀.mem = u.mem ∧
      (∀ r, r ≠ bAddr → r ≠ bTarget → u₀.regs r = u.regs r) := by
    have hmem_c : u.mem (outBase + spaceBound keys.length + u.regs bJ) = bj :=
      (hu.hframe _ (by omega)).trans (hcnt _ hlt)
    have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) :=
      hfit_out.of_le (by unfold buildSpace spaceBound; omega)
    refine WP.exists_execWithin ?_; wram_exec [hu.hwork, hmem_c]
    exact ⟨by wram_simp, rfl, fun r h1 h2 => by wram_simp [h1, h2]⟩
  obtain ⟨u₃, hu₃, hu3t, hu3s, hu3sb, hu3w, hu3sh, hu3ok, hu3m, hu3r⟩ :=
    buildOneBucket_nonempty_prep hw₀ hw hnd hsq hfit_out hst hu hlt hne hu0t hu0m hu0r
  obtain ⟨μ_s, hloop, hloop_supp⟩ := secBucketLoop_execCodeDist (outBase := outBase)
    (relOff := u.regs bRelOff) hw₀ hw (L := L) (hnd.filter _) hne
    (hfit_out.of_le (by
      dsimp only [L, wj, bj, M₀] at hrel_add_le ⊢; unfold buildSpace spaceBound at *; omega))
    (hfit_out.of_le (by dsimp only [L, stj, bj, M₀] at *; unfold buildSpace spaceBound; omega))
    (Or.inr (by dsimp only [L, wj, stj, bj, M₀] at *; omega))
    (fun k hk => (hu.hframe _ (by omega)).trans (hscat _ hlt k hk))
    (by rw [hu3r] <;> first | exact hu.hbase | decide) (by rw [hu3r] <;> decide) hu3s hu3t hu3w
    (by rw [hu3r] <;> first | exact hu.h0 | decide) (by rw [hu3r] <;> first | exact hu.h1 | decide)
    (by rw [hu3r] <;> first | exact hu.h2 | decide)
    (by rw [hu3r] <;> first | exact hu.hmask | decide) hu3sh
    (by rw [hu3r] <;> first | exact hu.hseedMax | decide) hu3ok (fun a _ => congrFun hu3m a)
  choose! g hg_exec hg_j hg_1 hg_inv using fun z (hz : z ∈ μ_s.support) =>
    let ⟨hzr, hzf, _, hsd, hinj, hsl⟩ := hloop_supp z hz
    buildOneBucket_nonempty_hdr hnd hfit_out hu hlt hne hrel_add_le
      (fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        (hzr r h1 h2 h3 h4 h5 h6).trans (hu3r r h4 h7 h8 h2 h9 h10 h5 h11))
      (by rw [hzr] <;> first | exact hu3sb | decide) (by rw [hzr] <;> first | exact hu3w | decide)
      hsd hzf hinj hsl
  have hinc : ∀ v₁ ∈ (μ_s.bind fun z => PMF.pure (g z)).support,
      ExecCodeDist w (ram_exact[bJ ← bJ + bOne] : Code .exact rBuild) v₁
        (PMF.pure (v₁.set bJ (v₁.regs bJ + 1))) 1 := fun v₁ hv₁ => by
    supp_cases hv₁ with ⟨z, hz, rfl⟩
    have hfit_gz : Fits w ((g z).regs bJ + 1) := by
      rw [hg_j z hz]; exact hfit_out.of_le (by unfold buildSpace; omega)
    exact (ExecCodeDist.of_exec (Exec.op (o := .exactBin .add bJ bJ bOne) (by
      simp [Op.exactBin, Op.eval, StandardOp.evalExact, BinOp.evalExact, hg_1 z hz,
        Data.put_of_fits hfit_gz]))).mono (by simp)
  have hneg : ¬(Cond.eq bTarget bZero).Holds u₀ := by
    simp only [Cond.Holds, hu0t, (hu0r bZero (by decide) (by decide)).trans hu.h0]; exact hne
  refine ⟨(μ_s.bind fun z => PMF.pure (g z)).bind (fun v₁ => PMF.pure (v₁.set bJ (v₁.regs bJ + 1))),
    (ExecCodeDist.seq_const ((ExecCodeDist.of_execWithin hu₀).seq_pure (ExecCodeDist.branch_neg hneg
      ((ExecCodeDist.of_execWithin hu₃).seq_pure (ExecCodeDist.seq_const hloop
        (μ₂ := fun z => PMF.pure (g z)) (T₂ := fun _ => (10 : ℝ≥0∞)) (B₂ := 10)
        (fun z hz => ExecCodeDist.of_execWithin (hg_exec z hz)) (fun _ _ => le_rfl)))))
      hinc (fun _ _ => le_rfl)).mono (by exact_mod_cast
        (show 2 + (8 * wj + 25 + (42 * wj + 26 + 10) + 2) + 1 ≤ 50 * wj + 66 by omega)),
    fun v hv => by
      supp_cases hv with ⟨v₁, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨by simp [hg_j z hz], hg_inv z hz⟩⟩

private theorem sum_bucket_potential_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length) :
    let M₀ := topBits w₀ keys.length
    let bj (k : ℕ) : ℕ := (keys.filter (fun z => decide (multiplyShift w₀ M₀ topSeed z = k))).length
    let wid (k : ℕ) : ℕ := if bj k = 0 then 0 else 2 ^ secBits w₀ (bj k)
    (∑ k ∈ Finset.range (2 ^ M₀), ((50 * wid k + 68 : ℕ) : ℝ≥0∞)) + 2 ≤
      ((1072 * keys.length + 70 : ℕ) : ℝ≥0∞) := by
  intro M₀ bj wid
  have hm0_le : 2 ^ M₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  let defSeeds : Fin (2 ^ M₀) → Fin (2 ^ (w₀ - 1)) := fun _ => ⟨0, Nat.one_le_two_pow⟩
  have hsum_w : ∑ k ∈ Finset.range (2 ^ M₀), wid k ≤ 16 * keys.length := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun k _ => by
      dsimp only [wid, bj]; unfold Table.width; rw [canonicalTable_bucket_card hnd]).trans_le
      (canonicalTable_sum_width_le hnd hsq defSeeds)
  have hnat : (∑ k ∈ Finset.range (2 ^ M₀), (50 * wid k + 68)) + 2 ≤ 1072 * keys.length + 70 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]; omega
  exact_mod_cast hnat

/-- Phase-2 `ExecCodeDist` certificate (`≤ 1072 * n + 74` expected instructions): builds every
bucket header and secondary slot block via `ExecCodeDist.loop_potential`. -/
private theorem buildBucketsCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : ∑ j : Fin (2 ^ topBits w₀ keys.length),
      (keys.toFinset.filter fun k =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j.val).card ^ 2 ≤ 4 * keys.length)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {x : Data rBuild}
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length) (hw0 : x.regs bW0 = w₀)
    (hbase : x.regs bBase = outBase) (h0 : x.regs bZero = 0) (h1 : x.regs bOne = 1)
    (h2 : x.regs bTwo = 2) (h3 : x.regs bThree = 3)
    (hwork : x.regs bWork = outBase + spaceBound keys.length)
    (hmask : x.regs bMask = 2 ^ w₀ - 1) (hsm : x.regs bSeedMax = 2 ^ (w₀ - 1) - 1)
    (htb : x.regs bTopBits = topBits w₀ keys.length)
    (hm0 : x.regs bM0 = 2 ^ topBits w₀ keys.length)
    (hglob : x.mem outBase = w₀ ∧ x.mem (outBase + 1) = topBits w₀ keys.length ∧
      x.mem (outBase + 2) = topSeed.val)
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length, x.mem (outBase + spaceBound keys.length + j) =
      (keys.filter (fun k =>
        decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = j))).length)
    (hst : ∀ j < 2 ^ topBits w₀ keys.length,
      x.mem (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
        ∑ t ∈ Finset.range j, (keys.filter (fun k =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed k = t))).length)
    (hscat : ∀ j < 2 ^ topBits w₀ keys.length,
      ∀ k (hk : k < (keys.filter (fun z =>
          decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = j))).length),
        x.mem (outBase + spaceBound keys.length + 3 * 2 ^ topBits w₀ keys.length +
          (∑ t ∈ Finset.range j,
            (keys.filter (fun z =>
              decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = t))).length) + k) =
          ((keys.filter (fun z =>
            decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed z = j)))[k]'hk).val) :
    ∃ μ, ExecCodeDist w buildBucketsCode x μ (1072 * keys.length + 74 : ℕ) ∧
      ∀ y ∈ μ.support,
        y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → y.mem a = x.mem a) := by
  let M₀ := topBits w₀ keys.length
  let m₀ := 2 ^ M₀
  have hm0_le : m₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  have hinit : ∃ u₀, ExecWithin w
      (ram_exact[bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0;
        bRelOff ← bRelOff + bThree; bJ ← #0] : Code .exact rBuild) x u₀ 4 ∧
      u₀.regs bJ = 0 ∧ BucketInv keys topSeed inBase outBase x.mem u₀ := by
    have hfit_hdr : Fits w (3 * m₀ + 3) := hfit_out.of_le (by unfold buildSpace; omega)
    refine WP.exists_execWithin ?_
    wram_exec [hm0, h3, show m₀ + m₀ + m₀ + 3 = headerSize M₀ by unfold headerSize; omega]
    exact ⟨by wram_simp, ⟨by wram_simp [hin], by wram_simp [hn], by wram_simp [hw0],
      by wram_simp [hbase], by wram_simp [h0], by wram_simp [h1], by wram_simp [h2],
      by wram_simp [h3], by wram_simp [hwork], by wram_simp [hmask], by wram_simp [hsm],
      by wram_simp [htb], by wram_simp [hm0], by wram_simp; exact Nat.zero_le _, hglob,
      fun _ _ => rfl, ⟨fun _ => ⟨0, Nat.one_le_two_pow⟩, by
        wram_simp [headerSize]; simp only [Finset.filter_false, Finset.sum_empty, add_zero]; omega,
        fun _ hk => by wram_simp at hk⟩⟩⟩
  obtain ⟨u₀, hu₀, hu0j, hu0I⟩ := hinit
  let bj (k : ℕ) : ℕ := (keys.filter (fun z => decide (multiplyShift w₀ M₀ topSeed z = k))).length
  let wid (k : ℕ) : ℕ := if bj k = 0 then 0 else 2 ^ secBits w₀ (bj k)
  let Φ (u : Data rBuild) : ℝ≥0∞ :=
    ∑ k ∈ Finset.Ico (u.regs bJ) m₀, ((50 * wid k + 68 : ℕ) : ℝ≥0∞)
  obtain ⟨μ, hμ, hμ_supp⟩ := ExecCodeDist.loop_potential (w := w) (cond := .lt bJ bM0)
    (body := .seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne]))
    (BucketInv keys topSeed inBase outBase x.mem) (fun u => m₀ - u.regs bJ) Φ
    (fun z hz hc => by
      have hlt : z.regs bJ < m₀ := by simpa [Cond.Holds, hz.hm0] using hc
      have hsplit : Φ z = ((50 * wid (z.regs bJ) + 68 : ℕ) : ℝ≥0∞) +
          ∑ k ∈ Finset.Ico (z.regs bJ + 1) m₀, ((50 * wid k + 68 : ℕ) : ℝ≥0∞) := by
        dsimp only [Φ]; rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      by_cases hempty : bj (z.regs bJ) = 0
      · obtain ⟨v, hv, hvj, hvI⟩ := buildOneBucket_empty_step hnd hfit_out hcnt hz hlt hempty
        refine ⟨PMF.pure v, (66 : ℝ≥0∞), (ExecCodeDist.of_execWithin hv).mono (by norm_num),
          fun y hy => by
            supp_cases hy
            refine ⟨hvI, by omega, ?_⟩
            rw [hsplit]; dsimp only [Φ, wid]; rw [hvj, ite_eq_left hempty]; norm_num⟩
      · obtain ⟨μb, hμb, hsupp⟩ :=
          buildOneBucket_nonempty_step hw₀ hw hnd hsq hfit_out hcnt hst hscat hz hlt hempty
        refine ⟨μb, ((50 * 2 ^ secBits w₀ (bj (z.regs bJ)) + 66 : ℕ) : ℝ≥0∞), hμb, fun y hy => by
          obtain ⟨hyj, hyI⟩ := hsupp y hy
          refine ⟨hyI, by omega, ?_⟩
          rw [hsplit]; dsimp only [Φ, wid]; rw [hyj, ite_eq_right hempty]
          push_cast; ring_nf; exact le_rfl⟩) hu0I
  have hΦ_le : Φ u₀ + 2 ≤ ((1072 * keys.length + 70 : ℕ) : ℝ≥0∞) := by
    dsimp only [Φ]; rw [hu0j, Nat.Ico_zero_eq_range]; exact sum_bucket_potential_le hnd hsq
  refine ⟨μ, ((ExecCodeDist.of_execWithin hu₀).seq_pure hμ).mono
    ((add_le_add le_rfl hΦ_le).trans (by norm_cast; omega)), fun y hy => ?_⟩
  obtain ⟨hyI, hnotc⟩ := hμ_supp y hy
  have hyj : y.regs bJ = m₀ := by
    have : ¬(y.regs bJ < m₀) := by simpa [Cond.Holds, hyI.hm0] using hnotc
    have hle : y.regs bJ ≤ m₀ := hyI.hj_le; omega
  exact ⟨hyI.hbase, hyI.to_table hnd hsq hyj, hyI.hframe⟩

/-! ### Complete FKS randomized Word-RAM builder (`buildCode`) and end-to-end theorems -/

/-- Single fixed unparameterized exact-basis randomized Word-RAM FKS table builder.
Reads `(inBase, n, w₀, outBase)` from `(bIn, bN, bW0, bBase)`, uses
`[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`), and writes a valid `Table w₀`
at `[outBase, outBase + wordSize)` (`wordSize ≤ 28 * n + 6`) in expected
`≤ buildExpectedTime n = 1328 * n + 214` instructions. -/
def buildCode : Code .exact rBuild :=
  .seq buildInitCode (.seq topLevelPhaseCode buildBucketsCode)

/-- **Compositional `ExecCodeDist` certificate for `buildCode`**: on any duplicate-free `w₀`-bit
key array `keys` of length `n` stored at `[inBase, inBase + n)` disjoint from
`[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`) with `0 < w₀` and `2 * w₀ ≤ w`,
`buildCode` terminates into a distribution `μ` in expected `≤ buildExpectedTime n = 1328 * n + 214`
instructions such that every supported output `y ∈ μ.support` preserves `bBase = outBase` and all
memory outside `[outBase, outBase + buildSpace n)`, and stores a `Table.Valid` FKS table at
`[outBase, outBase + T.wordSize keys)` with `T.wordSize keys ≤ spaceBound n = 28 * n + 6`. -/
theorem buildCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ, ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support,
        y.regs bBase = outBase ∧
        (∃ T : Table w₀,
          T.Valid keys ∧
          T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧
          T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  classical
  let M₀ := topBits w₀ keys.length
  let m₀ := 2 ^ M₀
  let wb := outBase + spaceBound keys.length
  have hm0_le : m₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  obtain ⟨u₁, hu₁, h1in, h1n, h1w0, h1base, h1z, h1o, h1t, h1th, h1wk, h1mk, h1sm, h1tb, h1m0,
    h1sh, h1m_0, h1m_1, h1fr⟩ := buildInitCode_execWithin hw₀ hw hfit_out hin hn hw0 hbase
  have hu1_keys : ∀ i (hi : i < keys.length), u₁.mem (inBase + i) = keys[i].val := fun i hi =>
    (h1fr _ (by unfold buildSpace at hdisj; omega) (by unfold buildSpace at hdisj; omega)).trans
      (hkeys i hi)
  obtain ⟨μ₁, hμ₁, hμ₁_supp⟩ := topLevelPhaseCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj
    hu1_keys ⟨h1in, h1n, h1w0, h1base, h1z, h1o, h1t, h1th, h1wk, h1mk, h1sm, h1tb, h1m0, h1sh,
      fun _ _ => rfl⟩
  have hstage2 : ∀ u ∈ μ₁.support, ∃ μ₂,
      ExecCodeDist w buildBucketsCode u μ₂ (1072 * keys.length + 74 : ℕ) ∧
      ∀ y ∈ μ₂.support, y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = M₀ ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
    intro u hu
    obtain ⟨hur, seed, hu2, hsq, hcnt, hst, hscat, hufr⟩ := hμ₁_supp u hu
    obtain ⟨μ₂, hμ₂, hμ₂_supp⟩ := buildBucketsCode_execCodeDist (inBase := inBase) hw₀ hw hnd hsq
      hfit_out (by rw [hur] <;> first | exact h1in | decide)
      (by rw [hur] <;> first | exact h1n | decide)
      (by rw [hur] <;> first | exact h1w0 | decide)
      (by rw [hur] <;> first | exact h1base | decide)
      (by rw [hur] <;> first | exact h1z | decide)
      (by rw [hur] <;> first | exact h1o | decide)
      (by rw [hur] <;> first | exact h1t | decide)
      (by rw [hur] <;> first | exact h1th | decide)
      (by rw [hur] <;> first | exact h1wk | decide)
      (by rw [hur] <;> first | exact h1mk | decide)
      (by rw [hur] <;> first | exact h1sm | decide)
      (by rw [hur] <;> first | exact h1tb | decide)
      (by rw [hur] <;> first | exact h1m0 | decide)
      ⟨(hufr outBase (by omega) (Or.inl (by unfold spaceBound; omega))).trans h1m_0,
       (hufr (outBase + 1) (by omega) (Or.inl (by unfold spaceBound; omega))).trans h1m_1, hu2⟩
      hcnt hst hscat
    refine ⟨μ₂, hμ₂, fun y hy => ?_⟩
    obtain ⟨hyb, hT, hyf⟩ := hμ₂_supp y hy
    refine ⟨hyb, hT, fun a ha => ?_⟩
    have ha1 : a < outBase ∨ outBase + spaceBound keys.length ≤ a := by
      unfold buildSpace at ha; unfold spaceBound; omega
    have ha2 : a < wb ∨ wb + 3 * m₀ + keys.length ≤ a := by
      unfold buildSpace at ha; dsimp only [wb]; unfold spaceBound; omega
    exact (hyf a ha1).trans ((hufr a (by unfold buildSpace at ha; omega) ha2).trans
      (h1fr a (by unfold buildSpace at ha; omega) (by unfold buildSpace at ha; omega)))
  choose! μ₂ hμ₂ hμ₂_supp using hstage2
  refine ⟨μ₁.bind μ₂, ((ExecCodeDist.of_execWithin hu₁).seq_pure
    (ExecCodeDist.seq_const hμ₁ hμ₂ (fun _ _ => le_rfl))).mono (by
      have htot : (32 * keys.length + 46) + ((224 * keys.length + 94) +
          (1072 * keys.length + 74)) = buildExpectedTime keys.length := by
        unfold buildExpectedTime; omega
      exact_mod_cast htot.le),
    fun y hy => by supp_cases hy with ⟨u, hu, hyu⟩; exact hμ₂_supp u hu y hyu⟩

private theorem buildCode_halts_of_execCodeDist {B : Basis} {c : Code B rBuild}
    {w w₀ outBase n : ℕ} {keys : List (Fin (2 ^ w₀))} {x : Data rBuild} {μ : PMF (Data rBuild)}
    (hdist : ExecCodeDist w c x μ (buildExpectedTime n))
    (hsupp : ∀ y ∈ μ.support, y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a)) :
    expectedTime w (c.program bBase) ⟨0, x⟩ ≤ ((buildExpectedTime n + 1 : ℕ) : ℝ≥0∞) ∧
    RandFaultFree w (c.program bBase) ⟨0, x⟩ ∧
    AlmostSurelyHalts w (c.program bBase) ⟨0, x⟩ ∧
    (∀ y : Data rBuild,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
    ∀ y ∈ μ.support, y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hexp, hff, hash, hhalt⟩ := hdist.program_halts bBase
  refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using hexp, hff, hash (by simp), fun y => ?_, hsupp⟩
  by_cases hy : y ∈ μ.support
  · simpa only [(hsupp y hy).1] using hhalt y
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.exact`)**: `buildCode.program bBase`
halts almost surely without faulting in expected `≤ buildExpectedTime n + 1 = 1328 * n + 215`
instructions, returning `outBase` with a valid FKS table at `[outBase, outBase + wordSize)`. -/
theorem buildCode_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w (buildCode.program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w (buildCode.program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w (buildCode.program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w (buildCode.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist hdist hsupp⟩

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.standard`)**: lifting `buildCode` via
`Code.mapSimulates .exactStandard` preserves the exact expected time (`≤ 1328 * n + 215`),
fault-freedom, almost-sure halting, and valid FKS table output distribution. -/
theorem buildCode_toStandard_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w ((buildCode.mapSimulates .exactStandard).program bBase) T_hor ⟨0, x⟩
            (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist (hdist.mapSimulates .exactStandard) hsupp⟩

/-- **End-to-end build-then-lookup bridge**: building an FKS table from a `w`-bounded state `x` via
`buildCode` (in expected `≤ 1328 * n + 214` instructions, over both `Basis.exact` and
`Basis.standard`) produces a memory image on which every `w`-bit membership query `key` satisfies
`Rep w₀ w outBase (spaceBound n) (keySet keys)` and is answered by `lookupCode` (and
`lookupCode.mapSimulates .exactStandard`) in `≤ lookupTime` (`41`) worst-case deterministic
instructions. -/
theorem build_then_lookup {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ,
      ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ExecCodeDist w (buildCode.mapSimulates .exactStandard) x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support, ∀ key : ℕ, Fits w key →
        let dq : Data rLookup := ⟨encode outBase (.member key), y.mem⟩
        Rep w₀ w outBase (spaceBound keys.length) (keySet keys) dq ∧
        (∃ z, ExecWithin w lookupCode dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) ∧
        (∃ z, ExecWithin w (lookupCode.mapSimulates .exactStandard) dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hkeys hin hn hw0 hbase
  refine ⟨μ, hdist, hdist.mapSimulates .exactStandard, fun y hy key hkey => ?_⟩
  obtain ⟨_, ⟨T, hvalid, _, hws, hst⟩, _⟩ := hsupp y hy
  have hybdd : y.Bounded w := hdist.bounded hbdd y hy
  have hdqbdd : (⟨encode outBase (.member key), y.mem⟩ : Data rLookup).Bounded w := by
    refine ⟨fun i => ?_, hybdd.2⟩
    dsimp only [encode]
    split_ifs
    · exact hfit_out.of_le (by omega)
    · exact hkey
    · exact fits_zero w
  have hfit_end : Fits w (outBase + T.wordSize keys) :=
    hfit_out.of_le (by unfold buildSpace; unfold spaceBound at hws; omega)
  obtain ⟨z, hz, hzm, _, _, hzout⟩ := lookupCode_execWithin (key := key)
    (d := ⟨encode outBase (.member key), y.mem⟩) hw₀ hw hfit_end
    hvalid.secondaryInjective hst (by simp [encode]) (by simp [encode])
  exact ⟨⟨hdqbdd, T, keys, hvalid.secondaryInjective, hws, hst, rfl⟩,
    ⟨z, hz, hzm, hzout⟩, ⟨z, hz.mapSimulates .exactStandard, hzm, hzout⟩⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
