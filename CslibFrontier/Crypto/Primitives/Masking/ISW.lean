/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Masking.Basic
public import CslibFrontier.Crypto.Primitives.Masking.Composition

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# ISW Masked Addition, Refresh, and Multiplication Gadgets (`t`-SNI / `t`-PINI)

This module formalizes the Ishai–Sahai–Wagner masking primitives for arbitrary masking order `t`
(`t + 1` additive shares) over any finite commutative group or ring `F`, proves exact functional
correctness and arbitrary-order `t`-SNI / `t`-PINI security, and exhibits a checked single-probe
attack with exact `Game.advantage = 1` on an unmasked-cross-term multiplication gadget:

* **Sharewise masked addition (`maskedAdd`)**: deterministic sharewise addition over
  `[AddCommGroup F]`. Correct (`maskedAdd_correct`) and `t`-PINI for every masking order `d` and
  probe bound `t` (`maskedAdd_isTPINI`).
* **ISW mask refresh (`iswRefresh`)**: pairwise fresh masking over `[AddCommGroup F] [Fintype F]`
  using `PairIdx d` random masks `r_{i, j}` (`i < j`). Exact correctness (`decode_iswRefresh`)
  and `t`-SNI for arbitrary order `t` (`iswRefresh_isTSNI`, Barthe et al., CCS 2016).
* **ISW masked multiplication (`iswMul`)**: full arbitrary-order `t` ISW multiplication over any
  `[CommRing F] [Fintype F]` exposing input wires `a_i`, `b_i`, cross-products `a_i * b_j`, random
  masks `r_{i, j}`, intermediate masked terms `r_{i, j} + a_i * b_j`, full masked cross-terms
  `z_{i, j} = (r_{i, j} + a_i * b_j) + a_j * b_i`, and every row partial sum `partialSum i k`.
  Exact correctness (`decode_iswMul`) and arbitrary-order `t`-SNI (`iswMul_isTSNI`, Barthe et al.,
  CCS 2016; ISW, CRYPTO 2003).
* **Refresh-protected ISW squaring (`iswSquare`)**: wires `iswRefresh` and `iswMul` through
  `BinaryGadget.fanoutWithRefresh`, giving `t`-SNI (`iswSquare_isTSNI`) and ISW `t`-probing
  security (`iswSquare_isTProbingSecure`) with exact squaring correctness (`decode_iswSquare`).
* **Checked negative attack witness (`brokenMul`)**: a functionally correct masked multiplication
  gadget whose output shares alone are uniformly distributed (`brokenMul_outputDist`), yet which
  forms an unmasked cross-term sum internally. A single internal probe (`t = 1`) distinguishes
  secret `0` from secret `1` with exact `Game.advantage = 1` (`brokenMul_attack_advantage_one`),
  refuting `1`-probing security (`not_brokenMul_isTProbingSecure`).

## Main definitions

* `Cslib.Crypto.Primitives.Masking.PairIdx`: strictly ordered pairs `(lo, hi)` of share indices.
* `Cslib.Crypto.Primitives.Masking.AddWire`, `Cslib.Crypto.Primitives.Masking.maskedAdd`:
  sharewise masked addition gadget.
* `Cslib.Crypto.Primitives.Masking.RefreshWire`, `Cslib.Crypto.Primitives.Masking.iswRefreshOutput`,
  `Cslib.Crypto.Primitives.Masking.iswRefresh`: ISW pairwise mask refresh gadget.
* `Cslib.Crypto.Primitives.Masking.MulWire`, `Cslib.Crypto.Primitives.Masking.iswMulOutput`,
  `Cslib.Crypto.Primitives.Masking.iswMul`: ISW masked multiplication gadget.
* `Cslib.Crypto.Primitives.Masking.iswSquare`: refresh-protected `t`-SNI masked squaring gadget.
* `Cslib.Crypto.Primitives.Masking.BrokenMulWire`, `Cslib.Crypto.Primitives.Masking.brokenMul`:
  functionally correct unmasked-cross-term multiplication gadget broken by 1 probe.

## Main results

* `Cslib.Crypto.Primitives.Masking.maskedAdd_correct`,
  `Cslib.Crypto.Primitives.Masking.maskedAdd_isTPINI`: correctness and `t`-PINI of `maskedAdd`.
* `Cslib.Crypto.Primitives.Masking.decode_iswRefresh`,
  `Cslib.Crypto.Primitives.Masking.iswRefresh_isTSNI`: correctness and arbitrary-order `t`-SNI of
  `iswRefresh`.
* `Cslib.Crypto.Primitives.Masking.decode_iswMul`,
  `Cslib.Crypto.Primitives.Masking.iswMul_isTSNI`: correctness and arbitrary-order `t`-SNI of
  `iswMul`.
* `Cslib.Crypto.Primitives.Masking.iswSquare_isTSNI`,
  `Cslib.Crypto.Primitives.Masking.iswSquare_isTProbingSecure`,
  `Cslib.Crypto.Primitives.Masking.decode_iswSquare`: composed `t`-SNI masked squaring.
* `Cslib.Crypto.Primitives.Masking.brokenMul_correct`,
  `Cslib.Crypto.Primitives.Masking.brokenMul_attack_advantage_one`,
  `Cslib.Crypto.Primitives.Masking.not_brokenMul_isTProbingSecure`: checked single-probe attack
  with exact `Game.advantage = 1`.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

open Cslib.Crypto Cslib.Probability

/-! ### Pair indices and shared algebraic/bijection helpers -/

/-- Strictly ordered pair `(lo, hi)` of share indices (`lo < hi`) indexing one fresh random mask
`r_{lo, hi}` in ISW refresh and multiplication gadgets. -/
@[ext]
structure PairIdx (d : ℕ) where
  /-- Smaller share index. -/
  lo : Fin (d + 1)
  /-- Larger share index. -/
  hi : Fin (d + 1)
  /-- Strict ordering `lo < hi`. -/
  lt : lo < hi
deriving DecidableEq

instance instFintypePairIdx (d : ℕ) : Fintype (PairIdx d) :=
  Fintype.ofEquiv { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 }
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.lo, p.hi), p.lt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical ordered pair from two distinct share indices `i ≠ j`. -/
private def mkPair {d : ℕ} (i j : Fin (d + 1)) (hne : i ≠ j) : PairIdx d :=
  if h : i < j then
    ⟨i, j, h⟩
  else
    ⟨j, i, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private theorem mkPair_of_lt {d : ℕ} {i j : Fin (d + 1)} (h : i < j) :
    mkPair i j h.ne = ⟨i, j, h⟩ := by
  simp [mkPair, h]

private theorem mkPair_of_gt {d : ℕ} {i j : Fin (d + 1)} (h : j < i) :
    mkPair i j h.ne' = ⟨j, i, h⟩ := by
  simp [mkPair, not_lt.mpr h.le]

private theorem mkPair_eq_iff {d : ℕ} {i j : Fin (d + 1)} (hne : i ≠ j) (p : PairIdx d) :
    mkPair i j hne = p ↔ (i = p.lo ∧ j = p.hi) ∨ (i = p.hi ∧ j = p.lo) := by
  by_cases h : i < j
  · simp only [mkPair, h, ↓reduceDIte, PairIdx.ext_iff]
    constructor
    · intro hp
      exact Or.inl hp
    · rintro (hp | ⟨rfl, rfl⟩)
      · exact hp
      · exact absurd (lt_trans h p.lt) (lt_irrefl _)
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp only [mkPair, h, ↓reduceDIte, PairIdx.ext_iff]
    constructor
    · intro hp
      exact Or.inr ⟨hp.2, hp.1⟩
    · rintro (⟨rfl, rfl⟩ | hp)
      · exact absurd (lt_trans hji p.lt) (lt_irrefl _)
      · exact ⟨hp.2, hp.1⟩

private theorem eq_of_mkPair_eq_pad {d : ℕ} {O_out : Finset (Fin (d + 1))}
    {x y j k : Fin (d + 1)} (hx : x ∈ O_out) (hk : k ∉ O_out)
    (hne₁ : x ≠ j) (hne₂ : y ≠ k) (h : mkPair y k hne₂ = mkPair x j hne₁) :
    y = x ∧ k = j := by
  have h1 := (mkPair_eq_iff hne₂ (mkPair x j hne₁)).mp h
  have h2 := (mkPair_eq_iff hne₁ (mkPair x j hne₁)).mp rfl
  rcases h1 with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · rcases h2 with ⟨hl', hr'⟩ | ⟨hr', hl'⟩
    · exact ⟨hl.trans hl'.symm, hr.trans hr'.symm⟩
    · exact absurd (hr.trans hr'.symm ▸ hx) hk
  · rcases h2 with ⟨hl', hr'⟩ | ⟨hr', hl'⟩
    · exact absurd (hl.trans hl'.symm ▸ hx) hk
    · exact ⟨hr.trans hr'.symm, hl.trans hl'.symm⟩

private theorem sum_lt_eq_sum_pairs {F : Type*} [AddCommMonoid F] {d : ℕ}
    (f : Fin (d + 1) → Fin (d + 1) → F) :
    ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j =
      ∑ p : PairIdx d, f p.lo p.hi := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x hx => ⟨x.1, x.2, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    exact Sigma.ext (congrArg PairIdx.lo h) (heq_of_eq (congrArg PairIdx.hi h))
  · intro p _
    exact ⟨⟨p.lo, p.hi⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.lt⟩⟩, rfl⟩

/-- Double sum over `Fin (d + 1) × Fin (d + 1)` splits into diagonal entries plus paired
off-diagonal sums `f p.lo p.hi + f p.hi p.lo`. -/
private theorem sum_fin_sq_eq_diag_add_pairs {F : Type*} [AddCommMonoid F] {d : ℕ}
    (f : Fin (d + 1) → Fin (d + 1) → F) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), f i j =
      (∑ i : Fin (d + 1), f i i) + ∑ p : PairIdx d, (f p.lo p.hi + f p.hi p.lo) := by
  have hsplit : ∀ i : Fin (d + 1),
      ∑ j : Fin (d + 1), f i j =
        f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdisj : Disjoint (Finset.univ.filter fun j => i < j)
        (Finset.univ.filter fun j => j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl _)
    have hunion : Finset.univ.erase i =
        (Finset.univ.filter fun j => i < j) ∪ (Finset.univ.filter fun j => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_gt_or_lt
    rw [hunion, Finset.sum_union hdisj, add_assoc]
  have hgt : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j =
      ∑ p : PairIdx d, f p.hi p.lo := by
    calc ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if j < i then f i j else 0 := by
            simp only [Finset.sum_filter]
      _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1), if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin (d + 1), ∑ i ∈ Finset.univ.filter (fun i => j < i), f i j := by
            simp only [Finset.sum_filter]
      _ = ∑ p : PairIdx d, f p.hi p.lo := sum_lt_eq_sum_pairs fun j i => f i j
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [add_assoc, sum_lt_eq_sum_pairs, hgt]

/-- Sign involution on an additive commutative group (`true ↦ -x`, `false ↦ x`). -/
private def signed {F : Type*} [AddCommGroup F] (b : Bool) (x : F) : F :=
  if b then -x else x

private theorem signed_signed {F : Type*} [AddCommGroup F] (b : Bool) (x : F) :
    signed b (signed b x) = x := by
  cases b <;> simp [signed]

private theorem signed_add {F : Type*} [AddCommGroup F] (b : Bool) (x y : F) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [signed, add_comm]

/-- If every fiber `f a` has cardinality at most `1`, then `(s.biUnion f).card ≤ s.card`. -/
private theorem card_biUnion_le_card {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (hf : ∀ a ∈ s, (f a).card ≤ 1) :
    (s.biUnion f).card ≤ s.card := by
  calc (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, 1 := Finset.sum_le_sum hf
    _ = s.card := by simp

/-- Stage-2 partner selection: whenever `|O_out| + |A| + |P_used| ≤ t`, every index `i` has a
partner `k ∉ O_out ∪ A` whose pair `{i, k}` avoids `P_used`. -/
private theorem exists_pad_partner {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) (hbound : O_out.card + A.card + P_used.card ≤ t)
    (i : Fin (t + 1)) :
    ∃ k : Fin (t + 1), k ∉ O_out ∧ k ∉ A ∧
      ∀ hne : i ≠ k, mkPair i k hne ∉ P_used := by
  let incident : Finset (Fin (t + 1)) :=
    P_used.biUnion fun p => if p.lo = i then {p.hi} else if p.hi = i then {p.lo} else ∅
  have hinc : incident.card ≤ P_used.card :=
    card_biUnion_le_card P_used _ fun p _ => by split_ifs <;> simp
  obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), k ∉ O_out ∪ A ∪ incident := by
    finset_card [O_out, A, incident]
  simp only [Finset.mem_union, not_or] at hk
  refine ⟨k, hk.1.1, hk.1.2, fun hne hmem => ?_⟩
  apply hk.2
  refine Finset.mem_biUnion.mpr ⟨mkPair i k hne, hmem, ?_⟩
  by_cases hlt : i < k
  · simp [mkPair_of_lt hlt]
  · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp [mkPair_of_gt hgt, hgt.ne]

/-- Bundled private-pad assignment for output indices `O_out \ A` avoiding `A` and `P_used`. -/
private structure PadAssignment {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) where
  partner : ↥(O_out \ A) → Fin (t + 1)
  not_mem_out : ∀ x, partner x ∉ O_out
  not_mem_rows : ∀ x, partner x ∉ A
  ne_self : ∀ x, x.val ≠ partner x
  pair_not_used : ∀ x, mkPair x.val (partner x) (ne_self x) ∉ P_used

private noncomputable def mkPadAssignment {t : ℕ} (O_out A : Finset (Fin (t + 1)))
    (P_used : Finset (PairIdx t)) (hbound : O_out.card + A.card + P_used.card ≤ t) :
    PadAssignment O_out A P_used where
  partner x := Classical.choose (exists_pad_partner O_out A P_used hbound x.val)
  not_mem_out x := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).1
  not_mem_rows x := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).2.1
  ne_self x h := (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).1
    (h ▸ (Finset.mem_sdiff.mp x.property).1)
  pair_not_used x :=
    (Classical.choose_spec (exists_pad_partner O_out A P_used hbound x.val)).2.2 _

private def PadAssignment.padPair {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (x : ↥(O_out \ A)) : PairIdx t :=
  mkPair x.val (P.partner x) (P.ne_self x)

private theorem PadAssignment.padPair_injective {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used) :
    Function.Injective P.padPair := fun x y hxy =>
  Subtype.ext (eq_of_mkPair_eq_pad (Finset.mem_sdiff.mp y.property).1 (P.not_mem_out x)
    (P.ne_self y) (P.ne_self x) hxy).1

private theorem PadAssignment.padPair_nonA {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (y : ↥(O_out \ A)) {q : PairIdx t} (hq : P.padPair y = q) :
    q.lo ∉ A ∧ q.hi ∉ A := by
  have hyA : y.val ∉ A := (Finset.mem_sdiff.mp y.property).2
  have hpkA : P.partner y ∉ A := P.not_mem_rows y
  rcases (mkPair_eq_iff (P.ne_self y) q).mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hyA, h2 ▸ hpkA⟩
  · exact ⟨h2 ▸ hpkA, h1 ▸ hyA⟩

private theorem PadAssignment.nonpad_other {t : ℕ} {O_out A : Finset (Fin (t + 1))}
    {P_used : Finset (PairIdx t)} (P : PadAssignment O_out A P_used)
    (x : ↥(O_out \ A)) (j : Fin (t + 1)) (hne : x.val ≠ j) (hjk : j ≠ P.partner x)
    (y : ↥(O_out \ A)) : P.padPair y ≠ mkPair x.val j hne := by
  intro hy
  obtain ⟨hyx, hkj⟩ := eq_of_mkPair_eq_pad (Finset.mem_sdiff.mp x.property).1 (P.not_mem_out y)
    hne (P.ne_self y) hy
  have hyx' : y = x := Subtype.ext hyx
  subst hyx'
  exact hjk hkj.symm

/-- Zero-extended sharing agreeing with `a` on `I` and `0` outside `I`. -/
private def zeroExtend {F : Type*} [Zero F] {d : ℕ} (I : Finset (Fin (d + 1)))
    (aI : ↥I → F) : Sharing F d :=
  fun i => if h : i ∈ I then aI ⟨i, h⟩ else 0

private theorem zeroExtend_restrict_eq {F : Type*} [Zero F] {d : ℕ}
    {I : Finset (Fin (d + 1))} (a : Sharing F d) {i : Fin (d + 1)} (hi : i ∈ I) :
    zeroExtend I (I.restrict a) i = a i := by
  simp [zeroExtend, hi]

/-- Stage-2 triangular bijection on `PairIdx t → F`: shifts each private output pad `padPair x`
(`x ∈ O_out \ A`) by a value `delta x r` depending only on non-pad coordinates, leaving all
non-pad coordinates unchanged. -/
private noncomputable def stage2Equiv {F : Type*} [AddCommGroup F] {t : ℕ}
    {O_out A : Finset (Fin (t + 1))} (padPair : ↥(O_out \ A) → PairIdx t)
    (hinj : Function.Injective padPair)
    (delta : ↥(O_out \ A) → (PairIdx t → F) → F)
    (hdelta : ∀ x r₁ r₂,
      (∀ q, (∀ y, padPair y ≠ q) → r₁ q = r₂ q) → delta x r₁ = delta x r₂) :
    (PairIdx t → F) ≃ (PairIdx t → F) where
  toFun r := open Classical in Function.extend padPair (fun x => r (padPair x) + delta x r) r
  invFun r := open Classical in Function.extend padPair (fun x => r (padPair x) - delta x r) r
  left_inv r := by
    classical
    funext q
    dsimp only
    by_cases h : ∃ x, padPair x = q
    · obtain ⟨x, rfl⟩ := h
      have hd : delta x (Function.extend padPair (fun y => r (padPair y) + delta y r) r) =
          delta x r := hdelta x _ _ fun q' hq' =>
        Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hq' y hy
      rw [hinj.extend_apply, hinj.extend_apply, hd, add_sub_cancel_right]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
  right_inv r := by
    classical
    funext q
    dsimp only
    by_cases h : ∃ x, padPair x = q
    · obtain ⟨x, rfl⟩ := h
      have hd : delta x (Function.extend padPair (fun y => r (padPair y) - delta y r) r) =
          delta x r := hdelta x _ _ fun q' hq' =>
        Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hq' y hy
      rw [hinj.extend_apply, hinj.extend_apply, hd, sub_add_cancel]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]

private theorem stage2Equiv_apply_nonpad {F : Type*} [AddCommGroup F] {t : ℕ}
    {O_out A : Finset (Fin (t + 1))} (padPair : ↥(O_out \ A) → PairIdx t)
    (hinj : Function.Injective padPair)
    (delta : ↥(O_out \ A) → (PairIdx t → F) → F)
    (hdelta : ∀ x r₁ r₂,
      (∀ q, (∀ y, padPair y ≠ q) → r₁ q = r₂ q) → delta x r₁ = delta x r₂)
    (r : PairIdx t → F) {q : PairIdx t} (hq : ∀ y, padPair y ≠ q) :
    stage2Equiv padPair hinj delta hdelta r q = r q := by
  classical
  dsimp only [stage2Equiv, Equiv.coe_fn_mk]
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hq y hy

private theorem stage2Equiv_apply_pad {F : Type*} [AddCommGroup F] {t : ℕ}
    {O_out A : Finset (Fin (t + 1))} (padPair : ↥(O_out \ A) → PairIdx t)
    (hinj : Function.Injective padPair)
    (delta : ↥(O_out \ A) → (PairIdx t → F) → F)
    (hdelta : ∀ x r₁ r₂,
      (∀ q, (∀ y, padPair y ≠ q) → r₁ q = r₂ q) → delta x r₁ = delta x r₂)
    (r : PairIdx t → F) (x : ↥(O_out \ A)) :
    stage2Equiv padPair hinj delta hdelta r (padPair x) = r (padPair x) + delta x r := by
  classical
  dsimp only [stage2Equiv, Equiv.coe_fn_mk]
  exact hinj.extend_apply _ _ x

/-! ### 1. Sharewise masked addition (`maskedAdd`) -/

/-- Probeable internal wires of sharewise masked addition: individual input shares `a_i`, `b_i`. -/
inductive AddWire (d : ℕ) where
  /-- Wire carrying share `a i` of the first input. -/
  | inA : Fin (d + 1) → AddWire d
  /-- Wire carrying share `b i` of the second input. -/
  | inB : Fin (d + 1) → AddWire d
deriving DecidableEq

/-- Share index touched by an `AddWire`. -/
private def addWireIdx {d : ℕ} : AddWire d → Fin (d + 1)
  | .inA i => i
  | .inB i => i

/-- Deterministic sharewise masked addition gadget over an additive commutative group `F`. -/
@[expose] noncomputable def maskedAdd (F : Type*) [AddCommGroup F] (d : ℕ) :
    BinaryGadget F d (AddWire d) where
  eval a b :=
    PMF.pure ⟨fun
      | .inA i => a i
      | .inB i => b i,
    a + b⟩

/-- Every execution trace of `maskedAdd` decodes to `decode a + decode b`. -/
theorem maskedAdd_correct {F : Type*} [AddCommGroup F] {d : ℕ} (a b : Sharing F d)
    {tr : GadgetTrace F d (AddWire d)} (htr : tr ∈ ((maskedAdd F d).eval a b).support) :
    decode tr.output = decode a + decode b := by
  simp only [maskedAdd, PMF.support_pure, Set.mem_singleton_iff] at htr
  subst htr
  exact decode_add a b

/-- Sharewise masked addition is `t`-PINI for every masking order `d` and probe bound `t`. -/
theorem maskedAdd_isTPINI (F : Type*) [AddCommGroup F] (d t : ℕ) :
    (maskedAdd F d).IsTPINI t := by
  intro O_int O_out _
  let S : Finset (Fin (d + 1)) := O_int.image addWireIdx
  refine ⟨S, fun aS bS => PMF.pure
    ⟨fun w => match hw : w.val with
      | .inA i => aS ⟨i, Finset.mem_union_left O_out
          (Finset.mem_image.mpr ⟨.inA i, hw ▸ w.property, rfl⟩)⟩
      | .inB i => bS ⟨i, Finset.mem_union_left O_out
          (Finset.mem_image.mpr ⟨.inB i, hw ▸ w.property, rfl⟩)⟩,
     fun i => aS ⟨i.val, Finset.mem_union_right S i.property⟩ +
       bS ⟨i.val, Finset.mem_union_right S i.property⟩⟩,
    Finset.card_image_le, fun a b => ?_⟩
  simp only [BinaryGadget.observe, maskedAdd, PMF.pure_map]
  congr 1
  ext ⟨w, hw⟩
  · cases w with
    | inA _ => rfl
    | inB _ => rfl
  · rfl

/-! ### 2. ISW mask refresh (`iswRefresh`) -/

/-- Probeable internal wires of the ISW pairwise mask refresh gadget: input shares `a_i`, fresh
random masks `r_{i,j}`, and row partial sums `partialSum i k`. -/
inductive RefreshWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → RefreshWire d
  /-- Fresh random mask `r p` for ordered pair `p = (lo, hi)`. -/
  | rand : PairIdx d → RefreshWire d
  /-- Partial sum of row `i` accumulating columns `j ≤ k`. -/
  | partialSum : Fin (d + 1) → Fin (d + 1) → RefreshWire d
deriving DecidableEq

/-- Entry `(i, j)` of the ISW refresh matrix: `a i` on the diagonal, `-r_{i,j}` for `i < j`,
and `+r_{j,i}` for `j < i`. -/
@[expose] def refreshEntry {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) (i j : Fin (d + 1)) : F :=
  if h : i < j then
    -r ⟨i, j, h⟩
  else if h' : j < i then
    r ⟨j, i, h'⟩
  else
    a i

/-- Output sharing of ISW mask refresh on input `a` with pairwise randomness `r`. -/
@[expose] def iswRefreshOutput {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) : Sharing F d :=
  fun i => ∑ j : Fin (d + 1), refreshEntry a r i j

/-- Full execution trace of `iswRefresh` on input sharing `a` and randomness `r`. -/
@[expose] def iswRefreshTrace {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) : GadgetTrace F d (RefreshWire d) where
  wires
    | .inA i => a i
    | .rand p => r p
    | .partialSum i k => ∑ j ∈ Finset.univ.filter (· ≤ k), refreshEntry a r i j
  output := iswRefreshOutput a r

/-- ISW pairwise mask refresh gadget of order `d` over a finite additive commutative group `F`. -/
@[expose] noncomputable def iswRefresh (F : Type*) [AddCommGroup F] [Fintype F] (d : ℕ) :
    UnaryGadget F d (RefreshWire d) where
  eval a := (PMF.uniformOfFintype (PairIdx d → F)).map (iswRefreshTrace a)

/-- Exact correctness of ISW mask refresh for all inputs and all randomness: the output sharing
decodes to `decode a`. -/
theorem decode_iswRefresh {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) :
    decode (iswRefreshOutput a r) = decode a := by
  unfold decode iswRefreshOutput
  rw [sum_fin_sq_eq_diag_add_pairs (refreshEntry a r)]
  have hdiag : ∀ i : Fin (d + 1), refreshEntry a r i i = a i := fun i => by
    simp [refreshEntry]
  have hpairs : ∀ p : PairIdx d, refreshEntry a r p.lo p.hi + refreshEntry a r p.hi p.lo = 0 :=
    fun p => by
      simp [refreshEntry, p.lt, not_lt.mpr p.lt.le]
  simp [hdiag, hpairs]

/-- Every execution trace of `iswRefresh` decodes to `decode a`. -/
theorem iswRefresh_correct {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (a : Sharing F d) {tr : GadgetTrace F d (RefreshWire d)}
    (htr : tr ∈ ((iswRefresh F d).eval a).support) :
    decode tr.output = decode a := by
  simp only [iswRefresh, PMF.mem_support_map_iff] at htr
  obtain ⟨r, _, rfl⟩ := htr
  exact decode_iswRefresh a r

private theorem iswRefreshOutput_split {F : Type*} [AddCommGroup F] {d : ℕ}
    (a : Sharing F d) (r : PairIdx d → F) {i k : Fin (d + 1)} (hne : i ≠ k) :
    iswRefreshOutput a r i =
      signed (decide (i < k)) (r (mkPair i k hne)) +
        ∑ j ∈ Finset.univ.erase k, refreshEntry a r i j := by
  unfold iswRefreshOutput
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_comm]
  congr 1
  by_cases hlt : i < k
  · simp [refreshEntry, hlt, signed, mkPair_of_lt hlt]
  · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp [refreshEntry, hlt, hgt, signed, mkPair_of_gt hgt]

/-- **ISW mask refresh is `t`-SNI for arbitrary masking order `t`** (Barthe et al., CCS 2016). -/
theorem iswRefresh_isTSNI (F : Type*) [AddCommGroup F] [Fintype F] (t : ℕ) :
    (iswRefresh F t).IsTSNI t := by
  intro O_int O_out hle
  classical
  let A : Finset (Fin (t + 1)) :=
    O_int.biUnion fun w => match w with
      | .partialSum i _ => {i}
      | _ => ∅
  let I : Finset (Fin (t + 1)) :=
    O_int.biUnion fun w => match w with
      | .inA i => {i}
      | .partialSum i _ => {i}
      | .rand _ => ∅
  let P_used : Finset (PairIdx t) :=
    O_int.biUnion fun w => match w with
      | .rand p => {p}
      | _ => ∅
  have hI_card : I.card ≤ O_int.card :=
    card_biUnion_le_card O_int _ fun w _ => by cases w <;> simp
  have hAP_card : A.card + P_used.card ≤ O_int.card := by
    have hA : A.card ≤ ∑ w ∈ O_int, (match w with | .partialSum _ _ => (1 : ℕ) | _ => 0) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => by cases w <;> simp)
    have hP : P_used.card ≤ ∑ w ∈ O_int, (match w with | .rand _ => (1 : ℕ) | _ => 0) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => by cases w <;> simp)
    have hsum : (∑ w ∈ O_int, (match w with | .partialSum _ _ => (1 : ℕ) | _ => 0)) +
        (∑ w ∈ O_int, (match w with | .rand _ => (1 : ℕ) | _ => 0)) ≤ O_int.card := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _w ∈ O_int, 1 := Finset.sum_le_sum fun w _ => by cases w <;> simp
        _ = O_int.card := by simp
    omega
  refine ⟨I, fun aI => (iswRefresh F t).observe O_int O_out (zeroExtend I aI), hI_card, fun a => ?_⟩
  let a₀ : Sharing F t := zeroExtend I (I.restrict a)
  let P := mkPadAssignment O_out A P_used (by omega)
  let rest : Sharing F t → (PairIdx t → F) → ↥(O_out \ A) → F := fun s r x =>
    ∑ j ∈ Finset.univ.erase (P.partner x), refreshEntry s r x.val j
  have hrest_indep : ∀ s x r₁ r₂,
      (∀ q, (∀ y, P.padPair y ≠ q) → r₁ q = r₂ q) → rest s r₁ x = rest s r₂ x := by
    intro s x r₁ r₂ hr
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ P.partner x := (Finset.mem_erase.mp hj).1
    by_cases hlt : x.val < j
    · simp only [refreshEntry, hlt, ↓reduceDIte]
      have hq := P.nonpad_other x j hlt.ne hjk
      rw [mkPair_of_lt hlt] at hq
      rw [hr _ hq]
    · by_cases hgt : j < x.val
      · simp only [refreshEntry, hlt, hgt, ↓reduceDIte]
        have hq := P.nonpad_other x j hgt.ne' hjk
        rw [mkPair_of_gt hgt] at hq
        rw [hr _ hq]
      · simp [refreshEntry, hlt, hgt]
  let delta : ↥(O_out \ A) → (PairIdx t → F) → F := fun x r =>
    signed (decide (x.val < P.partner x)) (rest a r x - rest a₀ r x)
  have hdelta : ∀ x r₁ r₂,
      (∀ q, (∀ y, P.padPair y ≠ q) → r₁ q = r₂ q) → delta x r₁ = delta x r₂ := by
    intro x r₁ r₂ hr
    simp only [delta, hrest_indep a x r₁ r₂ hr, hrest_indep a₀ x r₁ r₂ hr]
  let φ := stage2Equiv P.padPair P.padPair_injective delta hdelta
  have hrowA_entry : ∀ r (i j : Fin (t + 1)), i ∈ A →
      refreshEntry a r i j = refreshEntry a₀ (φ r) i j := by
    intro r i j hiA
    have hiI : i ∈ I := by
      rcases Finset.mem_biUnion.mp hiA with ⟨w, hwO, hwi⟩
      cases w with
      | partialSum i' k =>
        have hi' : i = i' := Finset.mem_singleton.mp hwi
        subst hi'
        exact Finset.mem_biUnion.mpr ⟨.partialSum i k, hwO, Finset.mem_singleton_self i⟩
      | inA _ => simp at hwi
      | rand _ => simp at hwi
    by_cases hlt : i < j
    · simp only [refreshEntry, hlt, ↓reduceDIte]
      have hnonpad : ∀ y, P.padPair y ≠ ⟨i, j, hlt⟩ := fun y hy => (P.padPair_nonA y hy).1 hiA
      rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta r hnonpad]
    · by_cases hgt : j < i
      · simp only [refreshEntry, hlt, hgt, ↓reduceDIte]
        have hnonpad : ∀ y, P.padPair y ≠ ⟨j, i, hgt⟩ := fun y hy => (P.padPair_nonA y hy).2 hiA
        rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta r hnonpad]
      · simp only [refreshEntry, hlt, hgt, ↓reduceDIte]
        exact (zeroExtend_restrict_eq a hiI).symm
  simp only [UnaryGadget.observe, iswRefresh]
  relabel_uniform φ with r
  apply ProbeView.ext
  · funext ⟨w, hw⟩
    cases w with
    | inA i =>
      have hiI : i ∈ I := Finset.mem_biUnion.mpr ⟨.inA i, hw, Finset.mem_singleton_self i⟩
      exact (zeroExtend_restrict_eq a hiI).symm
    | rand p =>
      have hpP : p ∈ P_used := Finset.mem_biUnion.mpr ⟨.rand p, hw, Finset.mem_singleton_self p⟩
      have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => P.pair_not_used y (by
        change P.padPair y ∈ P_used
        rw [hy]
        exact hpP)
      exact (stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta r hnonpad).symm
    | partialSum i k =>
      have hiA : i ∈ A := Finset.mem_biUnion.mpr ⟨.partialSum i k, hw, Finset.mem_singleton_self i⟩
      change ∑ j ∈ Finset.univ.filter (· ≤ k), refreshEntry a r i j =
        ∑ j ∈ Finset.univ.filter (· ≤ k), refreshEntry a₀ (φ r) i j
      exact Finset.sum_congr rfl fun j _ => hrowA_entry r i j hiA
  · funext ⟨i, hi⟩
    by_cases hiA : i ∈ A
    · change ∑ j : Fin (t + 1), refreshEntry a r i j =
        ∑ j : Fin (t + 1), refreshEntry a₀ (φ r) i j
      exact Finset.sum_congr rfl fun j _ => hrowA_entry r i j hiA
    · let x : ↥(O_out \ A) := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiA⟩⟩
      change iswRefreshOutput a r x.val = iswRefreshOutput a₀ (φ r) x.val
      rw [iswRefreshOutput_split a r (P.ne_self x), iswRefreshOutput_split a₀ (φ r) (P.ne_self x)]
      have hrest_eq : rest a₀ (φ r) x = rest a₀ r x :=
        hrest_indep a₀ x (φ r) r fun q hq =>
          stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta r hq
      change signed (decide (x.val < P.partner x)) (r (P.padPair x)) + rest a r x =
        signed (decide (x.val < P.partner x)) (φ r (P.padPair x)) + rest a₀ (φ r) x
      rw [stage2Equiv_apply_pad, hrest_eq, signed_add, signed_signed]
      abel

/-! ### 3. ISW masked multiplication (`iswMul`) -/

/-- Probeable internal wires of the ISW masked multiplication gadget for order `d`:
input shares `a_i`, `b_i`, all products `a_i * b_j`, random masks `r_{i,j}`, intermediate
sums `r_{i,j} + a_i * b_j`, masked cross-terms `z_{i,j} = (r_{i,j} + a_i * b_j) + a_j * b_i`,
and every row partial sum `partialSum i k`. -/
inductive MulWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → MulWire d
  /-- Input share `b j`. -/
  | inB : Fin (d + 1) → MulWire d
  /-- Cross or diagonal product `a i * b j`. -/
  | prod : Fin (d + 1) → Fin (d + 1) → MulWire d
  /-- Random mask `r p` for ordered pair `p = (lo, hi)`. -/
  | rand : PairIdx d → MulWire d
  /-- Intermediate masked cross-term `r p + a p.lo * b p.hi`. -/
  | midCross : PairIdx d → MulWire d
  /-- Full masked cross-term `z_p = (r p + a p.lo * b p.hi) + a p.hi * b p.lo`. -/
  | maskedCross : PairIdx d → MulWire d
  /-- Row partial sum accumulating columns `j ≤ k` of row `i`. -/
  | partialSum : Fin (d + 1) → Fin (d + 1) → MulWire d
deriving DecidableEq

/-- Entry `(i, j)` of the ISW multiplication matrix: `a i * b i` on the diagonal, `-r_{i,j}` for
`i < j`, and `z_{j,i} = (r_{j,i} + a j * b i) + a i * b j` for `j < i`. -/
@[expose] def mulEntry {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) (i j : Fin (d + 1)) : F :=
  if h : i < j then
    -r ⟨i, j, h⟩
  else if h' : j < i then
    (r ⟨j, i, h'⟩ + a j * b i) + a i * b j
  else
    a i * b i

/-- Output sharing of ISW masked multiplication on inputs `(a, b)` with pairwise randomness `r`. -/
@[expose] def iswMulOutput {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) : Sharing F d :=
  fun i => ∑ j : Fin (d + 1), mulEntry a b r i j

/-- Full execution trace of `iswMul` on inputs `(a, b)` and randomness `r`. -/
@[expose] def iswMulTrace {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) : GadgetTrace F d (MulWire d) where
  wires
    | .inA i => a i
    | .inB j => b j
    | .prod i j => a i * b j
    | .rand p => r p
    | .midCross p => r p + a p.lo * b p.hi
    | .maskedCross p => (r p + a p.lo * b p.hi) + a p.hi * b p.lo
    | .partialSum i k => ∑ j ∈ Finset.univ.filter (· ≤ k), mulEntry a b r i j
  output := iswMulOutput a b r

/-- ISW masked multiplication gadget of order `d` over any finite commutative ring `F`. -/
@[expose] noncomputable def iswMul (F : Type*) [CommRing F] [Fintype F] (d : ℕ) :
    BinaryGadget F d (MulWire d) where
  eval a b := (PMF.uniformOfFintype (PairIdx d → F)).map (iswMulTrace a b)

/-- Exact functional correctness of ISW masked multiplication for all inputs and all randomness:
`decode (iswMulOutput a b r) = decode a * decode b`. -/
theorem decode_iswMul {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) :
    decode (iswMulOutput a b r) = decode a * decode b := by
  unfold decode iswMulOutput
  rw [sum_fin_sq_eq_diag_add_pairs (mulEntry a b r), Finset.sum_mul_sum,
    sum_fin_sq_eq_diag_add_pairs (fun i j => a i * b j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [mulEntry]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mulEntry, p.lt, ↓reduceDIte, not_lt.mpr p.lt.le]
    abel

/-- Every execution trace of `iswMul` decodes to `decode a * decode b`. -/
theorem iswMul_correct {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (a b : Sharing F d) {tr : GadgetTrace F d (MulWire d)}
    (htr : tr ∈ ((iswMul F d).eval a b).support) :
    decode tr.output = decode a * decode b := by
  simp only [iswMul, PMF.mem_support_map_iff] at htr
  obtain ⟨r, _, rfl⟩ := htr
  exact decode_iswMul a b r

/-! #### Two-pass index selection helpers for `iswMul_isTSNI` -/

private def mulPairOf {d : ℕ} : MulWire d → Option (PairIdx d)
  | .rand p => some p
  | .midCross p => some p
  | .maskedCross p => some p
  | _ => none

private def mulRest {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) (i k : Fin (d + 1)) : F :=
  (∑ j ∈ Finset.univ.erase k, mulEntry a b r i j) +
    if i < k then 0 else a k * b i + a i * b k

private theorem iswMulOutput_split {F : Type*} [CommRing F] {d : ℕ}
    (a b : Sharing F d) (r : PairIdx d → F) {i k : Fin (d + 1)} (hne : i ≠ k) :
    iswMulOutput a b r i =
      signed (decide (i < k)) (r (mkPair i k hne)) + mulRest a b r i k := by
  unfold iswMulOutput mulRest
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  by_cases hlt : i < k
  · simp only [mulEntry, hlt, ↓reduceDIte, ↓reduceIte, add_zero, signed, decide_true,
      mkPair_of_lt hlt]
    abel
  · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp only [mulEntry, hlt, hgt, ↓reduceDIte, ↓reduceIte, signed, decide_false,
      Bool.false_eq_true, mkPair_of_gt hgt]
    abel

private def mulG₁ {t : ℕ} (O_int : Finset (MulWire t)) : Finset (MulWire t) :=
  O_int.filter fun w => (mulPairOf w).isNone

private def mulG₂ {t : ℕ} (O_int : Finset (MulWire t)) : Finset (MulWire t) :=
  O_int.filter fun w => (mulPairOf w).isSome

private theorem card_mulG₁_add_mulG₂ {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulG₁ O_int).card + (mulG₂ O_int).card = O_int.card := by
  have hdisj : Disjoint (mulG₁ O_int) (mulG₂ O_int) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    cases h : mulPairOf w <;> simp [h] at h1' h2'
  have hunion : mulG₁ O_int ∪ mulG₂ O_int = O_int := by
    ext w
    simp only [mulG₁, mulG₂, Finset.mem_union, Finset.mem_filter]
    cases mulPairOf w <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private def mulRows {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  (mulG₁ O_int).biUnion fun w => match w with
    | .partialSum i _ => {i}
    | _ => ∅

private def mulG₂p {t : ℕ} (O_int : Finset (MulWire t)) (p : PairIdx t) : Finset (MulWire t) :=
  (mulG₂ O_int).filter fun w => mulPairOf w = some p

private def mulExtra {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  Finset.univ.biUnion fun p : PairIdx t =>
    if 2 ≤ (mulG₂p O_int p).card then
      {p.lo, p.hi}
    else if (mulG₂p O_int p).card = 1 then
      if p.lo ∈ mulRows O_int then {p.hi}
      else if p.hi ∈ mulRows O_int then {p.lo}
      else ∅
    else
      ∅

private def mulIa {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  ((mulG₁ O_int).biUnion fun w => match w with
    | .inA i => {i}
    | .prod i _ => {i}
    | .partialSum i _ => {i}
    | _ => ∅) ∪ mulExtra O_int

private def mulIb {t : ℕ} (O_int : Finset (MulWire t)) : Finset (Fin (t + 1)) :=
  ((mulG₁ O_int).biUnion fun w => match w with
    | .inB j => {j}
    | .prod _ j => {j}
    | .partialSum i _ => {i}
    | _ => ∅) ∪ mulExtra O_int

private def mulPairUsed {t : ℕ} (O_int : Finset (MulWire t)) : Finset (PairIdx t) :=
  (mulG₂ O_int).biUnion fun w => match mulPairOf w with
    | some p => {p}
    | none => ∅

private theorem card_mulExtra_le {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulExtra O_int).card ≤ (mulG₂ O_int).card := by
  have hsum : ∑ p : PairIdx t, (mulG₂p O_int p).card = (mulG₂ O_int).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := mulG₂ O_int)
      (t := Finset.univ.image some) (g := mulPairOf)
    have hfilter : (mulG₂ O_int).filter (fun w => mulPairOf w ∈ Finset.univ.image some) =
        mulG₂ O_int := by
      refine Finset.filter_true_of_mem fun w hw => ?_
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hw).2 with ⟨p, hp⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h
    exact h
  rw [← hsum]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
  split_ifs with h2 h1
  · exact Finset.card_le_two.trans h2
  · simp [h1]
  · simp [h1]
  · simp
  · simp

private theorem card_mulIa_le {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulIa O_int).card ≤ O_int.card := by
  have h1 := card_biUnion_le_card (mulG₁ O_int)
    (fun w => match w with | .inA i => {i} | .prod i _ => {i} | .partialSum i _ => {i} | _ => ∅)
    fun w _ => by cases w <;> simp
  have h2 := card_mulExtra_le O_int
  have hsplit := card_mulG₁_add_mulG₂ O_int
  dsimp only [mulIa]
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem card_mulIb_le {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulIb O_int).card ≤ O_int.card := by
  have h1 := card_biUnion_le_card (mulG₁ O_int)
    (fun w => match w with | .inB j => {j} | .prod _ j => {j} | .partialSum i _ => {i} | _ => ∅)
    fun w _ => by cases w <;> simp
  have h2 := card_mulExtra_le O_int
  have hsplit := card_mulG₁_add_mulG₂ O_int
  dsimp only [mulIb]
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem card_mulRows_add_pairUsed_le {t : ℕ} (O_int : Finset (MulWire t)) :
    (mulRows O_int).card + (mulPairUsed O_int).card ≤ O_int.card := by
  have hA : (mulRows O_int).card ≤ (mulG₁ O_int).card :=
    card_biUnion_le_card (mulG₁ O_int) _ fun w _ => by cases w <;> simp
  have hP : (mulPairUsed O_int).card ≤ (mulG₂ O_int).card :=
    card_biUnion_le_card (mulG₂ O_int) _ fun w _ => by cases mulPairOf w <;> simp
  have hsplit := card_mulG₁_add_mulG₂ O_int
  omega

private theorem mulRows_subset_mulIa {t : ℕ} (O_int : Finset (MulWire t)) :
    mulRows O_int ⊆ mulIa O_int := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hwi⟩
  cases w with
  | partialSum i' k =>
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.partialSum i' k, hw, hwi⟩)
  | inA _ => simp at hwi
  | inB _ => simp at hwi
  | prod _ _ => simp at hwi
  | rand _ => simp at hwi
  | midCross _ => simp at hwi
  | maskedCross _ => simp at hwi

private theorem mulRows_subset_mulIb {t : ℕ} (O_int : Finset (MulWire t)) :
    mulRows O_int ⊆ mulIb O_int := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hwi⟩
  cases w with
  | partialSum i' k =>
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.partialSum i' k, hw, hwi⟩)
  | inA _ => simp at hwi
  | inB _ => simp at hwi
  | prod _ _ => simp at hwi
  | rand _ => simp at hwi
  | midCross _ => simp at hwi
  | maskedCross _ => simp at hwi

private theorem mulPair_covered {t : ℕ} (O_int : Finset (MulWire t)) (p : PairIdx t)
    (hcase : (p.lo ∈ mulRows O_int ∧ p.hi ∈ mulRows O_int) ∨
      (p.lo ∈ mulRows O_int ∧ 1 ≤ (mulG₂p O_int p).card) ∨
      (p.hi ∈ mulRows O_int ∧ 1 ≤ (mulG₂p O_int p).card) ∨
      2 ≤ (mulG₂p O_int p).card) :
    p.lo ∈ mulIa O_int ∧ p.hi ∈ mulIa O_int ∧ p.lo ∈ mulIb O_int ∧ p.hi ∈ mulIb O_int := by
  have hsubA := mulRows_subset_mulIa O_int
  have hsubB := mulRows_subset_mulIb O_int
  rcases hcase with ⟨hlo, hhi⟩ | ⟨hlo, h1⟩ | ⟨hhi, h1⟩ | h2
  · exact ⟨hsubA hlo, hsubA hhi, hsubB hlo, hsubB hhi⟩
  · have hhiE : p.hi ∈ mulExtra O_int := by
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩
      by_cases h2 : 2 ≤ (mulG₂p O_int p).card
      · simp [h2]
      · have heq1 : (mulG₂p O_int p).card = 1 := by omega
        simp [heq1, hlo]
    exact ⟨hsubA hlo, Finset.mem_union_right _ hhiE, hsubB hlo, Finset.mem_union_right _ hhiE⟩
  · by_cases hlo : p.lo ∈ mulRows O_int
    · exact ⟨hsubA hlo, hsubA hhi, hsubB hlo, hsubB hhi⟩
    · have hloE : p.lo ∈ mulExtra O_int := by
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩
        by_cases h2 : 2 ≤ (mulG₂p O_int p).card
        · simp [h2]
        · have heq1 : (mulG₂p O_int p).card = 1 := by omega
          simp [heq1, hlo, hhi]
      exact ⟨Finset.mem_union_right _ hloE, hsubA hhi, Finset.mem_union_right _ hloE, hsubB hhi⟩
  · have hloE : p.lo ∈ mulExtra O_int :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, by simp [h2]⟩
    have hhiE : p.hi ∈ mulExtra O_int :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, by simp [h2]⟩
    exact ⟨Finset.mem_union_right _ hloE, Finset.mem_union_right _ hhiE,
      Finset.mem_union_right _ hloE, Finset.mem_union_right _ hhiE⟩

private theorem mulPair_covered_of_not_single {t : ℕ} (O_int : Finset (MulWire t)) (p : PairIdx t)
    (hcard1 : 1 ≤ (mulG₂p O_int p).card)
    (hnot : ¬(p.lo ∉ mulRows O_int ∧ p.hi ∉ mulRows O_int ∧ (mulG₂p O_int p).card = 1)) :
    p.lo ∈ mulIa O_int ∧ p.hi ∈ mulIa O_int ∧ p.lo ∈ mulIb O_int ∧ p.hi ∈ mulIb O_int := by
  by_cases hlo : p.lo ∈ mulRows O_int
  · exact mulPair_covered O_int p (Or.inr (Or.inl ⟨hlo, hcard1⟩))
  · by_cases hhi : p.hi ∈ mulRows O_int
    · exact mulPair_covered O_int p (Or.inr (Or.inr (Or.inl ⟨hhi, hcard1⟩)))
    · have h2 : 2 ≤ (mulG₂p O_int p).card := by
        have hne1 : (mulG₂p O_int p).card ≠ 1 := fun h1 => hnot ⟨hlo, hhi, h1⟩
        omega
      exact mulPair_covered O_int p (Or.inr (Or.inr (Or.inr h2)))

/-- Stage-1 coordinatewise randomness shift for `iswMul_isTSNI`. -/
private def mulShift₁ {F : Type*} [CommRing F] {t : ℕ}
    (O_int : Finset (MulWire t)) (a b a₀ b₀ : Sharing F t) (p : PairIdx t) : F :=
  if p.lo ∉ mulRows O_int ∧ p.hi ∈ mulRows O_int ∧ (mulG₂p O_int p).card = 0 then
    (a p.lo * b p.hi + a p.hi * b p.lo) - (a₀ p.lo * b₀ p.hi + a₀ p.hi * b₀ p.lo)
  else if p.lo ∉ mulRows O_int ∧ p.hi ∉ mulRows O_int ∧ (mulG₂p O_int p).card = 1 then
    if MulWire.midCross p ∈ O_int then
      a p.lo * b p.hi - a₀ p.lo * b₀ p.hi
    else if MulWire.maskedCross p ∈ O_int then
      (a p.lo * b p.hi + a p.hi * b p.lo) - (a₀ p.lo * b₀ p.hi + a₀ p.hi * b₀ p.lo)
    else
      0
  else
    0

private theorem mulRest_congr {F : Type*} [CommRing F] {t : ℕ}
    {O_out A : Finset (Fin (t + 1))} {P_used : Finset (PairIdx t)}
    (P : PadAssignment O_out A P_used) (s₁ s₂ : Sharing F t) (x : ↥(O_out \ A))
    {f₁ f₂ : PairIdx t → F} (hf : ∀ q, (∀ y, P.padPair y ≠ q) → f₁ q = f₂ q) :
    mulRest s₁ s₂ f₁ x.val (P.partner x) = mulRest s₁ s₂ f₂ x.val (P.partner x) := by
  unfold mulRest
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≠ P.partner x := (Finset.mem_erase.mp hj).1
  by_cases hlt : x.val < j
  · simp only [mulEntry, hlt, ↓reduceDIte]
    have hq := P.nonpad_other x j hlt.ne hjk
    rw [mkPair_of_lt hlt] at hq
    rw [hf _ hq]
  · by_cases hgt : j < x.val
    · simp only [mulEntry, hlt, hgt, ↓reduceDIte]
      have hq := P.nonpad_other x j hgt.ne' hjk
      rw [mkPair_of_gt hgt] at hq
      rw [hf _ hq]
    · simp [mulEntry, hlt, hgt]

private theorem mulShift₁_eq_zero_of_ne_zero {F : Type*} [CommRing F] {t : ℕ}
    (O_int : Finset (MulWire t)) (a b a₀ b₀ : Sharing F t) (p : PairIdx t)
    (hne0 : (mulG₂p O_int p).card ≠ 0)
    (hnot : ¬(p.lo ∉ mulRows O_int ∧ p.hi ∉ mulRows O_int ∧ (mulG₂p O_int p).card = 1)) :
    mulShift₁ O_int a b a₀ b₀ p = 0 := by
  unfold mulShift₁
  rw [ite_eq_right (fun h => hne0 h.2.2), ite_eq_right hnot]

/-- **Headline Theorem: ISW masked multiplication is `t`-SNI for arbitrary masking order `t`**
(Barthe et al., CCS 2016; Ishai–Sahai–Wagner, CRYPTO 2003). For any finite commutative ring `F`,
any order `t`, and any internal/output probe sets `(O_int, O_out)` with `|O_int| + |O_out| ≤ t`,
there exist input share index sets `I_a, I_b` of cardinality at most `|O_int|` and an exact
simulator depending only on `(a|_{I_a}, b|_{I_b})`. -/
theorem iswMul_isTSNI (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswMul F t).IsTSNI t := by
  intro O_int O_out hle
  classical
  let A := mulRows O_int
  let I_a := mulIa O_int
  let I_b := mulIb O_int
  refine ⟨I_a, I_b, fun aI bI =>
    (iswMul F t).observe O_int O_out (zeroExtend I_a aI) (zeroExtend I_b bI),
    card_mulIa_le O_int, card_mulIb_le O_int, fun a b => ?_⟩
  let a₀ : Sharing F t := zeroExtend I_a (I_a.restrict a)
  let b₀ : Sharing F t := zeroExtend I_b (I_b.restrict b)
  have hAP := card_mulRows_add_pairUsed_le O_int
  let P := mkPadAssignment O_out A (mulPairUsed O_int) (by dsimp only [A]; omega)
  have hpad_not_G₂ : ∀ y : ↥(O_out \ A), mulG₂p O_int (P.padPair y) = ∅ := by
    intro y
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwG₂, hwp⟩
    exact P.pair_not_used y (by
      change P.padPair y ∈ mulPairUsed O_int
      exact Finset.mem_biUnion.mpr ⟨w, hwG₂, by simp [hwp]⟩)
  let φ₁ : (PairIdx t → F) ≃ (PairIdx t → F) :=
    Equiv.piCongrRight fun p => Equiv.addRight (mulShift₁ O_int a b a₀ b₀ p)
  have hφ₁_pad : ∀ r (y : ↥(O_out \ A)), φ₁ r (P.padPair y) = r (P.padPair y) := by
    intro r y
    have hnonA := P.padPair_nonA y rfl
    have h0 : (mulG₂p O_int (P.padPair y)).card = 0 := by simp [hpad_not_G₂ y]
    simp [φ₁, mulShift₁, A, hnonA.2, h0]
  let delta : ↥(O_out \ A) → (PairIdx t → F) → F := fun x r₁ =>
    signed (decide (x.val < P.partner x))
      (mulRest a b (φ₁.symm r₁) x.val (P.partner x) - mulRest a₀ b₀ r₁ x.val (P.partner x))
  have hdelta : ∀ x r₁ r₂,
      (∀ q, (∀ y, P.padPair y ≠ q) → r₁ q = r₂ q) → delta x r₁ = delta x r₂ := by
    intro x r₁ r₂ hr
    have hsymm : ∀ q, (∀ y, P.padPair y ≠ q) → φ₁.symm r₁ q = φ₁.symm r₂ q := fun q hq => by
      simp [φ₁, hr q hq]
    simp only [delta, mulRest_congr P a b x hsymm, mulRest_congr P a₀ b₀ x hr]
  let φ₂ := stage2Equiv P.padPair P.padPair_injective delta hdelta
  let φ := φ₁.trans φ₂
  have hrowA_entry : ∀ r (i j : Fin (t + 1)), i ∈ A →
      mulEntry a b r i j = mulEntry a₀ b₀ (φ r) i j := by
    intro r i j hiA
    have ha_i : a₀ i = a i := zeroExtend_restrict_eq a (mulRows_subset_mulIa O_int hiA)
    have hb_i : b₀ i = b i := zeroExtend_restrict_eq b (mulRows_subset_mulIb O_int hiA)
    by_cases hlt : i < j
    · let p : PairIdx t := ⟨i, j, hlt⟩
      have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => (P.padPair_nonA y hy).1 hiA
      have hφp : φ r p = r p := by
        change φ₂ (φ₁ r) p = r p
        rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta _ hnonpad]
        simp [φ₁, mulShift₁, p, A, hiA]
      simp [mulEntry, hlt, p, hφp]
    · by_cases hgt : j < i
      · let p : PairIdx t := ⟨j, i, hgt⟩
        have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => (P.padPair_nonA y hy).2 hiA
        have hφp : φ r p = r p + mulShift₁ O_int a b a₀ b₀ p := by
          change φ₂ (φ₁ r) p = r p + mulShift₁ O_int a b a₀ b₀ p
          rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta _ hnonpad]
          rfl
        simp only [mulEntry, hlt, hgt, ↓reduceDIte]
        change (r p + a p.lo * b p.hi) + a p.hi * b p.lo =
          (φ r p + a₀ p.lo * b₀ p.hi) + a₀ p.hi * b₀ p.lo
        rw [hφp]
        by_cases hjA : j ∈ A
        · have hcov := mulPair_covered O_int p (Or.inl ⟨hjA, hiA⟩)
          have hs : mulShift₁ O_int a b a₀ b₀ p = 0 := by simp [mulShift₁, p, A, hjA]
          dsimp only [a₀, b₀, I_a, I_b]
          rw [hs, add_zero, zeroExtend_restrict_eq a hcov.1, zeroExtend_restrict_eq a hcov.2.1,
            zeroExtend_restrict_eq b hcov.2.2.1, zeroExtend_restrict_eq b hcov.2.2.2]
        · by_cases h0 : (mulG₂p O_int p).card = 0
          · rw [show mulShift₁ O_int a b a₀ b₀ p =
                (a p.lo * b p.hi + a p.hi * b p.lo) - (a₀ p.lo * b₀ p.hi + a₀ p.hi * b₀ p.lo)
                from ite_eq_left ⟨hjA, hiA, h0⟩]
            abel
          · have hcov := mulPair_covered O_int p
              (Or.inr (Or.inr (Or.inl ⟨hiA, Nat.one_le_iff_ne_zero.mpr h0⟩)))
            have hs := mulShift₁_eq_zero_of_ne_zero O_int a b a₀ b₀ p h0 (fun h => h.2.1 hiA)
            dsimp only [a₀, b₀, I_a, I_b]
            rw [hs, add_zero, zeroExtend_restrict_eq a hcov.1, zeroExtend_restrict_eq a hcov.2.1,
              zeroExtend_restrict_eq b hcov.2.2.1, zeroExtend_restrict_eq b hcov.2.2.2]
      · simp [mulEntry, hlt, hgt, ha_i, hb_i]
  simp only [BinaryGadget.observe, iswMul]
  relabel_uniform φ with r
  apply ProbeView.ext
  · funext ⟨w, hw⟩
    cases w with
    | inA i =>
      have hi : i ∈ I_a := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.inA i, Finset.mem_filter.mpr ⟨hw, rfl⟩, Finset.mem_singleton_self i⟩)
      exact (zeroExtend_restrict_eq a hi).symm
    | inB j =>
      have hj : j ∈ I_b := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.inB j, Finset.mem_filter.mpr ⟨hw, rfl⟩, Finset.mem_singleton_self j⟩)
      exact (zeroExtend_restrict_eq b hj).symm
    | prod i j =>
      have hi : i ∈ I_a := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.prod i j, Finset.mem_filter.mpr ⟨hw, rfl⟩, Finset.mem_singleton_self i⟩)
      have hj : j ∈ I_b := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.prod i j, Finset.mem_filter.mpr ⟨hw, rfl⟩, Finset.mem_singleton_self j⟩)
      change a i * b j = a₀ i * b₀ j
      dsimp only [a₀, b₀]
      rw [zeroExtend_restrict_eq a hi, zeroExtend_restrict_eq b hj]
    | rand p =>
      have hwGp : MulWire.rand p ∈ mulG₂p O_int p :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
      have hcard1 : 1 ≤ (mulG₂p O_int p).card := Finset.one_le_card.mpr ⟨_, hwGp⟩
      have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => by
        rw [← hy, hpad_not_G₂ y] at hwGp
        exact Finset.notMem_empty _ hwGp
      change r p = φ₂ (φ₁ r) p
      rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta _ hnonpad]
      change r p = r p + mulShift₁ O_int a b a₀ b₀ p
      have hshift0 : mulShift₁ O_int a b a₀ b₀ p = 0 := by
        unfold mulShift₁
        split_ifs with h1 h2 hmid hmask
        · omega
        · cases Finset.card_le_one.mp h2.2.2.le _ hwGp _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmid, rfl⟩, rfl⟩)
        · cases Finset.card_le_one.mp h2.2.2.le _ hwGp _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmask, rfl⟩, rfl⟩)
        · rfl
        · rfl
      rw [hshift0, add_zero]
    | midCross p =>
      have hwGp : MulWire.midCross p ∈ mulG₂p O_int p :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
      have hcard1 : 1 ≤ (mulG₂p O_int p).card := Finset.one_le_card.mpr ⟨_, hwGp⟩
      have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => by
        rw [← hy, hpad_not_G₂ y] at hwGp
        exact Finset.notMem_empty _ hwGp
      change r p + a p.lo * b p.hi = φ₂ (φ₁ r) p + a₀ p.lo * b₀ p.hi
      rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta _ hnonpad]
      change r p + a p.lo * b p.hi = (r p + mulShift₁ O_int a b a₀ b₀ p) + a₀ p.lo * b₀ p.hi
      by_cases hcase : p.lo ∉ A ∧ p.hi ∉ A ∧ (mulG₂p O_int p).card = 1
      · rw [show mulShift₁ O_int a b a₀ b₀ p = a p.lo * b p.hi - a₀ p.lo * b₀ p.hi by
          simp [mulShift₁, A, hcase.1, hcase.2.1, hcase.2.2, hw]]
        abel
      · have hcov := mulPair_covered_of_not_single O_int p hcard1 hcase
        have hs := mulShift₁_eq_zero_of_ne_zero O_int a b a₀ b₀ p (by omega) hcase
        dsimp only [a₀, b₀, I_a, I_b]
        rw [hs, add_zero, zeroExtend_restrict_eq a hcov.1, zeroExtend_restrict_eq b hcov.2.2.2]
    | maskedCross p =>
      have hwGp : MulWire.maskedCross p ∈ mulG₂p O_int p :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
      have hcard1 : 1 ≤ (mulG₂p O_int p).card := Finset.one_le_card.mpr ⟨_, hwGp⟩
      have hnonpad : ∀ y, P.padPair y ≠ p := fun y hy => by
        rw [← hy, hpad_not_G₂ y] at hwGp
        exact Finset.notMem_empty _ hwGp
      change (r p + a p.lo * b p.hi) + a p.hi * b p.lo =
        (φ₂ (φ₁ r) p + a₀ p.lo * b₀ p.hi) + a₀ p.hi * b₀ p.lo
      rw [stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta _ hnonpad]
      change (r p + a p.lo * b p.hi) + a p.hi * b p.lo =
        ((r p + mulShift₁ O_int a b a₀ b₀ p) + a₀ p.lo * b₀ p.hi) + a₀ p.hi * b₀ p.lo
      by_cases hcase : p.lo ∉ A ∧ p.hi ∉ A ∧ (mulG₂p O_int p).card = 1
      · have hnotmid : MulWire.midCross p ∉ O_int := fun hmid => by
          cases Finset.card_le_one.mp hcase.2.2.le _ hwGp _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmid, rfl⟩, rfl⟩)
        rw [show mulShift₁ O_int a b a₀ b₀ p =
            (a p.lo * b p.hi + a p.hi * b p.lo) - (a₀ p.lo * b₀ p.hi + a₀ p.hi * b₀ p.lo) by
          simp [mulShift₁, A, hcase.1, hcase.2.1, hcase.2.2, hnotmid, hw]]
        abel
      · have hcov := mulPair_covered_of_not_single O_int p hcard1 hcase
        have hs := mulShift₁_eq_zero_of_ne_zero O_int a b a₀ b₀ p (by omega) hcase
        dsimp only [a₀, b₀, I_a, I_b]
        rw [hs, add_zero, zeroExtend_restrict_eq a hcov.1, zeroExtend_restrict_eq a hcov.2.1,
          zeroExtend_restrict_eq b hcov.2.2.1, zeroExtend_restrict_eq b hcov.2.2.2]
    | partialSum i k =>
      have hiA : i ∈ A := Finset.mem_biUnion.mpr ⟨.partialSum i k,
        Finset.mem_filter.mpr ⟨hw, rfl⟩, Finset.mem_singleton_self i⟩
      change ∑ j ∈ Finset.univ.filter (· ≤ k), mulEntry a b r i j =
        ∑ j ∈ Finset.univ.filter (· ≤ k), mulEntry a₀ b₀ (φ r) i j
      exact Finset.sum_congr rfl fun j _ => hrowA_entry r i j hiA
  · funext ⟨i, hi⟩
    by_cases hiA : i ∈ A
    · change ∑ j : Fin (t + 1), mulEntry a b r i j =
        ∑ j : Fin (t + 1), mulEntry a₀ b₀ (φ r) i j
      exact Finset.sum_congr rfl fun j _ => hrowA_entry r i j hiA
    · let x : ↥(O_out \ A) := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiA⟩⟩
      change iswMulOutput a b r x.val = iswMulOutput a₀ b₀ (φ₂ (φ₁ r)) x.val
      rw [iswMulOutput_split a b r (P.ne_self x),
        iswMulOutput_split a₀ b₀ (φ₂ (φ₁ r)) (P.ne_self x)]
      have hrest_eq := mulRest_congr P a₀ b₀ x (f₁ := φ₂ (φ₁ r)) (f₂ := φ₁ r) fun q hq =>
        stage2Equiv_apply_nonpad P.padPair P.padPair_injective delta hdelta (φ₁ r) hq
      change signed (decide (x.val < P.partner x)) (r (P.padPair x)) +
          mulRest a b r x.val (P.partner x) =
        signed (decide (x.val < P.partner x)) (φ₂ (φ₁ r) (P.padPair x)) +
          mulRest a₀ b₀ (φ₂ (φ₁ r)) x.val (P.partner x)
      rw [stage2Equiv_apply_pad, hφ₁_pad r x, hrest_eq]
      dsimp only [delta]
      rw [Equiv.symm_apply_apply, signed_add, signed_signed]
      abel

/-! ### 4. Refresh-protected ISW squaring (`iswSquare`) -/

/-- Refresh-protected masked squaring gadget `a ↦ iswMul a (iswRefresh a)` of order `t`
(Barthe et al., CCS 2016). -/
@[expose] noncomputable def iswSquare (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    UnaryGadget F t (SeqWire (RefreshWire t) (MulWire t) t) :=
  (iswMul F t).fanoutWithRefresh (iswRefresh F t)

/-- `iswSquare` is `t`-SNI for every masking order `t`. -/
theorem iswSquare_isTSNI (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswSquare F t).IsTSNI t :=
  fanoutWithRefresh_isTSNI (iswRefresh_isTSNI F t) (iswMul_isTSNI F t)

/-- `iswSquare` satisfies ISW `t`-probing security on uniformly masked inputs. -/
theorem iswSquare_isTProbingSecure (F : Type*) [CommRing F] [Fintype F] (t : ℕ) :
    (iswSquare F t).IsTProbingSecure t :=
  (iswSquare_isTSNI F t).toIsTNI.probingSecure_of_uniformSharing le_rfl

/-- Every execution trace of `iswSquare` decodes to `decode a * decode a`. -/
theorem decode_iswSquare {F : Type*} [CommRing F] [Fintype F] {t : ℕ} (a : Sharing F t)
    {tr : GadgetTrace F t (SeqWire (RefreshWire t) (MulWire t) t)}
    (htr : tr ∈ ((iswSquare F t).eval a).support) :
    decode tr.output = decode a * decode a := by
  dsimp only [iswSquare, BinaryGadget.fanoutWithRefresh] at htr
  supp_cases htr with ⟨tr₁, htr₁, tr₂, htr₂, rfl⟩
  have h1 := iswRefresh_correct a htr₁
  have h2 := iswMul_correct a tr₁.output htr₂
  simpa only [h1] using h2

/-! ### 5. Checked negative attack witness (`brokenMul`) -/

/-- Probeable wires of `brokenMul`: input shares plus an unmasked cross-term recombination wire. -/
inductive BrokenMulWire (d : ℕ) where
  /-- Input share `a i`. -/
  | inA : Fin (d + 1) → BrokenMulWire d
  /-- Input share `b i`. -/
  | inB : Fin (d + 1) → BrokenMulWire d
  /-- Unmasked recombination wire holding `decode a * decode b` before re-sharing. -/
  | unmaskedProd : BrokenMulWire d
deriving DecidableEq

/-- A functionally correct masked multiplication gadget whose output sharing is perfectly uniform
(`encodeSecret d (decode a * decode b)`), yet which recombines the unmasked cross-term sum
internally on `BrokenMulWire.unmaskedProd` before re-sharing. -/
@[expose] noncomputable def brokenMul (F : Type*) [CommRing F] [Fintype F] (d : ℕ) :
    BinaryGadget F d (BrokenMulWire d) where
  eval a b :=
    (encodeSecret d (decode a * decode b)).map fun out =>
      ⟨fun
        | .inA i => a i
        | .inB i => b i
        | .unmaskedProd => decode a * decode b,
      out⟩

/-- `brokenMul` is functionally correct for every input sharing pair. -/
theorem brokenMul_correct {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (a b : Sharing F d)
    {tr : GadgetTrace F d (BrokenMulWire d)} (htr : tr ∈ ((brokenMul F d).eval a b).support) :
    decode tr.output = decode a * decode b := by
  simp only [brokenMul, PMF.mem_support_map_iff] at htr
  obtain ⟨out, hout, rfl⟩ := htr
  exact decode_encodeSecret hout

/-- The output sharing of `brokenMul` alone is freshly uniformly distributed. -/
theorem brokenMul_outputDist {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (a b : Sharing F d) :
    (brokenMul F d).outputDist a b = encodeSecret d (decode a * decode b) := by
  simp only [BinaryGadget.outputDist, brokenMul, PMF.map_comp]
  exact PMF.map_id _

/-- **Single-probe attack witness with exact `Game.advantage = 1`**: probing only the single
internal wire `BrokenMulWire.unmaskedProd` (`|O_int| = 1`, `O_out = ∅`) distinguishes secret
`s_a = 1` from `s_a = 0` (with `s_b = 1`) with exact `Cslib.Crypto.Game.advantage = 1` over any
nontrivial finite commutative ring `F` and any masking order `d`. -/
theorem brokenMul_attack_advantage_one (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    [Nontrivial F] (d : ℕ) :
    let O_int : Finset (BrokenMulWire d) := {.unmaskedProd}
    let O_out : Finset (Fin (d + 1)) := ∅
    let D : ProbeView F O_int O_out → Bool :=
      fun view => decide (view.internal ⟨.unmaskedProd, Finset.mem_singleton_self _⟩ = 1)
    Game.advantage
      (((encodeSecret d (1 : F)).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D)
      (((encodeSecret d (0 : F)).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D) = 1 := by
  intro O_int O_out D
  have heval : ∀ s : F,
      (((encodeSecret d s).bind fun a =>
        (encodeSecret d (1 : F)).bind ((brokenMul F d).observe O_int O_out a)).map D) =
        PMF.pure (decide (s = 1)) := by
    intro s
    have hinner : ∀ a b : Sharing F d,
        ((brokenMul F d).observe O_int O_out a b).map D =
          PMF.pure (decide (decode a * decode b = 1)) := by
      intro a b
      simp only [BinaryGadget.observe, brokenMul, PMF.map_comp]
      have hconst : (D ∘ GadgetTrace.observe O_int O_out ∘ fun out : Sharing F d =>
          ⟨fun | .inA i => a i | .inB i => b i | .unmaskedProd => decode a * decode b, out⟩) =
          Function.const _ (decide (decode a * decode b = 1)) := by
        funext out
        rfl
      rw [hconst, PMF.map_const]
    simp only [PMF.map_bind, hinner]
    have hstep : ∀ a ∈ (encodeSecret d s).support,
        (encodeSecret d (1 : F)).bind (fun b => PMF.pure (decide (decode a * decode b = 1))) =
          PMF.pure (decide (s = 1)) := by
      intro a ha
      have hda : decode a = s := decode_encodeSecret ha
      have hcongr : (encodeSecret d (1 : F)).bind
            (fun b => PMF.pure (decide (decode a * decode b = 1))) =
          (encodeSecret d (1 : F)).bind (fun _ => PMF.pure (decide (s = 1))) := by
        rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
        congr 1 with b hb : 2
        rw [hda, decode_encodeSecret hb, mul_one]
      rw [hcongr, PMF.bind_const]
    rw [← PMF.bindOnSupport_eq_bind]
    have hconst' : (encodeSecret d s).bindOnSupport (fun a _ =>
          (encodeSecret d (1 : F)).bind (fun b => PMF.pure (decide (decode a * decode b = 1)))) =
        (encodeSecret d s).bindOnSupport (fun _ _ => PMF.pure (decide (s = 1))) := by
      congr 1 with a ha : 2
      exact hstep a ha
    rw [hconst', PMF.bindOnSupport_eq_bind, PMF.bind_const]
  rw [heval 1, heval 0]
  simp [Game.advantage, Game.succProbability, one_ne_zero.symm]

/-- Over any nontrivial finite commutative ring `F`, `brokenMul` is not `t`-probing secure for
any `t ≥ 1`. -/
theorem not_brokenMul_isTProbingSecure (F : Type*) [CommRing F] [Fintype F]
    [Nontrivial F] {d t : ℕ} (ht : 1 ≤ t) :
    ¬ (brokenMul F d).IsTProbingSecure t := by
  classical
  intro hsec
  have hzero := hsec.advantage_eq_zero (O_int := {.unmaskedProd}) (O_out := ∅)
    (by simpa using ht)
    (fun view => decide (view.internal ⟨.unmaskedProd, Finset.mem_singleton_self _⟩ = 1))
    (1 : F) (1 : F) (0 : F) (1 : F)
  have hone := brokenMul_attack_advantage_one F d
  rw [hone] at hzero
  exact one_ne_zero hzero

/-! ### 6. Concrete `ZMod 2` (Boolean masking) non-vacuity checks -/

private example : (iswMul (ZMod 2) 2).IsTSNI 2 :=
  iswMul_isTSNI (ZMod 2) 2

private example : (iswMul (ZMod 2) 2).IsTProbingSecure 2 :=
  (iswMul_isTSNI (ZMod 2) 2).toIsTNI.probingSecure_of_uniformSharing le_rfl

private example : (iswSquare (ZMod 2) 2).IsTProbingSecure 2 :=
  iswSquare_isTProbingSecure (ZMod 2) 2

private example (r : PairIdx 2 → ZMod 2) :
    decode (iswMulOutput (![(1 : ZMod 2), 0, 0]) (![(0 : ZMod 2), 1, 0]) r) = 1 := by
  rw [decode_iswMul]
  decide

private example : ¬ (brokenMul (ZMod 2) 2).IsTProbingSecure 1 :=
  not_brokenMul_isTProbingSecure (ZMod 2) (by decide)

end Cslib.Crypto.Primitives.Masking
