/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.XorFormula
public import CslibFrontier.Computability.Kolmogorov.MKtP
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `Gap-MKtP` and `MKtP` in local Formula-XOR classes

This module proves the \[OPS19\] Gap-MKtP bullet of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63]: for every `β > 0` and every
constructive `s(n) ≤ 2 ^ (β n)`, Gap-MKtP is in
`[N, poly(s), 1]–Formula-XOR[N · poly(s)]`. The statement here is in the local class
`Cslib.Circuits.Boolean.LocalXorFormulaClass` with explicit bounds, for the promise problem
`Cslib.Kolmogorov.GapMKtP`, whose thresholds are functions of the input length `N`.

At most `2 ^ (s₁ N + 1)` words of length `N` have `Kt` at most `s₁ N`, so
`Cslib.Circuits.Boolean.localXorFormulaClass_of_ncard_le` applies: each oracle gate reads
`s₁ N + 3` parities and at most `6 size N + 3` constants naming the input length and the gate,
where `size N` is the bit length of `N`. Printing a word takes at least as many steps as it has
bits, so there are no yes-instances of length `N` unless `⌈log₂ N⌉ ≤ s₁ N`, and then the fan-in is
at most `7 s₁ N + 12`.

Compared with the source:
* any thresholds `s₁ ≤ s₂` are allowed, with no gap between them: the oracle of Definition 11 is
  an arbitrary language, and here it consults the yes-instances directly. No bound on its
  complexity is claimed; the source's gap serves the magnification theorem, whose oracle must be in
  `EXP`;
* neither constructivity of the thresholds nor `s ≤ 2 ^ (β n)` is needed, since the formulas are
  nonuniform and the bounds hold for every `s₁`;
* `poly(s)` is `7 s₁ N + 12`.

Source locator: ECCC TR19-168, Appendix A.2, Proposition 63, fifth bullet (p. 52).

It also proves the upper half of the source's locality barrier for its first magnification
frontier, [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 39 (A1O), p. 70:26] (ITCS
2020 numbering): `MKtP[n ^ c, 2 n ^ c]`, with `N = 2 ^ n`, has AND-O-XOR circuits of size
`N ^ 1.01` whose oracle gates have fan-in `poly(n)`. `localAndXorClass_MKtPAt` is stronger: it
decides the language `Kt ≤ s` itself, so that no gap is needed, for every `s N = N ^ o(1)`, with
`N ^ (1 + o(1))` leaves.

## Main results

* `Cslib.Kolmogorov.localXorFormulaClass_gapMKtP`: `Gap-MKtP[s₁, s₂]` is in
  `[N, s₁ N + 6 size N + 6, 1]–Formula-XOR[N (s₁ N + 6 size N + 6) + 1]`.
* `Cslib.Kolmogorov.localXorFormulaClass_gapMKtP_linear`: it is in
  `[N, 7 s₁ N + 12, 1]–Formula-XOR[N (7 s₁ N + 12) + 1]`.
* `Cslib.Kolmogorov.localAndXorClass_MKtPAt`: if `s N = N ^ o(1)`, the language `Kt ≤ s` has
  AND-O-XOR circuits with oracle gates of fan-in `s N + 6 size N + 6` and `N ^ (1 + o(1))` leaves.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.Kolmogorov

open Filter Circuits.Boolean DescriptionMethod

/-- At most `2 ^ (k + 1)` words of length `N` have `Kt` at most `k`. -/
private theorem ncard_setOf_levinKt_ofFn_le (N k : ℕ) :
    {x : BitString N | levinKt (List.ofFn x) ≤ k}.ncard ≤ 2 ^ (k + 1) := by
  have h := universalTM.encard_setOf_ecomplexity_lt (k + 1)
  have hfin : {w | universalTM.ecomplexity w < (k + 1 : ℕ)}.Finite :=
    Set.encard_lt_top_iff.1 (h.trans_le le_top)
  refine (Set.ncard_le_ncard_of_injOn List.ofFn (fun x hx => ?_) List.ofFn_injective.injOn
    hfin).trans ?_
  · exact ((plain_le_levinKt _).trans hx).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  · rw [← hfin.cast_ncard_eq] at h
    exact_mod_cast h.le

private theorem ofFn_mem_yesSet_iff (s₁ : ℕ → ℕ) {N : ℕ} (x : BitString N) :
    List.ofFn x ∈ GapMKtP.yesSet s₁ ↔ levinKt (List.ofFn x) ≤ s₁ N :=
  (GapMKtP.mem_yesSet_iff.trans mem_MKtPAt_iff).trans (by rw [List.length_ofFn])

/-- Whenever `s₁ ≤ s₂`, the promise problem `Gap-MKtP[s₁, s₂]` (`GapMKtP.yesSet s₁`,
`GapMKtP.noSet s₂`) is in the local Formula-XOR class with, at input length `N`,
- at most `N` oracle gates (quantity),
- each of fan-in at most `s₁ N + 6 size N + 6` (locality),
- at most one oracle gate on any path (adaptivity),
- at most `N (s₁ N + 6 size N + 6) + 1` leaves.

One oracle language serves all lengths. The formulas are nonuniform and no bound on the oracle's
complexity is claimed, as Definition 11 allows. `localXorFormulaClass_gapMKtP_linear` trades the
term in `size N` for a larger multiple of `s₁ N`. -/
theorem localXorFormulaClass_gapMKtP {s₁ s₂ : ℕ → ℕ} (hs : ∀ N, s₁ N ≤ s₂ N) :
    LocalXorFormulaClass (fun N => N) (fun N => s₁ N + 6 * Nat.size N + 6) (fun _ => 1)
      (fun N => N * (s₁ N + 6 * Nat.size N + 6) + 1) (GapMKtP.yesSet s₁) (GapMKtP.noSet s₂) := by
  have h := localXorFormulaClass_of_ncard_le (k := fun N => s₁ N + 1)
    (GapMKtP.disjoint_yesSet_noSet hs) fun N => by
      refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun x => ?_))
        (ncard_setOf_levinKt_ofFn_le N (s₁ N))
      exact ofFn_mem_yesSet_iff s₁ x
  have hℓ : (fun N => s₁ N + 1 + 6 * Nat.size N + 5) = fun N => s₁ N + 6 * Nat.size N + 6 :=
    funext fun N => by omega
  have hS : (fun N => N * (s₁ N + 1 + 6 * Nat.size N + 5) + 1) =
      fun N => N * (s₁ N + 6 * Nat.size N + 6) + 1 := funext fun N => by rw [congrFun hℓ N]
  rwa [hℓ, hS] at h

/-- **The \[OPS19\] Gap-MKtP bullet of [ChenHiraharaOliveiraPichRajgopalSanthanam2020,
Proposition 63]** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Appendix A.2, p. 52;
Section 2.5, Definition 11, p. 13]. Whenever `s₁ ≤ s₂`, `Gap-MKtP[s₁, s₂]` is in the local
Formula-XOR class with, at input length `N`,
- at most `N` oracle gates (quantity),
- each of fan-in at most `7 s₁ N + 12` (locality), which is the source's `poly(s)`,
- at most one oracle gate on any path (adaptivity),
- at most `N (7 s₁ N + 12) + 1` leaves.

If `s₁ N < ⌈log₂ N⌉` then no word of length `N` has `Kt` at most `s₁ N`
(`clog_two_length_le_levinKt`) and the formula is the constant `false`. Otherwise it is that of
`localXorFormulaClass_gapMKtP`. No gap between `s₁` and `s₂` is needed, and the source's
`s(n) ≤ 2 ^ (β n)` and its constructivity are not assumed. -/
theorem localXorFormulaClass_gapMKtP_linear {s₁ s₂ : ℕ → ℕ} (hs : ∀ N, s₁ N ≤ s₂ N) :
    LocalXorFormulaClass (fun N => N) (fun N => 7 * s₁ N + 12) (fun _ => 1)
      (fun N => N * (7 * s₁ N + 12) + 1) (GapMKtP.yesSet s₁) (GapMKtP.noSet s₂) := by
  obtain ⟨O, h⟩ := localXorFormulaClass_gapMKtP hs
  refine ⟨O, fun N => ?_⟩
  by_cases hN : Nat.clog 2 N ≤ s₁ N
  · obtain ⟨E, hS, hq, hℓ, ha, hyes, hno⟩ := h N
    have hsize : Nat.size N ≤ Nat.clog 2 N + 1 :=
      Nat.size_le.2 ((Nat.le_pow_clog one_lt_two N).trans_lt (Nat.pow_lt_pow_succ one_lt_two))
    have hle : s₁ N + 6 * Nat.size N + 6 ≤ 7 * s₁ N + 12 := by omega
    exact ⟨E, hS.trans (Nat.succ_le_succ (Nat.mul_le_mul_left N hle)), hq,
      xorFormulaModel.queryArityAtMost_mono hℓ hle, ha, hyes, hno⟩
  · refine ⟨⟨0, Fin.elim0, .gate (.base (.const false)) Fin.elim0⟩, ?_, ?_, ?_, ?_,
      fun x hx => absurd ?_ hN, fun _ _ => ?_⟩
    · simp [xorFormulaModel, XorOracleFormula.numLeaves, OracleOp.arity]
    · simp [xorFormulaModel]
    · simp [xorFormulaModel, OracleOp.queryArity]
    · simp [xorFormulaModel, OracleOp.queryWeight]
    · have := (clog_two_length_le_levinKt (List.ofFn x)).trans ((ofFn_mem_yesSet_iff s₁ x).1 hx)
      rwa [List.length_ofFn, ENat.natCast_le_natCast] at this
    · rfl

/-- **Proposition 39 (A1O)**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.1, p. 70:26]. If `s N = N ^ o(1)`,
then the language of strings with `Kt` at most `s` is in the local AND-O-XOR class with, at input
length `N`,
- at most `N / 2 + 1` oracle gates, the fan-in of the output conjunction,
- each of fan-in at most `s N + 6 size N + 6`, which is `poly(log N)` when `s` is,
- at most one oracle gate on any path,
- at most `S N = N ^ (1 + o(1))` leaves, parities and constants.

The source states this for the promise problem `MKtP[n ^ c, 2 n ^ c]` with `N = 2 ^ n`, with
`N ^ 1.01` gates. Here `levinKt` uses binary programs encoding the machine and its input, and the
ceiling of the base-two log of the described multi-tape machine's steps. Take `s N = (log₂ N) ^ c`
and shrink the set of no-instances (`OracleModel.LocalClass.anti`) for the gap in this model.
The circuit gates are at
most the leaves plus the oracle gates plus one, giving the source's gate bound at all sufficiently
large lengths. The arguments of an oracle gate are parities and constants, and one unrestricted
oracle language serves all lengths. -/
theorem localAndXorClass_MKtPAt {s : ℕ → ℕ}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (s N : ℝ) ≤ (N : ℝ) ^ ε) :
    ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 + ε)) ∧
      LocalAndXorClass (fun N => N / 2 + 1) (fun N => s N + 6 * Nat.size N + 6) (fun _ => 1) S
        (MKtPAt s) (MKtPAt s)ᶜ := by
  have hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ((s N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    filter_upwards [hs _ (half_pos hε), eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
      with N hsN hN h2
    have hsplit : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hN), add_halves]
    rw [Function.comp_apply] at h2
    push_cast
    rw [hsplit]
    nlinarith
  refine ⟨_, (eventually_andXor_bounds hk).2, ?_⟩
  refine (localAndXorClass_of_ncard_le (Yes := MKtPAt s) (No := (MKtPAt s)ᶜ)
    (k := fun N => s N + 1) disjoint_compl_right fun N => ?_).mono le_rfl
      (fun N => (by omega : s N + 1 + 6 * Nat.size N + 5 ≤ s N + 6 * Nat.size N + 6)) le_rfl le_rfl
  refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun x => ?_))
    (ncard_setOf_levinKt_ofFn_le N (s N))
  exact GapMKtP.mem_yesSet_iff.symm.trans (ofFn_mem_yesSet_iff s x)

end Cslib.Kolmogorov
