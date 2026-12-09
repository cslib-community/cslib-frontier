/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.XorFormula
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.Nat.Subexponential
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# `MCSP` at subexponential size in local oracle classes

Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam observe that the magnification theorem for
`MCSP[2 ^ (n ^ (1/3)), 2 ^ (n ^ (2/3))]` and Formula-XOR circuits comes with small circuits that
have oracle gates of small fan-in: for any `ε > 0`, this problem on `N = 2 ^ n` bits has
Formula-XOR circuits of size `N ^ 1.01` with oracle gates of fan-in at most `N ^ ε`, in the layer
right above the parity leaves
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 43 (B1O), p. 70:28] (ITCS 2020
numbering).

`localAndXorClass_yesSet` proves a stronger statement: for every size bound `s n = 2 ^ o(n)`
(`Cslib.SubexponentiallyBounded s`), the language of truth tables of circuit complexity at most
`s n` itself is computed by AND-O-XOR formulas (`Cslib.Circuits.Boolean.LocalAndXorClass`) with
oracle gates of fan-in `N ^ o(1)` and `N ^ (1 + o(1))` leaves. At most `2 ^ N ^ o(1)` truth tables
of length `N` are yes-instances, so `Cslib.Circuits.Boolean.localAndXorClass_of_ncard_le`
applies.

They observe the same for `MCSP[2 ^ √n]` and a GapAND gate over formulas
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 47 (D1O)], citing a proof whose circuits
feed the oracle gates with parities [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25].
`localGapAndXorClass_yesSet` gives such circuits for every size bound `2 ^ o(n)`, from
`Cslib.Circuits.Boolean.localGapAndXorClass_of_ncard_le`, and `localGapAndFormulaClass_yesSet`
is the statement over formulas.

## Main results

* `Cslib.GapMCSP.localAndXorClass_yesSet`: the upper half of the locality barrier for the
  Formula-XOR frontier.
* `Cslib.GapMCSP.localGapAndXorClass_yesSet`,
  `Cslib.GapMCSP.localGapAndFormulaClass_yesSet`: the upper half for the GapAND frontier, over
  parity gates and over formulas.
* `Cslib.GapMCSP.ncard_setOf_ofFn_mem_yesSet_le`,
  `Cslib.GapMCSP.eventually_computableFunctionsLogBound_le_rpow`: at most `2 ^ N ^ o(1)` words of
  length `N` are yes-instances.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.GapMCSP

open Filter Circuits.Boolean

/-- At most `2 ^ M` words of length `N` are truth tables of circuit complexity at most `s n`, where
`N = 2 ^ n` and `M = computableFunctionsLogBound n (s n)`; here `n` is read as `log₂ N`. -/
theorem ncard_setOf_ofFn_mem_yesSet_le (s : ℕ → ℕ) (N : ℕ) :
    {x : BitString N | List.ofFn x ∈ yesSet s}.ncard ≤
      2 ^ computableFunctionsLogBound (Nat.log 2 N) (s (Nat.log 2 N)) := by
  by_cases h : ∃ n, N = 2 ^ n
  · obtain ⟨n, rfl⟩ := h
    rw [Nat.log_pow one_lt_two]
    refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun x => ?_))
      ((MCSP.ncard_setOf_mem n (s n)).trans_le (card_computableFunctions_le_two_pow n (s n)))
    exact ofFn_mem_yesSet_iff_mem_MCSP
  · have he : {x : BitString N | List.ofFn x ∈ yesSet s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨n, hn, _⟩ => h ⟨n, by simpa using hn⟩
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

/-- The bound on the logarithm of the number of yes-instances of length `N` is `N ^ o(1)`. -/
theorem eventually_computableFunctionsLogBound_le_rpow {s : ℕ → ℕ}
    (hs : SubexponentiallyBounded s) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (computableFunctionsLogBound (Nat.log 2 N) (s (Nat.log 2 N)) : ℝ) ≤ (N : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.log_mono_right h)
      fun n => ⟨2 ^ n, (Nat.log_pow one_lt_two n).ge⟩
  filter_upwards [hlog.eventually ((subexponentiallyBounded_computableFunctionsLogBound
    hs).eventually_le_two_pow_div (d + 1) d.succ_pos), eventually_gt_atTop 0] with N h hN
  have hexp : ((Nat.log 2 N / (d + 1) : ℕ) : ℝ) ≤ (Nat.log 2 N : ℝ) * ε := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_add, Nat.cast_one, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)
  refine (Nat.cast_le.2 h).trans ?_
  rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans ?_
  rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne') hε.le

/-- **Proposition 43 (B1O)**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.2, p. 70:28]. If `s n = 2 ^ o(n)`
(`SubexponentiallyBounded s`), then the language of truth tables of circuit complexity at most
`s n` is in a local AND-O-XOR class with, at input length `N`,
- at most `N / 2 + 1` oracle gates, the fan-in of the output conjunction,
- each of fan-in at most `ℓ N = N ^ o(1)`,
- at most one oracle gate on any path,
- at most `S N = N ^ (1 + o(1))` leaves, parities and constants.

The source states this for the promise problem `MCSP[2 ^ (n ^ (1/3)), 2 ^ (n ^ (2/3))]` with
`N = 2 ^ n`: for any `ε > 0`, Formula-XOR circuits of size `N ^ 1.01` whose oracle gates have
fan-in at most `N ^ ε` and sit right above the parity leaves. In the library's De Morgan basis for
MCSP, take `s n = ⌊2 ^ (n ^ (1/3))⌋` and shrink the no-instances (`OracleModel.LocalClass.anti`).
Use `Cslib.Circuits.Boolean.LocalAndXorClass.localXorFormulaClass` to read the conjunction as a
formula. One family of formulas and one oracle language serve every `ε`, with the stated bounds
at all sufficiently large lengths. The arguments of an oracle gate are parities and constants. -/
theorem localAndXorClass_yesSet {s : ℕ → ℕ} (hs : SubexponentiallyBounded s) :
    ∃ ℓ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 + ε)) ∧
      LocalAndXorClass (fun N => N / 2 + 1) ℓ (fun _ => 1) S (yesSet s) (yesSet s)ᶜ := by
  have hk := eventually_computableFunctionsLogBound_le_rpow hs
  exact ⟨_, _, (eventually_andXor_bounds hk).1, (eventually_andXor_bounds hk).2,
    localAndXorClass_of_ncard_le disjoint_compl_right (ncard_setOf_ofFn_mem_yesSet_le s)⟩

/-- **Theorem 47 (D1O) over parity gates.** If `s n = 2 ^ o(n)`
(`SubexponentiallyBounded s`), then the language of truth tables of circuit complexity at most
`s n` is in a local GapAND-O-XOR class (`Cslib.Circuits.Boolean.LocalGapAndXorClass`) with, at
input length `N`,
- a GapAND gate of fan-in `N + 1`,
- over oracle gates of fan-in at most `ℓ N = N ^ o(1)`, reading parity gates and constants.

The source states the item over formulas. The proof it cites
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25, p. 70:18] also feeds its oracle gates
with parities; its oracle is in `NQP`, and no bound on the complexity of the oracle here is
claimed. -/
theorem localGapAndXorClass_yesSet {s : ℕ → ℕ} (hs : SubexponentiallyBounded s) :
    ∃ ℓ : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
      LocalGapAndXorClass (fun N => N + 1) ℓ (yesSet s) (yesSet s)ᶜ := by
  let k (N : ℕ) : ℕ := computableFunctionsLogBound (Nat.log 2 N) (s (Nat.log 2 N))
  have hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ((k N + 18 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    filter_upwards [eventually_computableFunctionsLogBound_le_rpow hs _ (half_pos hε),
      tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hε) hε 1 18)] with N hkN hdom
    change (k N : ℝ) ≤ _ at hkN
    cast_linarith
  refine ⟨fun N => k N + 6 * Nat.size N + 23, fun ε hε => ?_,
    localGapAndXorClass_of_ncard_le disjoint_compl_right (ncard_setOf_ofFn_mem_yesSet_le s)⟩
  filter_upwards [(eventually_andXor_bounds hk).1 ε hε] with N h
  exact (Nat.cast_le.2 (by omega)).trans h

/-- **Theorem 47 (D1O)**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.4, p. 70:31]. If `s n = 2 ^ o(n)`
(`SubexponentiallyBounded s`), then the language of truth tables of circuit complexity at most
`s n` is in a local GapAND-O-Formula class
(`Cslib.Circuits.Boolean.LocalGapAndFormulaClass`) with, at input length `N`,
- a GapAND gate of fan-in `N + 1`,
- over oracle gates of fan-in at most `ℓ N = N ^ o(1)`,
- each argument of which is a De Morgan formula with at most `4 ^ ⌈log₂ N⌉` leaves, that is
  `N ^ 2` leaves at the lengths `N = 2 ^ n` of truth tables.

The source states `MCSP[2 ^ √n] ∈ GapAND_O(N)-O_(N^o(1))-Formula[N^2]`: take `s n = ⌊2 ^ √n⌋`.
Here `N ^ 2` bounds the leaves of each argument of an oracle gate, so one gate reads
`N ^ (2 + o(1))` leaves in all, as the source counts the circuits of its proof
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Remark 26]. The arguments are parities and
constants (`localGapAndXorClass_yesSet`), and a parity can need `N ^ 2` leaves
(`Cslib.Circuits.Boolean.sq_le_leafSize_of_computes_parity`). No bound on the complexity of the
oracle is claimed. -/
theorem localGapAndFormulaClass_yesSet {s : ℕ → ℕ} (hs : SubexponentiallyBounded s) :
    ∃ ℓ : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
      LocalGapAndFormulaClass (fun N => N + 1) ℓ (fun N => 4 ^ Nat.clog 2 N)
        (yesSet s) (yesSet s)ᶜ :=
  (localGapAndXorClass_yesSet hs).imp fun _ h => h.imp id fun h => h.localGapAndFormulaClass

end Cslib.GapMCSP
