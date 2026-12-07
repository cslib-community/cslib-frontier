/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Cook–Levin formulas of quasi-linear size for any time bound

The theorems here are steps towards [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`,
not the lemma: its reduction runs in time `n log^O(1) n`, and here the formula has quasi-linear
size but the map that writes it is only shown to be polynomial-time. A quasi-linear time bound on
these multi-tape machines is proved in `GenerationTime.lean`, for nondeterministic linear time in
`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id`.

Let `H` be decided in nondeterministic time `O(t n)` on instances whose encoding has length `n`,
and for an instance `a` with encoding `x` of length `n` let `T = t n + n + 2`. Then `H` is described
by 3-CNF formulas with `O(T log³ T)` clauses and variables, each of whose clauses is easy to compute
(`Cslib.Complexity.CookLevin.Quasilinear.exists_local_cnf_of_mem_NTIME`): there are a constant `K`
and polynomial-time functions such that with `κ = max (size (t n)) (size (n + 2)) + K`, the number
of bits of a time, less one, clause `i` of the formula of `a` is computed from `κ`, `i` and the
symbol of `x` at a position computed from `κ` and `i`, in time polynomial in `κ` and the length of
`i` written in binary. Since `κ` and the lengths of the indices are `O(log T)`, this is time
polylogarithmic in `T`. If `t n` is computable from `a` in unary in polynomial time, which bounds
it by a polynomial in `n`, the formula is written in polynomial time, so `H` reduces to `ThreeSAT`
by a polynomial-time map with these bounds on the size of the formula
(`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_of_mem_NTIME`).

The lemma is for nondeterministic linear time on machines with random access, bounds the time of
the reduction by `n log^O(1) n`, and computes a bit of the formula in space `O(log n)` as well.
Here the machines are the multi-tape machines of this library and the time bound is arbitrary.
Neither of those two resource bounds is proved in this module: the time bound is proved on these
machines in `GenerationTime.lean`, and the space bound is not proved and remains open under
#4225. As in the lemma's
proof, the consistency of the work tapes is checked on records sorted by a sorting network. The
input is checked differently: the machine is first made to move its input head right at every step
(`Turing.MultiTapeNTM.DecidableInTime.exists_sweepsInput`), so that the symbol under the head at
time `i` is symbol `i` of the input.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_formula_of_mem_NTIME`: the formula of a layout.
* `Cslib.Complexity.CookLevin.Quasilinear.exists_local_cnf_of_mem_NTIME`.
* `Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_of_mem_NTIME`.

## References

* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007], Lemma 2.2 and its proof in Section 2.3.1.
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Logic.PL

/-- The bounds on the times of the formula: with `M` the larger of the sizes of `a` and `n + 2`,
both numbers are below `2 ^ M`, and `2 ^ M` and `M + K + 1` are bounded in terms of
`U = a + n + 2`. -/
private theorem scale_bounds (a n K : ℕ) :
    a < 2 ^ max a.size (n + 2).size ∧ n + 2 < 2 ^ max a.size (n + 2).size ∧
      2 ^ max a.size (n + 2).size ≤ 2 * (a + n + 2) ∧
      max a.size (n + 2).size + K + 1 ≤ (K + 3) * Nat.log 2 (a + n + 2) := by
  have hM : max a.size (n + 2).size ≤ (a + n + 2).size :=
    max_le (Nat.size_le_size (by omega)) (Nat.size_le_size (by omega))
  have hlog : 1 ≤ Nat.log 2 (a + n + 2) := Nat.log_pos one_lt_two (by omega)
  refine ⟨(Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _)),
    (Nat.pow_le_pow_right (by omega) hM).trans (two_pow_size_le_two_mul (by omega)), ?_⟩
  have h1 := hM.trans (Nat.size_le_log_two_add_one _)
  have h2 : (K + 3) * Nat.log 2 (a + n + 2) =
      Nat.log 2 (a + n + 2) + (K + 2) * Nat.log 2 (a + n + 2) := by ring
  have h3 : (K + 2) * 1 ≤ (K + 2) * Nat.log 2 (a + n + 2) := Nat.mul_le_mul_left _ hlog
  omega

/-- A quantity at most `c * N * τ ^ 3` for the layout of times of `M + K + 1` bits is at most a
constant times `U log³ U`, for `U = a + n + 2` and `M` as in `scale_bounds`. -/
private theorem le_mul_log_pow_of_le {k S a n K c q : ℕ}
    (h : q ≤ c * (Layout.mk k S (max a.size (n + 2).size + K)).N *
      (Layout.mk k S (max a.size (n + 2).size + K)).τ ^ 3) :
    q ≤ c * 2 ^ (K + 2) * (K + 3) ^ 3 * (a + n + 2) * Nat.log 2 (a + n + 2) ^ 3 := by
  obtain ⟨-, -, h2, h3⟩ := scale_bounds a n K
  set M := max a.size (n + 2).size
  have hN : (Layout.mk k S (M + K)).N ≤ 2 ^ (K + 2) * (a + n + 2) := by
    change 2 ^ (M + K + 1) ≤ _
    calc 2 ^ (M + K + 1) = 2 ^ (K + 1) * 2 ^ M := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (K + 1) * (2 * (a + n + 2)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (K + 2) * (a + n + 2) := by rw [pow_succ 2 (K + 1)]; ring
  have hτ : (Layout.mk k S (M + K)).τ ^ 3 ≤ ((K + 3) * Nat.log 2 (a + n + 2)) ^ 3 :=
    Nat.pow_le_pow_left h3 3
  refine h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hτ).trans (le_of_eq ?_))
  rw [mul_pow]
  ring

/-- **The formula of a nondeterministic problem.** For a problem `H` in nondeterministic time
`O(t n)` there are the numbers `k` of work tapes and `S` of state bits, the data `D` of a machine
and constants `K` and `c` as follows. For an instance `a` whose encoding `x` has length `n` let
`T = t n + n + 2` and let `Λ` be the layout whose times have
`max (size (t n)) (size (n + 2)) + K + 1` bits. The formula of `Λ` on `x` is satisfiable exactly
when `a ∈ H`, has at most `c T log³ T` clauses and variables below `c T log³ T`, and `x` is shorter
than the number of times. -/
public theorem exists_formula_of_mem_NTIME {α : Type*} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {H : Set α} (hH : H ∈ Complexity.NTIME enc t) :
    ∃ (k S : ℕ) (D : MachineData) (K c : ℕ), ∀ a : α,
      let n := (enc a).length
      let T := t n + n + 2
      let Λ : Layout := ⟨k, S, max (t n).size (n + 2).size + K⟩
      (a ∈ H ↔ (Λ.formula D ((enc a)[·]?)).Satisfiable) ∧ n < Λ.N ∧
        (Λ.formula D ((enc a)[·]?)).length ≤ c * T * Nat.log 2 T ^ 3 ∧
          ∀ d ∈ Λ.formula D ((enc a)[·]?), ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3 := by
  obtain ⟨c₁, c₂, hH⟩ := hH
  obtain ⟨k, State, hfin, ntm, hs, hdec⟩ := hH.exists_sweepsInput
  let _ : Fintype State := Fintype.ofFinite State
  set D := machineData ntm with hD
  set K := c₁ + c₂ + 3 with hK
  obtain ⟨cA, hcA⟩ := Layout.exists_two_pow_addressBits_le k (stWidth State) D.pairs.length
  obtain ⟨cV, hcV⟩ := Layout.exists_two_pow_variableBits_le k (stWidth State) D.pairs.length
  refine ⟨k, stWidth State, D, K, (cA + cV) * 2 ^ (K + 2) * (K + 3) ^ 3, fun a => ?_⟩
  intro n T Λ
  set κ := max (t n).size (n + 2).size + K with hκ
  have hfits : D.Fits (layoutOf k State κ) := machineData_fits ntm κ
  obtain ⟨h0, h1, -, -⟩ := scale_bounds (t n) n K
  have hnN : n < (layoutOf k State κ).N := by
    change _ < 2 ^ (max (t n).size (n + 2).size + K + 1)
    exact (Nat.lt_add_of_pos_right Nat.two_pos).trans
      (h1.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have htime : 2 * n + 2 + (c₁ * t n + c₂) < (layoutOf k State κ).N :=
    sweptTime_lt_layoutOf_N (M := max (t n).size (n + 2).size) (K := K) (by omega) h0.le
      (by omega)
  have hsize : ∀ {c q : ℕ}, c ≤ cA + cV →
      q ≤ c * (layoutOf k State κ).N * (layoutOf k State κ).τ ^ 3 →
        q ≤ (cA + cV) * 2 ^ (K + 2) * (K + 3) ^ 3 * T * Nat.log 2 T ^ 3 := fun hc hq =>
    (le_mul_log_pow_of_le hq).trans (by gcongr)
  refine ⟨?_, hnN, ?_, fun d hd l hl => ?_⟩
  · obtain ⟨hrun, hmem⟩ := hdec a
    change _ ↔ ((layoutOf k State κ).formula D ((enc a)[·]?)).Satisfiable
    rw [hmem, Layout.satisfiable_formula_iff _ _ _ hfits]
    exact (Layout.sat_iff_accepts hs hrun htime).symm
  · change ((layoutOf k State κ).formula D ((enc a)[·]?)).length ≤ _
    rw [Layout.length_formula]
    exact hsize (Nat.le_add_right _ _) (hcA κ)
  · change d ∈ (layoutOf k State κ).formula D ((enc a)[·]?) at hd
    exact (Layout.lt_of_mem_formula _ _ _ hfits hd hl).trans_le
      (hsize (Nat.le_add_left _ _) (hcV κ))

/-- A step towards [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not the lemma (see
the module docstring): the formula of quasi-linear size, clause by clause. For a problem `H` in
nondeterministic time `O(t n)` there are constants `K` and `c` and polynomial-time functions
`clauseBits`, `pos` and `clause` as follows. For an instance `a` whose encoding `x` has length `n`
let `T = t n + n + 2` and `κ = max (size (t n)) (size (n + 2)) + K`. The clauses
`clause ((κ, i), x[pos (κ, i)]?)` for `i < 2 ^ clauseBits κ` form a formula with three literals in
every clause, at most `c T log³ T` clauses and variables below `c T log³ T`, which is satisfiable
exactly when `a ∈ H`. The time of writing the formula and the space for a clause are not bounded as
in the lemma; that remains open under #4225. -/
public theorem exists_local_cnf_of_mem_NTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {H : Set α} (hH : H ∈ Complexity.NTIME enc t) :
    ∃ (K c : ℕ) (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ)
      (clause : (ℕ × ℕ) × Option Bool → Clause ℕ),
      ComputableInPolyTime clauseBits encUnary encUnary ∧
      ComputableInPolyTime pos (encProd encUnary encNat) encNat ∧
      ComputableInPolyTime clause (encProd (encProd encUnary encNat) (encSilentOption encBool))
        (encClause encNat) ∧
      ∀ a : α,
        let n := (enc a).length
        let T := t n + n + 2
        let κ := max (t n).size (n + 2).size + K
        let φ : CNF ℕ := (List.range (2 ^ clauseBits κ)).map
          fun i => clause ((κ, i), (enc a)[pos (κ, i)]?)
        (a ∈ H ↔ φ.Satisfiable) ∧ (∀ d ∈ φ, d.length = 3) ∧
          φ.length ≤ c * T * Nat.log 2 T ^ 3 ∧ ∀ d ∈ φ, ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3 := by
  obtain ⟨k, S, D, K, c, h⟩ := exists_formula_of_mem_NTIME hH
  refine ⟨K, c, fun κ => (Layout.mk k S κ).addressBits D.pairs.length,
    fun p => (Layout.mk k S p.1).inputIndex D p.2,
    fun p => (Layout.mk k S p.1.1).clauseAt D (fun _ => p.2) p.1.2,
    Layout.computableInPolyTime_addressBits k S D.pairs.length id',
    Layout.computableInPolyTime_inputIndex k S D,
    Layout.computableInPolyTime_clauseAt_symbol k S D, fun a => ?_⟩
  intro n T κ φ
  have hφ : φ = (Layout.mk k S κ).formula D ((enc a)[·]?) :=
    List.map_congr_left fun i _ => (Layout.clauseAt_eq_const _ D ((enc a)[·]?) i).symm
  obtain ⟨hsat, -, hlen, hvar⟩ := h a
  rw [hφ]
  exact ⟨hsat, fun d hd => Layout.length_of_mem_formula _ _ _ hd, hlen, hvar⟩

/-- A step towards [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not the lemma, whose
reduction runs in time `n log^O(1) n`: if `t n` is computable in unary in polynomial time from an
instance whose encoding has length `n`, a problem in nondeterministic time `O(t n)` reduces to
`ThreeSAT` by a polynomial-time map whose formulas have `O(T log³ T)` clauses and variables, where
`T = t n + n + 2`. A quasi-linear time bound on these multi-tape machines
is in `GenerationTime.lean`. -/
public theorem exists_cnf_of_mem_NTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} {H : Set α}
    (hH : H ∈ Complexity.NTIME enc t)
    (ht : ComputableInPolyTime (fun a => t (enc a).length) enc encUnary) :
    ∃ (c : ℕ) (f : α → CNF ℕ), ComputableInPolyTime f enc encCNF ∧
      ∀ a : α,
        let T := t (enc a).length + (enc a).length + 2
        (a ∈ H ↔ f a ∈ ThreeSAT) ∧ (f a).length ≤ c * T * Nat.log 2 T ^ 3 ∧
          ∀ d ∈ f a, ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3 := by
  obtain ⟨K, c, clauseBits, pos, clause, hbits, hpos, hclause, h⟩ :=
    exists_local_cnf_of_mem_NTIME hH
  set κ : α → ℕ := fun a => max (t (enc a).length).size ((enc a).length + 2).size + K with hκdef
  refine ⟨c, fun a => (List.range (2 ^ clauseBits (κ a))).map
    fun i => clause ((κ a, i), (enc a)[pos (κ a, i)]?), ?_, fun a => ?_⟩
  swap
  · intro T
    obtain ⟨hsat, hthree, hlen, hvar⟩ := h a
    exact ⟨hsat.trans ⟨fun hs => ⟨fun d hd => (hthree d hd).le, hs⟩, And.right⟩, hlen, hvar⟩
  have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
    (show ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary by
      fun_prop).comp henc
  -- the number of bits of a time
  have hta : ComputableInPolyTime (fun a => (t (enc a).length).size) enc encUnary :=
    binary_size.comp (unary_to_binary.comp ht)
  have htn : ComputableInPolyTime (fun a => ((enc a).length + 2).size) enc encUnary := by
    have hn2 : ComputableInPolyTime (fun a => (enc a).length + 2) enc encUnary := by fun_prop
    exact binary_size.comp (unary_to_binary.comp hn2)
  have hκ : ComputableInPolyTime κ enc encUnary := by
    have := unary_max' hta htn
    simp only [hκdef]
    fun_prop
  -- the number of clauses, in unary through the bound `c T⁴`
  have hnum : ComputableInPolyTime (fun a => 2 ^ clauseBits (κ a)) enc encUnary := by
    have hbin : ComputableInPolyTime (fun a => 2 ^ clauseBits (κ a)) enc encNat :=
      binary_two_pow.comp (hbits.comp hκ)
    have hbound : ComputableInPolyTime (fun a => c * (t (enc a).length + (enc a).length + 2) ^ 4)
        enc encUnary := by
      have hT : ComputableInPolyTime (fun a => t (enc a).length + (enc a).length + 2) enc
          encUnary := unary_add' (unary_add' ht hn) (const 2)
      exact unary_mul' (const c) ((unary_pow 4).comp hT)
    refine (binary_min_unary' hbound hbin).of_enc_eq fun a =>
      congrArg _ (Nat.min_eq_right ?_).symm
    obtain ⟨-, -, hlen, -⟩ := h a
    rw [List.length_map, List.length_range] at hlen
    refine hlen.trans ?_
    set T := t (enc a).length + (enc a).length + 2
    calc c * T * Nat.log 2 T ^ 3 ≤ c * T * T ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log_le_self _ _) 3)
      _ = c * T ^ 4 := by ring
  -- a clause, from the instance and its index
  have hone : ComputableInPolyTime (fun p : α × ℕ =>
      clause ((κ p.1, p.2), (enc p.1)[pos (κ p.1, p.2)]?)) (encProd enc encUnary)
      (encClause encNat) := by
    have hi : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    have hkey : ComputableInPolyTime (fun p : α × ℕ => (κ p.1, p.2)) (encProd enc encUnary)
        (encProd encUnary encNat) := (hκ.comp (fst _ _)).prod hi
    have hsym : ComputableInPolyTime (fun p : α × ℕ => (enc p.1)[pos (κ p.1, p.2)]?)
        (encProd enc encUnary) (encSilentOption encBool) :=
      (listGetElem?_binary encBool).comp
        ((bitsToList.comp (henc.comp (fst _ _))).prod (hpos.comp hkey))
    exact hclause.comp (hkey.prod hsym)
  exact (mapWithInput (range.comp hnum) hone).of_enc_eq fun _ => rfl

end Cslib.Complexity.CookLevin.Quasilinear
