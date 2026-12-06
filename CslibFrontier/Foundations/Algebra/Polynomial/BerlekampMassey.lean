/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringPrefix
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The linear-complexity profile and the Berlekamp–Massey algorithm

The *linear-complexity profile* of a sequence `u : ℕ → K` over a field is the sequence
`n ↦ L n`, where `L n = Cslib.LinearRecurringSeq.prefixLinearComplexity n u` is the linear
complexity of the first `n` terms. It is monotone with `L n ≤ n`, and it obeys the
*length-change rule* [Massey 1969, Theorem 2, p. 124][Massey1969]: if a generator of least
degree of the first `n` terms
also generates the first `n + 1`, then `L (n + 1) = L n`, and otherwise
`L (n + 1) = max (L n) (n + 1 - L n)`. When the minimal polynomial of `u` is nonzero the profile
is eventually the linear complexity of `u`.

The lower bound `n + 1 - L n ≤ L (n + 1)` is Theorem 1 of [Massey 1969, eq. (3), p. 122][Massey1969]
(Lemma 1, p. 123, in terms of `L`); here it is proved from the extension of generators to whole
sequences (`Cslib.LinearRecurringSeq.GeneratesPrefix.exists_extension`): two generators of
degrees `L₁ + L₂ ≤ n` of the first `n` and `n + 1` terms extend to sequences that agree on `n`
terms, hence are equal, so the first generator also generates the first `n + 1` terms. The upper
bound comes from the Berlekamp–Massey algorithm, which builds a generator of that degree.
The proofs are written for this file. Massey credits the algorithm to Berlekamp; the name
*length-change rule* is this file's.

## The algorithm

`Cslib.LinearRecurringSeq.berlekampMassey` takes a finite sequence, a list `s`, over a field with
decidable equality and returns a coefficient list (constant term first) and a length `L`: the list
is the coefficient list of a monic polynomial of degree `L` (`Cslib.LinearRecurringSeq.ofCoeffs`)
that generates `s`, and `L` is the linear complexity of `s`
(`Cslib.LinearRecurringSeq.berlekampMassey_correct`). Polynomials are characteristic polynomials,
as in `Cslib.LinearRecurringSeq.GeneratesPrefix`: `X ^ L + ∑ cᵢ X ^ i` generates `s` when
`s (j + L) = -∑ cᵢ s (j + i)` for `j + L < length s`. Massey's connection polynomial
`1 + c₁ D + ⋯ + c_L D ^ L` [Massey 1969, eq. (8), p. 123][Massey1969] is its reverse with respect to
the degree `L`; Massey allows `c_L = 0`, so a register is the pair of the connection polynomial
and `L`. The algorithm is a fold over the indices of `s` with list arithmetic, so the kernel
evaluates it; it uses `O(n²)` field operations on a list of length `n`.

Run on the first `2k` terms of a sequence of linear complexity at most `k`, the algorithm returns
the minimal polynomial and the linear complexity of the whole sequence
(`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`); for an `N`-periodic sequence `2N` terms
suffice (`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly_of_periodic`). Compare
[Massey 1969, Theorem 3 and its Corollary, pp. 124–125][Massey1969]: the shortest register for
the first `n` terms is unique if and only if `2L ≤ n`. The step to the minimal polynomial of the
whole sequence, and the periodic case, are this file's.

This gives a second way to certify a linear complexity in the kernel, next to the Hankel
certificates of `CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity`, whose checks run
on data produced by an untrusted tool. The algorithm needs no external data and no certificate;
the certificate checks are faster in the kernel and scale better to long sequences, and they also
cover the case where a certificate is already at hand.

## Main definitions

* `Cslib.LinearRecurringSeq.ofCoeffs`: the polynomial with a given coefficient list.
* `Cslib.LinearRecurringSeq.seqOfList`: the sequence of the terms of a list, then zeros.
* `Cslib.LinearRecurringSeq.berlekampMassey`: the Berlekamp–Massey algorithm.
* `Cslib.LinearRecurringSeq.linearComplexityProfile`: the profile of a list, computed by the
  algorithm.

## Main results

* `Cslib.LinearRecurringSeq.prefixLinearComplexity_mono`: the profile is monotone.
* `Cslib.LinearRecurringSeq.GeneratesPrefix.le_natDegree_add`: the lower bound of the length-change
  rule.
* `Cslib.LinearRecurringSeq.prefixLinearComplexity_succ_of_generatesPrefix`,
  `Cslib.LinearRecurringSeq.prefixLinearComplexity_succ_of_not_generatesPrefix`: the
  length-change rule.
* `Cslib.LinearRecurringSeq.eventually_prefixLinearComplexity_eq`: the profile is eventually the
  linear complexity.
* `Cslib.LinearRecurringSeq.berlekampMassey_correct`: the algorithm returns a generator of least
  degree.
* `Cslib.LinearRecurringSeq.prefixLinearComplexity_eq_berlekampMassey`,
  `Cslib.LinearRecurringSeq.linearComplexityProfile_eq`: the algorithm computes the profile.
* `Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`,
  `Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly_of_periodic`: it computes the minimal
  polynomial from enough terms.

## References

* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969], IEEE Trans. Inform.
  Theory 15(1) (1969), 122–127.
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8, §6.
-/

@[expose] public section

namespace Cslib.LinearRecurringSeq

open Polynomial

variable {K : Type*} [Field K]

/-! ### The linear-complexity profile -/

/-- A generator of the first `n` terms generates every shorter prefix. -/
theorem GeneratesPrefix.mono {m n : ℕ} {u : ℕ → K} {p : K[X]} (h : GeneratesPrefix n u p)
    (hmn : m ≤ n) : GeneratesPrefix m u p :=
  ⟨h.1, fun j hj => h.2 j (by omega)⟩

/-- **The linear-complexity profile is monotone.** -/
theorem prefixLinearComplexity_mono (u : ℕ → K) :
    Monotone fun n => prefixLinearComplexity n u := fun m n hmn => by
  obtain ⟨p, hp, hpd⟩ := exists_generatesPrefix n u
  change prefixLinearComplexity m u ≤ prefixLinearComplexity n u
  rw [← hpd]
  exact prefixLinearComplexity_le (hp.mono hmn)

/-- **Two short generators of consecutive prefixes agree on the next term**: if `p` generates
the first `n` terms, `q` generates the first `n + 1`, and `deg p + deg q ≤ n`, then `p` also
generates the first `n + 1` terms. Both extend to whole sequences that agree on `n` terms, and
such sequences are equal. -/
theorem GeneratesPrefix.succ_of_natDegree_add_le {n : ℕ} {u : ℕ → K} {p q : K[X]}
    (hp : GeneratesPrefix n u p) (hq : GeneratesPrefix (n + 1) u q)
    (h : p.natDegree + q.natDegree ≤ n) : GeneratesPrefix (n + 1) u p := by
  obtain ⟨v, hv, hvu⟩ := hq.exists_extension
  obtain ⟨w, hw, hwu⟩ := hp.exists_extension
  have hvq : linearComplexity v ≤ q.natDegree :=
    natDegree_le_of_dvd (minpoly_dvd_iff.2 hv) hq.1.ne_zero
  have hwp : linearComplexity w ≤ p.natDegree :=
    natDegree_le_of_dvd (minpoly_dvd_iff.2 hw) hp.1.ne_zero
  have e : w = v := eq_of_forall_lt_linearComplexity_add (minpoly_ne_zero hp.1.ne_zero hw)
    (minpoly_ne_zero hq.1.ne_zero hv) fun j hj => by rw [hwu j (by omega), hvu j (by omega)]
  exact (generatesPrefix_of_aeval_shift hp.1 (e ▸ hw)).congr hvu

/-- **The lower bound of the length-change rule** [Massey 1969, Theorem 1, p. 122][Massey1969]: if
`p` generates the first `n` terms but not the first `n + 1`, every generator `q` of the first
`n + 1` terms has `deg p + deg q ≥ n + 1`. -/
theorem GeneratesPrefix.le_natDegree_add {n : ℕ} {u : ℕ → K} {p q : K[X]}
    (hp : GeneratesPrefix n u p) (hp' : ¬GeneratesPrefix (n + 1) u p)
    (hq : GeneratesPrefix (n + 1) u q) : n + 1 ≤ p.natDegree + q.natDegree := by
  by_contra h
  exact hp' (hp.succ_of_natDegree_add_le hq (by omega))

/-- If a generator of least degree of the first `n` terms fails on the first `n + 1`, the linear
complexity of the first `n + 1` terms is at least `n + 1 - L n`. -/
theorem le_prefixLinearComplexity_succ {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hp : GeneratesPrefix n u p) (hp' : ¬GeneratesPrefix (n + 1) u p) :
    n + 1 - p.natDegree ≤ prefixLinearComplexity (n + 1) u := by
  obtain ⟨q, hq, hqd⟩ := exists_generatesPrefix (n + 1) u
  have := hp.le_natDegree_add hp' hq
  omega

/-- **The length-change rule, first case** [Massey 1969, Theorem 2, p. 124][Massey1969]: if a
generator of least degree of the first `n` terms also generates the first `n + 1`, the linear
complexity does not change. -/
theorem prefixLinearComplexity_succ_of_generatesPrefix {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hpd : p.natDegree = prefixLinearComplexity n u) (hp' : GeneratesPrefix (n + 1) u p) :
    prefixLinearComplexity (n + 1) u = prefixLinearComplexity n u :=
  le_antisymm (hpd ▸ prefixLinearComplexity_le hp')
    (prefixLinearComplexity_mono u (Nat.le_succ n))

/-- **The profile is eventually the linear complexity** of a sequence with a nonzero minimal
polynomial, from index `2 * linearComplexity u` on. -/
theorem eventually_prefixLinearComplexity_eq {u : ℕ → K} (hu : minpoly u ≠ 0) :
    ∀ᶠ n in Filter.atTop, prefixLinearComplexity n u = linearComplexity u :=
  Filter.eventually_atTop.2 ⟨2 * linearComplexity u, fun _ hn =>
    prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)⟩

/-! ### Coefficient lists -/

/-- The polynomial `∑ lᵢ X ^ i` with coefficient list `l`, constant term first. -/
noncomputable def ofCoeffs : List K → K[X]
  | [] => 0
  | a :: l => C a + X * ofCoeffs l

@[simp] theorem ofCoeffs_nil : ofCoeffs ([] : List K) = 0 := rfl

theorem ofCoeffs_cons (a : K) (l : List K) : ofCoeffs (a :: l) = C a + X * ofCoeffs l := rfl

/-- Coefficient `i` of `ofCoeffs l` is entry `i` of `l`, or `0` past its end. -/
theorem coeff_ofCoeffs (l : List K) (i : ℕ) : (ofCoeffs l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [ofCoeffs_cons]
    | succ i => simp [ofCoeffs_cons, ih]

theorem ofCoeffs_replicate_append (k : ℕ) (l : List K) :
    ofCoeffs (List.replicate k 0 ++ l) = X ^ k * ofCoeffs l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, ofCoeffs_cons, ih, map_zero,
      zero_add, pow_succ', mul_assoc]

theorem ofCoeffs_map_mul (c : K) (l : List K) :
    ofCoeffs (l.map (c * ·)) = C c * ofCoeffs l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, ofCoeffs_cons, ofCoeffs_cons, ih, C_mul]; ring

/-- The difference of two coefficient lists, entry by entry, padding the shorter with zeros. -/
def subCoeffs : List K → List K → List K
  | [], m => m.map (-·)
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a - b) :: subCoeffs l m

theorem ofCoeffs_map_neg (l : List K) : ofCoeffs (l.map (-·)) = -ofCoeffs l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, ofCoeffs_cons, ofCoeffs_cons, ih, map_neg]; ring

theorem ofCoeffs_subCoeffs (l m : List K) :
    ofCoeffs (subCoeffs l m) = ofCoeffs l - ofCoeffs m := by
  induction l generalizing m with
  | nil => rw [subCoeffs, ofCoeffs_map_neg, ofCoeffs_nil, zero_sub]
  | cons a l ih =>
    cases m with
    | nil => simp [subCoeffs]
    | cons b m => rw [subCoeffs, ofCoeffs_cons, ih, ofCoeffs_cons, ofCoeffs_cons, map_sub]; ring

/-- The sum `∑ lᵢ sᵢ` over the common length of two lists. -/
def dotCoeffs [Mul K] [Add K] [Zero K] : List K → List K → K
  | a :: l, b :: s => a * b + dotCoeffs l s
  | _, _ => 0

/-- The sequence of the terms of a list, followed by zeros. -/
def seqOfList (s : List K) : ℕ → K := fun j => s.getD j 0

theorem seqOfList_map_range {n j : ℕ} (u : ℕ → K) (hj : j < n) :
    seqOfList ((List.range n).map u) j = u j := by
  simp [seqOfList, List.getD_eq_getElem?_getD, hj]

/-- Term `j` of `aeval shift p` applied to a polynomial with coefficient list `a :: l`. -/
theorem aeval_shift_ofCoeffs_cons (a : K) (l : List K) (u : ℕ → K) (j : ℕ) :
    aeval shift (ofCoeffs (a :: l)) u j = a * u j + aeval shift (ofCoeffs l) u (j + 1) := by
  have h1 := shift_pow_apply 1 (aeval shift (ofCoeffs l) u) j
  rw [pow_one] at h1
  rw [ofCoeffs_cons, map_add, map_mul, aeval_C, aeval_X, LinearMap.add_apply, Pi.add_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, h1]

/-- **The discrepancy is an inner product**: term `j` of `aeval shift (ofCoeffs l)` applied to the
sequence of `s` is the inner product of `l` with the terms of `s` from index `j` on. -/
theorem dotCoeffs_drop (l s : List K) (j : ℕ) :
    dotCoeffs l (s.drop j) = aeval shift (ofCoeffs l) (seqOfList s) j := by
  induction l generalizing j with
  | nil => simp [dotCoeffs]
  | cons a l ih =>
    rw [aeval_shift_ofCoeffs_cons, ← ih]
    by_cases hj : j < s.length
    · rw [List.drop_eq_getElem_cons hj, dotCoeffs, seqOfList, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), seqOfList,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      cases l <;> simp [dotCoeffs]

/-! ### The Berlekamp–Massey algorithm -/

/-- The state of the Berlekamp–Massey algorithm after `n` steps: the current generator `conn`
(a coefficient list) and its degree `len`; the generator `prev` of degree at most `prevLen` that
was current before the last change of length, its discrepancy `prevDisc`, and the number `gap` of
steps since that change. -/
structure BMState (K : Type*) where
  /-- The coefficient list of the current generator. -/
  conn : List K
  /-- Its degree, the linear complexity of the terms seen so far. -/
  len : ℕ
  /-- The coefficient list of the generator before the last change of length. -/
  prev : List K
  /-- The length before the last change. -/
  prevLen : ℕ
  /-- The discrepancy of `prev` at the step of the last change. -/
  prevDisc : K
  /-- The number of steps since the last change. -/
  gap : ℕ

/-- The initial state: the generator `1` of the empty sequence. The previous generator `1` with
discrepancy `1` one step before the start is a placeholder: it is only used at the first nonzero
term, where any monic polynomial of the new degree is a generator. -/
def bmInit : BMState K := ⟨[1], 0, [1], 0, 1, 1⟩

/-- Term `j` of `aeval shift (X ^ a * p)` is term `j + a` of `aeval shift p`. -/
private theorem aeval_shift_X_pow_mul (a : ℕ) (p : K[X]) (u : ℕ → K) (j : ℕ) :
    aeval shift (X ^ a * p) u j = aeval shift p u (j + a) := by
  rw [map_mul, mul_apply_eq_comp, map_pow, aeval_X, shift_pow_apply]

section Algorithm

variable [DecidableEq K]

/-- **One step of the Berlekamp–Massey algorithm**, at index `n` of `s`. With the current
generator `p` of degree `L`, the discrepancy `d` is term `n - L` of `aeval shift p` (the window
ending at index `n`). If `d = 0`, `p` also generates the next term. Otherwise the new generator,
of degree `D = max L (n + 1 - L)`, is `X ^ (D - L) * p - (d / d') * X ^ e * p'`, where `p'` and
`d'` are the previous generator and its discrepancy, and the shift `e` lines up the two
discrepancies; when `D > L` the current generator becomes the previous one. This is eq. (14) of
[Massey 1969, p. 123][Massey1969] for reversed polynomials, with steps 4) and 5) of his algorithm
(p. 124) selected by `2 * L ≤ n`. -/
def bmStep (s : List K) (st : BMState K) (n : ℕ) : BMState K :=
  let d := dotCoeffs st.conn (s.drop (n - st.len))
  if d = 0 then { st with gap := st.gap + 1 } else
    let D := max st.len (n + 1 - st.len)
    let q := subCoeffs (List.replicate (D - st.len) 0 ++ st.conn)
      (List.replicate (D - st.gap - st.prevLen) 0 ++ st.prev.map (d / st.prevDisc * ·))
    if 2 * st.len ≤ n then ⟨q, D, st.conn, st.len, d, 1⟩
    else { st with conn := q, gap := st.gap + 1 }

/-- The state after the first `n` steps on `s`. -/
def bmRun (s : List K) (n : ℕ) : BMState K := (List.range n).foldl (bmStep s) bmInit

/-- **The Berlekamp–Massey algorithm** [Massey 1969, §III, p. 124][Massey1969]: the coefficient list
of a generator of least degree of the list `s`, constant term first, and its degree. -/
def berlekampMassey (s : List K) : List K × ℕ :=
  let st := bmRun s s.length
  (st.conn, st.len)

/-- **The linear-complexity profile of a list**, by the algorithm: entry `n` is the linear
complexity of the first `n` terms, for `n ≤ length s`. -/
def linearComplexityProfile (s : List K) : List ℕ :=
  (List.range (s.length + 1)).map fun n => (bmRun s n).len

theorem bmRun_succ (s : List K) (n : ℕ) : bmRun s (n + 1) = bmStep s (bmRun s n) n := by
  rw [bmRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- A step keeps the length or changes it to `max L (n + 1 - L)`. -/
theorem bmStep_len (s : List K) (st : BMState K) (n : ℕ) :
    (bmStep s st n).len = st.len ∨ (bmStep s st n).len = max st.len (n + 1 - st.len) := by
  unfold bmStep
  dsimp only
  split_ifs with h0 h2
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The invariant of the algorithm after `n` steps on the sequence `u`. -/
private structure BMInv (u : ℕ → K) (n : ℕ) (st : BMState K) : Prop where
  monic : (ofCoeffs st.conn).Monic
  natDegree : (ofCoeffs st.conn).natDegree = st.len
  generates : GeneratesPrefix n u (ofCoeffs st.conn)
  len_eq : st.len = prefixLinearComplexity n u
  gap_pos : 1 ≤ st.gap
  gap_add : st.gap + st.prevLen + st.len = n + 1
  prev_natDegree : (ofCoeffs st.prev).natDegree ≤ st.prevLen
  prev : st.len ≠ 0 → st.prevDisc ≠ 0 ∧
    (∀ i, i + st.prevLen + st.gap < n → aeval shift (ofCoeffs st.prev) u i = 0) ∧
    aeval shift (ofCoeffs st.prev) u (n - st.gap - st.prevLen) = st.prevDisc

omit [DecidableEq K] in
private theorem bmInv_init (u : ℕ → K) : BMInv u 0 bmInit := by
  have h1 : ofCoeffs [(1 : K)] = 1 := by simp [ofCoeffs_cons]
  refine ⟨?_, ?_, ⟨?_, fun j hj => by omega⟩, ?_, le_rfl, rfl, ?_, fun h => absurd rfl h⟩
  · simp [bmInit, h1]
  · simp [bmInit, h1]
  · simp [bmInit, h1]
  · exact (Nat.le_zero.1 (prefixLinearComplexity_le_length 0 u)).symm
  · simp [bmInit, h1]

private theorem bmInv_step {s : List K} {n : ℕ} {st : BMState K}
    (h : BMInv (seqOfList s) n st) : BMInv (seqOfList s) (n + 1) (bmStep s st n) := by
  set u := seqOfList s
  obtain ⟨hmon, hdeg, hgen, hlen, hgap, hgapadd, hprevdeg, hprev⟩ := h
  have hLn : st.len ≤ n := hlen ▸ prefixLinearComplexity_le_length n u
  have hd : dotCoeffs st.conn (s.drop (n - st.len)) =
      aeval shift (ofCoeffs st.conn) u (n - st.len) := dotCoeffs_drop _ _ _
  unfold bmStep
  dsimp only
  rw [hd]
  set d := aeval shift (ofCoeffs st.conn) u (n - st.len) with hd_def
  have hmono : prefixLinearComplexity n u ≤ prefixLinearComplexity (n + 1) u :=
    prefixLinearComplexity_mono u (Nat.le_succ n)
  -- the invariant for the previous generator when it is unchanged
  have hprev' : st.len ≠ 0 → st.prevDisc ≠ 0 ∧
      (∀ i, i + st.prevLen + (st.gap + 1) < n + 1 →
        aeval shift (ofCoeffs st.prev) u i = 0) ∧
      aeval shift (ofCoeffs st.prev) u (n + 1 - (st.gap + 1) - st.prevLen) = st.prevDisc :=
    fun hL => by
      obtain ⟨h1, h2, h3⟩ := hprev hL
      have e : n + 1 - (st.gap + 1) = n - st.gap := by omega
      exact ⟨h1, fun i hi => h2 i (by omega), by rw [e]; exact h3⟩
  split_ifs with h0 h2
  · -- the discrepancy vanishes: `p` generates the next term
    have hgen' : GeneratesPrefix (n + 1) u (ofCoeffs st.conn) := ⟨hmon, fun j hj => by
      rw [hdeg] at hj
      rcases Nat.lt_or_ge (j + st.len) n with h | h
      · exact hgen.2 j (by rw [hdeg]; exact h)
      · rw [show j = n - st.len by omega]; exact h0⟩
    exact ⟨hmon, hdeg, hgen', (hlen.trans (prefixLinearComplexity_succ_of_generatesPrefix
      (hdeg.trans hlen) hgen').symm), Nat.le_succ_of_le hgap,
      show st.gap + 1 + st.prevLen + st.len = n + 1 + 1 by omega, hprevdeg, hprev'⟩
  all_goals
    -- the new generator
    set D := max st.len (n + 1 - st.len) with hD
    have hD1 : st.len ≤ D := le_max_left _ _
    have hD2 : n + 1 - st.len ≤ D := le_max_right _ _
    set e := D - st.gap - st.prevLen with he
    set c := d / st.prevDisc
    have hq : ofCoeffs (subCoeffs (List.replicate (D - st.len) 0 ++ st.conn)
        (List.replicate e 0 ++ st.prev.map (c * ·))) =
        X ^ (D - st.len) * ofCoeffs st.conn - X ^ e * (C c * ofCoeffs st.prev) := by
      rw [ofCoeffs_subCoeffs, ofCoeffs_replicate_append, ofCoeffs_replicate_append,
        ofCoeffs_map_mul]
    have hm1 : (X ^ (D - st.len) * ofCoeffs st.conn).Monic := (monic_X_pow _).mul hmon
    have hd1 : (X ^ (D - st.len) * ofCoeffs st.conn).natDegree = D := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hmon.ne_zero, natDegree_X_pow, hdeg]; omega
    have hd2 : (X ^ e * (C c * ofCoeffs st.prev)).natDegree < D := by
      refine (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le e)
        (natDegree_C_mul_le c _))).trans_lt ?_
      omega
    have hqm : (X ^ (D - st.len) * ofCoeffs st.conn -
        X ^ e * (C c * ofCoeffs st.prev)).Monic :=
      hm1.sub_of_left (degree_lt_degree (hd2.trans_eq hd1.symm))
    have hqd : (X ^ (D - st.len) * ofCoeffs st.conn -
        X ^ e * (C c * ofCoeffs st.prev)).natDegree = D :=
      (natDegree_sub_eq_left_of_natDegree_lt (hd2.trans_eq hd1.symm)).trans hd1
    have hqgen : GeneratesPrefix (n + 1) u (X ^ (D - st.len) * ofCoeffs st.conn -
        X ^ e * (C c * ofCoeffs st.prev)) := by
      refine ⟨hqm, fun j hj => ?_⟩
      rw [hqd] at hj
      rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, aeval_shift_X_pow_mul,
        aeval_shift_X_pow_mul, map_mul, aeval_C, mul_apply_eq_comp,
        Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
      have hL : st.len ≠ 0 := by
        rintro hL
        rw [hL] at hD2
        omega
      obtain ⟨hdisc, hz, hdv⟩ := hprev hL
      rcases Nat.lt_or_ge (j + D) n with hjD | hjD
      · rw [hgen.2 _ (by rw [hdeg]; omega), hz _ (by omega), mul_zero, sub_zero]
      · rw [show j + (D - st.len) = n - st.len by omega,
          show j + e = n - st.gap - st.prevLen by omega, hdv, div_mul_cancel₀ _ hdisc,
          ← hd_def, sub_self]
    -- the linear complexity of the next prefix is `D`
    have hnot : ¬GeneratesPrefix (n + 1) u (ofCoeffs st.conn) := fun hg =>
      h0 (hg.2 (n - st.len) (by rw [hdeg]; omega))
    have hge := le_prefixLinearComplexity_succ hgen hnot
    have hle := prefixLinearComplexity_le hqgen
    rw [hqd] at hle
    rw [hdeg] at hge
    have hlenD : D = prefixLinearComplexity (n + 1) u := by omega
  · -- the length changes
    have hDn : D = n + 1 - st.len := max_eq_right (by omega)
    refine ⟨?_, ?_, ?_, hlenD, le_rfl, ?_, hdeg.le, fun _ => ⟨h0, fun i hi => ?_, ?_⟩⟩
    · rw [hq]; exact hqm
    · rw [hq]; exact hqd
    · rw [hq]; exact hqgen
    · change 1 + st.len + D = n + 1 + 1
      omega
    · change i + st.len + 1 < n + 1 at hi
      exact hgen.2 i (by rw [hdeg]; omega)
    · change aeval shift (ofCoeffs st.conn) u (n + 1 - 1 - st.len) = d
      rw [show n + 1 - 1 - st.len = n - st.len by omega]
  · -- the length stays
    have hDL : D = st.len := max_eq_left (by omega)
    refine ⟨?_, ?_, ?_, ?_, Nat.le_succ_of_le hgap, ?_, hprevdeg, hprev'⟩
    · rw [hq]; exact hqm
    · change (ofCoeffs _).natDegree = st.len
      rw [hq, hqd, hDL]
    · rw [hq]; exact hqgen
    · change st.len = _
      omega
    · change st.gap + 1 + st.prevLen + st.len = n + 1 + 1
      omega

private theorem bmInv_run (s : List K) (n : ℕ) : BMInv (seqOfList s) n (bmRun s n) := by
  induction n with
  | zero => exact bmInv_init _
  | succ n ih => rw [bmRun_succ]; exact bmInv_step ih

/-- The state after `n` steps holds a monic generator of the first `n` terms of degree their
linear complexity. -/
theorem bmRun_correct (s : List K) (n : ℕ) :
    GeneratesPrefix n (seqOfList s) (ofCoeffs (bmRun s n).conn) ∧
      (ofCoeffs (bmRun s n).conn).natDegree = (bmRun s n).len ∧
      (bmRun s n).len = prefixLinearComplexity n (seqOfList s) :=
  let h := bmInv_run s n
  ⟨h.generates, h.natDegree, h.len_eq⟩

/-- **Correctness of the Berlekamp–Massey algorithm**: it returns the coefficient list of a monic
generator of the list `s` and its degree, which is the linear complexity of `s`; so the generator
has least degree. -/
theorem berlekampMassey_correct (s : List K) :
    GeneratesPrefix s.length (seqOfList s) (ofCoeffs (berlekampMassey s).1) ∧
      (ofCoeffs (berlekampMassey s).1).natDegree = (berlekampMassey s).2 ∧
      (berlekampMassey s).2 = prefixLinearComplexity s.length (seqOfList s) :=
  bmRun_correct s s.length

/-- **The algorithm computes the linear complexity of a prefix**: run on the first `n` terms of
`u`, it returns their linear complexity. -/
theorem prefixLinearComplexity_eq_berlekampMassey (n : ℕ) (u : ℕ → K) :
    prefixLinearComplexity n u = (berlekampMassey ((List.range n).map u)).2 := by
  rw [(berlekampMassey_correct _).2.2, List.length_map, List.length_range,
    prefixLinearComplexity_congr fun j hj => seqOfList_map_range u hj]

/-- Run on the first `n` terms of `u`, the algorithm returns a generator of them. -/
theorem generatesPrefix_berlekampMassey (n : ℕ) (u : ℕ → K) :
    GeneratesPrefix n u (ofCoeffs (berlekampMassey ((List.range n).map u)).1) := by
  have h := (berlekampMassey_correct ((List.range n).map u)).1
  rw [List.length_map, List.length_range] at h
  exact h.congr fun j hj => seqOfList_map_range u hj

/-- **The profile computed by the algorithm**: entry `n` of `linearComplexityProfile s` is the
linear complexity of the first `n` terms of `s`. -/
theorem linearComplexityProfile_eq (s : List K) :
    linearComplexityProfile s =
      (List.range (s.length + 1)).map fun n => prefixLinearComplexity n (seqOfList s) :=
  List.map_congr_left fun n _ => (bmRun_correct s n).2.2

/-- The profile of `u` up to `n`, from the algorithm run on the first `n` terms. -/
theorem linearComplexityProfile_map_range (n : ℕ) (u : ℕ → K) :
    (List.range (n + 1)).map (fun k => prefixLinearComplexity k u) =
      linearComplexityProfile ((List.range n).map u) := by
  rw [linearComplexityProfile_eq, List.length_map, List.length_range]
  refine List.map_congr_left fun k hk => prefixLinearComplexity_congr fun j hj => ?_
  rw [List.mem_range] at hk
  exact (seqOfList_map_range u (by omega)).symm

end Algorithm

/-! ### The length-change rule -/

/-- **The upper bound of the length-change rule** [Massey 1969, eq. (15), p. 123][Massey1969]:
`L (n + 1) ≤ max (L n) (n + 1 - L n)`, from the generator that the algorithm builds. -/
theorem prefixLinearComplexity_succ_le_max (n : ℕ) (u : ℕ → K) :
    prefixLinearComplexity (n + 1) u ≤
      max (prefixLinearComplexity n u) (n + 1 - prefixLinearComplexity n u) := by
  classical
  set s := (List.range (n + 1)).map u
  have hs : ∀ k ≤ n + 1, prefixLinearComplexity k u = (bmRun s k).len := fun k hk => by
    rw [(bmRun_correct s k).2.2]
    exact prefixLinearComplexity_congr fun j hj => (seqOfList_map_range u (by omega)).symm
  rw [hs n (Nat.le_succ n), hs (n + 1) le_rfl, bmRun_succ]
  rcases bmStep_len s (bmRun s n) n with h | h <;> rw [h]
  · exact le_max_left _ _

/-- **The length-change rule, second case** [Massey 1969, Theorem 2, p. 124][Massey1969]: if a
generator of least degree of the first `n` terms does not generate the first `n + 1`, then
`L (n + 1) = max (L n) (n + 1 - L n)`. -/
theorem prefixLinearComplexity_succ_of_not_generatesPrefix {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hp : GeneratesPrefix n u p) (hpd : p.natDegree = prefixLinearComplexity n u)
    (hp' : ¬GeneratesPrefix (n + 1) u p) :
    prefixLinearComplexity (n + 1) u =
      max (prefixLinearComplexity n u) (n + 1 - prefixLinearComplexity n u) := by
  refine le_antisymm (prefixLinearComplexity_succ_le_max n u) (max_le
    (prefixLinearComplexity_mono u (Nat.le_succ n)) ?_)
  rw [← hpd]
  exact le_prefixLinearComplexity_succ hp hp'

open Classical in
/-- **The length-change rule**, both cases [Massey 1969, Theorem 2, p. 124][Massey1969]: for a
generator `p` of least degree of the first `n` terms, `L (n + 1)` is `L n` if `p` generates the
first `n + 1` terms and `max (L n) (n + 1 - L n)` otherwise. -/
theorem prefixLinearComplexity_succ {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hp : GeneratesPrefix n u p) (hpd : p.natDegree = prefixLinearComplexity n u) :
    prefixLinearComplexity (n + 1) u = if GeneratesPrefix (n + 1) u p then
      prefixLinearComplexity n u
    else max (prefixLinearComplexity n u) (n + 1 - prefixLinearComplexity n u) := by
  split_ifs with h
  · exact prefixLinearComplexity_succ_of_generatesPrefix hpd h
  · exact prefixLinearComplexity_succ_of_not_generatesPrefix hp hpd h

/-! ### The minimal polynomial from enough terms -/

variable [DecidableEq K]

/-- **The algorithm finds the minimal polynomial**: run on the first `n ≥ 2 * linearComplexity u`
terms of a sequence `u` with a nonzero minimal polynomial, it returns the coefficient list of the
minimal polynomial and the linear complexity. -/
theorem berlekampMassey_eq_minpoly {u : ℕ → K} (hu : minpoly u ≠ 0) {n : ℕ}
    (hn : 2 * linearComplexity u ≤ n) :
    ofCoeffs (berlekampMassey ((List.range n).map u)).1 = minpoly u ∧
      (berlekampMassey ((List.range n).map u)).2 = linearComplexity u := by
  have hgen := generatesPrefix_berlekampMassey n u
  have hdeg : (ofCoeffs (berlekampMassey ((List.range n).map u)).1).natDegree =
      linearComplexity u := by
    rw [(berlekampMassey_correct _).2.1, ← prefixLinearComplexity_eq_berlekampMassey,
      prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)]
  have hann := aeval_shift_eq_zero_of_generatesPrefix hu hgen (by omega)
  refine ⟨eq_of_monic_of_dvd_of_natDegree_le (monic_minpoly hu) hgen.1
    (minpoly_dvd_iff.2 hann) hdeg.le, ?_⟩
  rw [← prefixLinearComplexity_eq_berlekampMassey,
    prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)]

/-- **For an `N`-periodic sequence, `2N` terms suffice**: run on them, the algorithm returns the
minimal polynomial and the linear complexity. No certificate is needed. -/
theorem berlekampMassey_eq_minpoly_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) :
    ofCoeffs (berlekampMassey ((List.range (2 * N)).map u)).1 = minpoly u ∧
      (berlekampMassey ((List.range (2 * N)).map u)).2 = linearComplexity u := by
  refine berlekampMassey_eq_minpoly (minpoly_ne_zero_of_periodic hN hu) ?_
  have : linearComplexity u ≤ N :=
    (natDegree_le_of_dvd (minpoly_dvd_X_pow_sub_one hu) (X_pow_sub_C_ne_zero hN 1)).trans
      ((natDegree_sub_le _ _).trans (by simp))
  omega

end Cslib.LinearRecurringSeq
