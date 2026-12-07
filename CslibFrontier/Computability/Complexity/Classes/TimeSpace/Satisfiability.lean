/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.LowerBound
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# A time–space lower bound for satisfiability

Neither `SAT` nor `ThreeSAT` is decided by a deterministic multitape machine in time
`O(n ^ (p / q))` and work space `O(n ^ (r / q))` when `p ^ 2 + 2 * p * r < 2 * q ^ 2`, where `n` is
the length of the code of the formula. This includes the bound `SAT ∉ TISP(n ^ 1.1, n ^ 0.1)` of
[Arora and Barak, Theorem 5.13][AroraBarak09]. It also gives, for every `c < √2`, a bound
`SAT ∉ TISP(n ^ c, n ^ d)` with some `d > 0`. These last bounds are a step towards the theorem of
[Lipton and Viglas][LiptonViglas1999], not that theorem: its machines have random access, and the
machines here are multitape machines.

The argument is that for nondeterministic linear time
(`Cslib.Complexity.not_NTIME_linear_subset_TISP`), with the quasi-linear Cook–Levin reduction in
two places. A fast machine for satisfiability gives a fast machine for nondeterministic linear
time, since the reduction runs in quasi-linear time; this feeds the slowdown. The speedup runs the
machine for satisfiability on the formula of a nondeterministic problem as a virtual input: the
variables are moved up by a power of two, so that every clause has a code of the same length, and
a bit of the code is computed from the instance and its position.

## Main results

* `Cslib.Complexity.not_SAT_mem_TISP`, `Cslib.Complexity.not_ThreeSAT_mem_TISP`.
* `Cslib.Complexity.exists_not_SAT_mem_TISP_rpow`,
  `Cslib.Complexity.exists_not_ThreeSAT_mem_TISP_rpow`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007]
-/

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Logic.PL
  CookLevin.Quasilinear

/-! ### Polylogarithmic factors -/

/-- A power of `(n + 1) ^ e` times a polylogarithm loses at most one in the exponent. -/
private theorem exists_polylog_pow_le (e d j : ℕ) :
    ∃ C, ∀ n : ℕ, ((n + 1) ^ e * (n.size + 1) ^ d) ^ j ≤ C * (n + 1) ^ (e * j + 1) := by
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le (d * j)
  refine ⟨C, fun n => ?_⟩
  have h := hC n
  rw [length_encNat_eq_size] at h
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ]
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

/-- A power of the number of bits of `n` is `O(n)`. -/
private theorem exists_size_pow_le (d : ℕ) : ∃ C, ∀ n : ℕ, (n.size + 1) ^ d ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le d
  exact ⟨C, fun n => by simpa only [length_encNat_eq_size] using hC n⟩

/-- A bound on a power bounds the number. -/
private theorem le_mul_of_pow_le {v b C q : ℕ} (hq : q ≠ 0) (h : v ^ q ≤ C * b ^ q) :
    v ≤ (C + 1) * b := by
  refine (Nat.pow_le_pow_iff_left hq).mp (h.trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_self_pow hq _))

/-- If `v(m) ^ q ≤ C (m + 1) ^ r` and `m` is at most `n ^ e` up to a polylogarithm, then
`v(m) = O(n ^ u)` for the exponent `u` with `u q K = e (r K + 1)`: the extra one absorbs the
polylogarithm. -/
private theorem exists_le_pow_of_polylog {v : ℕ → ℕ} {q r C : ℕ}
    (hv : ∀ m, v m ^ q ≤ C * (m + 1) ^ r) (hq : 0 < q) {K e u : ℕ} (hK : 0 < K) (he : 0 < e)
    (hu : e * (r * K + 1) = u * (q * K)) (N d : ℕ) :
    ∃ K', ∀ n m : ℕ, m + 1 ≤ N * ((n + 1) ^ e * (n.size + 1) ^ d) → v m ≤ K' * (n + 1) ^ u := by
  obtain ⟨C', hC'⟩ := exists_polylog_pow_le e d (r * K)
  refine ⟨C ^ K * N ^ (r * K) * C' + 1, fun n m hm =>
    le_mul_of_pow_le (Nat.mul_pos hq hK).ne' ?_⟩
  calc v m ^ (q * K) = (v m ^ q) ^ K := pow_mul _ _ _
    _ ≤ (C * (m + 1) ^ r) ^ K := Nat.pow_le_pow_left (hv m) K
    _ = C ^ K * (m + 1) ^ (r * K) := by rw [mul_pow, ← pow_mul]
    _ ≤ C ^ K * (N * ((n + 1) ^ e * (n.size + 1) ^ d)) ^ (r * K) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = C ^ K * N ^ (r * K) * ((n + 1) ^ e * (n.size + 1) ^ d) ^ (r * K) := by
      rw [mul_pow N, Nat.mul_assoc]
    _ ≤ C ^ K * N ^ (r * K) * (C' * (n + 1) ^ (e * (r * K) + 1)) := Nat.mul_le_mul_left _ (hC' n)
    _ = C ^ K * N ^ (r * K) * C' * (n + 1) ^ (e * (r * K) + 1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ C ^ K * N ^ (r * K) * C' * ((n + 1) ^ u) ^ (q * K) := by
      rw [← pow_mul, ← hu, Nat.mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))

/-! ### Sizes of the formula

The formula of an instance of length `n` of a problem in time `O((n + 1) ^ e)`. -/

/-- A quantity `c T log³ T` with `T < 2 ^ (k + 1)` is below `2 ^ (c + 4 k + 1)`. -/
private theorem mul_log_pow_lt_two_pow (c : ℕ) {T k : ℕ} (hT : T < 2 ^ (k + 1)) :
    c * T * Nat.log 2 T ^ 3 < 2 ^ (c + 4 * k + 1) := by
  have hlog : Nat.log 2 T ≤ k := by
    rcases eq_or_ne T 0 with rfl | h0
    · simp
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h0 hT)
  have h3 : Nat.log 2 T ^ 3 ≤ 2 ^ (3 * k) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (hlog.trans Nat.lt_two_pow_self.le) 3
  calc c * T * Nat.log 2 T ^ 3 ≤ c * 2 ^ (k + 1) * 2 ^ (3 * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c hT.le) h3
    _ = c * 2 ^ (4 * k + 1) := by
        rw [Nat.mul_assoc, ← pow_add, show k + 1 + 3 * k = 4 * k + 1 by omega]
    _ < 2 ^ c * 2 ^ (4 * k + 1) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (c + 4 * k + 1) := by rw [← pow_add, Nat.add_assoc]

/-- The code of the formula has length `O((n + 1) ^ e)` up to a polylogarithm. -/
private theorem exists_length_le {e : ℕ} (he : 0 < e) (c K₀ : ℕ) (len : List Bool → ℕ)
    (h : ∀ x, len x ≤
      (24 * (c + 4 * (max ((x.length + 1) ^ e).size (x.length + 2).size + K₀) + 1) + 55) *
        (c * ((x.length + 1) ^ e + x.length + 2) *
          Nat.log 2 ((x.length + 1) ^ e + x.length + 2) ^ 3)) :
    ∃ N, ∀ x, len x + 1 ≤ N * ((x.length + 1) ^ e * (x.length.size + 1) ^ 4) := by
  refine ⟨3 * c * (24 * c + 96 * (e + K₀ + 2) + 79) * (e + 2) ^ 3 + 1, fun x => ?_⟩
  set n := x.length with hn
  have hσ : 1 ≤ n.size + 1 := Nat.succ_pos _
  have hexp : (e + 2) * (n.size + 1) = e * n.size + (e + 2 * n.size + 2) := by ring
  have hW : n + 1 ≤ (n + 1) ^ e := Nat.le_self_pow he.ne' _
  have hW2 : (n + 1) ^ e ≤ 2 ^ (e * n.size) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self n) e
  have hsize₁ : ((n + 1) ^ e).size ≤ (e + 2) * (n.size + 1) :=
    Nat.size_le.2 (hW2.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))
  have hsize₂ : (n + 2).size ≤ (e + 2) * (n.size + 1) := by
    refine Nat.size_le.2 ?_
    have h1 := Nat.lt_size_self n
    have h2 : 2 ^ (n.size + 2) ≤ 2 ^ ((e + 2) * (n.size + 1)) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [pow_add] at h2
    omega
  have hfac : 24 * (c + 4 * (max ((n + 1) ^ e).size (n + 2).size + K₀) + 1) + 55 ≤
      (24 * c + 96 * (e + K₀ + 2) + 79) * (n.size + 1) := by
    have h1 : max ((n + 1) ^ e).size (n + 2).size + K₀ ≤ (e + K₀ + 2) * (n.size + 1) := by
      have h2 : (e + K₀ + 2) * (n.size + 1) = (e + 2) * (n.size + 1) + K₀ * (n.size + 1) := by ring
      have : K₀ ≤ K₀ * (n.size + 1) := Nat.le_mul_of_pos_right _ hσ
      have := max_le hsize₁ hsize₂
      omega
    have h2 : (24 * c + 96 * (e + K₀ + 2) + 79) * (n.size + 1) =
        24 * (c * (n.size + 1)) + 96 * ((e + K₀ + 2) * (n.size + 1)) + 79 * (n.size + 1) := by ring
    have : c ≤ c * (n.size + 1) := Nat.le_mul_of_pos_right _ hσ
    omega
  have hT : (n + 1) ^ e + n + 2 ≤ 3 * (n + 1) ^ e := by omega
  have hlog : Nat.log 2 ((n + 1) ^ e + n + 2) ≤ (e + 2) * (n.size + 1) := by
    refine (Nat.log_lt_of_lt_pow (by omega) ?_).le
    have h2 : 2 ^ (e * n.size + 2) ≤ 2 ^ ((e + 2) * (n.size + 1)) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [pow_add] at h2
    have := Nat.one_le_two_pow (n := e * n.size)
    omega
  have hmain := (h x).trans (Nat.mul_le_mul hfac (Nat.mul_le_mul (Nat.mul_le_mul_left c hT)
    (Nat.pow_le_pow_left hlog 3)))
  rw [Nat.add_one_mul]
  refine Nat.add_le_add (hmain.trans_eq (by ring))
    (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hσ))

/-- A number at most `N (n + 1) ^ e` up to a polylogarithm has `O(log n)` bits. -/
private theorem size_le_of_le_polylog {N e n j : ℕ}
    (h : j ≤ N * ((n + 1) ^ e * (n.size + 1) ^ 4) + 1) :
    j.size ≤ (N.size + e + 6) * (n.size + 1) := by
  have h1 : (n + 1) ^ e ≤ 2 ^ (e * n.size) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self n) e
  have h2 : (n.size + 1) ^ 4 ≤ 2 ^ (4 * (n.size + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
  have h3 : N * ((n + 1) ^ e * (n.size + 1) ^ 4) ≤
      2 ^ (N.size + (e * n.size + 4 * (n.size + 1))) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self N).le (Nat.mul_le_mul h1 h2)
  refine Nat.size_le.2 ((h.trans (Nat.add_le_add_right h3 1)).trans_lt ?_)
  have h4 : 2 ^ (N.size + (e * n.size + 4 * (n.size + 1)) + 1) ≤
      2 ^ ((N.size + e + 6) * (n.size + 1)) := by
    refine Nat.pow_le_pow_right Nat.two_pos ?_
    have : (N.size + e + 6) * (n.size + 1) =
        N.size + N.size * n.size + e + e * n.size + 6 * (n.size + 1) := by ring
    omega
  refine lt_of_lt_of_le ?_ h4
  have := Nat.one_lt_two_pow (n := N.size + (e * n.size + 4 * (n.size + 1))) (by omega)
  rw [pow_succ]
  omega

/-! ### Clauses with codes of equal length -/

/-- With variables below `2 ^ B` moved up by `2 ^ B`, a clause of three literals has a framed code
of `24 B + 55` bits. -/
private theorem length_delimit_encClause_relabel {B : ℕ} {d : Clause ℕ} (hd : d.length = 3)
    (hv : ∀ l ∈ d, l.1 < 2 ^ B) :
    (delimit (encClause encNat (d.relabel (2 ^ B + ·)))).length = 24 * B + 55 := by
  have hlit : ∀ l ∈ d,
      2 * (encProd encNat encBool (Prod.map (2 ^ B + ·) id l)).length + 1 = 4 * B + 9 := by
    intro l hl
    have hsize : (2 ^ B + l.1).size = B + 1 := by
      have := hv l hl
      exact le_antisymm (Nat.size_le.2 (by rw [pow_succ]; omega))
        (Nat.lt_size.2 (Nat.le_add_right _ _))
    rw [length_encProd]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, encNat_apply, Nat.size_eq_bits_len, hsize,
      encBool_apply, List.length_singleton]
    omega
  have hsum : (encClause encNat (d.relabel (2 ^ B + ·))).length = 12 * B + 27 := by
    change (encList (encProd encNat encBool) (d.map (Prod.map (2 ^ B + ·) id))).length = _
    rw [length_encList, List.map_map, Function.comp_def,
      List.map_congr_left (g := fun _ => 4 * B + 9) hlit, List.map_const', List.sum_replicate, hd,
      smul_eq_mul]
    omega
  rw [length_delimit, hsum]
  omega

/-- The length of a list of codes of equal framed length. -/
private theorem length_encList_of_length {α : Type} {enc : α ↪ List Bool} {w : ℕ} {l : List α}
    (h : ∀ a ∈ l, (delimit (enc a)).length = w) : (encList enc l).length = w * l.length := by
  rcases l with _ | ⟨a, l⟩
  · simp
  · have hw : ∀ b ∈ a :: l, (enc b).length = (w - 1) / 2 := fun b hb => by
      have := h b hb
      rw [length_delimit] at this
      omega
    have := h a List.mem_cons_self
    rw [length_delimit] at this
    rw [length_encList_of_forall enc _ hw, Nat.mul_comm]
    congr 1
    omega

/-- The bit at position `p` of a list of codes of equal framed length `w` is bit `p % w` of code
`p / w`. -/
private theorem getElem?_encList_of_length {α : Type} {enc : α ↪ List Bool} {w : ℕ} {l : List α}
    (h : ∀ a ∈ l, (delimit (enc a)).length = w) (hw : 0 < w) (p : ℕ) :
    (encList enc l)[p]? = l[p / w]?.bind fun a => (delimit (enc a))[p % w]? := by
  by_cases hp : p / w < l.length
  · rw [List.getElem?_eq_getElem hp, Option.bind_some]
    conv_lhs => rw [← Nat.div_add_mod' p w]
    exact List.getElem?_flatMap_mul_add l (delimit ∘ enc) w h hp (Nat.mod_lt _ hw)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.bind_none]
    refine List.getElem?_eq_none ?_
    rw [length_encList_of_length h]
    exact (Nat.mul_le_mul_left w (Nat.le_of_not_lt hp)).trans (Nat.mul_div_le p w)

/-! ### The formula as a virtual input -/

/-- The formula whose clause `i`, for `i < 2 ^ clauseBits κ`, is computed from `κ`, `i` and the
symbol of the instance `x` at `pos (κ, i)`, with `2 ^ B κ` added to every variable; `κ` depends on
the length of `x`. -/
private def virtualFormula (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ)
    (clause : (ℕ × ℕ) × Option Bool → Clause ℕ) (κ B : ℕ → ℕ) (x : List Bool) : CNF ℕ :=
  CNF.relabel (2 ^ B (κ x.length) + ·) <|
    (List.range (2 ^ clauseBits (κ x.length))).map
      fun i => clause ((κ x.length, i), x[pos (κ x.length, i)]?)

/-- Where bit `j` of the code lies, for an instance of length `n`: the number `κ`, the clause, the
position in its code, whether there is such a bit, and the position of the instance's symbol that
the clause reads. -/
private def locate (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ) (κ B : ℕ → ℕ) (v : ℕ × ℕ) :
    ((ℕ × ℕ) × (ℕ × Bool)) × ℕ :=
  let w := 24 * B (κ v.1) + 55
  let i := (v.2 - 1) / w
  (((κ v.1, i), ((v.2 - 1) % w, if v.2 < 1 then false else decide (i < 2 ^ clauseBits (κ v.1)))),
    pos (κ v.1, i))

/-- The symbol at a located position, from the instance's symbol that its clause reads. -/
private def symbolAt (clause : (ℕ × ℕ) × Option Bool → Clause ℕ) (B : ℕ → ℕ)
    (q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool) : Option ℕ :=
  if q.1.2.2 then
    ((delimit (encClause encNat
      ((clause (q.1.1, q.2)).relabel (2 ^ B q.1.1.1 + ·))))[q.1.2.1]?).map eBit
  else none

private theorem polyTime_locate {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hbits : ComputableInPolyTime clauseBits encUnary encUnary)
    (hpos : ComputableInPolyTime pos (encProd encUnary encNat) encNat)
    (hκ : ComputableInPolyTime κ encNat encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat) := by
  have hn : ComputableInPolyTime (fun v : ℕ × ℕ => v.1) (encProd encNat encNat) encNat := .fst _ _
  have hj : ComputableInPolyTime (fun v : ℕ × ℕ => v.2) (encProd encNat encNat) encNat := .snd _ _
  have hk : ComputableInPolyTime (fun v : ℕ × ℕ => κ v.1) (encProd encNat encNat) encUnary :=
    hκ.comp hn
  have hw : ComputableInPolyTime (fun v : ℕ × ℕ => 24 * B (κ v.1) + 55) (encProd encNat encNat)
      encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 24)
      (ComputableInPolyTime.unary_to_binary.comp (hB.comp hk))) (.const 55)
  have hp : ComputableInPolyTime (fun v : ℕ × ℕ => v.2 - 1) (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_sub' hj (.const 1)
  have hi := ComputableInPolyTime.binary_div' hp hw
  have hr := ComputableInPolyTime.binary_mod' hp hw
  have hcount : ComputableInPolyTime (fun v : ℕ × ℕ => 2 ^ clauseBits (κ v.1))
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hbits.comp hk)
  have hvalid := (ComputableInPolyTime.binary_lt' hj (.const 1)).ite (.const false)
    (ComputableInPolyTime.binary_lt' hi hcount)
  have hki := hk.prod hi
  exact ((hki.prod (hr.prod hvalid)).prod (hpos.comp hki)).of_enc_eq fun v => by
    simp only [locate, decide_eq_true_eq]
    rfl

private theorem polyTime_symbolAt {clause : (ℕ × ℕ) × Option Bool → Clause ℕ} {B : ℕ → ℕ}
    (hclause : ComputableInPolyTime clause (encProd (encProd encUnary encNat)
      (encSilentOption encBool)) (encClause encNat))
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (symbolAt clause B)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool))
        (encSilentOption encBool)) eSym := by
  let E := encProd (encProd (encProd encUnary encNat) (encProd encNat encBool))
    (encSilentOption encBool)
  have hdata : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool => q.1) E
      (encProd (encProd encUnary encNat) (encProd encNat encBool)) := .fst _ _
  have hki : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool => q.1.1) E
      (encProd encUnary encNat) := (ComputableInPolyTime.fst _ _).comp hdata
  have hrv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool => q.1.2) E
      (encProd encNat encBool) := (ComputableInPolyTime.snd _ _).comp hdata
  have ho : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool => q.2) E
      (encSilentOption encBool) := .snd _ _
  have hcl := hclause.comp (hki.prod ho)
  have hshift : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × Bool)) × Option Bool) × (ℕ × Bool) =>
        (2 ^ B p.1.1.1.1 + p.2.1, p.2.2))
      (encProd E (encProd encNat encBool)) (encProd encNat encBool) := by
    have hl : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × Bool)) × Option Bool) × (ℕ × Bool) => p.2)
        (encProd E (encProd encNat encBool)) (encProd encNat encBool) := .snd _ _
    have hk : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × Bool)) × Option Bool) × (ℕ × Bool) => p.1.1.1.1)
        (encProd E (encProd encNat encBool)) encUnary :=
      ((ComputableInPolyTime.fst _ _).comp hki).comp (.fst _ _)
    exact (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_two_pow.comp (hB.comp hk))
      ((ComputableInPolyTime.fst _ _).comp hl)).prod ((ComputableInPolyTime.snd _ _).comp hl)
  have hmoved := ComputableInPolyTime.mapWithInput
    (f := fun (q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool) (l : ℕ × Bool) =>
      (2 ^ B q.1.1.1 + l.1, l.2)) hcl hshift
  have hword : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × Option Bool =>
      encClause encNat ((clause (q.1.1, q.2)).relabel (2 ^ B q.1.1.1 + ·))) E encBits :=
    hmoved.of_enc_eq fun _ => rfl
  have hframed : ComputableInPolyTime (fun w : List Bool => delimit w) encBits encBits := by
    fun_prop
  have hsym := ComputableInPolyTime.listGetElem?_binary_with
    (ComputableInPolyTime.bitsToList.comp (hframed.comp hword))
    ((ComputableInPolyTime.fst _ _).comp hrv)
  have hmap : ComputableInPolyTime (Option.map eBit) (encSilentOption encBool) eSym :=
    ComputableInPolyTime.of_finite _
  exact (((ComputableInPolyTime.snd _ _).comp hrv).ite (hmap.comp hsym) (.const none)).of_enc_eq
    fun q => by
      simp only [symbolAt, Function.comp_apply]

/-- Reading the symbol of a word at a position in binary takes polynomial time. -/
private theorem polyTime_read : ComputableInPolyTime (fun y : List Bool × ℕ => y.1[y.2]?)
    (encProd encBits encNat) (encSilentOption encBool) :=
  ComputableInPolyTime.listGetElem?_binary_with
    (ComputableInPolyTime.bitsToList.comp (.fst _ _)) (.snd _ _)

/-- Bit `j` of the code of the formula is found by locating it, reading one symbol of the instance
and computing one clause. -/
private theorem symbolAt_locate {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ}
    {clause : (ℕ × ℕ) × Option Bool → Clause ℕ} {κ B : ℕ → ℕ} {x : List Bool}
    (hcode : ∀ d ∈ virtualFormula clauseBits pos clause κ B x,
      (delimit (encClause encNat d)).length = 24 * B (κ x.length) + 55) (j : ℕ) :
    symbolAt clause B ((locate clauseBits pos κ B (x.length, j)).1,
        x[(locate clauseBits pos κ B (x.length, j)).2]?) =
      inputSymbol ((encCNF (virtualFormula clauseBits pos clause κ B x)).map eBit) j := by
  simp only [inputSymbol, symbolAt, locate]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  have hj1 : ¬ j < 1 := by omega
  simp only [hj1, hj.ne', ↓reduceIte, decide_eq_true_eq, List.head?_drop, List.getElem?_map]
  change _ = ((encList (encClause encNat)
    (virtualFormula clauseBits pos clause κ B x))[j - 1]?).map eBit
  rw [getElem?_encList_of_length hcode (by omega)]
  set i := (j - 1) / (24 * B (κ x.length) + 55) with hi
  by_cases h : i < 2 ^ clauseBits (κ x.length)
  · have hget : (virtualFormula clauseBits pos clause κ B x)[i]? =
        some ((clause ((κ x.length, i), x[pos (κ x.length, i)]?)).relabel
          (2 ^ B (κ x.length) + ·)) := by
      simp [virtualFormula, CNF.relabel, h]
    rw [ite_eq_left h, hget, Option.bind_some]
  · have hget : (virtualFormula clauseBits pos clause κ B x)[i]? = none :=
      List.getElem?_eq_none (by simpa [virtualFormula, CNF.relabel] using Nat.le_of_not_lt h)
    rw [ite_eq_right h, hget, Option.bind_none, Option.map_none]

/-- What the costs of computing a symbol of the formula add up: the lengths of the instance and the
position, and powers of the lengths of what is located, of the query to the instance, and of the
data from which the symbol is computed. -/
private def symbolCost (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ) (κ B : ℕ → ℕ) (dL d₀ dS : ℕ)
    (y : List Bool × ℕ) : ℕ :=
  let v := (y.1.length, y.2)
  let l := locate clauseBits pos κ B v
  (encProd encBits encNat y).length + ((encProd encNat encNat v).length + 1) ^ dL +
    ((encProd encBits encNat (y.1, l.2)).length + 1) ^ d₀ +
    ((encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) (encSilentOption encBool)
      (l.1, y.1[l.2]?)).length + 1) ^ dS

/-- A symbol of the formula is computed from the instance by locating it, reading one symbol of the
instance and computing one clause. -/
private theorem symbol_inO {d₀ e₀ dL eL dS eS : ℕ}
    (hread : ComputableInDegree (fun y : List Bool × ℕ => y.1[y.2]?) (encProd encBits encNat)
      (encSilentOption encBool) d₀ e₀)
    {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {clause : (ℕ × ℕ) × Option Bool → Clause ℕ}
    {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat) dL eL)
    (hS : ComputableInDegree (symbolAt clause B)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool))
        (encSilentOption encBool)) eSym dS eS) :
    ComputableInO (fun y => symbolAt clause B ((locate clauseBits pos κ B (y.1.length, y.2)).1,
        y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (encProd encBits encNat) eSym
      (symbolCost clauseBits pos κ B dL d₀ dS) (symbolCost clauseBits pos κ B dL d₀ dS) := by
  let EV := encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat
  have hlen : ComputableInO (fun y : List Bool × ℕ => (y.1.length, y.2)) (encProd encBits encNat)
      (encProd encNat encNat) (fun y => (encProd encBits encNat y).length)
      fun y => (encProd encBits encNat y).length := by
    have h1 := ComputableInO.lengthNat.comp_linear (ComputableInO.fst encBits encNat)
    refine (h1.prod (ComputableInO.snd encBits encNat)).mono 2 (fun y => ?_) fun y => ?_
    all_goals omega
  have hself : ComputableInO (fun y : List Bool × ℕ => y) (encProd encBits encNat)
      (encProd encBits encNat) (fun y => (encProd encBits encNat y).length)
      fun y => (encProd encBits encNat y).length := ComputableInO.of_eq fun _ => rfl
  have hpair := hself.prod (hL.inO.comp hlen)
  have hquery : ComputableInO (fun z : (List Bool × ℕ) × ((ℕ × ℕ) × (ℕ × Bool)) × ℕ =>
      (z.1.1, z.2.2)) (encProd (encProd encBits encNat) EV) (encProd encBits encNat)
      (fun z => (encProd (encProd encBits encNat) EV z).length)
      fun z => (encProd (encProd encBits encNat) EV z).length := by
    have h1 := (ComputableInO.fst encBits encNat).comp_linear
      (ComputableInO.fst (encProd encBits encNat) EV)
    have h2 := (ComputableInO.snd (encProd (encProd encUnary encNat) (encProd encNat encBool))
      encNat).comp_linear (ComputableInO.snd (encProd encBits encNat) EV)
    refine (h1.prod h2).mono 2 (fun z => ?_) fun z => ?_
    all_goals omega
  have hsymbol := hread.inO.comp (hquery.comp_linear hpair)
  have hdata := (ComputableInO.fst (encProd (encProd encUnary encNat) (encProd encNat encBool))
    encNat).comp_linear ((ComputableInO.snd (encProd encBits encNat) EV).comp_linear hpair)
  have hall := hS.inO.comp (hdata.prod hsymbol)
  refine (hall.of_enc_eq (g := fun y => symbolAt clause B
    ((locate clauseBits pos κ B (y.1.length, y.2)).1,
      y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (fun _ => rfl)).mono 4
        (fun y => ?_) fun y => ?_
  all_goals
    simp only [Function.comp_apply, symbolCost]
    omega

/-- For a position of `O(log n)` bits, what is located has polylogarithmically many bits. -/
private theorem exists_length_locate_le {dL eL : ℕ} (Cj : ℕ) {clauseBits : ℕ → ℕ}
    {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat) dL eL) :
    ∃ A, ∀ n j : ℕ, j.size ≤ Cj * (n.size + 1) →
      ((encProd encNat encNat (n, j)).length + 1) ^ dL ≤ (Cj + 4) ^ dL * (n.size + 1) ^ dL ∧
        (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat
          (locate clauseBits pos κ B (n, j))).length ≤ A * (n.size + 1) ^ dL := by
  obtain ⟨cL, hcL⟩ := hL.inO.length_le
  refine ⟨cL * ((Cj + 4) ^ dL + 1), fun n j hj => ?_⟩
  have hv : (encProd encNat encNat (n, j)).length + 1 ≤ (Cj + 4) * (n.size + 1) := by
    rw [length_encProd]
    simp only [encNat_apply, Nat.size_eq_bits_len]
    have : (Cj + 4) * (n.size + 1) = Cj * (n.size + 1) + 4 * (n.size + 1) := by ring
    omega
  have hvpow := (Nat.pow_le_pow_left hv dL).trans_eq (mul_pow _ _ _)
  refine ⟨hvpow, (hcL (n, j)).trans ?_⟩
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [Nat.add_one_mul]
  exact Nat.add_le_add hvpow (Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- **A symbol of the formula is cheap**: for positions of `O(log n)` bits its cost is
`O(n ^ (d₀ + 1))`, where `d₀` is the degree of reading one symbol of a word. The parts that depend
on the problem cost only a polylogarithm. -/
private theorem exists_symbolCost_le {dL eL : ℕ} (d₀ dS Cj : ℕ) {clauseBits : ℕ → ℕ}
    {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool)) encNat) dL eL) :
    ∃ G, ∀ (x : List Bool) (j : ℕ), j.size ≤ Cj * (x.length.size + 1) →
      symbolCost clauseBits pos κ B dL d₀ dS (x, j) ≤ G * (x.length + 1) ^ (d₀ + 1) := by
  obtain ⟨A, hA⟩ := exists_length_locate_le Cj hL
  obtain ⟨P, hP⟩ := exists_size_pow_le dL
  obtain ⟨Q, hQ⟩ := exists_size_pow_le (dL * dS)
  let G₁ := Cj + 4
  let G₂ := (Cj + 4) ^ dL * P
  let G₃ := (A * P + 4) ^ d₀
  let G₄ := (3 * A + 4) ^ dS * Q
  refine ⟨G₁ + G₂ + G₃ + G₄, fun x j hjσ => ?_⟩
  set n := x.length with hn
  set σ := n.size + 1 with hσ
  have hσn : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hσ1 : 1 ≤ σ := Nat.succ_pos _
  have hCσ : Cj * σ ≤ Cj * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hvpow, hloc⟩ := hA n j hjσ
  rw [← hσ] at hvpow hloc
  have hσpow : σ ^ dL ≤ P * (n + 1) := hP n
  have hy : (encProd encBits encNat (x, j)).length ≤ G₁ * (n + 1) := by
    rw [length_encProd]
    simp only [encBits_apply, encNat_apply, Nat.size_eq_bits_len, ← hn, G₁]
    have : (Cj + 4) * (n + 1) = Cj * (n + 1) + 4 * (n + 1) := by ring
    omega
  rw [length_encProd _ encNat] at hloc
  simp only [encNat_apply, Nat.size_eq_bits_len] at hloc
  have hq : ((encProd encBits encNat (x, (locate clauseBits pos κ B (n, j)).2)).length + 1) ^ d₀ ≤
      G₃ * (n + 1) ^ d₀ := by
    refine (Nat.pow_le_pow_left (m := (A * P + 4) * (n + 1)) ?_ d₀).trans_eq (mul_pow _ _ _)
    rw [length_encProd]
    simp only [encBits_apply, encNat_apply, Nat.size_eq_bits_len, ← hn]
    have h1 : A * σ ^ dL ≤ A * P * (n + 1) :=
      (Nat.mul_le_mul_left A hσpow).trans_eq (Nat.mul_assoc _ _ _).symm
    have : (A * P + 4) * (n + 1) = A * P * (n + 1) + 4 * (n + 1) := by ring
    omega
  have ho : (encSilentOption encBool x[(locate clauseBits pos κ B (n, j)).2]?).length ≤ 2 := by
    cases x[(locate clauseBits pos κ B (n, j)).2]? <;> simp [encSilentOption]
  have hd : ((encProd (encProd (encProd encUnary encNat) (encProd encNat encBool))
      (encSilentOption encBool) ((locate clauseBits pos κ B (n, j)).1,
        x[(locate clauseBits pos κ B (n, j)).2]?)).length + 1) ^ dS ≤ G₄ * (n + 1) := by
    have h1 : 1 ≤ σ ^ dL := Nat.one_le_pow _ _ hσ1
    have h2 : (encProd (encProd (encProd encUnary encNat) (encProd encNat encBool))
        (encSilentOption encBool) ((locate clauseBits pos κ B (n, j)).1,
          x[(locate clauseBits pos κ B (n, j)).2]?)).length + 1 ≤ (3 * A + 4) * σ ^ dL := by
      rw [length_encProd]
      dsimp only
      have : (3 * A + 4) * σ ^ dL = 3 * (A * σ ^ dL) + 4 * σ ^ dL := by ring
      omega
    refine (Nat.pow_le_pow_left h2 dS).trans ?_
    rw [mul_pow, ← pow_mul]
    exact (Nat.mul_le_mul_left _ (hQ n)).trans_eq (Nat.mul_assoc _ _ _).symm
  have hW : n + 1 ≤ (n + 1) ^ (d₀ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hW' : (n + 1) ^ d₀ ≤ (n + 1) ^ (d₀ + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have b1 := hy.trans (Nat.mul_le_mul_left G₁ hW)
  have b2 : ((encProd encNat encNat (n, j)).length + 1) ^ dL ≤ G₂ * (n + 1) ^ (d₀ + 1) :=
    (hvpow.trans ((Nat.mul_le_mul_left _ hσpow).trans_eq (Nat.mul_assoc _ _ _).symm)).trans
      (Nat.mul_le_mul_left _ hW)
  have b3 := hq.trans (Nat.mul_le_mul_left G₃ hW')
  have b4 := hd.trans (Nat.mul_le_mul_left G₄ hW)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4

/-- A symbol of the formula is computed from the instance within time and space
`O(n ^ (d₀ + 1))` for every position of the formula's code, if those have `O(log n)` bits. -/
private theorem exists_symbol_inO {d₀ e₀ : ℕ}
    (hread : ComputableInDegree (fun y : List Bool × ℕ => y.1[y.2]?) (encProd encBits encNat)
      (encSilentOption encBool) d₀ e₀)
    {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {clause : (ℕ × ℕ) × Option Bool → Clause ℕ}
    {κ B : ℕ → ℕ} (hbits : ComputableInPolyTime clauseBits encUnary encUnary)
    (hpos : ComputableInPolyTime pos (encProd encUnary encNat) encNat)
    (hclause : ComputableInPolyTime clause (encProd (encProd encUnary encNat)
      (encSilentOption encBool)) (encClause encNat))
    (hκ : ComputableInPolyTime κ encNat encUnary) (hB : ComputableInPolyTime B encUnary encUnary)
    {Cj : ℕ} (hj : ∀ (x : List Bool) (j : ℕ),
      j ≤ (encCNF (virtualFormula clauseBits pos clause κ B x)).length + 1 →
        j.size ≤ Cj * (x.length.size + 1)) :
    ∃ (TL SL : List Bool × ℕ → ℕ) (G : ℕ),
      ComputableInO (fun y => symbolAt clause B ((locate clauseBits pos κ B (y.1.length, y.2)).1,
          y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (encProd encBits encNat) eSym
        TL SL ∧
      ∀ (x : List Bool) (j : ℕ),
        j ≤ (encCNF (virtualFormula clauseBits pos clause κ B x)).length + 1 →
          TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ (d₀ + 1) := by
  obtain ⟨dL, eL, hL⟩ := (polyTime_locate hbits hpos hκ hB).exists_degree
  obtain ⟨dS, eS, hS⟩ := (polyTime_symbolAt hclause hB).exists_degree
  obtain ⟨G, hG⟩ := exists_symbolCost_le d₀ dS Cj hL
  refine ⟨_, _, 2 * G, symbol_inO hread hL hS, fun x j hjx => ?_⟩
  have := hG x j (hj x j hjx)
  rw [Nat.mul_assoc]
  omega

/-! ### The two uses of the reduction -/

/-- Deciding membership in `L` for the formulas of a reduction to `3SAT` decides the reduced set,
when `L` agrees with satisfiability on formulas of width three. -/
private theorem indicator_eq_indicator_comp {α : Type} {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {H : Set α}
    {f : α → CNF ℕ} (hsat : ∀ a, a ∈ H ↔ f a ∈ ThreeSAT) (hthree : ∀ a, ∀ d ∈ f a, d.length = 3) :
    indicator H = indicator L ∘ f := by
  funext a
  have hmem : a ∈ H ↔ f a ∈ L := by
    have hw : ∀ d ∈ f a, d.length ≤ 3 := fun d hd => (hthree a d hd).le
    rw [hsat a, hL _ hw]
    exact ⟨And.right, fun hs => ⟨hw, hs⟩⟩
  rw [Bool.eq_iff_iff, Function.comp_apply, ← indicator_eq_iff.mp rfl a,
    ← indicator_eq_iff.mp rfl (f a), hmem]

/-- The size of the code of a bit string, times a polylogarithm of it, is at most twice the
length of the bit string, times a polylogarithm of the length. -/
private theorem encBits_mul_log_pow_le (d : ℕ) (a : List Bool) :
    ((encBits a).length + 2) * Nat.log 2 ((encBits a).length + 2) ^ d ≤
      2 * ((a.length + 1) ^ 1 * (a.length.size + 1) ^ d) := by
  have hlog : Nat.log 2 (a.length + 2) ≤ a.length.size + 1 := by
    have h1 : Nat.log 2 (a.length + 2) < (a.length + 2).size :=
      Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
    have h2 : (a.length + 2).size ≤ a.length.size + 2 := by
      refine Nat.size_le.2 ?_
      have := Nat.lt_size_self a.length
      have := Nat.one_le_two_pow (n := a.length.size)
      rw [pow_add]
      omega
    omega
  change (a.length + 2) * Nat.log 2 (a.length + 2) ^ d ≤ _
  rw [pow_one, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlog d)

/-- **A fast machine for satisfiability gives one for nondeterministic linear time.** `L` is any set
of formulas that agrees with satisfiability on formulas of width three. -/
private theorem NTIME_linear_subset_DTIME_of_mem {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t : ℕ → ℕ}
    {p q C : ℕ} (hq : 0 < q) (hqp : q ≤ p) (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ p)
    (h : L ∈ DTIME encCNF t) {K : ℕ} (hK : 0 < K) :
    NTIME encBits id ⊆ DTIME encBits fun n => Nat.nthRoot (q * K) ((n + 1) ^ (p * K + 1)) := by
  intro H hH
  obtain ⟨c, d, f, hf, hfa⟩ := exists_cnf_quasilinear_of_mem_NTIME_id hH
  rw [← TISP_self_eq_DTIME] at h ⊢
  have hcomp := (mem_TISP_iff_computableInO.mp h).comp hf
  have hind : indicator H = indicator L ∘ f :=
    indicator_eq_indicator_comp hL (fun a => (hfa a).1) fun a => (hfa a).2.2.2
  obtain ⟨c₀, hc₀⟩ := hf.length_le
  let Λ : ℕ → ℕ := fun n => (n + 1) ^ 1 * (n.size + 1) ^ d
  have hU (a : List Bool) : ((encBits a).length + 2) * Nat.log 2 ((encBits a).length + 2) ^ d ≤
      2 * Λ a.length := encBits_mul_log_pow_le d a
  have hΛ (n : ℕ) : 1 ≤ Λ n :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hQ : q * K ≠ 0 := (Nat.mul_pos hq hK).ne'
  -- the time of the reduction
  obtain ⟨C₁, hC₁⟩ := exists_polylog_pow_le 1 d (q * K)
  -- the time of the machine on the formula
  obtain ⟨C₂, hC₂⟩ := exists_polylog_pow_le 1 d (p * K)
  let N := 3 * c₀ + 3
  have hroot (n v D : ℕ) (hv : v ^ (q * K) ≤ D * (n + 1) ^ (p * K + 1)) :
      v ≤ (D + 1) * (Nat.nthRoot (q * K) ((n + 1) ^ (p * K + 1)) + 1) :=
    le_mul_of_pow_le hQ
      (hv.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_nthRoot_add_one hQ _).le))
  have h1 (a : List Bool) : ((encBits a).length + 2) * Nat.log 2 ((encBits a).length + 2) ^ d ≤
      (2 ^ (q * K) * C₁ + 1) *
        (Nat.nthRoot (q * K) ((a.length + 1) ^ (p * K + 1)) + 1) := by
    refine hroot _ _ _ ((Nat.pow_le_pow_left (hU a) _).trans ?_)
    rw [mul_pow, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ((hC₁ a.length).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)))
    rw [Nat.one_mul]
    exact Nat.succ_le_succ (Nat.mul_le_mul_right K hqp)
  have h2 (a : List Bool) : t (encCNF (f a)).length ≤
      (C ^ K * N ^ (p * K) * C₂ + 1) *
        (Nat.nthRoot (q * K) ((a.length + 1) ^ (p * K + 1)) + 1) := by
    have hM : (encCNF (f a)).length + 1 ≤ N * Λ a.length := by
      have h3 := (hc₀ a).trans (Nat.mul_le_mul_left c₀ (Nat.succ_le_succ (hU a)))
      have h4 : c₀ * (2 * Λ a.length).succ ≤ 3 * c₀ * Λ a.length := by
        rw [Nat.mul_comm 3, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by have := hΛ a.length; omega)
      have h5 : N * Λ a.length = 3 * c₀ * Λ a.length + 3 * Λ a.length := Nat.add_mul _ _ _
      have := hΛ a.length
      omega
    refine hroot _ _ _ ?_
    calc t (encCNF (f a)).length ^ (q * K) = (t (encCNF (f a)).length ^ q) ^ K := pow_mul _ _ _
      _ ≤ (C * ((encCNF (f a)).length + 1) ^ p) ^ K := Nat.pow_le_pow_left (ht _) K
      _ = C ^ K * ((encCNF (f a)).length + 1) ^ (p * K) := by rw [mul_pow, ← pow_mul]
      _ ≤ C ^ K * (N * Λ a.length) ^ (p * K) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = C ^ K * N ^ (p * K) * Λ a.length ^ (p * K) := by rw [mul_pow N, Nat.mul_assoc]
      _ ≤ C ^ K * N ^ (p * K) * (C₂ * (a.length + 1) ^ (1 * (p * K) + 1)) :=
        Nat.mul_le_mul_left _ (hC₂ a.length)
      _ = C ^ K * N ^ (p * K) * C₂ * (a.length + 1) ^ (p * K + 1) := by
        rw [Nat.one_mul, ← Nat.mul_assoc]
  rw [mem_TISP_iff_computableInO, hind]
  refine hcomp.mono ((2 ^ (q * K) * C₁ + 1) + (C ^ K * N ^ (p * K) * C₂ + 1)) (fun a => ?_)
    fun a => ?_
  all_goals
    refine (Nat.add_le_add (h1 a) (h2 a)).trans_eq ?_
    rw [← Nat.add_mul]
    rfl

/-- The width `κ` of the numbering of the clauses of the virtual formula and the exponent `B` of its
relabelling are computable in polynomial time. -/
private theorem polyTime_kappa_B (e c K₀ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => max ((n + 1) ^ e).size (n + 2).size + K₀) encNat encUnary ∧
      ComputableInPolyTime (fun k : ℕ => c + 4 * k + 1) encUnary encUnary := by
  refine ⟨?_, ?_⟩
  · have h1 : ComputableInPolyTime (fun n : ℕ => ((n + 1) ^ e).size) encNat encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.binary_pow' (by fun_prop) (.const e))
    have h2 : ComputableInPolyTime (fun n : ℕ => (n + 2).size) encNat encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_add' .id' (.const 2))
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_max' h1 h2) (.const K₀)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' (.const c)
      (ComputableInPolyTime.unary_mul' (.const 4) .id')) (.const 1)

/-- A bound on a value gives a bound on its successor times a constant. -/
private theorem mul_succ_le_of_le {c' K u n v : ℕ} (h : v ≤ K * (n + 1) ^ u) :
    c' * (v + 1) ≤ c' * (K + 1) * (n + 1) ^ u := by
  rw [Nat.mul_assoc c', Nat.add_one_mul K]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add h (Nat.one_le_pow _ _ (Nat.succ_pos _)))

/-- The numbering of the clauses of the virtual formula has width `κ`, enough for the length of the
instance and for the largest variable of the formula. -/
private theorem pow_add_lt_two_pow (n e K₀ : ℕ) :
    (n + 1) ^ e + n + 2 < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀ + 1) := by
  have h1 : (n + 1) ^ e < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀) :=
    (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((Nat.le_max_left _ _).trans (Nat.le_add_right _ _)))
  have h2 : n + 2 < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀) :=
    (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((Nat.le_max_right _ _).trans (Nat.le_add_right _ _)))
  rw [pow_succ]
  omega

/-- The clauses of the virtual formula have three literals, and codes of equal length, once the
variables are moved up by a power of two that exceeds them. -/
private theorem relabelled_formula_facts {Ψ : CNF ℕ} {c κ T : ℕ} (hT : T < 2 ^ (κ + 1))
    (hthree : ∀ d ∈ Ψ, d.length = 3) (hvar : ∀ d ∈ Ψ, ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3) :
    (∀ d ∈ CNF.relabel (2 ^ (c + 4 * κ + 1) + ·) Ψ, d.length = 3) ∧
      ∀ d ∈ CNF.relabel (2 ^ (c + 4 * κ + 1) + ·) Ψ,
        (delimit (encClause encNat d)).length = 24 * (c + 4 * κ + 1) + 55 := by
  have hbound := mul_log_pow_lt_two_pow c hT
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact (List.length_map _).trans (hthree d' hd')
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact length_delimit_encClause_relabel (hthree d' hd') fun l hl =>
      (hvar d' hd' l hl).trans hbound

/-- **The speedup for padded nondeterministic time from a fast machine for satisfiability.** `L` is
any set of formulas that agrees with satisfiability on formulas of width three. -/
private theorem exists_speedup_of_mem {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t s : ℕ → ℕ}
    {p q r Ct Cs : ℕ} (hq : 0 < q) (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p)
    (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) (h : L ∈ TISP encCNF t s) {K : ℕ} (hK : 0 < K) :
    ∃ D, ∀ m, 0 < m → NTIME encBits (fun n => (n + 1) ^ (2 * (q * K) * m)) ⊆
      SigmaTwoTIME encBits
        fun n => (n + 1) ^ (m * (p * K + 1) + 2 * m * (r * K + 1) + D) := by
  obtain ⟨d₀, e₀, hread⟩ := polyTime_read.exists_degree
  refine ⟨d₀ + 1, fun m hm A hA => ?_⟩
  set e := 2 * (q * K) * m with he
  have he0 : 0 < e := Nat.mul_pos (Nat.mul_pos Nat.two_pos (Nat.mul_pos hq hK)) hm
  obtain ⟨K₀, c, clauseBits, pos, clause, hbits, hpos, hclause, hφ⟩ :=
    exists_local_cnf_of_mem_NTIME hA
  let κ : ℕ → ℕ := fun n => max ((n + 1) ^ e).size (n + 2).size + K₀
  let B : ℕ → ℕ := fun k => c + 4 * k + 1
  let Φ := virtualFormula clauseBits pos clause κ B
  have hκ : ComputableInPolyTime κ encNat encUnary := (polyTime_kappa_B e c K₀).1
  have hB : ComputableInPolyTime B encUnary encUnary := (polyTime_kappa_B e c K₀).2
  -- the formula of an instance
  have hform (x : List Bool) : (x ∈ A ↔ (Φ x).Satisfiable) ∧ (∀ d ∈ Φ x, d.length = 3) ∧
      (∀ d ∈ Φ x, (delimit (encClause encNat d)).length = 24 * B (κ x.length) + 55) ∧
        (Φ x).length = 2 ^ clauseBits (κ x.length) ∧
          2 ^ clauseBits (κ x.length) ≤
            c * ((x.length + 1) ^ e + x.length + 2) *
              Nat.log 2 ((x.length + 1) ^ e + x.length + 2) ^ 3 := by
    obtain ⟨hsat, hthree, hcount, hvar⟩ := hφ x
    obtain ⟨h3, hcode⟩ := relabelled_formula_facts (c := c) (pow_add_lt_two_pow x.length e K₀)
      hthree hvar
    exact ⟨hsat.trans (CNF.satisfiable_relabel (add_right_injective _) _).symm, h3, hcode,
      by simp [Φ, virtualFormula, CNF.relabel], by simpa using hcount⟩
  have hlength (x : List Bool) :
      (encCNF (Φ x)).length = (24 * B (κ x.length) + 55) * 2 ^ clauseBits (κ x.length) := by
    rw [← (hform x).2.2.2.1]
    exact length_encList_of_length (hform x).2.2.1
  obtain ⟨N, hN⟩ := exists_length_le he0 c K₀ (fun x => (encCNF (Φ x)).length)
    fun x => (hlength x).le.trans (Nat.mul_le_mul_left _ (hform x).2.2.2.2)
  -- positions have `O(log n)` bits
  have hj (x : List Bool) (j : ℕ) (hjx : j ≤ (encCNF (Φ x)).length + 1) :
      j.size ≤ (N.size + e + 6) * (x.length.size + 1) :=
    size_le_of_le_polylog (hjx.trans (Nat.add_le_add_right
      (Nat.le_succ _ |>.trans (hN x)) 1))
  obtain ⟨TL, SL, G, hlook, hcost⟩ :=
    exists_symbol_inO hread hbits hpos hclause hκ hB hj
  -- the machine for `L`
  obtain ⟨c', ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp h
  have hAeq : A = {x | indicator L (Φ x) = true} := by
    ext x
    have hmem : x ∈ A ↔ Φ x ∈ L := by
      rw [(hform x).1, hL _ fun d hd => ((hform x).2.1 d hd).le]
    exact hmem.trans (indicator_eq_iff.mp rfl (Φ x))
  obtain ⟨Kt, hKt⟩ := exists_le_pow_of_polylog ht hq hK he0
    (u := 2 * (m * (p * K + 1))) (by rw [he]; ring) N 4
  obtain ⟨Ks, hKs⟩ := exists_le_pow_of_polylog hs hq hK he0
    (u := 2 * m * (r * K + 1)) (by rw [he]; ring) N 4
  have hT (x : List Bool) : c' * (t (encCNF (Φ x)).length + 1) ≤
      c' * (Kt + 1) * (x.length + 1) ^ (2 * (m * (p * K + 1))) :=
    mul_succ_le_of_le (hKt _ _ (hN x))
  have hS (x : List Bool) : c' * (s (encCNF (Φ x)).length + 1) ≤
      c' * (Ks + 1) * (x.length + 1) ^ (2 * m * (r * K + 1)) :=
    mul_succ_le_of_le (hKs _ _ (hN x))
  -- the formula's length is polynomial in the instance's
  obtain ⟨C₄, hC₄⟩ := exists_polylog_pow_le e 4 1
  have hpoly (x : List Bool) : (encCNF (Φ x)).length ≤ N * C₄ * (x.length + 1) ^ (e + 1) := by
    have h1 := hC₄ x.length
    rw [pow_one, Nat.mul_one] at h1
    rw [Nat.mul_assoc]
    exact (Nat.le_succ _).trans ((hN x).trans (Nat.mul_le_mul_left _ h1))
  rw [hAeq]
  exact mem_SigmaTwoTIME_of_paddedRun (M := M) (ι := fun x => encCNF (Φ x))
    (fun x => by simpa only [encBool_apply] using hM (Φ x)) hlook
    (fun x j _ => symbolAt_locate (hform x).2.2.1 j) (Nat.succ_pos d₀) hcost hpoly hT hS

/-- **The time–space lower bound for sets of formulas.** `L` is any set of formulas that
agrees with satisfiability on formulas of width three. -/
private theorem not_mem_TISP_of_threeCNF {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t s : ℕ → ℕ}
    {p q r Ct Cs : ℕ} (hq : 0 < q) (hqp : q ≤ p) (hgap : p ^ 2 + 2 * p * r < 2 * q ^ 2)
    (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) :
    L ∉ TISP encCNF t s := by
  intro h
  -- scale the exponents, so that one more in each numerator keeps the strict tradeoff
  set K := 4 * p + 2 * r + 4 with hK
  have hK0 : 0 < K := Nat.succ_pos _
  have hgap' : (p * K + 1) ^ 2 + 2 * (p * K + 1) * (r * K + 1) < 2 * (q * K) ^ 2 := by
    have h1 := Nat.mul_le_mul_right (K ^ 2)
      (show p ^ 2 + 2 * p * r + 1 ≤ 2 * q ^ 2 by omega)
    have h2 : K * (4 * p + 2 * r) + 3 < K ^ 2 := by
      have : K ^ 2 = K * (4 * p + 2 * r) + K * 4 := by rw [hK]; ring
      omega
    nlinarith
  have hqp' : q * K ≤ p * K + 1 := (Nat.mul_le_mul_right K hqp).trans (Nat.le_succ _)
  have hdet := NTIME_linear_subset_DTIME_of_mem hL hq hqp ht (TISP_subset_DTIME h) hK0
  obtain ⟨D, hspeed⟩ := exists_speedup_of_mem hL hq ht hs h hK0
  exact not_NTIME_linear_subset_DTIME_of_speedup (Nat.mul_pos hq hK0) hqp' hgap' (C := 1)
    (fun n => by
      rw [Nat.one_mul]
      exact (Nat.le_nthRoot_iff (Nat.mul_pos hq hK0).ne').1 le_rfl)
    hspeed hdet

/-! ### The lower bounds -/

/-- **Time–space lower bound for `3SAT`.** For positive `q ≤ p` with
`p ^ 2 + 2 * p * r < 2 * q ^ 2`, `ThreeSAT` is not decided by a deterministic multitape machine in
time `O(n ^ (p / q))` and work space `O(n ^ (r / q))`, where `n` is the length of the code of the
formula. The rational exponents are expressed as inequalities between natural powers. -/
public theorem not_ThreeSAT_mem_TISP {t s : ℕ → ℕ} {p q r Ct Cs : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (hgap : p ^ 2 + 2 * p * r < 2 * q ^ 2) (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p)
    (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) : ThreeSAT ∉ TISP encCNF t s :=
  not_mem_TISP_of_threeCNF (L := ThreeSAT) (fun _ h => ⟨And.right, fun hs => ⟨h, hs⟩⟩) hq hqp hgap
    ht hs

/-- **Time–space lower bound for `SAT`** ([Arora and Barak, Theorem 5.13][AroraBarak09], for all
rational exponents with `p ^ 2 + 2 * p * r < 2 * q ^ 2`): for positive `q ≤ p`, `SAT` is not decided
by a deterministic multitape machine in time `O(n ^ (p / q))` and work space `O(n ^ (r / q))`,
where `n` is the length of the code of the formula. -/
public theorem not_SAT_mem_TISP {t s : ℕ → ℕ} {p q r Ct Cs : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (hgap : p ^ 2 + 2 * p * r < 2 * q ^ 2) (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p)
    (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) : SAT ∉ TISP encCNF t s :=
  not_mem_TISP_of_threeCNF (fun _ _ => mem_SAT) hq hqp hgap ht hs

/-- A step towards the theorem of [Lipton and Viglas][LiptonViglas1999], not that theorem, whose
machines have random access: for every real `c < √2` there is `d > 0` such that `ThreeSAT` is not
decided by a deterministic multitape machine in time `O(n ^ c)` and work space `O(n ^ d)`. -/
public theorem exists_not_ThreeSAT_mem_TISP_rpow {c : ℝ} (hc : c < Real.sqrt 2) :
    ∃ d : ℝ, 0 < d ∧
      ThreeSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ c⌋₊) (fun n => ⌊(n : ℝ) ^ d⌋₊) := by
  obtain ⟨p, q, hq, hqp, hgap, ht, hs⟩ := exists_nat_exponents_of_lt_sqrt_two hc
  exact ⟨1 / q, by positivity, not_ThreeSAT_mem_TISP hq hqp hgap ht hs⟩

/-- A step towards the theorem of [Lipton and Viglas][LiptonViglas1999], not that theorem, whose
machines have random access: for every real `c < √2` there is `d > 0` such that `SAT` is not decided
by a deterministic multitape machine in time `O(n ^ c)` and work space `O(n ^ d)`. -/
public theorem exists_not_SAT_mem_TISP_rpow {c : ℝ} (hc : c < Real.sqrt 2) :
    ∃ d : ℝ, 0 < d ∧
      SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ c⌋₊) (fun n => ⌊(n : ℝ) ^ d⌋₊) := by
  obtain ⟨p, q, hq, hqp, hgap, ht, hs⟩ := exists_nat_exponents_of_lt_sqrt_two hc
  exact ⟨1 / q, by positivity, not_SAT_mem_TISP hq hqp hgap ht hs⟩

end Cslib.Complexity
