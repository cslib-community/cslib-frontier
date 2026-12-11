/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
public import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Annihilator

/-!
# Size of semantic `ΣΠΣ` refutations of the bit pigeonhole principle

**Theorem 3.2** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms
(`exp_div_four_lt_ncard_productTerms_bitPigeonhole`). The report states the same bound as
`2 ^ Ω(n ^ 2 / (m ℓ ^ 2))` and, once `k ≥ n / (384 ℓ)`, as
`(1 / 4) exp(n ^ 2 / (384 ^ 2 m ℓ ^ 2))`. This file states the bound the proof gives. `ℓ ≥ 12` is
exactly the range in which `k ≥ 1`, that is `192 ℓ ≤ 2 ^ ℓ`. For `m ≤ 2 ^ ℓ` the formula is
satisfiable, so the existence of a refutation already forces `m > 2 ^ ℓ`.

If there were fewer product terms, Lemma 3.6 would supply a non-zero pigeon-linear `p` of degree at
most `k` annihilating every product term of rank greater than `3 ℓ (k + 1)`. Polynomial calculus on
the cube then derives `p` in degree `3 D`, with `D = 4 ℓ (k + 1)`. A maximum-degree monomial of `p`
names `t ≤ k` pigeons. Sending those pigeons to holes outside the quadrant of addresses whose first
two bits are `0`, and every other pigeon into that quadrant, leaves a copy of `BPHP` on `m - t`
pigeons and `2 ^ (ℓ - 2)` holes. Summing the pulled-back derivations cancels every monomial of `p`
except that maximum one. The constant `1` is therefore cube-derivable in degree `3 D`, so
`2 ^ (ℓ - 2) ≤ 6 D`, which the choice of `k` forbids. The size counts distinct non-zero
product-term functions, and each unordered pair of pigeons occurs once. A semantic line may
also be the whole
cube.

## Main results

* `Cslib.Logic.PL.SemanticPC.exp_div_four_lt_ncard_productTerms_bitPigeonhole`: Theorem 3.2.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Theorem 3.2 and its proof (pp. 20–23).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Finsupp Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC

/-! ### Arithmetic -/

private theorem lt_pow_192 {ℓ : ℕ} (hℓ : 12 ≤ ℓ) : 192 * ℓ < 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h192 : 192 ≤ 2 ^ n := Nat.le_trans (by norm_num : 192 ≤ 2 ^ 12)
      (Nat.pow_le_pow_right (by decide) hn)
    calc
      192 * (n + 1) = 192 * n + 192 := by ring
      _ < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_lt_of_le ih h192
      _ = 2 ^ (n + 1) := by rw [← two_mul, pow_succ, mul_comm]

private theorem six_mul_degree_lt {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    let k := 2 ^ ℓ / (192 * ℓ)
    6 * (4 * ℓ * (k + 1)) < 2 ^ (ℓ - 2) := by
  intro k
  have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hhalf : 96 * ℓ * k ≤ 2 ^ (ℓ - 1) :=
    Nat.le_of_mul_le_mul_left (by
      calc
        2 * (96 * ℓ * k) = k * (192 * ℓ) := by ring
        _ ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
        _ = 2 * 2 ^ (ℓ - 1) := hpow) (by decide)
  have htail : 96 * ℓ < 2 ^ (ℓ - 1) :=
    Nat.lt_of_mul_lt_mul_left (by
      calc
        2 * (96 * ℓ) = 192 * ℓ := by ring
        _ < 2 ^ ℓ := lt_pow_192 hℓ
        _ = 2 * 2 ^ (ℓ - 1) := hpow)
  have hsum : 96 * ℓ * (k + 1) < 2 ^ ℓ := by
    calc
      96 * ℓ * (k + 1) = 96 * ℓ * k + 96 * ℓ := by ring
      _ < 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := Nat.add_lt_add_of_le_of_lt hhalf htail
      _ = 2 ^ ℓ := by rw [← two_mul, ← hpow]
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1
    omega
  have h24 : 24 * ℓ * (k + 1) < 2 ^ (ℓ - 2) :=
    Nat.lt_of_mul_lt_mul_left (by
      calc
        4 * (24 * ℓ * (k + 1)) = 96 * ℓ * (k + 1) := by ring
        _ < 2 ^ ℓ := hsum
        _ = 4 * 2 ^ (ℓ - 2) := h4.symm)
  simpa [show 6 * (4 * ℓ * (k + 1)) = 24 * ℓ * (k + 1) by ring] using h24

private theorem two_mul_k_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (2 ^ ℓ / (192 * ℓ)) ≤ 2 ^ (ℓ - 2) := by
  set k := 2 ^ ℓ / (192 * ℓ)
  have hmul : k * (192 * ℓ) ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
  have h8 : 8 * k ≤ k * (192 * ℓ) := by
    rw [mul_comm k]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdiv : 2 ^ ℓ / 4 = 2 ^ (ℓ - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
  have : 2 * k ≤ 2 ^ ℓ / 4 := (Nat.le_div_iff_mul_le (by decide)).2 <| by
    have : (2 * k) * 4 = 8 * k := by ring
    rw [this]
    exact h8.trans hmul
  simpa [hdiv] using this

private theorem rank_le_degree {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    k + 3 * ℓ * (k + 1) ≤ 4 * ℓ * (k + 1) := by
  have hk : k ≤ ℓ * (k + 1) := (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hℓ)
  calc
    k + 3 * ℓ * (k + 1) ≤ ℓ * (k + 1) + 3 * ℓ * (k + 1) := Nat.add_le_add_right hk _
    _ = 4 * ℓ * (k + 1) := by ring

/-! ### Pigeon-linear expansion -/

private theorem eq_sum_monomial_of_mem_pigeonLinear {m ℓ k : ℕ}
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ pigeonLinear m ℓ k) :
    ∃ s : Finset (Finset (Fin m × Fin ℓ)),
      (∀ S ∈ s, IsPigeonSet k S) ∧ p = ∑ S ∈ s, monomial (ZMod 2) S := by
  classical
  obtain ⟨l, hl, hcomb⟩ := (mem_span_image_iff_linearCombination (R := ZMod 2)
    (v := fun S : Finset (Fin m × Fin ℓ) => monomial (ZMod 2) S)
    (s := {S | IsPigeonSet k S})).1 hp
  rw [linearCombination_apply] at hcomb
  refine ⟨l.support, fun S hS => ?_, ?_⟩
  · rw [Finsupp.mem_supported] at hl
    exact hl hS
  · rw [← hcomb, sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [eq_one_of_ne_zero _ (mem_support_iff.mp hS), one_smul]

/-! ### Hole labels outside the quadrant -/

private def partner {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : Fin ℓ :=
  if a.val = 0 then ⟨1, hℓ⟩ else ⟨0, by omega⟩

private theorem partner_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : partner hℓ a ≠ a := by
  by_cases h : a.val = 0 <;> simp [partner, h, Fin.ext_iff, eq_comm]

private theorem partner_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) {f : Fin ℓ → Bool}
    (hf : f (partner hℓ a) = true) :
    ¬ (f ⟨0, by omega⟩ = false ∧ f ⟨1, by omega⟩ = false) := by
  intro h
  unfold partner at hf
  split at hf <;> simp [hf] at h

private def quadrantBit {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) (s : Fin ℓ) : Bool :=
  if h : s.val < 2 then false else extra ⟨s.val - 2, by
        have := s.isLt
        omega⟩

private theorem quadrantBit_lt {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) {s : Fin ℓ}
    (hs : s.val < 2) : quadrantBit extra s = false := by
  simp [quadrantBit, hs]

private theorem quadrantBit_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool) :
    quadrantBit extra ⟨0, by omega⟩ = false ∧ quadrantBit extra ⟨1, by omega⟩ = false := by
  constructor <;> simp [quadrantBit]

private theorem quadrantBit_leftInverse {ℓ : ℕ} :
    Function.LeftInverse (fun a u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩)
      (quadrantBit : (Fin (ℓ - 2) → Bool) → Fin ℓ → Bool) := by
  intro extra
  funext u
  simp [quadrantBit]

private theorem quadrantBit_injective {ℓ : ℕ} :
    Function.Injective (quadrantBit : (Fin (ℓ - 2) → Bool) → Fin ℓ → Bool) :=
  quadrantBit_leftInverse.injective

/-- An address whose first two bits are `0` is the quadrant bitstring of its remaining bits. -/
private theorem eq_quadrantBit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : Fin ℓ → Bool}
    (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = false) :
    a = quadrantBit (fun u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩) := by
  funext s
  by_cases hs : s.val < 2
  · rw [quadrantBit_lt _ hs]
    obtain ⟨n, hn⟩ := s
    interval_cases n <;> simp [h0, h1]
  · rw [quadrantBit, dite_eq_right hs]
    congr 1
    ext
    simp only
    omega

private theorem card_openAt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) :
    #{f : Fin ℓ → Bool | f a = false ∧ f (partner hℓ a) = true} = 2 ^ (ℓ - 2) := by
  classical
  have hne := partner_ne hℓ a
  let rest : Finset (Fin ℓ) := (univ.erase a).erase (partner hℓ a)
  have hrest : #rest = ℓ - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  let e : {f : Fin ℓ → Bool // f a = false ∧ f (partner hℓ a) = true} ≃ (rest → Bool) :=
    { toFun := fun f i => f.val i.val
      invFun := fun g => ⟨fun j =>
        if hj : j = a then false
        else if hj' : j = partner hℓ a then true
        else g ⟨j, mem_erase.2 ⟨hj', mem_erase.2 ⟨hj, mem_univ _⟩⟩⟩, by
          constructor <;> simp [hne]⟩
      left_inv := fun f => by
        ext j
        by_cases hj : j = a <;> by_cases hj' : j = partner hℓ a <;>
          simp [hj, hj', hne, f.property]
      right_inv := fun g => funext fun i => by
        simp [show i.val ≠ a from (mem_erase.mp (mem_erase.mp i.property).right).left,
          show i.val ≠ partner hℓ a from (mem_erase.mp i.property).left] }
  have hcard : Fintype.card {f : Fin ℓ → Bool // f a = false ∧ f (partner hℓ a) = true} =
      2 ^ (ℓ - 2) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest]
  simpa [Fintype.card_subtype] using hcard

private theorem extend_clash {m ℓ : ℕ} (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (f : Fin ℓ → Bool)
    (hfresh : ∀ b, Function.update f r.2 b ∉
      (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2)
    {q : {x // x ∈ insert r M}} (hq : q.val ≠ r) (b c : Bool)
    (hEq : Function.update f r.2 b =
      addr ⟨q.val, mem_of_mem_insert_of_ne q.property hq⟩ c) : False := by
  apply hfresh b
  exact mem_image.mpr ⟨(⟨q.val, mem_of_mem_insert_of_ne q.property hq⟩, c), mem_univ _, hEq.symm⟩

private theorem extend_inj {m ℓ : ℕ} (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hinj : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c) (f : Fin ℓ → Bool)
    (hfresh : ∀ b, Function.update f r.2 b ∉
      (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2) :
    ∀ (p : {x // x ∈ insert r M}) (b : Bool) (q : {x // x ∈ insert r M}) (c : Bool),
      (if h : p.val = r then Function.update f r.2 b
        else addr ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b) =
      (if h : q.val = r then Function.update f r.2 c
        else addr ⟨q.val, mem_of_mem_insert_of_ne q.property h⟩ c) →
      p = q ∧ b = c := by
  intro p b q c hEq
  by_cases hp : p.val = r <;> by_cases hq : q.val = r
  · exact ⟨Subtype.ext (hp.trans hq.symm), by
      simpa [hp, hq, dite_eq_left, Function.update_self] using congrFun hEq r.2⟩
  · exact (extend_clash r addr f hfresh hq b c
      (by simpa [hp, hq, dite_eq_left] using hEq)).elim
  · exact (extend_clash r addr f hfresh hp c b
      (by simpa [hp, hq, dite_eq_left] using hEq.symm)).elim
  · have hold := hinj ⟨p.val, mem_of_mem_insert_of_ne p.property hp⟩ b
      ⟨q.val, mem_of_mem_insert_of_ne q.property hq⟩ c
      (by simpa [hp, hq] using hEq)
    exact ⟨Subtype.ext (by simpa using congrArg Subtype.val hold.1), hold.2⟩

private theorem extend_addr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (hr : r ∉ M)
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hbit : ∀ p b, addr p b p.val.2 = b)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    (hinj : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c)
    (hc : 2 * #(insert r M) ≤ 2 ^ (ℓ - 2)) :
    ∃ addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool,
      (∀ p b, addr' p b p.val.2 = b) ∧
      (∀ p b, addr' p b (partner hℓ p.val.2) = true) ∧
      (∀ p b s, s ≠ p.val.2 → addr' p b s = addr' p false s) ∧
      (∀ p b q c, addr' p b = addr' q c → p = q ∧ b = c) := by
  classical
  let used : Finset (Fin ℓ → Bool) :=
    (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2
  have hused : #used ≤ 2 * #M := card_image_le.trans <| by
    rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    omega
  let openAt := univ.filter fun g : Fin ℓ → Bool =>
    g r.2 = false ∧ g (partner hℓ r.2) = true
  let bad := used.image fun u => Function.update u r.2 false
  have hroom : #bad < #openAt := by
    have hcard : #openAt = 2 ^ (ℓ - 2) := by simpa [openAt] using card_openAt hℓ r.2
    have hadd : 2 * #M < 2 ^ (ℓ - 2) := by
      rw [card_insert_of_notMem hr, Nat.mul_succ] at hc
      omega
    exact (card_image_le.trans hused).trans_lt (hcard ▸ hadd)
  have hpos : 0 < #(openAt \ bad) := by
    rw [card_sdiff]
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt (card_le_card inter_subset_left) hroom)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  have hfA : f r.2 = false ∧ f (partner hℓ r.2) = true := (mem_filter.mp (mem_sdiff.mp hf).1).2
  have hfresh (b) : Function.update f r.2 b ∉ used := fun hmem =>
    (mem_sdiff.mp hf).2 (mem_image.mpr ⟨Function.update f r.2 b, hmem, by
      ext s
      by_cases hs : s = r.2 <;> simp [hs, hfA.left]⟩)
  let addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool := fun p b =>
    if h : p.val = r then Function.update f r.2 b
    else addr ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  refine ⟨addr', ?_, ?_, ?_, ?_⟩
  · intro p b
    by_cases h : p.val = r
    · simp [addr', h, Function.update_self]
    · simpa [addr', h] using hbit ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  · intro p b
    by_cases h : p.val = r
    · have hne := partner_ne hℓ r.2
      simp [addr', h, Function.update_of_ne hne, hfA.2]
    · simpa [addr', h] using htrue ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  · intro p b s hs
    by_cases h : p.val = r
    · simp only [addr', h, dite_eq_left]
      rw [Function.update_of_ne (by simpa [h] using hs),
        Function.update_of_ne (by simpa [h] using hs)]
    · simpa [addr', h] using hstable ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b s hs
  · simpa [addr'] using extend_inj r addr hinj f hfresh

private theorem exists_addr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hc : 2 * #M ≤ 2 ^ (ℓ - 2)) :
    ∃ addr : {p // p ∈ M} → Bool → Fin ℓ → Bool,
      (∀ p b, addr p b p.val.2 = b) ∧
      (∀ p b, addr p b (partner hℓ p.val.2) = true) ∧
      (∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s) ∧
      (∀ p b q c, addr p b = addr q c → p = q ∧ b = c) := by
  classical
  induction M using Finset.induction with
  | empty =>
    exact ⟨fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim⟩
  | @insert r M hr ih =>
    have hc' : 2 * #M ≤ 2 ^ (ℓ - 2) := by
      rw [card_insert_of_notMem hr] at hc
      omega
    obtain ⟨addr, hbit, htrue, hstable, hinj⟩ := ih hc'
    exact extend_addr hℓ r hr addr hbit htrue hstable hinj hc

/-! ### The quadrant embedding -/

private theorem unique_hit {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ))) {i : Fin m}
    (h : ∃ p ∈ M, p.1 = i) :
    ∃! p, p ∈ M ∧ p.1 = i := by
  obtain ⟨p, hp, hp1⟩ := h
  refine ⟨p, ⟨hp, hp1⟩, ?_⟩
  rintro q ⟨hq, hq1⟩
  exact hM hq hp (hq1.trans hp1.symm)

private noncomputable def freeOrder {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ)) :=
  ((M.image Prod.fst)ᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])

private noncomputable def picked {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ))) {i : Fin m}
    (h : ∃ p ∈ M, p.1 = i) : {p // p ∈ M} :=
  ⟨M.choose (fun p => p.1 = i) (unique_hit hM h), M.choose_mem _ _⟩

private theorem picked_fst {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ))) {i : Fin m}
    (h : ∃ p ∈ M, p.1 = i) : (picked hM h).val.1 = i :=
  (M.choose_spec (fun p => p.1 = i) (unique_hit hM h)).2

private noncomputable def quadrantEmbed {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) (v : Fin m × Fin ℓ) : Bool :=
  if h : ∃ p ∈ M, p.1 = v.1 then
    addr (picked hM h) (β (picked hM h)) v.2
  else
    quadrantBit (fun u => σ ((freeOrder M).symm ⟨v.1, mem_compl.2 (by
      simpa [mem_image] using h)⟩, u)) v.2

private theorem embed_queried {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ) {i : Fin m} (h : ∃ p ∈ M, p.1 = i) (s : Fin ℓ) :
    quadrantEmbed M hM addr β σ (i, s) = addr (picked hM h) (β (picked hM h)) s := by
  simp [quadrantEmbed, picked, h]

private theorem embed_free {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ) {i : Fin m} (h : ∀ p ∈ M, p.1 ≠ i) (s : Fin ℓ) :
    quadrantEmbed M hM addr β σ (i, s) =
      quadrantBit (fun u => σ ((freeOrder M).symm ⟨i,
          mem_compl.2 (by
            intro hmem
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
            exact h p hp rfl)⟩, u)) s := by
  have hnot : ¬ ∃ p ∈ M, p.1 = i := by
    intro ⟨p, hp, hp1⟩
    exact h p hp hp1
  simp [quadrantEmbed, hnot]

private theorem sum_prod_bit_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ β : ι → Bool, ∏ i, bitVal (ZMod 2) (β i) = 1 := by
  classical
  let f : (ι → Bool) → ZMod 2 := fun β => ∏ i, bitVal (ZMod 2) (β i)
  suffices ∑ β, f β = f (fun _ => true) by simpa [f, bitVal] using this
  refine Finset.sum_eq_single (fun _ => true) (fun β _ hβ => ?_)
    (fun h => absurd (mem_univ _) h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
  simp only [f]
  rw [Finset.prod_eq_zero (mem_univ i)]
  cases hβi : β i <;> simp [bitVal, hβi] at hi ⊢

private noncomputable def bitAxioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

private theorem bitAxioms_degree {m ℓ : ℕ} {f : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hf : f ∈ bitAxioms m ℓ) : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (2 * ℓ) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨c.toBoolPoly (ZMod 2), (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_, rfl⟩
  obtain ⟨i, i', a, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  exact (Clause.totalDegree_toBoolPoly_le _).trans (by simp [CNF.length_bitHoleClause])

private theorem degree_clock_le {ℓ D k : ℕ} (hD : k + 3 * ℓ * (k + 1) ≤ D) :
    3 * (k + max (2 * ℓ) (3 * ℓ * (k + 1))) ≤ 3 * D := by
  have hd0 : 2 * ℓ ≤ 3 * ℓ * (k + 1) := by
    calc
      2 * ℓ ≤ 3 * ℓ := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 3 * ℓ * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  rw [max_eq_right hd0]
  exact Nat.mul_le_mul_left _ hD

private theorem cube_of_refutation {m ℓ D k : ℕ}
    (hD : k + 3 * ℓ * (k + 1) ≤ D) {t : ℕ}
    {π : Fin t → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' bitAxioms m ℓ)
      (fun j => {x | (π j).eval x = 0}))
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) k)
    (hann : ∀ j, ∀ T ∈ π j, 3 * ℓ * (k + 1) < T.rank → T.eval * p = 0) :
    p ∈ cubeDerivable (bitAxioms m ℓ) (3 * D) := by
  let P : Fin t → (Fin m × Fin ℓ → Bool) → ZMod 2 := fun j => (π j).eval
  let Q : Fin t → (Fin m × Fin ℓ → Bool) → ZMod 2 := fun j => p * P j
  have hQ (j) : Q j ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (k + 3 * ℓ * (k + 1)) :=
    mul_eval_mem_lowDegree hp (π j) fun T hT hr => hann j T hT hr
  have hπ' := hπ.preimage (Subtype.val : ↥(Set.univ : Set (Fin m × Fin ℓ → Bool)) → _)
  rw [Set.image_image] at hπ'
  have hmul := mem_cubeDerivableModulo_of_mul_lines (I := ⊥) (Ω := Set.univ)
    (fun _ _ => Set.mem_univ _) (d₀ := 2 * ℓ) (d := 3 * ℓ * (k + 1))
    (fun g hg => ⟨g, bitAxioms_degree hg, by simp⟩) hp
    (fun j => ⟨lowDegree_mono (by omega) (hQ j), by simp [Q, P]⟩) hπ'
  exact cubeDerivable_mono subset_rfl (degree_clock_le hD) (by simpa using hmul)

private theorem not_queried {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)} {i : Fin m}
    (hi : ¬ ∃ p ∈ M, p.1 = i) : i ∈ (M.image Prod.fst)ᶜ := by
  simpa [mem_image] using hi

private theorem embed_trichotomy {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool) (v : Fin m × Fin ℓ) :
    (fun σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool =>
        bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) = 0 ∨
      (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) = 1 ∨
      ∃ u, ∀ σ, bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v) = bitVal (ZMod 2) (σ u) := by
  classical
  by_cases h : ∃ p ∈ M, p.1 = v.1
  · let q := picked hM h
    match hbit : addr q (β q) v.2 with
    | false => exact Or.inl (funext fun σ => by
        simp [embed_queried M hM addr β σ h, hbit, q])
    | true => exact Or.inr <| Or.inl (funext fun σ => by
        simp [embed_queried M hM addr β σ h, hbit, q])
  · by_cases hs : v.2.val < 2
    · exact Or.inl (funext fun σ => by simp [embed_free M hM addr β σ
        (fun p hp hp1 => h ⟨p, hp, hp1⟩), quadrantBit_lt _ hs])
    · refine Or.inr (Or.inr ⟨((freeOrder M).symm ⟨v.1, not_queried h⟩,
          ⟨v.2.val - 2, by
            have := v.2.isLt
            omega⟩), fun σ => ?_⟩)
      simp [embed_free M hM addr β σ (fun p hp hp1 => h ⟨p, hp, hp1⟩), quadrantBit, hs]

private theorem eval_hole {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x =
      if (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a then 1 else 0 := by
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly]
  simp only [CNF.eval_bitHoleClause]
  by_cases h : (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a <;> simp [h]

private theorem eval_hole_ne {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool)
    (hne : (fun t => x (i, t)) ≠ (fun t => x (i', t))) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x = 0 := by
  rw [eval_hole, ite_eq_right_iff]
  exact fun h => (hne (h.1.trans h.2.symm)).elim

private theorem embed_not_quadrant {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (β : {p // p ∈ M} → Bool) (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool)
    {i : Fin m} (hi : ∃ p ∈ M, p.1 = i) :
    ¬ ((fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨0, by omega⟩ = false ∧
        (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨1, by omega⟩ = false) := by
  classical
  let q := picked hM hi
  rw [funext fun s => embed_queried M hM addr β σ hi s]
  exact partner_blocks hℓ q.val.2 (htrue q (β q))

private theorem embed_is_quadrant {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) {i : Fin m}
    (hi : ∀ p ∈ M, p.1 ≠ i) :
    (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨0, by omega⟩ = false ∧
      (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨1, by omega⟩ = false := by
  constructor
  · change quadrantEmbed M hM addr β σ (i, ⟨0, by omega⟩) = false
    rw [embed_free M hM addr β σ hi]
    exact (quadrantBit_blocks hℓ _).1
  · change quadrantEmbed M hM addr β σ (i, ⟨1, by omega⟩) = false
    rw [embed_free M hM addr β σ hi]
    exact (quadrantBit_blocks hℓ _).2

private theorem embed_rows_ne {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true) (β : {p // p ∈ M} → Bool)
    {q f : Fin m} (hq : ∃ p ∈ M, p.1 = q) (hf : ¬ ∃ p ∈ M, p.1 = f)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    (fun s => quadrantEmbed M hM addr β σ (q, s)) ≠
      (fun s => quadrantEmbed M hM addr β σ (f, s)) := by
  intro heq
  apply embed_not_quadrant hℓ hM addr htrue β σ hq
  have hfree := embed_is_quadrant hℓ hM addr β σ (fun p hp hp1 => hf ⟨p, hp, hp1⟩)
  exact ⟨(congrFun heq ⟨0, by omega⟩).trans hfree.1,
    (congrFun heq ⟨1, by omega⟩).trans hfree.2⟩

private theorem queried_pair_zero {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hinjA : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c) (β : {p // p ∈ M} → Bool)
    {i i' : Fin m} (hlt : i < i') (hi : ∃ p ∈ M, p.1 = i) (hi' : ∃ p ∈ M, p.1 = i')
    (a : Fin ℓ → Bool) :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  classical
  funext σ
  refine eval_hole_ne i i' a _ ?_
  intro hrows
  let qi := picked hM hi
  let qi' := picked hM hi'
  have heq : addr qi (β qi) = addr qi' (β qi') := by
    funext s
    rw [← embed_queried M hM addr β σ hi s, ← embed_queried M hM addr β σ hi' s]
    exact congrFun hrows s
  have hs := congrArg Prod.fst (congrArg Subtype.val (hinjA _ _ _ _ heq).1)
  exact hlt.ne ((picked_fst hM hi).symm.trans (hs.trans (picked_fst hM hi')))

private theorem outside_zero {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (i i' : Fin m) (hi : ¬ ∃ p ∈ M, p.1 = i) (a : Fin ℓ → Bool)
    (ha : ¬ (a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = false)) :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  funext σ
  rw [eval_hole]
  apply ite_eq_right_iff.mpr
  intro ⟨hrow, _⟩
  have hq := embed_is_quadrant hℓ hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩)
  exact (ha ⟨by simpa [← hrow] using hq.1, by simpa [← hrow] using hq.2⟩).elim

private theorem embed_free_row {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    {i : Fin m} (hi : ¬ ∃ p ∈ M, p.1 = i)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    (fun s => quadrantEmbed M hM addr β σ (i, s)) =
      quadrantBit (fun u => σ ((freeOrder M).symm ⟨i, not_queried (M := M) hi⟩, u)) := by
  funext s
  rw [embed_free M hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩)]

private theorem row_eq_tail {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    {i : Fin m} (hi : ¬ ∃ p ∈ M, p.1 = i)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) {a : Fin ℓ → Bool}
    (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = false) :
    (fun s => quadrantEmbed M hM addr β σ (i, s)) = a ↔
      (fun u => σ ((freeOrder M).symm ⟨i, not_queried (M := M) hi⟩, u)) =
        fun u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩ := by
  rw [embed_free_row hM addr β hi σ]
  nth_rw 1 [eq_quadrantBit hℓ h0 h1]
  exact quadrantBit_injective.eq_iff

private theorem free_or {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    {i i' : Fin m} (hi : ¬ ∃ p ∈ M, p.1 = i) (hi' : ¬ ∃ p ∈ M, p.1 = i')
    (hlt : i < i') (a : Fin ℓ → Bool) :
    (fun σ => evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) (quadrantEmbed M hM addr β σ)) = 0 ∨
      (fun σ => evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) (quadrantEmbed M hM addr β σ)) ∈
        bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) := by
  have ⟨hz, ho⟩ : 0 < ℓ ∧ 1 < ℓ := by omega
  by_cases ha : a ⟨0, hz⟩ = false ∧ a ⟨1, ho⟩ = false
  case pos =>
    right
    let free := freeOrder M
    let j : Fin (m - #(M.image Prod.fst)) := free.symm ⟨i, not_queried (M := M) hi⟩
    let j' : Fin (m - #(M.image Prod.fst)) := free.symm ⟨i', not_queried (M := M) hi'⟩
    have hlt' : j < j' := free.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hlt)
    let tail : Fin (ℓ - 2) → Bool := fun u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩
    refine ⟨(CNF.bitHoleClause j j' tail).toBoolPoly (ZMod 2),
      List.mem_map.mpr ⟨_, CNF.mem_bitPigeonhole.2 ⟨j, j', tail, hlt', rfl⟩, rfl⟩, ?_⟩
    · funext σ
      rw [eval_hole, eval_hole]
      congr 1
      rw [row_eq_tail hℓ hM addr β hi σ ha.1 ha.2,
        row_eq_tail hℓ hM addr β hi' σ ha.1 ha.2]
  case neg => exact Or.inl (outside_zero hℓ hM addr β i i' hi a ha)

private theorem mixed_zero {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true) (β : {p // p ∈ M} → Bool)
    (i i' : Fin m) (a : Fin ℓ → Bool) (leftQueried : Bool)
    (hQ : ∃ p ∈ M, p.1 = bif leftQueried then i else i')
    (hF : ¬ ∃ p ∈ M, p.1 = bif leftQueried then i' else i) :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  funext σ
  cases leftQueried <;> simp only [Bool.cond_false, Bool.cond_true] at hQ hF
  · exact eval_hole_ne i i' a _ ((embed_rows_ne hℓ hM addr htrue β hQ hF σ).symm)
  · exact eval_hole_ne i i' a _ (embed_rows_ne hℓ hM addr htrue β hQ hF σ)

private theorem axiom_embed {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (hinjA : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c) (β : {p // p ∈ M} → Bool)
    {f : (Fin m × Fin ℓ → Bool) → ZMod 2} (hf : f ∈ bitAxioms m ℓ) :
    (fun σ => f (quadrantEmbed M hM addr β σ)) = 0 ∨
      (fun σ => f (quadrantEmbed M hM addr β σ)) ∈
        bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) := by
  classical
  obtain ⟨poly, hpoly, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpoly
  obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  by_cases hi : ∃ p ∈ M, p.1 = i <;> by_cases hi' : ∃ p ∈ M, p.1 = i'
  · exact Or.inl (queried_pair_zero hM addr hinjA β hlt hi hi' a)
  · exact Or.inl (mixed_zero hℓ hM addr htrue β i i' a true hi hi')
  · exact Or.inl (mixed_zero hℓ hM addr htrue β i i' a false hi' hi)
  · exact free_or hℓ hM addr β hi hi' hlt a

private theorem monomial_agrees {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {S : Finset (Fin m × Fin ℓ)} {q : Fin m × Fin ℓ} (hq : q ∈ M) (hqS : q ∉ S)
    (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) S
        (quadrantEmbed M hM addr (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ) =
      monomial (ZMod 2) S (quadrantEmbed M hM addr β σ) := by
  classical
  simp only [monomial]
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hhit : ∃ p ∈ M, p.1 = i.1
  · rw [embed_queried M hM addr (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ hhit i.2,
      embed_queried M hM addr β σ hhit i.2]
    by_cases hqfst : q.1 = i.1
    · have hsub : picked hM hhit = ⟨q, hq⟩ := Subtype.ext
        ((unique_hit hM hhit).unique ⟨(picked hM hhit).property, picked_fst hM hhit⟩
          ⟨hq, hqfst⟩)
      have hbitne : i.2 ≠ q.2 := by
        intro hs
        exact hqS (show q ∈ S from (Prod.ext hqfst.symm hs) ▸ hi)
      rw [hsub, Function.update_self]
      rw [hstable ⟨q, hq⟩ (!β ⟨q, hq⟩) i.2 hbitne,
        hstable ⟨q, hq⟩ (β ⟨q, hq⟩) i.2 hbitne]
    · have hne : picked hM hhit ≠ ⟨q, hq⟩ := by
        intro h
        exact hqfst ((congrArg Prod.fst (congrArg Subtype.val h)).symm.trans
          (picked_fst hM hhit))
      simp [Function.update_of_ne hne]
  · rw [embed_free M hM addr _ σ (fun p hp hp1 => hhit ⟨p, hp, hp1⟩) i.2,
      embed_free M hM addr β σ (fun p hp hp1 => hhit ⟨p, hp, hp1⟩) i.2]

private theorem monomial_max {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (hbit : ∀ p b, addr p b p.val.2 = b)
    (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) M (quadrantEmbed M hM addr β σ) =
      ∏ p : {x // x ∈ M}, bitVal (ZMod 2) (β p) := by
  classical
  rw [monomial, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hhit : ∃ q ∈ M, q.1 = p.val.1 := ⟨p.val, p.property, rfl⟩
  rw [embed_queried M hM addr β σ hhit p.val.2]
  have hch : picked hM hhit = p := Subtype.ext
    ((unique_hit hM hhit).unique ⟨(picked hM hhit).property, picked_fst hM hhit⟩
      ⟨p.property, rfl⟩)
  simp [hch, hbit]

private theorem orbit_zero {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {S : Finset (Fin m × Fin ℓ)} (hmax : #S ≤ #M) (hSM : S ≠ M)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    ∑ β : {x // x ∈ M} → Bool, monomial (ZMod 2) S (quadrantEmbed M hM addr β σ) = 0 := by
  classical
  have hmiss : ∃ q ∈ M, q ∉ S := by
    by_contra h
    push Not at h
    exact hSM (eq_of_subset_of_card_le (fun x hx => h x hx) hmax).symm
  obtain ⟨q, hq, hqS⟩ := hmiss
  let g : ({x // x ∈ M} → Bool) → ({x // x ∈ M} → Bool) :=
    fun β => Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)
  refine Finset.sum_involution (s := univ) (g := fun β _ => g β)
    (fun β _ => by
      rw [monomial_agrees hM addr hstable hq hqS]
      exact CharTwo.add_self_eq_zero _)
    (fun β _ _ => by
      intro h
      have := congrFun h ⟨q, hq⟩
      simp [g, Function.update_self] at this)
    (fun _ _ => mem_univ _)
    (fun β _ => by
      ext x
      by_cases hx : x = ⟨q, hq⟩
      · simp [g, hx, Bool.not_not]
      · simp [g, Function.update_of_ne hx])

private theorem sum_embed_eq_one {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (hbit : ∀ p b, addr p b p.val.2 = b)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2}
    {support : Finset (Finset (Fin m × Fin ℓ))}
    (hsump : p = ∑ S ∈ support, monomial (ZMod 2) S)
    (hMmem : M ∈ support)
    (hmax : ∀ S ∈ support, #S ≤ #M) :
    ∑ β : {x // x ∈ M} → Bool,
        (fun σ => p (quadrantEmbed M hM addr β σ)) = 1 := by
  classical
  funext σ
  rw [hsump]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have hmaxterm : ∑ β : {x // x ∈ M} → Bool,
      monomial (ZMod 2) M (quadrantEmbed M hM addr β σ) = 1 := by
    simp only [monomial_max hM addr hbit]
    simpa using sum_prod_bit_eq_one (ι := {x // x ∈ M})
  rw [Finset.sum_eq_single M (fun S hS hSM => orbit_zero hM addr hstable (hmax S hS) hSM σ)
    (fun h => absurd hMmem h)]
  exact hmaxterm

private theorem contradict_clock {ℓ D : ℕ} (hℓ : 12 ≤ ℓ)
    (hD : D = 4 * ℓ * (2 ^ ℓ / (192 * ℓ) + 1)) (hbound : 2 ^ (ℓ - 2) ≤ 2 * (3 * D)) : False := by
  have hsix : 6 * D < 2 ^ (ℓ - 2) := by simpa [hD] using six_mul_degree_lt hℓ
  have hle : 2 ^ (ℓ - 2) ≤ 6 * D := by
    have : 2 * (3 * D) = 6 * D := by ring
    simpa [this] using hbound
  omega

/-- **Theorem 3.2**, in the explicit form proved in the report. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms. `m ≤ 2 ^ ℓ` is impossible: the formula
is then satisfiable. -/
theorem exp_div_four_lt_ncard_productTerms_bitPigeonhole {m ℓ : ℕ} (hℓ : 12 ≤ ℓ) {len : ℕ}
    {π : Fin len → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
            {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0})) :
    Real.exp (((2 ^ ℓ / (192 * ℓ) : ℕ) : ℝ) ^ 2 / m) / 4 < (productTerms π).ncard := by
  by_contra hle
  classical
  set k := 2 ^ ℓ / (192 * ℓ)
  set D := 4 * ℓ * (k + 1)
  let S := (finite_productTerms π).toFinset.filter fun g =>
    ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = g ∧ 3 * ℓ * (k + 1) < T.rank
  have hw (g : {x // x ∈ S}) :
      ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = ↑g ∧ 3 * ℓ * (k + 1) < T.rank :=
    (mem_filter.mp g.property).2
  let circuits := S.attach.image fun g => Classical.choose (hw g)
  have hrank : ∀ f ∈ circuits, 3 * ℓ * (k + 1) < f.rank := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact (Classical.choose_spec (hw g)).2
  have hcard : (#circuits : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4 := by
    have hN : #circuits ≤ (productTerms π).ncard := by
      have hS : #S ≤ #((finite_productTerms π).toFinset) := card_filter_le _ _
      have hattach : #circuits ≤ #S := by
        simpa [card_attach] using (card_image_le : #circuits ≤ #S.attach)
      rw [Set.ncard_eq_toFinset_card _ (finite_productTerms π)]
      exact hattach.trans hS
    exact (Nat.cast_le.mpr hN).trans (not_lt.mp hle)
  obtain ⟨p, hp, hp0, hann⟩ := exists_pigeonLinear_annihilator circuits hrank hcard
  have hder := cube_of_refutation (rank_le_degree (by omega))
    (by simpa [bitAxioms] using hπ) (pigeonLinear_le_lowDegree m ℓ k hp) fun j T hT hbig => by
      have hmem : T.eval ∈ S := mem_filter.mpr
        ⟨(finite_productTerms π).mem_toFinset.mpr ⟨fun h0 => by
            rw [PiSigma.rank, ite_eq_left h0] at hbig
            omega, j, T, hT, rfl⟩, T, rfl, hbig⟩
      have hspec := Classical.choose_spec (hw ⟨T.eval, hmem⟩)
      have heval : (Classical.choose (hw ⟨T.eval, hmem⟩)).eval = T.eval := by
        simpa using hspec.1
      rw [← heval]
      exact hann _ (mem_image.mpr ⟨⟨T.eval, hmem⟩, mem_attach _ _, rfl⟩)
  obtain ⟨support, hset, hsump⟩ := eq_sum_monomial_of_mem_pigeonLinear hp
  have hne : support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hp0 (by simpa [hempty] using hsump)
  obtain ⟨M, hMmem, hmax⟩ := support.exists_max_image (fun S => #S) hne
  have hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)) := (hset M hMmem).1
  have htwo : 2 * #M ≤ 2 ^ (ℓ - 2) :=
    (Nat.mul_le_mul_left 2 (hset M hMmem).2).trans (two_mul_k_le_pow (by omega))
  obtain ⟨addr, hbit, htrue, hstable, hinjA⟩ := exists_addr (by omega) htwo
  have haxiom (β) (f) (hf : f ∈ bitAxioms m ℓ) :
      (fun σ => f (quadrantEmbed M hinj addr β σ)) = 0 ∨
        (fun σ => f (quadrantEmbed M hinj addr β σ)) ∈
          bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) :=
    axiom_embed (by omega) hinj addr htrue hinjA β hf
  have hpull (β) :=
    cubeDerivable_comp (quadrantEmbed M hinj addr β)
      (fun v => embed_trichotomy (by omega) hinj addr β v) (haxiom β) hder
  have hone : (1 : (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) → ZMod 2) ∈
      cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) (3 * D) := by
    have hsum := sum_embed_eq_one hinj addr hbit hstable hsump hMmem hmax
    rw [← hsum]
    exact Submodule.sum_mem _ fun β _ => hpull β
  have hbound := two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole
    (m := m - #(M.image Prod.fst)) (ℓ := ℓ - 2) (e := 3 * D)
    (by omega) (by simpa [bitAxioms] using hone)
  exact contradict_clock hℓ (by simp [D, k]) hbound

end Cslib.Logic.PL.SemanticPC
