/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo.LowerBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo.MaskedOr
import Mathlib.Tactic.Ring

/-!
# Exponential `AC⁰`-Frege lower bound and polynomial `Frege` upper bound for `Count₂`

This module formalizes the Ajtai (1990) / Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (1994/1996)
unconditional exponential separation between bounded-depth `AC⁰`-Frege and ordinary non-extended
`Frege` on the odd-set `MOD₂` Counting Principle `Count₂(2n + 1)`
(`Cslib.Logic.PL.CNF.countTwo (2 * n + 1)`) [Ajtai1990], [BeameEtAl1996]:

1. **`Count₂` Switching Lemma & Bounded-Depth Lower Bounds
   (`CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo.LowerBound`):**
   - Instantiates the shared `PartialMatching` / `MatchingTree` / `canonTree` Razborov switching
     engine (`CslibFrontier/Logics/Propositional/Frege/PHPSwitching.lean`) on `K_{2n+1}` and
     proves `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds for depth-`d` `DMFrege` and Hilbert
     `Frege` refutations of `Count₂(2n + 1)`.
2. **Polynomial-size non-extended `Frege` upper bound and `AC⁰-Frege <_{exp} Frege` separation:**
   - Using per-vertex masked XOR equations from
     `CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo.MaskedOr`, folds the `2n + 1`
     vertex parity equations (`O(n ^ 9)` total symbol size) to derive `⊥` in ordinary `Frege`
     (`Frege.exists_isProof_symbolSize_countTwo`) and proves that no polynomially bounded function
     simulates ordinary `Frege` in depth-`d` `Frege` on `Count₂`
     (`Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`).

## Main definitions

* `Cslib.Logic.PL.CountTwo.DMFrege.countTwoHypotheses`: unbounded-fan-in De Morgan `Count₂`
  clauses (re-exported from `BoundedDepthCountTwo.LowerBound`).
* `Cslib.Logic.PL.Frege.countTwoFregeSizeBound`: explicit polynomial symbol-size upper bound for
  ordinary `Frege` refutations of `Count₂(2n + 1)`.

## Main results

* `Cslib.Logic.PL.CountTwo.exists_extension_canonTree_height_lt`: Ajtai / BIKPP `Count₂`
  Switching Lemma (re-exported from `BoundedDepthCountTwo.LowerBound`).
* `Cslib.Logic.PL.CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation` and
  `Cslib.Logic.PL.Frege.two_pow_le_symbolSize_of_countTwo_refutation`: unconditional
  `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds (re-exported from
  `BoundedDepthCountTwo.LowerBound`).
* `Cslib.Logic.PL.Frege.exists_isProof_symbolSize_countTwo`: polynomial total-symbol-size
  ordinary `Frege` refutations of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`: unconditional
  exponential separation `AC⁰-Frege <_{exp} Frege` on `Count₂`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL Cslib.Logic.PL.Frege.Formula

section UpperBound

private theorem foldl_xor_vertexMask_false {n : ℕ} (e : CountEdge (2 * n + 1)) :
    ((List.finRange (2 * n + 1)).map fun u => (countTwoVertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.1 e) false = false := by
  rw [List.foldl_map]
  have haux : ∀ (ls : List (Fin (2 * n + 1))) (b : Bool), ls.Nodup →
      ls.foldl (fun acc u => acc ^^ countTwoVertexMask u e) b =
        (b ^^ decide (e.val.1 ∈ ls) ^^ decide (e.val.2 ∈ ls)) := by
    intro ls
    induction ls with
    | nil =>
      intro b _
      simp
    | cons a t ih =>
      intro b hnd
      obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih _ hndt]
      by_cases h1 : e.val.1 = a
      · subst h1
        simp only [countTwoVertexMask, true_or, decide_true, List.mem_cons, e.property.ne.symm,
          false_or, ha, decide_false]
        cases b <;> cases decide (e.val.2 ∈ t) <;> rfl
      · by_cases h2 : e.val.2 = a
        · subst h2
          simp only [countTwoVertexMask, or_true, decide_true, List.mem_cons, h1, false_or, ha,
            decide_false]
          cases b <;> cases decide (e.val.1 ∈ t) <;> rfl
        · simp only [countTwoVertexMask, h1, h2, or_self, decide_false, Bool.xor_false,
            List.mem_cons, false_or]
  rw [haux _ false (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem foldl_xor_true_odd (n : ℕ) :
    ((List.finRange (2 * n + 1)).map fun u : Fin (2 * n + 1) =>
        (countTwoVertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.2) false = true := by
  rw [List.foldl_map]
  have haux : ∀ (m : ℕ) (ls : List (Fin m)) (b : Bool),
      ls.foldl (fun acc _ => acc ^^ true) b = if ls.length % 2 = 0 then b else !b := by
    intro m ls
    induction ls with
    | nil =>
      intro b
      simp
    | cons _ t ih =>
      intro b
      rw [List.foldl_cons, ih, List.length_cons]
      cases b <;> rcases Nat.mod_two_eq_zero_or_one t.length with h | h <;> simp [h] <;> omega
  rw [haux _ _ false, List.length_finRange, show (2 * n + 1) % 2 = 1 by omega]
  rfl

private theorem treeNodes_mul_cubic_le (m a b c d : ℕ) (h : 2 * a * (b + c) ≤ d) :
    a * treeNodes m * (b * (m + 1) ^ 3 + c) ≤ d * (m + 1) ^ 4 := by
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have htn : treeNodes m ≤ 2 * (m + 1) := (treeNodes_le m).trans (by omega)
  have hbc : b * (m + 1) ^ 3 + c ≤ (b + c) * (m + 1) ^ 3 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c hm3) _
  calc a * treeNodes m * (b * (m + 1) ^ 3 + c)
      ≤ a * (2 * (m + 1)) * ((b + c) * (m + 1) ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left a htn) hbc
    _ = (2 * a * (b + c)) * (m + 1) ^ 4 := by ring
    _ ≤ d * (m + 1) ^ 4 := Nat.mul_le_mul_right _ h

private theorem derives_maskedXor_false_bot {E : Type*} {Γ : List (Formula E)} (es : List E)
    (hnd : es.Nodup) :
    DerivesIn Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (es.length + 1) ^ 4) :=
  (maskedXor_false_iff_bot (Γ := Γ) es hnd).derivesIn.mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_maskedXor_xor_comb {E : Type*} {Γ : List (Formula E)}
    (p₁ p₂ : E → Bool) (es : List E) :
    DerivesIn Γ
      (Formula.iff (xor (maskedXor p₁ es) (maskedXor p₂ es))
        (maskedXor (fun e => p₁ e ^^ p₂ e) es))
      (40000000000000000 * (es.length + 1) ^ 4) :=
  (maskedXor_xor_iff (Γ := Γ) p₁ p₂ es).derivesIn.mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_fold_maskedXor {E : Type*} {Γ : List (Formula E)}
    (es : List E) (hnd : es.Nodup) (items : List ((E → Bool) × Bool)) (B : ℕ)
    (hitems : ∀ pc ∈ items, DerivesIn Γ (Formula.iff (maskedXor pc.1 es) (boolConst pc.2)) B)
    (vs : List ((E → Bool) × Bool)) (hvs : ∀ pc ∈ vs, pc ∈ items) :
    let p : E → Bool := fun e => vs.foldl (fun acc pc => acc ^^ pc.1 e) false
    let c : Bool := vs.foldl (fun acc pc => acc ^^ pc.2) false
    DerivesIn Γ (Formula.iff (maskedXor p es) (boolConst c))
      (600000000000000 * (es.length + 1) ^ 4 +
        vs.length * (B + 50000000000000000 * (es.length + 1) ^ 4)) := by
  set m := es.length
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have hm34 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
  induction vs using List.reverseRecOn with
  | nil =>
    simpa only [List.foldl_nil, List.length_nil, zero_mul, add_zero, boolConst,
      Bool.false_eq_true, ↓reduceIte] using derives_maskedXor_false_bot (Γ := Γ) es hnd
  | append_singleton vs pc ih =>
    have ih' := ih fun x hx => hvs x (List.mem_append_left [pc] hx)
    have hpc := hitems pc (hvs pc (List.mem_append_right vs List.mem_cons_self))
    let p_vs : E → Bool := fun e => vs.foldl (fun acc q => acc ^^ q.1 e) false
    let c_vs : Bool := vs.foldl (fun acc q => acc ^^ q.2) false
    let p_next : E → Bool := fun e => (vs ++ [pc]).foldl (fun acc q => acc ^^ q.1 e) false
    have hmask_eq : (fun e => p_vs e ^^ pc.1 e) = p_next := funext fun e => by
      simp [p_vs, p_next]
    have hcomb : DerivesIn Γ
        (Formula.iff (xor (maskedXor p_vs es) (maskedXor pc.1 es)) (maskedXor p_next es))
        (40000000000000000 * (m + 1) ^ 4) :=
      hmask_eq ▸ derives_maskedXor_xor_comb (Γ := Γ) p_vs pc.1 es
    have hA : (maskedXor p_vs es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_vs es
    have hB : (maskedXor pc.1 es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le pc.1 es
    have hD : (maskedXor p_next es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_next es
    have hsc := (tpl_stepConst (Γ := Γ) c_vs pc.2 (maskedXor p_vs es) (maskedXor pc.1 es)
        (maskedXor p_next es) hA hB hD).derivesIn
    have hstep := ((hsc.dMp ih').dMp hpc).dMp hcomb
    have hch_eq : (c_vs ^^ pc.2) = (vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false := by
      simp [c_vs]
    rw [hch_eq] at hstep
    refine hstep.mono ?_
    have hbc2 := size_boolConst_le (V := E) pc.2
    have hbc3 := size_boolConst_le (V := E) ((vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false)
    simp only [Proposition.size, Formula.size_iff, size_xor, List.length_append,
      List.length_singleton, Nat.add_mul, one_mul]
    omega

private theorem derives_bot_of_maskedXor_handshake {E : Type*} {Γ : List (Formula E)}
    (es : List E) (hnd : es.Nodup) (items : List ((E → Bool) × Bool)) (B : ℕ)
    (hitems : ∀ pc ∈ items, DerivesIn Γ (Formula.iff (maskedXor pc.1 es) (boolConst pc.2)) B)
    (hmask : ∀ e, items.foldl (fun acc pc => acc ^^ pc.1 e) false = false)
    (hcharge : items.foldl (fun acc pc => acc ^^ pc.2) false = true) :
    DerivesIn Γ ⊥ (10 ^ 17 * (items.length + 1) * (B + (es.length + 1) ^ 4)) := by
  set m := es.length
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have hm34 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
  have htop := derives_fold_maskedXor es hnd items B hitems items (fun _ h => h)
  have hmask' : (fun e => items.foldl (fun acc pc => acc ^^ pc.1 e) false) = fun _ => false :=
    funext hmask
  rw [hmask', hcharge] at htop
  have hfalse : DerivesIn Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (m + 1) ^ 4) :=
    derives_maskedXor_false_bot (Γ := Γ) es hnd
  have hFsz : (maskedXor (fun _ => false) es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le _ es
  have hcontra := (tpl_contra (Γ := Γ) (maskedXor (fun _ => false) es) hFsz).derivesIn
  refine ((hcontra.dMp htop).dMp hfalse).mono ?_
  have hitemB : items.length * B ≤ (items.length + 1) * B :=
    Nat.mul_le_mul_right B (Nat.le_succ _)
  have h10 : 10 ^ 17 = 100000000000000000 := by decide
  rw [h10]
  simp only [Proposition.size, Formula.size_iff, Bot.bot]
  have hlin : 100000000000000000 * (items.length + 1) * (B + (m + 1) ^ 4) =
      100000000000000000 * ((items.length + 1) * B) +
      100000000000000000 * (items.length * (m + 1) ^ 4) +
      100000000000000000 * (m + 1) ^ 4 := by ring
  have hsum : items.length * (B + 50000000000000000 * (m + 1) ^ 4) =
      items.length * B + 50000000000000000 * (items.length * (m + 1) ^ 4) := by ring
  rw [hlin, hsum]
  dsimp only [m] at hm3 hm34 htop hfalse hFsz hlin hsum ⊢
  omega

end UpperBound

/-- Explicit polynomial total-symbol-size upper bound for ordinary non-extended `Frege` refutations
of `Count₂(2n + 1)`. -/
def countTwoFregeSizeBound (n : ℕ) : ℕ :=
  10 ^ 17 * (2 * n + 2) *
    (1000 * countTwoTautC * ((2 * n + 1) ^ 2 + 1) ^ 4 + ((2 * n + 1) ^ 2 + 1) ^ 4)

/-- `countTwoFregeSizeBound` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_countTwoFregeSizeBound :
    PolynomiallyBounded countTwoFregeSizeBound := by
  unfold countTwoFregeSizeBound
  fun_prop

/-- **Polynomial-size non-extended `Frege` upper bound for `Count₂(2n + 1)`**: ordinary
Hilbert–Frege (`Frege.IsProof`) refutes `CNF.countTwo (2 * n + 1)` with total symbol size at most
`countTwoFregeSizeBound n` (`O(n ^ 9)`). -/
theorem exists_isProof_symbolSize_countTwo (n : ℕ) :
    ∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ proofSize L ≤ countTwoFregeSizeBound n := by
  set es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
  set items := (List.finRange (2 * n + 1)).map fun u => (countTwoVertexMask u, true)
  have hitems : ∀ pc ∈ items, DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor pc.1 es) (boolConst pc.2))
      (1000 * countTwoTautC * (es.length + 1) ^ 4) := by
    intro pc hpc
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hpc
    exact derives_vertex_maskedXor_true u
  obtain ⟨L, hL, hbot, hsz⟩ :=
    derives_bot_of_maskedXor_handshake es (Finset.nodup_toList _) items
      (1000 * countTwoTautC * (es.length + 1) ^ 4)
      hitems (fun e => foldl_xor_vertexMask_false e) (foldl_xor_true_odd n)
  refine ⟨L, hL, hbot, hsz.trans ?_⟩
  have hlen_items : items.length + 1 = 2 * n + 2 := by simp [items]
  have hlen_es : es.length ≤ (2 * n + 1) ^ 2 := by
    rw [show es.length = Fintype.card (CountEdge (2 * n + 1)) from Finset.length_toList _]
    simpa [Fintype.card_prod, Fintype.card_fin, pow_two] using
      Fintype.card_subtype_le (α := Fin (2 * n + 1) × Fin (2 * n + 1)) _
  have hpow4 : (es.length + 1) ^ 4 ≤ ((2 * n + 1) ^ 2 + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  rw [hlen_items]
  unfold countTwoFregeSizeBound
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hpow4) hpow4)

/-- **Unconditional exponential separation `AC⁰-Frege <_{exp} Frege` on the `MOD₂` Counting
Principle (`Count₂`)** [Ajtai1990], [BeameEtAl1996]: for every fixed alternation depth `d`, no
polynomially bounded function translates ordinary `Frege` refutations of `Count₂(2n + 1)` into
depth-`d` `Frege` refutations. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_countTwo (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L' ∧
        ⊥ ∈ L' ∧ (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨k, hfk⟩ := hf.comp polynomiallyBounded_countTwoFregeSizeBound
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hfk
  obtain ⟨n₁, hn₁⟩ := hfk
  obtain ⟨n₀, hn₀⟩ := exists_forall_pow_lt_symbolSize_of_countTwo_refutation d k
  let N := max n₀ n₁
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N (countTwoFregeSizeBound N)
    (exists_isProof_symbolSize_countTwo N)
  have hlb := hn₀ N (le_max_left ..) L' hL' hbot' hdep'
  have hub := hsz'.trans (hn₁ N (le_max_right ..))
  omega

end Cslib.Logic.PL.Frege
