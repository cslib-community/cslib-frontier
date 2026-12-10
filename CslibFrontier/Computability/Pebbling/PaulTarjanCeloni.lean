/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Pebbling.Map
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Factorial
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paul–Tarjan–Celoni tight `Ω(N / log₂ N)` black-pebbling lower bound

For every `k ≥ 8`, this module constructs a finite bounded-in-degree directed acyclic graph
`ptcSinkDAG k` on `N_k` vertices (`2 ^ (k + 8) ≤ N_k < 488 * k * 2 ^ k`) with maximum in-degree
at most `2` whose distinguished target vertex `ptcSink k` has no-sliding black pebbling price at
least `2 ^ (k - 8) > N_k / (124928 * log₂ N_k)` ([PaulTarjanCeloni1977]). Together with the
matching Hopcroft–Paul–Valiant upper bound `blackPebblingPrice G w ≤ 28 * N / log₂ N`
(`Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo`, [HopcroftPaulValiant1977]), this
establishes tightness of the `Θ(N / log₂ N)` black-pebbling bound for bounded-in-degree DAGs.

The construction builds:
1. **Self-contained linear-size in-degree-`≤ 2` superconcentrators (`≤ 108 * m` vertices):**
   probabilistic `(m, ⌊3 * m / 4⌋)`-concentrators of out-degree `12` ([Pinsker1973]) combined
   with Valiant's recursive superconcentrator construction ([Valiant1976]) and explicit binary
   fan-in trees (`1`-based heap binarization). All superconcentrator and binarization helpers are
   kept `private` to this module.
2. **Recursive Paul–Tarjan–Celoni DAG family `H(k)` and distinguished-target `ptcSinkDAG k`:**
   a base family `H(8)` (`65,536` vertices, with `256` inputs and `256` outputs), followed
   recursively by two disjoint copies of `H(k - 1)` connected via an intermediate Valiant
   superconcentrator `SC₁₂` from the outputs of the first copy to the inputs of the second,
   with degree-`16` bipartite `(m, 2m)`-expander fan-in trees (`E_in,1`, `E_in,2`) on the
   inputs and degree-`8` bipartite `(2m, m)`-expander fan-in trees (`E_out,1`, `E_out,2`) on
   the outputs, and capped for `k ≥ 8` by a `2 ^ k - 1`-vertex binary target tree (`ptcSinkDAG k`,
   giving `ptcSize 8 = 65791`).
3. **Zero-escape-clause interval-placement induction:**
   using this module's parameter choice `(14/256, 3/256, 42/256, 1/256)` (implementing the
   inductive method of [PaulTarjanCeloni1977]; cf. the textbook exposition in [Savage1998]), every
   trace on `H(k)` starting with `≤ 3 * 2 ^ (k - 8)` pebbles and placing `≥ 14 * 2 ^ (k - 8)`
   outputs admits a subinterval continuously holding `≥ 2 ^ (k - 8)` pebbles while placing
   `≥ 42 * 2 ^ (k - 8)` inputs (with the base concentration bound holding up to
   `6 * 2 ^ (k - 8)` initial pebbles).

## Scope

* All pebbling bounds use Nordström's no-sliding `BlackStep` model (`Cslib.Pebbling.BlackStep`,
  [Nordstrom2015Survey]). Under the sliding convention of [Savage1998], prices differ by at most
  `1`, so the asymptotic `Ω(N / log₂ N)` bound transfers immediately.
* `ptcSinkDAG k` proves the `Ω(N / log₂ N)` black pebbling lower bound along the infinite family
  of sizes `N_k = ptcSize k` (`k ≥ 8`) at the distinguished target vertex `ptcSink k` (root of the
  binary tree capping `H(k)`'s `2 ^ k` outputs), without padding with isolated vertices to every
  integer `n` or asserting uniqueness of sinks in `ptcSinkDAG k`.
* The superconcentrator layer is **non-explicit** (probabilistic concentrator choice from
  [Pinsker1973]) and all superconcentrator/binarization helpers are kept strictly `private` here to
  avoid overlapping any standalone explicit superconcentrator library work; `ptcSize 8 = 65791`
  is exact and independent of the choice of superconcentrators.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 1.1,
  Proposition 2.5, and Section 7 (pp. 51–52, remark on Paul–Tarjan–Celoni, Definition 7.2, and
  Proposition 7.3).
* [W. J. Paul, R. E. Tarjan, J. R. Celoni,
  *Space bounds for a game on graphs*][PaulTarjanCeloni1977].
* [M. S. Pinsker, *On the complexity of a concentrator*][Pinsker1973].
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998],
  Section 10.8 (Definition 10.8.1, Lemma 10.8.1, Lemma 10.8.3, and Theorem 10.8.1, pp. 484–488).
* [L. G. Valiant, *Graph-theoretic properties in computational complexity*][Valiant1976].
-/

public section

namespace Cslib.Pebbling

/-! ### 1. General binary fan-in tree binarization and avoiding paths -/

private inductive AvoidingPath {V : Type*} (G : Digraph V) (U : Finset V) : V → V → Prop where
  | here {u : V} (hu : u ∉ U) : AvoidingPath G U u u
  | step {u v w : V} (hu : u ∉ U) (huv : G.Adj u v) (hp : AvoidingPath G U v w) :
      AvoidingPath G U u w

private theorem AvoidingPath.trans {V : Type*} {G : Digraph V} {U : Finset V} {u v w : V}
    (h1 : AvoidingPath G U u v) (h2 : AvoidingPath G U v w) : AvoidingPath G U u w := by
  induction h1 with
  | here _ => exact h2
  | step hu huv _ ih => exact .step hu huv (ih h2)

private theorem AvoidingPath.source_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : u ∉ U := by
  cases hp <;> assumption

private theorem AvoidingPath.target_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : v ∉ U := by
  induction hp with
  | here hu => exact hu
  | step _ _ _ ih => exact ih

private theorem AvoidingPath.map {V W : Type*} {G : Digraph V} {H : Digraph W}
    {U : Finset V} {U' : Finset W} (f : V → W)
    (hAdj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hU : ∀ a, f a ∈ U' → a ∈ U) {u v : V} (hp : AvoidingPath G U u v) :
    AvoidingPath H U' (f u) (f v) := by
  induction hp with
  | here hu => exact .here fun hmem => hu (hU _ hmem)
  | step hu huv _ ih => exact .step (fun hmem => hu (hU _ hmem)) (hAdj _ _ huv) ih

/-- `1`-based heap child inside an `n`-leaf complete binary fan-in tree (`Fin (n - 1)` internal
nodes indexed `1 .. n - 1` via `h.1 + 1`, and `Fin n` leaves). -/
private def fanInChild (n : ℕ) (h : Fin (n - 1)) (b : Bool) : Fin (n - 1) ⊕ Fin n :=
  if hc : 2 * (h.val + 1) + (if b then 1 else 0) < n then
    .inl ⟨2 * (h.val + 1) + (if b then 1 else 0) - 1, by omega⟩
  else
    .inr ⟨2 * (h.val + 1) + (if b then 1 else 0) - n, by
      have := h.isLt
      split_ifs <;> omega⟩

private theorem fanInChild_inl_lt {n : ℕ} {h h' : Fin (n - 1)} {b : Bool}
    (heq : fanInChild n h b = .inl h') : h.val < h'.val := by
  dsimp only [fanInChild] at heq
  by_cases hc : 2 * (h.val + 1) + (if b then 1 else 0) < n
  · simp only [hc, ↓reduceDIte, Sum.inl.injEq] at heq
    rw [← heq]
    dsimp only
    omega
  · simp only [hc, ↓reduceDIte, reduceCtorEq] at heq

private theorem fanInChild_parent {n c : ℕ} (hc1 : 2 ≤ c) (hc2 : c < 2 * n) :
    let p : Fin (n - 1) := ⟨c / 2 - 1, by omega⟩
    let b : Bool := decide (c % 2 = 1)
    fanInChild n p b =
      if hc : c < n then .inl ⟨c - 1, by omega⟩ else .inr ⟨c - n, by omega⟩ := by
  intro p b
  dsimp only [fanInChild]
  have hval : 2 * (p.val + 1) + (if b then 1 else 0) = c := by
    dsimp only [p, b]
    cases Nat.mod_two_eq_zero_or_one c with
    | inl h0 => simp [h0]; omega
    | inr h1 => simp [h1]; omega
  simp only [hval]

private theorem fanInAvoiding_aux {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (match fanInChild n h b with | .inl h' => embedIn h' | .inr l => embedLeaf l)
        (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < 2 * n)
    (hleaf : ∀ hnot : ¬ c < n, embedLeaf ⟨c - n, by omega⟩ ∉ U) :
    AvoidingPath G U
      (if hc : c < n then embedIn ⟨c - 1, by omega⟩ else embedLeaf ⟨c - n, by omega⟩)
      (embedIn ⟨0, by omega⟩) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h1 : c = 1
    · subst h1
      have hlt : 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      exact .here (hU _)
    · have hc2' : 2 ≤ c := by omega
      have hpc : c / 2 < c := Nat.div_lt_self (by omega) (by decide)
      have hp_lt : c / 2 < n := by omega
      have ihp := ih (c / 2) hpc (by omega) (by omega) (fun hnot => absurd hp_lt hnot)
      simp only [hp_lt, ↓reduceDIte] at ihp
      let p : Fin (n - 1) := ⟨c / 2 - 1, by omega⟩
      let b : Bool := decide (c % 2 = 1)
      have hpar := fanInChild_parent (n := n) hc2' hc2
      have hadj := hstep p b
      rw [hpar] at hadj
      split_ifs with hc
      · simp only [hc, ↓reduceDIte] at hadj ⊢
        exact .step (hU _) hadj ihp
      · simp only [hc, ↓reduceDIte] at hadj ⊢
        exact .step (hleaf hc) hadj ihp

private theorem fanInAvoiding {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (match fanInChild n h b with | .inl h' => embedIn h' | .inr l => embedLeaf l)
        (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (l : Fin n) (hlU : embedLeaf l ∉ U) :
    AvoidingPath G U (embedLeaf l) (embedIn ⟨0, by omega⟩) := by
  have haux := fanInAvoiding_aux hn embedIn embedLeaf hstep hU (n + l.val)
    (by omega) (by have := l.isLt; omega) fun _ => by
      simpa only [Nat.add_sub_cancel_left, Fin.eta] using hlU
  have hnot : ¬ n + l.val < n := by omega
  simp only [hnot, ↓reduceDIte] at haux
  simpa only [Nat.add_sub_cancel_left, Fin.eta] using haux

/-! ### 2. Pinsker `(m, ⌊3 * m / 4⌋)`-concentrators and Valiant superconcentrators -/

private theorem choose_pred_mul_pow_le {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    r.choose (s - 1) * s ^ s ≤ (3 * r) ^ s := by
  have h1 : (s - 1).factorial * r.choose (s - 1) = r.descFactorial (s - 1) :=
    (Nat.descFactorial_eq_factorial_mul_choose r (s - 1)).symm
  have h2 : r.descFactorial (s - 1) ≤ r ^ (s - 1) := Nat.descFactorial_le_pow r (s - 1)
  have h3 := Nat.pow_self_le_three_pow_mul_factorial s
  have hs_fac : s.factorial = s * (s - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, Nat.factorial_succ, Nat.sub_add_cancel hs]
  have hmul : (r.choose (s - 1) * s ^ s) * (s - 1).factorial ≤
      (3 * r) ^ s * (s - 1).factorial := by
    calc (r.choose (s - 1) * s ^ s) * (s - 1).factorial
        = ((s - 1).factorial * r.choose (s - 1)) * s ^ s := by ring
      _ = r.descFactorial (s - 1) * s ^ s := by rw [h1]
      _ ≤ r ^ (s - 1) * (3 ^ s * s.factorial) := Nat.mul_le_mul h2 h3
      _ = r ^ (s - 1) * s * 3 ^ s * (s - 1).factorial := by rw [hs_fac]; ring
      _ ≤ r ^ (s - 1) * r * 3 ^ s * (s - 1).factorial := by gcongr
      _ = (3 * r) ^ s * (s - 1).factorial := by
          have hr : r ^ (s - 1) * r = r ^ s := by
            rw [← pow_succ, Nat.sub_add_cancel hs]
          rw [mul_pow, mul_comm (3 ^ s) (r ^ s), ← hr]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos (s - 1))

private def pinskerPolyCheck (m : ℕ) : Bool :=
  let r := 3 * m / 4
  (List.range (m / 2 + 1)).all fun s =>
    decide (s = 0 ∨ 36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2)

private theorem pinskerPolyCheck_small :
    (List.range 90).all (fun m => decide (m < 4) || pinskerPolyCheck m) = true := by
  decide

private theorem pinsker_poly_ineq {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2 := by
  intro r
  by_cases hm90 : m < 90
  · have hmem := List.all_eq_true.1 pinskerPolyCheck_small m (List.mem_range.2 hm90)
    have h4 : decide (m < 4) = false := decide_eq_false (by omega)
    rw [h4, Bool.false_or, pinskerPolyCheck] at hmem
    have hs_mem : s ∈ List.range (m / 2 + 1) := List.mem_range.2 (by omega)
    rcases of_decide_eq_true (List.all_eq_true.1 hmem s hs_mem) with h0 | hok
    · omega
    · exact hok
  · have hm_ge : 90 ≤ m := by omega
    have hr_ge : 89 * m ≤ 120 * r := by
      have hdiv : 3 * m - 3 ≤ 4 * r := by dsimp only [r]; omega
      omega
    have hs_le : 89 * s ≤ 60 * r := by omega
    have hconst : 36 * 120 * 60 ^ 10 ≤ 89 ^ 11 := by decide
    have hpow89 : 0 < 89 ^ 11 := by decide
    have hcore : 36 * m * s ^ 10 ≤ r ^ 11 := by
      have hmul : (36 * m * s ^ 10) * 89 ^ 11 ≤ r ^ 11 * 89 ^ 11 := by
        calc (36 * m * s ^ 10) * 89 ^ 11
            = 36 * (89 * m) * (89 * s) ^ 10 := by rw [mul_pow]; ring
          _ ≤ 36 * (120 * r) * (60 * r) ^ 10 := by gcongr
          _ = (36 * 120 * 60 ^ 10) * r ^ 11 := by rw [mul_pow]; ring
          _ ≤ 89 ^ 11 * r ^ 11 := Nat.mul_le_mul_right _ hconst
          _ = r ^ 11 * 89 ^ 11 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpow89
    calc 36 * m * r * (s - 1) ^ 12
        ≤ 36 * m * r * s ^ 12 := by gcongr; omega
      _ = (36 * m * s ^ 10) * (r * s ^ 2) := by ring
      _ ≤ r ^ 11 * (r * s ^ 2) := Nat.mul_le_mul_right _ hcore
      _ = r ^ 12 * s ^ 2 := by ring

private theorem pinsker_term_le {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s)) ≤ r ^ (12 * s) := by
  intro r
  have hsr : s ≤ r := by dsimp only [r]; omega
  have h1 := Nat.choose_mul_pow_le_three_mul_pow m s
  have h2 := choose_pred_mul_pow_le hs1 hsr
  have hpoly := pinsker_poly_ineq hm hs1 hsm
  have hs2pos : 0 < s ^ (2 * s) := pow_pos (by omega) (2 * s)
  have hmul :
      (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) * s ^ (2 * s) ≤
        r ^ (12 * s) * s ^ (2 * s) := by
    calc (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) * s ^ (2 * s)
        = 4 ^ s * (m.choose s * s ^ s) * (r.choose (s - 1) * s ^ s) *
            (s - 1) ^ (12 * s) := by
          rw [show 2 * s = s + s by omega, pow_add]; ring
      _ ≤ 4 ^ s * (3 * m) ^ s * (3 * r) ^ s * (s - 1) ^ (12 * s) := by gcongr
      _ = (36 * m * r * (s - 1) ^ 12) ^ s := by
          have h12 : ((s - 1) ^ 12) ^ s = (s - 1) ^ (12 * s) := by rw [← pow_mul, mul_comm]
          have h36 : (4 * (3 * m) * (3 * r) * (s - 1) ^ 12) ^ s =
              (36 * m * r * (s - 1) ^ 12) ^ s := by
            congr 1; ring
          rw [← h36, ← h12]
          simp only [mul_pow]
      _ ≤ (r ^ 12 * s ^ 2) ^ s := pow_le_pow_left₀ (Nat.zero_le _) hpoly s
      _ = r ^ (12 * s) * s ^ (2 * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right hmul hs2pos

/-- Exact cardinality of degree-`deg` bipartite maps `Fin L → Fin deg → Fin R` mapping every vertex
of `S ⊆ Fin L` into `T ⊆ Fin R`: `|T| ^ (deg * |S|) * R ^ (deg * (L - |S|))`. -/
private theorem card_maps_into_subset {L R deg : ℕ} (S : Finset (Fin L)) (T : Finset (Fin R)) :
    (open Classical in
      (Finset.univ.filter fun f : Fin L → Fin deg → Fin R =>
        ∀ u ∈ S, ∀ t : Fin deg, f u t ∈ T)).card =
      T.card ^ (deg * S.card) * R ^ (deg * (L - S.card)) := by
  classical
  let bad := Finset.univ.filter fun f : Fin L → Fin deg → Fin R => ∀ u ∈ S, ∀ t : Fin deg, f u t ∈ T
  let eqv : { h // h ∈ bad } ≃
      ((∀ _ : { u // u ∈ S }, Fin deg → { v // v ∈ T }) ×
        (∀ _ : { u // u ∉ S }, Fin deg → Fin R)) :=
    { toFun := fun ⟨h, hh⟩ =>
        (fun u t => ⟨h u.val t, (Finset.mem_filter.1 hh).2 u.val u.property t⟩,
          fun u t => h u.val t)
      invFun := fun p =>
        ⟨fun u t => if hu : u ∈ S then (p.1 ⟨u, hu⟩ t).val else p.2 ⟨u, hu⟩ t,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu t => by
            simp only [hu, ↓reduceDIte]
            exact (p.1 ⟨u, hu⟩ t).property⟩⟩
      left_inv := fun ⟨h, _⟩ => by
        ext u t
        by_cases hu : u ∈ S <;> simp [hu]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext u t <;> simp [u.property] }
  have hcard := Fintype.card_congr eqv
  rw [Fintype.card_coe bad] at hcard
  rw [hcard, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Fintype.card_subtype]
  have hflt : (Finset.univ.filter fun u : Fin L => u ∈ S) = S := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hTflt : (Finset.univ.filter fun v : Fin R => v ∈ T) = T := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcompl : (Finset.univ.filter fun u : Fin L => u ∉ S).card = L - S.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : Fin L => u ∈ S)
    simp only [Finset.card_univ, Fintype.card_fin, hflt] at this
    omega
  rw [hcompl, hflt, hTflt]
  simp only [← pow_mul]

private theorem exists_pinsker_concentrator {m : ℕ} (hm : 4 ≤ m) :
    ∃ h : Fin m → Fin 12 → Fin (3 * m / 4),
      ∀ S : Finset (Fin m), S.card ≤ m / 2 →
        ∃ g : {x // x ∈ S} → Fin (3 * m / 4),
          Function.Injective g ∧ ∀ x, ∃ t : Fin 12, h x.val t = g x := by
  classical
  let r := 3 * m / 4
  let Ω := Fin m → Fin 12 → Fin r
  let badPair (S : Finset (Fin m)) (T : Finset (Fin r)) : Finset Ω :=
    Finset.univ.filter fun h => ∀ u ∈ S, ∀ t : Fin 12, h u t ∈ T
  let badS (s : ℕ) : Finset Ω :=
    (Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard (s - 1)).biUnion fun p =>
      badPair p.1 p.2
  have hbadS_card : ∀ s : ℕ,
      (badS s).card ≤ m.choose s * r.choose (s - 1) *
        ((s - 1) ^ (12 * s) * r ^ (12 * (m - s))) := fun s => by
    calc (badS s).card
        ≤ ∑ p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard (s - 1),
            (badPair p.1 p.2).card := Finset.card_biUnion_le
      _ = ∑ p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard (s - 1),
            (s - 1) ^ (12 * s) * r ^ (12 * (m - s)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
          rw [card_maps_into_subset p.1 p.2, (Finset.mem_powersetCard.1 hp1).2,
            (Finset.mem_powersetCard.1 hp2).2]
      _ = m.choose s * r.choose (s - 1) * ((s - 1) ^ (12 * s) * r ^ (12 * (m - s))) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_powersetCard,
            Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]
  let allBad : Finset Ω := (Finset.Ico 1 (m / 2 + 1)).biUnion badS
  have hM_pos : 0 < r ^ (12 * m) := pow_pos (by dsimp only [r]; omega) (12 * m)
  have hterm : ∀ s ∈ Finset.Ico 1 (m / 2 + 1), 4 ^ s * (badS s).card ≤ r ^ (12 * m) :=
    fun s hs => by
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
    have hsm : 2 * s ≤ m := by have := (Finset.mem_Ico.1 hs).2; omega
    have ht := pinsker_term_le hm hs1 hsm
    dsimp only at ht
    calc 4 ^ s * (badS s).card
        ≤ 4 ^ s * (m.choose s * r.choose (s - 1) * ((s - 1) ^ (12 * s) * r ^ (12 * (m - s)))) :=
          Nat.mul_le_mul_left _ (hbadS_card s)
      _ = (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) *
            r ^ (12 * (m - s)) := by ring
      _ ≤ r ^ (12 * s) * r ^ (12 * (m - s)) := Nat.mul_le_mul_right _ ht
      _ = r ^ (12 * m) := by rw [← pow_add]; congr 1; omega
  have hallBad_lt : allBad.card < (Finset.univ : Finset Ω).card := by
    have hcard_univ : (Finset.univ : Finset Ω).card = r ^ (12 * m) := by
      simp only [Ω, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hcard_univ]
    exact Finset.card_biUnion_le.trans_lt
      (Nat.sum_Ico_lt_of_four_pow_mul_le (m / 2) _ hM_pos _ hterm)
  obtain ⟨h, _, hh_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨h, fun S hS => ?_⟩
  let nbr : Finset (Fin m) → Finset (Fin r) := fun A =>
    A.biUnion fun u => Finset.univ.image (h u)
  have hHall : ∀ A ⊆ S, A.card ≤ (nbr A).card := fun A hAS => by
    by_cases hAe : A.card = 0
    · simp [hAe]
    · have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.2 hAe
      have hAm : A.card ≤ m / 2 := (Finset.card_le_card hAS).trans hS
      by_contra hlt
      obtain ⟨T, hsubT, hcardT⟩ :=
        Finset.exists_superset_card_eq (by omega : (nbr A).card ≤ A.card - 1)
          (by rw [Fintype.card_fin]; dsimp only [r]; omega)
      have hh_badPair : h ∈ badPair A T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu t =>
        hsubT (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)⟩
      have hh_badS : h ∈ badS A.card := Finset.mem_biUnion.2 ⟨(A, T),
        Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩,
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcardT⟩⟩, hh_badPair⟩
      exact hh_not (Finset.mem_biUnion.2 ⟨A.card, Finset.mem_Ico.2 ⟨hA1, by omega⟩, hh_badS⟩)
  have hHall' : ∀ A : Finset ↥S,
      A.card ≤ (A.biUnion fun x => Finset.univ.image (h x.val)).card := fun A => by
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hsub : A.image Subtype.val ⊆ S := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
      exact x.property
    have hbi : A.biUnion (fun x : ↥S => Finset.univ.image (h x.val)) =
        nbr (A.image Subtype.val) := by
      ext y; simp [nbr]
    rw [hbi, ← hcard]
    exact hHall (A.image Subtype.val) hsub
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : ↥S => Finset.univ.image (h x.val))).1 hHall'
  exact ⟨g, hginj, fun x => let ⟨t, _, ht⟩ := Finset.mem_image.1 (hgmem x); ⟨t, ht⟩⟩

/-! ### 3. Valiant recursive binarized superconcentrators (`C_SC = 108`) -/

private theorem ncard_pred_le_of_filter_le {V : Type*} [Fintype V] {p : V → Prop}
    [DecidablePred p] {k : ℕ} (h : (Finset.univ.filter p).card ≤ k) :
    {u | p u}.ncard ≤ k := by
  have hset : (Finset.univ.filter p : Set V) = {u | p u} := by ext u; simp
  rw [← hset, Set.ncard_coe_finset]
  exact h

private theorem ncard_subset_pair_le {V : Type*} {s : Set V} {a b : V}
    (h : s ⊆ {a, b}) : s.ncard ≤ 2 := by
  have hfin : ({a, b} : Set V).Finite := Set.Finite.insert a (Set.finite_singleton b)
  exact (Set.ncard_le_ncard h hfin).trans
    ((Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]))

private structure SCData (m : ℕ) where
  nV : ℕ
  hm2 : 2 * m ≤ nV
  nV_le : nV ≤ 108 * m
  adj : Fin nV → Fin nV → Prop
  wf : WellFounded adj
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  in_src : ∀ i : Fin m, ∀ u, ¬ adj u ⟨i.val, by omega⟩
  sc_prop : ∀ (U : Finset (Fin nV)) (X Y : Finset (Fin m)),
    U.card < X.card → X.card ≤ Y.card →
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨adj⟩ U ⟨x.val, by have := x.isLt; omega⟩ ⟨m + y.val, by have := y.isLt; omega⟩

private def finTripleEquiv (a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c ≃ Fin (a + b + c) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr (.inl j) => ⟨a + j.val, by omega⟩
    | .inr (.inr k) => ⟨a + b + k.val, by omega⟩
  invFun v :=
    if h1 : v.val < a then .inl ⟨v.val, h1⟩
    else if h2 : v.val < a + b then .inr (.inl ⟨v.val - a, by omega⟩)
    else .inr (.inr ⟨v.val - (a + b), by have := v.isLt; omega⟩)
  left_inv x := by
    rcases x with i | j | k
    · simp [i.isLt]
    · have h1 : ¬ a + j.val < a := by omega
      have h2 : a + j.val < a + b := by have := j.isLt; omega
      simp [h1, h2]
    · have h1 : ¬ a + b + k.val < a := by omega
      have h2 : ¬ a + b + k.val < a + b := by omega
      simp [h1, h2]
  right_inv v := by
    by_cases h1 : v.val < a
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : v.val < a + b
      · simp only [h1, h2, ↓reduceDIte]
        ext; dsimp only; omega
      · simp only [h1, h2, ↓reduceDIte]
        ext; dsimp only; omega

/-- Base bipartite `K_{m, m}` binarized superconcentrator for `1 ≤ m < 8`. -/
private inductive SCBaseV (m : ℕ) : Type
  | inV (i : Fin m)
  | tree (b : Fin m) (h : Fin (m - 1))
  | outV (b : Fin m)
  deriving DecidableEq

private def scBaseEquiv (m : ℕ) :
    SCBaseV m ≃ Fin (m + m + m * (m - 1)) :=
  let e1 : SCBaseV m ≃ Fin m ⊕ Fin m ⊕ (Fin m × Fin (m - 1)) :=
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .tree b h => .inr (.inr (b, h))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (b, h)) => .tree b h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv)).trans
    (finTripleEquiv m m (m * (m - 1))))

private instance (m : ℕ) : Fintype (SCBaseV m) :=
  Fintype.ofEquiv _ (scBaseEquiv m).symm

private def scBaseAdj (m : ℕ) : SCBaseV m → SCBaseV m → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = match fanInChild m h bit with
      | .inl h' => .tree b h'
      | .inr l => .inV l
  | u, .outV b =>
      if hm : 2 ≤ m then u = .tree b ⟨0, by omega⟩
      else ∃ l : Fin m, u = .inV l

private def scBaseRank (m : ℕ) : SCBaseV m → ℕ
  | .inV _ => 0
  | .tree _ h => m - h.val
  | .outV _ => m + 1

private theorem wf_scBaseAdj (m : ℕ) : WellFounded (scBaseAdj m) := by
  refine Subrelation.wf (r := InvImage (· < ·) (scBaseRank m)) (fun {u v} huv => ?_)
    (InvImage.wf (scBaseRank m) Nat.lt_wfRel.wf)
  cases v with
  | inV _ => exact False.elim huv
  | tree b h =>
    rcases huv with ⟨bit, rfl⟩
    dsimp only [InvImage, fanInChild]
    by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < m
    · simp only [hc, ↓reduceDIte, scBaseRank]
      have h2 := h.isLt
      omega
    · simp only [hc, ↓reduceDIte, scBaseRank]
      have h2 := h.isLt
      omega
  | outV b =>
    by_cases hm : 2 ≤ m
    · simp only [scBaseAdj, hm, ↓reduceDIte] at huv
      subst huv
      dsimp only [InvImage, scBaseRank]
      omega
    · simp only [scBaseAdj, hm, ↓reduceDIte] at huv
      rcases huv with ⟨l, rfl⟩
      dsimp only [InvImage, scBaseRank]
      omega

private theorem AvoidingPath.map_equiv {V W : Type*} [DecidableEq V] {r : V → V → Prop}
    (e : V ≃ W) {U : Finset W} {u v : V}
    (hp : AvoidingPath ⟨r⟩ (U.image e.symm) u v) :
    AvoidingPath ⟨fun a b => r (e.symm a) (e.symm b)⟩ U (e u) (e v) :=
  AvoidingPath.map e (H := ⟨fun a b => r (e.symm a) (e.symm b)⟩) (U := U.image e.symm) (U' := U)
    (fun _ _ hab => by simpa only [Equiv.symm_apply_apply] using hab)
    (fun a ha => Finset.mem_image.2 ⟨e a, ha, e.symm_apply_apply a⟩) hp

private theorem card_le_filter_not_mem_add {α β : Type*} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → β) (hf : Function.Injective f) :
    S.card ≤ (S.filter fun x => f x ∉ U).card + U.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x ∈ U)
  have hinj : (S.filter fun x => f x ∈ U).card ≤ U.card :=
    Finset.card_le_card_of_injOn f (fun _ hx => (Finset.mem_filter.1 hx).2)
      fun _ _ _ _ h => hf h
  calc S.card = (S.filter fun x => f x ∉ U).card + (S.filter fun x => f x ∈ U).card := by
        rw [Nat.add_comm, hsplit]
    _ ≤ (S.filter fun x => f x ∉ U).card + U.card := Nat.add_le_add_left hinj _

private theorem card_filter_exists_le {α γ : Type*} {β : α → Type*}
    (S : Finset α) (U : Finset γ) (f : ∀ a, β a → γ)
    [DecidablePred fun a => ∃ b, f a b ∈ U]
    (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂) :
    (S.filter fun a => ∃ b, f a b ∈ U).card ≤ U.card := by
  let T := S.filter fun a => ∃ b, f a b ∈ U
  classical
  let g : T → γ := fun a => f a.val (Classical.choose (Finset.mem_filter.1 a.property).2)
  have hinj : Function.Injective g := fun _ _ h => Subtype.ext (hf _ _ _ _ h)
  have hsub : Finset.univ.image g ⊆ U := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
    exact Classical.choose_spec (Finset.mem_filter.1 a.property).2
  calc T.card = Fintype.card T := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ U.card := Finset.card_le_card hsub

private theorem scBase_indeg_le (m : ℕ) (v : Fin (m + m + m * (m - 1))) :
    {u | scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)}.ncard ≤ 2 := by
  classical
  let e := scBaseEquiv m
  refine ncard_pred_le_of_filter_le ?_
  have hcard : (Finset.univ.filter fun u => scBaseAdj m (e.symm u) (e.symm v)).card =
      (Finset.univ.filter fun u : SCBaseV m => scBaseAdj m u (e.symm v)).card := by
    refine Finset.card_bij (fun u _ => e.symm u)
      (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun u hu => ⟨e u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hu).2⟩, by simp⟩)
  rw [hcard]
  cases e.symm v with
  | inV i =>
    have hempty : (Finset.univ.filter fun u : SCBaseV m => scBaseAdj m u (.inV i)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun u hu => (Finset.mem_filter.1 hu).2
    simp [hempty]
  | tree b h =>
    let c0 : SCBaseV m :=
      match fanInChild m h false with | .inl h' => .tree b h' | .inr l => .inV l
    let c1 : SCBaseV m :=
      match fanInChild m h true with | .inl h' => .tree b h' | .inr l => .inV l
    have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.tree b h)) ⊆ {c0, c1} := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨bit, rfl⟩
      cases bit <;> simp [c0, c1]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  | outV b =>
    by_cases hm : 2 ≤ m
    · have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.outV b)) ⊆
          {.tree b ⟨0, by omega⟩} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, scBaseAdj, hm, ↓reduceDIte] at hu
        subst hu
        simp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.outV b)) ⊆
          {.inV ⟨0, b.pos⟩} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, scBaseAdj, hm, ↓reduceDIte] at hu
        rcases hu with ⟨l, rfl⟩
        have hl0 : l = ⟨0, b.pos⟩ := Fin.ext (by have := l.isLt; omega)
        simp [hl0]
      exact (Finset.card_le_card hsub).trans (by simp)

private theorem scBase_exists_clean_out {m : ℕ} (U' : Finset (SCBaseV m)) (Y : Finset (Fin m))
    (hUY : U'.card < Y.card) :
    ∃ y ∈ Y, .outV y ∉ U' ∧ ∀ h, .tree y h ∉ U' := by
  classical
  let badY : Finset (Fin m) := Y.filter fun b => .outV b ∈ U' ∨ ∃ h, .tree b h ∈ U'
  let pick : Fin m → SCBaseV m := fun b =>
    if h0 : .outV b ∈ U' then .outV b
    else if h1 : ∃ h, .tree b h ∈ U' then .tree b (Classical.choose h1)
    else .outV b
  have hbadY : badY.card ≤ U'.card := by
    refine Finset.card_le_card_of_injOn pick (fun b hb => ?_) (fun b₁ _ b₂ _ heq => ?_)
    · rcases (Finset.mem_filter.1 hb).2 with h0 | h1
      · simp [pick, h0]
      · by_cases h0 : .outV b ∈ U'
        · simp [pick, h0]
        · simp only [pick, h0, ↓reduceDIte, h1]
          exact Classical.choose_spec h1
    · dsimp only [pick] at heq
      split_ifs at heq <;> cases heq <;> rfl
  by_contra hnone
  push Not at hnone
  have hsub : Y ⊆ badY := fun y hy => by
    refine Finset.mem_filter.2 ⟨hy, ?_⟩
    by_cases ho : .outV y ∈ U'
    · exact .inl ho
    · exact .inr (hnone y hy ho)
  have := (Finset.card_le_card hsub).trans hbadY
  omega

private theorem scBase_sc_prop {m : ℕ} (U : Finset (Fin (m + m + m * (m - 1))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  let e := scBaseEquiv m
  let U' : Finset (SCBaseV m) := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hX_le := card_le_filter_not_mem_add X U' SCBaseV.inV fun _ _ h => by cases h; rfl
  have hX_pos : 0 < (X.filter fun x => .inV x ∉ U').card := by omega
  obtain ⟨x, hxF⟩ := Finset.card_pos.1 hX_pos
  obtain ⟨hxX, hxU⟩ := Finset.mem_filter.1 hxF
  obtain ⟨y, hyY, hyOut, hyTree⟩ := scBase_exists_clean_out U' Y (by omega)
  have hpath : AvoidingPath ⟨scBaseAdj m⟩ U' (.inV x) (.outV y) := by
    by_cases hm2 : 2 ≤ m
    · have htr := fanInAvoiding (G := ⟨scBaseAdj m⟩) hm2
        (fun h => .tree y h) (fun l => .inV l) (fun h bit => ⟨bit, rfl⟩) hyTree x hxU
      have hlast : AvoidingPath ⟨scBaseAdj m⟩ U' (.tree y ⟨0, by omega⟩) (.outV y) :=
        .step (hyTree _) (by simp [scBaseAdj, hm2]) (.here hyOut)
      exact htr.trans hlast
    · exact .step hxU (by simp [scBaseAdj, hm2]) (.here hyOut)
  refine ⟨x, hxX, y, hyY, ?_⟩
  have hmapped := AvoidingPath.map_equiv e hpath
  have h1 : e (.inV x) = ⟨x.val, by omega⟩ := rfl
  have h2 : e (.outV y) = ⟨m + y.val, by omega⟩ := rfl
  simpa only [h1, h2] using hmapped

private def scBase (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m < 8) : SCData m :=
  let e := scBaseEquiv m
  let nV := m + m + m * (m - 1)
  have he_in : ∀ i : Fin m, e.symm ⟨i.val, by omega⟩ = .inV i := fun i => by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    rfl
  { nV := nV
    hm2 := by dsimp only [nV]; omega
    nV_le := by
      dsimp only [nV]
      have h7 : m - 1 ≤ 7 := by omega
      nlinarith
    adj := fun u v => scBaseAdj m (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scBaseAdj m)
    indeg_le := scBase_indeg_le m
    in_src := fun i u hadj => by
      rw [he_in i] at hadj
      exact hadj
    sc_prop := scBase_sc_prop }

private def leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) (j : Fin r) : ℕ :=
  Fintype.card {p : Fin m × Fin 12 // hL p.1 p.2 = j}

private theorem sum_leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) :
    ∑ j : Fin r, leftDeg hL j = 12 * m := by
  let eqv : ((j : Fin r) × {p : Fin m × Fin 12 // hL p.1 p.2 = j}) ≃ Fin m × Fin 12 :=
    { toFun := fun ⟨_, p, _⟩ => p
      invFun := fun p => ⟨hL p.1 p.2, p, rfl⟩
      left_inv := fun ⟨j, p, hp⟩ => by subst hp; rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  simpa only [leftDeg, mul_comm] using hc

private inductive SCStepV (m r nMid : ℕ) (deg : Fin r → ℕ) : Type
  | inV (i : Fin m)
  | outV (b : Fin m)
  | leftTree (p : (j : Fin r) × Fin (deg j - 1))
  | mid (v : Fin nMid)
  | rightTree (b : Fin m) (h : Fin 11)
  deriving DecidableEq

private noncomputable def scStepEquiv (m r nMid : ℕ) (deg : Fin r → ℕ) :
    SCStepV m r nMid deg ≃
      Fin (m + m + ((∑ j : Fin r, (deg j - 1)) + nMid + m * 11)) :=
  let L := (j : Fin r) × Fin (deg j - 1)
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  have hcardL : Fintype.card L = ∑ j : Fin r, (deg j - 1) := by
    simp [L, Fintype.card_sigma, Fintype.card_fin]
  let e1 : SCStepV m r nMid deg ≃
      Fin m ⊕ Fin m ⊕ (Fin (∑ j : Fin r, (deg j - 1)) ⊕ Fin nMid ⊕ Fin (m * 11)) :=
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .leftTree p => .inr (.inr (.inl ((eL.trans (Equiv.cast (congrArg Fin hcardL))) p)))
        | .mid v => .inr (.inr (.inr (.inl v)))
        | .rightTree b h => .inr (.inr (.inr (.inr (finProdFinEquiv (b, h)))))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (.inl p)) =>
            .leftTree ((eL.trans (Equiv.cast (congrArg Fin hcardL))).symm p)
        | .inr (.inr (.inr (.inl v))) => .mid v
        | .inr (.inr (.inr (.inr bh))) =>
            .rightTree (finProdFinEquiv.symm bh).1 (finProdFinEquiv.symm bh).2
      left_inv := fun x => by
        cases x with
        | inV _ => rfl
        | outV _ => rfl
        | leftTree p => exact congrArg SCStepV.leftTree (Equiv.symm_apply_apply _ p)
        | mid _ => rfl
        | rightTree b h => simp
      right_inv := fun x => by
        rcases x with i | b | p | v | bh
        · rfl
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Equiv.apply_symm_apply _ p)
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
            (finProdFinEquiv.apply_symm_apply bh) }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finTripleEquiv _ nMid (m * 11)))).trans (finTripleEquiv m m _))

private noncomputable instance (m r nMid : ℕ) (deg : Fin r → ℕ) :
    Fintype (SCStepV m r nMid deg) :=
  Fintype.ofEquiv _ (scStepEquiv m r nMid deg).symm

private noncomputable def scStepLeftSrc {m r : ℕ} (hL : Fin m → Fin 12 → Fin r)
    (j : Fin r) (l : Fin (leftDeg hL j)) : Fin m :=
  ((Fintype.equivFin {p : Fin m × Fin 12 // hL p.1 p.2 = j}).symm l).val.1

private noncomputable def scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) :
    SCStepV m (3 * m / 4) sub.nV (leftDeg hL) →
      SCStepV m (3 * m / 4) sub.nV (leftDeg hL) → Prop
  | _, .inV _ => False
  | u, .leftTree ⟨j, h⟩ =>
      ∃ bit : Bool, u = match fanInChild (leftDeg hL j) h bit with
        | .inl h' => .leftTree ⟨j, h'⟩
        | .inr l => .inV (scStepLeftSrc hL j l)
  | u, .mid w =>
      (∃ u' : Fin sub.nV, u = .mid u' ∧ sub.adj u' w) ∨
      (∃ hw : w.val < 3 * m / 4,
        let j : Fin (3 * m / 4) := ⟨w.val, hw⟩
        if hd : 2 ≤ leftDeg hL j then u = .leftTree ⟨j, ⟨0, by omega⟩⟩
        else if hd1 : leftDeg hL j = 1 then u = .inV (scStepLeftSrc hL j ⟨0, by omega⟩)
        else False)
  | u, .rightTree b h =>
      ∃ bit : Bool, u = match fanInChild 12 h bit with
        | .inl h' => .rightTree b h'
        | .inr t =>
            .mid ⟨3 * m / 4 + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩
  | u, .outV b => u = .inV b ∨ u = .rightTree b ⟨0, by decide⟩

private def scStepKind {m r nMid : ℕ} {deg : Fin r → ℕ} : SCStepV m r nMid deg → Fin 5
  | .inV _ => 0
  | .outV _ => 1
  | .leftTree _ => 2
  | .mid _ => 3
  | .rightTree _ _ => 4

private theorem scStep_partition_card {m r nMid : ℕ} {deg : Fin r → ℕ}
    (U' : Finset (SCStepV m r nMid deg)) :
    (U'.filter fun v => scStepKind v = 0).card +
    (U'.filter fun v => scStepKind v = 1).card +
    (U'.filter fun v => scStepKind v = 2).card +
    (U'.filter fun v => scStepKind v = 3).card +
    (U'.filter fun v => scStepKind v = 4).card = U'.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := scStepKind) (s := U')
    (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Fin.sum_univ_five] at h
  exact h.symm

private theorem acc_scStepAdj_left {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (j : Fin (3 * m / 4)) :
    ∀ (k : ℕ) (h : Fin (leftDeg hL j - 1)), leftDeg hL j - (h.val + 1) ≤ k →
      Acc (scStepAdj sub hL hR) (.leftTree ⟨j, h⟩)
  | 0, h, hk => False.elim (by have := h.isLt; omega)
  | k + 1, h, hk => ⟨_, fun u hu => by
      rcases hu with ⟨bit, rfl⟩
      dsimp only [fanInChild]
      by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < leftDeg hL j
      · simp only [hc, ↓reduceDIte]
        exact acc_scStepAdj_left sub hL hR j k ⟨_, by omega⟩ (by dsimp only; omega)
      · simp only [hc, ↓reduceDIte]
        exact ⟨_, fun _ h' => False.elim h'⟩⟩

private theorem acc_scStepAdj_mid {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (w : Fin sub.nV) :
    Acc (scStepAdj sub hL hR) (.mid w) := by
  induction w using sub.wf.induction with
  | _ w ih =>
    refine ⟨_, fun u hu => ?_⟩
    rcases hu with ⟨u', rfl, hu'⟩ | ⟨hw, hu'⟩
    · exact ih u' hu'
    · dsimp only at hu'
      split_ifs at hu' with hd hd1
      · subst hu'
        exact acc_scStepAdj_left sub hL hR ⟨w.val, hw⟩ (leftDeg hL ⟨w.val, hw⟩)
          ⟨0, by omega⟩ (by omega)
      · subst hu'
        exact ⟨_, fun _ h' => False.elim h'⟩

private theorem acc_scStepAdj_right {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (b : Fin m) :
    ∀ (k : ℕ) (h : Fin 11), 11 - h.val ≤ k →
      Acc (scStepAdj sub hL hR) (.rightTree b h)
  | 0, h, hk => False.elim (by have := h.isLt; omega)
  | k + 1, h, hk => ⟨_, fun u hu => by
      rcases hu with ⟨bit, rfl⟩
      dsimp only [fanInChild]
      by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < 12
      · simp only [hc, ↓reduceDIte]
        exact acc_scStepAdj_right sub hL hR b k ⟨_, by omega⟩ (by dsimp only; omega)
      · simp only [hc, ↓reduceDIte]
        exact acc_scStepAdj_mid sub hL hR _⟩

private theorem wf_scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) :
    WellFounded (scStepAdj sub hL hR) := by
  refine ⟨fun v => ?_⟩
  cases v with
  | inV _ => exact ⟨_, fun _ h => False.elim h⟩
  | leftTree p => exact acc_scStepAdj_left sub hL hR p.1 (leftDeg hL p.1) p.2 (by omega)
  | mid w => exact acc_scStepAdj_mid sub hL hR w
  | rightTree b h => exact acc_scStepAdj_right sub hL hR b 11 h (by omega)
  | outV b =>
    refine ⟨_, fun u hu => ?_⟩
    rcases hu with rfl | rfl
    · exact ⟨_, fun _ h => False.elim h⟩
    · exact acc_scStepAdj_right sub hL hR b 11 ⟨0, by decide⟩ (by decide)

private theorem indeg_scStepAdj_mid {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (w : Fin sub.nV) :
    {u | scStepAdj sub hL hR u (.mid w)}.ncard ≤ 2 := by
  let r := 3 * m / 4
  by_cases hw : w.val < r
  · let j : Fin r := ⟨w.val, hw⟩
    have hw_eq : (⟨j.val, by have := sub.hm2; omega⟩ : Fin sub.nV) = w := Fin.ext rfl
    have hsrc : ∀ u', ¬ sub.adj u' w := fun u' h => by
      rw [← hw_eq] at h
      exact sub.in_src j u' h
    by_cases hd : 2 ≤ leftDeg hL j
    · refine ncard_subset_pair_le (a := .leftTree ⟨j, ⟨0, by omega⟩⟩)
        (b := .leftTree ⟨j, ⟨0, by omega⟩⟩) fun u hu => ?_
      rcases hu with ⟨u', _, h⟩ | ⟨hw', h⟩
      · exact absurd h (hsrc u')
      · have hdj : 2 ≤ leftDeg hL ⟨w.val, hw'⟩ := hd
        simp only [hdj, ↓reduceDIte] at h
        exact Or.inl h
    · by_cases hd1 : leftDeg hL j = 1
      · refine ncard_subset_pair_le (a := .inV (scStepLeftSrc hL j ⟨0, by omega⟩))
          (b := .inV (scStepLeftSrc hL j ⟨0, by omega⟩)) fun u hu => ?_
        rcases hu with ⟨u', _, h⟩ | ⟨hw', h⟩
        · exact absurd h (hsrc u')
        · have hdj2 : ¬ 2 ≤ 1 := by decide
          have hdj1 : leftDeg hL ⟨w.val, hw'⟩ = 1 := hd1
          simp only [hdj1, hdj2, ↓reduceDIte] at h
          exact Or.inl h
      · have hempty : ({u | scStepAdj sub hL hR u (.mid w)} :
            Set (SCStepV m r sub.nV (leftDeg hL))) = ∅ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro (⟨u', _, h⟩ | ⟨hw', h⟩)
          · exact hsrc u' h
          · have hdj : ¬ 2 ≤ leftDeg hL ⟨w.val, hw'⟩ := hd
            have hdj1 : leftDeg hL ⟨w.val, hw'⟩ ≠ 1 := hd1
            simp only [hdj, hdj1, ↓reduceDIte] at h
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
  · have hsub : ({u | scStepAdj sub hL hR u (.mid w)} :
        Set (SCStepV m r sub.nV (leftDeg hL))) ⊆
        SCStepV.mid '' {u' | sub.adj u' w} := by
      intro u hu
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨hw', _⟩
      · exact ⟨u', hu', rfl⟩
      · exact absurd hw' hw
    have hfin : (SCStepV.mid '' {u' : Fin sub.nV | sub.adj u' w} :
        Set (SCStepV m r sub.nV (leftDeg hL))).Finite :=
      Set.Finite.image _ (Set.toFinite _)
    refine (Set.ncard_le_ncard hsub hfin).trans ?_
    rw [Set.ncard_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    exact sub.indeg_le w

private theorem indeg_scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (v : Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    {u | scStepAdj sub hL hR (e.symm u) (e.symm v)}.ncard ≤ 2 := by
  intro e
  let r := 3 * m / 4
  let V := SCStepV m r sub.nV (leftDeg hL)
  have himg : e.symm '' {u | scStepAdj sub hL hR (e.symm u) (e.symm v)} =
      {u | scStepAdj sub hL hR u (e.symm v)} := by
    ext u
    refine ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨e u, ?_, e.symm_apply_apply u⟩⟩
    change scStepAdj sub hL hR (e.symm (e u)) (e.symm v)
    rw [e.symm_apply_apply]
    exact hu
  rw [← Set.ncard_image_of_injective _ e.symm.injective, himg]
  cases e.symm v with
  | inV i =>
    have hempty : ({u | scStepAdj sub hL hR u (.inV i)} : Set V) = ∅ := by
      ext u; simp only [scStepAdj, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  | leftTree p =>
    rcases p with ⟨j, h⟩
    let c0 : V := match fanInChild (leftDeg hL j) h false with
      | .inl h' => .leftTree ⟨j, h'⟩ | .inr l => .inV (scStepLeftSrc hL j l)
    let c1 : V := match fanInChild (leftDeg hL j) h true with
      | .inl h' => .leftTree ⟨j, h'⟩ | .inr l => .inV (scStepLeftSrc hL j l)
    refine ncard_subset_pair_le (a := c0) (b := c1) fun u hu => ?_
    rcases hu with ⟨bit, rfl⟩
    cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl
  | mid w => exact indeg_scStepAdj_mid sub hL hR w
  | rightTree b h =>
    let c0 : V := match fanInChild 12 h false with
      | .inl h' => .rightTree b h'
      | .inr t => .mid ⟨r + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩
    let c1 : V := match fanInChild 12 h true with
      | .inl h' => .rightTree b h'
      | .inr t => .mid ⟨r + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩
    refine ncard_subset_pair_le (a := c0) (b := c1) fun u hu => ?_
    rcases hu with ⟨bit, rfl⟩
    cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl
  | outV b =>
    refine ncard_subset_pair_le (a := .inV b) (b := .rightTree b ⟨0, by decide⟩) fun _ hu => hu

private theorem scStep_leftAvoidingPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {a : Fin m} {tL : Fin 12} {j0 : Fin (3 * m / 4)} (hj0 : hL a tL = j0)
    (ha_notU : .inV a ∉ U')
    (htreeL : ∀ h : Fin (leftDeg hL j0 - 1), .leftTree ⟨j0, h⟩ ∉ U')
    (hmid0 : .mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩ ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a)
      (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
  let idx : {p : Fin m × Fin 12 // hL p.1 p.2 = j0} := ⟨(a, tL), hj0⟩
  let l : Fin (leftDeg hL j0) := Fintype.equivFin _ idx
  have hl_src : scStepLeftSrc hL j0 l = a := by
    dsimp only [scStepLeftSrc, l]
    rw [Equiv.symm_apply_apply]
  have hdeg_pos : 1 ≤ leftDeg hL j0 := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  by_cases hd2 : 2 ≤ leftDeg hL j0
  · have hp1 := fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) hd2
      (fun h => .leftTree ⟨j0, h⟩) (fun k => .inV (scStepLeftSrc hL j0 k))
      (fun h bit => by
        dsimp only [scStepAdj]
        refine ⟨bit, ?_⟩
        cases fanInChild (leftDeg hL j0) h bit <;> rfl)
      htreeL l (hl_src.symm ▸ ha_notU)
    rw [hl_src] at hp1
    have hadj_last : scStepAdj sub hL hR (.leftTree ⟨j0, ⟨0, by omega⟩⟩)
        (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
      refine Or.inr ⟨j0.isLt, ?_⟩
      change (if hd : 2 ≤ leftDeg hL j0 then _ else _)
      simp only [hd2, ↓reduceDIte]
    exact hp1.trans (.step (htreeL _) hadj_last (.here hmid0))
  · have hd1 : leftDeg hL j0 = 1 := by omega
    have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by have := l.isLt; omega)
    have hadj_one : scStepAdj sub hL hR (.inV a)
        (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
      refine Or.inr ⟨j0.isLt, ?_⟩
      change (if hd : 2 ≤ leftDeg hL j0 then _ else if hd1' : leftDeg hL j0 = 1 then _ else _)
      have hd2' : ¬ 2 ≤ 1 := by decide
      simp only [hd1, Fin.eta, ↓reduceDIte, hd2']
      exact congrArg SCStepV.inV (hl_src.symm.trans (congrArg (scStepLeftSrc hL j0) hl0))
    exact .step ha_notU hadj_one (.here hmid0)

private theorem scStep_rightAvoidingPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {b : Fin m} {tR : Fin 12} {j1 : Fin (3 * m / 4)} (hj1 : hR b tR = j1)
    (hb_notU : .outV b ∉ U')
    (htreeR : ∀ h : Fin 11, .rightTree b h ∉ U')
    (hmid1 : .mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩ ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩) (.outV b) := by
  let r := 3 * m / 4
  have hpR := fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) (by decide : 2 ≤ 12)
    (fun h => .rightTree b h)
    (fun t => .mid ⟨r + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩)
    (fun h bit => by
      dsimp only [scStepAdj]
      refine ⟨bit, ?_⟩
      cases fanInChild 12 h bit <;> rfl) htreeR tR
    (by simpa only [hj1] using hmid1)
  have hpR' : AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨r + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩)
      (.rightTree b ⟨0, by decide⟩) := by
    simpa only [hj1] using hpR
  exact hpR'.trans (.step (htreeR _) (by dsimp only [scStepAdj]; exact Or.inr rfl) (.here hb_notU))

private theorem scStep_lift_midPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {U_mid : Finset (Fin sub.nV)} (hU_mid : ∀ w, .mid w ∈ U' → w ∈ U_mid)
    {j0 j1 : Fin (3 * m / 4)}
    (hmidPath : AvoidingPath ⟨sub.adj⟩ U_mid
      ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩
      ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩)
    {a b : Fin m} {tL tR : Fin 12} (hj0 : hL a tL = j0) (hj1 : hR b tR = j1)
    (ha_notU : .inV a ∉ U') (hb_notU : .outV b ∉ U')
    (htreeL : ∀ h : Fin (leftDeg hL j0 - 1), .leftTree ⟨j0, h⟩ ∉ U')
    (htreeR : ∀ h : Fin 11, .rightTree b h ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a) (.outV b) := by
  have hmidPath' : AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩)
      (.mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩) :=
    AvoidingPath.map SCStepV.mid (H := ⟨scStepAdj sub hL hR⟩) (U := U_mid) (U' := U')
      (fun u _ hab => Or.inl ⟨u, rfl, hab⟩) hU_mid hmidPath
  have hleft := scStep_leftAvoidingPath sub hL hR U' hj0 ha_notU htreeL hmidPath'.source_notMem
  have hright := scStep_rightAvoidingPath sub hL hR U' hj1 hb_notU htreeR hmidPath'.target_notMem
  exact (hleft.trans hmidPath').trans hright

private theorem scStep_sc_prop_routed {m : ℕ} (sub : SCData (3 * m / 4))
    {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    {U' U_L U_midV U_R : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL))}
    (hU_L : ∀ j h, .leftTree ⟨j, h⟩ ∈ U' → .leftTree ⟨j, h⟩ ∈ U_L)
    (hU_midV : ∀ w, .mid w ∈ U' → .mid w ∈ U_midV)
    (hU_R : ∀ b h, .rightTree b h ∈ U' → .rightTree b h ∈ U_R)
    {X₁ Y₁ : Finset (Fin m)} (hdisj : Disjoint X₁ Y₁)
    (hX₁_clean : ∀ x ∈ X₁, .inV x ∉ U') (hY₁_clean : ∀ y ∈ Y₁, .outV y ∉ U')
    (hs_gt : U_L.card + U_midV.card + U_R.card < min X₁.card Y₁.card) :
    ∃ x ∈ X₁, ∃ y ∈ Y₁, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
  classical
  let r := 3 * m / 4
  have hsum_XY : X₁.card + Y₁.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq (min_le_left X₁.card Y₁.card)
  obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq (min_le_right X₁.card Y₁.card)
  obtain ⟨gL, hgL_inj, hgL_mem⟩ := hhL A (by omega)
  obtain ⟨gR, hgR_inj, hgR_mem⟩ := hhR B (by omega)
  let A' : Finset (Fin r) := Finset.univ.image gL
  have hA'_card : A'.card = min X₁.card Y₁.card := by
    rw [Finset.card_image_of_injective _ hgL_inj, Finset.card_univ, Fintype.card_coe, hAcard]
  let badL : Finset (Fin r) := A'.filter fun j => ∃ h, .leftTree ⟨j, h⟩ ∈ U_L
  have hbadL_card : badL.card ≤ U_L.card :=
    card_filter_exists_le A' U_L (fun j h => .leftTree ⟨j, h⟩) fun _ _ _ _ h => by cases h; rfl
  let badB : Finset (Fin m) := B.filter fun b => ∃ h, .rightTree b h ∈ U_R
  have hbadB_card : badB.card ≤ U_R.card :=
    card_filter_exists_le B U_R (fun b h => .rightTree b h) fun _ _ _ _ h => by cases h; rfl
  let Agood := A' \ badL
  let Bgood := B \ badB
  let B' : Finset (Fin r) :=
    Finset.univ.image fun b : {x // x ∈ Bgood} => gR ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩
  have hB'_card : B'.card = Bgood.card := by
    refine (Finset.card_image_of_injective (s := Finset.univ)
      (f := fun b : {x // x ∈ Bgood} => gR ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩)
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥B → Fin m) (hgR_inj h))).trans ?_
    simp
  let U_mid : Finset (Fin sub.nV) := Finset.univ.filter fun w => .mid w ∈ U_midV
  have hU_mid_card : U_mid.card ≤ U_midV.card :=
    Finset.card_le_card_of_injOn (fun w => .mid w) (fun _ hw => (Finset.mem_filter.1 hw).2)
      fun _ _ _ _ h => by cases h; rfl
  have hs'_gt : U_mid.card < min Agood.card B'.card := by
    have hAg : Agood.card + badL.card = A'.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A')
    have hBg : Bgood.card + badB.card = B.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B)
    refine lt_min (Nat.lt_of_add_lt_add_right (n := badL.card) ?_)
      (hB'_card ▸ Nat.lt_of_add_lt_add_right (n := badB.card) ?_)
    · exact ((Nat.add_le_add hU_mid_card hbadL_card).trans
        ((Nat.add_comm _ _).le.trans (Nat.le_add_right _ _))).trans_lt
        (hs_gt.trans_eq (hA'_card.symm.trans hAg.symm))
    · exact ((Nat.add_le_add hU_mid_card hbadB_card).trans
        (Nat.add_le_add_right (Nat.le_add_left _ _) _)).trans_lt
        (hs_gt.trans_eq (hBcard.symm.trans hBg.symm))
  obtain ⟨A'', hAA'', hA''card⟩ := Finset.exists_subset_card_eq (min_le_left Agood.card B'.card)
  obtain ⟨B'', hBB'', hB''card⟩ := Finset.exists_subset_card_eq (min_le_right Agood.card B'.card)
  obtain ⟨j0, hj0, j1, hj1, hmidPath⟩ :=
    sub.sc_prop U_mid A'' B'' (hA''card.symm ▸ hs'_gt) (le_of_eq (hA''card.trans hB''card.symm))
  obtain ⟨aSub, _, hj0_eq⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 (hAA'' hj0)).1
  obtain ⟨tL, htL⟩ := hgL_mem aSub
  obtain ⟨bSub, _, hj1_eq⟩ := Finset.mem_image.1 (hBB'' hj1)
  have hb_B : bSub.val ∈ B := (Finset.mem_sdiff.1 bSub.property).1
  obtain ⟨tR, htR⟩ := hgR_mem ⟨bSub.val, hb_B⟩
  exact ⟨aSub.val, hAX aSub.property, bSub.val, hBY hb_B, scStep_lift_midPath sub hL hR U'
    (fun _ hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hU_midV _ hw⟩)
    hmidPath (htL.trans hj0_eq) (htR.trans hj1_eq)
    (hX₁_clean aSub.val (hAX aSub.property)) (hY₁_clean bSub.val (hBY hb_B))
    (fun h hm => (Finset.mem_sdiff.1 (hAA'' hj0)).2
      (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hAA'' hj0)).1, h, hU_L _ _ hm⟩))
    (fun h hm => (Finset.mem_sdiff.1 bSub.property).2
      (Finset.mem_filter.2 ⟨hb_B, h, hU_R _ _ hm⟩))⟩

private theorem scStep_sc_prop {m : ℕ} (sub : SCData (3 * m / 4))
    {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    (U : Finset (Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  intro e
  let U' := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hU_sum := scStep_partition_card U'
  let U_in := U'.filter fun v => scStepKind v = 0
  let U_out := U'.filter fun v => scStepKind v = 1
  let X₁ := X.filter fun x => .inV x ∉ U'
  let Y₁ := Y.filter fun y => .outV y ∉ U'
  have hX₁_eq : X₁ = X.filter fun x => .inV x ∉ U_in := by
    ext x; simp only [X₁, U_in, Finset.mem_filter]; simp [scStepKind]
  have hY₁_eq : Y₁ = Y.filter fun y => .outV y ∉ U_out := by
    ext y; simp only [Y₁, U_out, Finset.mem_filter]; simp [scStepKind]
  have hX₁_card : X.card ≤ X₁.card + (U'.filter fun v => scStepKind v = 0).card :=
    hX₁_eq ▸ card_le_filter_not_mem_add X U_in .inV fun _ _ h => by cases h; rfl
  have hY₁_card : Y.card ≤ Y₁.card + (U'.filter fun v => scStepKind v = 1).card :=
    hY₁_eq ▸ card_le_filter_not_mem_add Y U_out .outV fun _ _ h => by cases h; rfl
  have hraw : ∃ x ∈ X, ∃ y ∈ Y, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
    by_cases hhit : ∃ i, i ∈ X₁ ∧ i ∈ Y₁
    · obtain ⟨i, hiX, hiY⟩ := hhit
      exact ⟨i, (Finset.mem_filter.1 hiX).1, i, (Finset.mem_filter.1 hiY).1,
        .step (Finset.mem_filter.1 hiX).2 (show scStepAdj sub hL hR (.inV i) (.outV i) from
          Or.inl rfl) (.here (Finset.mem_filter.1 hiY).2)⟩
    · have hdisj : Disjoint X₁ Y₁ := Finset.disjoint_left.2 fun i hx hy => hhit ⟨i, hx, hy⟩
      obtain ⟨x, hx, y, hy, hp⟩ := scStep_sc_prop_routed sub hhL hhR
        (U' := U') (U_L := U'.filter fun v => scStepKind v = 2)
        (U_midV := U'.filter fun v => scStepKind v = 3)
        (U_R := U'.filter fun v => scStepKind v = 4)
        (fun _ _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        (fun _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        (fun _ _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        hdisj (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
        (by omega)
      exact ⟨x, (Finset.mem_filter.1 hx).1, y, (Finset.mem_filter.1 hy).1, hp⟩
  obtain ⟨x, hxX, y, hyY, hpath⟩ := hraw
  have hmapped := AvoidingPath.map_equiv e hpath
  have h1 : e (.inV x) = ⟨x.val, by omega⟩ := rfl
  have h2 : e (.outV y) = ⟨m + y.val, by omega⟩ := rfl
  rw [h1, h2] at hmapped
  exact ⟨x, hxX, y, hyY, hmapped⟩

private noncomputable def scStep {m : ℕ} (hm8 : 8 ≤ m) (sub : SCData (3 * m / 4)) :
    SCData m :=
  let r := 3 * m / 4
  have hr4 : 4 ≤ m := by omega
  let exL := exists_pinsker_concentrator hr4
  let hL := Classical.choose exL
  let exR := exists_pinsker_concentrator hr4
  let hR := Classical.choose exR
  let deg : Fin r → ℕ := leftDeg hL
  let e := scStepEquiv m r sub.nV deg
  let nV := m + m + ((∑ j : Fin r, (deg j - 1)) + sub.nV + m * 11)
  have he_in : ∀ i : Fin m, e.symm ⟨i.val, by omega⟩ = .inV i := fun i => by
    apply e.injective; simp only [Equiv.apply_symm_apply]; rfl
  { nV := nV
    hm2 := by dsimp only [nV]; omega
    nV_le := by
      have hsum : ∑ j : Fin r, (deg j - 1) ≤ 12 * m := by
        calc ∑ j : Fin r, (deg j - 1) ≤ ∑ j : Fin r, deg j :=
              Finset.sum_le_sum fun j _ => Nat.sub_le _ _
          _ = 12 * m := sum_leftDeg hL
      have hsub := sub.nV_le
      dsimp only [nV, r] at *
      omega
    adj := fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scStepAdj sub hL hR)
    indeg_le := indeg_scStepAdj sub hL hR
    in_src := fun i u hadj => by
      rw [he_in i] at hadj
      exact hadj
    sc_prop := scStep_sc_prop sub (Classical.choose_spec exL) (Classical.choose_spec exR) }

private noncomputable def valiantSCData (m : ℕ) (hm : 1 ≤ m) : SCData m :=
  if hm8 : m < 8 then scBase m hm hm8
  else scStep (by omega) (valiantSCData (3 * m / 4) (by omega))
termination_by m

/-! ### 4. Bipartite expanders and pebbling-trace interval machinery -/

private lemma choose_pred_le_choose {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n + 1) :
    Nat.choose n (k - 1) ≤ Nat.choose n k := by
  have hrec := Nat.choose_succ_right_eq n (k - 1)
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc] at hrec
  have hle : k * Nat.choose n (k - 1) ≤ k * Nat.choose n k := by
    calc k * Nat.choose n (k - 1)
        ≤ (n - (k - 1)) * Nat.choose n (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = Nat.choose n (k - 1) * (n - (k - 1)) := Nat.mul_comm _ _
      _ = Nat.choose n k * k := hrec.symm
      _ = k * Nat.choose n k := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma exists_bipartite_expander (L R deg s t : ℕ) (hs : s ≤ L) (ht : 1 ≤ t) (htR : t ≤ R)
    (hineq : Nat.choose L s * Nat.choose R (t - 1) * (t - 1) ^ (deg * s) < R ^ (deg * s)) :
    ∃ f : Fin L → Fin deg → Fin R,
      ∀ S : Finset (Fin L), s ≤ S.card →
        t ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  classical
  let Ω := Fin L → Fin deg → Fin R
  have hRpos : 0 < R := by omega
  let badPair (S : Finset (Fin L)) (T : Finset (Fin R)) : Finset Ω :=
    Finset.univ.filter fun f => ∀ x ∈ S, ∀ b : Fin deg, f x b ∈ T
  let allBad : Finset Ω :=
    (Finset.univ.powersetCard s).biUnion fun S =>
      (Finset.univ.powersetCard (t - 1)).biUnion fun T => badPair S T
  have hallBad_card : allBad.card < (Finset.univ : Finset Ω).card := by
    have h1 : allBad.card ≤
        ∑ S ∈ Finset.univ.powersetCard s,
          ∑ T ∈ Finset.univ.powersetCard (t - 1), (badPair S T).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have h2 : ∑ S ∈ Finset.univ.powersetCard s,
          ∑ T ∈ Finset.univ.powersetCard (t - 1), (badPair S T).card ≤
        Nat.choose L s * Nat.choose R (t - 1) * ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) := by
      have hterm : ∀ S ∈ Finset.univ.powersetCard s,
          ∑ T ∈ Finset.univ.powersetCard (t - 1), (badPair S T).card =
            Nat.choose R (t - 1) * ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) := fun S hS => by
        have hSc : S.card = s := (Finset.mem_powersetCard.1 hS).2
        calc ∑ T ∈ Finset.univ.powersetCard (t - 1), (badPair S T).card
            = ∑ _T ∈ Finset.univ.powersetCard (t - 1),
                ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) :=
              Finset.sum_congr rfl fun T hT => by
                rw [card_maps_into_subset S T, hSc, (Finset.mem_powersetCard.1 hT).2]
          _ = Nat.choose R (t - 1) * ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) := by
              simp [Finset.card_powersetCard, Fintype.card_fin]
      calc ∑ S ∈ Finset.univ.powersetCard s,
              ∑ T ∈ Finset.univ.powersetCard (t - 1), (badPair S T).card
          ≤ ∑ _S ∈ Finset.univ.powersetCard s,
              (Nat.choose R (t - 1) * ((t - 1) ^ (deg * s) * R ^ (deg * (L - s)))) :=
            Finset.sum_le_sum fun S hS => le_of_eq (hterm S hS)
        _ = Nat.choose L s * Nat.choose R (t - 1) *
              ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) := by
            simp [Finset.card_powersetCard, Fintype.card_fin, mul_assoc]
    have h3 : Nat.choose L s * Nat.choose R (t - 1) *
          ((t - 1) ^ (deg * s) * R ^ (deg * (L - s))) <
        R ^ (deg * s) * R ^ (deg * (L - s)) := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hineq (pow_pos hRpos _)
    have h4 : R ^ (deg * s) * R ^ (deg * (L - s)) = (Finset.univ : Finset Ω).card := by
      have hcardΩ : (Finset.univ : Finset Ω).card = R ^ (deg * L) := by
        simp [Ω, ← pow_mul]
      rw [hcardΩ, ← pow_add, ← mul_add, show s + (L - s) = L by omega]
    omega
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_card
  refine ⟨f, fun S hSc => ?_⟩
  by_contra hlt
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hSc
  have hle_S' : (S'.biUnion fun x => Finset.univ.image (f x)).card ≤ t - 1 :=
    (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hS'sub)).trans (by omega)
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_superset_card_eq hle_S' (by simp [Fintype.card_fin]; omega)
  apply hf_not
  refine Finset.mem_biUnion.2 ⟨S', Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS'card⟩,
    Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx b => hTsub ?_⟩⟩⟩
  exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩⟩

private lemma bipartite_expander_ineq {L0 R0 deg s0 t0 p : ℕ}
    (hp : 1 ≤ p) (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (htR : 2 * t0 ≤ R0)
    (hbase : (3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0) <
      s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) :
    Nat.choose (L0 * p) (s0 * p) * Nat.choose (R0 * p) (t0 * p - 1) *
        (t0 * p - 1) ^ (deg * (s0 * p)) <
      (R0 * p) ^ (deg * (s0 * p)) := by
  set s := s0 * p
  set t := t0 * p
  have hs_pos : 0 < s := Nat.mul_pos hs0 hp
  have ht_pos : 0 < t := Nat.mul_pos ht0 hp
  have h1 : Nat.choose (L0 * p) s * s ^ s ≤ (3 * (L0 * p)) ^ s :=
    Nat.choose_mul_pow_le_three_mul_pow _ _
  have h2 : Nat.choose (R0 * p) (t - 1) ≤ Nat.choose (R0 * p) t :=
    choose_pred_le_choose ht_pos (by change 2 * (t0 * p) ≤ R0 * p + 1; nlinarith)
  have h3 : Nat.choose (R0 * p) t * t ^ t ≤ (3 * (R0 * p)) ^ t :=
    Nat.choose_mul_pow_le_three_mul_pow _ _
  have h4 : (t - 1) ^ (deg * s) ≤ t ^ (deg * s) := Nat.pow_le_pow_left (by omega) _
  have hLHS : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
      (s ^ s * t ^ t) ≤
      ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
        (p ^ s * p ^ t * p ^ (deg * s)) := by
    calc Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
          (s ^ s * t ^ t)
        ≤ (Nat.choose (L0 * p) s * s ^ s) * (Nat.choose (R0 * p) t * t ^ t) * t ^ (deg * s) := by
          have h23 : Nat.choose (R0 * p) (t - 1) * t ^ t ≤ Nat.choose (R0 * p) t * t ^ t :=
            Nat.mul_le_mul_right _ h2
          calc _ = (Nat.choose (L0 * p) s * s ^ s) *
                (Nat.choose (R0 * p) (t - 1) * t ^ t) * (t - 1) ^ (deg * s) := by ring
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h23) h4
      _ ≤ (3 * (L0 * p)) ^ s * (3 * (R0 * p)) ^ t * t ^ (deg * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h3) le_rfl
      _ = ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
            (p ^ s * p ^ t * p ^ (deg * s)) := by
          simp only [s, t]
          rw [show 3 * (L0 * p) = (3 * L0) * p by ring,
              show 3 * (R0 * p) = (3 * R0) * p by ring,
              mul_pow, mul_pow, mul_pow]
          simp only [Nat.mul_assoc]
          ring
  have hpow_lt : ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p <
      (s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) ^ p :=
    Nat.pow_lt_pow_left hbase (by omega)
  have hRHS : (s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) ^ p * (p ^ s * p ^ t * p ^ (deg * s)) =
      (R0 * p) ^ (deg * s) * (s ^ s * t ^ t) := by
    simp only [s, t]
    rw [mul_pow, mul_pow, mul_pow]
    simp only [Nat.mul_assoc]
    ring
  have hpos_p : 0 < p ^ s * p ^ t * p ^ (deg * s) := by positivity
  have hstrict := Nat.mul_lt_mul_of_pos_right hpow_lt hpos_p
  have hfin : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
      (s ^ s * t ^ t) < (R0 * p) ^ (deg * s) * (s ^ s * t ^ t) :=
    lt_of_le_of_lt hLHS (hRHS ▸ hstrict)
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma exists_in_expander_base (b2 b3 b5 : ℕ)
    (hb2 : b2 = 2) (hb3 : b3 = 3) (hb5 : b5 = 5) :
    (b3 * b2 ^ 8) ^ 20 * (b3 * b2 ^ 9) ^ 96 * (b3 * b2 ^ 5) ^ (16 * 20) <
      (b5 * b2 ^ 2) ^ 20 * (b3 * b2 ^ 5) ^ 96 * (b2 ^ 9) ^ (16 * 20) := by
  have hb5pos : 1 ≤ b5 ^ 20 := by rw [hb5]; exact Nat.one_le_pow _ _ (by decide)
  have hbpos : 0 < b3 ^ 96 * b2 ^ 2624 := by rw [hb3, hb2]; positivity
  have hb2pos : 0 < b2 := by omega
  have hb2_gt1 : 1 < b2 := by omega
  have h3 : b3 ^ 340 < b2 ^ 544 := by
    have h243 : b3 ^ 5 < b2 ^ 8 := by rw [hb3, hb2]; decide
    calc b3 ^ 340 = (b3 ^ 5) ^ 68 := by ring
      _ < (b2 ^ 8) ^ 68 := Nat.pow_lt_pow_left h243 (by omega)
      _ = b2 ^ 544 := by ring
  have hpow : b3 ^ 340 < b2 ^ 776 := by
    have h232 : 1 < b2 ^ 232 := calc
      (1 : ℕ) < b2 := hb2_gt1
      _ = b2 ^ 1 := (pow_one _).symm
      _ ≤ b2 ^ 232 := Nat.pow_le_pow_right hb2pos (by decide)
    calc b3 ^ 340 < b2 ^ 544 := h3
      _ = b2 ^ 544 * 1 := by ring
      _ < b2 ^ 544 * b2 ^ 232 := Nat.mul_lt_mul_of_pos_left h232 (pow_pos hb2pos _)
      _ = b2 ^ 776 := by ring
  calc (b3 * b2 ^ 8) ^ 20 * (b3 * b2 ^ 9) ^ 96 * (b3 * b2 ^ 5) ^ (16 * 20)
      = b3 ^ 340 * (b3 ^ 96 * b2 ^ 2624) := by ring
    _ < b2 ^ 776 * (b3 ^ 96 * b2 ^ 2624) := Nat.mul_lt_mul_of_pos_right hpow hbpos
    _ = b3 ^ 96 * b2 ^ 3400 * 1 := by ring
    _ ≤ b3 ^ 96 * b2 ^ 3400 * b5 ^ 20 := Nat.mul_le_mul_left _ hb5pos
    _ = (b5 * b2 ^ 2) ^ 20 * (b3 * b2 ^ 5) ^ 96 * (b2 ^ 9) ^ (16 * 20) := by ring

private lemma exists_in_expander (d : ℕ) :
    ∃ f : Fin (256 * 2 ^ d) → Fin 16 → Fin (512 * 2 ^ d),
      ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
        96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbase : (3 * 256) ^ 20 * (3 * 512) ^ 96 * 96 ^ (16 * 20) <
      20 ^ 20 * 96 ^ 96 * 512 ^ (16 * 20) := by
    simpa only [show (256 : ℕ) = 2 ^ 8 by decide, show (512 : ℕ) = 2 ^ 9 by decide,
      show (96 : ℕ) = 3 * 2 ^ 5 by decide, show (20 : ℕ) = 5 * 2 ^ 2 by decide] using
      exists_in_expander_base 2 3 5 rfl rfl rfl
  have hineq := bipartite_expander_ineq hp (by decide) (by decide) (by decide) hbase
  exact exists_bipartite_expander _ _ 16 _ _ (by omega) (by omega) (by omega) hineq

private lemma exists_out_expander_base (b2 b3 b13 : ℕ)
    (hb2 : b2 = 2) (hb13 : b13 = 13)
    (hpow : b3 ^ 34 * b13 ^ 38 < b2 ^ 218) :
    (b3 * b2 ^ 9) ^ 8 * (b3 * b2 ^ 8) ^ 26 * (b13 * b2) ^ (8 * 8) <
      (b2 ^ 3) ^ 8 * (b13 * b2) ^ 26 * (b2 ^ 8) ^ (8 * 8) := by
  have hbpos : 0 < b13 ^ 26 * b2 ^ 344 := by rw [hb2, hb13]; positivity
  calc (b3 * b2 ^ 9) ^ 8 * (b3 * b2 ^ 8) ^ 26 * (b13 * b2) ^ (8 * 8)
      = (b3 ^ 34 * b13 ^ 38) * (b13 ^ 26 * b2 ^ 344) := by ring
    _ < b2 ^ 218 * (b13 ^ 26 * b2 ^ 344) := Nat.mul_lt_mul_of_pos_right hpow hbpos
    _ = (b2 ^ 3) ^ 8 * (b13 * b2) ^ 26 * (b2 ^ 8) ^ (8 * 8) := by ring

private lemma exists_out_expander (d : ℕ) :
    ∃ f : Fin (512 * 2 ^ d) → Fin 8 → Fin (256 * 2 ^ d),
      ∀ S : Finset (Fin (512 * 2 ^ d)), 8 * 2 ^ d ≤ S.card →
        26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbase : (3 * 512) ^ 8 * (3 * 256) ^ 26 * 26 ^ (8 * 8) <
      8 ^ 8 * 26 ^ 26 * 256 ^ (8 * 8) := by
    have h3 : 3 ^ 34 < 2 ^ 57 := by
      have h27 : 3 ^ 3 < 2 ^ 5 := by decide
      calc 3 ^ 34 = 3 * (3 ^ 3) ^ 11 := by ring
        _ ≤ 4 * (3 ^ 3) ^ 11 := Nat.mul_le_mul_right _ (by omega)
        _ < 4 * (2 ^ 5) ^ 11 := Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left h27 (by omega)) (by decide)
        _ = 2 ^ 57 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have h13 : 13 ^ 38 < 2 ^ 152 := by
      have hlt : 13 < 2 ^ 4 := by decide
      calc 13 ^ 38 < (2 ^ 4) ^ 38 := Nat.pow_lt_pow_left hlt (by omega)
        _ = 2 ^ 152 := by rw [← pow_mul]
    have hmul : 3 ^ 34 * 13 ^ 38 < 2 ^ 218 := by
      calc 3 ^ 34 * 13 ^ 38 < 2 ^ 57 * 13 ^ 38 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        _ < 2 ^ 57 * 2 ^ 152 := Nat.mul_lt_mul_of_pos_left h13 (by positivity)
        _ = 2 ^ 209 := by rw [← pow_add]
        _ < 2 ^ 218 := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa only [show (256 : ℕ) = 2 ^ 8 by decide, show (512 : ℕ) = 2 ^ 9 by decide,
      show (26 : ℕ) = 13 * 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide] using
      exists_out_expander_base 2 3 13 rfl rfl hmul
  have hineq := bipartite_expander_ineq hp (by decide) (by decide) (by decide) hbase
  exact exists_bipartite_expander _ _ 8 _ _ (by omega) (by omega) (by omega) hineq

private structure PebblingTrace {V : Type*} [DecidableEq V] (G : Digraph V) where
  len : ℕ
  cfg : ℕ → Finset V
  move : ℕ → Move V
  step_spec : ∀ t < len, BlackStep G (cfg t) (move t) (cfg (t + 1))

private lemma PebblingTrace.ofMTr {V : Type*} [DecidableEq V] [Nonempty V]
    {G : Digraph V} {s : ℕ} {c0 c_end : Finset V} {ms : List (Move V)}
    (hc0 : c0.card ≤ s) (h : (blackPebbleGame G s).MTr c0 ms c_end) :
    ∃ tr : PebblingTrace G, tr.len = ms.length ∧ tr.cfg 0 = c0 ∧ tr.cfg tr.len = c_end ∧
      ∀ t ≤ tr.len, (tr.cfg t).card ≤ s := by
  induction h with
  | @refl c =>
    refine ⟨⟨0, fun _ => c, fun _ => .remove (Classical.arbitrary V),
      fun _ h0 => absurd h0 (by omega)⟩, rfl, rfl, rfl, fun t ht => ?_⟩
    dsimp only at ht
    obtain rfl : t = 0 := by omega
    exact hc0
  | @stepL c1 m c2 ms' c3 htr _ ih =>
    obtain ⟨hstep, hc2⟩ := htr
    obtain ⟨tr, hlen, h0, hend, hcard⟩ := ih hc2
    refine ⟨⟨tr.len + 1,
      fun t => match t with | 0 => c1 | t + 1 => tr.cfg t,
      fun t => match t with | 0 => m | t + 1 => tr.move t,
      fun t ht => ?_⟩, ?_, rfl, ?_, fun t ht => ?_⟩
    · rcases t with _ | t
      · simpa only [h0] using hstep
      · exact tr.step_spec t (by omega)
    · simp [hlen]
    · exact hend
    · rcases t with _ | t
      · exact hc0
      · dsimp only at ht
        exact hcard t (by omega)

private def IsPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) (v : V) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ tr.move t = .place v

private lemma isPlaced_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {v : V}
    (ha : a' ≤ a) (hb : b ≤ b') (hv : IsPlaced tr a b v) : IsPlaced tr a' b' v := by
  obtain ⟨t, ht1, ht2, hm⟩ := hv
  exact ⟨t, by omega, by omega, hm⟩

private lemma isPlaced_split {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a m b : ℕ} {v : V} (hv : IsPlaced tr a b v) :
    IsPlaced tr a m v ∨ IsPlaced tr m b v := by
  obtain ⟨t, ht1, ht2, hm⟩ := hv
  by_cases htm : t < m
  · exact Or.inl ⟨t, ht1, htm, hm⟩
  · exact Or.inr ⟨t, by omega, ht2, hm⟩

private noncomputable def placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) : Finset (Fin L) :=
  open Classical in Finset.univ.filter fun i : Fin L => IsPlaced tr a b (f i)

private lemma mem_placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) (i : Fin L) :
    i ∈ placedSet tr a b f ↔ IsPlaced tr a b (f i) := by
  classical simp [placedSet]

private lemma placedSet_self {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a : ℕ) {L : ℕ} (f : Fin L → V) :
    placedSet tr a a f = ∅ := by
  ext i; rw [mem_placedSet]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨t, ht1, ht2, _⟩; omega

private lemma placedSet_card_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {L : ℕ} (f : Fin L → V)
    (ha : a' ≤ a) (hb : b ≤ b') :
    (placedSet tr a b f).card ≤ (placedSet tr a' b' f).card := by
  refine Finset.card_le_card fun i hi => ?_
  rw [mem_placedSet] at hi ⊢
  exact isPlaced_mono tr ha hb hi

private lemma placedSet_card_split {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a m b : ℕ) {L : ℕ} (f : Fin L → V) :
    (placedSet tr a b f).card ≤ (placedSet tr a m f).card + (placedSet tr m b f).card := by
  calc (placedSet tr a b f).card
      ≤ (placedSet tr a m f ∪ placedSet tr m b f).card := Finset.card_le_card fun i hi => by
          rw [Finset.mem_union, mem_placedSet, mem_placedSet]
          rw [mem_placedSet] at hi
          exact isPlaced_split tr hi
    _ ≤ (placedSet tr a m f).card + (placedSet tr m b f).card := Finset.card_union_le _ _

private lemma mem_cfg_or_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} :
    ∀ k a, a + k ≤ tr.len → v ∈ tr.cfg (a + k) → v ∈ tr.cfg a ∨ IsPlaced tr a (a + k) v
  | 0, a, _, hv => Or.inl hv
  | k + 1, a, hlen, hv => by
    have hstep := tr.step_spec (a + k) (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega] at hv ⊢
    cases hm : tr.move (a + k) with
    | place w =>
      rw [hm] at hstep
      generalize hcfg : tr.cfg (a + k + 1) = c' at hv hstep
      cases hstep with
      | place =>
        rcases Finset.mem_insert.1 hv with rfl | hv_prev
        · exact Or.inr ⟨a + k, by omega, by omega, hm⟩
        · rcases mem_cfg_or_isPlaced tr k a (by omega) hv_prev with h0 | hp
          · exact Or.inl h0
          · exact Or.inr (isPlaced_mono tr le_rfl (by omega) hp)
    | remove w =>
      rw [hm] at hstep
      generalize hcfg : tr.cfg (a + k + 1) = c' at hv hstep
      cases hstep with
      | remove =>
        have hv_prev : v ∈ tr.cfg (a + k) := (Finset.mem_erase.1 hv).2
        rcases mem_cfg_or_isPlaced tr k a (by omega) hv_prev with h0 | hp
        · exact Or.inl h0
        · exact Or.inr (isPlaced_mono tr le_rfl (by omega) hp)

private lemma mem_cfg_or_isPlaced_le {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} {a b : ℕ}
    (hab : a ≤ b) (hblen : b ≤ tr.len) (hv : v ∈ tr.cfg b) :
    v ∈ tr.cfg a ∨ IsPlaced tr a b v := by
  have hb : b = a + (b - a) := by omega
  rw [hb] at hv ⊢
  exact mem_cfg_or_isPlaced tr (b - a) a (by omega) hv

private lemma exists_first_lt {f : ℕ → ℕ} {a b K : ℕ} (hab : a ≤ b)
    (hex : ∃ t, a ≤ t ∧ t ≤ b ∧ f t < K) :
    ∃ t_first, a ≤ t_first ∧ t_first ≤ b ∧ f t_first < K ∧
      ∀ t, a ≤ t → t < t_first → K ≤ f t := by
  induction hlen : b - a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : f a < K
    · exact ⟨a, le_rfl, hab, ha, fun t h1 h2 => absurd h2 (by omega)⟩
    · have haK : K ≤ f a := by omega
      obtain ⟨t, ht1, ht2, hft⟩ := hex
      have hne : t ≠ a := fun h => ha (h ▸ hft)
      have ha1 : a + 1 ≤ b := by omega
      obtain ⟨t_f, h1, h2, h3, h4⟩ := ih (b - (a + 1)) (by omega) ha1 ⟨t, by omega, ht2, hft⟩ rfl
      refine ⟨t_f, by omega, h2, h3, fun u hu1 hu2 => ?_⟩
      by_cases hua : u = a
      · exact hua ▸ haK
      · exact h4 u (by omega) hu2

private lemma exists_last_lt {f : ℕ → ℕ} {a b K : ℕ} (hab : a ≤ b) (ha : f a < K) :
    ∃ t_last, a ≤ t_last ∧ t_last ≤ b ∧ f t_last < K ∧
      ∀ t, t_last < t → t ≤ b → K ≤ f t := by
  induction hlen : b - a using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases hbt : f b < K
    · exact ⟨b, hab, le_rfl, hbt, fun t ht1 ht2 => absurd ht1 (by omega)⟩
    · have hK : K ≤ f b := by omega
      have hba_ne : b ≠ a := fun h => hbt (h ▸ ha)
      have hba : a ≤ b - 1 := by omega
      obtain ⟨t_l, h1, h2, h3, h4⟩ := ih (b - 1 - a) (by omega) hba rfl
      refine ⟨t_l, h1, by omega, h3, fun t ht1 ht2 => ?_⟩
      by_cases htb : t = b
      · exact htb ▸ hK
      · exact h4 t ht1 (by omega)

private lemma placedSet_pred_eq_of_card_drop {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (S : Finset V) {a t K : ℕ}
    (hat : a < t) (htlen : t ≤ tr.len)
    (hprev : K ≤ (tr.cfg (t - 1) ∩ S).card) (hcurr : (tr.cfg t ∩ S).card < K)
    {L : ℕ} (f : Fin L → V) :
    placedSet tr a t f = placedSet tr a (t - 1) f := by
  have hlt : (tr.cfg t ∩ S).card < (tr.cfg (t - 1) ∩ S).card := by omega
  have hstep := tr.step_spec (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at hstep
  cases hm : tr.move (t - 1) with
  | place w =>
    rw [hm] at hstep
    generalize hcfg : tr.cfg t = c' at hlt hstep
    cases hstep with
    | place =>
      have hsub : tr.cfg (t - 1) ∩ S ⊆ insert w (tr.cfg (t - 1)) ∩ S := fun x hx =>
        Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_inter.1 hx).1,
          (Finset.mem_inter.1 hx).2⟩
      have hcard := Finset.card_le_card hsub
      omega
  | remove w =>
    ext i
    rw [mem_placedSet, mem_placedSet]
    constructor
    · rintro ⟨s, hs1, hs2, hms⟩
      refine ⟨s, hs1, ?_, hms⟩
      by_cases hseq : s = t - 1
      · rw [hseq] at hms; rw [hm] at hms; cases hms
      · omega
    · rintro ⟨s, hs1, hs2, hms⟩
      exact ⟨s, hs1, by omega, hms⟩

private lemma avoidingPath_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b : ℕ} (hblen : b ≤ tr.len)
    {u v : V} (hp : AvoidingPath G (tr.cfg a) u v) (hv : IsPlaced tr a b v) :
    IsPlaced tr a b u := by
  induction hp with
  | here _ => exact hv
  | @step x y z hx hxy _ ih =>
    obtain ⟨t, ht1, ht2, hmv⟩ := ih hv
    have hstep := tr.step_spec t (by omega)
    rw [hmv] at hstep
    generalize hcfg : tr.cfg (t + 1) = c' at hstep
    cases hstep with
    | place hpre =>
      have hx_cfg : x ∈ tr.cfg t := hpre x hxy
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hx_cfg with h0 | hp_x
      · exact absurd h0 hx
      · exact isPlaced_mono tr le_rfl (by omega) hp_x

private lemma sc_isPlaced_lower {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b m : ℕ} (hblen : b ≤ tr.len)
    (sc : SCData m) (f : Fin sc.nV → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, sc.adj u v → G.Adj (f u) (f v)) :
    (placedSet tr a b fun y : Fin m => f ⟨m + y.val,
        by have := y.isLt; have := sc.hm2; omega⟩).card -
        (tr.cfg a ∩ Finset.univ.image f).card ≤
      (placedSet tr a b fun x : Fin m => f ⟨x.val,
          by have := x.isLt; have := sc.hm2; omega⟩).card := by
  classical
  let outF : Fin m → V := fun y => f ⟨m + y.val, by have := y.isLt; have := sc.hm2; omega⟩
  let inF : Fin m → V := fun x => f ⟨x.val, by have := x.isLt; have := sc.hm2; omega⟩
  let Y := placedSet tr a b outF
  let P := placedSet tr a b inF
  let U_sc : Finset (Fin sc.nV) := Finset.univ.filter fun u => f u ∈ tr.cfg a
  have hU_card : U_sc.card ≤ (tr.cfg a ∩ Finset.univ.image f).card := by
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u1 _ u2 _ h => hf_inj h)
    exact Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hle : Y.card ≤ P.card + U_sc.card := by
    by_contra hlt
    have hPU : P.card + U_sc.card < Y.card := by omega
    let X : Finset (Fin m) := Finset.univ \ P
    have hX_card : X.card = m - P.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
    have hY_le_m : Y.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ Y
    have hUX : U_sc.card < X.card := by omega
    have hXY : ∃ X' ⊆ X, U_sc.card < X'.card ∧ X'.card ≤ Y.card := by
      by_cases hle : X.card ≤ Y.card
      · exact ⟨X, Finset.Subset.rfl, hUX, hle⟩
      · obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (by omega : Y.card ≤ X.card)
        exact ⟨X', hX'sub, by omega, hX'card.le⟩
    obtain ⟨X', hX'sub, hUX', hX'Y⟩ := hXY
    obtain ⟨x, hxX', y, hyY, hpath⟩ := sc.sc_prop U_sc X' Y hUX' hX'Y
    have hpathG : AvoidingPath G (tr.cfg a) (inF x) (outF y) :=
      AvoidingPath.map (G := ⟨sc.adj⟩) (H := G) f hf_adj
        (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hpath
    have hy_placed : IsPlaced tr a b (outF y) := (mem_placedSet tr a b outF y).1 hyY
    have hx_placed := avoidingPath_isPlaced tr hblen hpathG hy_placed
    have hx_in_P : x ∈ P := (mem_placedSet tr a b inF x).2 hx_placed
    have hx_not_P : x ∉ P := (Finset.mem_sdiff.1 (hX'sub hxX')).2
    exact absurd hx_in_P hx_not_P
  exact Nat.sub_le_iff_le_add.2 (le_trans hle (Nat.add_le_add_left hU_card _))

private lemma finset_card_sub_le_of_sdiff_le {α : Type*} [DecidableEq α]
    {S P : Finset α} {k : ℕ} (hdiff : (S \ P).card ≤ k) :
    S.card - k ≤ P.card := by
  have hcard : S.card ≤ P.card + (S \ P).card := by
    calc S.card ≤ (P ∪ (S \ P)).card := Finset.card_le_card fun x hx => by
          by_cases hxP : x ∈ P
          · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxP⟩)
      _ ≤ P.card + (S \ P).card := Finset.card_union_le _ _
  exact Nat.sub_le_iff_le_add.2 (le_trans hcard (Nat.add_le_add_left hdiff _))

private lemma placedSet_pred_of_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L : ℕ} (hblen : b ≤ tr.len)
    (pred target : Fin L → V) (hpred_inj : Function.Injective pred)
    (hadj : ∀ i, G.Adj (pred i) (target i)) :
    (placedSet tr a b target).card - (tr.cfg a ∩ Finset.univ.image pred).card ≤
      (placedSet tr a b pred).card := by
  let S := placedSet tr a b target
  let P := placedSet tr a b pred
  have hdiff : (S \ P).card ≤ (tr.cfg a ∩ Finset.univ.image pred).card := by
    refine Finset.card_le_card_of_injOn pred (fun i hi => ?_) (fun i1 _ i2 _ h => hpred_inj h)
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨t, ht1, ht2, hmv⟩ := (mem_placedSet tr a b target i).1 hiS
    have hstep := tr.step_spec t (by omega)
    rw [hmv] at hstep
    generalize hcfg : tr.cfg (t + 1) = c' at hstep
    cases hstep with
    | place hpre =>
      have hcfg_t := hpre (pred i) (hadj i)
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hcfg_t with h0 | hp
      · exact Finset.mem_inter.2 ⟨h0, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
      · exact absurd ((mem_placedSet tr a b pred i).2 (isPlaced_mono tr le_rfl (by omega) hp)) hiP
  exact finset_card_sub_le_of_sdiff_le hdiff

private lemma bipartite_fanIn_target_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L R deg : ℕ} (hblen : b ≤ tr.len)
    (hdeg : 2 ≤ deg) (nbr : Fin L → Fin deg → Fin R)
    (target : Fin L → V) (embedLeaf : Fin R → V) (embedInt : Fin L → Fin (deg - 1) → V)
    (h_leaf_inj : Function.Injective embedLeaf)
    (h_int_inj : Function.Injective (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2))
    (h_tgt : ∀ x, G.Adj (embedInt x ⟨0, by omega⟩) (target x))
    (hstep : ∀ x h bit, G.Adj (match fanInChild deg h bit with
      | .inl h' => embedInt x h'
      | .inr b' => embedLeaf (nbr x b')) (embedInt x h)) :
    ∃ S' ⊆ placedSet tr a b (fun x => embedInt x ⟨0, by omega⟩),
      (placedSet tr a b target).card -
        (tr.cfg a ∩ Finset.univ.image
          (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2)).card ≤ S'.card ∧
      (S'.biUnion fun x => Finset.univ.image (nbr x)).card -
          (tr.cfg a ∩ Finset.univ.image embedLeaf).card ≤
        (placedSet tr a b embedLeaf).card := by
  classical
  let T := placedSet tr a b target
  let S' := T.filter fun x => ∀ h : Fin (deg - 1), embedInt x h ∉ tr.cfg a
  have hS'_sub : S' ⊆ placedSet tr a b (fun x => embedInt x ⟨0, by omega⟩) := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.1 hx).1
    have hx_notU : ∀ h, embedInt x h ∉ tr.cfg a := (Finset.mem_filter.1 hx).2
    obtain ⟨t, ht1, ht2, hmv⟩ := (mem_placedSet tr a b target x).1 hxT
    have hstep_t := tr.step_spec t (by omega)
    rw [hmv] at hstep_t
    generalize hcfg : tr.cfg (t + 1) = c' at hstep_t
    cases hstep_t with
    | place hpre =>
      have hcfg_t := hpre _ (h_tgt x)
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hcfg_t with h0 | hp
      · exact absurd h0 (hx_notU ⟨0, by omega⟩)
      · exact (mem_placedSet tr a b _ x).2 (isPlaced_mono tr le_rfl (by omega) hp)
  refine ⟨S', hS'_sub, ?_, ?_⟩
  · have hdiff_le : (T \ S').card ≤ (tr.cfg a ∩ Finset.univ.image
        (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2)).card := by
      have hex : ∀ x ∈ T \ S', ∃ h : Fin (deg - 1), embedInt x h ∈ tr.cfg a := by
        intro x hx
        have hnot := (Finset.mem_sdiff.1 hx).2
        simp only [S', Finset.mem_filter, not_and, not_forall, not_not] at hnot
        exact hnot (Finset.mem_sdiff.1 hx).1
      choose witness hwit using fun x : {x // x ∈ T \ S'} => hex x.val x.property
      have hinj : Function.Injective (fun x : {x // x ∈ T \ S'} =>
          embedInt x.val (witness x)) := by
        intro x1 x2 h12
        have h12' : (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2) (x1.val, witness x1) =
            (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2) (x2.val, witness x2) := h12
        exact Subtype.ext (congrArg Prod.fst (h_int_inj h12'))
      have hsub : (Finset.univ.image fun x : {x // x ∈ T \ S'} => embedInt x.val (witness x)) ⊆
          tr.cfg a ∩ Finset.univ.image
            (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2) := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_inter.2 ⟨hwit x,
          Finset.mem_image.2 ⟨(x.val, witness x), Finset.mem_univ _, rfl⟩⟩
      calc (T \ S').card = Fintype.card {x // x ∈ T \ S'} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image fun x : {x // x ∈ T \ S'} => embedInt x.val (witness x)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact finset_card_sub_le_of_sdiff_le hdiff_le
  · let N := S'.biUnion fun x => Finset.univ.image (nbr x)
    let P := placedSet tr a b embedLeaf
    have hdiff_le : (N \ P).card ≤ (tr.cfg a ∩ Finset.univ.image embedLeaf).card := by
      refine Finset.card_le_card_of_injOn embedLeaf (fun r hr => ?_)
        (fun r1 _ r2 _ h => h_leaf_inj h)
      obtain ⟨hrN, hrP⟩ := Finset.mem_sdiff.1 hr
      obtain ⟨x, hxS', hrx⟩ := Finset.mem_biUnion.1 hrN
      obtain ⟨b0, _, hb0⟩ := Finset.mem_image.1 hrx
      have hx_notU : ∀ h, embedInt x h ∉ tr.cfg a := (Finset.mem_filter.1 hxS').2
      by_cases hmem : embedLeaf r ∈ tr.cfg a
      · exact Finset.mem_inter.2 ⟨hmem, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩⟩
      · have hleaf_notU : embedLeaf (nbr x b0) ∉ tr.cfg a := hb0 ▸ hmem
        have hpath := fanInAvoiding hdeg (embedInt x) (fun b => embedLeaf (nbr x b))
          (hstep x) hx_notU b0 hleaf_notU
        rw [hb0] at hpath
        have hx_pl : IsPlaced tr a b (embedInt x ⟨0, by omega⟩) :=
          (mem_placedSet tr a b _ x).1 (hS'_sub hxS')
        have hr_placed := avoidingPath_isPlaced tr hblen hpath hx_pl
        exact absurd ((mem_placedSet tr a b embedLeaf r).2 hr_placed) hrP
    exact finset_card_sub_le_of_sdiff_le hdiff_le

private lemma placedSet_succ_card_le_one {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a : ℕ) {L : ℕ} (f : Fin L → V) (hf : Function.Injective f) :
    (placedSet tr a (a + 1) f).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  obtain ⟨t1, ht1a, ht1b, hm1⟩ := (mem_placedSet tr a (a + 1) f i).1 hi
  obtain ⟨t2, ht2a, ht2b, hm2⟩ := (mem_placedSet tr a (a + 1) f j).1 hj
  have ht1 : t1 = a := by omega
  have ht2 : t2 = a := by omega
  rw [ht1] at hm1; rw [ht2] at hm2
  rw [hm1] at hm2
  injection hm2 with hfv
  exact hf hfv

private structure TraceSlice {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    (G : Digraph V) (H : Digraph W) (tr : PebblingTrace G) (a b : ℕ) (embed : W → V) where
  sub : PebblingTrace H
  count : ℕ → ℕ
  stepTime : Fin sub.len → ℕ
  count_a : count a = 0
  count_b : count b = sub.len
  count_mono : ∀ ⦃t₁ t₂⦄, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → count t₁ ≤ count t₂
  stepTime_range : ∀ r : Fin sub.len, a ≤ stepTime r ∧ stepTime r < b
  count_stepTime : ∀ r : Fin sub.len, count (stepTime r) = r.val
  count_stepTime_succ : ∀ r : Fin sub.len, count (stepTime r + 1) = r.val + 1
  cfg_eq : ∀ t, a ≤ t → t ≤ b →
    sub.cfg (count t) = Finset.univ.filter fun w => embed w ∈ tr.cfg t
  placed_total : ∀ {L : ℕ} (f : Fin L → W),
    placedSet sub 0 sub.len f = placedSet tr a b (embed ∘ f)
  placed_sub : ∀ {L : ℕ} (f : Fin L → W) (t₁ t₂ : ℕ) (ht1 : t₁ < t₂) (ht2 : t₂ ≤ sub.len),
    placedSet sub t₁ t₂ f ⊆
      placedSet tr (stepTime ⟨t₁, by omega⟩) (stepTime ⟨t₂ - 1, by omega⟩ + 1) (embed ∘ f)

private lemma traceSlice_extend_placed_total {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G) {a s : ℕ}
    {embed : W → V} (s0 : TraceSlice G H tr a s embed) (has : a ≤ s)
    (mv : Move W) (sub' : PebblingTrace H) (hlen : sub'.len = s0.sub.len + 1)
    (hmv : ∀ t, sub'.move t = if t < s0.sub.len then s0.sub.move t else mv)
    (hpl_iff : ∀ u : W, mv = .place u ↔ tr.move s = .place (embed u))
    {L : ℕ} (f : Fin L → W) :
    placedSet sub' 0 sub'.len f = placedSet tr a (s + 1) (embed ∘ f) := by
  ext i
  rw [mem_placedSet, mem_placedSet]
  constructor
  · rintro ⟨t, _, ht2, hm⟩
    rw [hlen] at ht2
    rw [hmv t] at hm
    by_cases hlt : t < s0.sub.len
    · simp only [hlt, ↓reduceIte] at hm
      have hi0 : i ∈ placedSet s0.sub 0 s0.sub.len f :=
        (mem_placedSet s0.sub 0 s0.sub.len f i).2 ⟨t, Nat.zero_le _, hlt, hm⟩
      rw [s0.placed_total, mem_placedSet] at hi0
      exact isPlaced_mono tr le_rfl (by omega) hi0
    · obtain rfl : t = s0.sub.len := by omega
      simp only [hlt, ↓reduceIte] at hm
      exact ⟨s, has, by omega, (hpl_iff (f i)).1 hm⟩
  · rintro ⟨t, ht1, ht2, hm⟩
    by_cases hlt : t < s
    · have hi0 : i ∈ placedSet tr a s (embed ∘ f) :=
        (mem_placedSet tr a s (embed ∘ f) i).2 ⟨t, ht1, hlt, hm⟩
      rw [← s0.placed_total, mem_placedSet] at hi0
      obtain ⟨r, hr1, hr2, hrm⟩ := hi0
      refine ⟨r, hr1, by omega, ?_⟩
      rw [hmv r]
      simp [hr2, hrm]
    · obtain rfl : t = s := by omega
      refine ⟨s0.sub.len, Nat.zero_le _, by omega, ?_⟩
      rw [hmv s0.sub.len]
      simp [(hpl_iff (f i)).2 hm]

private lemma traceSlice_extend_placed_sub {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G) {a s : ℕ}
    {embed : W → V} (s0 : TraceSlice G H tr a s embed)
    (mv : Move W) (sub' : PebblingTrace H) (hlen : sub'.len = s0.sub.len + 1)
    (hmv : ∀ t, sub'.move t = if t < s0.sub.len then s0.sub.move t else mv)
    (hpl_iff : ∀ u : W, mv = .place u ↔ tr.move s = .place (embed u))
    (st' : Fin sub'.len → ℕ)
    (hst' : ∀ r : Fin sub'.len,
      st' r = if hr : r.val < s0.sub.len then s0.stepTime ⟨r.val, hr⟩ else s)
    {L : ℕ} (f : Fin L → W) (t1 t2 : ℕ) (ht1 : t1 < t2) (ht2 : t2 ≤ sub'.len) :
    placedSet sub' t1 t2 f ⊆
      placedSet tr (st' ⟨t1, by omega⟩) (st' ⟨t2 - 1, by omega⟩ + 1) (embed ∘ f) := by
  by_cases ht2' : t2 ≤ s0.sub.len
  · intro i hi
    have hst1 : st' ⟨t1, by omega⟩ = s0.stepTime ⟨t1, by omega⟩ := by
      rw [hst']
      simp [show t1 < s0.sub.len by omega]
    have hst2 : st' ⟨t2 - 1, by omega⟩ = s0.stepTime ⟨t2 - 1, by omega⟩ := by
      rw [hst']
      simp [show t2 - 1 < s0.sub.len by omega]
    rw [hst1, hst2]
    refine s0.placed_sub f t1 t2 ht1 ht2' ?_
    rw [mem_placedSet] at hi ⊢
    obtain ⟨r, hr1, hr2, hrm⟩ := hi
    rw [hmv r] at hrm
    exact ⟨r, hr1, hr2, by simpa only [show r < s0.sub.len by omega, ↓reduceIte] using hrm⟩
  · obtain rfl : t2 = s0.sub.len + 1 := by omega
    have hst2 : st' ⟨s0.sub.len + 1 - 1, by omega⟩ = s := by
      rw [hst']
      simp
    rw [hst2]
    intro i hi
    rw [mem_placedSet] at hi ⊢
    obtain ⟨r, hr1, hr2, hrm⟩ := hi
    rw [hmv r] at hrm
    by_cases hr_lt : r < s0.sub.len
    · have hst1 : st' ⟨t1, by omega⟩ = s0.stepTime ⟨t1, by omega⟩ := by
        rw [hst']
        simp [show t1 < s0.sub.len by omega]
      rw [hst1]
      have hi0 : i ∈ placedSet s0.sub t1 s0.sub.len f :=
        (mem_placedSet s0.sub t1 s0.sub.len f i).2
          ⟨r, hr1, hr_lt, by simpa only [hr_lt, ↓reduceIte] using hrm⟩
      have hi1 := s0.placed_sub f t1 s0.sub.len (by omega) le_rfl hi0
      rw [mem_placedSet] at hi1
      have hrg := (s0.stepTime_range ⟨s0.sub.len - 1, by omega⟩).2
      exact isPlaced_mono tr le_rfl (by omega) hi1
    · obtain rfl : r = s0.sub.len := by omega
      simp only [hr_lt, ↓reduceIte] at hrm
      have hle_st1 : st' ⟨t1, by omega⟩ ≤ s := by
        rw [hst']
        split_ifs with ht1'
        · exact (s0.stepTime_range ⟨t1, ht1'⟩).2.le
        · exact le_rfl
      exact ⟨s, hle_st1, by omega, (hpl_iff (f i)).1 hrm⟩

private lemma traceSlice_extend_step {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G) {a s : ℕ}
    {embed : W → V} (s0 : TraceSlice G H tr a s embed)
    (has : a ≤ s) (mv : Move W) (cNext : Finset W)
    (hstep_new : BlackStep H (s0.sub.cfg s0.sub.len) mv cNext)
    (hcNext : cNext = Finset.univ.filter fun u => embed u ∈ tr.cfg (s + 1))
    (hpl_iff : ∀ u : W, mv = .place u ↔ tr.move s = .place (embed u)) :
    Nonempty (TraceSlice G H tr a (s + 1) embed) := by
  let cfg' : ℕ → Finset W := fun t' =>
    if t' ≤ s0.sub.len then s0.sub.cfg t' else cNext
  let mv' : ℕ → Move W := fun t' =>
    if t' < s0.sub.len then s0.sub.move t' else mv
  let cnt' : ℕ → ℕ := fun t => if t ≤ s then s0.count t else s0.sub.len + 1
  let st' : Fin (s0.sub.len + 1) → ℕ := fun r =>
    if hr : r.val < s0.sub.len then s0.stepTime ⟨r.val, hr⟩ else s
  have hstep' : ∀ t < s0.sub.len + 1, BlackStep H (cfg' t) (mv' t) (cfg' (t + 1)) := by
    intro t ht
    by_cases hlt : t < s0.sub.len
    · simp only [cfg', mv', hlt, ↓reduceIte, show t ≤ s0.sub.len by omega,
        show t + 1 ≤ s0.sub.len by omega]
      exact s0.sub.step_spec t hlt
    · obtain rfl : t = s0.sub.len := by omega
      simp only [cfg', mv', show s0.sub.len ≤ s0.sub.len by omega,
        show ¬ s0.sub.len + 1 ≤ s0.sub.len by omega,
        show ¬ s0.sub.len < s0.sub.len by omega, ↓reduceIte]
      exact hstep_new
  have hcfg_eq : ∀ t, a ≤ t → t ≤ s + 1 →
      cfg' (cnt' t) = Finset.univ.filter fun u => embed u ∈ tr.cfg t := by
    intro t ht1 ht2
    by_cases hts : t ≤ s
    · have hle : s0.count t ≤ s0.sub.len := by
        rw [← s0.count_b]
        exact s0.count_mono ht1 hts le_rfl
      simp only [cnt', hts, ↓reduceIte, cfg', hle]
      exact s0.cfg_eq t ht1 hts
    · obtain rfl : t = s + 1 := by omega
      simp only [cnt', show ¬ s + 1 ≤ s by omega, ↓reduceIte, cfg',
        show ¬ s0.sub.len + 1 ≤ s0.sub.len by omega]
      exact hcNext
  have hst_range : ∀ r : Fin (s0.sub.len + 1), a ≤ st' r ∧ st' r < s + 1 := fun r => by
    dsimp only [st']
    split_ifs with hr
    · have := s0.stepTime_range ⟨r.val, hr⟩
      omega
    · omega
  let sub' : PebblingTrace H := ⟨s0.sub.len + 1, cfg', mv', hstep'⟩
  refine ⟨{
    sub := sub'
    count := cnt'
    stepTime := st'
    count_a := by
      simp only [cnt', has, ↓reduceIte]
      exact s0.count_a
    count_b := by
      dsimp only [cnt']
      split_ifs with h
      · omega
      · rfl
    count_mono := fun t1 t2 ht1 h12 ht2 => by
      dsimp only [cnt']
      by_cases h1 : t1 ≤ s <;> by_cases h2 : t2 ≤ s <;> simp only [h1, h2, ↓reduceIte]
      · exact s0.count_mono ht1 h12 h2
      · have := s0.count_mono ht1 h1 le_rfl
        rw [s0.count_b] at this
        omega
      · omega
      · exact le_rfl
    stepTime_range := hst_range
    count_stepTime := fun r => by
      dsimp only [st', cnt']
      by_cases hr : r.val < s0.sub.len
      · have hrg := s0.stepTime_range ⟨r.val, hr⟩
        simp only [hr, ↓reduceDIte]
        split_ifs with h
        · exact s0.count_stepTime ⟨r.val, hr⟩
        · omega
      · have hrlt : r.val < s0.sub.len + 1 := r.isLt
        have hr_eq : r.val = s0.sub.len := by omega
        simp only [hr, ↓reduceDIte]
        split_ifs with h
        · rw [s0.count_b, hr_eq]
        · omega
    count_stepTime_succ := fun r => by
      dsimp only [st', cnt']
      by_cases hr : r.val < s0.sub.len
      · have hrg := s0.stepTime_range ⟨r.val, hr⟩
        simp only [hr, ↓reduceDIte]
        split_ifs with h
        · exact s0.count_stepTime_succ ⟨r.val, hr⟩
        · omega
      · have hrlt : r.val < s0.sub.len + 1 := r.isLt
        have hr_eq : r.val = s0.sub.len := by omega
        simp only [hr, ↓reduceDIte]
        split_ifs <;> omega
    cfg_eq := hcfg_eq
    placed_total := fun f =>
      traceSlice_extend_placed_total tr s0 has mv sub' rfl (fun _ => rfl) hpl_iff f
    placed_sub := fun f t1 t2 ht1 ht2 =>
      traceSlice_extend_placed_sub tr s0 mv sub' rfl (fun _ => rfl) hpl_iff st' (fun _ => rfl)
        f t1 t2 ht1 ht2
  }⟩

private lemma traceSlice_skip_step {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G) {a s : ℕ}
    {embed : W → V} (s0 : TraceSlice G H tr a s embed)
    (has : a ≤ s) (hs : s < tr.len)
    (hc_eq : s0.sub.cfg s0.sub.len = Finset.univ.filter fun u => embed u ∈ tr.cfg (s + 1))
    (hnot_pl : ∀ u : W, tr.move s ≠ .place (embed u)) :
    Nonempty (TraceSlice G H tr a (s + 1) embed) := by
  have hcfg_eq : ∀ t, a ≤ t → t ≤ s + 1 →
      s0.sub.cfg (if t ≤ s then s0.count t else s0.sub.len) =
        Finset.univ.filter fun u => embed u ∈ tr.cfg t := by
    intro t ht1 ht2
    by_cases hts : t ≤ s
    · simp only [hts, ↓reduceIte]; exact s0.cfg_eq t ht1 hts
    · obtain rfl : t = s + 1 := by omega
      simp only [show ¬ s + 1 ≤ s by omega, ↓reduceIte]
      exact hc_eq
  refine ⟨{
    sub := s0.sub
    count := fun t => if t ≤ s then s0.count t else s0.sub.len
    stepTime := s0.stepTime
    count_a := by
      simp only [has, ↓reduceIte]
      exact s0.count_a
    count_b := by
      split_ifs with h
      · omega
      · rfl
    count_mono := fun t1 t2 ht1 h12 ht2 => by
      by_cases h1 : t1 ≤ s <;> by_cases h2 : t2 ≤ s <;> simp only [h1, h2, ↓reduceIte]
      · exact s0.count_mono ht1 h12 h2
      · have := s0.count_mono ht1 h1 le_rfl
        rw [s0.count_b] at this; exact this
      · omega
      · exact le_rfl
    stepTime_range := fun r => by
      have := s0.stepTime_range r; exact ⟨this.1, by omega⟩
    count_stepTime := fun r => by
      have hrg := s0.stepTime_range r
      split_ifs with h
      · exact s0.count_stepTime r
      · omega
    count_stepTime_succ := fun r => by
      have hrg := s0.stepTime_range r
      split_ifs with h
      · exact s0.count_stepTime_succ r
      · omega
    cfg_eq := hcfg_eq
    placed_total := fun f => by
      rw [s0.placed_total]
      ext i
      rw [mem_placedSet, mem_placedSet]
      constructor
      · exact isPlaced_mono tr le_rfl (by omega)
      · rintro ⟨t, ht1, ht2, hm⟩
        by_cases hlt : t < s
        · exact ⟨t, ht1, hlt, hm⟩
        · obtain rfl : t = s := by omega
          exact absurd hm (hnot_pl (f i))
    placed_sub := fun f t1 t2 ht1 ht2 i hi => by
      rw [mem_placedSet]
      exact isPlaced_mono tr le_rfl (by omega)
        ((mem_placedSet _ _ _ _ _).1 (s0.placed_sub f t1 t2 ht1 ht2 hi))
  }⟩

private lemma exists_traceSlice {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] [Nonempty W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (a : ℕ) (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) :
    ∀ k : ℕ, a + k ≤ tr.len → Nonempty (TraceSlice G H tr a (a + k) embed)
  | 0, hlen => by
    refine ⟨{
      sub := {
        len := 0
        cfg := fun _ => Finset.univ.filter fun w => embed w ∈ tr.cfg a
        move := fun _ => .remove (Classical.arbitrary W)
        step_spec := fun t ht => absurd ht (by omega)
      }
      count := fun _ => 0
      stepTime := fun r => Fin.elim0 r
      count_a := rfl
      count_b := rfl
      count_mono := fun _ _ _ _ _ => le_rfl
      stepTime_range := fun r => Fin.elim0 r
      count_stepTime := fun r => Fin.elim0 r
      count_stepTime_succ := fun r => Fin.elim0 r
      cfg_eq := fun t ht1 ht2 => by
        have hta : t = a := by omega
        subst hta; rfl
      placed_total := fun f => by
        simp only [Nat.add_zero, placedSet_self]
      placed_sub := fun _ _ _ ht1 ht2 => by simp at ht1 ht2; omega
    }⟩
  | k + 1, hlen => by
    obtain ⟨s0⟩ := exists_traceSlice tr a embed hinj hadj k (by omega)
    set s := a + k
    have hgoal : a + (k + 1) = s + 1 := by omega
    rw [hgoal]
    have hs_step := tr.step_spec s (by omega)
    have hcfg_s : s0.sub.cfg s0.sub.len = Finset.univ.filter fun u => embed u ∈ tr.cfg s := by
      rw [← s0.count_b]; exact s0.cfg_eq s (by omega) le_rfl
    cases hms : tr.move s with
    | place v =>
      rw [hms] at hs_step
      generalize hc' : tr.cfg (s + 1) = c' at hs_step
      cases hs_step with
      | place hpre =>
        by_cases hv : ∃ w : W, embed w = v
        · obtain ⟨w, rfl⟩ := hv
          refine traceSlice_extend_step tr s0 (by omega)
            (.place w) (insert w (s0.sub.cfg s0.sub.len)) ?_ ?_ ?_
          · refine BlackStep.place fun u hu => ?_
            rw [hcfg_s]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre (embed u) (hadj u w hu)⟩
          · ext u
            rw [hcfg_s, hc']
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              hinj.eq_iff, eq_comm]
          · intro u
            rw [hms]
            simp only [Move.place.injEq, hinj.eq_iff]
        · have hv' : ∀ u : W, embed u ≠ v := fun u hu => hv ⟨u, hu⟩
          refine traceSlice_skip_step tr s0 (by omega) (by omega) ?_ ?_
          · rw [hcfg_s]
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hc', Finset.mem_insert, or_iff_right (hv' u)]
          · intro u hm
            rw [hms] at hm
            have hveq : v = embed u := by injection hm
            exact absurd hveq.symm (hv' u)
    | remove v =>
      rw [hms] at hs_step
      generalize hc' : tr.cfg (s + 1) = c' at hs_step
      cases hs_step with
      | remove =>
        by_cases hv : ∃ w : W, embed w = v
        · obtain ⟨w, rfl⟩ := hv
          refine traceSlice_extend_step tr s0 (by omega)
            (.remove w) ((s0.sub.cfg s0.sub.len).erase w) BlackStep.remove ?_ ?_
          · ext u
            rw [hcfg_s, hc']
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hinj.ne_iff]
          · intro u
            rw [hms]
            exact ⟨fun h => by simp only [reduceCtorEq] at h,
              fun h => by simp only [reduceCtorEq] at h⟩
        · have hv' : ∀ u : W, embed u ≠ v := fun u hu => hv ⟨u, hu⟩
          refine traceSlice_skip_step tr s0 (by omega) (by omega) ?_ ?_
          · rw [hcfg_s]
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hc', Finset.mem_erase]
            exact ⟨fun h => ⟨fun heq => hv' u heq, h⟩, fun h => h.2⟩
          · intro u hm
            rw [hms] at hm
            cases hm

/-! ### 5. Recursive Paul–Tarjan–Celoni DAG family `PTCData` and interval induction -/

private structure PTCData (d : ℕ) where
  nV : ℕ
  nV_ge : 2 ^ (d + 8) ≤ nV
  nV_le : nV ≤ (256 + 488 * d) * 2 ^ (d + 8)
  adj : Fin nV → Fin nV → Prop
  wf : WellFounded adj
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  inV : Fin (256 * 2 ^ d) → Fin nV
  outV : Fin (256 * 2 ^ d) → Fin nV
  inV_inj : Function.Injective inV
  outV_inj : Function.Injective outV
  in_src : ∀ i u, ¬ adj u (inV i)
  conc_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 6 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    42 * 2 ^ d ≤ (placedSet tr a b inV).card
  interval_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 3 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ d ≤ (tr.cfg t).card) ∧
      42 * 2 ^ d ≤ (placedSet tr t₁ t₂ inV).card

private def finAddEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨a + j.val, by omega⟩
  invFun v := if h : v.val < a then .inl ⟨v.val, h⟩ else .inr ⟨v.val - a, by have := v.isLt; omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.isLt]
    · have : ¬ a + j.val < a := by omega
      simp [this]
  right_inv v := by
    by_cases h : v.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp only; omega

private inductive PTCZeroV : Type
  | inV (i : Fin 256)
  | tree (b : Fin 256) (h : Fin 255)
  deriving DecidableEq

private def ptcZeroEquiv : PTCZeroV ≃ Fin 65536 :=
  let e1 : PTCZeroV ≃ Fin 256 ⊕ (Fin 256 × Fin 255) :=
    { toFun
        | .inV i => .inl i
        | .tree b h => .inr (b, h)
      invFun
        | .inl i => .inV i
        | .inr bh => .tree bh.1 bh.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans (finAddEquiv 256 (256 * 255)))

private def ptcZeroAdj : PTCZeroV → PTCZeroV → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = match fanInChild 256 h bit with
      | .inl h' => .tree b h'
      | .inr i => .inV i

private lemma wf_ptcZeroAdj : WellFounded ptcZeroAdj := by
  let rank : PTCZeroV → ℕ
    | .inV _ => 0
    | .tree _ h => 256 - h.val
  refine Subrelation.wf (r := InvImage (· < ·) rank) (fun {u v} huv => ?_)
    (InvImage.wf rank Nat.lt_wfRel.wf)
  cases v with
  | inV _ => exact False.elim huv
  | tree b h =>
    rcases huv with ⟨bit, rfl⟩
    dsimp only [InvImage, fanInChild]
    by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < 256
    · simp only [hc, ↓reduceDIte, rank]; omega
    · simp only [hc, ↓reduceDIte, rank]; omega

private lemma exists_last_lt_of_ex {f : ℕ → ℕ} {a b K : ℕ}
    (hex : ∃ t, a ≤ t ∧ t ≤ b ∧ f t < K) :
    ∃ t_last, a ≤ t_last ∧ t_last ≤ b ∧ f t_last < K ∧
      ∀ t, t_last < t → t ≤ b → K ≤ f t := by
  obtain ⟨t0, ht0a, ht0b, ht0⟩ := hex
  obtain ⟨tl, h1, h2, h3, h4⟩ := exists_last_lt ht0b ht0
  exact ⟨tl, by omega, h2, h3, h4⟩

private def ptcZeroMappedAdj (u v : Fin 65536) : Prop :=
  ptcZeroAdj (ptcZeroEquiv.symm u) (ptcZeroEquiv.symm v)

private def ptcZeroIn (i : Fin 256) : Fin 65536 := ptcZeroEquiv (.inV i)

private def ptcZeroOut (b : Fin 256) : Fin 65536 := ptcZeroEquiv (.tree b ⟨0, by decide⟩)

private theorem ptcZeroIn_inj : Function.Injective ptcZeroIn := fun _ _ h => by
  have h' := ptcZeroEquiv.injective h; cases h'; rfl

private theorem ptcZeroOut_inj : Function.Injective ptcZeroOut := fun _ _ h => by
  have h' := ptcZeroEquiv.injective h; cases h'; rfl

private theorem ptcZero_indeg_le (v : Fin 65536) :
    {u | ptcZeroMappedAdj u v}.ncard ≤ 2 := by
  let e := ptcZeroEquiv
  cases hv : e.symm v with
  | inV i =>
    have hemp : ({u | ptcZeroMappedAdj u v} : Set (Fin 65536)) = ∅ := by
      ext u; simp [ptcZeroMappedAdj, e, hv, ptcZeroAdj]
    rw [hemp, Set.ncard_empty]
    omega
  | tree b h =>
    let c0 := e (match fanInChild 256 h false with | .inl h' => .tree b h' | .inr i => .inV i)
    let c1 := e (match fanInChild 256 h true with | .inl h' => .tree b h' | .inr i => .inV i)
    refine ncard_subset_pair_le (a := c0) (b := c1) fun u hu => ?_
    dsimp only [Set.mem_ofPred_eq, ptcZeroMappedAdj] at hu
    change ptcZeroAdj (e.symm u) (e.symm v) at hu
    rw [hv] at hu
    rcases hu with ⟨bit, hu_eq⟩
    rw [← e.apply_symm_apply u, hu_eq]
    cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ptcZero_single_placed (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b0 : ℕ}
    (hb0 : b0 ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6) (y : Fin 256)
    (hy_notU : ∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg a) (hy_pl : IsPlaced tr a b0 (ptcZeroOut y)) :
    42 ≤ (placedSet tr a b0 ptcZeroIn).card := by
  let miss : Finset (Fin 256) := Finset.univ.filter fun i => ptcZeroIn i ∈ tr.cfg a
  have hmiss_le : miss.card ≤ 6 := by
    have h1 : miss.card ≤ (tr.cfg a).card :=
      Finset.card_le_card_of_injOn ptcZeroIn (fun _ hi => (Finset.mem_filter.1 hi).2)
        fun _ _ _ _ h => ptcZeroIn_inj h
    omega
  have hsub : Finset.univ \ miss ⊆ placedSet tr a b0 ptcZeroIn := by
    intro i hi
    have hi_not : ptcZeroIn i ∉ tr.cfg a := fun hm =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    have hpath := fanInAvoiding (G := ⟨ptcZeroMappedAdj⟩) (by decide : 2 ≤ 256)
      (fun h => ptcZeroEquiv (.tree y h)) ptcZeroIn
      (fun h bit => by
        have h0 : ptcZeroMappedAdj
            (ptcZeroEquiv (match fanInChild 256 h bit with
              | .inl h' => .tree y h' | .inr l => .inV l))
            (ptcZeroEquiv (.tree y h)) := by
          simpa only [ptcZeroMappedAdj, Equiv.symm_apply_apply] using
            (show ptcZeroAdj _ (.tree y h) from ⟨bit, rfl⟩)
        cases hfc : fanInChild 256 h bit <;> simpa only [hfc, ptcZeroIn] using h0)
      hy_notU i hi_not
    exact (mem_placedSet tr a b0 ptcZeroIn i).2 (avoidingPath_isPlaced tr hb0 hpath hy_pl)
  have hdiff : (Finset.univ \ miss : Finset (Fin 256)).card = 256 - miss.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  calc 42 ≤ 256 - 6 := by decide
    _ ≤ 256 - miss.card := Nat.sub_le_sub_left hmiss_le 256
    _ = (Finset.univ \ miss : Finset (Fin 256)).card := hdiff.symm
    _ ≤ (placedSet tr a b0 ptcZeroIn).card := Finset.card_le_card hsub

private theorem ptcZero_exists_clean_tree (c : Finset (Fin 65536)) (S : Finset (Fin 256))
    (hlt : c.card < S.card) :
    ∃ y ∈ S, ∀ h : Fin 255, ptcZeroEquiv (.tree y h) ∉ c := by
  classical
  have hbad := card_filter_exists_le S c (fun y (h : Fin 255) => ptcZeroEquiv (.tree y h))
    fun _ _ _ _ h => by have h' := ptcZeroEquiv.injective h; injection h'
  by_contra hnone
  push Not at hnone
  have hsub : S ⊆ S.filter fun y => ∃ h : Fin 255, ptcZeroEquiv (.tree y h) ∈ c :=
    fun y hy => Finset.mem_filter.2 ⟨hy, hnone y hy⟩
  have := (Finset.card_le_card hsub).trans hbad
  omega

private theorem ptcZero_interval_prop (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b : ℕ}
    (_hab : a ≤ b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 3 * 2 ^ 0)
    (hout : 14 * 2 ^ 0 ≤ (placedSet tr a b ptcZeroOut).card) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ 0 ≤ (tr.cfg t).card) ∧
      42 * 2 ^ 0 ≤ (placedSet tr t₁ t₂ ptcZeroIn).card := by
  obtain ⟨y, hyS, hy_clean⟩ := ptcZero_exists_clean_tree (tr.cfg a)
    (placedSet tr a b ptcZeroOut) (by omega)
  obtain ⟨ty, hty1, hty2, hmv⟩ := (mem_placedSet tr a b ptcZeroOut y).1 hyS
  have hty_pos : 1 ≤ (tr.cfg (ty + 1)).card := by
    have hstep := tr.step_spec ty (by omega)
    rw [hmv] at hstep
    generalize hc' : tr.cfg (ty + 1) = c' at hstep
    cases hstep with
    | place => exact Finset.card_pos.2 ⟨ptcZeroOut y, Finset.mem_insert_self _ _⟩
  have ht1_ex : ∃ t1, a ≤ t1 ∧ t1 ≤ ty ∧ (tr.cfg t1).card ≤ 3 ∧
      (∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg t1) ∧
      (∀ t, t1 < t → t ≤ ty → 1 ≤ (tr.cfg t).card) := by
    by_cases hlow : ∃ t, a ≤ t ∧ t ≤ ty ∧ (tr.cfg t).card < 1
    · obtain ⟨t1, ht1a, ht1b, ht1c, ht1ge⟩ := exists_last_lt_of_ex hlow
      have hemp : tr.cfg t1 = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨t1, ht1a, ht1b, by omega, fun h => by simp [hemp], ht1ge⟩
    · push Not at hlow
      exact ⟨a, le_rfl, hty1, by omega, hy_clean, fun t _ htb => hlow t (by omega) htb⟩
  obtain ⟨t1, ht1a, ht1y, ht1c, hy_t1, ht1_ge⟩ := ht1_ex
  have ht2_ex : ∃ t2, ty + 1 ≤ t2 ∧ t2 ≤ b ∧
      ∀ t, ty + 1 ≤ t → t ≤ t2 → 1 ≤ (tr.cfg t).card := by
    by_cases hdrop : ∃ t, ty + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 1
    · obtain ⟨td, hda, hdb, hdc, hdge⟩ := exists_first_lt (by omega : ty + 1 ≤ b) hdrop
      have hne : td ≠ ty + 1 := fun h => by subst h; omega
      exact ⟨td - 1, by omega, by omega, fun t h1 h2 => hdge t h1 (by omega)⟩
    · push Not at hdrop
      exact ⟨b, by omega, le_rfl, fun t h1 h2 => hdrop t h1 h2⟩
  obtain ⟨t2, ht2y, ht2b, ht2_ge⟩ := ht2_ex
  refine ⟨t1, t2, ht1a, by omega, ht2b, fun t ht1t htt2 => ?_, ?_⟩
  · by_cases hle : t ≤ ty
    · exact ht1_ge t ht1t hle
    · exact ht2_ge t (by omega) htt2
  · have hpl := ptcZero_single_placed tr (b0 := t2) (by omega) (by omega) y hy_t1
      ⟨ty, ht1y, by omega, hmv⟩
    simpa using hpl

private noncomputable def ptcDataZero : PTCData 0 :=
  { nV := 65536
    nV_ge := by decide
    nV_le := by decide
    adj := ptcZeroMappedAdj
    wf := Subrelation.wf (fun h => h) (InvImage.wf ptcZeroEquiv.symm wf_ptcZeroAdj)
    indeg_le := ptcZero_indeg_le
    inV := ptcZeroIn
    outV := ptcZeroOut
    inV_inj := ptcZeroIn_inj
    outV_inj := ptcZeroOut_inj
    in_src := fun i u hadj => by
      dsimp only [ptcZeroMappedAdj, ptcZeroIn] at hadj
      rw [ptcZeroEquiv.symm_apply_apply] at hadj
      exact hadj
    conc_prop := fun tr {a b} _ hblen hcfg hout => by
      obtain ⟨y, hyS, hy_clean⟩ := ptcZero_exists_clean_tree (tr.cfg a)
        (placedSet tr a b ptcZeroOut) (by omega)
      exact ptcZero_single_placed tr hblen hcfg y hy_clean
        ((mem_placedSet tr a b ptcZeroOut y).1 hyS)
    interval_prop := ptcZero_interval_prop }

private def ptcStepSize (m nSub nSC : ℕ) : ℕ :=
  2 * m + m * 15 + m * 15 + nSub + nSC + nSub + 2 * m * 7 + 2 * m * 7 + 2 * m

private inductive PTCStepV (m nSub nSC : ℕ) : Type
  | inV (i : Fin (2 * m))
  | eIn1 (i : Fin m) (h : Fin 15)
  | eIn2 (i : Fin m) (h : Fin 15)
  | g1 (v : Fin nSub)
  | sc (v : Fin nSC)
  | g2 (v : Fin nSub)
  | eOut1 (j : Fin (2 * m)) (h : Fin 7)
  | eOut2 (j : Fin (2 * m)) (h : Fin 7)
  | outV (j : Fin (2 * m))
  deriving DecidableEq

private def ptcStepEquiv (m nSub nSC : ℕ) :
    PTCStepV m nSub nSC ≃ Fin (ptcStepSize m nSub nSC) :=
  let e1 : PTCStepV m nSub nSC ≃
      ((((((((Fin (2 * m) ⊕ (Fin m × Fin 15)) ⊕ (Fin m × Fin 15)) ⊕ Fin nSub) ⊕
        Fin nSC) ⊕ Fin nSub) ⊕ (Fin (2 * m) × Fin 7)) ⊕ (Fin (2 * m) × Fin 7)) ⊕
        Fin (2 * m)) :=
    { toFun
        | .inV i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i)))))))
        | .eIn1 i h => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (i, h))))))))
        | .eIn2 i h => .inl (.inl (.inl (.inl (.inl (.inl (.inr (i, h)))))))
        | .g1 v => .inl (.inl (.inl (.inl (.inl (.inr v)))))
        | .sc v => .inl (.inl (.inl (.inl (.inr v))))
        | .g2 v => .inl (.inl (.inl (.inr v)))
        | .eOut1 j h => .inl (.inl (.inr (j, h)))
        | .eOut2 j h => .inl (.inr (j, h))
        | .outV j => .inr j
      invFun
        | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i))))))) => .inV i
        | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))) => .eIn1 p.1 p.2
        | .inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))) => .eIn2 p.1 p.2
        | .inl (.inl (.inl (.inl (.inl (.inr v))))) => .g1 v
        | .inl (.inl (.inl (.inl (.inr v)))) => .sc v
        | .inl (.inl (.inl (.inr v))) => .g2 v
        | .inl (.inl (.inr p)) => .eOut1 p.1 p.2
        | .inl (.inr p) => .eOut2 p.1 p.2
        | .inr j => .outV j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (((((((_ | ⟨_, _⟩) | ⟨_, _⟩) | _) | _) | _) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl }
  let eProd :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr
            (Equiv.sumCongr
              (Equiv.sumCongr
                (Equiv.sumCongr
                  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv)
                  finProdFinEquiv)
                (Equiv.refl _))
              (Equiv.refl _))
            (Equiv.refl _))
          finProdFinEquiv)
        finProdFinEquiv)
      (Equiv.refl _)
  let s1 := finAddEquiv (2 * m) (m * 15)
  let s2 := (Equiv.sumCongr s1 (Equiv.refl _)).trans (finAddEquiv _ (m * 15))
  let s3 := (Equiv.sumCongr s2 (Equiv.refl _)).trans (finAddEquiv _ nSub)
  let s4 := (Equiv.sumCongr s3 (Equiv.refl _)).trans (finAddEquiv _ nSC)
  let s5 := (Equiv.sumCongr s4 (Equiv.refl _)).trans (finAddEquiv _ nSub)
  let s6 := (Equiv.sumCongr s5 (Equiv.refl _)).trans (finAddEquiv _ (2 * m * 7))
  let s7 := (Equiv.sumCongr s6 (Equiv.refl _)).trans (finAddEquiv _ (2 * m * 7))
  let s8 := (Equiv.sumCongr s7 (Equiv.refl _)).trans (finAddEquiv _ (2 * m))
  (e1.trans eProd).trans s8

private instance (m nSub nSC : ℕ) : Fintype (PTCStepV m nSub nSC) :=
  Fintype.ofEquiv _ (ptcStepEquiv m nSub nSC).symm

private def ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    PTCStepV (256 * 2 ^ d) sub.nV sc12.nV →
      PTCStepV (256 * 2 ^ d) sub.nV sc12.nV → Prop
  | _, .inV _ => False
  | u, .eIn1 i h => ∃ bit : Bool, u = match fanInChild 16 h bit with
      | .inl h' => .eIn1 i h'
      | .inr b' => .inV (fIn i b')
  | u, .eIn2 i h => ∃ bit : Bool, u = match fanInChild 16 h bit with
      | .inl h' => .eIn2 i h'
      | .inr b' => .inV (fIn i b')
  | u, .g1 v => (∃ u', u = .g1 u' ∧ sub.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sub.inV i ∧ u = .eIn1 i ⟨0, by decide⟩)
  | u, .sc v => (∃ u', u = .sc u' ∧ sc12.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d),
        v = ⟨i.val, by have := i.isLt; have := sc12.hm2; omega⟩ ∧ u = .g1 (sub.outV i))
  | u, .g2 v => (∃ u', u = .g2 u' ∧ sub.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sub.inV i ∧
        (u = .eIn2 i ⟨0, by decide⟩ ∨
          u = .sc ⟨256 * 2 ^ d + i.val, by have := i.isLt; have := sc12.hm2; omega⟩))
  | u, .eOut1 j h => ∃ bit : Bool, u = match fanInChild 8 h bit with
      | .inl h' => .eOut1 j h'
      | .inr b' => .g1 (sub.outV (fOut j b'))
  | u, .eOut2 j h => ∃ bit : Bool, u = match fanInChild 8 h bit with
      | .inl h' => .eOut2 j h'
      | .inr b' => .g2 (sub.outV (fOut j b'))
  | u, .outV j => u = .eOut1 j ⟨0, by decide⟩ ∨ u = .eOut2 j ⟨0, by decide⟩

private lemma acc_fanIn {V : Type*} (adj : V → V → Prop) (n : ℕ)
    (node : Fin (n - 1) → V) (leaf : Fin n → V)
    (hstep : ∀ u h, adj u (node h) →
      ∃ bit : Bool, u = match fanInChild n h bit with | .inl h' => node h' | .inr b' => leaf b')
    (hleaf : ∀ b, Acc adj (leaf b)) :
    ∀ k (h : Fin (n - 1)), n - 1 - h.val ≤ k → Acc adj (node h)
  | 0, h, hk => Acc.intro _ fun u hu => by
      rcases hstep u h hu with ⟨bit, rfl⟩
      cases hfc : fanInChild n h bit with
      | inl h' =>
        have hlt := fanInChild_inl_lt hfc
        have hh' := h'.isLt
        exfalso; omega
      | inr b' => exact hleaf b'
  | k + 1, h, hk => Acc.intro _ fun u hu => by
      rcases hstep u h hu with ⟨bit, rfl⟩
      cases hfc : fanInChild n h bit with
      | inl h' =>
        have hlt := fanInChild_inl_lt hfc
        exact acc_fanIn adj n node leaf hstep hleaf k h' (by omega)
      | inr b' => exact hleaf b'

private lemma wf_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    WellFounded (ptcStepAdj sub sc12 fIn fOut) := by
  let adj := ptcStepAdj sub sc12 fIn fOut
  have h_inV : ∀ i, Acc adj (.inV i) := fun i => Acc.intro _ fun _ h => False.elim h
  have h_eIn : ∀ (flag : Bool) i (h : Fin 15),
      Acc adj (if flag then .eIn1 i h else .eIn2 i h) := fun flag i h =>
    acc_fanIn adj 16 (fun h' => if flag then .eIn1 i h' else .eIn2 i h')
      (fun b => .inV (fIn i b))
      (fun _ _ hu => by
        cases flag <;> dsimp only [adj, ptcStepAdj] at hu <;> rcases hu with ⟨bit, rfl⟩ <;>
          exact ⟨bit, by cases fanInChild 16 _ bit <;> rfl⟩)
      (fun b => h_inV (fIn i b)) 15 h (by omega)
  have h_g1 : ∀ v, Acc adj (.g1 v) := fun v => by
    induction v using sub.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, rfl, rfl⟩
        · exact ih u' hu'
        · exact h_eIn true i _
  have h_sc : ∀ v, Acc adj (.sc v) := fun v => by
    induction v using sc12.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, _, rfl⟩
        · exact ih u' hu'
        · exact h_g1 _
  have h_g2 : ∀ v, Acc adj (.g2 v) := fun v => by
    induction v using sub.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, rfl, rfl | rfl⟩
        · exact ih u' hu'
        · exact h_eIn false i _
        · exact h_sc _
  have h_eOut : ∀ (flag : Bool) j (h : Fin 7),
      Acc adj (if flag then .eOut1 j h else .eOut2 j h) := fun flag j h =>
    acc_fanIn adj 8 (fun h' => if flag then .eOut1 j h' else .eOut2 j h')
      (fun b => if flag then .g1 (sub.outV (fOut j b)) else .g2 (sub.outV (fOut j b)))
      (fun _ _ hu => by
        cases flag <;> dsimp only [adj, ptcStepAdj] at hu <;> rcases hu with ⟨bit, rfl⟩ <;>
          exact ⟨bit, by cases fanInChild 8 _ bit <;> rfl⟩)
      (fun b => by cases flag <;> [exact h_g2 _; exact h_g1 _]) 7 h (by omega)
  have h_outV : ∀ j, Acc adj (.outV j) := fun j =>
    Acc.intro _ fun u hu => by
      rcases hu with rfl | rfl
      · exact h_eOut true j _
      · exact h_eOut false j _
  exact ⟨fun v => by
    cases v with
    | inV i => exact h_inV i
    | eIn1 i h => exact h_eIn true i h
    | eIn2 i h => exact h_eIn false i h
    | g1 v => exact h_g1 v
    | sc v => exact h_sc v
    | g2 v => exact h_g2 v
    | eOut1 j h => exact h_eOut true j h
    | eOut2 j h => exact h_eOut false j h
    | outV j => exact h_outV j⟩

private lemma ncard_fanInChild_eq_le_two {V : Type*} {deg : ℕ} (h : Fin (deg - 1))
    (f : Fin (deg - 1) ⊕ Fin deg → V) (P : V → Prop)
    (hsub : ∀ u, P u → ∃ bit : Bool, u = f (fanInChild deg h bit)) :
    {u | P u}.ncard ≤ 2 :=
  ncard_subset_pair_le (a := f (fanInChild deg h false)) (b := f (fanInChild deg h true))
    fun u hu => by
      rcases hsub u hu with ⟨bit, rfl⟩
      cases bit <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma ncard_image_subset_le {V W : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (S : Set V) (T : Set W)
    (hsub : S ⊆ f '' T) {k : ℕ} (hk : T.ncard ≤ k) : S.ncard ≤ k := by
  have hfin : (f '' T).Finite := Set.Finite.image f (Set.toFinite T)
  refine (Set.ncard_le_ncard hsub hfin).trans ?_
  rwa [Set.ncard_image_of_injective _ hf]

private lemma ncard_step_noninput_le {V W I : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (adjW : W → W → Prop)
    (v : W) (inPred : I → W → Prop) (P : I → V → Prop) (hv : ¬ ∃ i, inPred i v)
    (hind : {u' | adjW u' v}.ncard ≤ 2) :
    {u | (∃ u', u = f u' ∧ adjW u' v) ∨ ∃ i, inPred i v ∧ P i u}.ncard ≤ 2 :=
  ncard_image_subset_le f hf _ {u' | adjW u' v}
    (fun _ hu => by
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, hi, _⟩
      · exact ⟨u', hu', rfl⟩
      · exact absurd ⟨i, hi⟩ hv)
    hind

private lemma indeg_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (v : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV) :
    {u | ptcStepAdj sub sc12 fIn fOut u v}.ncard ≤ 2 := by
  let V := PTCStepV (256 * 2 ^ d) sub.nV sc12.nV
  cases v with
  | inV i =>
    have hemp : ({u | ptcStepAdj sub sc12 fIn fOut u (.inV i)} : Set V) = ∅ := by
      ext u
      simp [ptcStepAdj]
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  | eIn1 i h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eIn1 i) fun b' => .inV (fIn i b')) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 16 h bit <;> rfl)⟩
  | eIn2 i h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eIn2 i) fun b' => .inV (fIn i b')) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 16 h bit <;> rfl)⟩
  | g1 v =>
    by_cases hv : ∃ i, v = sub.inV i
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .eIn1 i ⟨0, by decide⟩) (b := .eIn1 i ⟨0, by decide⟩)
        fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, rfl⟩
      · exact absurd hu' (sub.in_src i u')
      · obtain rfl := sub.inV_inj hj
        exact Or.inl rfl
    · exact ncard_step_noninput_le PTCStepV.g1 (fun _ _ h => PTCStepV.g1.inj h)
        sub.adj v (fun i w => w = sub.inV i) (fun i u => u = .eIn1 i ⟨0, by decide⟩) hv
        (sub.indeg_le v)
  | sc v =>
    by_cases hv : ∃ i : Fin (256 * 2 ^ d),
        v = ⟨i.val, by linarith [i.isLt, sc12.hm2]⟩
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .g1 (sub.outV i)) (b := .g1 (sub.outV i)) fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, rfl⟩
      · exact absurd hu' (sc12.in_src i u')
      · have hij : i = j := Fin.ext (congrArg (Fin.val : Fin sc12.nV → ℕ) hj)
        subst hij
        exact Or.inl rfl
    · exact ncard_step_noninput_le PTCStepV.sc (fun _ _ h => PTCStepV.sc.inj h)
        sc12.adj v (fun (i : Fin (256 * 2 ^ d)) w =>
          w = ⟨i.val, by linarith [i.isLt, sc12.hm2]⟩)
        (fun i u => u = .g1 (sub.outV i)) hv (sc12.indeg_le v)
  | g2 v =>
    by_cases hv : ∃ i, v = sub.inV i
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .eIn2 i ⟨0, by decide⟩)
        (b := .sc ⟨256 * 2 ^ d + i.val, by linarith [i.isLt, sc12.hm2]⟩) fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, hju⟩
      · exact absurd hu' (sub.in_src i u')
      · obtain rfl := sub.inV_inj hj
        exact hju
    · exact ncard_step_noninput_le PTCStepV.g2 (fun _ _ h => PTCStepV.g2.inj h)
        sub.adj v (fun i w => w = sub.inV i)
        (fun i u => u = .eIn2 i ⟨0, by decide⟩ ∨
          u = .sc ⟨256 * 2 ^ d + i.val, by linarith [i.isLt, sc12.hm2]⟩) hv
        (sub.indeg_le v)
  | eOut1 j h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eOut1 j) fun b' => .g1 (sub.outV (fOut j b'))) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 8 h bit <;> rfl)⟩
  | eOut2 j h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eOut2 j) fun b' => .g2 (sub.outV (fOut j b'))) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 8 h bit <;> rfl)⟩
  | outV j =>
    refine ncard_subset_pair_le (a := .eOut1 j ⟨0, by decide⟩) (b := .eOut2 j ⟨0, by decide⟩)
      fun u hu => hu

private def ptcMappedAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    {nV : ℕ} (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (u v : Fin nV) : Prop :=
  ptcStepAdj sub sc12 fIn fOut (e.symm u) (e.symm v)

private lemma ptcMappedAdj_of_step {d nV : ℕ} {sub : PTCData d} {sc12 : SCData (256 * 2 ^ d)}
    {fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d))}
    {fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)}
    {e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV}
    {u v : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV}
    (h : ptcStepAdj sub sc12 fIn fOut u v) :
    ptcMappedAdj sub sc12 fIn fOut e (e u) (e v) := by
  dsimp only [ptcMappedAdj]
  rwa [e.symm_apply_apply, e.symm_apply_apply]

private lemma card_inter_add_card_inter_le_of_disjoint {α : Type*} [DecidableEq α]
    (A S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂) :
    (A ∩ S₁).card + (A ∩ S₂).card ≤ A.card := by
  have hdisj' : Disjoint (A ∩ S₁) (A ∩ S₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdisj']
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)

private lemma placedSet_card_cast {nV m₁ m₂ : ℕ} {G : Digraph (Fin nV)}
    (h : m₁ = m₂) (tr : PebblingTrace G) (a b : ℕ) (f : Fin m₁ → Fin nV) :
    (placedSet tr a b fun i : Fin m₂ => f (Fin.cast h.symm i)).card =
      (placedSet tr a b f).card := by
  refine Finset.card_bij (fun i _ => Fin.cast h.symm i) ?_ ?_ ?_
  · intro i hi
    rw [mem_placedSet] at hi ⊢
    exact hi
  · intro i1 _ i2 _ heq
    exact Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) heq)
  · intro j hj
    refine ⟨Fin.cast h j, ?_, Fin.ext rfl⟩
    rw [mem_placedSet] at hj ⊢
    exact hj

private def ptcStepSub {m nSub nSC : ℕ} : Bool → Fin nSub → PTCStepV m nSub nSC
  | true, v => .g1 v
  | false, v => .g2 v

private def ptcStepEOut {m nSub nSC : ℕ} :
    Bool → Fin (2 * m) → Fin (8 - 1) → PTCStepV m nSub nSC
  | true, j, h => .eOut1 j h
  | false, j, h => .eOut2 j h

private def ptcStepEIn {m nSub nSC : ℕ} :
    Bool → Fin m → Fin (16 - 1) → PTCStepV m nSub nSC
  | true, i, h => .eIn1 i h
  | false, i, h => .eIn2 i h

private def ptcStepSidePred {m nSub nSC : ℕ} (side : Bool) : PTCStepV m nSub nSC → Bool
  | .eOut1 _ _ | .g1 _ | .eIn1 _ _ => side
  | .eOut2 _ _ | .g2 _ | .eIn2 _ _ => !side
  | _ => false

private lemma ptcStepSub_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (ptcStepSub (m := m) (nSub := nSub) (nSC := nSC) side) := by
  cases side
  · exact fun _ _ h => PTCStepV.g2.inj h
  · exact fun _ _ h => PTCStepV.g1.inj h

private lemma ptcStepEOut_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (fun p : Fin (2 * m) × Fin (8 - 1) =>
      ptcStepEOut (m := m) (nSub := nSub) (nSC := nSC) side p.1 p.2) := by
  cases side <;> intro ⟨j1, h1⟩ ⟨j2, h2⟩ h <;> injection h with hj hh <;> exact Prod.ext hj hh

private lemma ptcStepEIn_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (fun p : Fin m × Fin (16 - 1) =>
      ptcStepEIn (m := m) (nSub := nSub) (nSC := nSC) side p.1 p.2) := by
  cases side <;> intro ⟨i1, h1⟩ ⟨i2, h2⟩ h <;> injection h with hi hh <;> exact Prod.ext hi hh

private lemma ptcStepSub_adj {d nV : ℕ} {sub : PTCData d} {sc12 : SCData (256 * 2 ^ d)}
    {fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d))}
    {fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)}
    {e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV} (side : Bool)
    {u v : Fin sub.nV} (h : sub.adj u v) :
    ptcMappedAdj sub sc12 fIn fOut e (e (ptcStepSub side u)) (e (ptcStepSub side v)) := by
  cases side <;> exact ptcMappedAdj_of_step (Or.inl ⟨u, rfl, h⟩)

private lemma ptcSub_traceSlice {d nV : ℕ} (sub : PTCData d) {G : Digraph (Fin nV)}
    (tr : PebblingTrace G) {a0 b0 B : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (eSub : Fin sub.nV → Fin nV) (heSub_inj : Function.Injective eSub)
    (heSub_adj : ∀ u v, sub.adj u v → G.Adj (eSub u) (eSub v))
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image eSub).card ≤ B)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 fun j => eSub (sub.outV j)).card) :
    ∃ s0 : TraceSlice G ⟨sub.adj⟩ tr a0 (a0 + (b0 - a0)) eSub,
      (s0.sub.cfg 0).card ≤ B ∧
      14 * 2 ^ d ≤ (placedSet s0.sub 0 s0.sub.len sub.outV).card := by
  have : Nonempty (Fin sub.nV) := ⟨⟨0, lt_of_lt_of_le (by positivity) sub.nV_ge⟩⟩
  obtain ⟨s0⟩ := exists_traceSlice (G := G) (H := ⟨sub.adj⟩)
    tr a0 eSub heSub_inj heSub_adj (b0 - a0) (by omega)
  have hba : a0 + (b0 - a0) = b0 := by omega
  have hcfg0 : (s0.sub.cfg 0).card ≤ B := by
    rw [← s0.count_a, s0.cfg_eq a0 le_rfl (by omega)]
    refine le_trans (Finset.card_le_card_of_injOn eSub (fun u hu => ?_)
      (fun _ _ _ _ h => heSub_inj h)) hcfg
    exact Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hout0 : 14 * 2 ^ d ≤ (placedSet s0.sub 0 s0.sub.len sub.outV).card := by
    rw [s0.placed_total sub.outV, hba]
    exact hout
  exact ⟨s0, hcfg0, hout0⟩

private lemma ptcSub_conc {d nV : ℕ} (sub : PTCData d) {G : Digraph (Fin nV)}
    (tr : PebblingTrace G) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (eSub : Fin sub.nV → Fin nV) (heSub_inj : Function.Injective eSub)
    (heSub_adj : ∀ u v, sub.adj u v → G.Adj (eSub u) (eSub v))
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image eSub).card ≤ 6 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 fun j => eSub (sub.outV j)).card) :
    42 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => eSub (sub.inV i)).card := by
  obtain ⟨s0, hcfg0, hout0⟩ :=
    ptcSub_traceSlice sub tr hab hb0 eSub heSub_inj heSub_adj hcfg hout
  have hba : a0 + (b0 - a0) = b0 := by omega
  have hconc := sub.conc_prop s0.sub (Nat.zero_le _) le_rfl hcfg0 hout0
  rw [s0.placed_total sub.inV, hba] at hconc
  exact hconc

private lemma ptcSub_interval {d nV : ℕ} (sub : PTCData d) {G : Digraph (Fin nV)}
    (tr : PebblingTrace G) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (eSub : Fin sub.nV → Fin nV) (heSub_inj : Function.Injective eSub)
    (heSub_adj : ∀ u v, sub.adj u v → G.Adj (eSub u) (eSub v))
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image eSub).card ≤ 3 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 fun j => eSub (sub.outV j)).card) :
    ∃ w1 w2, a0 ≤ w1 ∧ w1 < w2 ∧ w2 ≤ b0 ∧
      (∀ t, w1 < t → t ≤ w2 → 2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image eSub).card) ∧
      42 * 2 ^ d ≤ (placedSet tr w1 w2 fun i => eSub (sub.inV i)).card := by
  obtain ⟨s0, hcfg0, hout0⟩ :=
    ptcSub_traceSlice sub tr hab hb0 eSub heSub_inj heSub_adj hcfg hout
  have hba : a0 + (b0 - a0) = b0 := by omega
  obtain ⟨r1, r2, hr1, hr12, hr2, hcard_sub, hin_sub⟩ :=
    sub.interval_prop s0.sub (Nat.zero_le _) le_rfl hcfg0 hout0
  let w1 := s0.stepTime ⟨r1, by omega⟩
  let w2 := s0.stepTime ⟨r2 - 1, by omega⟩ + 1
  have hw1_rng := s0.stepTime_range ⟨r1, by omega⟩
  have hw2_rng := s0.stepTime_range ⟨r2 - 1, by omega⟩
  have hw12 : w1 < w2 := by
    by_contra hle
    push Not at hle
    have hc := s0.count_mono (by omega) hle (by omega)
    rw [s0.count_stepTime ⟨r1, by omega⟩, s0.count_stepTime_succ ⟨r2 - 1, by omega⟩] at hc
    dsimp only at hc
    omega
  refine ⟨w1, w2, hw1_rng.1, hw12, by omega, fun t ht1 ht2 => ?_, ?_⟩
  · have hc1 : r1 + 1 ≤ s0.count t := by
      have h := s0.count_mono (by omega) ht1 (by omega)
      rwa [s0.count_stepTime_succ ⟨r1, by omega⟩] at h
    have hc2 : s0.count t ≤ r2 := by
      have h := s0.count_mono (by omega) ht2 (by omega)
      rw [s0.count_stepTime_succ ⟨r2 - 1, by omega⟩] at h
      dsimp only at h
      omega
    have hc_card := hcard_sub (s0.count t) (by omega) hc2
    rw [s0.cfg_eq t (by omega) (by omega)] at hc_card
    refine hc_card.trans (Finset.card_le_card_of_injOn eSub (fun u hu => ?_)
      (fun _ _ _ _ h => heSub_inj h))
    exact Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩
  · exact hin_sub.trans (Finset.card_le_card (s0.placed_sub sub.inV r1 r2 hr12 hr2))

private lemma expander_fanIn_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L R deg k1 k2 c1 c2 : ℕ} (hb : b ≤ tr.len) (hdeg : 2 ≤ deg)
    (f : Fin L → Fin deg → Fin R)
    (hf : ∀ S : Finset (Fin L), k1 ≤ S.card →
      k2 ≤ (S.biUnion fun x => Finset.univ.image (f x)).card)
    (eL : Fin L → V) (eR : Fin R → V) (eTree : Fin L → Fin (deg - 1) → V)
    (heR : Function.Injective eR)
    (heTree : Function.Injective fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2)
    (htgt : ∀ l, G.Adj (eTree l ⟨0, by omega⟩) (eL l))
    (htree : ∀ l h bit, G.Adj (match fanInChild deg h bit with
      | .inl h' => eTree l h'
      | .inr b' => eR (f l b')) (eTree l h))
    (hL : k1 + (tr.cfg a ∩ Finset.univ.image
      fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2).card ≤ (placedSet tr a b eL).card)
    (hR : (tr.cfg a ∩ Finset.univ.image eR).card ≤ c2) (hc : c1 + c2 ≤ k2) :
    c1 ≤ (placedSet tr a b eR).card := by
  obtain ⟨S', _, hS'_card, hN_card⟩ :=
    bipartite_fanIn_target_placed tr (a := a) hb hdeg f eL eR eTree heR heTree htgt htree
  have h2 := hf S' (by omega)
  omega

private lemma ptcStep_eOut_placed {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hout : 8 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) => e (ptcStepEOut side p.1 p.2))).card ≤
        (placedSet tr a0 b0 fun j => e (.outV j)).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image fun v => e (ptcStepSub side (sub.outV v))).card ≤
        6 * 2 ^ d) :
    20 * 2 ^ d ≤ (placedSet tr a0 b0 fun v => e (ptcStepSub side (sub.outV v))).card :=
  expander_fanIn_placed tr hb0 (by decide) fOut hfOut
    (fun j => e (.outV j)) (fun v => e (ptcStepSub side (sub.outV v)))
    (fun j h => e (ptcStepEOut side j h))
    ((e.injective.comp (ptcStepSub_inj side)).comp sub.outV_inj)
    (e.injective.comp (ptcStepEOut_inj side))
    (fun j => by cases side <;> [exact ptcMappedAdj_of_step (Or.inr rfl);
      exact ptcMappedAdj_of_step (Or.inl rfl)])
    (fun j h bit => by
      cases side <;> cases hfc : fanInChild 8 h bit <;>
        exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc]; rfl⟩)
    hout hcfg (by omega)

private lemma ptcStep_eIn_placed {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hin : 20 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) => e (ptcStepEIn side p.1 p.2))).card ≤
        (placedSet tr a0 b0 fun i => e (ptcStepSub side (sub.inV i))).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card :=
  expander_fanIn_placed tr hb0 (by decide) fIn hfIn
    (fun i => e (ptcStepSub side (sub.inV i))) (fun i => e (.inV i))
    (fun i h => e (ptcStepEIn side i h))
    (e.injective.comp fun _ _ h => PTCStepV.inV.inj h)
    (e.injective.comp (ptcStepEIn_inj side))
    (fun i => by cases side <;> [exact ptcMappedAdj_of_step (Or.inr ⟨i, rfl, Or.inl rfl⟩);
      exact ptcMappedAdj_of_step (Or.inr ⟨i, rfl, rfl⟩)])
    (fun i h bit => by
      cases side <;> (cases hfc : fanInChild 16 h bit <;>
        [exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc, ptcStepEIn]⟩;
          exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc]⟩]))
    hin hcfg (by omega)

private lemma ptcStep_eIn_placed_of_low_cfg {d nV : ℕ} (sub : PTCData d)
    (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    {a0 b0 : ℕ} (hb0 : b0 ≤ tr.len) (hcfg : (tr.cfg a0).card < 2 * 2 ^ d)
    (hpl : 22 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (ptcStepSub side (sub.inV i))).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  have hle : ∀ S : Finset (Fin nV), (tr.cfg a0 ∩ S).card ≤ 2 * 2 ^ d := fun S =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  exact ptcStep_eIn_placed sub sc12 fIn fOut hfIn e side tr a0 hb0
    (by
      have := hle (Finset.univ.image
        fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) => e (ptcStepEIn side p.1 p.2))
      omega)
    (by have := hle (Finset.univ.image fun i => e (.inV i)); omega)

private lemma ptcStep_branch_conc_side {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV) (side : Bool)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a0 b0 B : ℕ}
    (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hS : (tr.cfg a0 ∩ Finset.univ.filter fun u => ptcStepSidePred side (e.symm u) = true).card ≤ B)
    (hc_in : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 fun j => e (.outV j)).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  have hsub : ∀ {T : Type} [Fintype T] (g : T → PTCStepV (256 * 2 ^ d) sub.nV sc12.nV),
      (∀ x, ptcStepSidePred side (g x) = true) →
      (tr.cfg a0 ∩ Finset.univ.image fun x => e (g x)).card ≤ B := by
    intro T _ g hg
    refine le_trans (Finset.card_le_card (Finset.inter_subset_inter_left fun u hu => ?_)) hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [e.symm_apply_apply]
    exact hg x
  have hc_eOut := hsub (fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) =>
    ptcStepEOut side p.1 p.2) (fun _ => by cases side <;> rfl)
  have hc_sub := hsub (ptcStepSub side) (fun _ => by cases side <;> rfl)
  have hc_subOut := hsub (fun v => ptcStepSub side (sub.outV v)) (fun _ => by cases side <;> rfl)
  have hc_eIn := hsub (fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) =>
    ptcStepEIn side p.1 p.2) (fun _ => by cases side <;> rfl)
  have hgo_pl := ptcStep_eOut_placed sub sc12 fIn fOut hfOut e side tr a0 hb0 (by omega) (by omega)
  have hgi_pl := ptcSub_conc sub tr hab hb0 (fun v => e (ptcStepSub side v))
    (e.injective.comp (ptcStepSub_inj side)) (fun _ _ h => ptcStepSub_adj side h)
    (by omega) (by omega)
  exact ptcStep_eIn_placed sub sc12 fIn fOut hfIn e side tr a0 hb0 (by omega) hc_in

private lemma ptcStep_branch_conc {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a0 b0 B : ℕ}
    (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hcard : (tr.cfg a0).card ≤ 2 * B)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 fun j => e (.outV j)).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  let S1 : Finset (Fin nV) := Finset.univ.filter fun u => ptcStepSidePred true (e.symm u) = true
  let S2 : Finset (Fin nV) := Finset.univ.filter fun u => ptcStepSidePred false (e.symm u) = true
  have hS_disj : Disjoint S1 S2 := Finset.disjoint_left.2 fun u h1 h2 => by
    have h1' := (Finset.mem_filter.1 h1).2
    have h2' := (Finset.mem_filter.1 h2).2
    cases h : e.symm u <;> simp [ptcStepSidePred, h] at h1' h2'
  have hsum := card_inter_add_card_inter_le_of_disjoint (tr.cfg a0) S1 S2 hS_disj
  have hc_in : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  by_cases h12 : (tr.cfg a0 ∩ S1).card ≤ (tr.cfg a0 ∩ S2).card
  · exact ptcStep_branch_conc_side sub sc12 fIn fOut hfIn hfOut e true tr hab hb0 hB
      (by dsimp only [S1] at hsum h12; omega) hc_in hout
  · exact ptcStep_branch_conc_side sub sc12 fIn fOut hfIn hfOut e false tr hab hb0 hB
      (by dsimp only [S2] at hsum h12; omega) hc_in hout

private lemma ptcStep_interval_drop_right {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {v1 v2 t_f : ℕ}
    (hv1_tf : v1 < t_f) (htf_v2 : t_f ≤ v2) (hv2_len : v2 ≤ tr.len)
    (htf_c : (tr.cfg t_f).card < 2 * 2 ^ d)
    (hv_card : ∀ t, v1 < t → t ≤ v2 →
      2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image fun v => e (ptcStepSub false v)).card)
    (htf_right : 20 * 2 ^ d ≤
      (placedSet tr t_f v2 fun i => e (ptcStepSub false (sub.inV i))).card) :
    ∃ t₁ t₂, t_f ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ v2 ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ fun i => e (.inV i)).card := by
  have hcfg_tf_le : ∀ S : Finset (Fin nV), (tr.cfg t_f ∩ S).card ≤ 2 * 2 ^ d := fun S =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  let e_sc : Fin sc12.nV → Fin nV := fun v => e (.sc v)
  let e_sc_out : Fin (256 * 2 ^ d) → Fin nV := fun y =>
    e_sc ⟨256 * 2 ^ d + y.val, by linarith [y.isLt, sc12.hm2]⟩
  let e_sc_in : Fin (256 * 2 ^ d) → Fin nV := fun x =>
    e_sc ⟨x.val, by linarith [x.isLt, sc12.hm2]⟩
  have he_sc_inj : Function.Injective e_sc := e.injective.comp fun _ _ h => PTCStepV.sc.inj h
  have he_sc_adj : ∀ u v, sc12.adj u v → ptcMappedAdj sub sc12 fIn fOut e (e_sc u) (e_sc v) :=
    fun u v huv => ptcMappedAdj_of_step (Or.inl ⟨u, rfl, huv⟩)
  have he_sc_out_inj : Function.Injective e_sc_out := fun y1 y2 h => by
    have h' := congrArg Fin.val (he_sc_inj h)
    dsimp only at h'
    exact Fin.ext (by omega)
  have hsc_out_pl : 18 * 2 ^ d ≤ (placedSet tr t_f v2 e_sc_out).card := by
    have hpl := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len e_sc_out
      (fun i => e (ptcStepSub false (sub.inV i))) he_sc_out_inj
      (fun i => ptcMappedAdj_of_step (Or.inr ⟨i, rfl, Or.inr rfl⟩))
    have hc := hcfg_tf_le (Finset.univ.image e_sc_out)
    omega
  have hsc_in_pl : 16 * 2 ^ d ≤ (placedSet tr t_f v2 e_sc_in).card := by
    have hpl := sc_isPlaced_lower tr hv2_len sc12 e_sc he_sc_inj he_sc_adj (a := t_f) (b := v2)
    have hc := hcfg_tf_le (Finset.univ.image e_sc)
    dsimp only [e_sc_out, e_sc_in] at hsc_out_pl ⊢
    omega
  have hg1o_pl : 14 * 2 ^ d ≤
      (placedSet tr t_f v2 fun j => e (ptcStepSub true (sub.outV j))).card := by
    have hpl := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len
      (fun j => e (ptcStepSub true (sub.outV j))) e_sc_in
      ((e.injective.comp (ptcStepSub_inj true)).comp sub.outV_inj)
      (fun j => ptcMappedAdj_of_step (Or.inr ⟨j, rfl, rfl⟩))
    have hc := hcfg_tf_le (Finset.univ.image fun j => e (ptcStepSub true (sub.outV j)))
    omega
  obtain ⟨w1, w2, hw1_lo, hw12, hw2_hi, hw_card, hg1i_pl⟩ :=
    ptcSub_interval sub tr htf_v2 hv2_len (fun v => e (ptcStepSub true v))
      (e.injective.comp (ptcStepSub_inj true)) (fun _ _ h => ptcStepSub_adj true h)
      (by have := hcfg_tf_le (Finset.univ.image fun v => e (ptcStepSub true v)); omega) hg1o_pl
  obtain ⟨t_low', htl'_lo, htl'_hi, htl'_c, htl'_ge⟩ :=
    exists_last_lt (f := fun t => (tr.cfg t).card) hw1_lo htf_c
  refine ⟨t_low', w2, htl'_lo, by omega, hw2_hi, fun t ht1 ht2 => ?_,
    ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e true tr (by omega) htl'_c
      (le_trans (by omega) (le_trans hg1i_pl (placedSet_card_mono tr _ htl'_hi le_rfl)))⟩
  by_cases htw1 : t ≤ w1
  · exact htl'_ge t ht1 htw1
  · have hg1c := hw_card t (by omega) ht2
    have hg2c := hv_card t (by omega) (by omega)
    have hd12_sub : Disjoint (Finset.univ.image fun v => e (ptcStepSub true v))
        (Finset.univ.image fun v => e (ptcStepSub false v)) :=
      Finset.disjoint_left.2 fun u hu1 hu2 => by
        obtain ⟨v1', _, rfl⟩ := Finset.mem_image.1 hu1
        obtain ⟨v2', _, heq⟩ := Finset.mem_image.1 hu2
        cases e.injective heq
    have hle := card_inter_add_card_inter_le_of_disjoint (tr.cfg t) _ _ hd12_sub
    omega

private lemma ptcStep_interval_of_drop {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a b : ℕ}
    (hlt_ab : a < b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6 * 2 ^ d)
    (hout : 28 * 2 ^ d ≤ (placedSet tr a b fun j => e (.outV j)).card)
    (hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ fun i => e (.inV i)).card := by
  have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨t0, ht0a, ht0b, ht0c, ht0ge⟩ := exists_first_lt (by omega : a + 1 ≤ b) hdrop
  by_cases hleft : 14 * 2 ^ d ≤ (placedSet tr a t0 fun j => e (.outV j)).card
  · have ht0_gt : a + 1 < t0 := by
      by_contra hle
      have heq : t0 = a + 1 := by omega
      have hc1 := placedSet_succ_card_le_one tr a (fun j => e (.outV j))
        (e.injective.comp fun _ _ h => PTCStepV.outV.inj h)
      rw [← heq] at hc1
      omega
    have hpeq := placedSet_pred_eq_of_card_drop tr Finset.univ (K := 2 * 2 ^ d)
      (by omega : a < t0) (by omega)
      (by rw [Finset.inter_univ]; exact ht0ge (t0 - 1) (by omega) (by omega))
      (by rw [Finset.inter_univ]; exact ht0c) (fun j => e (.outV j))
    rw [hpeq] at hleft
    exact ⟨a, t0 - 1, le_rfl, by omega, by omega, fun t ht1 ht2 => ht0ge t (by omega) (by omega),
      ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr (by omega) (by omega) (B := 3 * 2 ^ d)
        (by omega) (by omega) (by omega)⟩
  · have hsplit := placedSet_card_split tr a t0 b fun j => e (.outV j)
    have hcfg_t0_le : ∀ S : Finset (Fin nV), (tr.cfg t0 ∩ S).card ≤ 2 * 2 ^ d := fun S =>
      le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    have hg2o_pl := ptcStep_eOut_placed sub sc12 fIn fOut hfOut e false tr t0 hblen
      (by
        have := hcfg_t0_le (Finset.univ.image
          fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) => e (ptcStepEOut false p.1 p.2))
        omega)
      (by have := hcfg_t0_le (Finset.univ.image fun v => e (ptcStepSub false (sub.outV v))); omega)
    obtain ⟨v1, v2, hv1_lo, hv12, hv2_hi, hv_card, hg2i_pl⟩ :=
      ptcSub_interval sub tr ht0b hblen (fun v => e (ptcStepSub false v))
        (e.injective.comp (ptcStepSub_inj false)) (fun _ _ h => ptcStepSub_adj false h)
        (by have := hcfg_t0_le (Finset.univ.image fun v => e (ptcStepSub false v)); omega)
        (by omega)
    obtain ⟨t_low, htl_lo, htl_hi, htl_c, htl_ge⟩ :=
      exists_last_lt (f := fun t => (tr.cfg t).card) hv1_lo ht0c
    by_cases hv_drop : ∃ t, v1 + 1 ≤ t ∧ t ≤ v2 ∧ (tr.cfg t).card < 2 * 2 ^ d
    · obtain ⟨t_f, htf_lo, htf_hi, htf_c, htf_ge⟩ :=
        exists_first_lt (by omega : v1 + 1 ≤ v2) hv_drop
      by_cases htf_right : 20 * 2 ^ d ≤
          (placedSet tr t_f v2 fun i => e (ptcStepSub false (sub.inV i))).card
      · obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
          ptcStep_interval_drop_right sub sc12 fIn fOut hfIn e tr (by omega) htf_hi
            (by omega) htf_c hv_card htf_right
        exact ⟨t₁, t₂, by omega, ht12, by omega, hhold, hin⟩
      · have hsplit2 := placedSet_card_split tr v1 t_f v2 fun i => e (ptcStepSub false (sub.inV i))
        have htf_left : 22 * 2 ^ d ≤
            (placedSet tr v1 t_f fun i => e (ptcStepSub false (sub.inV i))).card := by omega
        have htf_gt : v1 + 1 < t_f := by
          by_contra hle
          have heq : t_f = v1 + 1 := by omega
          have hc1 := placedSet_succ_card_le_one tr v1 (fun i => e (ptcStepSub false (sub.inV i)))
            ((e.injective.comp (ptcStepSub_inj false)).comp sub.inV_inj)
          rw [← heq] at hc1
          omega
        have hpeq2 := placedSet_pred_eq_of_card_drop tr Finset.univ (K := 2 * 2 ^ d)
          (by omega : v1 < t_f) (by omega)
          (by rw [Finset.inter_univ]; exact htf_ge (t_f - 1) (by omega) (by omega))
          (by rw [Finset.inter_univ]; exact htf_c) (fun i => e (ptcStepSub false (sub.inV i)))
        rw [hpeq2] at htf_left
        refine ⟨t_low, t_f - 1, by omega, by omega, by omega, fun t ht1 ht2 => ?_,
          ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e false tr (by omega) htl_c
            (le_trans htf_left (placedSet_card_mono tr _ htl_hi le_rfl))⟩
        by_cases htv1 : t ≤ v1
        · exact htl_ge t ht1 htv1
        · exact htf_ge t (by omega) (by omega)
    · push Not at hv_drop
      refine ⟨t_low, v2, by omega, by omega, hv2_hi, fun t ht1 ht2 => ?_,
        ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e false tr (by omega) htl_c
          (le_trans (by omega) (le_trans hg2i_pl (placedSet_card_mono tr _ htl_hi le_rfl)))⟩
      by_cases htv1 : t ≤ v1
      · exact htl_ge t ht1 htv1
      · exact hv_drop t (by omega) ht2

private lemma ptcStep_props {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    {nV : ℕ} (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV) :
    have hm_eq : 2 * (256 * 2 ^ d) = 256 * 2 ^ (d + 1) := by rw [pow_succ]; ring
    let adj := ptcMappedAdj sub sc12 fIn fOut e
    let inF : Fin (256 * 2 ^ (d + 1)) → Fin nV := fun i => e (.inV (Fin.cast hm_eq.symm i))
    let outF : Fin (256 * 2 ^ (d + 1)) → Fin nV := fun j => e (.outV (Fin.cast hm_eq.symm j))
    (∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ}, a ≤ b → b ≤ tr.len →
      (tr.cfg a).card ≤ 6 * 2 ^ (d + 1) → 14 * 2 ^ (d + 1) ≤ (placedSet tr a b outF).card →
      42 * 2 ^ (d + 1) ≤ (placedSet tr a b inF).card) ∧
    (∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ}, a ≤ b → b ≤ tr.len →
      (tr.cfg a).card ≤ 3 * 2 ^ (d + 1) → 14 * 2 ^ (d + 1) ≤ (placedSet tr a b outF).card →
      ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
        (∀ t, t₁ < t → t ≤ t₂ → 2 ^ (d + 1) ≤ (tr.cfg t).card) ∧
        42 * 2 ^ (d + 1) ≤ (placedSet tr t₁ t₂ inF).card) := by
  intro hm_eq adj inF outF
  have h2pow : 2 ^ (d + 1) = 2 * 2 ^ d := by
    rw [pow_succ]
    ring
  constructor
  · intro tr a b hab hblen hcfg hout
    rw [placedSet_card_cast hm_eq tr a b fun j => e (.outV j)] at hout
    rw [placedSet_card_cast hm_eq tr a b fun i => e (.inV i)]
    have hres := ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr hab hblen (B := 6 * 2 ^ d)
      le_rfl (by omega) (by omega)
    omega
  · intro tr a b hab hblen hcfg hout
    rw [placedSet_card_cast hm_eq tr a b fun j => e (.outV j)] at hout
    have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hlt_ab : a < b := by
      by_contra hle
      have heq : a = b := by omega
      subst heq
      rw [placedSet_self, Finset.card_empty] at hout
      omega
    by_cases hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d
    · obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
        ptcStep_interval_of_drop sub sc12 fIn fOut hfIn hfOut e tr hlt_ab hblen
          (by omega) (by omega) hdrop
      refine ⟨t₁, t₂, ht1, ht12, ht2, fun t h1 h2 => by have := hhold t h1 h2; omega, ?_⟩
      rw [placedSet_card_cast hm_eq tr t₁ t₂ fun i => e (.inV i)]
      omega
    · push Not at hdrop
      refine ⟨a, b, le_rfl, hlt_ab, le_rfl,
        fun t ht1 ht2 => by have := hdrop t (by omega) ht2; omega, ?_⟩
      rw [placedSet_card_cast hm_eq tr a b fun i => e (.inV i)]
      have hres := ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr hab hblen (B := 3 * 2 ^ d)
        (by omega) (by omega) (by omega)
      omega

private theorem ptcStep_cast_in_expander {d : ℕ}
    {fIn0 : Fin (256 * 2 ^ d) → Fin 16 → Fin (512 * 2 ^ d)}
    (hfIn0 : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn0 x)).card)
    (h512 : 512 * 2 ^ d = 2 * (256 * 2 ^ d)) (S : Finset (Fin (256 * 2 ^ d)))
    (hS : 20 * 2 ^ d ≤ S.card) :
    96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image fun b => Fin.cast h512 (fIn0 x b)).card := by
  have hbi : (S.biUnion fun x => Finset.univ.image fun b => Fin.cast h512 (fIn0 x b)) =
      (S.biUnion fun x => Finset.univ.image (fIn0 x)).image (Fin.cast h512) := by
    ext y; simp
  rw [hbi, Finset.card_image_of_injective _
    (show Function.Injective (Fin.cast h512) from
      fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))]
  exact hfIn0 S hS

private theorem ptcStep_cast_out_expander {d : ℕ}
    {fOut0 : Fin (512 * 2 ^ d) → Fin 8 → Fin (256 * 2 ^ d)}
    (hfOut0 : ∀ S : Finset (Fin (512 * 2 ^ d)), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut0 x)).card)
    (h512 : 512 * 2 ^ d = 2 * (256 * 2 ^ d)) (S : Finset (Fin (2 * (256 * 2 ^ d))))
    (hS : 8 * 2 ^ d ≤ S.card) :
    26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut0 (Fin.cast h512.symm x))).card := by
  let S0 := S.image (Fin.cast h512.symm)
  have hS0 : 8 * 2 ^ d ≤ S0.card := by
    rw [Finset.card_image_of_injective _
      (show Function.Injective (Fin.cast h512.symm) from
        fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))]
    exact hS
  have hbi : (S.biUnion fun x => Finset.univ.image (fOut0 (Fin.cast h512.symm x))) =
      S0.biUnion fun x => Finset.univ.image (fOut0 x) := by
    ext y; simp [S0]
  rw [hbi]
  exact hfOut0 S0 hS0

private theorem ptcStep_nV_bounds {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d)) :
    2 ^ (d + 1 + 8) ≤ ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ∧
    ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ≤ (256 + 488 * (d + 1)) * 2 ^ (d + 1 + 8) := by
  let m := 256 * 2 ^ d
  have hsub_ge := sub.nV_ge
  have hsub_le := sub.nV_le
  have hsc : sc12.nV ≤ 108 * m := sc12.nV_le
  have hm_pow : m = 2 ^ (d + 8) := by
    dsimp only [m]
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, add_comm]
  have hpow : 2 ^ (d + 1 + 8) = 2 * 2 ^ (d + 8) := by
    rw [show d + 1 + 8 = (d + 8) + 1 by omega, pow_succ]
    ring
  have hstep_sum : ptcStepSize m sub.nV sc12.nV = 62 * m + 2 * sub.nV + sc12.nV := by
    dsimp only [ptcStepSize]
    ring
  refine ⟨by rw [hstep_sum, hpow]; omega, ?_⟩
  rw [hstep_sum, hpow]
  nlinarith

private theorem ptcStep_mapped_indeg_le {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃
      Fin (ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV))
    (v : Fin (ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV)) :
    {u | ptcMappedAdj sub sc12 fIn fOut e u v}.ncard ≤ 2 := by
  have himg : {u | ptcMappedAdj sub sc12 fIn fOut e u v} =
      e '' {u' | ptcStepAdj sub sc12 fIn fOut u' (e.symm v)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, ptcMappedAdj]
    exact ⟨fun h => ⟨e.symm u, h, e.apply_symm_apply u⟩,
      fun ⟨u', hu', heq⟩ => heq ▸ by simpa only [e.symm_apply_apply] using hu'⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]
  exact indeg_ptcStepAdj sub sc12 fIn fOut (e.symm v)

private noncomputable def ptcDataStep (d : ℕ) (sub : PTCData d) : PTCData (d + 1) :=
  let m := 256 * 2 ^ d
  have hm_pos : 1 ≤ m := by have := @Nat.one_le_two_pow d; omega
  let sc12 := valiantSCData m hm_pos
  let fIn0 := (exists_in_expander d).choose
  let fOut0 := (exists_out_expander d).choose
  have h512 : 512 * 2 ^ d = 2 * m := by dsimp only [m]; ring
  have hm_eq : 2 * m = 256 * 2 ^ (d + 1) := by dsimp only [m]; rw [pow_succ]; ring
  let fIn : Fin m → Fin 16 → Fin (2 * m) := fun i b => Fin.cast h512 (fIn0 i b)
  let fOut : Fin (2 * m) → Fin 8 → Fin m := fun j b => fOut0 (Fin.cast h512.symm j) b
  let e := ptcStepEquiv m sub.nV sc12.nV
  have hbounds := ptcStep_nV_bounds sub sc12
  have hprops := ptcStep_props sub sc12 fIn fOut
    (ptcStep_cast_in_expander (exists_in_expander d).choose_spec h512)
    (ptcStep_cast_out_expander (exists_out_expander d).choose_spec h512) e
  { nV := ptcStepSize m sub.nV sc12.nV
    nV_ge := hbounds.1
    nV_le := hbounds.2
    adj := ptcMappedAdj sub sc12 fIn fOut e
    wf := Subrelation.wf (fun h => h) (InvImage.wf e.symm (wf_ptcStepAdj sub sc12 fIn fOut))
    indeg_le := ptcStep_mapped_indeg_le sub sc12 fIn fOut e
    inV := fun i => e (.inV (Fin.cast hm_eq.symm i))
    outV := fun j => e (.outV (Fin.cast hm_eq.symm j))
    inV_inj := fun _ _ h => by
      have h' := e.injective h
      injection h' with h''
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h'')
    outV_inj := fun _ _ h => by
      have h' := e.injective h
      injection h' with h''
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h'')
    in_src := fun i u hadj => by
      dsimp only [ptcMappedAdj] at hadj
      rw [e.symm_apply_apply] at hadj
      exact hadj
    conc_prop := hprops.1
    interval_prop := hprops.2 }

private noncomputable def ptcData : (d : ℕ) → PTCData d
  | 0 => ptcDataZero
  | d + 1 => ptcDataStep d (ptcData d)

/-! ### 6. Distinguished-target Paul–Tarjan–Celoni DAGs and asymptotic lower bound -/

private lemma ptcData_nV_ge_two_pow : ∀ d : ℕ, 2 ^ (d + 16) ≤ (ptcData d).nV
  | 0 => by
    have h0 : (ptcData 0).nV = 65536 := rfl
    rw [h0]
    norm_num
  | d + 1 => by
    have ih := ptcData_nV_ge_two_pow d
    have hstep : 2 * (ptcData d).nV ≤ (ptcData (d + 1)).nV := by
      change 2 * (ptcData d).nV ≤ ptcStepSize (256 * 2 ^ d) (ptcData d).nV _
      dsimp only [ptcStepSize]
      omega
    have hpow : 2 ^ (d + 1 + 16) = 2 * 2 ^ (d + 16) := by
      rw [show d + 1 + 16 = (d + 16) + 1 by omega, pow_succ]
      ring
    omega

private lemma two_pow_eq_256_mul {k : ℕ} (hk : 8 ≤ k) : 2 ^ k = 256 * 2 ^ (k - 8) := by
  calc 2 ^ k = 2 ^ (8 + (k - 8)) := by congr 1; omega
    _ = 2 ^ 8 * 2 ^ (k - 8) := Nat.pow_add _ _ _
    _ = 256 * 2 ^ (k - 8) := by norm_num

/-- Number of vertices in `ptcSinkDAG k`. For `k ≥ 8`, this combines `(ptcData (k - 8)).nV`
recursive DAG vertices with `2 ^ k - 1` binary sink-tree vertices; for `k < 8`, it is `1`. -/
noncomputable def ptcSize (k : ℕ) : ℕ :=
  if k < 8 then 1 else (ptcData (k - 8)).nV + (2 ^ k - 1)

private lemma ptcSize_pos (k : ℕ) : 0 < ptcSize k := by
  dsimp only [ptcSize]
  split_ifs with hk
  · exact Nat.one_pos
  · have hge := (ptcData (k - 8)).nV_ge
    have hpow : 0 < 2 ^ (k - 8 + 8) := by positivity
    omega

/-- For `k < 8`, `ptcSize k` is the trivial `1`-vertex size. -/
theorem ptcSize_eq_one_of_lt {k : ℕ} (hk : k < 8) : ptcSize k = 1 := by
  simp only [ptcSize, hk, ↓reduceIte]

/-- At the base level `k = 8`, `ptcSize 8 = 65791` (`65536` DAG vertices plus `255` sink-tree
vertices). -/
theorem ptcSize_eight_eq : ptcSize 8 = 65791 := by
  have h0 : (ptcData (8 - 8)).nV = 65536 := rfl
  simp only [ptcSize, show ¬ 8 < 8 by decide, ↓reduceIte, h0]
  norm_num

/-- Lower bound `2 ^ (k + 8) ≤ ptcSize k` for `k ≥ 8`. -/
theorem two_pow_add_eight_le_ptcSize {k : ℕ} (hk : 8 ≤ k) : 2 ^ (k + 8) ≤ ptcSize k := by
  have hnot : ¬ k < 8 := by omega
  simp only [ptcSize, hnot, ↓reduceIte]
  have hge := ptcData_nV_ge_two_pow (k - 8)
  rw [show k - 8 + 16 = k + 8 by omega] at hge
  omega

private theorem ptcSize_le {k : ℕ} (hk : 8 ≤ k) :
    ptcSize k ≤ (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) := by
  have hnot : ¬ k < 8 := by omega
  simp only [ptcSize, hnot, ↓reduceIte]
  have hle := (ptcData (k - 8)).nV_le
  rw [show k - 8 + 8 = k by omega] at hle
  omega

/-- Strict linear-logarithmic vertex upper bound `ptcSize k < 488 * k * 2 ^ k` for `k ≥ 8`. -/
theorem ptcSize_lt {k : ℕ} (hk : 8 ≤ k) : ptcSize k < 488 * k * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 256 + 488 * (k - 8) + 1 ≤ 488 * k := by omega
  have h3 : (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) <
      (256 + 488 * (k - 8) + 1) * 2 ^ k := by
    have hring : (256 + 488 * (k - 8) + 1) * 2 ^ k =
        (256 + 488 * (k - 8)) * 2 ^ k + 2 ^ k := by
      ring
    omega
  calc ptcSize k ≤ (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) := ptcSize_le hk
    _ < (256 + 488 * (k - 8) + 1) * 2 ^ k := h3
    _ ≤ 488 * k * 2 ^ k := Nat.mul_le_mul_right _ h2

private noncomputable def ptcSinkEquiv (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) ≃ Fin (ptcSize k) :=
  let hsz : (ptcData (k - 8)).nV + (2 ^ k - 1) = ptcSize k := by
    simp only [ptcSize, show ¬ k < 8 by omega, ↓reduceIte]
  (finAddEquiv _ _).trans (finCongr hsz)

private noncomputable def ptcSinkChild {k : ℕ} (hk : 8 ≤ k)
    (h : Fin (2 ^ k - 1)) (bit : Bool) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) :=
  match fanInChild (2 ^ k) h bit with
  | .inl h' => .inr h'
  | .inr l => .inl ((ptcData (k - 8)).outV (Fin.cast (two_pow_eq_256_mul hk) l))

private noncomputable def ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) →
      Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) → Prop
  | u, .inr h => ∃ bit : Bool, u = ptcSinkChild hk h bit
  | .inl u, .inl v => (ptcData (k - 8)).adj u v
  | .inr _, .inl _ => False

private lemma wf_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) : WellFounded (ptcSinkSumAdj k hk) := by
  let D := ptcData (k - 8)
  have h_inl : ∀ x : Fin D.nV, Acc (ptcSinkSumAdj k hk) (.inl x) := by
    intro x
    induction x using D.wf.induction with
    | h x ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases y with
      | inl u => exact ih u hy
      | inr h' => cases hy
  have h_inr : ∀ h : Fin (2 ^ k - 1), Acc (ptcSinkSumAdj k hk) (.inr h) := fun h =>
    acc_fanIn (ptcSinkSumAdj k hk) (2 ^ k) Sum.inr
      (fun l => .inl (D.outV (Fin.cast (two_pow_eq_256_mul hk) l)))
      (fun u h ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by
        dsimp only [ptcSinkChild]
        cases fanInChild (2 ^ k) h bit <;> rfl)⟩)
      (fun l => h_inl _) (2 ^ k - 1 - h.val) h le_rfl
  exact ⟨fun | .inl x => h_inl x | .inr h => h_inr h⟩

private lemma indeg_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    ∀ v, {u | ptcSinkSumAdj k hk u v}.ncard ≤ 2 := by
  let D := ptcData (k - 8)
  intro v
  cases v with
  | inl v =>
    have himg : {u | ptcSinkSumAdj k hk u (.inl v)} = Sum.inl '' {u' | D.adj u' v} := by
      ext u
      cases u with
      | inl u' =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
        rfl
      | inr h' =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, reduceCtorEq, and_false, exists_false,
          iff_false]
        intro hc
        cases hc
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact D.indeg_le v
  | inr h =>
    have hsub : {u | ptcSinkSumAdj k hk u (.inr h)} ⊆
        ({ptcSinkChild hk h true, ptcSinkChild hk h false} : Set _) := by
      intro u ⟨bit, hbit⟩
      cases bit
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.2 hbit)
      · exact Set.mem_insert_iff.2 (Or.inl hbit)
    have hpair : ({ptcSinkChild hk h true, ptcSinkChild hk h false} : Set _).ncard ≤ 2 := by
      calc ({ptcSinkChild hk h true, ptcSinkChild hk h false} : Set _).ncard
          ≤ ({ptcSinkChild hk h false} : Set _).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by rw [Set.ncard_singleton]
    exact le_trans (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)) hpair

/-- Distinguished-target Paul–Tarjan–Celoni DAG `ptcSinkDAG k` on `Fin (ptcSize k)`.
For `k ≥ 8`, it caps `(ptcData (k - 8)).adj` with a binary target tree over its `2 ^ k` outputs;
for `k < 8`, it is the edgeless `1`-vertex graph. -/
noncomputable def ptcSinkDAG (k : ℕ) : Digraph (Fin (ptcSize k)) where
  Adj u v :=
    if hk : 8 ≤ k then
      ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm u) ((ptcSinkEquiv k hk).symm v)
    else
      False

/-- Distinguished target vertex of `ptcSinkDAG k` (root `0` of the target tree when `8 ≤ k`). -/
noncomputable def ptcSink (k : ℕ) : Fin (ptcSize k) :=
  if hk : 8 ≤ k then
    ptcSinkEquiv k hk (.inr ⟨0, by
      have : 256 ≤ 2 ^ k := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega⟩)
  else
    ⟨0, ptcSize_pos k⟩

private noncomputable def ptcSinkRelIso (k : ℕ) (hk : 8 ≤ k) :
    (⟨ptcSinkSumAdj k hk⟩ : Digraph _).Adj ≃r (ptcSinkDAG k).Adj where
  toEquiv := ptcSinkEquiv k hk
  map_rel_iff' := by
    intro a b
    simp only [ptcSinkDAG, hk, ↓reduceDIte, Equiv.symm_apply_apply]

/-- `ptcSinkDAG k` is acyclic (well-founded) for all `k`. -/
theorem wellFounded_ptcSinkDAG (k : ℕ) : WellFounded (ptcSinkDAG k).Adj := by
  by_cases hk : 8 ≤ k
  · exact Subrelation.wf
      (fun h => by dsimp only [InvImage]; simpa only [ptcSinkDAG, hk, ↓reduceDIte] using h)
      (InvImage.wf (ptcSinkEquiv k hk).symm (wf_ptcSinkSumAdj k hk))
  · exact ⟨fun v => ⟨v, fun u h => by simp only [ptcSinkDAG, hk, ↓reduceDIte] at h⟩⟩

/-- Every vertex in `ptcSinkDAG k` has in-degree at most `2`. -/
theorem ncard_pred_ptcSinkDAG_le_two (k : ℕ) (v : Fin (ptcSize k)) :
    {u | (ptcSinkDAG k).Adj u v}.ncard ≤ 2 := by
  by_cases hk : 8 ≤ k
  · have himg : {u | (ptcSinkDAG k).Adj u v} =
        ptcSinkEquiv k hk '' {u' | ptcSinkSumAdj k hk u' ((ptcSinkEquiv k hk).symm v)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image, ptcSinkDAG, hk, ↓reduceDIte]
      exact ⟨fun h => ⟨(ptcSinkEquiv k hk).symm u, h, (ptcSinkEquiv k hk).apply_symm_apply u⟩,
        fun ⟨u', hu', heq⟩ => heq ▸ by simpa only [Equiv.symm_apply_apply] using hu'⟩
    rw [himg, Set.ncard_image_of_injective _ (ptcSinkEquiv k hk).injective]
    exact indeg_ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm v)
  · have hemp : {u | (ptcSinkDAG k).Adj u v} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, ptcSinkDAG, hk, ↓reduceDIte]
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

private lemma ptcSink_blackPebbling_ge_of_blackPebblable {k s : ℕ} (hk : 8 ≤ k)
    (hpb : BlackPebblable (ptcSinkDAG k) s (ptcSink k)) : 2 ^ (k - 8) ≤ s := by
  by_contra hlt
  have hs : s < 2 ^ (k - 8) := by omega
  let d := k - 8
  let D := ptcData d
  have h256 : 2 ^ k = 256 * 2 ^ d := two_pow_eq_256_mul hk
  have hk_ge2 : 2 ≤ 2 ^ k := by
    calc 2 ≤ 2 ^ 8 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let iso := ptcSinkRelIso k hk
  let sinkSum : Fin D.nV ⊕ Fin (2 ^ k - 1) := .inr ⟨0, by omega⟩
  have : Nonempty (Fin D.nV ⊕ Fin (2 ^ k - 1)) := ⟨sinkSum⟩
  have hsink_eq : iso sinkSum = ptcSink k := by
    simp only [iso, ptcSinkRelIso, RelIso.coe_fn_mk, ptcSink, hk, ↓reduceDIte, sinkSum, d, D]
  rw [← hsink_eq, blackPebblable_relIso_iff iso] at hpb
  rcases hpb with ⟨ms, c_end, hmTr, hmem⟩
  obtain ⟨tr, hlen, hcfg0, hcfg_end, hcard⟩ :=
    PebblingTrace.ofMTr (by simp only [Finset.card_empty, Nat.zero_le]) hmTr
  have hmem_end : sinkSum ∈ tr.cfg tr.len := hcfg_end ▸ hmem
  have hsink_pl : IsPlaced tr 0 tr.len sinkSum := by
    rcases mem_cfg_or_isPlaced_le tr (Nat.zero_le _) le_rfl hmem_end with h0 | hp
    · rw [hcfg0] at h0; cases h0
    · exact hp
  have h_all_out : placedSet tr 0 tr.len (fun i => .inl (D.outV i)) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [mem_placedSet]
    let l : Fin (2 ^ k) := Fin.cast h256.symm i
    have hpath : AvoidingPath ⟨ptcSinkSumAdj k hk⟩ (tr.cfg 0)
        (.inl (D.outV (Fin.cast h256 l))) sinkSum :=
      fanInAvoiding (G := ⟨ptcSinkSumAdj k hk⟩) hk_ge2 Sum.inr
        (fun l' => .inl (D.outV (Fin.cast h256 l')))
        (fun h b => ⟨b, by
          dsimp only [ptcSinkChild, D, d]
          cases fanInChild (2 ^ k) h b <;> rfl⟩)
        (fun h' => by simp [hcfg0]) l (by simp [hcfg0])
    have hcast : Fin.cast h256 l = i := Fin.ext rfl
    rw [hcast] at hpath
    exact avoidingPath_isPlaced tr le_rfl hpath hsink_pl
  have : Nonempty (Fin D.nV) :=
    ⟨⟨0, lt_of_lt_of_le (by positivity) D.nV_ge⟩⟩
  obtain ⟨sl⟩ := exists_traceSlice (G := ⟨ptcSinkSumAdj k hk⟩) (H := ⟨D.adj⟩)
    tr 0 Sum.inl Sum.inl_injective (fun u v huv => huv) tr.len (by omega)
  have hsl_cfg0 : (sl.sub.cfg 0).card ≤ 3 * 2 ^ d := by
    have h0 := sl.cfg_eq 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [sl.count_a] at h0
    rw [h0, hcfg0]
    simp
  have hsl_out : 14 * 2 ^ d ≤ (placedSet sl.sub 0 sl.sub.len D.outV).card := by
    have hpt : placedSet sl.sub 0 sl.sub.len D.outV =
        placedSet tr 0 tr.len (fun i => .inl (D.outV i)) := by
      simpa only [Nat.zero_add, Function.comp_def] using sl.placed_total D.outV
    rw [hpt, h_all_out, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t1, t2, ht1, ht12, ht2, hhold, _⟩ :=
    D.interval_prop sl.sub (Nat.zero_le _) le_rfl hsl_cfg0 hsl_out
  have ht2_pos : 0 < t2 := by omega
  let r : Fin sl.sub.len := ⟨t2 - 1, by omega⟩
  have hr_range := sl.stepTime_range r
  let tau := sl.stepTime r + 1
  have hcnt : sl.count tau = t2 := by
    have hsuc := sl.count_stepTime_succ r
    dsimp only [tau, r] at hsuc ⊢
    omega
  have hcfg_tau := sl.cfg_eq tau (by omega) (by omega)
  rw [hcnt] at hcfg_tau
  have hle_tau : (sl.sub.cfg t2).card ≤ (tr.cfg tau).card := by
    rw [hcfg_tau]
    exact Finset.card_le_card_of_injOn Sum.inl
      (fun w hw => (Finset.mem_filter.1 hw).2) (fun _ _ _ _ h => Sum.inl.inj h)
  have hge_t2 := hhold t2 ht12 le_rfl
  have hcard_tau := hcard tau (by omega)
  dsimp only [d] at hge_t2
  omega

/-- No-sliding black pebbling price of `ptcSinkDAG k` at `ptcSink k` is at least `2 ^ (k - 8)`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_ge {k : ℕ} (hk : 8 ≤ k) :
    2 ^ (k - 8) ≤ blackPebblingPrice (ptcSinkDAG k) (ptcSink k) := by
  have hex : BlackPebblable (ptcSinkDAG k) (Fintype.card (Fin (ptcSize k))) (ptcSink k) :=
    blackPebblable_fintypeCard (wellFounded_ptcSinkDAG k) (ptcSink k)
  exact ptcSink_blackPebbling_ge_of_blackPebblable hk (blackPebblable_blackPebblingPrice hex)

/-- Asymptotic `Ω(N / log₂ N)` black pebbling lower bound with explicit constant `1 / 124928`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_gt {k : ℕ} (hk : 8 ≤ k) :
    (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k)) <
      blackPebblingPrice (ptcSinkDAG k) (ptcSink k) := by
  have hN_ge_pow : 2 ^ (k + 8) ≤ ptcSize k := two_pow_add_eight_le_ptcSize hk
  have hN_pos : (0 : ℝ) < (ptcSize k : ℝ) := by exact_mod_cast ptcSize_pos k
  have hlog_ge : (k : ℝ) + 8 ≤ Real.logb 2 (ptcSize k : ℝ) := by
    rw [show (k : ℝ) + 8 = ((k + 8 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos, Real.rpow_natCast]
    exact_mod_cast hN_ge_pow
  have hlog_pos : 0 < Real.logb 2 (ptcSize k : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden_pos : 0 < 124928 * Real.logb 2 (ptcSize k : ℝ) := by positivity
  have hN_lt : (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast ptcSize_lt hk
  have h256 : (2 : ℝ) ^ k = 256 * (2 : ℝ) ^ (k - 8) := by
    exact_mod_cast two_pow_eq_256_mul hk
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 8) := by positivity
  have hfrac : (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k : ℝ)) <
      (2 : ℝ) ^ (k - 8) := by
    rw [div_lt_iff₀ hden_pos]
    calc (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := hN_lt
      _ = 124928 * (k : ℝ) * (2 : ℝ) ^ (k - 8) := by rw [h256]; ring
      _ < 124928 * Real.logb 2 (ptcSize k : ℝ) * (2 : ℝ) ^ (k - 8) := by nlinarith
      _ = (2 : ℝ) ^ (k - 8) * (124928 * Real.logb 2 (ptcSize k : ℝ)) := by ring
  have hprice : (2 : ℝ) ^ (k - 8) ≤ (blackPebblingPrice (ptcSinkDAG k) (ptcSink k) : ℝ) := by
    exact_mod_cast ptcSink_blackPebblingPrice_ge hk
  exact lt_of_lt_of_le hfrac hprice

/-- Arbitrarily large bounded-in-degree DAGs (`in-degree ≤ 2`) with a distinguished target vertex
witnessing the `Ω(N / log₂ N)` black pebbling lower bound ([PaulTarjanCeloni1977]). -/
theorem exists_ptcSink_blackPebblingPrice_gt (n₀ : ℕ) :
    ∃ (N : ℕ) (G : Digraph (Fin N)) (w : Fin N),
      n₀ ≤ N ∧ 2 ≤ N ∧ WellFounded G.Adj ∧ (∀ v, {u | G.Adj u v}.ncard ≤ 2) ∧
        (N : ℝ) / (124928 * Real.logb 2 N) < blackPebblingPrice G w := by
  let k := max 8 n₀
  have hk8 : 8 ≤ k := le_max_left 8 n₀
  have hkn : n₀ ≤ k := le_max_right 8 n₀
  have hk_pow : k + 8 < 2 ^ (k + 8) := Nat.lt_two_pow_self
  have hN_ge_pow := two_pow_add_eight_le_ptcSize hk8
  have h2_pow : 2 ≤ 2 ^ (k + 8) := by
    calc 2 ≤ 2 ^ 1 := by decide
      _ ≤ 2 ^ (k + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨ptcSize k, ptcSinkDAG k, ptcSink k, by omega, by omega,
    wellFounded_ptcSinkDAG k, ncard_pred_ptcSinkDAG_le_two k,
    ptcSink_blackPebblingPrice_gt hk8⟩

end Cslib.Pebbling
