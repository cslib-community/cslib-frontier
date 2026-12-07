/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EvenMansour
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security for the Even–Mansour block cipher

This module lifts the quantitative ideal-permutation security bounds of
`CslibFrontier/Crypto/Computational/EvenMansour.lean` and
`CslibFrontier/Crypto/Protocols/Cipher/EvenMansour.lean` into the resource-indexed concrete security
framework of `CslibFrontier/Crypto/Game/Concrete.lean` (`Game.IndistinguishableWithin`).

In the bidirectional ideal-permutation (strong PRP / SPRP) model, an adversary makes at most `q`
forward/inverse cipher queries and at most `p` forward/inverse primitive permutation queries. Both
the single-key variant $E_k(x) = P(x \oplus k) \oplus k$ ([DunkelmanKellerShamir2012]) and the
two-key variant $E_{k_1, k_2}(x) = P(x \oplus k_1) \oplus k_2$ ([EvenMansour1997];
[BonehShoup2023], Theorem 4.14) achieve concrete advantage at most `2 * q * p / 2 ^ n`
independently of the distinguisher's running time.

## Main definitions

* `Cslib.Crypto.EvenMansour.WithinCallBudgets`: concrete `(q, p)` separate cipher and primitive
  permutation query-budget predicate on `EvenMansourDistinguisher`.
* `Cslib.Crypto.EvenMansour.WithinProbCallBudgets`: concrete `(q, p)` query-budget predicate on
  typed randomized `ProbOracleComp` distinguishers.
* `Cslib.Crypto.EvenMansour.evenMansourBound`: concrete error surface `2 * q * p / 2 ^ n`.
* `Cslib.Crypto.EvenMansour.singleKeyOneBitProbDistinguisher`: explicit `(1, 1)`-query typed
  distinguisher witnessing exact advantage `1 / 2` at `n = 1`.

## Main results

* `Cslib.Crypto.EvenMansour.evenMansourBound_zero_left`,
  `Cslib.Crypto.EvenMansour.evenMansourBound_zero_right`,
  `Cslib.Crypto.EvenMansour.evenMansourBound_mono`,
  `Cslib.Crypto.EvenMansour.evenMansourBound_le_of_add_le`,
  `Cslib.Crypto.EvenMansour.evenMansourBound_two_pow`: monotonicity, AM–GM total-query, and
  dyadic-budget algebraic lemmas for `evenMansourBound`.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_callBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKey_callBudgets`: concrete `(q, p, ε)`
  `Game.IndistinguishableWithin` SPRP bounds for single-key and two-key Even–Mansour.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_queries`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKey_queries`: total-query specializations
  under `Game.WithinQueries`.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKeyProb_callBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKeyProb_callBudgets`: concrete `(q, p, ε)`
  `Game.IndistinguishableWithin` bounds for typed `ProbOracleComp` distinguishers.
* `Cslib.Crypto.EvenMansour.negligible_evenMansourBound`: negligibility of `evenMansourBound`
  along polynomially bounded `(Q_e, Q_π)` query schedules.
* `Cslib.Crypto.EvenMansour.singleKeyEvenMansourEquiv_bitString_one`,
  `Cslib.Crypto.EvenMansour.isProbCallBounded_singleKeyOneBitProbDistinguisher`,
  `Cslib.Crypto.EvenMansour.advantage_singleKeyOneBitProbDistinguisher_one`,
  `Cslib.Crypto.EvenMansour.not_indistinguishableWithin_singleKeyProb_of_lt_half`: concrete
  `(1, 1)`-query non-vacuity separation witness achieving exact advantage `1 / 2` at `n = 1`.

## References

* [S. Even, Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom
  Permutation*][EvenMansour1997].
* [O. Dunkelman, N. Keller, A. Shamir, *Minimalism in Cryptography: The Even–Mansour Scheme
  Revisited*][DunkelmanKellerShamir2012].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.7 (Theorem 4.14, p. 159).
-/

public section

namespace Cslib.Crypto.EvenMansour

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete resource predicates and error surface -/

/-- Separate concrete query-budget predicate at block length `n`: `adversary n []` makes at most
`r.1` bidirectional cipher queries and at most `r.2` bidirectional primitive permutation queries. -/
@[expose] def WithinCallBudgets (n : ℕ) (r : ℕ × ℕ) (adversary : EvenMansourDistinguisher) : Prop :=
  IsWordCallBounded (adversary n []) r.1 r.2

/-- Separate concrete query-budget predicate for typed randomized `ProbOracleComp` distinguishers
over `BitString n`. -/
@[expose] def WithinProbCallBudgets (n : ℕ) (r : ℕ × ℕ)
    (program : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) : Prop :=
  IsProbCallBounded (program n) r.1 r.2

/-- Concrete Even–Mansour distinguishing bound `2 * q * p / 2 ^ n` at block length `n` and query
budget pair `(q, p)`. -/
@[expose] noncomputable def evenMansourBound (n : ℕ) (r : ℕ × ℕ) : ℝ≥0 :=
  2 * (r.1 : ℝ≥0) * (r.2 : ℝ≥0) / (2 : ℝ≥0) ^ n

@[simp] theorem evenMansourBound_zero_left (n p : ℕ) : evenMansourBound n (0, p) = 0 := by
  simp [evenMansourBound]

@[simp] theorem evenMansourBound_zero_right (n q : ℕ) : evenMansourBound n (q, 0) = 0 := by
  simp [evenMansourBound]

/-- `evenMansourBound` is monotone in `(q, p)` and antitone in block length `n`. -/
theorem evenMansourBound_mono {n₁ n₂ q₁ q₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hq : q₁ ≤ q₂) (hp : p₁ ≤ p₂) :
    evenMansourBound n₂ (q₁, p₁) ≤ evenMansourBound n₁ (q₂, p₂) := by
  unfold evenMansourBound
  have hnum : 2 * (q₁ : ℝ≥0) * (p₁ : ℝ≥0) ≤ 2 * (q₂ : ℝ≥0) * (p₂ : ℝ≥0) := by
    have hq' : (q₁ : ℝ≥0) ≤ q₂ := Nat.cast_le.mpr hq
    have hp' : (p₁ : ℝ≥0) ≤ p₂ := Nat.cast_le.mpr hp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq' zero_le) hp' zero_le zero_le
  have hden : (2 : ℝ≥0) ^ n₁ ≤ (2 : ℝ≥0) ^ n₂ := pow_le_pow_right₀ (by norm_num) hn
  exact div_le_div₀ zero_le hnum (by positivity) hden

/-- When `q + p ≤ Q`, the arithmetic–geometric mean inequality yields the sharper total-query
bound `2 * q * p / 2 ^ n ≤ Q ^ 2 / 2 ^ (n + 1)`. -/
theorem evenMansourBound_le_of_add_le {n q p Q : ℕ} (h : q + p ≤ Q) :
    evenMansourBound n (q, p) ≤ (Q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (n + 1) := by
  rw [← NNReal.coe_le_coe]
  push_cast [evenMansourBound]
  have hsum : (q : ℝ) + (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h
  have hprod : 4 * (q : ℝ) * (p : ℝ) ≤ (Q : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((q : ℝ) - (p : ℝ))]
  rw [pow_succ (2 : ℝ) n, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- Dyadic simplification: for `q = 2 ^ a`, `p = 2 ^ b`, and `a + b + 1 ≤ n`,
`evenMansourBound n (2 ^ a, 2 ^ b) = 1 / 2 ^ (n - (a + b + 1))`. -/
theorem evenMansourBound_two_pow {n a b : ℕ} (h : a + b + 1 ≤ n) :
    evenMansourBound n (2 ^ a, 2 ^ b) = 1 / (2 : ℝ≥0) ^ (n - (a + b + 1)) := by
  unfold evenMansourBound
  have hnum : (2 : ℝ≥0) * ((2 ^ a : ℕ) : ℝ≥0) * ((2 ^ b : ℕ) : ℝ≥0) =
      (2 : ℝ≥0) ^ (a + b + 1) := by
    push_cast
    rw [pow_succ, pow_add]
    ring
  rw [hnum, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.add_sub_of_le h]

/-! ### Concrete `Game.IndistinguishableWithin` SPRP security bounds -/

/-- **Concrete `(q, p, ε)` SPRP security of single-key Even–Mansour**
([DunkelmanKellerShamir2012]; [BonehShoup2023], Section 4.7): every word-oracle distinguisher
making at most `q` cipher queries and at most `p` primitive permutation queries at block length `n`
has distinguishing advantage at most `2 * q * p / 2 ^ n`. -/
theorem indistinguishableWithin_singleKey_callBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinCallBudgets evenMansourBound := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using
    advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le adversary n r.1 r.2 hw

/-- **Concrete `(q, p, ε)` SPRP security of two-key Even–Mansour**
([EvenMansour1997]; [BonehShoup2023], Theorem 4.14): every word-oracle distinguisher making at most
`q` cipher queries and at most `p` primitive permutation queries at block length `n` has
distinguishing advantage at most `2 * q * p / 2 ^ n`. -/
theorem indistinguishableWithin_twoKey_callBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinCallBudgets evenMansourBound := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using
    advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le adversary n r.1 r.2 hw

/-- **Total-query concrete SPRP security of single-key Even–Mansour**: any distinguisher making at
most `Q` combined cipher and primitive queries has advantage at most `2 * Q ^ 2 / 2 ^ n`. -/
theorem indistinguishableWithin_singleKey_queries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      Game.WithinQueries (fun n Q => evenMansourBound n (Q, Q)) :=
  fun n Q adversary hQ =>
    indistinguishableWithin_singleKey_callBudgets n (Q, Q) adversary
      (IsWordCallBounded.of_isQueryBounded hQ)

/-- **Total-query concrete SPRP security of two-key Even–Mansour**: any distinguisher making at
most `Q` combined cipher and primitive queries has advantage at most `2 * Q ^ 2 / 2 ^ n`. -/
theorem indistinguishableWithin_twoKey_queries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      Game.WithinQueries (fun n Q => evenMansourBound n (Q, Q)) :=
  fun n Q adversary hQ =>
    indistinguishableWithin_twoKey_callBudgets n (Q, Q) adversary
      (IsWordCallBounded.of_isQueryBounded hQ)

/-- **Concrete `(q, p, ε)` security of typed randomized single-key Even–Mansour** over
`BitString n`. -/
theorem indistinguishableWithin_singleKeyProb_callBudgets :
    Game.IndistinguishableWithin
      (fun program n => singleKeyEvenMansourProbRealGame (program n))
      (fun program n => evenMansourProbIdealGame (program n))
      WithinProbCallBudgets evenMansourBound := by
  intro n r program hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using advantage_singleKeyEvenMansourProbRealGame_bitString_le hw

/-- **Concrete `(q, p, ε)` security of typed randomized two-key Even–Mansour** over
`BitString n`. -/
theorem indistinguishableWithin_twoKeyProb_callBudgets :
    Game.IndistinguishableWithin
      (fun program n => evenMansourProbRealGame (program n))
      (fun program n => evenMansourProbIdealGame (program n))
      WithinProbCallBudgets evenMansourBound := by
  intro n r program hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using advantage_evenMansourProbRealGame_bitString_le hw

/-! ### Negligibility of `evenMansourBound` -/

/-- For any polynomially bounded cipher and primitive query schedules `Q_e, Q_π : ℕ → ℕ`, the
concrete Even–Mansour error surface `evenMansourBound n (Q_e n, Q_π n)` is negligible. -/
theorem negligible_evenMansourBound {Q_e Q_π : ℕ → ℕ}
    (hQ_e : PolynomiallyBounded Q_e) (hQ_π : PolynomiallyBounded Q_π) :
    Negligible (fun n => evenMansourBound n (Q_e n, Q_π n)) := by
  have hle : ∀ n, ((evenMansourBound n (Q_e n, Q_π n) : ℝ≥0) : ℝ) ≤
      2 * (Q_e n : ℝ) * (Q_π n : ℝ) / (2 : ℝ) ^ n := fun n => by
    simp [evenMansourBound]
  negligible using hle

/-! ### Concrete `(1, 1)`-query non-vacuity separation witness at `n = 1` -/

/-- On 1-bit blocks (`BitString 1`), every permutation commutes with XOR, so single-key
Even–Mansour collapses to the underlying permutation `π`. -/
theorem singleKeyEvenMansourEquiv_bitString_one (π : Equiv.Perm (BitString 1))
    (k x : BitString 1) :
    singleKeyEvenMansourEquiv π k x = π x := by
  funext i
  rw [Subsingleton.elim i 0]
  simp only [singleKeyEvenMansourEquiv, evenMansourEquiv_apply, Pi.add_apply, Bool.add_eq_xor]
  by_cases hk : k 0 = false
  · have hkx : x + k = x := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [hk, Bool.add_eq_xor]
    simp [hk, hkx]
  · have hne : x + k ≠ x := by
      intro heq
      have h0 := congrFun heq 0
      cases hx : x 0 <;> simp_all [Pi.add_apply]
    have hπne : π (x + k) 0 ≠ π x 0 := by
      intro h0
      apply π.injective.ne hne
      funext j
      rw [Subsingleton.elim j 0]
      exact h0
    have hkt : k 0 = true := Bool.eq_true_of_not_eq_false hk
    cases h1 : π (x + k) 0 <;> cases h2 : π x 0 <;> simp_all

/-- Explicit `(1, 1)`-query typed randomized distinguisher comparing `E(0)` and `π(0)`. -/
@[expose] noncomputable def singleKeyOneBitProbDistinguisher (n : ℕ) :
    ProbOracleComp (EvenMansourSpec (BitString n)) Bool := do
  let yE ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inl (.forward 0))
  let yP ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inr (.forward 0))
  pure (decide (yE = yP))

/-- `singleKeyOneBitProbDistinguisher` makes at most `1` cipher query and `1` primitive
permutation query at every parameter `n`. -/
theorem isProbCallBounded_singleKeyOneBitProbDistinguisher (n : ℕ) :
    IsProbCallBounded (singleKeyOneBitProbDistinguisher n) 1 1 := by
  have hcost (c : RandomPermutation.PermQuery (BitString n) ⊕
      RandomPermutation.PermQuery (BitString n) → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (singleKeyOneBitProbDistinguisher n)
        (c (Sum.inl (.forward 0)) + c (Sum.inr (.forward 0))) := by
    unfold singleKeyOneBitProbDistinguisher
    refine (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
      (Sum.inl (.forward 0))).bind fun yE => ?_
    simpa only [Nat.add_zero] using
      (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
        (Sum.inr (.forward 0))).bind fun yP => .pure (decide (yE = yP)) 0
  exact ⟨by simpa [cipherCost] using hcost cipherCost,
    by simpa [permCost] using hcost permCost⟩

private theorem eval_perm_apply_uniform {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (x : G) :
    (PMF.uniformOfFintype (Equiv.Perm G)).map (fun π => π x) = PMF.uniformOfFintype G := by
  set p := (PMF.uniformOfFintype (Equiv.Perm G)).map (fun π => π x)
  have hconst (y z : G) : p y = p z := by
    have hinv : p.map (Equiv.swap y z) = p := by
      rw [PMF.map_comp]
      change (PMF.uniformOfFintype (Equiv.Perm G)).map
        ((fun π : Equiv.Perm G => π x) ∘ Equiv.mulLeft (Equiv.swap y z)) = p
      rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
    calc p y
        = (p.map (Equiv.swap y z)) z := by
          symm
          rw [PMF.map_apply, tsum_eq_single y]
          · simp
          · intro a ha
            have hne : Equiv.swap y z a ≠ z := by
              simpa only [Equiv.swap_apply_left] using (Equiv.swap y z).injective.ne ha
            simp [hne.symm]
      _ = p z := by rw [hinv]
  ext y
  have hsum : (Fintype.card G : ℝ≥0∞) * p y = 1 := by
    calc (Fintype.card G : ℝ≥0∞) * p y
        = ∑ _ : G, p y := by simp
      _ = ∑ z : G, p z := Finset.sum_congr rfl fun z _ => hconst y z
      _ = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have hpos : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  have htop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [PMF.uniformOfFintype_apply, ← one_mul (p y), ← ENNReal.inv_mul_cancel hpos htop, mul_assoc,
    hsum, mul_one]

private theorem eval_singleKeyOneBitProbDistinguisher_real_one :
    singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1) = PMF.pure true := by
  simp only [pmf_norm, singleKeyEvenMansourProbRealGame, singleKeyOneBitProbDistinguisher,
    evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm,
    singleKeyEvenMansourEquiv_bitString_one, decide_true, PMF.bind_const]

private theorem eval_singleKeyOneBitProbDistinguisher_ideal_one :
    (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) true = 2⁻¹ := by
  have hstep : evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1) =
      (PMF.uniformOfFintype (BitString 1)).bind fun a =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b =>
          PMF.pure (decide (a = b)) := by
    simp only [pmf_norm, evenMansourProbIdealGame, singleKeyOneBitProbDistinguisher,
      evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm]
    rw [← eval_perm_apply_uniform (0 : BitString 1), PMF.bind_map]
    congr 1 with E : 1
    simp only [Function.comp_apply, PMF.bind_map]
    rfl
  rw [hstep, PMF.bind_apply]
  have hinner (a : BitString 1) :
      ((PMF.uniformOfFintype (BitString 1)).bind fun b => PMF.pure (decide (a = b))) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true (α := BitString 1) a]
    simp [BitString]
  simp only [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Concrete `(1, 1)`-query non-vacuity separation**: at `n = 1`,
`singleKeyOneBitProbDistinguisher` achieves exact distinguishing advantage `1 / 2` between
`singleKeyEvenMansourProbRealGame` and `evenMansourProbIdealGame`. -/
theorem advantage_singleKeyOneBitProbDistinguisher_one :
    Game.advantage (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 := by
  apply NNReal.eq
  rw [Game.coe_advantage]
  unfold Game.succProbability
  rw [eval_singleKeyOneBitProbDistinguisher_real_one, PMF.pure_apply_self, ENNReal.toNNReal_one,
    eval_singleKeyOneBitProbDistinguisher_ideal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

/-- Any concrete `Game.IndistinguishableWithin` bound for typed single-key Even–Mansour under
`(Within, r)` admitting `singleKeyOneBitProbDistinguisher` at `n = 1` with `ε 1 r < 1 / 2` is
false, witnessed via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem not_indistinguishableWithin_singleKeyProb_of_lt_half
    {Resource : Type*}
    {Within : ℕ → Resource →
      ((m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (r : Resource)
    (hw : Within 1 r singleKeyOneBitProbDistinguisher) (hε : ε 1 r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun program n => singleKeyEvenMansourProbRealGame (program n))
        (fun program n => evenMansourProbIdealGame (program n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt 1 r singleKeyOneBitProbDistinguisher hw <| by
    simpa only [advantage_singleKeyOneBitProbDistinguisher_one] using hε

end Cslib.Crypto.EvenMansour
