/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Decodable
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Gap-CDH query accounting, DH-KEM IND-CCA transfers, and distinguishing attacks

Packages concrete finite-budget security transfers (`Game.IndistinguishableWithin`,
`Game.SuccWithin`) and query-complexity bounds for the fair-coin word-level random-oracle DH-KEM
(`DecodablePrimeOrderGroupFamily.dhKEMCCAWordGame` in
`CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Decodable`), together with explicit
1-query exponent-guessing distinguishers on both the typed per-group game
(`PrimeOrderGroupFamily.dhKEMCCAGame`) and the word-level fair-coin game.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.TypedDHKEMWithin`: typed per-group query budget
  `IsQueryBounded q` for `DHKEMAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.typedGuessOneKEMAdversary`: typed 1-query distinguisher
  testing `cStar = F.generator d` and comparing `H pk` against the challenge key.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordDHKEMWithinPPT`: word-level DH-KEM adversary
  budget combining `IsOraclePPT encBool` with a uniform `q`-query bound per challenge word.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordGapCDHWithinPPT`: word-level Gap-CDH
  adversary budget combining `IsOraclePPTOn` with a uniform `q`-query bound at `input.secParam = n`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.guessUnitExpKEMWordAdversary`: uniform strict
  oracle-PPT 1-query word-level distinguisher testing `d = d₀` and `cStar = F.encode d₀ g`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dhKEMCCAGame_typedGuessOne`: exact advantage
  `(1 / F.order d) * (1 - 1 / |K|)` of `typedGuessOneKEMAdversary`.
* `Cslib.Crypto.isQueryBounded_queryDDHWord`: `queryDDHWord` makes 1 external oracle query.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isQueryBounded_dhKEMToGapCDHWord`: a `q`-query
  word-level DH-KEM adversary compiles via `dhKEMToGapCDHWord` into a `q * q + q`-query Gap-CDH
  word adversary.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMCCAWordGame_indistinguishableWithin_of_gapCDH`:
  intermediate finite-transfer step helper (explicitly documenting `#5285` / `#11120` scope:
  `WordDHKEMWithinPPT` retains uniform `IsOraclePPT` because `advantage_dhKEMCCAWordGame_le`
  uses `exists_savedCoins`) transferring `Game.SuccWithin` for `gapCDHWordGame` to
  `Game.IndistinguishableWithin` for `dhKEMCCAWordGame` with error `εGap n (q * q + q) + 4 / 2 ^ n`.
* Asymptotic corollary `negligible_advantage_dhKEMCCAWordGame_of_gapCDHWithin`
  for uniformly query-bounded polynomial schedules.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPT_guessUnitExpKEMWordAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_dhKEMCCAWordGame_guessUnitExp_ge`:
  1-query strict oracle-PPT word distinguisher achieving concrete advantage at least
  `(setup n d₀).toNNReal * (1 / F.order d₀ - 1 / 2 ^ n) * (1 - 1 / 2 ^ (keyLen n))`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  Definition 12.13 (p. 425), Construction 12.19 (p. 431), §12.4.4 (p. 434), and Theorem 12.22
  (p. 435).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private theorem isQueryBounded_bind_on_support {Query α β : Type} {spec : Query → Type}
    {p : ProbOracleComp spec α} {next : α → ProbOracleComp spec β} {n m : ℕ}
    (hp : p.IsQueryBounded n) (hnext : ∀ a ∈ OracleComp.support p, (next a).IsQueryBounded m) :
    (p >>= next).IsQueryBounded (n + m) :=
  OracleComp.IsCostBounded.bind_on_support hp hnext

private theorem isCostBounded_run_interpret_listGrowth
    {Query Query' α β : Type} {spec : Query → Type} {spec' : Query' → Type}
    (handler : (q : Query) → StateT (List β) (ProbOracleComp spec') (spec q))
    (hhandler : ∀ q (st : List β),
      ((handler q).run st).IsQueryBounded st.length ∧
      ∀ r st', (r, st') ∈ OracleComp.support ((handler q).run st) →
        st'.length ≤ st.length + 1)
    {p : ProbOracleComp spec α} {q : ℕ}
    (hp : p.IsQueryBounded q) (st : List β) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          handler) p).run st).IsQueryBounded (q * st.length + q * q) ∧
      ∀ r st', (r, st') ∈ OracleComp.support
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            handler) p).run st) → st'.length ≤ st.length + q := by
  induction hp generalizing st with
  | pure a n =>
    refine ⟨OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      (a, st) _, fun r st' hm => ?_⟩
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.support,
      OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact Nat.le_add_right _ _
  | liftBind req cont n h ih =>
    rcases req with m | query
    · have h0 : ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)) :
          StateT (List β) (ProbOracleComp spec') (Fin (m + 1))).run st).IsQueryBounded 0 := by
        simpa only [StateT.run_lift] using isQueryBounded_bind_on_support
          (ProbOracleComp.IsQueryBounded.sample (spec := spec') (ProbComp.unifFin m))
          (m := 0) fun _ _ => OracleComp.IsCostBounded.pure _ 0
      have hsup : ∀ x ∈ OracleComp.support ((StateT.lift
          (ProbOracleComp.sample (ProbComp.unifFin m)) :
          StateT (List β) (ProbOracleComp spec') (Fin (m + 1))).run st), x.2 = st := by
        rintro ⟨i, st1⟩ hm
        simp only [StateT.run_lift, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
        obtain ⟨j, _, _, rfl⟩ := hm
        rfl
      refine ⟨?_, ?_⟩
      · simpa only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, Sum.elim_inl, Nat.add_zero, Nat.zero_add] using
          isQueryBounded_bind_on_support h0 (m := n * st.length + n * n) fun p hm => by
            rw [hsup p hm]
            exact (ih p.1 st).1
      · rintro r st' hm
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hm
        obtain ⟨⟨i, st1⟩, hm1, hm2⟩ := hm
        have hst1 : st1 = st := hsup ⟨i, st1⟩ hm1
        rw [hst1] at hm2
        simpa only [Sum.elim_inl, Nat.add_zero] using (ih i st).2 r st' hm2
    · have hh := hhandler query st
      have hbind := isQueryBounded_bind_on_support hh.1
        (m := n * (st.length + 1) + n * n) fun p hm =>
          (ih p.1 p.2).1.mono (Nat.add_le_add_right
            (Nat.mul_le_mul_left n (hh.2 p.1 p.2 hm)) _)
      have hle : st.length + (n * (st.length + 1) + n * n) ≤
          (n + 1) * st.length + (n + 1) * (n + 1) := by
        nlinarith
      refine ⟨?_, ?_⟩
      · simpa only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, Sum.elim_inr] using hbind.mono hle
      · rintro r st' hm
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hm
        obtain ⟨⟨a, st1⟩, hm1, hm2⟩ := hm
        have h1 := hh.2 a st1 hm1
        have h2 := (ih a st1).2 r st' hm2
        simp only [Sum.elim_inr]
        omega

private theorem isQueryBounded_findSomeM?_opt {Query α β : Type} {spec : Query → Type}
    (select : α → ProbOracleComp spec (Option β))
    (hsel : ∀ e, (select e).IsQueryBounded 1) (t : List α) :
    (t.findSomeM? select).IsQueryBounded t.length := by
  induction t with
  | nil =>
    simpa only [List.findSomeM?_nil, List.length_nil] using
      OracleComp.IsCostBounded.pure (none : Option β) 0
  | cons e rest ih =>
    simp only [List.findSomeM?_cons, List.length_cons]
    refine (isQueryBounded_bind_on_support (hsel e) (m := rest.length) fun r _ => ?_).mono
      (Nat.add_comm 1 rest.length).le
    cases r with
    | none => exact ih
    | some v => exact (OracleComp.IsCostBounded.pure (some v) 0).mono (Nat.zero_le _)

/-- `queryDDHWord u v` makes 1 external DDH word-oracle query. -/
theorem isQueryBounded_queryDDHWord (u v : List Bool) :
    (queryDDHWord u v).IsQueryBounded 1 := by
  simpa only [queryDDHWord, OracleComp.isCostBounded_map_iff] using
    ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDDHOracleQuery ⟨u, v⟩)

private theorem isQueryBounded_simLookupWord
    (m : ℕ) (select : DHKEMSimEntry → WordOracleComp Unit (Option (List Bool)))
    (hsel : ∀ e, (select e).IsQueryBounded 1) (isDecaps : Bool) (elem : List Bool)
    (table : List DHKEMSimEntry) :
    (simLookupWord m select isDecaps elem table).IsQueryBounded table.length ∧
      ∀ r st', (r, st') ∈ OracleComp.support (simLookupWord m select isDecaps elem table) →
        st'.length ≤ table.length + 1 := by
  refine ⟨?_, ?_⟩
  · simp only [simLookupWord]
    refine (isQueryBounded_bind_on_support (isQueryBounded_findSomeM?_opt select hsel table)
      (m := 0) fun opt _ => ?_).mono (Nat.add_zero _).le
    cases opt with
    | some key => exact OracleComp.IsCostBounded.pure (key, table) 0
    | none =>
      exact isQueryBounded_bind_on_support
        (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList m)) (m := 0) fun _ _ =>
          OracleComp.IsCostBounded.pure _ 0
  · rintro r st' hm
    simp only [simLookupWord, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hm
    obtain ⟨opt, _, hm2⟩ := hm
    cases opt with
    | some key =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
      obtain ⟨_, rfl⟩ := hm2
      exact Nat.le_add_right _ _
    | none =>
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hm2
      obtain ⟨_, _, _, rfl⟩ := hm2
      exact le_rfl

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Typed per-group DH-KEM adversary budget: `adversary chal` makes at most `q` external
(`hash` / `decaps`) queries on every challenge `(h, cStar, kChal)`. -/
def TypedDHKEMWithin (d : F.Desc) (K : Type) (_ : ℕ) (q : ℕ)
    (adversary : F.DHKEMAdversary d K) : Prop :=
  ∀ chal, (adversary chal).IsQueryBounded q

/-- Typed 1-query DH-KEM distinguisher guessing `y = 1` (`cStar = F.generator d`) and comparing
`H pk` against the challenge symmetric key. -/
noncomputable def typedGuessOneKEMAdversary (d : F.Desc) (K : Type) [DecidableEq K] :
    F.DHKEMAdversary d K := fun ⟨h, cStar, kChal⟩ =>
  open Classical in
  if cStar = F.generator d then do
    let k0 ← OracleComp.query (spec := DHKEMSpec (F.Carrier d) K) (.hash h)
    return decide (k0 = kChal)
  else
    return false

theorem isQueryBounded_typedGuessOneKEMAdversary (d : F.Desc) (K : Type) [DecidableEq K] :
    F.TypedDHKEMWithin d K 0 1 (F.typedGuessOneKEMAdversary d K) := by
  classical
  intro ⟨h, cStar, kChal⟩
  by_cases hc : cStar = F.generator d
  · simp only [typedGuessOneKEMAdversary, hc, ↓reduceIte]
    exact (OracleComp.IsCostBounded.bind_on_support
      (OracleComp.IsCostBounded.query (spec := DHKEMSpec (F.Carrier d) K) (cost := fun _ => 1)
        (.hash h))
      (m := 0) fun k0 _ => OracleComp.IsCostBounded.pure (decide (k0 = kChal)) 0).mono (by simp)
  · simp only [typedGuessOneKEMAdversary, hc, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure (cost := fun _ => 1) false 1

private theorem typedGuessOneKEMAdversary_eval_eq (d : F.Desc) {K : Type} [DecidableEq K]
    (H : F.Carrier d → K) (x y : ZMod (F.order d)) (kChal : K) :
    OracleComp.interpret (fun q => PMF.pure (F.dhKEMAnswer d H x (y • F.generator d) q))
        (F.typedGuessOneKEMAdversary d K (x • F.generator d, y • F.generator d, kChal)) =
      if y = 1 then PMF.pure (decide (H (x • F.generator d) = kChal))
      else PMF.pure false := by
  classical
  have hy : y • F.generator d = F.generator d ↔ y = 1 := by
    conv_lhs => rhs; rw [← one_smul (ZMod (F.order d)) (F.generator d)]
    exact (F.smul_generator_injective d).eq_iff
  by_cases h1 : y = 1
  · have hcc : y • F.generator d = F.generator d := hy.mpr h1
    simp only [typedGuessOneKEMAdversary, hcc, ↓reduceIte]
    simp only [h1, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, dhKEMAnswer]
    rfl
  · have hcc : y • F.generator d ≠ F.generator d := fun h => h1 (hy.mp h)
    simp only [typedGuessOneKEMAdversary, hcc, ↓reduceIte, h1, OracleComp.interpret_pure]
    rfl

private theorem dhKEMCCAGame_typedGuessOne_apply (d : F.Desc) [Fintype (F.Carrier d)]
    {K : Type} [Fintype K] [Nonempty K] [DecidableEq K] (b : Bool) :
    (F.dhKEMCCAGame d (ProbComp.uniform K) (F.typedGuessOneKEMAdversary d K) b) true =
      if b then ((1 : ℝ≥0∞) / F.order d)
      else ((1 : ℝ≥0∞) / F.order d) * ((1 : ℝ≥0∞) / Fintype.card K) := by
  classical
  simp only [dhKEMCCAGame, dhKEMEncaps, ProbComp.eval_uniform,
    Probability.PMF.monad_bind_eq_bind, typedGuessOneKEMAdversary_eval_eq, PMF.bind_apply]
  have hconst : ∀ {α : Type} (p : PMF α) (c : ℝ≥0∞), (∑' a, p a * c) = c := fun p c => by
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have hsum_y (x : ZMod (F.order d)) :
      (∑' y : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d)) y) *
        (∑' H : F.Carrier d → K,
          (Probability.PMF.pi fun _ : F.Carrier d => PMF.uniformOfFintype K) H *
          (∑' r : K, (PMF.uniformOfFintype K r) *
            (if y = 1 then PMF.pure (decide (H (x • F.generator d) =
              if b then H (y • (x • F.generator d)) else r))
            else PMF.pure false) true))) =
        ((1 : ℝ≥0∞) / F.order d) *
          (if b then (1 : ℝ≥0∞) else (1 : ℝ≥0∞) / Fintype.card K) := by
    rw [tsum_eq_single (1 : ZMod (F.order d))]
    · simp only [↓reduceIte, one_smul, PMF.uniformOfFintype_apply, ZMod.card, one_div]
      congr 1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr : ∀ H : F.Carrier d → K,
            (∑' r : K, (Fintype.card K : ℝ≥0∞)⁻¹ *
              (PMF.pure (decide (H (x • F.generator d) = r))) true) =
              (Fintype.card K : ℝ≥0∞)⁻¹ := fun H => by
          rw [tsum_eq_single (H (x • F.generator d))]
          · simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, ↓reduceIte,
              mul_one]
          · intro r hr0
            simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hr0.symm,
              ↓reduceIte, mul_zero]
        simp_rw [hr, hconst]
      · simp only [↓reduceIte, hconst, PMF.pure_apply, decide_true, mul_one]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)]
    · intro y hy
      simp only [hy, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, tsum_zero]
  simp_rw [hsum_y]
  rw [hconst]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_div]
  · simp only [↓reduceIte, mul_one, one_div]

/-- **Exact advantage of `typedGuessOneKEMAdversary`**: against uniform symmetric keys in `K`, the
1-query exponent-1 distinguisher attains advantage `(1 / F.order d) * (1 - 1 / |K|)` in
`dhKEMCCAGame`. -/
theorem advantage_dhKEMCCAGame_typedGuessOne (d : F.Desc) [Fintype (F.Carrier d)]
    {K : Type} [Fintype K] [Nonempty K] [DecidableEq K] :
    Game.advantage
        (F.dhKEMCCAGame d (ProbComp.uniform K) (F.typedGuessOneKEMAdversary d K) true)
        (F.dhKEMCCAGame d (ProbComp.uniform K) (F.typedGuessOneKEMAdversary d K) false) =
      ((1 : ℝ≥0) / F.order d) * (1 - (1 : ℝ≥0) / Fintype.card K) := by
  classical
  have h1 := F.dhKEMCCAGame_typedGuessOne_apply d (K := K) true
  have h2 := F.dhKEMCCAGame_typedGuessOne_apply d (K := K) false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  apply NNReal.eq
  rw [Game.coe_advantage, Game.succProbability, Game.succProbability, h1, h2]
  have hK : (1 : ℝ≥0) / Fintype.card K ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_le_of_lt Fintype.card_pos)) zero_le
  have hle : ((1 : ℝ≥0) / F.order d) * ((1 : ℝ≥0) / Fintype.card K) ≤
      (1 : ℝ≥0) / F.order d :=
    mul_le_of_le_one_right zero_le hK
  have hsub : ((1 : ℝ≥0∞) / F.order d).toNNReal = (1 : ℝ≥0) / F.order d := by
    simp [one_div]
  have hsub2 : (((1 : ℝ≥0∞) / F.order d) * ((1 : ℝ≥0∞) / Fintype.card K)).toNNReal =
      ((1 : ℝ≥0) / F.order d) * ((1 : ℝ≥0) / Fintype.card K) := by
    simp [one_div]
  rw [hsub, hsub2, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
  push_cast [NNReal.coe_sub hK]
  ring

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

/-- Concrete word-level DH-KEM adversary budget: uniform strict oracle-PPT plus at most `q`
external (`hash` / `decaps`) queries on every challenge word at parameter `n`. -/
def WordDHKEMWithinPPT (n q : ℕ)
    (adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool) : Prop :=
  IsOraclePPT encBool adversary ∧ ∀ chal, (adversary n chal).IsQueryBounded q

/-- Concrete word-level Gap-CDH adversary budget: uniform strict oracle-PPT on `encGapCDHInput`
plus at most `q` external DDH word queries on every input with `input.secParam = n`. -/
def WordGapCDHWithinPPT (F : DecodablePrimeOrderGroupFamily) (n q : ℕ)
    (adversary : F.GapCDHAdversary) : Prop :=
  IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits adversary ∧
    ∀ input, input.secParam = n → (adversary input).IsQueryBounded q

variable (F : DecodablePrimeOrderGroupFamily)

private theorem isQueryBounded_simWordHandler (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (cStar : List Bool) (req : DHKEMOp × List Bool) (table : List DHKEMSimEntry) :
    (F.simWordHandler keyLen n d cStar req table).IsQueryBounded table.length ∧
      ∀ r st', (r, st') ∈ OracleComp.support (F.simWordHandler keyLen n d cStar req table) →
        st'.length ≤ table.length + 1 := by
  have hhashSel : ∀ z e, (hashSelectWord z e).IsQueryBounded 1 := fun z e => by
    by_cases hd : e.isDecaps
    · simp only [hashSelectWord, hd, ↓reduceIte, OracleComp.isCostBounded_map_iff]
      exact isQueryBounded_queryDDHWord _ _
    · simp only [hashSelectWord, hd, Bool.false_eq_true, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  have hdecSel : ∀ c e, (decapsSelectWord c e).IsQueryBounded 1 := fun c e => by
    by_cases hd : e.isDecaps
    · simp only [decapsSelectWord, hd, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · simp only [decapsSelectWord, hd, Bool.false_eq_true, ↓reduceIte,
        OracleComp.isCostBounded_map_iff]
      exact isQueryBounded_queryDDHWord _ _
  rcases req with ⟨op, w⟩
  cases op with
  | hash =>
    by_cases he : F.isElem (d, w) = true
    · simpa only [simWordHandler, he, ↓reduceIte] using
        isQueryBounded_simLookupWord (keyLen n) (hashSelectWord w) (hhashSel w) false w table
    · have hef : F.isElem (d, w) = false := Bool.eq_false_iff.mpr he
      simp only [simWordHandler, hef, Bool.false_eq_true, ↓reduceIte]
      refine ⟨OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        ([], table) _, fun r st' hm => ?_⟩
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm
      obtain ⟨_, rfl⟩ := hm
      exact Nat.le_add_right _ _
  | decaps =>
    by_cases hbad : (!F.isElem (d, w) || w == cStar) = true
    · simp only [simWordHandler, hbad, ↓reduceIte]
      refine ⟨OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        ([], table) _, fun r st' hm => ?_⟩
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm
      obtain ⟨_, rfl⟩ := hm
      exact Nat.le_add_right _ _
    · have hbadf : (!F.isElem (d, w) || w == cStar) = false := Bool.eq_false_iff.mpr hbad
      have hl := isQueryBounded_simLookupWord (keyLen n) (decapsSelectWord w) (hdecSel w)
        true w table
      refine ⟨?_, ?_⟩
      · simpa only [simWordHandler, hbadf, Bool.false_eq_true, ↓reduceIte,
          OracleComp.isCostBounded_map_iff] using hl.1
      · rintro r st' hm
        simp only [simWordHandler, hbadf, Bool.false_eq_true, ↓reduceIte,
          OracleComp.support, OracleComp.mem_supportWith_map_iff, Prod.mk.injEq] at hm
        obtain ⟨⟨k, st0⟩, hm0, _, rfl⟩ := hm
        exact hl.2 k st0 hm0

private theorem isQueryBounded_extractDHWord (d : F.Desc) (cStar : List Bool)
    (table : List DHKEMSimEntry) :
    (F.extractDHWord d cStar table).IsQueryBounded table.length := by
  have hextSel : ∀ e, (extractSelectWord cStar e).IsQueryBounded 1 := fun e => by
    by_cases hd : e.isDecaps
    · simp only [extractSelectWord, hd, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
    · simp only [extractSelectWord, hd, Bool.false_eq_true, ↓reduceIte,
        OracleComp.isCostBounded_map_iff]
      exact isQueryBounded_queryDDHWord _ _
  simpa only [extractDHWord, OracleComp.isCostBounded_map_iff] using
    isQueryBounded_findSomeM?_opt (extractSelectWord cStar) hextSel table

/-- **Word-level DH-KEM-to-Gap-CDH query budget**: if `adversary input.secParam chal` makes at
most `q` external queries for every challenge word `chal`, then `dhKEMToGapCDHWord keyLen adversary
input` makes at most `q * q + q` external DDH word queries. -/
theorem isQueryBounded_dhKEMToGapCDHWord (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool} {q : ℕ}
    (input : GapCDHInput F.toPrimeOrderGroupFamily)
    (hq : ∀ chal, (adversary input.secParam chal).IsQueryBounded q) :
    (F.dhKEMToGapCDHWord keyLen adversary input).IsQueryBounded (q * q + q) := by
  by_cases h0 : (input.rightPublic == F.encode input.groupParameters 0) = true
  · simp only [dhKEMToGapCDHWord, h0, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · simp only [dhKEMToGapCDHWord, h0, Bool.false_eq_true, ↓reduceIte]
    rw [show q * q + q = 0 + (q * q + q) from (Nat.zero_add _).symm]
    refine isQueryBounded_bind_on_support
      (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (keyLen input.secParam)))
      fun key _ => ?_
    have hrun := isCostBounded_run_interpret_listGrowth
      (spec := fun _ : DHKEMOp × List Bool => List Bool)
      (fun req => (F.simWordHandler keyLen input.secParam input.groupParameters
        input.leftPublic req : StateT (List DHKEMSimEntry) (WordOracleComp Unit) (List Bool)))
      (fun req table => isQueryBounded_simWordHandler F keyLen input.secParam
        input.groupParameters input.leftPublic req table)
      (hq (encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨input.groupParameters, input.rightPublic, input.leftPublic, key⟩)) []
    simp only [List.length_nil, mul_zero, zero_add] at hrun
    exact isQueryBounded_bind_on_support hrun.1 fun ⟨_, st⟩ hm =>
      (F.isQueryBounded_extractDHWord input.groupParameters input.leftPublic st).mono
        (hrun.2 _ st hm)

/-- Intermediate finite-transfer step helper (explicitly documenting `#5285` / `#11120` scope:
`WordDHKEMWithinPPT` retains uniform `IsOraclePPT` because `advantage_dhKEMCCAWordGame_le`
compiles via `exists_savedCoins`): transfers concrete `Game.SuccWithin` Gap-CDH hardness into
concrete `Game.IndistinguishableWithin` security of the fair-coin word-level DH-KEM with quadratic
DDH-query blowup `q ↦ q * q + q` and `4 / 2 ^ n` exponent-sampling error. -/
theorem dhKEMCCAWordGame_indistinguishableWithin_of_gapCDH
    (setup : ℕ → PMF F.Desc) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {εGap : ℕ → ℕ → ℝ≥0}
    (hgap : Game.SuccWithin (F.gapCDHWordGame setup) (WordGapCDHWithinPPT F) εGap) :
    Game.IndistinguishableWithin
      (fun A n => F.dhKEMCCAWordGame setup keyLen A true n)
      (fun A n => F.dhKEMCCAWordGame setup keyLen A false n)
      WordDHKEMWithinPPT
      (fun n q => εGap n (q * q + q) + 4 / 2 ^ n) := by
  intro n q adversary ⟨hA, hq⟩
  refine (F.advantage_dhKEMCCAWordGame_le setup keyLen hA n).trans (add_le_add ?_ le_rfl)
  refine hgap n (q * q + q) (F.dhKEMToGapCDHWord keyLen adversary)
    ⟨F.isOraclePPTOn_dhKEMToGapCDHWord hA hkeyLen, fun input hin => ?_⟩
  exact F.isQueryBounded_dhKEMToGapCDHWord keyLen input (by simpa [hin] using hq)

/-- **Concrete-to-asymptotic corollary for uniformly query-bounded `IsOraclePPT` adversaries**:
if `gapCDHWordGame setup` is `(WordGapCDHWithinPPT, εGap)`-secure with `εGap n (Q n)` negligible
for every polynomially bounded `Q`, then every `IsOraclePPT` adversary whose query count at
parameter `n` is bounded by a polynomially bounded `Q n` achieves negligible advantage in
`dhKEMCCAWordGame`. -/
theorem negligible_advantage_dhKEMCCAWordGame_of_gapCDHWithin
    (setup : ℕ → PMF F.Desc) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {εGap : ℕ → ℕ → ℝ≥0}
    (hgap : Game.SuccWithin (F.gapCDHWordGame setup) (WordGapCDHWithinPPT F) εGap)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εGap n (Q n)))
    {adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary)
    {Q : ℕ → ℕ} (hQ : PolynomiallyBounded Q)
    (hbounds : ∀ n chal, (adversary n chal).IsQueryBounded (Q n)) :
    Negligible (fun n => Game.advantage
      (F.dhKEMCCAWordGame setup keyLen adversary true n)
      (F.dhKEMCCAWordGame setup keyLen adversary false n)) := by
  have hconc := F.dhKEMCCAWordGame_indistinguishableWithin_of_gapCDH setup hkeyLen hgap
  have hQ2 : PolynomiallyBounded (fun n => Q n * Q n + Q n) := (hQ.mul hQ).add hQ
  exact negligible_of_le ((hneg _ hQ2).add (negligible_const_div_two_pow 4)) fun n =>
    hconc n (Q n) adversary ⟨hA, hbounds n⟩

/-- Uniform strict oracle-PPT 1-query word-level DH-KEM distinguisher targeting group `d₀`:
decodes `challenge` as `(dWord, pk, cStar, kChal)`, checks `dWord = F.encDesc d₀` and
`cStar = F.encode d₀ (F.generator d₀)`, queries `.hash pk`, and checks equality with `kChal`. -/
noncomputable def guessUnitExpKEMWordAdversary (d₀ : F.Desc) :
    ℕ → List Bool → WordOracleComp DHKEMOp Bool := fun _ challenge =>
  let (dWord, pk, cStar, kChal) :=
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode challenge
  if dWord == F.encDesc d₀ && cStar == F.encode d₀ (F.generator d₀) then do
    let reply ← List.take kChal.length <$>
      ProbOracleComp.query (spec := fun _ : DHKEMOp × List Bool => List Bool) (.hash, pk)
    return reply == kChal
  else
    return false

theorem isQueryBounded_guessUnitExpKEMWordAdversary (d₀ : F.Desc) (n : ℕ) (chal : List Bool) :
    (F.guessUnitExpKEMWordAdversary d₀ n chal).IsQueryBounded 1 := by
  dsimp only [guessUnitExpKEMWordAdversary]
  split_ifs
  · have hq :
        (List.take
          ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
            chal).2.2.2.length <$> ProbOracleComp.query
        (spec := fun _ : DHKEMOp × List Bool => List Bool)
        (.hash, ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
          chal).2.1)).IsQueryBounded 1 := by
      simpa only [OracleComp.isCostBounded_map_iff] using
        ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : DHKEMOp × List Bool => List Bool)
          (.hash, ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
            chal).2.1)
    exact isQueryBounded_bind_on_support hq (n := 1) (m := 0) fun _ _ =>
      OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

theorem isOraclePPT_guessUnitExpKEMWordAdversary (d₀ : F.Desc) :
    IsOraclePPT encBool (F.guessUnitExpKEMWordAdversary d₀) := by
  let dec := Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))
  let encTuple := encProd encBits (encProd encBits (encProd encBits encBits))
  have hdec : ComputableInPolyTime dec.decode encBits encTuple := dec.computableInPolyTime
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool =>
      let t := dec.decode p.2
      t.1 == F.encDesc d₀ && t.2.2.1 == F.encode d₀ (F.generator d₀))
      (encProd encUnary encBits) encBool := by polytime
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool =>
      List.take (dec.decode p.2).2.2.2.length <$>
        ProbOracleComp.query (spec := fun _ : DHKEMOp × List Bool => List Bool)
          (.hash, (dec.decode p.2).2.1)) :=
    IsOraclePPTOn.query_take (Operation := DHKEMOp) .hash (by polytime) (by polytime)
  have hout : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
      q.2 == (dec.decode q.1.2).2.2.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by polytime
  have hyes : IsOraclePPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool => do
      let reply ← List.take (dec.decode p.2).2.2.2.length <$>
        ProbOracleComp.query (spec := fun _ : DHKEMOp × List Bool => List Bool)
          (.hash, (dec.decode p.2).2.1)
      return reply == (dec.decode p.2).2.2.2) :=
    hq.bind_with hout.isOraclePPTOn
  have hno : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun _ : ℕ × List Bool => pure false) :=
    (ComputableInPolyTime.const (α := ℕ × List Bool) (encIn := encProd encUnary encBits)
      (encOut := encBool) false).isOraclePPTOn (Operation := DHKEMOp)
  exact (IsOraclePPTOn.cond hcond hyes hno).isOraclePPT

private theorem guessUnitExp_eval_eq (d₀ d : F.Desc) (n : ℕ) {m : ℕ}
    (H : F.Carrier d → BitString m) (x y : ZMod (F.order d))
    {kChal : List Bool} (hklen : kChal.length = m)
    (decapsAns : List Bool → ProbComp (List Bool)) :
    ((F.guessUnitExpKEMWordAdversary d₀ n
      (encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x • F.generator d), F.encode d (y • F.generator d), kChal⟩)).run
      fun
      | (.hash, w) => pure (F.dhKEMROAnswer d H w)
      | (.decaps, c) => decapsAns c) =
      open Classical in
      if d = d₀ ∧ (y : ZMod (F.order d)) = 1 then
        pure (decide (List.ofFn (H (x • F.generator d)) = kChal))
      else
        pure false := by
  classical
  let dec := Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))
  have hdec : dec.decode (encDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d (x • F.generator d), F.encode d (y • F.generator d), kChal⟩) =
      (F.encDesc d, F.encode d (x • F.generator d), F.encode d (y • F.generator d), kChal) := by
    exact dec.decode_enc (F.encDesc d, F.encode d (x • F.generator d),
      F.encode d (y • F.generator d), kChal)
  rw [guessUnitExpKEMWordAdversary, hdec]
  by_cases hd : d = d₀
  · subst hd
    have hy : (F.encode d (y • F.generator d) == F.encode d (F.generator d)) = true ↔
        y = 1 := by
      rw [beq_iff_eq, (F.encode_injective d).eq_iff]
      conv_lhs => rhs; rw [← one_smul (ZMod (F.order d)) (F.generator d)]
      exact (F.smul_generator_injective d).eq_iff
    by_cases h1 : y = 1
    · have hcond : (F.encDesc d == F.encDesc d &&
          F.encode d (y • F.generator d) == F.encode d (F.generator d)) = true := by
        simp only [Bool.and_eq_true, beq_self_eq_true, true_and, hy.mpr h1]
      simp only [hcond, ↓reduceIte]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, map_pure, dhKEMROAnswer, F.decode_encode, hklen,
        List.take_of_length_le (by simp : (List.ofFn (H (x • F.generator d))).length ≤ m),
        pure_bind, h1, and_self, ↓reduceIte]
      exact congrArg pure (Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq]))
    · have hcond : ¬ (F.encDesc d == F.encDesc d &&
          F.encode d (y • F.generator d) == F.encode d (F.generator d)) = true := by
        simp only [Bool.and_eq_true, beq_self_eq_true, true_and, hy, h1, not_false_eq_true]
      simp only [hcond, ↓reduceIte, h1, and_false]
      rfl
  · have hcond : ¬ (F.encDesc d == F.encDesc d₀ &&
        F.encode d (y • F.generator d) == F.encode d₀ (F.generator d₀)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, F.encDesc.injective.eq_iff]
      exact fun h => hd h.1
    simp only [hcond, ↓reduceIte, hd, false_and]
    rfl

private theorem dhKEMCCAWordGameAt_guessUnitExp_rewrite (keyLen : ℕ → ℕ) (d₀ d : F.Desc)
    (bit : Bool) (n : ℕ) :
    F.dhKEMCCAWordGameAt keyLen (F.guessUnitExpKEMWordAdversary d₀) bit n d =
      (do
        let H ← @Probability.PMF.pi (F.Carrier d) (F.fintypeCarrier d)
          (fun _ => BitString (keyLen n)) _ fun _ =>
            ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
        let x ← ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)
        let y ← ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)
        let random ← ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
        let xZ : ZMod (F.order d) := x
        let yZ : ZMod (F.order d) := y
        let kReal := List.ofFn (H (yZ • (xZ • F.generator d)))
        let kChal := if bit then kReal else List.ofFn random
        ProbComp.eval ((F.guessUnitExpKEMWordAdversary d₀ n
          (encDHKEMChallenge F.toPrimeOrderGroupFamily
            ⟨d, F.encode d (xZ • F.generator d), F.encode d (yZ • F.generator d), kChal⟩)).run
          (fun
            | (.hash, w) => pure (F.dhKEMROAnswer d H w)
            | (.decaps, c) =>
              if c = F.encode d (yZ • F.generator d) then pure []
              else encSilentOption encBits <$>
                (F.dhKEMDecapsWordOracle keyLen n d x c).run fun req =>
                  pure (F.dhKEMROAnswer d H req.2)))) := by
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  simp only [dhKEMCCAWordGameAt, dhKEMKeyGenWordProb, ProbComp.eval_bind, ProbComp.eval_pure,
    F.smul_encode, F.run_dhKEMEncapsWordProb, ProbComp.eval_map, dhKEMEncapsWord,
    Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
  rfl

private theorem dhKEMCCAWordGameAt_guessUnitExp_sum_r (keyLen : ℕ → ℕ) (d : F.Desc)
    (bit : Bool) (n : ℕ) (H : F.Carrier d → BitString (keyLen n)) (x y : ℕ) :
    (∑' r : BitString (keyLen n), (PMF.uniformOfFintype (BitString (keyLen n)) r) *
      (if (y : ZMod (F.order d)) = 1 then
        PMF.pure (decide (List.ofFn (H ((x : ZMod (F.order d)) • F.generator d)) =
          if bit then List.ofFn (H ((x : ZMod (F.order d)) • F.generator d))
          else List.ofFn r))
      else PMF.pure false) true) =
      if (y : ZMod (F.order d)) = 1 then
        (if bit then (1 : ℝ≥0∞) else (1 : ℝ≥0∞) / 2 ^ (keyLen n))
      else 0 := by
  classical
  by_cases hy : (y : ZMod (F.order d)) = 1
  · simp only [hy, ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_eq_single (H ((x : ZMod (F.order d)) • F.generator d))]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq,
          ↓reduceIte, mul_one, one_div, Nat.cast_pow, Nat.cast_ofNat]
      · intro r hr
        have hne : List.ofFn (H ((x : ZMod (F.order d)) • F.generator d)) ≠
            List.ofFn r := fun he => hr (List.ofFn_inj.mp he).symm
        simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hne,
          ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, PMF.pure_apply, decide_true, mul_one, PMF.tsum_coe]
  · simp only [hy, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, tsum_zero]

private theorem dhKEMCCAWordGameAt_guessUnitExp_eq (keyLen : ℕ → ℕ) (d : F.Desc)
    (bit : Bool) (n : ℕ) :
    (F.dhKEMCCAWordGameAt keyLen (F.guessUnitExpKEMWordAdversary d) bit n d) true =
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d)) 1) *
        (if bit then (1 : ℝ≥0∞) else (1 : ℝ≥0∞) / 2 ^ (keyLen n)) := by
  classical
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  rw [F.dhKEMCCAWordGameAt_guessUnitExp_rewrite keyLen d d bit n]
  have hinner (H : F.Carrier d → BitString (keyLen n)) (x y : ℕ)
      (random : BitString (keyLen n)) :
      ProbComp.eval ((F.guessUnitExpKEMWordAdversary d n
        (encDHKEMChallenge F.toPrimeOrderGroupFamily
          ⟨d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((y : ZMod (F.order d)) • F.generator d),
            if bit then List.ofFn (H ((y : ZMod (F.order d)) •
              ((x : ZMod (F.order d)) • F.generator d))) else List.ofFn random⟩)).run
        fun
        | (.hash, w) => pure (F.dhKEMROAnswer d H w)
        | (.decaps, c) =>
          if c = F.encode d ((y : ZMod (F.order d)) • F.generator d) then pure []
          else encSilentOption encBits <$>
            (F.dhKEMDecapsWordOracle keyLen n d x c).run fun req =>
              pure (F.dhKEMROAnswer d H req.2)) =
        if (y : ZMod (F.order d)) = 1 then
          PMF.pure (decide (List.ofFn (H ((x : ZMod (F.order d)) • F.generator d)) =
            if bit then List.ofFn (H ((x : ZMod (F.order d)) • F.generator d))
            else List.ofFn random))
        else PMF.pure false := by
    have hklen : (if bit then List.ofFn (H ((y : ZMod (F.order d)) •
        ((x : ZMod (F.order d)) • F.generator d))) else List.ofFn random).length =
        keyLen n := by
      split_ifs <;> simp only [List.length_ofFn]
    rw [F.guessUnitExp_eval_eq d d n H x y hklen]
    by_cases hy : (y : ZMod (F.order d)) = 1
    · simp only [true_and, hy, ↓reduceIte, one_smul, ProbComp.eval_pure]
    · simp only [true_and, hy, ↓reduceIte, ProbComp.eval_pure]
  dsimp only
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_apply, ProbComp.eval_uniform]
  have hinner' (H : F.Carrier d → BitString (keyLen n)) (x y : ℕ)
      (random : BitString (keyLen n)) := hinner H x y random
  simp_rw [hinner', F.dhKEMCCAWordGameAt_guessUnitExp_sum_r keyLen d bit n]
  have hconst : ∀ {α : Type} (p : PMF α) (c : ℝ≥0∞), (∑' a, p a * c) = c := fun p c => by
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have hy_sum : (∑' y : ℕ, (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)) y *
      if (y : ZMod (F.order d)) = 1 then
        (if bit then (1 : ℝ≥0∞) else 1 / 2 ^ keyLen n)
      else 0) =
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d)) 1) *
        (if bit then (1 : ℝ≥0∞) else 1 / 2 ^ keyLen n) := by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by by_cases hy : (y : ZMod (F.order d)) = 1 <;> simp [hy, Ne.symm]
  simp_rw [hy_sum, hconst]

private theorem dhKEMCCAWordGameAt_guessUnitExp_ne (keyLen : ℕ → ℕ) {d₀ d : F.Desc}
    (hne : d ≠ d₀) (bit : Bool) (n : ℕ) :
    (F.dhKEMCCAWordGameAt keyLen (F.guessUnitExpKEMWordAdversary d₀) bit n d) true = 0 := by
  classical
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  rw [F.dhKEMCCAWordGameAt_guessUnitExp_rewrite keyLen d₀ d bit n]
  dsimp only
  have hzero (H : F.Carrier d → BitString (keyLen n)) (x y : ℕ)
      (random : BitString (keyLen n)) :
      ProbComp.eval ((F.guessUnitExpKEMWordAdversary d₀ n
        (encDHKEMChallenge F.toPrimeOrderGroupFamily
          ⟨d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((y : ZMod (F.order d)) • F.generator d),
            if bit then List.ofFn (H ((y : ZMod (F.order d)) •
              ((x : ZMod (F.order d)) • F.generator d))) else List.ofFn random⟩)).run
        fun
        | (.hash, w) => pure (F.dhKEMROAnswer d H w)
        | (.decaps, c) =>
          if c = F.encode d ((y : ZMod (F.order d)) • F.generator d) then pure []
          else encSilentOption encBits <$>
            (F.dhKEMDecapsWordOracle keyLen n d x c).run fun req =>
              pure (F.dhKEMROAnswer d H req.2)) = PMF.pure false := by
    have hklen : (if bit then List.ofFn (H ((y : ZMod (F.order d)) •
        ((x : ZMod (F.order d)) • F.generator d))) else List.ofFn random).length =
        keyLen n := by
      split_ifs <;> simp only [List.length_ofFn]
    rw [F.guessUnitExp_eval_eq d₀ d n H x y hklen]
    simp only [hne, false_and, ↓reduceIte, ProbComp.eval_pure]
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
  have hzero' (H : F.Carrier d → BitString (keyLen n)) (x y : ℕ)
      (random : BitString (keyLen n)) := hzero H x y random
  simp_rw [hzero']
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, tsum_zero]

private theorem dhKEMCCAWordGameAt_guessUnitExp_apply (keyLen : ℕ → ℕ) (d₀ d : F.Desc)
    (bit : Bool) (n : ℕ) :
    (F.dhKEMCCAWordGameAt keyLen (F.guessUnitExpKEMWordAdversary d₀) bit n d) true =
      open Classical in
      if d = d₀ then
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d₀)).map
          (Nat.cast : ℕ → ZMod (F.order d₀)) 1) *
          (if bit then (1 : ℝ≥0∞) else (1 : ℝ≥0∞) / 2 ^ (keyLen n))
      else 0 := by
  classical
  by_cases hd : d = d₀
  · subst hd; simp only [↓reduceIte, F.dhKEMCCAWordGameAt_guessUnitExp_eq keyLen d bit n]
  · simp only [hd, ↓reduceIte, F.dhKEMCCAWordGameAt_guessUnitExp_ne keyLen hd bit n]

/-- **Concrete 1-query advantage lower bound on `dhKEMCCAWordGame`**: for any group parameters
`d₀ : F.Desc`, `guessUnitExpKEMWordAdversary F d₀` is uniform strict oracle-PPT, makes 1 query,
and achieves advantage at least
`(setup n d₀).toNNReal * (1 / F.order d₀ - 1 / 2 ^ n) * (1 - 1 / 2 ^ (keyLen n))`. -/
theorem advantage_dhKEMCCAWordGame_guessUnitExp_ge (setup : ℕ → PMF F.Desc)
    (keyLen : ℕ → ℕ) (d₀ : F.Desc) (n : ℕ) :
    (setup n d₀).toNNReal * ((1 : ℝ≥0) / F.order d₀ - 1 / 2 ^ n) *
        (1 - (1 : ℝ≥0) / 2 ^ (keyLen n)) ≤
      Game.advantage
        (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) true n)
        (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) false n) := by
  classical
  have hg (b : Bool) :
      (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) b n) true =
        (setup n d₀) * ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d₀)).map
          (Nat.cast : ℕ → ZMod (F.order d₀)) 1) *
          (if b then (1 : ℝ≥0∞) else (1 : ℝ≥0∞) / 2 ^ (keyLen n)) := by
    simp only [dhKEMCCAWordGame, PMF.bind_apply,
      F.dhKEMCCAWordGameAt_guessUnitExp_apply keyLen d₀ _ b n]
    rw [tsum_eq_single d₀]
    · simp only [↓reduceIte, mul_assoc]
    · intro d hd; simp only [hd, ↓reduceIte, mul_zero]
  have hclose : (1 : ℝ≥0) / F.order d₀ - 1 / 2 ^ n ≤
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d₀)).map
        (Nat.cast : ℕ → ZMod (F.order d₀)) 1).toNNReal := by
    have hc := (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d₀) {1}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card] at hc
    have hnn := ENNReal.toNNReal_mono (by
      refine ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ?_⟩
      simp) hc
    rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (by simp), ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe] at hnn
    simp only [one_div] at hnn ⊢
    exact tsub_le_iff_right.mpr hnn
  have h1 := hg true
  have h2 := hg false
  simp only [↓reduceIte, Bool.false_eq_true, mul_one] at h1 h2
  let pExp : ℝ≥0 := ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d₀)).map
    (Nat.cast : ℕ → ZMod (F.order d₀)) 1).toNNReal
  have hp1 :
      (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) true n).succProbability =
      (setup n d₀).toNNReal * pExp := by
    rw [Game.succProbability, h1, ENNReal.toNNReal_mul]
  have hp2 :
      (F.dhKEMCCAWordGame setup keyLen
        (F.guessUnitExpKEMWordAdversary d₀) false n).succProbability =
      (setup n d₀).toNNReal * pExp * ((1 : ℝ≥0) / 2 ^ (keyLen n)) := by
    rw [Game.succProbability, h2, ENNReal.toNNReal_mul, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
  have hle : (setup n d₀).toNNReal * pExp * ((1 : ℝ≥0) / 2 ^ (keyLen n)) ≤
      (setup n d₀).toNNReal * pExp :=
    mul_le_of_le_one_right zero_le (div_le_one_of_le₀
      (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)) zero_le)
  have hadv : Game.advantage
      (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) true n)
      (F.dhKEMCCAWordGame setup keyLen (F.guessUnitExpKEMWordAdversary d₀) false n) =
      (setup n d₀).toNNReal * pExp * (1 - (1 : ℝ≥0) / 2 ^ (keyLen n)) := by
    apply NNReal.eq
    rw [Game.coe_advantage, hp1, hp2, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    have hpow : (1 : ℝ≥0) / 2 ^ (keyLen n) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)) zero_le
    push_cast [NNReal.coe_sub hpow]
    ring
  rw [hadv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hclose zero_le) zero_le

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
