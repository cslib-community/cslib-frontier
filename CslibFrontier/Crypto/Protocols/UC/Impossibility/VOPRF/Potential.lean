/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Table-Potential Martingale for `fvoprf`

This internal helper module proves a sharp adaptive upper bound on the probability that any
`tS`-external-query-bounded simulator `S` interacting with `fvoprf gen outBits` at `C = {0}`
produces a single key `pk : Key` whose lazy random-oracle table `s'.table` matches all `m >= 1`
distinct `(x, y)` target pairs.

The proof assigns each touched, alive key `pk` weight `p ^ rem`, where
`p = (2 ^ outBits kappa)^(-1)` and `rem` is the number of unmatched target inputs for `pk`.
Every fresh `evalTable` call on `(some pk, x)` preserves expected weight for existing keys and
contributes at most `p ^ m` when `pk` is touched for the first time, giving an exact upper bound
of `(b * tS) * p ^ m` after at most `b` adversary activations making at most `tS` external oracle
queries each (with unbounded private randomness).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded`: counts only adversary-port queries (ignoring
  private random draws and party-port queries) in an `execSpec` program.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_true_le_of_matchesTargets`: concrete
  `NNReal` bound `(b * tS) * (2 ^ outBits kappa)^(-1) ^ targets.length` on any event implying a
  single-key table match of all distinct targets.
-/

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Cslib.Crypto.Protocols.UC
open Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### Adversary-port query counting -/

/-- Upper bound on the number of adversary-port queries (`.inr (.inr _)`) executed by a
`ProbOracleComp (execSpec ...)` program; private random draws and party-port queries are free. -/
public abbrev AdvBounded {n : ℕ} {In Out AdvQ AdvR α : Type} (b : ℕ)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) prog b

/-! ### Private `ENNReal` expectation and lookup helpers -/

private theorem runFrom_unif_expected_le {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (kU : ℕ) (k : Fin (kU + 1) → ProbOracleComp E α)
    (st : M.State) (f : α × M.State → ℝ≥0∞) (B : ℝ≥0∞)
    (hk : ∀ r, ∑' y, Machine.closeEval (M.runFrom (k r) st) y * f y ≤ B) :
    ∑' y, Machine.closeEval (M.runFrom (.liftBind (.inl kU) k) st) y * f y ≤ B := by
  rw [show PFunctor.FreeM.liftBind (Sum.inl kU) k =
        (OracleComp.query (spec := probOracleSpec E) (.inl kU)) >>= k from rfl,
    Machine.runFrom_bind, Machine.runFrom_query_inl, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, tsum_bind_mul]
  exact (tsum_le_tsum fun r => mul_le_mul_right (hk r) _).trans_eq (tsum_mul_const _ _)

private theorem tsum_bind_potential_le {α β : Type} (m : PMF α) (k : α → PMF β)
    (P : α → Prop) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (c₀ c₁ c₂ : ℝ≥0∞)
    (hstep : ∑' z, m z * f z ≤ c₀ + c₁)
    (hsupp : ∀ z ∈ m.support, P z)
    (hcont : ∀ z, P z → ∑' y, k z y * g y ≤ f z + c₂) :
    ∑' y, m.bind k y * g y ≤ c₀ + (c₁ + c₂) := by
  rw [tsum_bind_mul]
  refine (tsum_mul_mono_support m fun z hz => hcont z (hsupp z hz)).trans ?_
  have h1 := tsum_mul_affine m f 1 c₂
  simp only [one_mul] at h1
  rw [h1, ← add_assoc]
  exact add_le_add_left hstep c₂

/-! ### Private `ENNReal` table-potential martingale -/

private def keyTouched {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : Bool :=
  ts.any fun pair => (tab.lookup (some pk, pair.1)).isSome

private def keyAlive {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : Bool :=
  ts.all fun pair =>
    match tab.lookup (some pk, pair.1) with
    | none => true
    | some v => v == pair.2

private def keyRem {Key : Type} [DecidableEq Key]
    (ts : List (List Bool × ℕ)) (pk : Key) (tab : List ((Option Key × List Bool) × ℕ)) : ℕ :=
  (ts.filter fun pair => (tab.lookup (some pk, pair.1)).isNone).length

private noncomputable def keyWeight {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key)
    (tab : List ((Option Key × List Bool) × ℕ)) : ℝ≥0∞ :=
  if keyTouched ts pk tab && keyAlive ts pk tab then p ^ keyRem ts pk tab else 0

private def tableKeys {Key : Type} [DecidableEq Key]
    (tab : List ((Option Key × List Bool) × ℕ)) : Finset Key :=
  (tab.filterMap fun entry => entry.1.1).toFinset

private noncomputable def tablePotential {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ))
    (tab : List ((Option Key × List Bool) × ℕ)) : ℝ≥0∞ :=
  ∑ pk ∈ tableKeys tab, keyWeight p ts pk tab

private theorem keyWeight_congr_lookup {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key)
    {tab₁ tab₂ : List ((Option Key × List Bool) × ℕ)}
    (hlu : ∀ pair ∈ ts, tab₁.lookup (some pk, pair.1) = tab₂.lookup (some pk, pair.1)) :
    keyWeight p ts pk tab₁ = keyWeight p ts pk tab₂ := by
  have ht : keyTouched ts pk tab₁ = keyTouched ts pk tab₂ :=
    Bool.eq_iff_iff.mpr (by simp only [keyTouched, List.any_eq_true]; exact
      ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, hlu q hq ▸ h⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, (hlu q hq).symm ▸ h⟩⟩)
  have ha : keyAlive ts pk tab₁ = keyAlive ts pk tab₂ :=
    Bool.eq_iff_iff.mpr (by simp only [keyAlive, List.all_eq_true]; exact
      ⟨fun h q hq => hlu q hq ▸ h q hq, fun h q hq => (hlu q hq).symm ▸ h q hq⟩)
  have hr : keyRem ts pk tab₁ = keyRem ts pk tab₂ := by
    simp only [keyRem]
    exact congrArg List.length (List.filter_congr fun q hq => by rw [hlu q hq])
  simp only [keyWeight, ht, ha, hr]

private theorem keyWeight_cons_other_key {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (ok : Option Key) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) (hne : ok ≠ some pk) :
    keyWeight p ts pk (((ok, x), y) :: tab) = keyWeight p ts pk tab :=
  keyWeight_congr_lookup p ts pk fun _ _ =>
    List.lookup_cons_of_ne fun heq => hne (congrArg Prod.fst heq).symm

private theorem keyWeight_cons_not_mem {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) (hnot : x ∉ ts.map Prod.fst) :
    keyWeight p ts pk (((some pk, x), y) :: tab) = keyWeight p ts pk tab :=
  keyWeight_congr_lookup p ts pk fun pair hp =>
    List.lookup_cons_of_ne fun heq =>
      hnot (List.mem_map.mpr ⟨pair, hp, congrArg Prod.snd heq⟩)

private theorem keyAlive_cons_of_mem {Key : Type} [DecidableEq Key]
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyAlive ts pk (((some pk, x), y) :: tab) = (keyAlive ts pk tab && (y == y0)) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [keyAlive, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun pair hp => ?_, by simpa [List.lookup_cons] using h (x, y0) hmem⟩
    by_cases hx : pair.1 = x
    · rw [List.inj_on_of_nodup_map hnodup hp hmem hx]; simp [hnone]
    · have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
      simpa [List.lookup_cons_of_ne hne] using h pair hp
  · rintro ⟨halive, rfl⟩ pair hp
    by_cases hx : pair.1 = x
    · rw [List.inj_on_of_nodup_map hnodup hp hmem hx]; simp
    · have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq => hx (congrArg Prod.snd heq)
      rw [List.lookup_cons_of_ne hne]
      exact halive pair hp

private theorem keyRem_cons_succ {Key : Type} [DecidableEq Key]
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyRem ts pk tab = keyRem ts pk (((some pk, x), y) :: tab) + 1 := by
  induction ts with
  | nil => cases hmem
  | cons hd tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, htail⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hsame : tail.filter (fun pair =>
            ((((some pk, x), y) :: tab).lookup (some pk, pair.1)).isNone) =
          tail.filter (fun pair => (tab.lookup (some pk, pair.1)).isNone) :=
        List.filter_congr fun pair hp => by
          have hne : (some pk, pair.1) ≠ (some pk, x) := fun heq =>
            hnot (List.mem_map.mpr ⟨pair, hp, congrArg Prod.snd heq⟩)
          rw [List.lookup_cons_of_ne hne]
      simp [keyRem, hnone, hsame]
    · have hne : (some pk, hd.1) ≠ (some pk, x) := fun heq =>
        hnot (List.mem_map.mpr ⟨(x, y0), hmem', (congrArg Prod.snd heq).symm⟩)
      have ih' := ih htail hmem'
      simp only [keyRem, List.filter_cons, List.lookup_cons_of_ne hne] at ih' ⊢
      cases tab.lookup (some pk, hd.1) <;> simp [ih']

private theorem keyWeight_cons_eq_ite {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 y : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    keyWeight p ts pk (((some pk, x), y) :: tab) =
      if y = y0 then
        (if keyAlive ts pk tab then p ^ keyRem ts pk (((some pk, x), y0) :: tab) else 0)
      else 0 := by
  have ht_y : keyTouched ts pk (((some pk, x), y) :: tab) = true :=
    List.any_eq_true.mpr ⟨(x, y0), hmem, by simp⟩
  have ha_y := keyAlive_cons_of_mem hnodup pk x y0 y tab hmem hnone
  have hr_y : keyRem ts pk (((some pk, x), y) :: tab) =
      keyRem ts pk (((some pk, x), y0) :: tab) := by
    have h1 := keyRem_cons_succ hnodup pk x y0 y tab hmem hnone
    have h2 := keyRem_cons_succ hnodup pk x y0 y0 tab hmem hnone
    omega
  by_cases hy : y = y0
  · subst hy
    simp [keyWeight, ht_y, ha_y]
  · simp [keyWeight, ht_y, ha_y, hy]

private theorem keyWeight_cons_expected_le {Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (y0 : ℕ) (tab : List ((Option Key × List Bool) × ℕ))
    (hmem : (x, y0) ∈ ts) (hnone : tab.lookup (some pk, x) = none) :
    ∑' y : ℕ, (dyadicSample outBits κ).eval y *
      keyWeight (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts pk (((some pk, x), y) :: tab) ≤
      keyWeight (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts pk tab +
        (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  change ∑' y : ℕ, (dyadicSample outBits κ).eval y * keyWeight p ts pk (((some pk, x), y) :: tab) ≤
    keyWeight p ts pk tab + p ^ ts.length
  have hsum : ∑' y : ℕ, (dyadicSample outBits κ).eval y *
      keyWeight p ts pk (((some pk, x), y) :: tab) =
      (dyadicSample outBits κ).eval y0 *
        (if keyAlive ts pk tab then p ^ keyRem ts pk (((some pk, x), y0) :: tab) else 0) := by
    simp_rw [keyWeight_cons_eq_ite p hnodup pk x y0 _ tab hmem hnone, mul_ite, mul_zero]
    exact tsum_ite_eq y0 _
  refine (hsum.le.trans (mul_le_mul_left (eval_dyadicSample_le outBits κ y0) _)).trans ?_
  change p * _ ≤ _
  cases hal : keyAlive ts pk tab
  · simp
  · simp only [↓reduceIte, ← pow_succ', ← keyRem_cons_succ hnodup pk x y0 y0 tab hmem hnone]
    by_cases htc : keyTouched ts pk tab = true
    · simp only [keyWeight, htc, hal, Bool.and_self, ↓reduceIte]; exact le_self_add
    · have hno : ∀ pair ∈ ts, (tab.lookup (some pk, pair.1)).isNone = true := fun pair hp => by
        cases hlu : tab.lookup (some pk, pair.1)
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨pair, hp, by simp [hlu]⟩) htc
      have hrem_all : keyRem ts pk tab = ts.length := by
        simp [keyRem, List.filter_eq_self.mpr hno]
      rw [hrem_all]
      exact le_add_self

private theorem tablePotential_cons_other_key {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts (((none, x), y) :: tab) = tablePotential p ts tab := by
  rw [tablePotential, tablePotential, show tableKeys (((none, x), y) :: tab) = tableKeys tab by
    simp [tableKeys]]
  exact Finset.sum_congr rfl fun pk _ => keyWeight_cons_other_key p ts none pk x y tab (by simp)

private theorem tablePotential_cons_some {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key) (x : List Bool) (y : ℕ)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts (((some pk, x), y) :: tab) =
      keyWeight p ts pk (((some pk, x), y) :: tab) +
        ∑ pk' ∈ (tableKeys tab).erase pk, keyWeight p ts pk' tab := by
  have hk : tableKeys (((some pk, x), y) :: tab) = insert pk (tableKeys tab) := by
    ext k; simp [tableKeys]
  rw [tablePotential, hk]
  by_cases hmem : pk ∈ tableKeys tab
  · rw [Finset.insert_eq_of_mem hmem, ← Finset.add_sum_erase _ _ hmem]
    exact congrArg _ (Finset.sum_congr rfl fun pk' hpk' => keyWeight_cons_other_key p ts (some pk)
      pk' x y tab fun heq => (Finset.mem_erase.mp hpk').1 (Option.some.inj heq).symm)
  · rw [Finset.sum_insert hmem, Finset.erase_eq_of_notMem hmem]
    exact congrArg _ (Finset.sum_congr rfl fun pk' hpk' => keyWeight_cons_other_key p ts (some pk)
      pk' x y tab fun heq => hmem ((Option.some.inj heq).symm ▸ hpk'))

private theorem tablePotential_eq_add_erase {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) (ts : List (List Bool × ℕ)) (pk : Key)
    (tab : List ((Option Key × List Bool) × ℕ)) :
    tablePotential p ts tab =
      keyWeight p ts pk tab + ∑ pk' ∈ (tableKeys tab).erase pk, keyWeight p ts pk' tab := by
  by_cases hmem : pk ∈ tableKeys tab
  · rw [tablePotential, ← Finset.add_sum_erase _ _ hmem]
  · have hnt : keyTouched ts pk tab = false := by
      by_contra h
      obtain ⟨pair, _, hsome⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false h)
      cases hlu : tab.lookup (some pk, pair.1) with
      | none => simp [hlu] at hsome
      | some v =>
        exact hmem (by
          simp only [tableKeys, List.mem_toFinset, List.mem_filterMap]
          exact ⟨((some pk, pair.1), v), List.mem_of_lookup_eq_some hlu, rfl⟩)
    simp [keyWeight, hnt, Finset.erase_eq_of_notMem hmem, tablePotential]

private theorem evalTable_expected_tablePotential_cons_some_le {Param Key : Type}
    [DecidableEq Key] (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)}
    (hnodup : (ts.map Prod.fst).Nodup)
    (pk : Key) (x : List Bool) (s : VOPRFState Param Key)
    (hlu : s.table.lookup (some pk, x) = none) :
    let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹
    ∑' y : ℕ, (dyadicSample outBits s.secParam).eval y *
      tablePotential p ts (((some pk, x), y) :: s.table) ≤
      tablePotential p ts s.table + p ^ ts.length := by
  intro p
  by_cases hmem : x ∈ ts.map Prod.fst
  · obtain ⟨⟨pf, y0⟩, hp, hfst⟩ := List.mem_map.mp hmem
    simp only at hfst
    have hpair : (x, y0) ∈ ts := hfst ▸ hp
    simp_rw [tablePotential_cons_some p ts pk x _ s.table, mul_add]
    rw [tsum_add, tsum_mul_const, tablePotential_eq_add_erase p ts pk s.table]
    have hkw := keyWeight_cons_expected_le outBits s.secParam hnodup pk x y0 s.table hpair hlu
    exact (add_le_add_left hkw _).trans_eq (by ac_rfl)
  · simp_rw [tablePotential_cons_some p ts pk x _ s.table,
      keyWeight_cons_not_mem p ts pk x _ s.table hmem, ← tablePotential_eq_add_erase,
      tsum_mul_const]
    exact le_self_add

private theorem evalTable_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) :
    ∑' y : ℕ × VOPRFState Param Key, (evalTable outBits key s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table +
        (if key.1.isSome then (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ^ ts.length else 0) := by
  cases hlu : s.table.lookup key with
  | some v =>
    rw [show (evalTable outBits key s).eval = PMF.pure (v, s) by
      simp [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run,
        memoize_of_some _ _ _ _ hlu], tsum_pure_mul]
    exact le_self_add
  | none =>
    have hev : (evalTable outBits key s).eval =
        (dyadicSample outBits s.secParam).eval.map fun y =>
          (y, { s with table := (key, y) :: s.table }) := by
      unfold evalTable evalRandomOracleOn evalRandomOracle memoize
      simp only [StateT.run, hlu, pure_bind, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [hev, tsum_map_mul]
    rcases key with ⟨_ | pk, x⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero,
        tablePotential_cons_other_key, tsum_mul_const, le_refl]
    · simpa using evalTable_expected_tablePotential_cons_some_le outBits hnodup pk x s hlu

private theorem fvoprfOnInput_flags {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key)
    (hκ : s.secParam = κ)
    {out : Option (VOPRFOutput Param Key)} {s' : VOPRFState Param Key}
    (hm : (out, s') ∈ (fvoprfOnInput outBits i x s).eval.support) :
    s'.secParam = κ :=
  fvoprfOnInput_inv outBits (fun t => t.secParam = κ)
    (fun _ h => h) (fun _ h _ => h) (fun _ _ h => h)
    (fun _ k' _ _ ht _ hm' => (evalTable_mem_support outBits k' _ hm').elim fun _ heq => heq ▸ ht)
    i x s hκ hm

private theorem fvoprfOnBackdoor_flags {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (κ : ℕ) (qb : VOPRFBackQ Key) (s : VOPRFState Param Key)
    (hκ : s.secParam = κ)
    {out : VOPRFBackR Param Key} {s' : VOPRFState Param Key}
    (hm : (out, s') ∈ (fvoprfOnBackdoor outBits qb s).eval.support) :
    s'.secParam = κ :=
  fvoprfOnBackdoor_inv outBits (fun t => t.secParam = κ)
    (fun _ _ h _ => h)
    (fun _ _ pk _ _ ht _ _ hm' =>
      (evalTable_mem_support outBits (some pk, _) _ hm').elim fun _ heq => heq ▸ ht)
    (fun _ _ _ _ _ ht _ _ _ hm' =>
      (evalTable_mem_support outBits (none, _) _ hm').elim fun _ heq => heq ▸ ht)
    (fun _ pk _ _ _ ht _ hm' =>
      (evalTable_mem_support outBits (some pk, _) _ hm').elim fun _ heq => heq ▸ ht)
    qb s hκ hm

private theorem fvoprfOnInput_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key) :
    ∑' y, (fvoprfOnInput outBits i x s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table := by
  by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] <;> cases x <;>
    try exact (tsum_pure_mul _ _).le
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_bind_mul]
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, tsum_pure_mul]
      using evalTable_expected_tablePotential_le outBits hnodup (none, _) s
  · split_ifs
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_bind_mul]
      simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, tsum_pure_mul]
        using evalTable_expected_tablePotential_le outBits hnodup (none, _)
          { s with used := s.used + 1 }
    · exact (tsum_pure_mul _ _).le
    · cases s.pending <;> exact (tsum_pure_mul _ _).le

private theorem fvoprfOnBackdoor_expected_tablePotential_le {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (q : VOPRFBackQ Key) (s : VOPRFState Param Key) :
    ∑' y, (fvoprfOnBackdoor outBits q s).eval y *
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts y.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ts s.table +
        (((2 : ℝ≥0∞) ^ outBits s.secParam)⁻¹) ^ ts.length := by
  have he := evalTable_expected_tablePotential_le (Param := Param) (Key := Key) outBits hnodup
  cases q <;> dsimp only [fvoprfOnBackdoor]
  · exact (tsum_pure_mul _ _).le.trans le_self_add
  · split_ifs <;> exact (tsum_pure_mul _ _).le.trans le_self_add
  · cases hp : s.pending <;> cases h : s.committedKey <;>
      try exact (tsum_pure_mul _ _).le.trans le_self_add
    split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_bind_mul, tsum_pure_mul]
    · simpa only [h, Option.isSome_some, ↓reduceIte] using he (some _, _) { s with pending := none }
    · simpa only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] using
        (he (none, _) { s with pending := none, used := s.used + 1 }).trans le_self_add
    · exact le_self_add
  · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, tsum_bind_mul, tsum_pure_mul]
    · simpa only [Option.isSome_some, ↓reduceIte] using he (some _, _) s
    · exact le_self_add

private theorem corruptRouter_fvoprf_queryNet_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup) (κ : ℕ)
    (qn : RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
    (s : VOPRFState Param Key) (hκ : s.secParam = κ) :
    let M := corruptRouter ({0} : Finset (Fin 2))
      ((fvoprf (Key := Key) gen outBits).toProtocol κ ({0} : Finset (Fin 2)))
    let dist : PMF (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key) ×
        VOPRFState Param Key) :=
      Machine.closeEval (M.runFrom (ProbOracleComp.query (Sum.inr qn)) s)
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
        (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length) ∧
      ∀ z ∈ dist.support, z.2.secParam = κ := by
  intro M dist
  rcases qn with ⟨i, x⟩ | qb
  · have hs := closeEval_ideal_queryNet_inl (fvoprf gen outBits) κ {0} i x s
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · rw [show dist = (fvoprfOnInput outBits i x s).eval.map fun p => (Sum.inl p.1, p.2) from
        hs.trans (ite_eq_left hi), tsum_map_mul, PMF.support_map]
      exact ⟨by simpa [hκ] using (fvoprfOnInput_expected_tablePotential_le outBits hnodup i x
          s).trans le_self_add,
        fun _ ⟨_, hm, e⟩ => e ▸ fvoprfOnInput_flags outBits κ i x s hκ hm⟩
    · rw [show dist = PMF.pure (Sum.inl none, s) from hs.trans (ite_eq_right hi)]
      exact ⟨(tsum_pure_mul _ _).le.trans le_self_add,
        fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ hκ⟩
  · rw [show dist = (fvoprfOnBackdoor outBits qb s).eval.map fun p => (Sum.inr p.1, p.2) from
      closeEval_ideal_queryNet_inr (fvoprf gen outBits) κ {0} qb s, tsum_map_mul, PMF.support_map]
    exact ⟨by simpa [hκ] using fvoprfOnBackdoor_expected_tablePotential_le outBits hnodup qb s,
      fun _ ⟨_, hm, e⟩ => e ▸ fvoprfOnBackdoor_flags outBits κ qb s hκ hm⟩

private theorem corruptRouter_fvoprf_expected_tablePotential_le {Param Key : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ : ℕ) {α : Type} :
    ∀ (t : ℕ)
      (prog : ProbOracleComp
        (netSpec (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
          (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
      (s : VOPRFState Param Key),
      ProbOracleComp.IsQueryBounded prog t → s.secParam = κ →
      ∑' y, (Machine.closeEval
        ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom
          (liftNet prog) s)) y * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts y.2.table ≤
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts s.table +
          (t : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let M := corruptRouter ({0} : Finset (Fin 2))
    ((fvoprf (Key := Key) gen outBits).toProtocol κ ({0} : Finset (Fin 2)))
  intro t prog s hq hκ
  induction prog generalizing t s with
  | pure a =>
    let st : M.State := s
    change ∑' y, (Machine.closeEval (M.runFrom (pure a) st)) y * tablePotential p ts y.2.table ≤ _
    rw [Machine.runFrom_pure, Machine.closeEval_pure, tsum_pure_mul]
    exact le_self_add
  | liftBind q k ih =>
    let st : M.State := s
    rcases q with kUnif | qn
    · exact runFrom_unif_expected_le M kUnif (fun r => liftNet (k r)) st
        (fun y => tablePotential p ts y.2.table) _ fun r =>
          ih r t s ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 r) hκ
    · have ⟨hpos, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
      have ht_eq : p ^ ts.length + ((t - 1 : ℕ) : ℝ≥0∞) * p ^ ts.length =
          (t : ℝ≥0∞) * p ^ ts.length := by
        rw [show (t : ℝ≥0∞) = 1 + ((t - 1 : ℕ) : ℝ≥0∞) by
          exact_mod_cast (Nat.add_sub_of_le hpos).symm, add_mul, one_mul]
      have ⟨hstep, hflags⟩ := corruptRouter_fvoprf_queryNet_step gen outBits hnodup κ qn s hκ
      change ∑' y, (Machine.closeEval (M.runFrom (OracleComp.query (spec := probOracleSpec _)
        (.inr (.inr qn)) >>= fun r => liftNet (k r)) st)) y * tablePotential p ts y.2.table ≤ _
      rw [Machine.runFrom_bind, Machine.closeEval_bind, ← ht_eq]
      exact tsum_bind_potential_le _ _ (fun z : _ × M.State => z.2.secParam = κ)
        (fun z => tablePotential p ts z.2.table)
        (fun y : α × M.State => tablePotential p ts y.2.table) _ _ _ hstep hflags
        fun z hzκ => ih z.1 (t - 1) z.2 (hk z.1) hzκ

private theorem corruptRouter_fvoprf_flags_runFrom {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (sF : VOPRFState Param Key) (hκ : sF.secParam = κ)
    {y : α × VOPRFState Param Key}
    (hy : y ∈ (Machine.closeEval
      ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom prog sF)).support) :
    y.2.secParam = κ :=
  corruptRouter_invariant_of_mem_support_runFrom {0} ((fvoprf gen outBits).toProtocol κ {0})
    (fun s1 s2 => s1.secParam = κ → s2.secParam = κ)
    (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1))
    (fun q0 s1 y0 hy0 hs1κ => by
      rcases q0 with ⟨i0, x0⟩ | q0b
      · exact fvoprfOnInput_flags outBits κ i0 x0 s1 hs1κ
          (Machine.closeEval_sample (fvoprfOnInput outBits i0 x0 s1) ▸ hy0)
      · exact fvoprfOnBackdoor_flags outBits κ q0b s1 hs1κ
          (Machine.closeEval_sample (fvoprfOnBackdoor outBits q0b s1) ▸ hy0))
    prog sF hy hκ

private theorem execMachine_fvoprf_party_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ : ℕ) (i : Fin 2) (x : VOPRFInput)
    (sA : (liftAdversary (S κ {0})).State)
    (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State)
    (hκ : sF.secParam = κ) :
    let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
    let dist := Machine.closeEval (E.runFrom (queryParty i x) (sA, sF))
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table) ∧
      ∀ z ∈ dist.support, z.2.2.secParam = κ := by
  intro E dist
  have hq := congrArg Machine.closeEval (Machine.runFrom_query E (.inl (i, x)) ((sA, sF) : E.State))
  by_cases hi : i = 0
  · subst hi
    rw [show dist = PMF.pure (none, (sA, sF)) from (hq.trans <| congrArg Machine.closeEval <|
      congrFun (congrArg StateT.run (execMachine_handle_inl_of_mem _ _ _ _
        (Finset.mem_singleton_self 0) x)) ((sA, sF) : E.State)).trans (Machine.closeEval_pure _)]
    exact ⟨(tsum_pure_mul _ _).le, fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ hκ⟩
  · rw [show dist = (fvoprfOnInput outBits i x sF).eval.map fun (r, sF') => (r, (sA, sF')) from
      (hq.trans <| by rw [execMachine_handle_inl_of_notMem _ _ _ _ (by simp [hi]) x
        ((sA, sF) : E.State), Machine.closeEval_map]; rfl).trans
        (congrArg (PMF.map _) (Machine.closeEval_sample _)), tsum_map_mul, PMF.support_map]
    exact ⟨by simpa [hκ] using fvoprfOnInput_expected_tablePotential_le outBits hnodup i x sF,
      fun _ ⟨_, hm, heq⟩ => heq ▸ fvoprfOnInput_flags outBits κ i x sF hκ hm⟩

private theorem execMachine_fvoprf_adv_step {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ tS : ℕ) (hS : (S κ {0}).IsExtQueryBounded tS) (qa : AdvQ)
    (sA : (liftAdversary (S κ {0})).State)
    (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State)
    (hκ : sF.secParam = κ) :
    let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
    let dist := Machine.closeEval (E.runFrom (queryAdv qa) (sA, sF))
    (∑' z, dist z * tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts z.2.2.table ≤
      tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table +
        (tS : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length) ∧
      ∀ z ∈ dist.support, z.2.2.secParam = κ := by
  intro E dist
  let st : E.State := (sA, sF)
  rw [show dist = (Machine.closeEval
      ((corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).runFrom
        (liftNet (((S κ {0}).handle qa).run sA)) sF)).map fun ((r, sA'), sF') =>
          (r, (sA', sF')) by
    rw [show dist = Machine.closeEval ((E.handle (.inr qa)).run st) from
      congrArg Machine.closeEval (Machine.runFrom_query E (.inr qa) st),
      execMachine_handle_inr (fvoprf gen outBits).toProtocol S κ {0} qa st, Machine.closeEval_map],
    tsum_map_mul, PMF.support_map]
  exact ⟨corruptRouter_fvoprf_expected_tablePotential_le gen outBits hnodup κ tS
      (((S κ {0}).handle qa).run sA) sF (hS qa sA) hκ,
    fun _ ⟨⟨⟨r', sA'⟩, sF'⟩, hm, heq⟩ =>
      heq ▸ corruptRouter_fvoprf_flags_runFrom gen outBits κ _ sF hκ (y := ((r', sA'), sF')) hm⟩

private theorem execMachine_fvoprf_expected_tablePotential_le {Param Key : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {ts : List (List Bool × ℕ)} (hnodup : (ts.map Prod.fst).Nodup)
    (κ tS : ℕ) (hS : (S κ {0}).IsExtQueryBounded tS) {α : Type} :
    ∀ (b : ℕ)
      (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
      (sA : (liftAdversary (S κ {0})).State)
      (sF : (corruptRouter {0} ((fvoprf gen outBits).toProtocol κ {0})).State),
      AdvBounded b prog → sF.secParam = κ →
      ∑' y, (Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))) y *
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts y.2.2.table ≤
        tablePotential (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ts sF.table +
          ((b * tS : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ outBits κ)⁻¹) ^ ts.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let E := execMachine (fvoprf gen outBits).toProtocol S κ {0}
  intro b prog sA sF hb hκ
  induction prog generalizing b sA sF with
  | pure _ => exact (tsum_pure_mul _ _).le.trans le_self_add
  | liftBind q k ih =>
    let st : E.State := (sA, sF)
    obtain ⟨hcost, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
    rcases q with kU | (⟨i, x⟩ | qa)
    · exact runFrom_unif_expected_le E kU k st (fun y => tablePotential p ts y.2.2.table) _
        fun r => ih r b sA sF (by simpa using hk r) hκ
    · have ⟨hstep, hflags⟩ := execMachine_fvoprf_party_step gen outBits S hnodup κ i x sA sF hκ
      change ∑' y, (Machine.closeEval (E.runFrom (queryParty i x >>= k) st)) y *
        tablePotential p ts y.2.2.table ≤
        tablePotential p ts sF.table + ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length
      rw [Machine.runFrom_bind, Machine.closeEval_bind]
      exact (tsum_bind_potential_le _ _ (fun z : Option (VOPRFOutput Param Key) × E.State =>
          z.2.2.secParam = κ)
        (fun z => tablePotential p ts z.2.2.table)
        (fun y : α × E.State => tablePotential p ts y.2.2.table)
        (tablePotential p ts sF.table) 0 (((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length)
        (by simpa only [add_zero] using hstep) hflags
        fun z hzκ => ih z.1 b z.2.1 z.2.2 (by simpa using hk z.1) hzκ).trans_eq (by rw [zero_add])
    · have hpos : 0 < b := hcost
      have hnat : tS + (b - 1) * tS = b * tS := by
        rcases b with _ | b
        · omega
        · simp [Nat.succ_mul, add_comm]
      have hb_eq : (tS : ℝ≥0∞) * p ^ ts.length + (((b - 1) * tS : ℕ) : ℝ≥0∞) * p ^ ts.length =
          ((b * tS : ℕ) : ℝ≥0∞) * p ^ ts.length := by
        rw [← add_mul]; exact congrArg (· * _) (by exact_mod_cast hnat)
      have ⟨hstep, hflags⟩ := execMachine_fvoprf_adv_step gen outBits S hnodup κ tS hS qa sA sF hκ
      change ∑' y, (Machine.closeEval (E.runFrom (queryAdv qa >>= k) st)) y *
        tablePotential p ts y.2.2.table ≤ _
      rw [Machine.runFrom_bind, Machine.closeEval_bind, ← hb_eq]
      exact tsum_bind_potential_le _ _ (fun z : AdvR × E.State => z.2.2.secParam = κ)
        (fun z => tablePotential p ts z.2.2.table) (fun y : α × E.State =>
          tablePotential p ts y.2.2.table) _ _ _ hstep hflags
        fun z hzκ => ih z.1 (b - 1) z.2.1 z.2.2 (by simpa using hk z.1) hzκ

private theorem matchesTargets_imp_one_le_tablePotential {Key : Type} [DecidableEq Key]
    (p : ℝ≥0∞) {ts : List (List Bool × ℕ)} (hne : ts ≠ [])
    (tab : List ((Option Key × List Bool) × ℕ))
    (hmatch : ∃ pk : Key, ∀ pair ∈ ts, tab.lookup (some pk, pair.1) = some pair.2) :
    (1 : ℝ≥0∞) ≤ tablePotential p ts tab := by
  obtain ⟨pk, hpk⟩ := hmatch
  obtain ⟨pair0, hpair0⟩ := List.exists_mem_of_ne_nil ts hne
  have hmemKey : pk ∈ tableKeys tab := by
    simp only [tableKeys, List.mem_toFinset, List.mem_filterMap]
    exact ⟨((some pk, pair0.1), pair0.2), List.mem_of_lookup_eq_some (hpk pair0 hpair0), rfl⟩
  have htc : keyTouched ts pk tab = true :=
    List.any_eq_true.mpr ⟨pair0, hpair0, by simp [hpk pair0 hpair0]⟩
  have hal : keyAlive ts pk tab = true :=
    List.all_eq_true.mpr fun pair hp => by simp [hpk pair hp]
  have hnil : ts.filter (fun pair => (tab.lookup (some pk, pair.1)).isNone) = [] :=
    List.filter_eq_nil_iff.mpr fun pair hp => by simp [hpk pair hp]
  have hrem : keyRem ts pk tab = 0 := by simp [keyRem, hnil]
  rw [tablePotential, show (1 : ℝ≥0∞) = keyWeight p ts pk tab by simp [keyWeight, htc, hal, hrem]]
  exact Finset.single_le_sum (f := fun k => keyWeight p ts k tab) (fun _ _ => zero_le) hmemKey

/-- **Adaptive table-potential upper bound for `fvoprf` at `C = {0}`:** starting from an empty
table with `sF.secParam = kappa`, any `AdvBounded b` program running
against `(fvoprf gen outBits, S)` (with `(S kappa {0}).IsExtQueryBounded tS`, bounding external
oracle queries only and permitting unbounded private randomness) can output `true` only with
probability at most
`((b * tS : Nat) : NNReal) * ((2 : NNReal) ^ outBits kappa)^(-1) ^ targets.length` whenever
returning `true` implies some key `pk : Key` matches every entry of the nonempty distinct-input
target list `targets`. -/
public theorem execMachine_fvoprf_true_le_of_matchesTargets {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    {targets : List (List Bool × ℕ)} (hnodup : (targets.map Prod.fst).Nodup) (hne : targets ≠ [])
    (κ b tS : ℕ) (hS : (S κ {0}).IsExtQueryBounded tS)
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Bool)
    (sA : (liftAdversary (S κ {0})).State) (sF : VOPRFState Param Key)
    (hb : AdvBounded b prog) (hκ : sF.secParam = κ)
    (htab : sF.table = [])
    (himp : ∀ sA' sF',
      (true, (sA', sF')) ∈
        (Machine.closeEval
          ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))).support →
      ∃ pk : Key, ∀ pair ∈ targets, sF'.table.lookup (some pk, pair.1) = some pair.2) :
    Game.succProbability
      ((Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))).map
          Prod.fst) ≤
      ((b * tS : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ targets.length := by
  let p : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ outBits κ)⁻¹
  let dist := Machine.closeEval
    ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom prog (sA, sF))
  have hmarkov : dist.map Prod.fst true ≤ ∑' y, dist y * tablePotential p targets y.2.2.table := by
    rw [PMF.map_apply]
    refine tsum_le_tsum fun ⟨bv, sA', sF'⟩ => ?_
    cases bv
    · simp
    · by_cases hpos : dist (true, (sA', sF')) = 0
      · simp [hpos]
      · simpa using mul_le_mul_right (matchesTargets_imp_one_le_tablePotential p hne sF'.table
          (himp sA' sF' ((PMF.mem_support_iff _ _).mpr hpos))) (dist (true, (sA', sF')))
  have hle : dist.map Prod.fst true ≤ ((b * tS : ℕ) : ℝ≥0∞) * p ^ targets.length := by
    simpa [tablePotential, tableKeys, htab] using hmarkov.trans
      (execMachine_fvoprf_expected_tablePotential_le gen outBits S hnodup κ tS hS b prog sA sF hb
        hκ)
  ennreal_to_nnreal [Game.succProbability, p] using hle

end Cslib.Crypto.Protocols.UC.VOPRF
