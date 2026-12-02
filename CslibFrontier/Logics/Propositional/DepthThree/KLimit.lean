/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.KLimit
public import CslibFrontier.Logics.Propositional.SigmaThree
import CslibFrontier.Foundations.Data.BitString.Agree

/-!
# Top-down depth-three lower bounds from high sensitivity

Using the `k`-limit neighbor bound (`BitString.card_not_kLimit_neighbors_le`), this module proves
top-down size lower bounds for depth-three formulas computing Boolean functions with many
high-sensitivity inputs, proving [Meir and Wigderson, Theorem 1.9][MeirWigderson2019] via the
tightened certificate bound of [Smal and Talebanfard, Theorem 2][SmalTalebanfard2018].

*Bounded bottom fan-in `k`.* If `Gs` is a `Π₃^k` formula for `f` and `S` is a nonempty set of false
inputs of `f` each of sensitivity at least `s`, some DNF in `Gs` falsifies a subset `S' ⊆ S` of size
at least `|S| / Gs.length`. Every sensitive neighbor of `x ∈ S'` satisfies that DNF and therefore
cannot be a `k`-limit of `S'`, giving `s ≤ k (n - log₂ (|S| / Gs.length))`
(`IsPiThree.le_mul_sub_logb_of_sensitivityAt`, `le_mul_sub_logb_piThreeSize_of_sensitivityAt`).

*Unbounded bottom fan-in* [Meir and Wigderson, Theorem 1.9][MeirWigderson2019]. For any AND of `m`
DNF formulas with `K` distinct terms (as sets of literals) computing `f`, set `G = m + K`. If
`s - 1 > k (n - log₂ (|S| / G))`, some DNF falsifies `S'` of size at least `|S| / G` while at least
`|S'| / n` `k`-limits of `S'` satisfy it; some distinct term of that DNF then accepts at least
`|S| / (n G²)` inputs, so it depends on at most `n - log₂ (|S| / (n G²))` variables and must exceed
`k` (`DNF.sub_one_le_or_lt_of_all_eval_eq`). Choosing `k = ⌈√s⌉₊` when `|S| ≥ α · 2 ^ n`
(`0 < α ≤ 1`) gives `m + K ≥ (α / n) · 2 ^ (√s / 2)`
(`DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq`), and by De Morgan duality the same lower
bound holds for ORs of CNF formulas when `f` has at least `α · 2 ^ n` true inputs of sensitivity at
least `s` (`CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq`). Because `K` counts distinct
bottom clauses or terms as literal sets, sharing bottom gates in a depth-three circuit only lowers
`m + K`.

## Main results

* `Cslib.Logic.PL.IsPiThree.le_mul_sub_logb_of_sensitivityAt`,
  `Cslib.Logic.PL.le_mul_sub_logb_piThreeSize_of_sensitivityAt`: bounded-bottom-fan-in `Π₃^k`
  lower bound from high-sensitivity false inputs.
* `Cslib.Logic.PL.DNF.sub_one_le_or_lt_of_all_eval_eq`: parameter-`k` tradeoff for unrestricted
  `Π₃` formulas with distinct bottom terms.
* `Cslib.Logic.PL.DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq`,
  `Cslib.Logic.PL.CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq`: Meir and Wigderson's
  `(α / n) · 2 ^ (γ √s)` depth-three lower bound with explicit constant `γ = 1 / 2`.

## References

* [J. Håstad, S. Jukna, P. Pudlák, *Top-down lower bounds for depth-three
  circuits*][HastadJuknaPudlak1995]
* [O. Meir, A. Wigderson, *Prediction from Partial Information and Hindsight, with Application to
  Circuit Lower Bounds*][MeirWigderson2019]
* [A. V. Smal, N. Talebanfard, *Prediction from partial information and hindsight, an alternative
  proof*][SmalTalebanfard2018]
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {n : ℕ}

/-- A term on at most `k` distinct variables cannot accept a `k`-limit of `S'` while rejecting
every member of `S'`. -/
private theorem term_eval_false_of_isKLimit {k : ℕ} {S' : Finset (BitString n)} {t : Term (Fin n)}
    (ht : #(t.map Prod.fst).toFinset ≤ k) (hrej : ∀ x ∈ S', t.eval x = false) {y : BitString n}
    (hy : BitString.IsKLimit k S' y) : t.eval y = false := by
  refine Bool.eq_false_iff.mpr fun hty => ?_
  obtain ⟨x, hxS', hxy⟩ := hy (t.map Prod.fst).toFinset ht
  have htx : t.eval x = true := (Term.eval_eq_true_iff x t).mpr fun l hl => by
    rw [hxy l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))]
    exact (Term.eval_eq_true_iff y t).mp hty l hl
  exact Bool.false_ne_true ((hrej x hxS').symm.trans htx)

/-- A term accepting every member of a nonempty set `T' ⊆ {0, 1}^n` depends on at most
`n - log₂ |T'|` distinct variables. -/
private theorem card_vars_term_le_of_accepts (t : Term (Fin n)) {T' : Finset (BitString n)}
    (hT' : T'.Nonempty) (hacc : ∀ y ∈ T', t.eval y = true) :
    (#(t.map Prod.fst).toFinset : ℝ) ≤ n - Real.logb 2 #T' := by
  set Q := (t.map Prod.fst).toFinset
  have hcard : #T' ≤ 2 ^ (n - #Q) := by
    simpa only [Fintype.card_fin] using
      (BitString.card_le_of_forall_agree (S := T') (F := Q) fun y₁ h₁ y₂ h₂ i hi => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        exact ((Term.eval_eq_true_iff y₁ t).mp (hacc y₁ h₁) l hl).trans
          ((Term.eval_eq_true_iff y₂ t).mp (hacc y₂ h₂) l hl).symm)
  have hQle : #Q ≤ n := (card_le_univ Q).trans_eq (Fintype.card_fin n)
  have hlog : Real.logb 2 (#T' : ℝ) ≤ ((n - #Q : ℕ) : ℝ) :=
    (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hT'.card_pos)
      (Nat.cast_le (α := ℝ).mpr hcard)).trans_eq
      (by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one])
  rw [Nat.cast_sub hQle] at hlog
  linarith

/-- Pigeonhole averaging over a cover: if `B` covers a nonempty `A` with `#B ≤ M`, some `b ∈ B`
covers at least `#A / M` elements of `A`. -/
private theorem exists_mem_div_le_card_filter {α β : Type*}
    {A : Finset α} (hA : A.Nonempty) {B : Finset β} {P : β → α → Prop}
    [∀ b, DecidablePred (P b)] {M : ℝ} (hBM : (#B : ℝ) ≤ M)
    (hcov : ∀ a ∈ A, ∃ b ∈ B, P b a) :
    ∃ b ∈ B, (#A : ℝ) / M ≤ #{a ∈ A | P b a} := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀, -⟩ := hcov a₀ ha₀
  have hBne : B.Nonempty := ⟨b₀, hb₀⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by exact_mod_cast hBne.card_pos) hBM
  by_contra! hall
  have hcover : (#A : ℝ) ≤ ∑ b ∈ B, (#{a ∈ A | P b a} : ℝ) := by
    have hsub : A ⊆ B.biUnion fun b => {a ∈ A | P b a} := fun a ha => by
      obtain ⟨b, hb, hba⟩ := hcov a ha
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, hba⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hlt := hcover.trans_lt (sum_lt_sum_of_nonempty hBne hall)
  rw [sum_const, nsmul_eq_mul] at hlt
  have hle : (#B : ℝ) * (#A / M) ≤ #A :=
    (mul_le_mul_of_nonneg_right hBM (by positivity)).trans_eq (mul_div_cancel₀ _ hMpos.ne')
  linarith

/-- Lower bound on sensitive pairs leaving `S'` when every point in `S'` has sensitivity at least
`s`. -/
private theorem card_mul_le_card_sensitivePairs {s : ℝ} {f : BitString n → Bool}
    {S' : Finset (BitString n)} (hsens : ∀ x ∈ S', s ≤ BitString.sensitivityAt f x) :
    #S' * s ≤ #{p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1} := by
  have heq : #{p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1} =
      ∑ x ∈ S', BitString.sensitivityAt f x := by
    simp only [card_filter, sum_product, BitString.sensitivityAt, BitString.sensitiveCoords,
      BitString.IsSensitiveCoord]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    by_cases h : f (Function.update x i (!x i)) = f x <;> simp [h]
  rw [heq, Nat.cast_sum]
  exact (card_nsmul_le_sum S' _ s hsens).trans_eq' (nsmul_eq_mul _ _)

/-- **Top-down `Π₃^k` lower bound from high-sensitivity false inputs** (original explicit form,
combining the top-down argument of [Meir and Wigderson, Section 4][MeirWigderson2019] with
`BitString.card_not_kLimit_neighbors_le`): if `Gs` is a `Π₃^k` formula for `f` and `S` is a
nonempty set of false inputs of `f` each of sensitivity at least `s`, then
`s ≤ k (n - log₂ (|S| / Gs.length))`. -/
theorem IsPiThree.le_mul_sub_logb_of_sensitivityAt {k : ℕ} {s : ℝ} {f : BitString n → Bool}
    {S : Finset (BitString n)} (hSne : S.Nonempty) (hSzero : ∀ x ∈ S, f x = false)
    (hsens : ∀ x ∈ S, s ≤ BitString.sensitivityAt f x) {Gs : List (DNF (Fin n))}
    (hGs : IsPiThree k f Gs) :
    s ≤ k * (n - Real.logb 2 (#S / Gs.length)) := by
  obtain ⟨d, hdM, hS'card⟩ := exists_mem_div_le_card_filter hSne
    (B := Gs.toFinset) (P := fun d x => d.eval x = false) (M := Gs.length)
    (Nat.cast_le.mpr (List.toFinset_card_le Gs)) fun x hx => by
      obtain ⟨d, hd, hdx⟩ := List.all_eq_false.mp ((hGs.2 x).symm.trans (hSzero x hx))
      exact ⟨d, List.mem_toFinset.mpr hd, Bool.eq_false_iff.mpr hdx⟩
  have hdGs : d ∈ Gs := List.mem_toFinset.mp hdM
  set S' := {x ∈ S | d.eval x = false}
  have hLpos : (0 : ℝ) < Gs.length := by exact_mod_cast List.length_pos_of_mem hdGs
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hS'pos : (0 : ℝ) < #S' := lt_of_lt_of_le (div_pos hSpos hLpos) hS'card
  have hS'ne : S'.Nonempty := card_pos.mp (by exact_mod_cast hS'pos)
  have hsub : ({p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1} : Finset _) ⊆
      {p ∈ S' ×ˢ (univ : Finset (Fin n)) |
        ¬ BitString.IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))} := by
    rintro ⟨x, i⟩ hp
    obtain ⟨hpS', hne⟩ := mem_filter.mp hp
    have hxS' : x ∈ S' := (mem_product.mp hpS').1
    have hfy : f (Function.update x i (!x i)) = true :=
      Bool.eq_true_of_not_eq_false (hSzero x (mem_filter.mp hxS').1 ▸ hne)
    have hdy : d.eval (Function.update x i (!x i)) = true :=
      List.all_eq_true.mp ((hGs.2 _).symm.trans hfy) d hdGs
    refine mem_filter.mpr ⟨hpS', fun hlim => ?_⟩
    obtain ⟨t, htd, hty⟩ := (DNF.eval_eq_true_iff _ d).mp hdy
    have hrej : ∀ z ∈ S', t.eval z = false := fun z hz =>
      Bool.eq_false_iff.mpr fun htz => Bool.false_ne_true
        (((mem_filter.mp hz).2).symm.trans ((DNF.eval_eq_true_iff z d).mpr ⟨t, htd, htz⟩))
    have ht : #(t.map Prod.fst).toFinset ≤ k :=
      (List.toFinset_card_le _).trans ((List.length_map _).trans_le (hGs.1 d hdGs t htd))
    exact Bool.false_ne_true ((term_eval_false_of_isKLimit ht hrej hlim).symm.trans hty)
  have hchain : #S' * s ≤ k * #S' * (n - Real.logb 2 #S') :=
    (card_mul_le_card_sensitivePairs fun x hx => hsens x (mem_filter.mp hx).1).trans
      ((Nat.cast_le.mpr (card_le_card hsub)).trans
        (BitString.card_not_kLimit_neighbors_le S' hS'ne))
  have hs_le : s ≤ k * (n - Real.logb 2 #S') :=
    le_of_mul_le_mul_left (hchain.trans_eq (by ring)) hS'pos
  have hlog : Real.logb 2 (#S / Gs.length) ≤ Real.logb 2 #S' :=
    Real.logb_le_logb_of_le one_lt_two (div_pos hSpos hLpos) hS'card
  exact hs_le.trans (mul_le_mul_of_nonneg_left (by linarith) k.cast_nonneg)

/-- **`Π₃^k` size bound from high-sensitivity false inputs** (original explicit form): for `k ≥ 1`,
if `S` is a nonempty set of false inputs of `f` each of sensitivity at least `s`, then
`s ≤ k (n - log₂ (|S| / piThreeSize k f))`. -/
theorem le_mul_sub_logb_piThreeSize_of_sensitivityAt {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    {f : BitString n → Bool} {S : Finset (BitString n)} (hSne : S.Nonempty)
    (hSzero : ∀ x ∈ S, f x = false) (hsens : ∀ x ∈ S, s ≤ BitString.sensitivityAt f x) :
    s ≤ k * (n - Real.logb 2 (#S / piThreeSize k f)) := by
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize hk fun x => !f x
  have hGs : IsPiThree k f (Fs.map CNF.negate) := by
    rw [isPiThree_iff_isSigmaThree_map_negate, List.map_map,
      show DNF.negate ∘ CNF.negate = id from funext CNF.negate_negate, List.map_id]
    exact hFs
  simpa only [List.length_map, hlen, ← piThreeSize_eq_sigmaThreeSize_not] using
    hGs.le_mul_sub_logb_of_sensitivityAt hSne hSzero hsens

/-- **Parameter-`k` tradeoff for unrestricted `Π₃` formulas** (intermediate step for
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019], using `BitString.card_not_kLimit_neighbors_le`
with distinct bottom terms): if an AND of `m` DNF formulas with `K` distinct terms (as sets of
literals) computes `f` on `n ≥ 1` bits, `G = m + K`, and `S` is a nonempty set of false inputs of
`f` each of sensitivity at least `s`, then for every `k : ℕ` either
`s - 1 ≤ k (n - log₂ (|S| / G))` or `k < n - log₂ (|S| / (n G²))`. -/
theorem DNF.sub_one_le_or_lt_of_all_eval_eq {k : ℕ} (hn : 1 ≤ n) {s : ℝ} {f : BitString n → Bool}
    {S : Finset (BitString n)} (hSne : S.Nonempty) (hSzero : ∀ x ∈ S, f x = false)
    (hsens : ∀ x ∈ S, s ≤ BitString.sensitivityAt f x) {Gs : List (DNF (Fin n))}
    (hGs : ∀ x, (Gs.all fun d => d.eval x) = f x) :
    let G := Gs.length + #(Gs.flatten.map List.toFinset).toFinset
    s - 1 ≤ k * (n - Real.logb 2 (#S / G)) ∨
      (k : ℝ) < n - Real.logb 2 (#S / (n * (G : ℝ) ^ 2)) := by
  intro G
  by_contra! hboth
  obtain ⟨hgt_s, hle_k⟩ := hboth
  -- Step 1: pick a DNF `d ∈ Gs` falsifying a subset `S' ⊆ S` of size `≥ #S / G`
  obtain ⟨d, hdM, hS'card⟩ := exists_mem_div_le_card_filter hSne
    (B := Gs.toFinset) (P := fun d x => d.eval x = false) (M := G)
    (by exact_mod_cast (List.toFinset_card_le Gs).trans (Nat.le_add_right _ _)) fun x hx => by
      obtain ⟨d, hd, hdx⟩ := List.all_eq_false.mp ((hGs x).trans (hSzero x hx))
      exact ⟨d, List.mem_toFinset.mpr hd, Bool.eq_false_iff.mpr hdx⟩
  have hdGs : d ∈ Gs := List.mem_toFinset.mp hdM
  set S' := {x ∈ S | d.eval x = false}
  have hGpos : (0 : ℝ) < G := by
    exact_mod_cast (List.length_pos_of_mem hdGs).trans_le (Nat.le_add_right _ _)
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS'pos : (0 : ℝ) < #S' := lt_of_lt_of_le (div_pos hSpos hGpos) hS'card
  have hS'ne : S'.Nonempty := card_pos.mp (by exact_mod_cast hS'pos)
  -- Step 2: at least `#S'` sensitive pairs yield `k`-limits of `S'` accepted by `f`
  set A := {p ∈ S' ×ˢ (univ : Finset (Fin n)) |
    f (Function.update p.1 p.2 (!p.1 p.2)) = true ∧
      BitString.IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))}
  have hA_ge : (#S' : ℝ) ≤ #A := by
    set Sens := {p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1}
    set Bad := {p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      ¬ BitString.IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))}
    have hsub : Sens ⊆ A ∪ Bad := by
      rintro ⟨x, i⟩ hp
      obtain ⟨hpS', hne⟩ := mem_filter.mp hp
      have hfy : f (Function.update x i (!x i)) = true :=
        Bool.eq_true_of_not_eq_false
          (hSzero x (mem_filter.mp (mem_product.mp hpS').1).1 ▸ hne)
      by_cases hlim : BitString.IsKLimit k S' (Function.update x i (!x i))
      · exact mem_union_left _ (mem_filter.mpr ⟨hpS', hfy, hlim⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hpS', hlim⟩)
    have hSens := card_mul_le_card_sensitivePairs (S' := S') fun x hx =>
      hsens x (mem_filter.mp hx).1
    have hunion : (#Sens : ℝ) ≤ #A + #Bad := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le A Bad)
    have hlog : Real.logb 2 (#S / G) ≤ Real.logb 2 #S' :=
      Real.logb_le_logb_of_le one_lt_two (div_pos hSpos hGpos) hS'card
    have hBad : (#Bad : ℝ) ≤ #S' * (k * (n - Real.logb 2 (#S / G))) :=
      (BitString.card_not_kLimit_neighbors_le S' hS'ne).trans
        ((by ring : (k : ℝ) * #S' * (n - Real.logb 2 #S') =
          #S' * (k * (n - Real.logb 2 #S'))).trans_le
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) k.cast_nonneg)
            hS'pos.le))
    nlinarith
  -- Step 3: project `A` to `T` of size `≥ #S' / n`, each a `k`-limit of `S'` satisfying `d`
  set T : Finset (BitString n) := A.image fun p => Function.update p.1 p.2 (!p.1 p.2)
  have hT_ge : (#S' : ℝ) / n ≤ #T := by
    have hAT : #A ≤ n * #T := by
      have hcov : A ⊆ T.biUnion fun y =>
          (univ : Finset (Fin n)).image fun i => (Function.update y i (!y i), i) := by
        rintro ⟨x, i⟩ hxi
        refine mem_biUnion.mpr ⟨_, mem_image_of_mem _ hxi, mem_image.mpr ⟨i, mem_univ _, ?_⟩⟩
        refine Prod.ext (funext fun j => ?_) rfl
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji]
      calc #A ≤ ∑ y ∈ T,
              #((univ : Finset (Fin n)).image fun i => (Function.update y i (!y i), i)) :=
            (card_le_card hcov).trans card_biUnion_le
        _ ≤ ∑ _y ∈ T, n := sum_le_sum fun _ _ => card_image_le.trans (by simp)
        _ = n * #T := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [div_le_iff₀ hn_pos]
    exact hA_ge.trans ((by exact_mod_cast hAT : (#A : ℝ) ≤ n * #T).trans_eq (mul_comm _ _))
  have hTne : T.Nonempty :=
    card_pos.mp (by exact_mod_cast lt_of_lt_of_le (div_pos hS'pos hn_pos) hT_ge)
  -- Step 4: pick a distinct term `C` of `d` accepting `T' ⊆ T` of size `≥ #T / G`
  have hCeval (t : Term (Fin n)) (z : BitString n) :
      Term.eval z t.toFinset.toList = t.eval z := by
    rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
    simp only [mem_toList, List.mem_toFinset]
  have hdG : #(d.map List.toFinset).toFinset ≤ G :=
    (card_le_card fun C hC => by
      obtain ⟨t, htd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨d, hdGs, htd⟩, rfl⟩)).trans
      (Nat.le_add_left _ _)
  obtain ⟨C, hCd, hT'card⟩ := exists_mem_div_le_card_filter hTne
    (B := (d.map List.toFinset).toFinset) (P := fun C y => Term.eval y C.toList = true) (M := G)
    (Nat.cast_le.mpr hdG) fun y hy => by
      obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hy
      obtain ⟨-, hfy, -⟩ := mem_filter.mp hxi
      have hdy := List.all_eq_true.mp ((hGs _).trans hfy) d hdGs
      obtain ⟨t, htd, hty⟩ := (DNF.eval_eq_true_iff _ d).mp hdy
      exact ⟨t.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem htd), (hCeval t _).trans hty⟩
  obtain ⟨t, htd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hCd)
  set T' := {y ∈ T | Term.eval y t.toFinset.toList = true}
  have hT'_lb : (#S : ℝ) / (n * (G : ℝ) ^ 2) ≤ #T' :=
    calc (#S : ℝ) / (n * (G : ℝ) ^ 2) = #S / G / n / G := by ring
      _ ≤ #S' / n / G := by gcongr
      _ ≤ #T / G := by gcongr
      _ ≤ #T' := hT'card
  have hden : 0 < (n : ℝ) * (G : ℝ) ^ 2 := by positivity
  have hT'ne : T'.Nonempty :=
    card_pos.mp (by exact_mod_cast lt_of_lt_of_le (div_pos hSpos hden) hT'_lb)
  have hvars := card_vars_term_le_of_accepts t.toFinset.toList hT'ne fun y hy =>
    (mem_filter.mp hy).2
  have hlogT' : Real.logb 2 (#S / (n * (G : ℝ) ^ 2)) ≤ Real.logb 2 #T' :=
    Real.logb_le_logb_of_le one_lt_two (div_pos hSpos hden) hT'_lb
  have hQle : #(t.toFinset.toList.map Prod.fst).toFinset ≤ k := by
    exact_mod_cast (by linarith : (#(t.toFinset.toList.map Prod.fst).toFinset : ℝ) ≤ k)
  obtain ⟨y₀, hy₀⟩ := hT'ne
  obtain ⟨hy₀T, hy₀t⟩ := mem_filter.mp hy₀
  obtain ⟨⟨x₀, i₀⟩, hxi₀, rfl⟩ := mem_image.mp hy₀T
  obtain ⟨-, -, hlim₀⟩ := mem_filter.mp hxi₀
  have hrej : ∀ z ∈ S', Term.eval z t.toFinset.toList = false := fun z hz =>
    (hCeval t z).trans <| Bool.eq_false_iff.mpr fun htz => Bool.false_ne_true
      (((mem_filter.mp hz).2).symm.trans ((DNF.eval_eq_true_iff z d).mpr ⟨t, htd, htz⟩))
  exact Bool.false_ne_true ((term_eval_false_of_isKLimit hQle hrej hlim₀).symm.trans hy₀t)

/-- **Top-down depth-three lower bound from high-sensitivity false inputs**
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019], with explicit constant `γ = 1 / 2` via
[Smal and Talebanfard, Theorem 2][SmalTalebanfard2018]: if `f : BitString n → Bool` (`n ≥ 1`) has
sensitivity at least `s` on at least `α · 2 ^ n` false inputs (`0 < α ≤ 1`), then any AND of `m`
DNF formulas with `K` distinct terms (as sets of literals) computing `f` satisfies
`(α / n) · 2 ^ (√s / 2) ≤ m + K`. Sharing bottom AND gates in a top-AND depth-three circuit only
lowers `K`, so `m + K` lower-bounds the circuit size. -/
theorem DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq (hn : 1 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : BitString n → Bool}
    (hdense : α * 2 ^ n ≤ #{x : BitString n | f x = false ∧ s ≤ BitString.sensitivityAt f x})
    {Gs : List (DNF (Fin n))} (hGs : ∀ x, (Gs.all fun d => d.eval x) = f x) :
    α / n * (2 : ℝ) ^ (√s / 2) ≤ Gs.length + #(Gs.flatten.map List.toFinset).toFinset := by
  set S : Finset (BitString n) := {x | f x = false ∧ s ≤ BitString.sensitivityAt f x}
  set K := #(Gs.flatten.map List.toFinset).toFinset
  set G : ℕ := Gs.length + K
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hdense
  have hSne : S.Nonempty := card_pos.mp (by exact_mod_cast hSpos)
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨hfx₀, hsx₀⟩ := (mem_filter.mp hx₀).2
  obtain ⟨d₀, hd₀, hdx₀⟩ := List.all_eq_false.mp ((hGs x₀).trans hfx₀)
  have hm1 : 1 ≤ Gs.length := List.length_pos_of_mem hd₀
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hαn : α / n ≤ 1 := (div_le_one (by positivity)).mpr (hα1.trans hn1)
  have hGR : (G : ℝ) = Gs.length + K := Nat.cast_add _ _
  rw [← hGR]
  -- small sensitivity (`s ≤ 4`): `G ≥ 1` for `s ≤ 0`, and `G ≥ 2 ≥ 2 ^ (√s / 2)` for `0 < s ≤ 4`
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [Real.sqrt_eq_zero_of_nonpos hs0, zero_div, Real.rpow_zero, mul_one]
    exact hαn.trans (by exact_mod_cast hm1.trans (Nat.le_add_right _ _))
  rcases le_or_gt s 4 with hs4 | hs4
  · have hK1 : 1 ≤ K := by
      have hspos : 0 < BitString.sensitivityAt f x₀ := by exact_mod_cast hs0.trans_le hsx₀
      obtain ⟨i, hi⟩ := card_pos.mp hspos
      have hne₀ : f (Function.update x₀ i (!x₀ i)) ≠ f x₀ := (mem_filter.mp hi).2
      have hfy : f (Function.update x₀ i (!x₀ i)) = true :=
        Bool.eq_true_of_not_eq_false (hfx₀ ▸ hne₀)
      have hd₀y := List.all_eq_true.mp ((hGs _).trans hfy) d₀ hd₀
      obtain ⟨t, htd, -⟩ := (DNF.eval_eq_true_iff _ d₀).mp hd₀y
      exact card_pos.mpr ⟨t.toFinset, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨d₀, hd₀, htd⟩, rfl⟩)⟩
    have hpow : (2 : ℝ) ^ (√s / 2) ≤ 2 := by
      have hsq : √s ≤ 2 := (Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩)
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    calc α / n * (2 : ℝ) ^ (√s / 2) ≤ 1 * 2 := mul_le_mul hαn hpow (by positivity) zero_le_one
      _ ≤ G := by exact_mod_cast (by omega : 2 ≤ Gs.length + K)
  -- large sensitivity (`s > 4`): apply the tradeoff at `k = ⌈√s⌉₊`
  by_contra! hlt
  set u := √s
  have hu2 : 2 < u := (Real.lt_sqrt zero_le_two).mpr (by linarith)
  have husq : u ^ 2 = s := Real.sq_sqrt hs0.le
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < Gs.length + K)
  have hlog1 : (n : ℝ) - Real.logb 2 (#S / G) < u / 2 := by
    have hpow : (2 : ℝ) ^ ((n : ℝ) - u / 2) < #S / G := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, div_lt_div_iff₀ (by positivity) hGpos]
      have hGα : (G : ℝ) < α * (2 : ℝ) ^ (u / 2) :=
        hlt.trans_le (mul_le_mul_of_nonneg_right (div_le_self hα0.le hn1) (by positivity))
      calc (2 : ℝ) ^ n * G < 2 ^ n * (α * (2 : ℝ) ^ (u / 2)) :=
            mul_lt_mul_of_pos_left hGα (by positivity)
        _ = α * 2 ^ n * (2 : ℝ) ^ (u / 2) := by ring
        _ ≤ #S * (2 : ℝ) ^ (u / 2) := mul_le_mul_of_nonneg_right hdense (by positivity)
    have h := Real.logb_lt_logb one_lt_two (by positivity) hpow
    rw [Real.logb_rpow two_pos one_lt_two.ne'] at h
    linarith
  have hlog2 : (n : ℝ) - Real.logb 2 (#S / (n * (G : ℝ) ^ 2)) < u := by
    have hpow : (2 : ℝ) ^ ((n : ℝ) - u) < #S / (n * (G : ℝ) ^ 2) := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2u : ((2 : ℝ) ^ (u / 2)) ^ 2 = (2 : ℝ) ^ u := by
        rw [← Real.rpow_mul_natCast zero_le_two]; congr 1; ring
      have hnG : (n : ℝ) * (G : ℝ) ^ 2 < α * (2 : ℝ) ^ u :=
        calc (n : ℝ) * (G : ℝ) ^ 2
            < n * (α / n * (2 : ℝ) ^ (u / 2)) ^ 2 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hGpos.le two_ne_zero) (by positivity)
          _ = α / n * (α * (2 : ℝ) ^ u) := by rw [mul_pow, h2u]; field_simp
          _ ≤ 1 * (α * (2 : ℝ) ^ u) := mul_le_mul_of_nonneg_right hαn (by positivity)
          _ = α * (2 : ℝ) ^ u := one_mul _
      calc (2 : ℝ) ^ n * (n * (G : ℝ) ^ 2) < 2 ^ n * (α * (2 : ℝ) ^ u) :=
            mul_lt_mul_of_pos_left hnG (by positivity)
        _ = α * 2 ^ n * (2 : ℝ) ^ u := by ring
        _ ≤ #S * (2 : ℝ) ^ u := mul_le_mul_of_nonneg_right hdense (by positivity)
    have h := Real.logb_lt_logb one_lt_two (by positivity) hpow
    rw [Real.logb_rpow two_pos one_lt_two.ne'] at h
    linarith
  set k : ℕ := ⌈u⌉₊
  have hu_le : u ≤ k := Nat.le_ceil u
  have hk_lt : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  rcases DNF.sub_one_le_or_lt_of_all_eval_eq (k := k) (s := s) (S := S) hn ⟨x₀, hx₀⟩
      (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2) hGs with hs | hk
  · have hku : (k : ℝ) * (n - Real.logb 2 (#S / G)) < (u + 1) * (u / 2) :=
      (mul_le_mul_of_nonneg_left hlog1.le k.cast_nonneg).trans_lt
        (mul_lt_mul_of_pos_right hk_lt (by linarith))
    have h1 : s - 1 < (u + 1) * (u / 2) := lt_of_le_of_lt hs hku
    nlinarith [mul_pos (sub_pos.mpr hu2) (show (0 : ℝ) < u + 1 by linarith)]
  · linarith

/-- **Top-down depth-three lower bound from high-sensitivity true inputs**
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019], the De Morgan dual case with explicit constant
`γ = 1 / 2`: if `f : BitString n → Bool` (`n ≥ 1`) has sensitivity at least `s` on at least
`α · 2 ^ n` true inputs (`0 < α ≤ 1`), then any OR of `m` CNF formulas with `K` distinct clauses
(as sets of literals) computing `f` satisfies `(α / n) · 2 ^ (√s / 2) ≤ m + K`. Sharing bottom OR
gates in a top-OR depth-three circuit only lowers `K`, so `m + K` lower-bounds the circuit size. -/
theorem CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq (hn : 1 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : BitString n → Bool}
    (hdense : α * 2 ^ n ≤ #{x : BitString n | f x = true ∧ s ≤ BitString.sensitivityAt f x})
    {Fs : List (CNF (Fin n))} (hFs : ∀ x, (Fs.any fun φ => φ.eval x) = f x) :
    α / n * (2 : ℝ) ^ (√s / 2) ≤ Fs.length + #(Fs.flatten.map List.toFinset).toFinset := by
  have hGs (x : BitString n) : ((Fs.map CNF.negate).all fun d => d.eval x) = !f x := by
    rw [← hFs x, List.all_map, Bool.eq_iff_iff]
    simp [List.all_eq_true, List.any_eq_false]
  have hsens_not (x : BitString n) :
      BitString.sensitivityAt (fun y => !f y) x = BitString.sensitivityAt f x := by
    refine congrArg card (ext fun i => ?_)
    simp [BitString.sensitiveCoords, BitString.IsSensitiveCoord]
  have hdense' : α * 2 ^ n ≤
      #{x : BitString n | (!f x) = false ∧ s ≤ BitString.sensitivityAt (fun y => !f y) x} := by
    simpa only [Bool.not_eq_false', hsens_not] using hdense
  have hK : #(((Fs.map CNF.negate).flatten.map List.toFinset).toFinset) ≤
      #(Fs.flatten.map List.toFinset).toFinset := by
    refine (card_le_card fun C hC => ?_).trans (card_image_le (f := image fun l => (l.1, !l.2)))
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, CNF.negate] at hC
    obtain ⟨_, ⟨_, ⟨φ, hφ, rfl⟩, ht⟩, rfl⟩ := hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact mem_image.mpr ⟨c.toFinset,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_flatten.mpr ⟨φ, hφ, hc⟩, rfl⟩),
      by ext; simp [Clause.negate]⟩
  refine (DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq hn hα0 hα1 hdense' hGs).trans ?_
  rw [List.length_map]
  gcongr

end Cslib.Logic.PL
