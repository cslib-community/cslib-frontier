/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
public import Mathlib.Basic.ENNReal.Real
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction Transfer via Expected CNF Mass

This module formalizes restriction transfer without clause-count loss via expected CNF mass
([Li and Zhong][LiZhong2026], `TR26-261` / `arXiv:2610.27127`; [Chukhin et al.][Chukhin2026],
`TR26-248`):

1. **Signed width-`b` CNF mass (`cnfMass`)**: for `f : BitString m → ℝ`, `cnfMass b f : ℝ≥0∞` is
   the infimum of `ENNReal.ofReal (∑ i, |c i|)` over all exact expansions
   `f = ∑ i, c i · 1_{J_i}` where each `J_i` is a width-`b` CNF (and `⊤` when no such expansion
   exists, such as at `b = 0` for non-constant `f`).
2. **Product random restrictions (`Cslib.BitString.rpWeight`)**: each coordinate `i : Fin m` is
   independently left free (`none`) with probability `p`, fixed to `false` with probability
   `(1 - p) / 2`, or fixed to `true` with probability `(1 - p) / 2`.
3. **Expected CNF Mass Bound (`expect_cnfMass_restrict_le_one`)**:
   for every width-`k` CNF `H` on `Fin m` (`1 ≤ b ≤ k`) and `p ∈ [0, 1)` satisfying
   `∑_{b < j ≤ k} C(k, j) · (2p / (1 - p)) ^ j ≤ 1` (in particular, `p ≤ b / (64 * k)`),
   `∑ ρ, ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1`.
   The proof is a direct induction on `H.length`: peeling one clause `C` drops the expected mass
   by `((1 - p) / 2) ^ r · (1 - ∑_{j > b} C(r, j) (2p / (1 - p)) ^ j) · E[Mass_b((H'|_{¬C})|_ρ)]`,
   which is nonnegative, with zero dependence on the number of clauses in `H`.
4. **Circuit-wire conversion (`exists_cnf_of_wire_depth_le`)**: after `Hastad.Sharp` switches every
   gate of AND/OR-depth `≤ d - 2` to `s`-shallow, every argument wire of a depth-`d` top gate
   computes either a width-`s` CNF `H` or its negation `¬H`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.cnfInd`: `{0, 1}`-valued real indicator of a CNF.
* `Cslib.Circuits.Boolean.AC0ShortPointList.cnfMass`: signed `ℓ₁` mass `Mass_b(f)` over exact
  expansions into width-`b` CNFs.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one`: expected
  width-`b` CNF mass bound under random restrictions (`𝔼_{ρ ~ R_p}[Mass_b(H|_ρ)] ≤ 1`).
* `Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one_of_le`: specialization
  to `p ≤ b / (64 * k)`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.abs_sum_mul_le_cnfMass_mul`: bounding signed inner
  products `|∑ x, g x * f x|` by `cnfMass b f` times the maximum width-`b` CNF correlation of `g`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_cnf_of_wire_depth_le`: converting every argument
  wire of a top gate (above `s`-shallow gates) into a width-`s` CNF up to polarity.

## References

* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Finset
open scoped ENNReal

/-! ### Signed width-`b` CNF mass `Mass_b` -/

/-- `{0, 1}`-valued real indicator of a CNF `H`. -/
@[expose] def cnfInd {m : ℕ} (H : CNF (Fin m)) (x : BitString m) : ℝ :=
  if H.eval x = true then 1 else 0

private def HasCnfMassLe {m : ℕ} (b : ℕ) (f : BitString m → ℝ) (M : ℝ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (J : Fin r → CNF (Fin m)),
    (∀ i, ∀ cl ∈ J i, cl.length ≤ b) ∧
    (∑ i : Fin r, |c i|) ≤ M ∧
    ∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x

/-- Signed `ℓ₁` mass `Mass_b(f)` of a real function `f : BitString m → ℝ` over exact expansions
into width-`b` CNFs, valued in `ℝ≥0∞` ([Li and Zhong][LiZhong2026], [Chukhin et al.][Chukhin2026]).

When `f` admits no exact expansion into width-`b` CNFs (for example, at `b = 0` when `f` is
non-constant), the infimum is empty and equals `⊤`. For `1 ≤ b`, every function admits a
point-CNF expansion, so `cnfMass b f ≠ ⊤` (`cnfMass_ne_top`). -/
noncomputable def cnfMass {m : ℕ} (b : ℕ) (f : BitString m → ℝ) : ℝ≥0∞ :=
  ⨅ (M : ℝ) (_ : HasCnfMassLe b f M), ENNReal.ofReal M

private def pointCNF {m : ℕ} (a : BitString m) : CNF (Fin m) :=
  (List.finRange m).map fun i => [(i, a i)]

private theorem eval_pointCNF {m : ℕ} (a x : BitString m) :
    (pointCNF a).eval x = decide (x = a) := by
  unfold pointCNF
  rw [Bool.eq_iff_iff, CNF.eval_map_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    rw [Clause.eval_eq_true_iff] at hi
    obtain ⟨l, hl, hxl⟩ := hi
    rw [List.mem_singleton] at hl
    subst hl
    exact hxl
  · rintro rfl i _
    rw [Clause.eval_eq_true_iff]
    exact ⟨(i, x i), List.mem_singleton_self _, rfl⟩

private theorem hasCnfMassLe_nonempty {m b : ℕ} (hb : 1 ≤ b) (f : BitString m → ℝ) :
    {M : ℝ | HasCnfMassLe b f M}.Nonempty := by
  let e : Fin (Fintype.card (BitString m)) ≃ BitString m := (Fintype.equivFin (BitString m)).symm
  refine ⟨∑ i, |f (e i)|, Fintype.card (BitString m), fun i => f (e i),
    fun i => pointCNF (e i), ?_, le_rfl, fun x => ?_⟩
  · intro i cl hcl
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hcl
    simpa using hb
  · rw [Finset.sum_eq_single (e.symm x)]
    · simp only [Equiv.apply_symm_apply, cnfInd, eval_pointCNF, decide_true, ↓reduceIte, mul_one]
    · intro i _ hne
      have hxne : x ≠ e i := fun h => hne (e.injective (by simpa using h.symm))
      simp only [cnfInd, eval_pointCNF, decide_eq_false hxne, Bool.false_eq_true, ↓reduceIte,
        mul_zero]
    · intro hmem
      exact absurd (mem_univ _) hmem

private theorem nonneg_of_hasCnfMassLe {m b : ℕ} {f : BitString m → ℝ} {M : ℝ}
    (hM : HasCnfMassLe b f M) : 0 ≤ M := by
  obtain ⟨_, c, _, -, hsum, -⟩ := hM
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hsum

theorem cnfMass_ne_top {m b : ℕ} (hb : 1 ≤ b) (f : BitString m → ℝ) : cnfMass b f ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hasCnfMassLe_nonempty hb f
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le M hM)

theorem cnfMass_le_of_decomp {m b r : ℕ} {f : BitString m → ℝ} {c : Fin r → ℝ}
    {J : Fin r → CNF (Fin m)} (hJ : ∀ i, ∀ cl ∈ J i, cl.length ≤ b)
    (hf : ∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x) :
    cnfMass b f ≤ ENNReal.ofReal (∑ i : Fin r, |c i|) :=
  iInf₂_le _ ⟨r, c, J, hJ, le_rfl, hf⟩

/-- Lower bound on `cnfMass b f`: if every exact width-`b` CNF expansion of `f` has `ℓ₁` weight at
least `L`, then `L ≤ cnfMass b f`. In particular, if no such expansion exists, `cnfMass b f = ⊤`. -/
theorem le_cnfMass {m b : ℕ} {f : BitString m → ℝ} {L : ℝ≥0∞}
    (hL : ∀ (r : ℕ) (c : Fin r → ℝ) (J : Fin r → CNF (Fin m)),
      (∀ i, ∀ cl ∈ J i, cl.length ≤ b) →
      (∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x) →
      L ≤ ENNReal.ofReal (∑ i : Fin r, |c i|)) :
    L ≤ cnfMass b f :=
  le_iInf₂ fun _ ⟨r, c, J, hJ, hsum, hf⟩ => (hL r c J hJ hf).trans (ENNReal.ofReal_le_ofReal hsum)

theorem cnfMass_zero {m b : ℕ} : cnfMass b (fun _ : BitString m => (0 : ℝ)) = 0 := by
  refine le_antisymm ?_ zero_le
  have h := cnfMass_le_of_decomp (b := b) (r := 0) (f := fun _ : BitString m => (0 : ℝ))
    (c := Fin.elim0) (J := Fin.elim0) (fun i => i.elim0) (fun _ => by simp)
  simpa using h

theorem cnfMass_widthCNF_le_one {m b : ℕ} {H : CNF (Fin m)} (hH : ∀ c ∈ H, c.length ≤ b) :
    cnfMass b (cnfInd H) ≤ 1 := by
  have h := cnfMass_le_of_decomp (b := b) (r := 1) (f := cnfInd H) (c := fun _ => (1 : ℝ))
    (J := fun _ => H) (fun _ => hH) (fun x => by simp)
  simpa using h

theorem cnfMass_sub_le {m b : ℕ} (f₁ f₂ : BitString m → ℝ) :
    cnfMass b (fun x => f₁ x - f₂ x) ≤ cnfMass b f₁ + cnfMass b f₂ := by
  unfold cnfMass
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun M₂ hM₂ => le_iInf₂ fun M₁ hM₁ => ?_
  obtain ⟨r₁, c₁, J₁, hJ₁, hM₁', hf₁⟩ := hM₁
  obtain ⟨r₂, c₂, J₂, hJ₂, hM₂', hf₂⟩ := hM₂
  let c : Fin (r₁ + r₂) → ℝ := Fin.append c₁ (fun i => -c₂ i)
  let J : Fin (r₁ + r₂) → CNF (Fin m) := Fin.append J₁ J₂
  have hJ : ∀ i, ∀ cl ∈ J i, cl.length ≤ b := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [J, Fin.append_left] using hJ₁ i₁
    · simpa [J, Fin.append_right] using hJ₂ i₂
  have hsum : (∑ i : Fin (r₁ + r₂), |c i|) = (∑ i, |c₁ i|) + (∑ i, |c₂ i|) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine sum_congr rfl fun i _ => by simp [c, Fin.append_left]
    · refine sum_congr rfl fun i _ => by simp [c, Fin.append_right]
  have hdecomp : ∀ x, f₁ x - f₂ x = ∑ i : Fin (r₁ + r₂), c i * cnfInd (J i) x := by
    intro x
    rw [Fin.sum_univ_add, hf₁ x, hf₂ x, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => by simp [c, J, Fin.append_left]
    · refine sum_congr rfl fun i _ => by simp [c, J, Fin.append_right]
  exact (cnfMass_le_of_decomp hJ hdecomp).trans
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le)

theorem cnfMass_mul_cnfInd_le {m b : ℕ} {H : CNF (Fin m)}
    (hH : ∀ c ∈ H, c.length ≤ b) (f : BitString m → ℝ) :
    cnfMass b (fun x => cnfInd H x * f x) ≤ cnfMass b f := by
  refine le_iInf₂ fun M hM => ?_
  obtain ⟨r, c, J, hJ, hsum, hf⟩ := hM
  have hJ' : ∀ i, ∀ cl ∈ H ++ J i, cl.length ≤ b := by
    intro i cl hcl
    rcases List.mem_append.1 hcl with h1 | h2
    · exact hH cl h1
    · exact hJ i cl h2
  have hdecomp : ∀ x, cnfInd H x * f x = ∑ i : Fin r, c i * cnfInd (H ++ J i) x := by
    intro x
    rw [hf x, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [cnfInd, CNF.eval_append, Bool.and_eq_true]
    by_cases h1 : H.eval x = true <;> by_cases h2 : (J i).eval x = true <;>
      simp [h1, h2]
  exact (cnfMass_le_of_decomp hJ' hdecomp).trans (ENNReal.ofReal_le_ofReal hsum)

/-- Bounding the signed correlation `|∑ x, g x * f x|` by `cnfMass b f` times any uniform bound `κ`
over width-`b` CNFs. -/
theorem abs_sum_mul_le_cnfMass_mul {m b : ℕ} (hb : 1 ≤ b) (g f : BitString m → ℝ) {κ : ℝ}
    (hκ : ∀ H : CNF (Fin m), (∀ c ∈ H, c.length ≤ b) → |∑ x : BitString m, g x * cnfInd H x| ≤ κ) :
    ENNReal.ofReal |∑ x : BitString m, g x * f x| ≤ cnfMass b f * ENNReal.ofReal κ := by
  have hexp {r : ℕ} {c : Fin r → ℝ} {J : Fin r → CNF (Fin m)}
      (hf : ∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x) :
      ∑ x : BitString m, g x * f x =
        ∑ i : Fin r, c i * ∑ x : BitString m, g x * cnfInd (J i) x := by
    calc ∑ x : BitString m, g x * f x
        = ∑ x : BitString m, ∑ i : Fin r, c i * (g x * cnfInd (J i) x) := by
            refine sum_congr rfl fun x _ => ?_
            rw [hf x, Finset.mul_sum]
            refine sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin r, ∑ x : BitString m, c i * (g x * cnfInd (J i) x) := Finset.sum_comm
      _ = ∑ i : Fin r, c i * ∑ x : BitString m, g x * cnfInd (J i) x :=
            sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hκ_nn : 0 ≤ κ := (abs_nonneg _).trans (hκ [] fun _ h => by simp at h)
  rcases hκ_nn.eq_or_lt with hκ0 | hκ_pos
  · have h0 : ∑ x : BitString m, g x * f x = 0 := by
      obtain ⟨M, r, c, J, hJ, -, hf⟩ := hasCnfMassLe_nonempty hb f
      rw [hexp hf]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : |∑ x : BitString m, g x * cnfInd (J i) x| ≤ 0 := hκ0 ▸ hκ (J i) (hJ i)
      have hi0 : ∑ x : BitString m, g x * cnfInd (J i) x = 0 := abs_nonpos_iff.1 hi
      rw [hi0, mul_zero]
    rw [h0, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκ_pos).ne' ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun M hM => ?_
    obtain ⟨r, c, J, hJ, hsum, hf⟩ := hM
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκ_pos).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (nonneg_of_hasCnfMassLe ⟨r, c, J, hJ, hsum, hf⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hexp hf]
    calc |∑ i : Fin r, c i * ∑ x : BitString m, g x * cnfInd (J i) x|
        ≤ ∑ i : Fin r, |c i * ∑ x : BitString m, g x * cnfInd (J i) x| := abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin r, |c i| * |∑ x : BitString m, g x * cnfInd (J i) x| :=
            sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ i : Fin r, |c i| * κ :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hκ (J i) (hJ i)) (abs_nonneg _)
      _ = (∑ i : Fin r, |c i|) * κ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * κ := mul_le_mul_of_nonneg_right hsum hκ_pos.le

/-! ### Chukhin's Expected CNF Mass Bound -/

/-- Split a sum over `PartialAssignment (Fin m)` into coordinates in `S` and coordinates outside
`S`. -/
private theorem sum_rpWeight_split {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin m)) (F : PartialAssignment (Fin m) → ℝ≥0∞) :
    ∑ ρ : PartialAssignment (Fin m), ENNReal.ofReal (rpWeight p ρ) * F ρ =
      ∑ ρS : S → Option Bool, ENNReal.ofReal (∏ i : S, rpCoordWeight p (ρS i)) *
        ∑ ρR : {i : Fin m // i ∉ S} → Option Bool,
          ENNReal.ofReal (∏ i : {i : Fin m // i ∉ S}, rpCoordWeight p (ρR i)) *
            F (fun j => if h : j ∈ S then ρS ⟨j, h⟩ else ρR ⟨j, h⟩) := by
  let e : (S → Option Bool) × ({i : Fin m // i ∉ S} → Option Bool) ≃ PartialAssignment (Fin m) :=
    { toFun := fun pr j => if h : j ∈ S then pr.1 ⟨j, h⟩ else pr.2 ⟨j, h⟩
      invFun := fun ρ => (fun i => ρ i.val, fun i => ρ i.val)
      left_inv := fun ⟨ρS, ρR⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · dsimp only; exact dite_eq_left i.property
        · dsimp only; exact dite_eq_right i.property
      right_inv := fun ρ => by funext j; dsimp only; split_ifs <;> rfl }
  rw [← Fintype.sum_equiv e (fun pr => ENNReal.ofReal (rpWeight p (e pr)) * F (e pr)) _
    (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun ρS _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ρR _ => ?_
  have hprod : rpWeight p (e (ρS, ρR)) =
      (∏ i : S, rpCoordWeight p (ρS i)) * ∏ i : {i : Fin m // i ∉ S}, rpCoordWeight p (ρR i) := by
    let eCoord : (S ⊕ {i : Fin m // i ∉ S}) ≃ Fin m := Equiv.sumCompl (fun j : Fin m => j ∈ S)
    unfold rpWeight
    rw [← Fintype.prod_equiv eCoord (fun x => rpCoordWeight p (e (ρS, ρR) (eCoord x))) _
      (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      change rpCoordWeight p (if h : i.val ∈ S then ρS ⟨i.val, h⟩ else ρR ⟨i.val, h⟩) =
        rpCoordWeight p (ρS i)
      rw [dite_eq_left i.property]
    · refine prod_congr rfl fun i _ => ?_
      change rpCoordWeight p (if h : i.val ∈ S then ρS ⟨i.val, h⟩ else ρR ⟨i.val, h⟩) =
        rpCoordWeight p (ρR i)
      rw [dite_eq_right i.property]
  have hSnn : 0 ≤ ∏ i : S, rpCoordWeight p (ρS i) :=
    Finset.prod_nonneg fun _ _ => rpCoordWeight_nonneg hp0 hp1 _
  rw [hprod, ENNReal.ofReal_mul hSnn, mul_assoc]
  rfl

private theorem eval_clause_eq_true_of_taut {m : ℕ} {c : Clause (Fin m)}
    {l₁ l₂ : Literal (Fin m)} (h1 : l₁ ∈ c) (h2 : l₂ ∈ c) (hfst : l₁.1 = l₂.1)
    (hsnd : l₁.2 ≠ l₂.2) (x : BitString m) : c.eval x = true := by
  rw [Clause.eval_eq_true_iff]
  by_cases hx : x l₁.1 = l₁.2
  · exact ⟨l₁, h1, hx⟩
  · refine ⟨l₂, h2, ?_⟩
    rw [← hfst]
    cases h : x l₁.1 <;> cases h1' : l₁.2 <;> cases h2' : l₂.2 <;> simp_all

/-- Exact `R_p`-weight on `S` of restrictions that avoid satisfying polarities `val : S → Bool`
while leaving strictly more than `b` coordinates of `S` free. -/
private theorem sum_rpCoordWeight_wide_eq {m b : ℕ} (p : ℝ) (S : Finset (Fin m))
    (val : S → Bool) :
    ∑ ρS ∈ univ.filter (fun ρS : S → Option Bool =>
        (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)),
      ∏ i : S, rpCoordWeight p (ρS i) =
    ∑ j ∈ Ioc b #S, ((#S).choose j : ℝ) * p ^ j * ((1 - p) / 2) ^ (#S - j) := by
  let isWide (ρS : S → Option Bool) : Prop :=
    (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)
  let toSet (ρS : S → Option Bool) : Finset S := univ.filter fun i : S => ρS i = none
  let fromSet (W : Finset S) : S → Option Bool :=
    fun i => if i ∈ W then none else some (!(val i))
  have hbij : ∑ ρS ∈ univ.filter isWide, ∏ i : S, rpCoordWeight p (ρS i) =
      ∑ W ∈ (univ : Finset (Finset S)).filter (fun W => b < #W),
        p ^ #W * ((1 - p) / 2) ^ (#S - #W) := by
    refine sum_bij (fun ρS _ => toSet ρS)
      (fun ρS hρS => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρS).2.2⟩)
      (fun ρ₁ h₁ ρ₂ h₂ heq => funext fun i => ?_) (fun W hW => ?_) (fun ρS _ => ?_)
    · have hiff : ρ₁ i = none ↔ ρ₂ i = none := by simpa [toSet] using Finset.ext_iff.1 heq i
      cases hρ1 : ρ₁ i with
      | none => exact (hiff.1 hρ1).symm
      | some v₁ =>
        cases hρ2 : ρ₂ i with
        | none => exact absurd (hiff.2 hρ2) (by simp [hρ1])
        | some v₂ =>
          have hv1 : v₁ ≠ val i := fun h => (mem_filter.1 h₁).2.1 i (h ▸ hρ1)
          have hv2 : v₂ ≠ val i := fun h => (mem_filter.1 h₂).2.1 i (h ▸ hρ2)
          cases v₁ <;> cases v₂ <;> cases val i <;> simp_all
    · have hts : toSet (fromSet W) = W := by
        ext i
        by_cases hi : i ∈ W <;> simp [toSet, fromSet, hi]
      refine ⟨fromSet W, mem_filter.2 ⟨mem_univ _, fun i => ?_, ?_⟩, hts⟩
      · dsimp only [fromSet]
        split_ifs
        · simp
        · cases val i <;> simp
      · change b < #(toSet (fromSet W))
        rw [hts]
        exact (mem_filter.1 hW).2
    · have hprod : (∏ i : S, rpCoordWeight p (ρS i)) =
          ∏ i : S, if i ∈ toSet ρS then p else (1 - p) / 2 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ toSet ρS
        · simp [hi, (mem_filter.1 hi).2, rpCoordWeight]
        · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
          simp [hi, hv, rpCoordWeight]
      rw [hprod, prod_ite, prod_const, prod_const]
      have h1 : #(univ.filter fun i : S => i ∈ toSet ρS) = #(toSet ρS) := by
        rw [filter_mem_eq_inter, univ_inter]
      have hadd := card_filter_add_card_filter_not (s := (univ : Finset S)) (· ∈ toSet ρS)
      rw [h1, card_univ, Fintype.card_coe] at hadd
      rw [h1, show #(univ.filter fun i : S => i ∉ toSet ρS) = #S - #(toSet ρS) by omega]
  rw [hbij, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ioc b #S)
    (fun W hW => mem_Ioc.2 ⟨(mem_filter.1 hW).2,
      (card_le_univ W).trans (by rw [Fintype.card_coe])⟩)]
  refine sum_congr rfl fun j hj => ?_
  have heq : ((univ.filter fun W : Finset S => b < #W).filter fun W => #W = j) =
      powersetCard j (univ : Finset S) := by
    ext W
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Ioc.1 hj).1, h⟩⟩
  rw [sum_congr rfl (fun W hW => by rw [(mem_filter.1 hW).2]), sum_const, heq, card_powersetCard,
    card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]

/-- Binomial domination: under Chukhin's parameter bound `hϑ`, the wide restriction weight on `S`
(`#S ≤ k`) is at most the falsifying weight `((1 - p) / 2) ^ #S`. -/
private theorem sum_wide_weight_le_fals_weight {b r k : ℕ} (hrk : r ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hϑ : ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1) :
    ∑ j ∈ Ioc b r, (r.choose j : ℝ) * p ^ j * ((1 - p) / 2) ^ (r - j) ≤ ((1 - p) / 2) ^ r := by
  have h1p_pos : 0 < 1 - p := sub_pos.2 hp1
  have hfactor : ∑ j ∈ Ioc b r, (r.choose j : ℝ) * p ^ j * ((1 - p) / 2) ^ (r - j) =
      ((1 - p) / 2) ^ r * ∑ j ∈ Ioc b r, (r.choose j : ℝ) * (2 * p / (1 - p)) ^ j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hpow : ((1 - p) / 2) ^ r = ((1 - p) / 2) ^ j * ((1 - p) / 2) ^ (r - j) := by
      rw [← pow_add, Nat.add_sub_of_le (mem_Ioc.1 hj).2]
    have hratio : ((1 - p) / 2) ^ j * (2 * p / (1 - p)) ^ j = p ^ j := by
      rw [← mul_pow]; congr 1; field_simp [h1p_pos.ne']
    rw [hpow, ← hratio]; ring
  have hsum_le : ∑ j ∈ Ioc b r, (r.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1 :=
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose j hrk) (by positivity)).trans
      ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hrk) fun _ _ _ => by positivity).trans
        hϑ)
  rw [hfactor]
  have hpow_nn : (0 : ℝ) ≤ ((1 - p) / 2) ^ r := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum_le hpow_nn

/-- Pointwise single-clause peeling bound for a non-tautological clause `C` with variable set `S`
and unique polarities `val : S → Bool`: wide case `1_{C ∧ H'} = 1_{H'} - 1_{¬C} · 1_{H'|_{¬C}}`. -/
private theorem cnfMass_cons_restrictBy_wide_le {m b : ℕ} (hb : 1 ≤ b) (C : Clause (Fin m))
    (H' : CNF (Fin m)) (S : Finset (Fin m)) (val : S → Bool)
    (hval_mem : ∀ i : S, (i.val, val i) ∈ C)
    (hval_uniq : ∀ l ∈ C, ∃ hi : l.1 ∈ S, l.2 = val ⟨l.1, hi⟩)
    (ρS : S → Option Bool) (ρR : {i : Fin m // i ∉ S} → Option Bool)
    (hunsat : ∀ i : S, ρS i ≠ some (val i)) :
    let comb (σS : S → Option Bool) : PartialAssignment (Fin m) :=
      fun j => if h : j ∈ S then σS ⟨j, h⟩ else ρR ⟨j, h⟩
    let ρFals : S → Option Bool := fun i => some (!(val i))
    cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS))) ≤
      cnfMass b (cnfInd (H'.restrictBy (comb ρS))) +
        cnfMass b (cnfInd (H'.restrictBy (comb ρFals))) := by
  intro comb ρFals
  have hcomb (σS : S → Option Bool) (i : S) : comb σS i.val = σS i := dite_eq_left i.property
  let negC : CNF (Fin m) :=
    (univ.filter fun i : S => ρS i = none).toList.map fun i => [(i.val, !(val i))]
  have hnegC_width : ∀ cl ∈ negC, cl.length ≤ b := fun cl hcl => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hcl
    simpa using hb
  have heq_sub : cnfInd (CNF.restrictBy (C :: H') (comb ρS)) =
      fun x => cnfInd (H'.restrictBy (comb ρS)) x -
        cnfInd negC x * cnfInd (H'.restrictBy (comb ρFals)) x := by
    funext x
    have hneg_fill (i : S) (hneg : negC.eval x = true) : (comb ρS).fill x i.val = !(val i) := by
      cases hρ : ρS i with
      | none =>
        have hcl := (CNF.eval_map_eq_true_iff x _ _).1 hneg i
          (mem_toList.2 (mem_filter.2 ⟨mem_univ _, hρ⟩))
        rw [Clause.eval_eq_true_iff] at hcl
        obtain ⟨_, hl', hxl'⟩ := hcl
        rw [List.mem_singleton.1 hl'] at hxl'
        rw [PartialAssignment.fill_of_eq_none (hcomb ρS i ▸ hρ), hxl']
      | some v =>
        have hvne : v ≠ val i := fun heq => hunsat i (heq ▸ hρ)
        rw [PartialAssignment.fill_of_eq_some (hcomb ρS i ▸ hρ)]
        cases hv : v <;> cases hval : val i <;> simp_all
    have hnegC_iff : negC.eval x = true ↔ C.eval ((comb ρS).fill x) = false := by
      constructor
      · intro hneg
        rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
        push Not
        intro l hlc
        obtain ⟨hi, hv⟩ := hval_uniq l hlc
        rw [hv, hneg_fill ⟨l.1, hi⟩ hneg]
        cases val ⟨l.1, hi⟩ <;> simp
      · intro h
        rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff] at h
        push Not at h
        rw [CNF.eval_map_eq_true_iff]
        intro i hi
        have hne := h (i.val, val i) (hval_mem i)
        rw [PartialAssignment.fill_of_eq_none
          (hcomb ρS i ▸ (mem_filter.1 (mem_toList.1 hi)).2)] at hne
        rw [Clause.eval_eq_true_iff]
        refine ⟨(i.val, !(val i)), List.mem_singleton_self _, ?_⟩
        cases hx : x i.val <;> cases hval : val i <;> simp_all
    have hfill_eq (hneg : negC.eval x = true) : (comb ρS).fill x = (comb ρFals).fill x := by
      funext j
      by_cases hj : j ∈ S
      · rw [PartialAssignment.fill_of_eq_some (hcomb ρFals ⟨j, hj⟩), hneg_fill ⟨j, hj⟩ hneg]
      · simp [PartialAssignment.fill, comb, hj]
    simp only [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons]
    by_cases hneg : negC.eval x = true
    · rw [hnegC_iff.1 hneg, Bool.false_and, hfill_eq hneg]
      simp [hneg]
    · have hct : C.eval ((comb ρS).fill x) = true :=
        Bool.eq_true_of_not_eq_false fun hce => hneg (hnegC_iff.2 hce)
      simp [hneg, hct]
  rw [heq_sub]
  exact (cnfMass_sub_le _ _).trans (add_le_add le_rfl (cnfMass_mul_cnfInd_le hnegC_width _))

/-- Pointwise single-clause peeling bound for a non-tautological clause `C` with variable set `S`
and unique polarities `val : S → Bool`. -/
private theorem cnfMass_cons_restrictBy_le {m b : ℕ} (hb : 1 ≤ b) (C : Clause (Fin m))
    (H' : CNF (Fin m)) (S : Finset (Fin m)) (val : S → Bool)
    (hval_mem : ∀ i : S, (i.val, val i) ∈ C)
    (hval_uniq : ∀ l ∈ C, ∃ hi : l.1 ∈ S, l.2 = val ⟨l.1, hi⟩)
    (ρS : S → Option Bool) (ρR : {i : Fin m // i ∉ S} → Option Bool) :
    let comb (σS : S → Option Bool) : PartialAssignment (Fin m) :=
      fun j => if h : j ∈ S then σS ⟨j, h⟩ else ρR ⟨j, h⟩
    let ρFals : S → Option Bool := fun i => some (!(val i))
    let isWide : Prop :=
      (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)
    cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS))) ≤
      if ρS = ρFals then 0
      else if isWide then
        cnfMass b (cnfInd (H'.restrictBy (comb ρS))) +
          cnfMass b (cnfInd (H'.restrictBy (comb ρFals)))
      else cnfMass b (cnfInd (H'.restrictBy (comb ρS))) := by
  intro comb ρFals isWide
  have hcomb (σS : S → Option Bool) (i : S) : comb σS i.val = σS i := dite_eq_left i.property
  split_ifs with hfals hwide
  · subst hfals
    have hzero : cnfInd (CNF.restrictBy (C :: H') (comb ρFals)) = fun _ => 0 := by
      funext x
      have hcfalse : C.eval ((comb ρFals).fill x) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨l, hlc, hxl⟩ := (Clause.eval_eq_true_iff _ C).1 htrue
        obtain ⟨hi, hv⟩ := hval_uniq l hlc
        rw [PartialAssignment.fill_of_eq_some (hcomb ρFals ⟨l.1, hi⟩), hv] at hxl
        cases val ⟨l.1, hi⟩ <;> simp at hxl
      simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, hcfalse]
    rw [hzero, cnfMass_zero]
  · exact cnfMass_cons_restrictBy_wide_le hb C H' S val hval_mem hval_uniq ρS ρR hwide.1
  · by_cases hsat : ∃ i : S, ρS i = some (val i)
    · obtain ⟨i, hi⟩ := hsat
      have heq : cnfInd (CNF.restrictBy (C :: H') (comb ρS)) =
          cnfInd (H'.restrictBy (comb ρS)) := by
        funext x
        have hct : C.eval ((comb ρS).fill x) = true := (Clause.eval_eq_true_iff _ _).2
          ⟨(i.val, val i), hval_mem i, PartialAssignment.fill_of_eq_some (hcomb ρS i ▸ hi) x⟩
        simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, hct]
      rw [heq]
    · push Not at hsat
      have hcard_le : #(univ.filter fun i : S => ρS i = none) ≤ b :=
        Nat.le_of_not_lt fun hgt => hwide ⟨hsat, hgt⟩
      let c' : Clause (Fin m) :=
        (univ.filter fun i : S => ρS i = none).toList.map fun i => (i.val, val i)
      have hc'_width : ∀ cl ∈ ([c'] : CNF (Fin m)), cl.length ≤ b := fun cl hcl => by
        rw [List.mem_singleton.1 hcl, List.length_map, Finset.length_toList]
        exact hcard_le
      have heq : cnfInd (CNF.restrictBy (C :: H') (comb ρS)) =
          fun x => cnfInd [c'] x * cnfInd (H'.restrictBy (comb ρS)) x := by
        funext x
        have hc'_eval : c'.eval x = C.eval ((comb ρS).fill x) := by
          rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
          constructor
          · rintro ⟨l, hl, hxl⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
            refine ⟨(i.val, val i), hval_mem i, ?_⟩
            rw [PartialAssignment.fill_of_eq_none
              (hcomb ρS i ▸ (mem_filter.1 (mem_toList.1 hi)).2), hxl]
          · rintro ⟨l, hlc, hxl⟩
            obtain ⟨hi, hv⟩ := hval_uniq l hlc
            cases hρ : ρS ⟨l.1, hi⟩ with
            | none =>
              rw [PartialAssignment.fill_of_eq_none (hcomb ρS ⟨l.1, hi⟩ ▸ hρ)] at hxl
              exact ⟨(l.1, val ⟨l.1, hi⟩), List.mem_map.2
                ⟨⟨l.1, hi⟩, mem_toList.2 (mem_filter.2 ⟨mem_univ _, hρ⟩), rfl⟩, hv ▸ hxl⟩
            | some v =>
              rw [PartialAssignment.fill_of_eq_some (hcomb ρS ⟨l.1, hi⟩ ▸ hρ), hv] at hxl
              exact absurd (hxl ▸ hρ) (hsat ⟨l.1, hi⟩)
        simp only [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          hc'_eval]
        cases C.eval ((comb ρS).fill x) <;> cases H'.eval ((comb ρS).fill x) <;> simp
      rw [heq]
      exact cnfMass_mul_cnfInd_le hc'_width _

/-- Core single-clause peeling inequality for expected CNF mass: adding one width-`≤ k` clause
`C` does not increase the expected width-`b` CNF mass under `R_p`. -/
private theorem expect_cnfMass_cons_le {m b k : ℕ} (hb : 1 ≤ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hϑ : ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1)
    (C : Clause (Fin m)) (hC : C.length ≤ k) (H' : CNF (Fin m)) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (CNF.restrictBy (C :: H') ρ)) ≤
      ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H'.restrictBy ρ)) := by
  by_cases htaut : ∃ l₁ ∈ C, ∃ l₂ ∈ C, l₁.1 = l₂.1 ∧ l₁.2 ≠ l₂.2
  · obtain ⟨l₁, h1, l₂, h2, hfst, hsnd⟩ := htaut
    refine le_of_eq (sum_congr rfl fun ρ _ => ?_)
    have heq : cnfInd (CNF.restrictBy (C :: H') ρ) = cnfInd (H'.restrictBy ρ) := funext fun x => by
      simp only [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons,
        eval_clause_eq_true_of_taut h1 h2 hfst hsnd, Bool.true_and]
    rw [heq]
  · push Not at htaut
    let S : Finset (Fin m) := (C.map Prod.fst).toFinset
    have hS_le : #S ≤ k :=
      (List.toFinset_card_le _).trans (by simpa only [List.length_map] using hC)
    choose valLit hvalLit_mem hvalLit_fst using fun i : S =>
      List.mem_map.1 (List.mem_toFinset.1 i.property)
    let val (i : S) : Bool := (valLit i).2
    have hval_mem (i : S) : (i.val, val i) ∈ C := by
      simpa only [val, ← hvalLit_fst i] using hvalLit_mem i
    have hval_uniq : ∀ l ∈ C, ∃ hi : l.1 ∈ S, l.2 = val ⟨l.1, hi⟩ := fun l hlc =>
      have hi : l.1 ∈ S := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlc, rfl⟩)
      ⟨hi, htaut l hlc (l.1, val ⟨l.1, hi⟩) (hval_mem ⟨l.1, hi⟩) rfl⟩
    rw [sum_rpWeight_split hp0 hp1.le S, sum_rpWeight_split hp0 hp1.le S]
    let comb (ρS : S → Option Bool) (ρR : {i : Fin m // i ∉ S} → Option Bool) :
        PartialAssignment (Fin m) :=
      fun j => if h : j ∈ S then ρS ⟨j, h⟩ else ρR ⟨j, h⟩
    let wS (ρS : S → Option Bool) : ℝ≥0∞ := ENNReal.ofReal (∏ i : S, rpCoordWeight p (ρS i))
    let wR (ρR : {i : Fin m // i ∉ S} → Option Bool) : ℝ≥0∞ :=
      ENNReal.ofReal (∏ i, rpCoordWeight p (ρR i))
    let ρFals : S → Option Bool := fun i => some (!(val i))
    let EF : ℝ≥0∞ := ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρFals ρR)))
    let isWide (ρS : S → Option Bool) : Prop :=
      (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)
    have hterm (ρS : S → Option Bool) :
        wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS ρR))) +
            (if ρS = ρFals then wS ρS * EF else 0) ≤
          wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR))) +
            (if isWide ρS then wS ρS * EF else 0) := by
      have hinner :
          ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS ρR))) ≤
          ∑ ρR, wR ρR * (if ρS = ρFals then 0
            else if isWide ρS then
              cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR))) +
                cnfMass b (cnfInd (H'.restrictBy (comb ρFals ρR)))
            else cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR)))) :=
        sum_le_sum fun ρR _ => mul_le_mul_right
          (cnfMass_cons_restrictBy_le hb C H' S val hval_mem hval_uniq ρS ρR) (wR ρR)
      by_cases hfals : ρS = ρFals
      · subst hfals
        have hnw : ¬ isWide ρFals := fun h => by
          have hempty : (univ.filter fun i : S => ρFals i = none) = ∅ := by
            ext i
            simp [ρFals]
          have hgt := h.2
          rw [hempty, card_empty] at hgt
          omega
        simp only [↓reduceIte, hnw, mul_zero, sum_const_zero, add_zero] at hinner ⊢
        rw [nonpos_iff_eq_zero.1 hinner, mul_zero, zero_add]
      · by_cases hwide : isWide ρS
        · simp only [hfals, hwide, ↓reduceIte, add_zero] at hinner ⊢
          simp_rw [mul_add, sum_add_distrib] at hinner
          exact (mul_le_mul_right hinner (wS ρS)).trans_eq (mul_add _ _ _)
        · simp only [hfals, hwide, ↓reduceIte, add_zero] at hinner ⊢
          exact mul_le_mul_right hinner (wS ρS)
    have hsum_step :
        (∑ ρS, wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS ρR)))) +
            wS ρFals * EF ≤
          (∑ ρS, wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR)))) +
            (∑ ρS ∈ univ.filter isWide, wS ρS) * EF := by
      have h := sum_le_sum (s := univ) fun ρS _ => hterm ρS
      simpa only [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← sum_filter,
        ← Finset.sum_mul] using h
    have hwide_le : ∑ ρS ∈ univ.filter isWide, wS ρS ≤ wS ρFals := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => rpCoordWeight_nonneg hp0 hp1.le _]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∏ i : S, rpCoordWeight p (ρFals i) = ((1 - p) / 2) ^ #S by
          simp only [ρFals, rpCoordWeight, prod_const, card_univ, Fintype.card_coe],
        sum_rpCoordWeight_wide_eq p S val]
      exact sum_wide_weight_le_fals_weight hS_le hp0 hp1 hϑ
    have hEF_ne_top : EF ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cnfMass_ne_top hb _)
    have hcancel_ne_top : (∑ ρS ∈ univ.filter isWide, wS ρS) * EF ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) hEF_ne_top
    have hcomb_le := (add_le_add le_rfl (mul_le_mul_left hwide_le EF)).trans hsum_step
    exact (ENNReal.add_le_add_iff_right hcancel_ne_top).1 hcomb_le

/-- **Expected CNF Mass under Random Restrictions** ([Chukhin et al.][Chukhin2026],
[Li and Zhong][LiZhong2026]): for any width-`k` CNF `H` on `Fin m`, any `b ≥ 1`, and
any `p ∈ [0, 1)` with `∑_{j ∈ Ioc b k} C(k, j) (2p / (1 - p)) ^ j ≤ 1`,
`𝔼_{ρ ~ R_p}[Mass_b(H|_ρ)] ≤ 1`. -/
theorem expect_cnfMass_restrict_le_one {m b k : ℕ} (hb : 1 ≤ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hϑ : ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1)
    (H : CNF (Fin m)) (hH : ∀ c ∈ H, c.length ≤ k) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1 := by
  induction H with
  | nil =>
    have h1 : ∀ ρ : PartialAssignment (Fin m),
        cnfMass b (cnfInd (CNF.restrictBy [] ρ)) ≤ 1 := fun _ =>
      cnfMass_widthCNF_le_one fun _ hc => by simp [CNF.mem_restrictBy] at hc
    calc ∑ ρ : PartialAssignment (Fin m),
          ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (CNF.restrictBy [] ρ))
        ≤ ∑ ρ : PartialAssignment (Fin m), ENNReal.ofReal (rpWeight p ρ) * 1 :=
          sum_le_sum fun ρ _ => mul_le_mul_right (h1 ρ) _
      _ = ∑ ρ : PartialAssignment (Fin m), ENNReal.ofReal (rpWeight p ρ) := by simp_rw [mul_one]
      _ = ENNReal.ofReal (∑ ρ : PartialAssignment (Fin m), rpWeight p ρ) :=
          (ENNReal.ofReal_sum_of_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1.le ρ).symm
      _ = 1 := by rw [sum_rpWeight p, ENNReal.ofReal_one]
  | cons C H' ih =>
    have hC : C.length ≤ k := hH C List.mem_cons_self
    have hH' : ∀ c ∈ H', c.length ≤ k := fun c hc => hH c (List.mem_cons_of_mem _ hc)
    exact (expect_cnfMass_cons_le hb hp0 hp1 hϑ C hC H').trans (ih hH')

/-- Checking Chukhin's parameter condition `ϑ ≤ 1` for `p ≤ b / (64 * k)`. -/
private theorem chukhin_vartheta_le_one {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ (b : ℝ) / (64 * (k : ℝ))) :
    p < 1 ∧ ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (hb.trans hbk)
  have hbkR : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hp_half : p ≤ 1 / 2 := by
    calc p ≤ (b : ℝ) / (64 * (k : ℝ)) := hp
      _ ≤ (k : ℝ) / (64 * (k : ℝ)) := div_le_div_of_nonneg_right hbkR (by positivity)
      _ = 1 / 64 := by field_simp [hk_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hp1 : p < 1 := by linarith
  refine ⟨hp1, ?_⟩
  have hratio : 2 * p / (1 - p) ≤ (b : ℝ) / (16 * (k : ℝ)) := by
    have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    calc 2 * p / (1 - p)
        ≤ 2 * p / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1p
      _ = 4 * p := by ring
      _ ≤ 4 * ((b : ℝ) / (64 * (k : ℝ))) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = (b : ℝ) / (16 * (k : ℝ)) := by ring
  have hterm (j : ℕ) (hj : j ∈ Ioc b k) :
      (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ (1 / 4 : ℝ) ^ j := by
    have hjb : b < j := (mem_Ioc.1 hj).1
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
    have hbj : (b : ℝ) / (j : ℝ) ≤ 1 := (div_le_one hjpos).2 (by exact_mod_cast hjb.le)
    calc (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j
        ≤ (3 * (k : ℝ) / (j : ℝ)) ^ j * ((b : ℝ) / (16 * (k : ℝ))) ^ j :=
          mul_le_mul (Nat.choose_le_three_mul_div_pow k j)
            (pow_le_pow_left₀ (by positivity) hratio j) (by positivity) (by positivity)
      _ = (3 / 16 * ((b : ℝ) / (j : ℝ))) ^ j := by
          rw [← mul_pow]
          congr 1
          field_simp [hk_pos.ne', hjpos.ne']
      _ ≤ (3 / 16 * 1) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ ≤ (1 / 4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  calc ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j
      ≤ ∑ j ∈ Ioc b k, (1 / 4 : ℝ) ^ j := sum_le_sum hterm
    _ ≤ ∑ j ∈ Icc 1 k, (1 / 4 : ℝ) ^ j :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Icc.2 ⟨by have := (mem_Ioc.1 hj).1; omega,
          (mem_Ioc.1 hj).2⟩) fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ range (k + 1), (1 / 4 : ℝ) ^ j - 1 := by
        have hsub : Icc 1 k = (range (k + 1)).erase 0 := by
          ext j
          simp only [mem_Icc, mem_erase, mem_range]
          omega
        rw [hsub, sum_erase_eq_sub (mem_range.2 (Nat.succ_pos k)), pow_zero]
    _ ≤ 1 := by
        have hgeom : ∑ j ∈ range (k + 1), (1 / 4 : ℝ) ^ j =
            (1 - (1 / 4 : ℝ) ^ (k + 1)) / (1 - 1 / 4) := by
          have h := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) (k + 1)
          rw [h]
          ring
        rw [hgeom]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
        have hrew : (1 - (1 / 4 : ℝ) ^ (k + 1)) / (1 - 1 / 4) =
            (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by ring
        rw [hrew]
        linarith

/-- Specialization of `expect_cnfMass_restrict_le_one` to `p ≤ b / (64 * k)`. -/
theorem expect_cnfMass_restrict_le_one_of_le {m b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ (b : ℝ) / (64 * (k : ℝ)))
    (H : CNF (Fin m)) (hH : ∀ c ∈ H, c.length ≤ k) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1 := by
  obtain ⟨hp1, hϑ⟩ := chukhin_vartheta_le_one hb hbk hp0 hp
  exact expect_cnfMass_restrict_le_one hb hp0 hp1 hϑ H hH

/-! ### Converting shallow-argument wires into width-`s` CNFs (up to polarity) -/

/-- Under a restriction `ρ` making every gate of AND/OR-depth `≤ j` `s`-shallow, every wire of
AND/OR-depth `≤ j + 1` computes a width-`s` CNF up to a Boolean polarity `pol`. -/
theorem exists_cnf_of_wire_depth_le {m g s j : ℕ} {p : Program Unbounded.signature m g}
    {ρ : PartialAssignment (Fin m)} (hs : 2 ≤ s)
    (hshallow : ∀ k : Fin g, p.depthsWith Unbounded.andOrCost k ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x k)
    (w : Wire m g) (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1) :
    ∃ (H : CNF (Fin m)) (pol : Bool), (∀ c ∈ H, c.length ≤ s) ∧
      ∀ y : BitString m,
        p.trace Unbounded.interpretation (ρ.fill y) w = (H.eval y != pol) := by
  refine p.wire_induction
    (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1 →
      ∃ (H : CNF (Fin m)) (pol : Bool), (∀ c ∈ H, c.length ≤ s) ∧
        ∀ y : BitString m,
          p.trace Unbounded.interpretation (ρ.fill y) w = (H.eval y != pol))
    (fun i _ => ?_) (fun k ih hk => ?_) w hw
  · -- Input wire `i`: unit CNF `[[(i, true)]]` under `ρ`.
    refine ⟨CNF.restrictBy [[(i, true)]] ρ, false,
      CNF.length_le_of_mem_restrictBy fun c' hc' => by
        rw [List.mem_singleton] at hc'; subst hc'; simp only [List.length_singleton]; omega,
      fun y => ?_⟩
    rw [CNF.eval_restrictBy_fill, Bool.bne_false]
    simp [CNF.eval, Clause.eval, Literal.eval]
  · by_cases hop : (p.lines k).op = .not
    · have harg_le :
          p.wireDepthsWith Unbounded.andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) ≤ j + 1 :=
        (Nat.le_add_right _ _).trans
          ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk)
      obtain ⟨H, pol, hH, heval⟩ := ih ⟨0, by simp [hop]⟩ harg_le
      refine ⟨H, !pol, hH, fun y => ?_⟩
      rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop, heval y]
      cases H.eval y <;> cases pol <;> rfl
    · have hargs : ∀ a, Shallow s ρ fun x =>
          p.trace Unbounded.interpretation x ((p.lines k).wires a) := fun a => by
        have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
        rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
        cases hwa : (p.lines k).wires a with
        | input i => exact shallow_proj hs ρ i
        | gate k' =>
          rw [hwa, Program.wireDepthsWith_gateWire] at hlt
          exact hshallow k' (by change p.depthsWith Unbounded.andOrCost k ≤ j + 1 at hk; omega)
      obtain ⟨D, b', hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop hargs
      refine ⟨D.negate, !b', fun c hc => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
          rw [Term.length_negate]
          exact (hD t ht).1.le, fun y => ?_⟩
      have h1 := heval y
      have hline : p.eval Unbounded.interpretation (ρ.fill y) k =
          Unbounded.interpretation (p.lines k).op fun j =>
            p.trace Unbounded.interpretation (ρ.fill y) ((p.lines k).wires j) :=
        (p.lines_eval Unbounded.interpretation (ρ.fill y) k).symm
      rw [← hline] at h1
      rw [p.trace_gate, DNF.eval_negate]
      cases hval : p.eval Unbounded.interpretation (ρ.fill y) k <;>
        cases hDe : D.eval y <;> cases b' <;> simp_all

end Cslib.Circuits.Boolean.AC0ShortPointList
