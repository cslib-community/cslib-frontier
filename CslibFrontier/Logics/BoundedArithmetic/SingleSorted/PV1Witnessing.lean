/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.PV1
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Conditional
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Protocol
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# KPT / Herbrand Witnessing, `Σ^b_0(PV)` Induction, and Parikh Boundary Witnesses for `PV₁`

Building on `CslibFrontier.Logics.BoundedArithmetic.SingleSorted.PV1` and reusing
`CslibFrontier.Logics.FirstOrder.KPTWitnessing.*` read-only, this module:

1. Constructs `pv1RelHasBooleanCondBasis` (`HasBooleanCondBasis`) and `pv1RelHasCaseSplit`
   (`HasCaseSplit`) for `PV₁(O)`, yielding **independent single-sorted `PV₁(O)` quantifier-free
   semantic equivalences** for single-term Herbrand witnessing
   (`pv1Rel_herbrand_multivar_single_term_iff`, `pv1Rel_herbrand_single_term_iff`) and interactive
   Student-Teacher KPT witnessing (`pv1Rel_kpt_witnessing_iff`, `pv1Rel_kpt_studentTeacher_iff`)
   over `Type 0` models. These cite [CookNguyen2010] (Sept. 3, 2008 draft) strictly as two-sorted
   analogues and leave those two-sorted endpoints open: §8B Theorem 8.20 (printed p. 201 / PDF
   p. 210, for any universal polynomial-bounded two-sorted theory `T` extending `V^0` with
   bit-comprehension functions `F_{φ(z), t}`), §8B Corollary 8.21 (printed pp. 201-202 / PDF
   pp. 210-211, the `VPV` specialization), and §8F Theorem 8.80 (printed pp. 226-227 / PDF
   pp. 235-236).
2. Derives quantifier-free `open-PIND` (`pv1Rel_open_pind`), ordinary `open-IND` via binary search
   (`pv1Rel_open_ind`), sharply bounded quantifier elimination (`pv1Rel_sigma0B_charTerm`), and
   `Σ^b_0(PV)-PIND` / `Σ^b_0(PV)-IND` (`pv1Rel_sigma0B_pind`, `pv1Rel_sigma0B_ind`,
   `pv1Rel_models_pvPindAxiom`, `pv1Rel_models_pvIndAxiom`), relying on the `basicTheory` axioms
   included directly in `pv1RelTheory O`.
3. Proves the failing Parikh boundary witness `not_exists_ls2Term_bound_pow2` alongside private
   witnessing and standard-model non-vacuity examples.

Note that `PVFuncRel O` and `pv1RelTheory O` adjoin unbounded function oracles `O : ℕ → Type` with
no `{0, 1}`-range or polynomial output-length bounding axioms, so the polynomial-time /
polynomial-growth correspondence with Jeřábek's `PV₁(α)` (Jeřábek 2007, §1, p. 4) holds for empty
`O` (`pv1Theory`) or polynomially length-bounded oracle interpretations.

## Main definitions

* `pv1RelHasBooleanCondBasis`, `pv1RelHasCaseSplit`: boolean conditional basis and quantifier-free
  case-splitting for `PV₁(O)`.
* `termToPVFunc`: compiler from `L_{PV}(O)` terms to `PVFuncRel O` function symbols.
* `pvSBAll`, `pvSBEx`, `IsPVSharplyBounded`, `pvPindAxiom`, `pvIndAxiom`: `Σ^b_0(PV)` formulas
  and induction axioms.

## Main results

* `pv1Rel_herbrand_multivar_single_term_iff`, `pv1Rel_herbrand_single_term_iff`,
  `pv1Rel_kpt_witnessing_iff`, `pv1Rel_kpt_studentTeacher_iff`: independent single-sorted `PV₁(O)`
  quantifier-free semantic equivalences for Herbrand and KPT / Student-Teacher witnessing.
* `pv1Rel_open_pind`, `pv1Rel_open_ind`, `pv1Rel_sigma0B_charTerm`, `pv1Rel_sigma0B_pind`,
  `pv1Rel_sigma0B_ind`, `pv1Rel_models_pvPindAxiom`, `pv1Rel_models_pvIndAxiom`.
* `not_exists_ls2Term_bound_pow2`.

## References

* [S. A. Cook, *Feasibly Constructive Proofs and the Propositional Calculus*][Cook1975];
  S. R. Buss, *Bounded Arithmetic* (1986), §6.1 (sharply bounded quantifier `PV`-function
  definition on printed p. 106 / PDF p. 112; Proposition 1 and §6.2 begin on printed p. 107 / PDF
  p. 113);
  [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*][Krajicek1995];
  E. Jeřábek, *Approximate Counting in Bounded Arithmetic* (2007), §1 (pp. 3-4: `Σ^b_0(PV)`
  induction on p. 3 and relativization `PV₁(α)` on p. 4; note `pv1RelTheory O` leaves function
  oracles `O` unbounded);
  [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (Sept. 3,
  2008 draft), §8B (Definitions 8.17-8.18, Lemma 8.19, Theorem 8.20 for any universal
  polynomial-bounded two-sorted theory `T` extending `V^0` with bit-comprehension functions
  `F_{φ(z), t}`, Corollary 8.21 specializing Theorem 8.20 to `VPV`, and Lemma 8.23 proving
  `Σ^B_0(L_{FP})-COMP/IND/MIN/MAX` rather than `PIND`; printed pp. 200-202 / PDF pp. 209-211) and
  §8F (Theorem 8.80, printed pp. 226-227 / PDF pp. 235-236; Theorems 8.20, Corollary 8.21, and
  Theorem 8.80 are cited strictly as two-sorted forward string-witnessing analogues and remain
  open).
* Direct repository dependencies and references:
  * Davide Paglieri, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Basic.lean`,
    `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Theorem.lean`,
    `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Protocol.lean`, and
    `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Conditional.lean`, commit
    `f197661dc778dafa5ab2855a0bc4eadedcb23d06` (reused read-only for `HasBooleanCondBasis`,
    `HasCaseSplit`, Herbrand single-term witnessing, and KPT Student-Teacher witnessing).
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
    `cc40325c6eb885d36fc476337a7fc609326ccc66` (reference for bounded-arithmetic conventions).
-/

namespace Cslib.Logic.BoundedArithmetic.SingleSorted

open FirstOrder Language Cslib.Logic.FO

public section

/-! ### 1. `HasBooleanCondBasis`, `HasCaseSplit`, Herbrand & KPT Witnessing -/

/-- Boolean conditional basis for `PV₁(O)` (instantiating `Cslib.Logic.FO.HasBooleanCondBasis`). -/
@[expose] noncomputable def pv1RelHasBooleanCondBasis (O : ℕ → Type) :
    HasBooleanCondBasis (pvRelLang O) (pv1RelTheory O) where
  zeroTerm := pvZero
  oneTerm := pvOne
  one_ne_zero M := by
    simp only [realize_pvOne, realize_pvZero]
    exact pv1_one_ne_zero (O := O) (M := M)
  condOp := pvCond
  realize_condOp_zero c a b M v hc := by
    simp only [realize_pvCond, realize_pvZero] at hc ⊢
    exact pv1_cond_zero (O := O) (M := M) hc
  realize_condOp_ne_zero c a b M v hc := by
    simp only [realize_pvCond, realize_pvZero] at hc ⊢
    exact pv1_cond_ne_zero (O := O) (M := M) hc
  eqChar := pvEq
  realize_eqChar_ne_zero t₁ t₂ M v := by
    simp only [realize_pvEq, realize_pvZero]
    exact pv1_eq_ne_zero_iff (O := O) (M := M) _ _
  relChar
    | PVRel.le, ts => pvCond (pvLess (ts 1) (ts 0)) pvZero pvOne
  realize_relChar_ne_zero
    | PVRel.le, ts, M, v => by
      simp only [realize_pvCond, realize_pvLess, realize_pvZero, realize_pvOne]
      have hts : (fun i : Fin 2 => (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] :=
        funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hts]
      change _ ↔ pvLeRel (O := O) (M := M) ((ts 0).realize v) ((ts 1).realize v)
      rw [pv1_le_iff_less_eq_zero]
      by_cases hl : pvLessVal (O := O) (M := M) ((ts 1).realize v) ((ts 0).realize v) = pvZ (O := O)
      · rw [pv1_cond_zero hl]
        exact ⟨fun _ => hl, fun _ => pv1_one_ne_zero (O := O) (M := M)⟩
      · rw [pv1_cond_ne_zero hl]
        exact ⟨fun h => absurd rfl h, fun h => absurd h hl⟩

/-- Quantifier-free case-splitting for `PV₁(O)`. -/
@[expose] noncomputable def pv1RelHasCaseSplit (O : ℕ → Type) :
    HasCaseSplit (pvRelLang O) (pv1RelTheory O) :=
  (pv1RelHasBooleanCondBasis O).toHasCaseSplit

/-- **Multi-variable single-term Herbrand witnessing for `PV₁(O)`**: independent single-sorted
`PV₁(O)` quantifier-free semantic equivalence over `Type 0` models (unbounded function oracles `O`;
contrasted with the two-sorted analogues in [CookNguyen2010] (Sept. 3, 2008 draft), §8B Theorem 8.20
for any universal polynomial-bounded two-sorted theory `T` extending `V^0` with bit-comprehension
functions `F_{φ(z), t}`, printed p. 201 / PDF p. 210, and Corollary 8.21 specializing to `VPV`,
printed pp. 201-202 / PDF pp. 210-211; both two-sorted endpoints remain open). -/
theorem pv1Rel_herbrand_multivar_single_term_iff (O : ℕ → Type) {α β : Type} [Finite α] [Finite β]
    (φ : (pvRelLang O).Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O) (closeAll α (Formula.iExs β φ)) ↔
      ∃ t : β → (pvRelLang O).Term α,
        Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O)
          (closeAll α (φ.subst (Sum.elim Term.var t))) :=
  herbrand_multivar_single_term_iff (pvRelLang O) ⟨pvZero⟩ (pv1RelTheory O)
    (pv1RelHasCaseSplit O) φ hφ

/-- **Single-term Herbrand witnessing for `PV₁(O)`**: independent single-sorted `PV₁(O)`
quantifier-free semantic equivalence over `Type 0` models (unbounded function oracles `O`;
contrasted with the two-sorted analogues in [CookNguyen2010] (Sept. 3, 2008 draft), §8B Theorem 8.20
for any universal polynomial-bounded two-sorted theory `T` extending `V^0` with bit-comprehension
functions `F_{φ(z), t}`, printed p. 201 / PDF p. 210, and Corollary 8.21 specializing to `VPV`,
printed pp. 201-202 / PDF pp. 210-211; both two-sorted endpoints remain open). -/
theorem pv1Rel_herbrand_single_term_iff (O : ℕ → Type)
    (φ : (pvRelLang O).Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O)
        (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ t : (pvRelLang O).Term Unit,
        Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O)
          (closeAll Unit (φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) :=
  herbrand_single_term_iff (pvRelLang O) (pv1RelTheory O) (pv1RelHasCaseSplit O) φ hφ

/-- **KPT witnessing for `PV₁(O)`**: independent single-sorted `PV₁(O)` quantifier-free semantic
equivalence over `Type 0` models (unbounded function oracles `O`; contrasted with the two-sorted
forward string-witnessing analogue Theorem 8.80 of [CookNguyen2010] (Sept. 3, 2008 draft), §8F,
printed pp. 226-227 / PDF pp. 235-236, which remains open). -/
theorem pv1Rel_kpt_witnessing_iff (O : ℕ → Type)
    (φ : (pvRelLang O).Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O)
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, (pvRelLang O).Term (Unit ⊕ Fin i.val)),
        Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O) (kptDisjunction φ ts) :=
  kpt_witnessing_iff (pvRelLang O) (pv1RelTheory O) φ hφ

/-- **KPT Student-Teacher protocol witnessing for `PV₁(O)`**: independent single-sorted `PV₁(O)`
quantifier-free semantic equivalence over `Type 0` models (unbounded function oracles `O`;
contrasted with the two-sorted forward Student-Teacher analogue of [CookNguyen2010] (Sept. 3, 2008
draft), §8F Theorem 8.80, printed p. 227 / PDF p. 236, which remains open; see also
[Krajicek1995]). -/
theorem pv1Rel_kpt_studentTeacher_iff (O : ℕ → Type)
    (φ : (pvRelLang O).Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (pv1RelTheory O)
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (S : StudentTeacherStrategy (pvRelLang O) k),
        S.WinsOverTheory (pv1RelTheory O) φ :=
  kpt_student_teacher_witnessing_iff (pvRelLang O) (pv1RelTheory O) φ hφ

/-! ### 2. `open-PIND`, Binary-Search `open-IND`, and `Σ^b_0(PV)` Induction -/

/-- Compile an `L_{PV}(O)` term over `Fin n` into a single `PVFuncRel O n` function symbol. -/
@[expose] def termToPVFunc {O : ℕ → Type} {n : ℕ} : (pvRelLang O).Term (Fin n) → PVFuncRel O n
  | .var i => .proj i
  | .func f ts => .comp f (fun j => termToPVFunc (ts j))

/-- Soundness of `termToPVFunc` in every model of `PV₁(O)`. -/
theorem realize_termToPVFunc {O : ℕ → Type} {n : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    [M ⊨ pv1RelTheory O] (t : (pvRelLang O).Term (Fin n)) (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (termToPVFunc t) v = t.realize v := by
  induction t with
  | var i => exact pv1_proj i v
  | func f ts ih =>
    simp only [termToPVFunc, Term.realize_func]
    rw [pv1_comp (O := O)]
    exact congrArg (Structure.funMap (L := pvRelLang O) f) (funext ih)

private lemma pv1_qf_charFunc {O : ℕ → Type} {k : ℕ}
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : φ.IsQF) :
    ∃ f : PVFuncRel O (k + 1), ∀ (M : (pv1RelTheory O).ModelType.{0, 0, 0})
      (p : Fin k → M) (x : M),
      Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O) ↔
        φ.Realize (Sum.elim (fun _ => x) p) := by
  let B := pv1RelHasBooleanCondBasis O
  refine ⟨termToPVFunc ((B.charTerm φ hφ).relabel (Sum.elim (fun _ => 0) Fin.succ)),
    fun M p x => ?_⟩
  rw [realize_termToPVFunc, Term.realize_relabel]
  have hcomp : finCons x p ∘ Sum.elim (fun _ : Unit => (0 : Fin (k + 1))) Fin.succ =
      Sum.elim (fun _ => x) p := funext fun | .inl () => rfl | .inr _ => rfl
  rw [hcomp]
  simpa [B, pv1RelHasBooleanCondBasis] using B.realize_charTerm φ hφ M (Sum.elim (fun _ => x) p)

/-- Quantifier-free polynomial induction (`open-PIND`) in every `Type 0` model of `PV₁(O)`. -/
theorem pv1Rel_open_pind {O : ℕ → Type} {k : ℕ} (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : φ.IsQF) (p : Fin k → M)
    (h0 : φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p))
    (hstep : ∀ x : M, φ.Realize (Sum.elim (fun _ => pvHalfVal (O := O) x) p) →
      φ.Realize (Sum.elim (fun _ => x) p))
    (y : M) : φ.Realize (Sum.elim (fun _ => y) p) := by
  obtain ⟨f, hf⟩ := pv1_qf_charFunc φ hφ
  exact (hf M p y).mp (pv1_openPind_func f p ((hf M p _).mpr h0)
    (fun x hx => (hf M p x).mpr (hstep x ((hf M p _).mp hx))) y)

@[local simp, fo_realize] private lemma realize_pvFunc1 {O : ℕ → Type} {α M : Type*}
    [(pvRelLang O).Structure M] (f : PVFuncRel O 1) (t : (pvRelLang O).Term α) (v : α → M) :
    (Term.func (L := pvRelLang O) f ![t]).realize v =
      Structure.funMap (L := pvRelLang O) f ![t.realize v] :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)

@[local simp, fo_realize] private lemma realize_pvFunc2 {O : ℕ → Type} {α M : Type*}
    [(pvRelLang O).Structure M] (f : PVFuncRel O 2) (t₁ t₂ : (pvRelLang O).Term α) (v : α → M) :
    (Term.func (L := pvRelLang O) f ![t₁, t₂]).realize v =
      Structure.funMap (L := pvRelLang O) f ![t₁.realize v, t₂.realize v] :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

@[local simp, fo_realize] private lemma realize_pvFuncCons {O : ℕ → Type} {α M : Type*}
    [(pvRelLang O).Structure M] {n : ℕ} (f : PVFuncRel O (n + 1)) (t : (pvRelLang O).Term α)
    (ts : Fin n → (pvRelLang O).Term α) (v : α → M) :
    (Term.func (L := pvRelLang O) f (finCons t ts)).realize v =
      Structure.funMap (L := pvRelLang O) f (finCons (t.realize v) (fun j => (ts j).realize v)) :=
  (Term.realize_func (v := v) (f := f) (ts := finCons t ts)).trans
    (congrArg _ (realize_finCons t ts v))

private lemma pv1_shiftR_zero {O : ℕ → Type} {M : Type*} [(pvRelLang O).Structure M]
    [M ⊨ pv1RelTheory O] (a : M) :
    Structure.funMap (L := pvRelLang O) pvShiftRF ![pvZ (O := O), a] = a := by
  rw [(funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl :
    ![pvZ (O := O), a] = finCons (pvZ (O := O)) ![a]), pvShiftRF, pv1_limRec_zero, pv1_proj]
  rfl

/-- Binary-search step function `cond(less(a, mid), x, cond(f(mid, p), mid, x))`. -/
private def bsearchStepF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1)) :
    PVFuncRel O (k + 3) :=
  let tailP : Fin k → PVFuncRel O (k + 3) := fun i => .proj i.succ.succ.succ
  let z' : PVFuncRel O (k + 3) := pvComp1 .half (pvComp2 pvShiftRF (.proj 0) (.proj 2))
  let mid : PVFuncRel O (k + 3) :=
    pvComp2 pvAddF (.proj 1) (pvComp2 .smash (pvConst1 (k + 3)) z')
  pvComp3 .cond (pvComp2 .less (.proj 2) mid) (.proj 1)
    (pvComp3 .cond (PVFuncRel.comp f (finCons mid tailP)) mid (.proj 1))

/-- Binary-search `PV` function for deriving `open-IND` from `open-PIND` + `BASIC`. -/
private def bsearchF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1)) : PVFuncRel O (k + 2) :=
  .limRec (pvConst0 (k + 1)) (bsearchStepF f) (bsearchStepF f) (.proj 1)

/-- Quantifier-free formula asserting the binary-search invariant for `bsearchF f`. -/
private def bsearchInvFormula {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1)) :
    (pvRelLang O).Formula (Unit ⊕ Fin (k + 1)) :=
  let vP : Fin k → (pvRelLang O).Term (Unit ⊕ Fin (k + 1)) := fun i => Term.var (Sum.inr i.succ)
  let xT := Term.func (bsearchF f)
    (finCons (Term.var (Sum.inl ())) (finCons (Term.var (Sum.inr 0)) vP))
  let xPlus := Term.func pvAddF ![xT,
    pvSmash pvOne (Term.func pvShiftRF ![Term.var (Sum.inl ()), Term.var (Sum.inr 0)])]
  pvLe (Term.func pvLenF ![Term.var (Sum.inl ())]) (Term.func pvLenF ![Term.var (Sum.inr 0)]) ⟹
    (pvLe xT (Term.var (Sum.inr 0)) ⊓ ∼((Term.func f (finCons xT vP)).equal pvZero) ⊓
      (pvLe xPlus (Term.var (Sum.inr 0)) ⟹ (Term.func f (finCons xPlus vP)).equal pvZero))

private lemma pv1_shiftR_step {O : ℕ → Type} {M : Type*} [(pvRelLang O).Structure M]
    [M ⊨ pv1RelTheory O] {a w : M} (hw : w ≠ pvZ (O := O))
    (hle : pvLeRel (O := O)
      (Structure.funMap (L := pvRelLang O) pvShiftRF ![pvHalfVal (O := O) w, a]) a) :
    Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a] =
      pvHalfVal (O := O)
        (Structure.funMap (L := pvRelLang O) pvShiftRF ![pvHalfVal (O := O) w, a]) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  have hcons : finCons w ![a] = ![w, a] := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hconsH : finCons (pvHalfVal (O := O) w) ![a] = ![pvHalfVal (O := O) w, a] :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [← hcons, pvShiftRF, pv1_limRec_eq_step _ _ _ hw ![a] ]
  · simp [pvHalfVal]
  · simp only [pv1_comp1, pv1_proj, hconsH, finCons_zero, finCons_one]
    exact basic_le_trans (R := fun _ => PEmpty) (basic_half_le _)
      (show leRel (R := fun _ => PEmpty) (M := M) _ a from hle)

private lemma pv1_shiftR_inv {O : ℕ → Type} (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (a w : M) :
    let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
    leRel (R := fun _ => PEmpty) (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a]) a ∧
      (leRel (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) w)
        (lenVal (R := fun _ => PEmpty) a) →
        addVal (R := fun _ => PEmpty)
          (lenVal (R := fun _ => PEmpty) (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a]))
          (lenVal (R := fun _ => PEmpty) w) = lenVal (R := fun _ => PEmpty) a) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  let vW : (pvRelLang O).Term (Unit ⊕ Fin 1) := Term.var (Sum.inl ())
  let vA : (pvRelLang O).Term (Unit ⊕ Fin 1) := Term.var (Sum.inr 0)
  let sh : (pvRelLang O).Term (Unit ⊕ Fin 1) := Term.func pvShiftRF ![vW, vA]
  let φ : (pvRelLang O).Formula (Unit ⊕ Fin 1) :=
    pvLe sh vA ⊓ (pvLe (Term.func pvLenF ![vW]) (Term.func pvLenF ![vA]) ⟹
      (Term.func pvAddF ![Term.func pvLenF ![sh], Term.func pvLenF ![vW] ]).equal
        (Term.func pvLenF ![vA]))
  have hqf : φ.IsQF := ((BoundedFormula.IsAtomic.rel _ _).isQF).inf
    (((BoundedFormula.IsAtomic.rel _ _).isQF).imp ((BoundedFormula.IsAtomic.equal _ _).isQF))
  have hreal (u : M) : φ.Realize (Sum.elim (fun _ => u) ![a]) ↔
      leRel (R := fun _ => PEmpty) (Structure.funMap (L := pvRelLang O) pvShiftRF ![u, a]) a ∧
      (leRel (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) u)
        (lenVal (R := fun _ => PEmpty) a) →
        addVal (R := fun _ => PEmpty)
          (lenVal (R := fun _ => PEmpty) (Structure.funMap (L := pvRelLang O) pvShiftRF ![u, a]))
          (lenVal (R := fun _ => PEmpty) u) = lenVal (R := fun _ => PEmpty) a) := by
    fo_simp [φ, sh, vW, vA, pvLeRel]
    rfl
  refine (hreal w).mp (pv1Rel_open_pind M φ hqf ![a] ((hreal _).mpr ?_)
    (fun u hu => (hreal _).mpr ?_) w)
  · rw [pv1_shiftR_zero]
    exact ⟨basic_le_refl a, fun _ => by
      change addVal (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) a)
        (lenVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))) = _
      rw [basic_len_zero, basic_add_zero]⟩
  · obtain ⟨hle, hlen⟩ := (hreal _).mp hu
    by_cases huz : u = pvZ (O := O)
    · subst huz
      rw [pv1_half_zero] at hle hlen
      exact ⟨hle, hlen⟩
    · rw [pv1_shiftR_step huz (show pvLeRel (O := O) _ _ from hle)]
      refine ⟨basic_le_trans (basic_half_le _) hle, fun hlu => ?_⟩
      have hlenu : lenVal (R := fun _ => PEmpty) u =
          sVal (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) (pvHalfVal (O := O) u)) :=
        basic_len_eq_succ_len_half (R := fun _ => PEmpty) huz
      rw [hlenu] at hlu ⊢
      exact (basic_half_len_step (R := fun _ => PEmpty) hlu
        (hlen (basic_le_trans (basic_le_succ_of_le (basic_le_refl _)) hlu))).1

private lemma pv1_bsearch_step {O : ℕ → Type} {k : ℕ} (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (f : PVFuncRel O (k + 1)) (a : M) (p : Fin k → M) {w : M} (hw : w ≠ pvZ (O := O))
    (hxle : pvLeRel (O := O)
      (Structure.funMap (L := pvRelLang O) (bsearchF f)
        (finCons (pvHalfVal (O := O) w) (finCons a p))) a) :
    let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
    let x := Structure.funMap (L := pvRelLang O) (bsearchF f)
      (finCons (pvHalfVal (O := O) w) (finCons a p))
    let oneM : M := sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))
    let mid := addVal (R := fun _ => PEmpty) x (smashVal (R := fun _ => PEmpty) oneM
      (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a]))
    Structure.funMap (L := pvRelLang O) (bsearchF f) (finCons w (finCons a p)) =
      pvCondVal (O := O) (pvLessVal (O := O) a mid) x
        (pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f (finCons mid p)) mid x) := by
  intro _ x oneM mid
  have hsh : Structure.funMap (L := pvRelLang O) PVFuncRel.half
      ![Structure.funMap (L := pvRelLang O) pvShiftRF ![pvHalfVal (O := O) w, a] ] = _ :=
    (pv1_shiftR_step hw (pv1_shiftR_inv M a (pvHalfVal (O := O) w)).1).symm
  let env : Fin (k + 3) → M := finCons (pvHalfVal (O := O) w) (finCons x (finCons a p))
  have hstepEval : Structure.funMap (L := pvRelLang O) (bsearchStepF f) env =
      pvCondVal (O := O) (pvLessVal (O := O) a mid) x
        (pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f (finCons mid p)) mid x) := by
    simp only [bsearchStepF, pv1_comp1, pv1_comp2, pv1_comp3, pv1_const1, pv1_proj, pv1_comp, env,
      finCons_zero, finCons_one, finCons_two, hsh, ← pv1_succ_zero (O := O) (M := M)]
    exact congrArg (fun g => pvCondVal (O := O) (pvLessVal (O := O) a mid) x
      (pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f g) mid x))
      (funext fun j => Fin.cases (by
        simp only [pv1_comp1, pv1_comp2, pv1_const1, pv1_proj, finCons_zero, finCons_one,
          finCons_two, hsh, ← pv1_succ_zero (O := O) (M := M)]
        rfl) (fun i => pv1_proj _ env) j)
  refine (pv1_limRec_eq_step (pvConst0 (k + 1)) (bsearchStepF f) (.proj 1) hw (finCons a p)
    ?_).trans hstepEval
  change pvLeRel (O := O) (Structure.funMap (L := pvRelLang O) (bsearchStepF f) env) _
  rw [hstepEval, pv1_proj, finCons_one, finCons_zero]
  refine (em (pvLessVal (O := O) a mid = pvZ (O := O))).elim
    (fun h1 => (pv1_cond_zero h1).symm ▸ (em (Structure.funMap (L := pvRelLang O) f
      (finCons mid p) = pvZ (O := O))).elim (fun h2 => (pv1_cond_zero h2).symm ▸ hxle)
      (fun h2 => (pv1_cond_ne_zero h2).symm ▸ (pv1_le_iff_less_eq_zero mid a).mpr h1))
    (fun h1 => (pv1_cond_ne_zero h1).symm ▸ hxle)

private lemma pv1_bsearch_inv_step {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (f : PVFuncRel O (k + 1)) (a : M) (p : Fin k → M)
    {w : M} (hwz : w ≠ pvZ (O := O)) :
    let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
    let X (u : M) : M := Structure.funMap (L := pvRelLang O) (bsearchF f) (finCons u (finCons a p))
    let oneM : M := sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))
    let U (u : M) : M := addVal (R := fun _ => PEmpty) (X u)
      (smashVal (R := fun _ => PEmpty) oneM (Structure.funMap (L := pvRelLang O) pvShiftRF ![u, a]))
    leRel (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) w)
        (lenVal (R := fun _ => PEmpty) a) →
      (leRel (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) (pvHalfVal (O := O) w))
          (lenVal (R := fun _ => PEmpty) a) →
        leRel (R := fun _ => PEmpty) (X (pvHalfVal (O := O) w)) a ∧
        Structure.funMap (L := pvRelLang O) f
          (finCons (X (pvHalfVal (O := O) w)) p) ≠ pvZ (O := O) ∧
        (leRel (R := fun _ => PEmpty) (U (pvHalfVal (O := O) w)) a →
          Structure.funMap (L := pvRelLang O) f
            (finCons (U (pvHalfVal (O := O) w)) p) = pvZ (O := O))) →
      leRel (R := fun _ => PEmpty) (X w) a ∧
      Structure.funMap (L := pvRelLang O) f (finCons (X w) p) ≠ pvZ (O := O) ∧
      (leRel (R := fun _ => PEmpty) (U w) a →
        Structure.funMap (L := pvRelLang O) f (finCons (U w) p) = pvZ (O := O)) := by
  intro _ X oneM U hlw hih
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  have hlenw := basic_len_eq_succ_len_half (R := fun _ => PEmpty) (M := M) hwz
  have hlhw := basic_le_trans (basic_le_succ_of_le (basic_le_refl _)) (hlenw ▸ hlw)
  obtain ⟨hxle, hfx, hhi⟩ := hih hlhw
  let mid := addVal (R := fun _ => PEmpty) (X (pvHalfVal (O := O) w))
    (smashVal (R := fun _ => PEmpty) oneM (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a]))
  have hsm2 := (basic_half_len_step (R := fun _ => PEmpty) (hlenw ▸ hlw)
    ((pv1_shiftR_inv M a (pvHalfVal (O := O) w)).2 hlhw)).2
  rw [basic_two_mul, show halfVal (R := fun _ => PEmpty) _ = _ from
    (pv1_shiftR_step hwz (pv1_shiftR_inv M a (pvHalfVal (O := O) w)).1).symm] at hsm2
  have hXstep : X w = pvCondVal (O := O) (pvLessVal (O := O) a mid) (X (pvHalfVal (O := O) w))
      (pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f (finCons mid p)) mid
        (X (pvHalfVal (O := O) w))) := pv1_bsearch_step M f a p hwz hxle
  dsimp only [U]
  by_cases h1 : pvLessVal (O := O) a mid = pvZ (O := O)
  · rw [pv1_cond_zero h1] at hXstep
    by_cases h2 : Structure.funMap (L := pvRelLang O) f (finCons mid p) = pvZ (O := O)
    · exact (hXstep.trans (pv1_cond_zero h2)).symm ▸ ⟨hxle, hfx, fun _ => h2⟩
    · rw [pv1_cond_ne_zero h2] at hXstep
      have hEqU : addVal (R := fun _ => PEmpty) (X w)
          (smashVal (R := fun _ => PEmpty) oneM
            (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a])) = U (pvHalfVal (O := O) w) :=
        (congrArg (fun t => addVal (R := fun _ => PEmpty) t _) hXstep).trans
          ((basic_add_assoc _ _ _).symm.trans (congrArg _ hsm2.symm))
      exact ⟨hXstep ▸ (pv1_le_iff_less_eq_zero mid a).mpr h1, hXstep ▸ h2,
        fun hmid2 => hEqU ▸ hhi (hEqU ▸ hmid2)⟩
  · exact (hXstep.trans (pv1_cond_ne_zero h1)).symm ▸ ⟨hxle, hfx, fun hmid =>
      absurd ((pv1_le_iff_less_eq_zero mid a).mp hmid) h1⟩

/-- Binary-search invariant in `PV₁(O)`: for `a` and `p`, `x = bsearchF f (a, a, p)` satisfies
`x ≤ a`, `f(x, p) ≠ 0`, and if `x + 1 ≤ a` then `f(x + 1, p) = 0`. -/
private lemma pv1_bsearch_inv {O : ℕ → Type} {k : ℕ} (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (f : PVFuncRel O (k + 1)) (a : M) (p : Fin k → M)
    (h0 : Structure.funMap (L := pvRelLang O) f (finCons (pvZ (O := O)) p) ≠ pvZ (O := O)) :
    let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
    let x := Structure.funMap (L := pvRelLang O) (bsearchF f) (finCons a (finCons a p))
    leRel (R := fun _ => PEmpty) x a ∧
      Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O) ∧
      (leRel (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) x) a →
        Structure.funMap (L := pvRelLang O) f
          (finCons (sVal (R := fun _ => PEmpty) x) p) = pvZ (O := O)) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  let X (w : M) := Structure.funMap (L := pvRelLang O) (bsearchF f) (finCons w (finCons a p))
  let U (w : M) := addVal (R := fun _ => PEmpty) (X w)
    (smashVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)))
      (Structure.funMap (L := pvRelLang O) pvShiftRF ![w, a]))
  have hreal (w : M) : (bsearchInvFormula f).Realize (Sum.elim (fun _ => w) (finCons a p)) ↔
      (leRel (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) w)
        (lenVal (R := fun _ => PEmpty) a) → leRel (R := fun _ => PEmpty) (X w) a ∧
        Structure.funMap (L := pvRelLang O) f (finCons (X w) p) ≠ pvZ (O := O) ∧
        (leRel (R := fun _ => PEmpty) (U w) a →
          Structure.funMap (L := pvRelLang O) f (finCons (U w) p) = pvZ (O := O))) := by
    fo_simp [bsearchInvFormula, pvLeRel, X, U, and_assoc, realize_finCons, finCons_zero,
      show (fun i : Fin k => finCons a p i.succ) = p from funext fun _ => rfl,
      show sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty) : M) =
        pvOneVal (O := O) from pv1_succ_zero]
    rfl
  obtain ⟨hxle, hfx, hhi⟩ := (hreal a).mp (pv1Rel_open_pind M (bsearchInvFormula f)
    ((BoundedFormula.IsAtomic.rel _ _).isQF.imp
      (((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        ((BoundedFormula.IsAtomic.rel _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)))
    (finCons a p)
    ((hreal _).mpr fun _ => by
      have hX0 : X (pvZ (O := O)) = pvZ (O := O) :=
        (pv1_limRec_zero (pvConst0 (k + 1)) _ _ _ (finCons a p)).trans (pv1_const0 _)
      simp only [U, hX0, pv1_shiftR_zero]
      exact ⟨basic_zero_le a, h0, fun hle => absurd
        (Eq.subst (motive := (leRel (R := fun _ => PEmpty) · a))
          (basic_zero_add (R := fun _ => PEmpty) _) hle)
        ((basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr (basic_lt_one_smash a))⟩)
    (fun w hw => (hreal _).mpr fun hlw => by
      rcases eq_or_ne w (pvZ (O := O)) with rfl | hwz
      · exact (hreal _).mp (by rwa [pv1_half_zero] at hw) hlw
      · exact pv1_bsearch_inv_step M f a p hwz hlw ((hreal _).mp hw)) a) (basic_le_refl _)
  exact ⟨hxle, hfx, (congrArg (addVal (R := fun _ => PEmpty) (X a))
    (basic_one_smash_eq_one_of_add_len (R := fun _ => PEmpty)
      ((pv1_shiftR_inv M a a).2 (basic_le_refl _)))).trans (basic_add_one (X a)) ▸ hhi⟩

/-- Quantifier-free ordinary induction (`open-IND`) in every `Type 0` model of `PV₁(O)`,
derived from `open-PIND` and `BASIC` via binary search. -/
theorem pv1Rel_open_ind {O : ℕ → Type} {k : ℕ} (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : φ.IsQF) (p : Fin k → M)
    (h0 : φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p))
    (hstep : ∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) →
      φ.Realize (Sum.elim (fun _ =>
        Structure.funMap (L := pvRelLang O) pvSuccF ![x]) p))
    (a : M) : φ.Realize (Sum.elim (fun _ => a) p) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  obtain ⟨f, hf⟩ := pv1_qf_charFunc φ hφ
  obtain ⟨hxle, hfx, hhi⟩ := pv1_bsearch_inv M f a p ((hf M p _).mpr h0)
  by_cases hxa : Structure.funMap (L := pvRelLang O) (bsearchF f) (finCons a (finCons a p)) = a
  · exact (hf M p a).mp (hxa ▸ hfx)
  · exact absurd (hhi ((basic_lt_iff_succ_le (R := fun _ => PEmpty) _ a).mp ⟨hxle, hxa⟩))
      ((hf M p _).mpr (hstep _ ((hf M p _).mp hfx)))

section PVSharplyBounded
variable {O : ℕ → Type}
/-- Sharply bounded universal quantifier `∀ x ≤ |t|, φ` in `L_{PV}(O)`. -/
@[expose] def pvSBAll {α : Type} {n : ℕ} (t : (pvRelLang O).Term (α ⊕ Fin n))
    (φ : (pvRelLang O).BoundedFormula α (n + 1)) : (pvRelLang O).BoundedFormula α n :=
  ∀' (pvLeBD (Term.var (Sum.inr (Fin.last n)))
    ((Term.func pvLenF ![t]).relabel (Sum.map id Fin.castSucc)) ⟹ φ)

/-- Sharply bounded existential quantifier `∃ x ≤ |t|, φ` in `L_{PV}(O)`. -/
@[expose] def pvSBEx {α : Type} {n : ℕ} (t : (pvRelLang O).Term (α ⊕ Fin n))
    (φ : (pvRelLang O).BoundedFormula α (n + 1)) : (pvRelLang O).BoundedFormula α n :=
  ∼(pvSBAll t (∼φ))

/-- Realization of `pvSBAll`. -/
@[simp, fo_realize] theorem realize_pvSBAll {α : Type} {n : ℕ} {M : Type*}
    [(pvRelLang O).Structure M] (t : (pvRelLang O).Term (α ⊕ Fin n))
    (φ : (pvRelLang O).BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (pvSBAll t φ).Realize v xs ↔
      ∀ a : M, pvLeRel (O := O) a
        (Structure.funMap (L := pvRelLang O) pvLenF ![t.realize (Sum.elim v xs)]) →
        φ.Realize v (Fin.snoc xs a) := by
  have hr (a : M) :
      ((Term.func pvLenF ![t]).relabel (Sum.map id Fin.castSucc)).realize
        (Sum.elim v (Fin.snoc xs a)) =
      Structure.funMap (L := pvRelLang O) pvLenF ![t.realize (Sum.elim v xs)] := by
    rw [Term.realize_relabel, Term.realize_func]
    refine congrArg (Structure.funMap (L := pvRelLang O) pvLenF) (funext fun | ⟨0, _⟩ => ?_)
    exact congrArg t.realize (funext fun | .inl _ => rfl | .inr _ => by simp [Fin.snoc_castSucc])
  simp only [pvSBAll, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_pvLeBD,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, hr]

/-- Realization of `pvSBEx`. -/
@[simp, fo_realize] theorem realize_pvSBEx {α : Type} {n : ℕ} {M : Type*}
    [(pvRelLang O).Structure M] (t : (pvRelLang O).Term (α ⊕ Fin n))
    (φ : (pvRelLang O).BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (pvSBEx t φ).Realize v xs ↔
      ∃ a : M, pvLeRel (O := O) a
        (Structure.funMap (L := pvRelLang O) pvLenF ![t.realize (Sum.elim v xs)]) ∧
        φ.Realize v (Fin.snoc xs a) := by
  simp only [pvSBEx, BoundedFormula.realize_not, realize_pvSBAll, not_forall, not_not, exists_prop]

/-- Syntactic class `Σ^b_0(PV)` of sharply bounded `L_{PV}(O)` formulas. -/
inductive IsPVSharplyBounded (O : ℕ → Type) :
    {α : Type} → {n : ℕ} → (pvRelLang O).BoundedFormula α n → Prop
  | falsum {α n} : IsPVSharplyBounded O (⊥ : (pvRelLang O).BoundedFormula α n)
  | equal {α n} (t₁ t₂ : (pvRelLang O).Term (α ⊕ Fin n)) :
      IsPVSharplyBounded O (t₁.bdEqual t₂)
  | rel {α n l} (r : (pvRelLang O).Relations l) (ts : Fin l → (pvRelLang O).Term (α ⊕ Fin n)) :
      IsPVSharplyBounded O (BoundedFormula.rel r ts)
  | imp {α n} {φ ψ : (pvRelLang O).BoundedFormula α n} :
      IsPVSharplyBounded O φ → IsPVSharplyBounded O ψ → IsPVSharplyBounded O (φ ⟹ ψ)
  | sbAll {α n} (t : (pvRelLang O).Term (α ⊕ Fin n))
      {φ : (pvRelLang O).BoundedFormula α (n + 1)} :
      IsPVSharplyBounded O φ → IsPVSharplyBounded O (pvSBAll t φ)

/-- `PIND` sentence in `L_{PV}(O)` for `φ(x, p⃗)`. -/
@[expose] noncomputable def pvPindAxiom {k : ℕ} (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) :
    (pvRelLang O).Sentence :=
  let v : (pvRelLang O).Term (Fin k ⊕ Unit) := Term.var (Sum.inr ())
  closeAll (Fin k) ((φ.subst (Sum.elim (fun _ => pvZero) Term.var) ⊓
    Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => pvHalf v) (Term.var ∘ Sum.inl)) ⟹
      φ.subst (Sum.elim (fun _ => v) (Term.var ∘ Sum.inl)))) ⟹
    Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => v) (Term.var ∘ Sum.inl))))

/-- `IND` sentence in `L_{PV}(O)` for `φ(x, p⃗)`. -/
@[expose] noncomputable def pvIndAxiom {k : ℕ} (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) :
    (pvRelLang O).Sentence :=
  let v : (pvRelLang O).Term (Fin k ⊕ Unit) := Term.var (Sum.inr ())
  closeAll (Fin k) ((φ.subst (Sum.elim (fun _ => pvZero) Term.var) ⊓
    Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => v) (Term.var ∘ Sum.inl)) ⟹
      φ.subst (Sum.elim (fun _ => Term.func pvSuccF ![v]) (Term.var ∘ Sum.inl)))) ⟹
    Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => v) (Term.var ∘ Sum.inl))))

private lemma realize_pvIndScheme {k : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    (sL sR : (pvRelLang O).Term (Fin k ⊕ Unit) → (pvRelLang O).Term (Fin k ⊕ Unit))
    (fL fR : M → M)
    (hL : ∀ p u, (sL (Term.var (Sum.inr ()))).realize (Sum.elim p u) = fL (u ()))
    (hR : ∀ p u, (sR (Term.var (Sum.inr ()))).realize (Sum.elim p u) = fR (u ()))
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) :
    M ⊨ closeAll (Fin k) ((φ.subst (Sum.elim (fun _ => pvZero) Term.var) ⊓
      Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => sL (Term.var (Sum.inr ())))
        (Term.var ∘ Sum.inl)) ⟹
        φ.subst (Sum.elim (fun _ => sR (Term.var (Sum.inr ()))) (Term.var ∘ Sum.inl)))) ⟹
      Formula.iAlls Unit (φ.subst (Sum.elim (fun _ => Term.var (Sum.inr ()))
        (Term.var ∘ Sum.inl)))) ↔
      ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p) →
        (∀ x : M, φ.Realize (Sum.elim (fun _ => fL x) p) →
          φ.Realize (Sum.elim (fun _ => fR x) p)) →
        ∀ y : M, φ.Realize (Sum.elim (fun _ => y) p) := by
  have heq (f : M → M) (p : Fin k → M) (u : Unit → M) (t : (pvRelLang O).Term (Fin k ⊕ Unit))
      (ht : t.realize (Sum.elim p u) = f (u ())) :
      (fun a => Term.realize (fun z => Sum.elim p u z)
        (Sum.elim (fun _ => t) (fun x => Term.var (Sum.inl x)) a)) =
        Sum.elim (fun _ => f (u ())) p := funext fun | .inl () => ht | .inr _ => rfl
  have h0 (p : Fin k → M) :
      (fun a => Term.realize p (Sum.elim (fun _ : Unit => pvZero (O := O)) Term.var a)) =
        Sum.elim (fun _ => pvZ (O := O)) p :=
    funext fun | .inl () => realize_pvZero p | .inr _ => rfl
  fo_simp [h0, fun p u => heq fL p u _ (hL p u), fun p u => heq fR p u _ (hR p u),
    fun p u => heq id p u (Term.var (Sum.inr ())) rfl]
  exact forall_congr' fun _ => ⟨fun h h0 hs y => h ⟨h0, fun u => hs (u ())⟩ (fun _ => y),
    fun h ⟨h0, hs⟩ u => h h0 (fun x => hs (fun _ => x)) (u ())⟩

/-- Realization characterization of `pvPindAxiom`. -/
@[simp, fo_realize] theorem realize_pvPindAxiom {k : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) :
    M ⊨ pvPindAxiom φ ↔ ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p) →
      (∀ x : M, φ.Realize (Sum.elim (fun _ => pvHalfVal (O := O) x) p) →
        φ.Realize (Sum.elim (fun _ => x) p)) → ∀ y : M, φ.Realize (Sum.elim (fun _ => y) p) :=
  realize_pvIndScheme pvHalf id (pvHalfVal (O := O)) id (fun _ _ => by fo_simp) (fun _ _ => rfl) φ

/-- Realization characterization of `pvIndAxiom`. -/
@[simp, fo_realize] theorem realize_pvIndAxiom {k : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) :
    M ⊨ pvIndAxiom φ ↔ ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p) →
      (∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) →
        φ.Realize (Sum.elim (fun _ =>
          Structure.funMap (L := pvRelLang O) pvSuccF ![x]) p)) →
      ∀ y : M, φ.Realize (Sum.elim (fun _ => y) p) :=
  realize_pvIndScheme id (fun v => Term.func pvSuccF ![v]) id
    (fun x => Structure.funMap (L := pvRelLang O) pvSuccF ![x]) (fun _ _ => rfl)
    (fun _ _ => congrArg _ (funext fun | ⟨0, _⟩ => rfl)) φ
end PVSharplyBounded

/-- Step function for `sbAllCharF`. -/
private def sbAllCharStepF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1))
    (s : PVFuncRel O 1) : PVFuncRel O (k + 2) :=
  let tailP : Fin k → PVFuncRel O (k + 2) := fun i => .proj i.succ.succ
  let lw := pvComp1 pvLenF (pvComp1 s (.proj 0))
  let flw := PVFuncRel.comp f (finCons lw tailP)
  pvComp3 .cond (.proj 1) (pvComp3 .cond flw (pvConst1 (k + 2)) (pvConst0 (k + 2)))
    (pvConst0 (k + 2))

/-- Characteristic `PV` function for `∀ x ≤ |a|, f(x, p) ≠ 0`. -/
private def sbAllCharF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1)) : PVFuncRel O (k + 1) :=
  let g : PVFuncRel O k :=
    pvComp3 .cond (PVFuncRel.comp f (finCons (pvConst0 k) (fun i => .proj i)))
      (pvConst1 k) (pvConst0 k)
  .limRec g (sbAllCharStepF f .s0) (sbAllCharStepF f .s1) (pvConst1 (k + 1))

private lemma pv1_sbAllCharF_zero {O : ℕ → Type} {k : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    [M ⊨ pv1RelTheory O] (f : PVFuncRel O (k + 1)) (p : Fin k → M) :
    Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons (pvZ (O := O)) p) ≠ pvZ (O := O) ↔
      Structure.funMap (L := pvRelLang O) f (finCons (pvZ (O := O)) p) ≠ pvZ (O := O) := by
  rw [sbAllCharF, pv1_limRec_zero, pv1_comp3, pv1_const0, pv1_const1, pv1_comp]
  have harg : (fun j : Fin (k + 1) => Structure.funMap (L := pvRelLang O)
      (finCons (pvConst0 k) (fun i => .proj i) j) p) = finCons (pvZ (O := O)) p :=
    funext fun j => Fin.cases (pv1_const0 p) (fun i => pv1_proj i p) j
  rw [harg]
  change pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f (finCons (pvZ (O := O)) p))
    (pvOneVal (O := O)) (pvZ (O := O)) ≠ pvZ (O := O) ↔ _
  by_cases h : Structure.funMap (L := pvRelLang O) f (finCons (pvZ (O := O)) p) = pvZ (O := O)
  · rw [pv1_cond_zero h]
    exact ⟨fun hn => absurd rfl hn, fun hn => absurd h hn⟩
  · rw [pv1_cond_ne_zero h]
    exact ⟨fun _ => h, fun _ => pv1_one_ne_zero⟩

private lemma pv1_sbAllCharF_step {O : ℕ → Type} {k : ℕ} {M : Type*} [(pvRelLang O).Structure M]
    [M ⊨ pv1RelTheory O] (f : PVFuncRel O (k + 1)) (p : Fin k → M) {w : M} (hw : w ≠ pvZ (O := O)) :
    Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons w p) ≠ pvZ (O := O) ↔
      Structure.funMap (L := pvRelLang O) (sbAllCharF f)
        (finCons (pvHalfVal (O := O) w) p) ≠ pvZ (O := O) ∧
      Structure.funMap (L := pvRelLang O) f
        (finCons (Structure.funMap (L := pvRelLang O) pvLenF ![w]) p) ≠ pvZ (O := O) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  refine pv1_limRec_cases (O := O) (M := M) _ (sbAllCharStepF f) (pvConst1 (k + 1)) hw p
    (P := fun v => v ≠ pvZ (O := O) ↔ _) fun s hs => ?_
  set r := Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons (pvHalfVal (O := O) w) p)
  let env : Fin (k + 2) → M := finCons (pvHalfVal (O := O) w) (finCons r p)
  have hflw : Structure.funMap (L := pvRelLang O)
      (PVFuncRel.comp f (finCons (pvComp1 pvLenF (pvComp1 s (.proj 0)))
        (fun i => .proj i.succ.succ))) env =
      Structure.funMap (L := pvRelLang O) f
        (finCons (Structure.funMap (L := pvRelLang O) pvLenF ![w]) p) := by
    rw [pv1_comp]
    refine congrArg (Structure.funMap (L := pvRelLang O) f)
      (funext fun j => Fin.cases ?_ (fun i => pv1_proj _ env) j)
    simp only [pv1_comp1, pv1_proj, env, finCons_zero, hs]
  have hval : Structure.funMap (L := pvRelLang O) (sbAllCharStepF f s) env =
      pvCondVal (O := O) r (pvCondVal (O := O) (Structure.funMap (L := pvRelLang O) f
        (finCons (Structure.funMap (L := pvRelLang O) pvLenF ![w]) p))
        (pvOneVal (O := O)) (pvZ (O := O))) (pvZ (O := O)) := by
    simp only [sbAllCharStepF, pv1_comp3, pv1_const0, pv1_const1, pv1_proj, hflw, env,
      finCons_zero, finCons_one]
    rfl
  change pvLeRel (O := O) (Structure.funMap (L := pvRelLang O) (sbAllCharStepF f s) env) _ ∧
    (Structure.funMap (L := pvRelLang O) (sbAllCharStepF f s) env ≠ pvZ (O := O) ↔ _)
  rw [hval, pv1_const1]
  by_cases hr : r = pvZ (O := O)
  · rw [pv1_cond_zero hr]
    exact ⟨show pvLeRel (O := O) _ _ from basic_zero_le (R := fun _ => PEmpty) (M := M) _,
      ⟨fun h => absurd rfl h, fun h => absurd hr h.1⟩⟩
  · rw [pv1_cond_ne_zero hr]
    by_cases hf : Structure.funMap (L := pvRelLang O) f
        (finCons (Structure.funMap (L := pvRelLang O) pvLenF ![w]) p) = pvZ (O := O)
    · rw [pv1_cond_zero hf]
      exact ⟨show pvLeRel (O := O) _ _ from basic_zero_le (R := fun _ => PEmpty) (M := M) _,
        ⟨fun h => absurd rfl h, fun h => absurd hf h.2⟩⟩
    · rw [pv1_cond_ne_zero hf]
      exact ⟨show pvLeRel (O := O) _ _ from basic_le_refl (R := fun _ => PEmpty) (M := M) _,
        ⟨fun _ => ⟨hr, hf⟩, fun _ => pv1_one_ne_zero⟩⟩

private lemma pv1_sbAllCharF_mp {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (f : PVFuncRel O (k + 1)) (a : M) (p : Fin k → M)
    (hc : Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons a p) ≠ pvZ (O := O))
    (x : M) (hx : pvLeRel (O := O) x (Structure.funMap (L := pvRelLang O) pvLenF ![a])) :
    Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  let vP : Fin k → (pvRelLang O).Term (Unit ⊕ Fin (k + 1)) := fun i => Term.var (Sum.inr i.succ)
  let φ : (pvRelLang O).Formula (Unit ⊕ Fin (k + 1)) :=
    (pvLe (Term.var (Sum.inr 0)) (Term.func pvLenF ![Term.var (Sum.inl ())]) ⊓
      ∼((Term.func (sbAllCharF f) (finCons (Term.var (Sum.inl ())) vP)).equal pvZero)) ⟹
      ∼((Term.func f (finCons (Term.var (Sum.inr 0)) vP)).equal pvZero)
  have hreal (w : M) : φ.Realize (Sum.elim (fun _ => w) (finCons x p)) ↔
      (pvLeRel (O := O) x (Structure.funMap (L := pvRelLang O) pvLenF ![w]) ∧
        Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons w p) ≠ pvZ (O := O) →
        Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O)) := by
    fo_simp [φ, vP, finCons_zero,
      show (fun i : Fin k => finCons x p i.succ) = p from funext fun _ => rfl]
  exact ((hreal a).mp (pv1Rel_open_pind M φ
    ((((BoundedFormula.IsAtomic.rel _ _).isQF).inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF).not).imp
      ((BoundedFormula.IsAtomic.equal _ _).isQF).not) (finCons x p)
    ((hreal _).mpr fun ⟨hx0, hc0⟩ =>
      basic_le_antisymm (R := fun _ => PEmpty) (M := M)
        (show leRel (R := fun _ => PEmpty) x (zVal (R := fun _ => PEmpty)) from
          (basic_len_zero (R := fun _ => PEmpty) (M := M)).symm ▸ hx0) (basic_zero_le x) ▸
        (pv1_sbAllCharF_zero f p).mp hc0)
    (fun w hw => (hreal _).mpr fun ⟨hxw, hcw⟩ => by
      rcases eq_or_ne w (pvZ (O := O)) with rfl | hwz
      · exact (hreal _).mp (by rwa [pv1_half_zero] at hw) ⟨hxw, hcw⟩
      · obtain ⟨hcp, hflw⟩ := (pv1_sbAllCharF_step f p hwz).mp hcw
        by_cases heq : x = Structure.funMap (L := pvRelLang O) pvLenF ![w]
        · exact heq ▸ hflw
        · exact (hreal _).mp hw ⟨by_contra fun hnot => heq (basic_le_antisymm (R := fun _ => PEmpty)
            (M := M) hxw ((show Structure.funMap (L := pvRelLang O) pvLenF ![w] =
              sVal (R := fun _ => PEmpty) (lenVal (R := fun _ => PEmpty) (pvHalfVal (O := O) w))
              from basic_len_eq_succ_len_half (R := fun _ => PEmpty) hwz).symm ▸
              (basic_lt_iff_succ_le (R := fun _ => PEmpty) _ _).mp
                ((basic_not_le_iff_lt (R := fun _ => PEmpty) x _).mp hnot))), hcp⟩) a)) ⟨hx, hc⟩

private lemma pv1_sbAllCharF_mpr {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (f : PVFuncRel O (k + 1)) (a : M) (p : Fin k → M)
    (hall : ∀ x : M, pvLeRel (O := O) x (Structure.funMap (L := pvRelLang O) pvLenF ![a]) →
      Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O)) :
    Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons a p) ≠ pvZ (O := O) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  let ψ : (pvRelLang O).Formula (Unit ⊕ Fin (k + 1)) :=
    pvLe (Term.func pvLenF ![Term.var (Sum.inl ())]) (Term.func pvLenF ![Term.var (Sum.inr 0)]) ⟹
      ∼((Term.func (sbAllCharF f)
        (finCons (Term.var (Sum.inl ())) fun i => Term.var (Sum.inr i.succ))).equal pvZero)
  have hreal (w : M) : ψ.Realize (Sum.elim (fun _ => w) (finCons a p)) ↔
      (pvLeRel (O := O) (Structure.funMap (L := pvRelLang O) pvLenF ![w])
          (Structure.funMap (L := pvRelLang O) pvLenF ![a]) →
        Structure.funMap (L := pvRelLang O) (sbAllCharF f) (finCons w p) ≠ pvZ (O := O)) := by
    fo_simp [ψ, finCons_zero,
      show (fun i : Fin k => finCons a p i.succ) = p from funext fun _ => rfl]
  refine (hreal a).mp (pv1Rel_open_pind M ψ (((BoundedFormula.IsAtomic.rel _ _).isQF).imp
      ((BoundedFormula.IsAtomic.equal _ _).isQF).not) (finCons a p)
    ((hreal _).mpr fun _ => (pv1_sbAllCharF_zero f p).mpr
      (hall _ (basic_zero_le (R := fun _ => PEmpty) (M := M) _)))
    (fun w hw => (hreal _).mpr fun hlw => by
      rcases eq_or_ne w (pvZ (O := O)) with rfl | hwz
      · exact (hreal _).mp (by rwa [pv1_half_zero] at hw) hlw
      · exact (pv1_sbAllCharF_step f p hwz).mpr
          ⟨(hreal _).mp hw (basic_le_trans (R := fun _ => PEmpty)
            (basic_len_mono (R := fun _ => PEmpty) (basic_half_le w)) hlw), hall _ hlw⟩) a)
    (basic_le_refl (R := fun _ => PEmpty) (Structure.funMap (L := pvRelLang O) pvLenF ![a]))

/-- Every sharply bounded (`Σ^b_0(PV)`) formula over `Fin m ⊕ Fin n` admits a `PV` characteristic
term across all `Type 0` models of `pv1RelTheory O` (with unbounded function oracles `O`; compare
Buss 1986, §6.1, printed p. 106 / PDF p. 112, and Cook & Nguyen 2008 draft §8B Lemma 8.19, printed
p. 201 / PDF p. 210). -/
theorem pv1Rel_sigma0B_charTerm {O : ℕ → Type} :
    ∀ {m n : ℕ} (φ : (pvRelLang O).BoundedFormula (Fin m) n), IsPVSharplyBounded O φ →
      ∃ t : (pvRelLang O).Term (Fin m ⊕ Fin n),
        ∀ (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (v : Fin m → M) (xs : Fin n → M),
          t.realize (Sum.elim v xs) ≠ pvZ (O := O) ↔ φ.Realize v xs := by
  intro m n φ hφ
  induction hφ with
  | falsum => exact ⟨pvZero, fun _ _ _ => by simp only [realize_pvZero,
      BoundedFormula.realize_bot, ne_eq, not_true_eq_false]⟩
  | equal t₁ t₂ => exact ⟨pvEq t₁ t₂, fun _ _ _ => by
      simpa only [realize_pvEq, BoundedFormula.realize_bdEqual] using pv1_eq_ne_zero_iff _ _⟩
  | rel r ts => exact ⟨(pv1RelHasBooleanCondBasis O).relChar r ts, fun M v xs => by
      have h := (pv1RelHasBooleanCondBasis O).realize_relChar_ne_zero r ts M (Sum.elim v xs)
      rwa [show Term.realize Empty.elim (pv1RelHasBooleanCondBasis O).zeroTerm = pvZ (O := O)
        from realize_pvZero _] at h⟩
  | imp _ _ ih1 ih2 =>
    rcases ih1, ih2 with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    refine ⟨pvCond t₁ t₂ pvOne, fun M v xs => ?_⟩
    simp only [realize_pvCond, realize_pvOne, BoundedFormula.realize_imp]
    by_cases h1 : t₁.realize (Sum.elim v xs) = pvZ (O := O)
    · exact (pv1_cond_zero h1).symm ▸ ⟨fun _ hp => absurd h1 ((ht₁ M v xs).mpr hp),
        fun _ => pv1_one_ne_zero⟩
    · exact (pv1_cond_ne_zero h1).symm ▸ (ht₂ M v xs).trans
        ⟨fun h2 _ => h2, fun himp => himp ((ht₁ M v xs).mp h1)⟩
  | sbAll t h ih =>
    rename_i n0 _
    obtain ⟨u, hu⟩ := ih
    let e : (Fin m ⊕ Fin (n0 + 1)) → Fin (m + n0 + 1) :=
      Sum.elim (fun i => (finSumFinEquiv (Sum.inl i)).succ)
        (fun j => Fin.lastCases 0 (fun j' => (finSumFinEquiv (Sum.inr j')).succ) j)
    refine ⟨Term.func (sbAllCharF (termToPVFunc (u.relabel e)))
      (finCons t fun j => Term.var (finSumFinEquiv.symm j)), fun M v xs => ?_⟩
    rw [Term.realize_func, realize_pvSBAll, realize_finCons t]
    refine (⟨pv1_sbAllCharF_mp M _ _ _, pv1_sbAllCharF_mpr M _ _ _⟩ : _ ↔ _).trans
      (forall_congr' fun a => imp_congr_right fun _ => ?_)
    rw [realize_termToPVFunc, Term.realize_relabel,
      show (finCons a fun j => (Term.var (finSumFinEquiv.symm j)).realize (Sum.elim v xs)) ∘ e =
        Sum.elim v (Fin.snoc xs a) from funext fun
        | .inl i => by simp [e]
        | .inr j => Fin.lastCases (by simp [e]) (fun j' => by simp [e]) j]
    exact hu M v (Fin.snoc xs a)

private lemma isPVSharplyBounded_relabel {O : ℕ → Type} {α β : Type} {m n : ℕ}
    {ψ : (pvRelLang O).BoundedFormula α n} (hψ : IsPVSharplyBounded O ψ)
    (g : α → β ⊕ Fin m) : IsPVSharplyBounded O (ψ.relabel g) := by
  induction hψ with
  | falsum => exact .falsum
  | equal _ _ => exact .equal _ _
  | rel _ _ => exact .rel _ _
  | imp _ _ ih1 ih2 => exact BoundedFormula.relabel_imp g _ _ ▸ .imp ih1 ih2
  | sbAll t h ih =>
    rename_i k _
    rw [pvSBAll, BoundedFormula.relabel_all, BoundedFormula.relabel_imp]
    have hbd : (pvLeBD (Term.var (Sum.inr (Fin.last k)))
        ((Term.func pvLenF ![t]).relabel (Sum.map id Fin.castSucc))).relabel g =
        pvLeBD (Term.var (Sum.inr (Fin.last (m + k))))
          ((Term.func pvLenF ![t.relabel (BoundedFormula.relabelAux g k)]).relabel
            (Sum.map id Fin.castSucc)) := by
      simp only [pvLeBD, BoundedFormula.relabel, BoundedFormula.mapTermRel]
      refine congrArg (BoundedFormula.rel _) (funext fun
        | ⟨0, _⟩ => congrArg (Term.var ∘ Sum.inr) (Fin.ext rfl)
        | ⟨1, _⟩ => ?_)
      simp only [Term.relabel]
      refine congrArg (Term.func (L := pvRelLang O) pvLenF) (funext fun | ⟨0, _⟩ => ?_)
      change Term.relabel (BoundedFormula.relabelAux g (k + 1))
          (Term.relabel (Sum.map id Fin.castSucc) t) =
        Term.relabel (Sum.map id Fin.castSucc) (Term.relabel (BoundedFormula.relabelAux g k) t)
      rw [Term.relabel_relabel, Term.relabel_relabel]
      exact congrArg t.relabel (funext fun
        | .inl a => by
          cases hga : g a with
          | inl _ => simp [BoundedFormula.relabelAux, hga]
          | inr _ =>
            simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, id_eq, hga,
              Equiv.sumAssoc_apply_inl_inr, Sum.map_inr, finSumFinEquiv_apply_left]
            exact congrArg Sum.inr (Fin.ext rfl)
        | .inr _ => by simp [BoundedFormula.relabelAux, Fin.natAdd, Fin.castSucc])
    rw [hbd]
    exact .sbAll _ ih

private lemma pv1Rel_sigma0B_to_qf {O : ℕ → Type} {k : ℕ}
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : IsPVSharplyBounded O φ) :
    ∃ ψ : (pvRelLang O).Formula (Unit ⊕ Fin k), ψ.IsQF ∧
      ∀ (M : (pv1RelTheory O).ModelType.{0, 0, 0}) (x : M) (p : Fin k → M),
        ψ.Realize (Sum.elim (fun _ => x) p) ↔ φ.Realize (Sum.elim (fun _ => x) p) := by
  have hrelabel : IsPVSharplyBounded O
      (BoundedFormula.relabel
        (Sum.inl ∘ Sum.elim (fun _ => (0 : Fin (k + 1))) Fin.succ :
          Unit ⊕ Fin k → Fin (k + 1) ⊕ Fin 0) φ) :=
    isPVSharplyBounded_relabel hφ _
  obtain ⟨t, ht⟩ := pv1Rel_sigma0B_charTerm _ hrelabel
  let t' : (pvRelLang O).Term (Unit ⊕ Fin k) :=
    t.relabel (Sum.elim (fun j => Fin.cases (Sum.inl ()) Sum.inr j) Fin.elim0)
  refine ⟨∼(t'.equal pvZero), ((BoundedFormula.IsAtomic.equal _ _).isQF).not, fun M x p => ?_⟩
  fo_simp [t', Term.realize_relabel]
  have hcomp : (fun z => Sum.elim (fun _ => x) p
      (Sum.elim (fun j => Fin.cases (Sum.inl ()) Sum.inr j) Fin.elim0 z)) =
      Sum.elim (finCons x p) Fin.elim0 :=
    funext fun | .inl j => Fin.cases rfl (fun _ => rfl) j | .inr i => Fin.elim0 i
  rw [hcomp, ← ne_eq, ht M (finCons x p) Fin.elim0, Formula.Realize, BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
    (funext fun | .inl () => rfl | .inr _ => rfl) (Subsingleton.elim _ _))

/-- **`Σ^b_0(PV)-PIND` in `PV₁(O)`**: every `Type 0` model of `pv1RelTheory O` (with unbounded
function oracles `O` and directly included `basicTheory` axioms) satisfies `PIND` for all sharply
bounded `L_{PV}(O)` formulas (compare Jeřábek 2007, §1, pp. 3-4). -/
theorem pv1Rel_sigma0B_pind {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k))
    (hφ : IsPVSharplyBounded O φ) (p : Fin k → M)
    (h0 : φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p))
    (hstep : ∀ x : M, φ.Realize (Sum.elim (fun _ => pvHalfVal (O := O) x) p) →
      φ.Realize (Sum.elim (fun _ => x) p))
    (y : M) : φ.Realize (Sum.elim (fun _ => y) p) := by
  obtain ⟨ψ, hψ, hiff⟩ := pv1Rel_sigma0B_to_qf φ hφ
  exact (hiff M y p).mp (pv1Rel_open_pind M ψ hψ p ((hiff M _ p).mpr h0)
    (fun x hx => (hiff M x p).mpr (hstep x ((hiff M _ p).mp hx))) y)

/-- **`Σ^b_0(PV)-IND` in `PV₁(O)`**: every `Type 0` model of `pv1RelTheory O` (with unbounded
function oracles `O` and directly included `basicTheory` axioms) satisfies `IND` for all sharply
bounded `L_{PV}(O)` formulas (compare Jeřábek 2007, §1, pp. 3-4, and Cook & Nguyen 2008 draft §8B
Lemma 8.23 for two-sorted `Σ^B_0(L_{FP})-COMP/IND/MIN/MAX`, printed p. 202 / PDF p. 211). -/
theorem pv1Rel_sigma0B_ind {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k))
    (hφ : IsPVSharplyBounded O φ) (p : Fin k → M)
    (h0 : φ.Realize (Sum.elim (fun _ => pvZ (O := O)) p))
    (hstep : ∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) →
      φ.Realize (Sum.elim (fun _ =>
        Structure.funMap (L := pvRelLang O) pvSuccF ![x]) p))
    (a : M) : φ.Realize (Sum.elim (fun _ => a) p) := by
  obtain ⟨ψ, hψ, hiff⟩ := pv1Rel_sigma0B_to_qf φ hφ
  exact (hiff M a p).mp (pv1Rel_open_ind M ψ hψ p ((hiff M _ p).mpr h0)
    (fun x hx => (hiff M _ p).mpr (hstep x ((hiff M x p).mp hx))) a)

/-- Sentence form of `Σ^b_0(PV)-PIND`: every `Type 0` model of `PV₁(O)` models `pvPindAxiom φ`. -/
theorem pv1Rel_models_pvPindAxiom {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : IsPVSharplyBounded O φ) :
    M ⊨ pvPindAxiom φ :=
  (realize_pvPindAxiom φ).mpr fun p h0 hstep y => pv1Rel_sigma0B_pind M φ hφ p h0 hstep y

/-- Sentence form of `Σ^b_0(PV)-IND`: every `Type 0` model of `PV₁(O)` models `pvIndAxiom φ`. -/
theorem pv1Rel_models_pvIndAxiom {O : ℕ → Type} {k : ℕ}
    (M : (pv1RelTheory O).ModelType.{0, 0, 0})
    (φ : (pvRelLang O).Formula (Unit ⊕ Fin k)) (hφ : IsPVSharplyBounded O φ) :
    M ⊨ pvIndAxiom φ :=
  (realize_pvIndAxiom φ).mpr fun p h0 hstep y => pv1Rel_sigma0B_ind M φ hφ p h0 hstep y

/-! ### 3. Failing Parikh Boundary Witness and Private Sanity Examples -/

private lemma ls2Term_size_poly_bound (t : ls2Lang.Term Unit) :
    ∃ d : ℕ, ∀ x : ℕ,
      (@Term.realize ls2Lang ℕ natLS2Structure Unit (fun _ => x) t).size ≤ (x.size + 2) ^ d := by
  let _ : ls2Lang.Structure ℕ := natLS2Structure
  have hstep : ∀ x d a b : ℕ, a ≤ (x.size + 2) ^ d → b ≤ (x.size + 2) ^ d →
      a + b ≤ (x.size + 2) ^ (d + 1) := fun x d a b ha hb => by
    have h2 : 2 * (x.size + 2) ^ d ≤ (x.size + 2) ^ (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hadd (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
    refine Nat.size_le.mpr ?_
    have ha := Nat.lt_of_lt_of_le (Nat.lt_size_self a)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ b.size))
    have hb := Nat.lt_of_lt_of_le (Nat.lt_size_self b)
      (Nat.pow_le_pow_right (by omega) (le_max_right a.size _))
    rw [Nat.pow_succ]
    omega
  induction t with
  | var _ =>
    exact ⟨1, fun x => by
      simp only [Term.realize_var, pow_one]
      omega⟩
  | func f ts ih =>
    cases f with
    | zero => exact ⟨0, fun _ => Nat.zero_le 1⟩
    | succ =>
      obtain ⟨d, hd⟩ := ih 0
      refine ⟨d + 1, fun x => le_trans (hadd _ 1) (hstep x d _ 1
        (max_le (hd x) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega)))⟩
    | add =>
      obtain ⟨d₁, h₁⟩ := ih 0
      obtain ⟨d₂, h₂⟩ := ih 1
      refine ⟨max d₁ d₂ + 1, fun x => le_trans (hadd _ _) (hstep x (max d₁ d₂) _ 1
        (max_le (le_trans (h₁ x) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
          (le_trans (h₂ x) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
        (Nat.one_le_pow _ _ (by omega)))⟩
    | mul =>
      obtain ⟨d₁, h₁⟩ := ih 0
      obtain ⟨d₂, h₂⟩ := ih 1
      refine ⟨max d₁ d₂ + 1, fun x => le_trans (Nat.size_le.mpr (by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)))
        (hstep x (max d₁ d₂) _ _
          (le_trans (h₁ x) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
          (le_trans (h₂ x) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))⟩
    | half =>
      obtain ⟨d, hd⟩ := ih 0
      exact ⟨d, fun x => le_trans (Nat.size_le_size (Nat.div_le_self _ 2)) (hd x)⟩
    | len =>
      obtain ⟨d, hd⟩ := ih 0
      exact ⟨d, fun x => le_trans (Nat.size_le_size (Nat.size_le.mpr Nat.lt_two_pow_self)) (hd x)⟩
    | smash =>
      obtain ⟨d₁, h₁⟩ := ih 0
      obtain ⟨d₂, h₂⟩ := ih 1
      refine ⟨d₁ + d₂ + 1, fun x => ?_⟩
      change (2 ^ (((ts 0).realize (fun _ => x)).size *
        ((ts 1).realize (fun _ => x)).size)).size ≤ _
      rw [Nat.size_pow]
      exact hstep x (d₁ + d₂) _ 1 (Nat.pow_add _ d₁ d₂ ▸ Nat.mul_le_mul (h₁ x) (h₂ x))
        (Nat.one_le_pow _ _ (by omega))

private lemma exists_pow_lt_two_pow (d : ℕ) : ∃ k : ℕ, (k + 3) ^ d < 2 ^ k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, by decide⟩
  · have hlin : ∀ n : ℕ, 2 * n + 5 ≤ 2 ^ (n + 3) := fun n => by
      induction n with
      | zero => decide
      | succ m ih =>
        rw [Nat.pow_succ]
        omega
    have hquad : ∀ n : ℕ, (n + 4) * n ≤ 2 ^ (n + 3) := fun n => by
      induction n with
      | zero => decide
      | succ m ih =>
        have hl := hlin m
        rw [Nat.pow_succ]
        have hstep : (m + 1 + 4) * (m + 1) = (m + 4) * m + (2 * m + 5) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
    refine ⟨2 ^ (d + 3), ?_⟩
    have hlt1 : 2 ^ (d + 3) + 3 < 2 ^ (d + 4) := by
      have h8 : 8 ≤ 2 ^ (d + 3) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ d + 3)
      conv_rhs => rw [show d + 4 = (d + 3) + 1 by omega, Nat.pow_succ]
      omega
    have hpow := Nat.pow_lt_pow_left hlt1 (Nat.ne_of_gt hd)
    rw [← Nat.pow_mul] at hpow
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) (hquad d))

/-- **Failing Parikh boundary witness**: no `L_{S_2}`-term bounds `x ↦ 2 ^ x` on standard `ℕ`,
confirming that Parikh polynomial bounding fails once exponential existence axioms are admitted. -/
theorem not_exists_ls2Term_bound_pow2 :
    ¬ ∃ t : ls2Lang.Term Unit, ∀ x : ℕ,
      2 ^ x ≤ @Term.realize ls2Lang ℕ natLS2Structure Unit (fun _ => x) t := by
  rintro ⟨t, ht⟩
  obtain ⟨d, hd⟩ := ls2Term_size_poly_bound t
  obtain ⟨k, hk⟩ := exists_pow_lt_two_pow d
  have hle := Nat.size_le_size (ht (2 ^ k))
  have hbd := hd (2 ^ k)
  rw [Nat.size_pow] at hle hbd
  rw [show k + 1 + 2 = k + 3 by omega] at hbd
  omega

end

-- Sanity witness: ∀ x ∃ y, x = s₀(y) ∨ x = s₁(y) is witnessed by a single L_{PV} term.
private example :
    ∃ t : pvLang.Term Unit,
      Theory.ModelsBoundedFormula.{0, 0, 0} pv1Theory
        (closeAll Unit
          ((((Term.var (Sum.inl ())).equal (pvS0 (Term.var (Sum.inr ())))) ⊔
            ((Term.var (Sum.inl ())).equal (pvS1 (Term.var (Sum.inr ()))))).subst
            (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) := by
  refine (pv1Rel_herbrand_single_term_iff (fun _ => PEmpty) _
    (((BoundedFormula.IsAtomic.equal _ _).isQF).sup
      ((BoundedFormula.IsAtomic.equal _ _).isQF))).mp ?_
  rw [Theory.models_sentence_iff]
  intro M
  fo_simp [Formula.Realize]
  intro x
  refine ⟨fun _ => pvHalfVal (O := fun _ => PEmpty) (x ()), ?_⟩
  simpa [Formula.Realize, Term.realize_relabel] using
    pv1_half_dichotomy (O := fun _ => PEmpty) (x ())

-- Sanity witness: ∀ x ∃ y ∀ z, y = half(x) ∧ (s₀(z) = x → z = y) admits a winning KPT strategy.
private example :
    ∃ (k : ℕ) (_ : 1 ≤ k) (S : StudentTeacherStrategy pvLang k),
      S.WinsOverTheory pv1Theory
        (((Term.var (Sum.inl (Sum.inr ()))).equal (pvHalf (Term.var (Sum.inl (Sum.inl ()))))) ⊓
          ((pvS0 (Term.var (Sum.inr ()))).equal (Term.var (Sum.inl (Sum.inl ()))) ⟹
            (Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr ()))))) := by
  refine (pv1Rel_kpt_studentTeacher_iff (fun _ => PEmpty) _
    (((BoundedFormula.IsAtomic.equal _ _).isQF).inf
      (((BoundedFormula.IsAtomic.equal _ _).isQF).imp
        ((BoundedFormula.IsAtomic.equal _ _).isQF)))).mp ?_
  rw [Theory.models_sentence_iff]
  intro M
  fo_simp [Formula.Realize]
  intro x
  refine ⟨fun _ => pvHalfVal (O := fun _ => PEmpty) (x ()), fun z => ⟨rfl, fun h => ?_⟩⟩
  exact (pv1_half_s0 (O := fun _ => PEmpty) (z ())).symm.trans
    (congrArg (pvHalfVal (O := fun _ => PEmpty)) h)

-- Non-vacuity witness: standard ℕ models PV₁, S^1_2, and T^1_2 simultaneously.
private example :
    @Theory.Model pvLang ℕ natPVStructure pv1Theory ∧
    @Theory.Model ls2Lang ℕ natLS2Structure (s2Theory 1) ∧
    @Theory.Model ls2Lang ℕ natLS2Structure (t2Theory 1) :=
  ⟨nat_models_pv1Theory, nat_models_s2Theory 1, nat_models_t2Theory 1⟩

end Cslib.Logic.BoundedArithmetic.SingleSorted
