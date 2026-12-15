/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
import Mathlib.FieldTheory.Finite.Basic

/-!
# Encodings, Games, Residue Bridges, and Block Partitioning for RLWE Search-to-Decision

Defines word-level RLWE encodings, real/uniform ensembles, asymptotic `DecisionRLWE` and
`SearchRLWE` games (with rank-`1` `DecisionModuleLWE` equivalence), correctness bridges from
the native residue arithmetic in `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native`
to `Negacyclic` / `Ciphertext` / `rlweSlotShift`, and the block equivalence `rlweBlockEquiv`
used by `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`.

## Main definitions

* `Cslib.Crypto.RLWE.encodeRLWEBatch`, `Cslib.Crypto.RLWE.rlweRealEnsemble`,
  `Cslib.Crypto.RLWE.rlweUniformEnsemble`, `Cslib.Crypto.RLWE.DecisionRLWE`,
  `Cslib.Crypto.RLWE.rlweSearchGame`, `Cslib.Crypto.RLWE.SearchRLWE`: word-level encodings,
  ensembles, and asymptotic Decision- and Search-RLWE games.
* `Cslib.Crypto.RLWE.rlweBlockEquiv`: canonical equivalence indexing `(slot, guess, rep, sample)`
  blocks into a flat batch of size `rlweS2DSamples d q N n_samp`.

## Main results

* `Cslib.Crypto.RLWE.decisionRLWE_iff_decisionModuleLWE`,
  `Cslib.Crypto.RLWE.rlweDecisionAdvantage_ofWords_eq`: equivalence with rank-`1` `ModuleLWE`
  decision advantage.
* `Cslib.Crypto.RLWE.encodeRLWEBatchResidues_polyResidues`,
  `Cslib.Crypto.RLWE.decodeRLWEBatchResidues_encodeRLWEBatch`,
  `Cslib.Crypto.RLWE.rlweTrialTransformResidues_eq`: residue-to-ring correctness bridges.
* `Cslib.Crypto.RLWE.rlweBatchLaw_map_block`: block independence of `rlweBatchLaw`.
-/

@[expose] public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

private theorem length_flatten_ofFn_const {α : Type*} {n d : ℕ} (L : Fin n → List α)
    (hlen : ∀ i : Fin n, (L i).length = d) :
    (List.ofFn L).flatten.length = n * d := by
  rw [List.length_flatten, List.map_ofFn]
  simp_rw [Function.comp_def, hlen]
  rw [List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem getElem_flatten_ofFn_eq_len {α : Type*} {n d : ℕ} (L : Fin n → List α)
    (hlen : ∀ i : Fin n, (L i).length = d) (i : Fin n) (r : Fin d)
    (hlt : r.val + d * i.val < (List.ofFn L).flatten.length) :
    (List.ofFn L).flatten[r.val + d * i.val] =
      (L i)[r.val]'(by rw [hlen]; exact r.isLt) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      have hlen0 : (L 0).length = d := hlen 0
      have hsub : r.val < (L 0).length := by simp [hlen0]
      have hcons :
          (List.ofFn L).flatten = L 0 ++ (List.ofFn fun k : Fin n => L k.succ).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]
      have heq : (List.ofFn L).flatten[r.val + d * (⟨0, hiv⟩ : Fin (n + 1)).val]'hlt =
          (L 0 ++ (List.ofFn fun k : Fin n => L k.succ).flatten)[r.val]'(by
            have hlt0 : r.val < (List.ofFn L).flatten.length := by simpa using hlt
            rwa [← hcons]) := by
        simp only [mul_zero, add_zero]
        congr 1
      rw [heq, List.getElem_append_left hsub]
      rfl
    | succ iv' =>
      have hlen0 : (L 0).length = d := hlen 0
      have hcons :
          (List.ofFn L).flatten = L 0 ++ (List.ofFn fun k : Fin n => L k.succ).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]
      have hge : (L 0).length ≤ r.val + d * (iv' + 1) := by
        rw [hlen0, mul_add, mul_one]; omega
      have hsub : r.val + d * (iv' + 1) - (L 0).length = r.val + d * iv' := by
        rw [hlen0, mul_add, mul_one]; omega
      have hlt' : r.val + d * iv' < (List.ofFn fun k => L k.succ).flatten.length := by
        rw [length_flatten_ofFn_const _ (fun k => hlen k.succ)]
        nlinarith [r.isLt, show iv' < n by omega]
      have heq : (List.ofFn L).flatten[r.val + d * (⟨iv' + 1, hiv⟩ : Fin (n + 1)).val]'hlt =
          (L 0 ++ (List.ofFn fun k : Fin n => L k.succ).flatten)[r.val + d * (iv' + 1)]'(by
            rwa [← hcons]) := by
        congr 1
      rw [heq, List.getElem_append_right hge]
      simp_rw [hsub]
      exact ih (fun k => L k.succ) (fun k => hlen k.succ) ⟨iv', by omega⟩ hlt'

/-! ### Encoded RLWE Batches, Ensembles, and Games -/

/-- Canonical word-level encoding of an `n_samp`-sample RLWE ciphertext batch via
`ModuleLWE.encodeSample` and `rlweBatchEquivModuleLWE`. -/
def encodeRLWEBatch {d q n_samp : ℕ} (B : Fin n_samp → Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample (rlweBatchEquivModuleLWE.symm B)

/-- `encodeRLWEBatch` is injective on fixed-shape RLWE batches when `q ≠ 0`. -/
theorem encodeRLWEBatch_injective {d q n_samp : ℕ} [NeZero q] :
    Function.Injective (encodeRLWEBatch (d := d) (q := q) (n_samp := n_samp)) :=
  ModuleLWE.encodeSample_injective.comp rlweBatchEquivModuleLWE.symm.injective

/-- Encoded real RLWE batch ensemble at security parameter `κ`. -/
noncomputable def rlweRealEnsemble (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) (κ : ℕ) : PMF (List Bool) :=
  (rlweRealBatchLaw (n_samp κ) (χ κ)).map encodeRLWEBatch

/-- Encoded uniform RLWE batch ensemble at security parameter `κ`. -/
noncomputable def rlweUniformEnsemble (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) :=
  (rlweUniformBatchLaw (d := d κ) (q := q κ) (n_samp κ)).map encodeRLWEBatch

private theorem rlweBatch_error_pi_bind {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (a : Fin n_samp → Negacyclic (ZMod q) d) :
    (PMF.pi fun _ : Fin n_samp => χ).bind
        (fun e => pure (fun t : Fin n_samp =>
          ({ mask := a t, body := a t * s + e t } : Ciphertext d q))) =
      PMF.pi fun t : Fin n_samp =>
        χ.bind fun e => pure ({ mask := a t, body := a t * s + e } : Ciphertext d q) := by
  rw [PMF.pi_bind]
  refine congrArg _ (funext fun e => ?_)
  ext g
  simp only [PMF.pi_apply]
  by_cases h : g = fun t => { mask := a t, body := a t * s + e t }
  · subst h; simp [PMF.pure_apply]
  · have hne : ∃ t, g t ≠ { mask := a t, body := a t * s + e t } := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨t, ht⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [PMF.pure_apply, ht])]
    simp [PMF.pure_apply, h]

private theorem rlweBatchLaw_map_symm_at_secret {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    PMF.map (⇑rlweBatchEquivModuleLWE.symm)
        (PMF.pi fun _ : Fin n_samp =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            χ.bind fun e => pure { mask := a, body := a * s + e }) =
      (PMF.uniformOfFintype (Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q))).bind fun A =>
        (PMF.pi fun _ : Fin n_samp => PMF.map Negacyclic.coeffs χ).bind fun error =>
          pure (A, ModuleLWE.sample A (fun _ => s.coeffs) error) := by
  let aEquiv : (Fin n_samp → Negacyclic (ZMod q) d) ≃
      Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) :=
    { toFun := fun a t _ => (a t).coeffs
      invFun := fun A t => Negacyclic.ofCoeffs (A t 0)
      left_inv := fun a => by ext t i; rfl
      right_inv := fun A => by ext t j i; fin_cases j; rfl }
  have ha : (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map
      aEquiv = PMF.uniformOfFintype (Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q)) := by
    rw [PMF.pi_uniformOfFintype]
    exact PMF.uniformOfFintype_map_equiv aEquiv
  rw [← ha, PMF.bind_map]
  have hpi_outer :
      (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind
          (fun a => PMF.pi fun t : Fin n_samp =>
            χ.bind fun e => pure ({ mask := a t, body := a t * s + e } : Ciphertext d q)) =
        PMF.pi fun _ : Fin n_samp =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            χ.bind fun e => pure ({ mask := a, body := a * s + e } : Ciphertext d q) :=
    (PMF.pi_bind (fun _ : Fin n_samp => PMF.uniformOfFintype (Negacyclic (ZMod q) d))
      (fun _ a => χ.bind fun e =>
        pure ({ mask := a, body := a * s + e } : Ciphertext d q))).symm
  rw [← hpi_outer]
  simp_rw [← rlweBatch_error_pi_bind χ s]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.map_bind]
  simp only [PMF.pi_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun e => ?_)
  change PMF.map (⇑rlweBatchEquivModuleLWE.symm)
      (PMF.pure fun t => { mask := a t, body := a t * s + e t }) =
    PMF.pure (aEquiv a, ModuleLWE.sample (aEquiv a) (fun _ => s.coeffs) fun i => (e i).coeffs)
  rw [PMF.pure_map]
  congr 1
  ext t
  · rfl
  · simp only [ModuleLWE.sample, aEquiv, rlweBatchEquivModuleLWE]
    change (negacyclicMul (a t).coeffs s.coeffs + (e t).coeffs) _ =
      (moduleSISMap (fun t' _ => (a t').coeffs) (fun _ => s.coeffs) +
        fun i => (e i).coeffs) t _
    simp [moduleSISMap]

private theorem rlweRealBatchLaw_map_symm {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) :
    (rlweRealBatchLaw n_samp χ).map
        (rlweBatchEquivModuleLWE (d := d) (q := q) (n_samp := n_samp)).symm =
      ModuleLWE.sampleLaw (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q))
        (PMF.pi fun _ : Fin n_samp => χ.map Negacyclic.coeffs) := by
  let sEquiv : Negacyclic (ZMod q) d ≃ (Fin 1 → Fin d → ZMod q) :=
    { toFun := fun s _ => s.coeffs
      invFun := fun v => Negacyclic.ofCoeffs (v 0)
      left_inv := fun s => by ext; rfl
      right_inv := fun v => by ext i j; fin_cases i; rfl }
  have hsec : (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map sEquiv =
      PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q) :=
    PMF.uniformOfFintype_map_equiv sEquiv
  rw [rlweRealBatchLaw, PMF.map_bind, ← hsec]
  simp only [ModuleLWE.sampleLaw, rlweBatchLaw, rlweSampleLaw, PMF.monad_bind_eq_bind,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun s => ?_)
  simpa [sEquiv] using rlweBatchLaw_map_symm_at_secret χ s

private theorem rlweUniformBatchLaw_map_symm {d q n_samp : ℕ} [NeZero q] :
    (rlweUniformBatchLaw (d := d) (q := q) n_samp).map
        (rlweBatchEquivModuleLWE (d := d) (q := q) (n_samp := n_samp)).symm =
      PMF.uniformOfFintype
        (Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) × (Fin n_samp → Fin d → ZMod q)) := by
  let ctBatchEquiv : (Fin n_samp → Ciphertext d q) ≃
      Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) × (Fin n_samp → Fin d → ZMod q) :=
    rlweBatchEquivModuleLWE.symm
  have hprod : (rlweUniformBatchLaw (d := d) (q := q) n_samp) =
      PMF.uniformOfFintype (Fin n_samp → Ciphertext d q) := by
    rw [rlweUniformBatchLaw]
    have hunif : uniformCiphertext d q = PMF.uniformOfFintype (Ciphertext d q) := by
      let eqCt : Negacyclic (ZMod q) d × Negacyclic (ZMod q) d ≃ Ciphertext d q :=
        { toFun := fun p => ⟨p.1, p.2⟩
          invFun := fun c => (c.mask, c.body)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact PMF.uniformOfFintype_map_equiv eqCt
    simp_rw [hunif]
    exact PMF.pi_uniformOfFintype
  rw [hprod]
  exact PMF.uniformOfFintype_map_equiv ctBatchEquiv

/-- `rlweRealEnsemble` equals the rank-`1` `ModuleLWE.realEnsemble` for uniform secret and
coefficientwise noise `(χ κ).map Negacyclic.coeffs`. -/
theorem rlweRealEnsemble_eq_moduleLWE (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) (κ : ℕ) :
    rlweRealEnsemble n_samp d q χ κ =
      ModuleLWE.realEnsemble n_samp (fun _ => 1) d q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) κ := by
  rw [rlweRealEnsemble, ModuleLWE.realEnsemble, ← rlweRealBatchLaw_map_symm (χ κ), PMF.map_comp]
  rfl

/-- `rlweUniformEnsemble` equals the rank-`1` `ModuleLWE.uniformEnsemble`. -/
theorem rlweUniformEnsemble_eq_moduleLWE (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    rlweUniformEnsemble n_samp d q κ = ModuleLWE.uniformEnsemble n_samp (fun _ => 1) d q κ := by
  rw [rlweUniformEnsemble, ModuleLWE.uniformEnsemble, ← rlweUniformBatchLaw_map_symm, PMF.map_comp]
  rfl

/-- Asymptotic Decision-RLWE assumption on `n_samp κ` ciphertexts over `ℤ_{q κ}[X]/(X^{d κ} + 1)`
with noise law `χ κ`: `rlweRealEnsemble` and `rlweUniformEnsemble` are computationally
indistinguishable to uniform strict PPT distinguishers. -/
def DecisionRLWE (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) : Prop :=
  ComputationallyIndistinguishable (rlweRealEnsemble n_samp d q χ)
    (rlweUniformEnsemble n_samp d q)

/-- `DecisionRLWE` is equivalent to rank-`1` `DecisionModuleLWE`. -/
theorem decisionRLWE_iff_decisionModuleLWE (n_samp d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) :
    DecisionRLWE n_samp d q χ ↔
      DecisionModuleLWE n_samp (fun _ => 1) d q fun κ => (χ κ).map Negacyclic.coeffs := by
  rw [DecisionRLWE, decisionModuleLWE_iff_decisionModuleLWEWith,
    decisionModuleLWEWith_iff_encoded,
    show rlweRealEnsemble n_samp d q χ =
        ModuleLWE.realEnsemble n_samp (fun _ => 1) d q
          (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ)))
          (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) from
      funext (rlweRealEnsemble_eq_moduleLWE n_samp d q χ),
    show rlweUniformEnsemble n_samp d q =
        ModuleLWE.uniformEnsemble n_samp (fun _ => 1) d q from
      funext (rlweUniformEnsemble_eq_moduleLWE n_samp d q)]

/-- The word-level RLWE distinguishing advantage matches `rlweDecisionAdvantage` of the lifted
typed distinguisher. -/
theorem rlweDecisionAdvantage_ofWords_eq {n_samp d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (W : List Bool → ProbComp Bool) :
    rlweDecisionAdvantage n_samp χ (fun B => W (encodeRLWEBatch B)) =
      (distinguishingGame (rlweRealEnsemble (fun _ => n_samp) (fun _ => d) (fun _ => q)
          (fun _ => χ) 0) W).advantage
        (distinguishingGame (rlweUniformEnsemble (fun _ => n_samp) (fun _ => d) (fun _ => q) 0)
          W) := by
  simp only [rlweDecisionAdvantage, Game.advantage, distinguishingGame_eq_bind, rlweRealEnsemble,
    rlweUniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
  rfl

/-- Word-level Search-RLWE game with uniform secret `s : Negacyclic (ZMod q) d` and `n_samp`
encoded samples `encodeRLWEBatch P` from `rlweBatchLaw n_samp χ s`. -/
noncomputable def rlweSearchGame (d n_samp q : ℕ) [NeZero q] (χ : PMF (Negacyclic (ZMod q) d))
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let s ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let P ← rlweBatchLaw n_samp χ s
  let guessWord ← ProbComp.eval (adversary (encodeRLWEBatch P))
  return guessWord = PrimeLWE.encZModVec d q s.coeffs

/-- Asymptotic Search-RLWE assumption: every uniform strict PPT solver has negligible success
probability in `rlweSearchGame`. -/
def SearchRLWE (d n_samp q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) : Prop :=
  ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
    IsPPT encBits adversary →
      Negligible fun κ =>
        Game.succProbability (rlweSearchGame (d κ) (n_samp κ) (q κ) (χ κ) (adversary κ))

/-! ### Native Polynomial, CRT, Galois, and Batch Residue Operations -/

theorem rotMatrixResidues_polyResidues {d q : ℕ} [NeZero q] (a : Fin d → ZMod q) :
    rotMatrixResidues d q (polyResidues a) =
      List.ofFn fun i : Fin d => List.ofFn fun j : Fin d => (Cslib.rotMatrix a i j).val := by
  apply List.ext_getElem (by simp [rotMatrixResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [rotMatrixResidues] using hi
  apply List.ext_getElem (by simp [rotMatrixResidues]) fun j hj _ => ?_
  have hjd : j < d := by simpa [rotMatrixResidues] using hj
  simp only [rotMatrixResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Cslib.rotMatrix, Matrix.of_apply, polyResidues, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  by_cases hij : j ≤ i
  · have hlt : i - j < d := by omega
    simp [hij, hlt, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · have hlt : d + i - j < d := by omega
    simp only [hij, ↓reduceIte, ↓reduceDIte, hlt, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.neg_val]
    split_ifs with hz
    · simp [hz]
    · exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos q) (ZMod.val_pos.mpr hz))

private theorem flatten_ofFn_eq_of_bij {α : Type*} {n d : ℕ} (L : Fin n → List α)
    (hlen : ∀ t : Fin n, (L t).length = d) (g : Fin (n * d) → α)
    (hg : ∀ (t : Fin n) (r : Fin d),
      (L t)[r.val]'(by rw [hlen]; exact r.isLt) = g (finProdFinEquiv (t, r))) :
    (List.ofFn L).flatten = List.ofFn g := by
  have hlenFlat : (List.ofFn L).flatten.length = n * d := length_flatten_ofFn_const L hlen
  apply List.ext_getElem (by simpa using hlenFlat) fun c hc _ => ?_
  have hcn : c < n * d := by simpa [hlenFlat] using hc
  have hd0 : 0 < d := by
    by_contra hd
    simp only [not_lt, Nat.le_zero] at hd
    subst hd
    omega
  let t : Fin n := ⟨c / d, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let r : Fin d := ⟨c % d, Nat.mod_lt _ hd0⟩
  have hcr : c = r.val + d * t.val := by
    dsimp [t, r]
    rw [add_comm, Nat.div_add_mod]
  have hc_eq : (⟨c, hcn⟩ : Fin (n * d)) = finProdFinEquiv (t, r) := by
    ext
    simp [finProdFinEquiv_apply_val, hcr]
  have hlt_flat : r.val + d * t.val < (List.ofFn L).flatten.length := by simpa [← hcr] using hc
  have hget := getElem_flatten_ofFn_eq_len L hlen t r hlt_flat
  simp only [← hcr] at hget
  rw [hget, List.getElem_ofFn, hg t r, ← hc_eq]

private theorem flatten_map_rotMatrixResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    ((List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs).map
        (rotMatrixResidues d q)).flatten =
      List.ofFn fun p : Fin (n_samp * d) =>
        List.ofFn fun c : Fin (1 * d) =>
          (expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1 p c).val := by
  let L : Fin n_samp → List (List ℕ) :=
    fun t => rotMatrixResidues d q (polyResidues (B t).mask.coeffs)
  have hL : (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs).map
      (rotMatrixResidues d q) = List.ofFn L := by
    simp [L, List.map_ofFn, Function.comp_def]
  rw [hL]
  refine flatten_ofFn_eq_of_bij L (fun t => by simp [L, rotMatrixResidues]) _ fun t r => ?_
  simp only [L, rotMatrixResidues_polyResidues, List.getElem_ofFn]
  apply List.ext_getElem (by simp) fun s hs _ => ?_
  have hsd : s < 1 * d := by simpa using hs
  have hs_eq : (⟨s, hsd⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨s, by omega⟩) := by
    ext
    simp [finProdFinEquiv_apply_val]
  rw [List.getElem_ofFn, List.getElem_ofFn]
  have hexp : expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1
      (finProdFinEquiv (t, r)) ⟨s, hsd⟩ = Cslib.rotMatrix (B t).mask.coeffs r ⟨s, by omega⟩ := by
    rw [hs_eq, expandModuleMatrix_apply]
    rfl
  exact congrArg ZMod.val hexp.symm

private theorem flatten_polyVecResidues_body {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs).flatten =
      List.ofFn fun c : Fin (n_samp * d) =>
        (flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2 c).val := by
  refine flatten_ofFn_eq_of_bij (fun t => polyResidues (B t).body.coeffs)
    (fun _ => by simp [polyResidues]) _ fun t r => ?_
  simp only [polyResidues, List.getElem_ofFn]
  have hfl : flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2 (finProdFinEquiv (t, r)) =
      (B t).body.coeffs r := by
    rw [flattenPolyVec_apply]
    rfl
  exact congrArg ZMod.val hfl.symm

/-- `encodeRLWEBatchResidues` on canonical coefficient residue lists produces `encodeRLWEBatch`. -/
theorem encodeRLWEBatchResidues_polyResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    encodeRLWEBatchResidues d q
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs)
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) = encodeRLWEBatch B := by
  simp only [encodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample,
    ModuleSIS.encodeMatrix, SIS.encodeMatrix, flatten_map_rotMatrixResidues,
    flatten_polyVecResidues_body]

/-- `decodeRLWEBatchResidues` recovers the canonical mask and body residue lists of an encoded
RLWE batch. -/
theorem decodeRLWEBatchResidues_encodeRLWEBatch {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    decodeRLWEBatchResidues n_samp d (encodeRLWEBatch B) =
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs,
        List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) := by
  dsimp only [decodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample]
  rw [Decoder.decode_enc]
  have hA := ModuleLWE.entryResidues_encodeMatrix (rlweBatchEquivModuleLWE.symm B).1
  have hb := ModuleLWE.chunkResidues_flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2
  ext1
  · rw [hA, List.map_ofFn]
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    simp [polyVecResidues, rlweBatchEquivModuleLWE]
  · rw [hb]
    apply List.ext_getElem (by simp [polyVecResidues]) fun t ht _ => ?_
    simp [polyVecResidues, rlweBatchEquivModuleLWE]

private theorem take_drop_flatten_ofFn_const {α : Type*} {n d : ℕ} (L : Fin n → List α)
    (hlen : ∀ t : Fin n, (L t).length = d) (t : Fin n) :
    ((List.ofFn L).flatten.drop (t.val * d)).take d = L t := by
  have hflat_len : (List.ofFn L).flatten.length = n * d := length_flatten_ofFn_const L hlen
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hflat_len, hlen t]
    exact min_eq_left (Nat.le_sub_of_add_le
      (by rw [add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ t.isLt))
  · intro j hj _
    have hjd : j < d := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_left _ _)
    rw [List.getElem_take, List.getElem_drop]
    have hidx : t.val * d + j = j + d * t.val := by ring
    have hlt_flat : j + d * t.val < (List.ofFn L).flatten.length := by
      rw [hflat_len]
      calc j + d * t.val < d + d * t.val := Nat.add_lt_add_right hjd _
        _ = d * (t.val + 1) := by ring
        _ ≤ d * n := Nat.mul_le_mul_left _ t.isLt
        _ = n * d := mul_comm _ _
    have hget := getElem_flatten_ofFn_eq_len L hlen t ⟨j, hjd⟩ hlt_flat
    simp_rw [← hidx] at hget
    exact hget

theorem rlweTrialTransformResidues_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k) (g : ZMod q)
    (s' : Negacyclic (ZMod q) (2 ^ m)) (r : Fin n_samp → ZMod q)
    (u : Fin n_samp → Fin (2 ^ m) → ZMod q) (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    rlweTrialTransformResidues (2 ^ m) q ζ.val i₀.val k g.val
        (polyResidues s'.coeffs) (List.ofFn fun t => (r t).val)
        (List.ofFn fun t => polyResidues (u t)).flatten
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs) =
      encodeRLWEBatch fun t =>
        rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
  let d := 2 ^ m
  have hg' : ((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q : ℕ) =
      (g + negacyclicCRTEquiv ζ hprim s' i₀).val := by
    have heq :
        (((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q : ℕ) : ZMod q) =
        g + negacyclicCRTEquiv ζ hprim s' i₀ := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, natCast_crtEvalSlot ζ hprim s' i₀]
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q))] at hval
  have huSlice (t : Fin n_samp) :
      (((List.ofFn fun t' : Fin n_samp => polyResidues (u t')).flatten.drop (t.val * (2 ^ m))).take
          (2 ^ m)) =
        polyResidues (u t) :=
    take_drop_flatten_ofFn_const (fun t' => polyResidues (u t'))
      (fun _ => by simp [polyResidues]) t
  have hslot (ft : Fin n_samp) :
      rlweSlotShiftDetResidues d q ζ.val i₀.val
          ((g.val + crtEvalSlot d q ζ.val i₀.val (polyResidues s'.coeffs)) % q) (r ft).val
          (((List.ofFn fun t' => polyResidues (u t')).flatten.drop (ft.val * (2 ^ m))).take
            (2 ^ m))
          (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
            (galoisAutomorphResidues d q k (polyResidues (B ft).mask.coeffs))
            (galoisAutomorphResidues d q k (polyResidues (B ft).body.coeffs))).1
          (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
            (galoisAutomorphResidues d q k (polyResidues (B ft).mask.coeffs))
            (galoisAutomorphResidues d q k (polyResidues (B ft).body.coeffs))).2 =
        (polyResidues (rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (r ft) (u ft) (rlweRerandomize s' (Ciphertext.mapAut k hk (B ft)))).mask.coeffs,
          polyResidues (rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (r ft) (u ft) (rlweRerandomize s' (Ciphertext.mapAut k hk (B ft)))).body.coeffs) := by
    rw [hg', huSlice ft, galoisAutomorphResidues_polyResidues k hk,
      galoisAutomorphResidues_polyResidues k hk]
    change rlweSlotShiftDetResidues d q ζ.val i₀.val
        (g + negacyclicCRTEquiv ζ hprim s' i₀).val (r ft).val (polyResidues (u ft))
        (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).mask.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).body.coeffs)).1
        (rlweRerandomizeResidues d q (polyResidues s'.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).mask.coeffs)
          (polyResidues (Ciphertext.mapAut k hk (B ft)).body.coeffs)).2 = _
    rw [rlweRerandomizeResidues_eq, rlweSlotShiftDetResidues_eq]
  rw [rlweTrialTransformResidues]
  simp only [List.length_ofFn, ← encodeRLWEBatchResidues_polyResidues]
  congr 1 <;> apply List.ext_getElem (by simp) fun t ht _ => ?_
  · have htn : t < n_samp := by simpa using ht
    simpa [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, htn, Option.getD_some] using
      congrArg Prod.fst (hslot ⟨t, htn⟩)
  · have htn : t < n_samp := by simpa using ht
    simpa [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, htn, Option.getD_some] using
      congrArg Prod.snd (hslot ⟨t, htn⟩)

/-- Canonical equivalence indexing `(slot, guess, repetition, sample)` blocks into a flat batch
of size `rlweS2DSamples d q N n_samp`. -/
def rlweBlockEquiv (d q N n_samp : ℕ) :
    Fin d × Fin q × Fin N × Fin n_samp ≃ Fin (rlweS2DSamples d q N n_samp) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (finProdFinEquiv.prodCongr (Equiv.refl _)))).trans finProdFinEquiv)

theorem rlweBlockEquiv_val (d q N n_samp : ℕ)
    (j : Fin d) (g : Fin q) (rep : Fin N) (t : Fin n_samp) :
    (rlweBlockEquiv d q N n_samp (j, g, rep, t)).val =
      ((j.val * q + g.val) * N + rep.val) * n_samp + t.val := by
  change (t.val + n_samp * (rep.val + N * (g.val + q * j.val))) =
    ((j.val * q + g.val) * N + rep.val) * n_samp + t.val
  ring

/-- Slice of `List.ofFn f` corresponding to block `(j, g, rep)` under `rlweBlockEquiv`. -/
theorem slice_list_ofFn_rlweBlock {α : Type*} {d q N n_samp : ℕ}
    (f : Fin (rlweS2DSamples d q N n_samp) → α)
    (j : Fin d) (g : Fin q) (rep : Fin N) :
    ((List.ofFn f).drop (((j.val * q + g.val) * N + rep.val) * n_samp)).take n_samp =
      List.ofFn fun t : Fin n_samp => f (rlweBlockEquiv d q N n_samp (j, g, rep, t)) := by
  let idx : ℕ := (j.val * q + g.val) * N + rep.val
  have hidx_lt : idx < d * q * N := by
    have hlt := (finProdFinEquiv (finProdFinEquiv (j, g), rep)).isLt
    change rep.val + N * (g.val + q * j.val) < d * q * N at hlt
    have heq : idx = rep.val + N * (g.val + q * j.val) := by
      dsimp only [idx]; ring
    omega
  have hbound : idx * n_samp + n_samp ≤ rlweS2DSamples d q N n_samp := by
    calc idx * n_samp + n_samp = (idx + 1) * n_samp := by ring
      _ ≤ (d * q * N) * n_samp := Nat.mul_le_mul_right n_samp hidx_lt
      _ = rlweS2DSamples d q N n_samp := rfl
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbound)
  · intro t ht _
    simp only [List.length_take, List.length_drop, List.length_ofFn] at ht
    have ht_lt : t < n_samp := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    exact Fin.ext (rlweBlockEquiv_val d q N n_samp j g rep ⟨t, ht_lt⟩).symm

/-- Pushing `rlweBatchLaw` forward along `rlweBlockEquiv` factors into independent blocks. -/
theorem rlweBatchLaw_map_block {d q N n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    (rlweBatchLaw (rlweS2DSamples d q N n_samp) χ s).map
      (fun B j g rep t => B (rlweBlockEquiv d q N n_samp (j, g, rep, t))) =
    PMF.pi fun _ : Fin d => PMF.pi fun _ : Fin q =>
      PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s := by
  classical
  let e := rlweBlockEquiv d q N n_samp
  let B_of : (Fin d → Fin q → Fin N → Fin n_samp → Ciphertext d q) →
      Fin (rlweS2DSamples d q N n_samp) → Ciphertext d q :=
    fun f idx => let p := e.symm idx; f p.1 p.2.1 p.2.2.1 p.2.2.2
  ext f
  rw [PMF.map_apply, tsum_eq_single (B_of f)]
  · have heq : f = fun j g rep t => B_of f (e (j, g, rep, t)) := by
      funext j g rep t
      dsimp only [B_of]
      rw [e.symm_apply_apply]
    split_ifs with h
    · simp only [rlweBatchLaw, PMF.pi_apply]
      rw [← Equiv.prod_comp e]
      simp_rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun g _ =>
        Finset.prod_congr rfl fun rep _ => Finset.prod_congr rfl fun t _ => ?_
      dsimp only [B_of]
      rw [e.symm_apply_apply]
    · exact absurd heq h
  · intro B hB
    have hne : f ≠ fun j g rep t => B (e (j, g, rep, t)) := by
      intro h
      apply hB
      funext idx
      dsimp only [B_of]
      rw [h]
      dsimp only
      rw [e.apply_symm_apply]
    split_ifs with h
    · exact absurd h hne
    · rfl


end Cslib.Crypto.RLWE
