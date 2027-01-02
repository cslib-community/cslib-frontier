/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Bilinear Extraction and Nonzero PoP-Oracle Coupling for Salted PoP-BLS

Internal helper module supplying:

1. `extract_cdh_of_pop_verify`: exact bilinear cancellation recovering `sk * y` from a valid
   multi-signature and cosigner PoPs when `H_pop(a, pk) = rPop pk * y` with `rPop pk in F*`.
2. `popDistReal` / `popDistNZ` / `isInrCost` and `runWith_answer_distReal_le_distNZ`: replacing
   uniform `G0` draws on PoP queries `Sum.inr pk` with uniform nonzero `G0 \ {0}` draws incurs at
   most `K / |G0|` additive loss.
3. `map_units_smul_eq_popDistNZ` and `map_smul_eq_uniform`: exact bijection identities for `hg0`
   and `y != 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Bilinear PoP Extraction -/

section BilinearExtract

variable {F G₀ G₁ Gₜ : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem pair_sumPopInv_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (rPop : G₁ → Fˣ) (y : G₀) (pops : G₁ → G₀) :
    ∀ pks : List G₁,
      (∀ pk ∈ pks, pair (pops pk) g₁ = pair ((rPop pk : F) • y) pk) →
      pair (sumPopInv rPop pops pks) g₁ = pair y pks.sum
  | [], _ => by simp [sumPopInv]
  | pk :: rest, h => by
    simp only [sumPopInv, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    have hhd : pair (((rPop pk : F)⁻¹) • pops pk) g₁ = pair y pk := by
      rw [map_smul, LinearMap.smul_apply, h pk List.mem_cons_self, map_smul, LinearMap.smul_apply,
        ← mul_smul, inv_mul_cancel₀ (rPop pk).ne_zero, one_smul]
    rw [hhd]
    exact congrArg (pair y pk + ·)
      (pair_sumPopInv_eq rPop y pops rest fun p hp => h p (List.mem_cons_of_mem pk hp))

/-- Exact bilinear extraction: when `H_sig(a, m*) = y` and `H_pop(a, pk) = rPop pk * y` with
`rPop pk in F*` for all `pk in signers.erase (sk * g1)`, subtracting `sumPopInv` from any valid
multi-signature recovers `sk * y` (even when `signers.sum = 0`). -/
public theorem extract_cdh_of_pop_verify [DecidableEq G₁]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : F) (y : G₀) (signers : List G₁) (sigElem : G₀)
    (rPop : G₁ → Fˣ) (pops : G₁ → G₀)
    (hmem : sk • g₁ ∈ signers)
    (hsig : pair sigElem g₁ = pair y signers.sum)
    (hpops : ∀ pk ∈ signers.erase (sk • g₁), pair (pops pk) g₁ = pair ((rPop pk : F) • y) pk) :
    sigElem - sumPopInv rPop pops (signers.erase (sk • g₁)) = sk • y := by
  refine hpair ?_
  have hsum : signers.sum = sk • g₁ + (signers.erase (sk • g₁)).sum := by
    rw [(List.perm_cons_erase hmem).sum_eq, List.sum_cons]
  dsimp only
  rw [map_sub, LinearMap.sub_apply, hsig, hsum, map_add,
    pair_sumPopInv_eq rPop y pops (signers.erase (sk • g₁)) hpops, add_sub_cancel_right,
    map_smul, map_smul, LinearMap.smul_apply]

end BilinearExtract

/-! ### Nonzero Random-Oracle Draw Coupling and Scalar-Map Identities -/

section NonZeroOracle

/-- Cost assigning `1` to cosigner PoP queries `Sum.inr pk` and `0` to message queries. -/
@[expose] public def isInrCost {M G₁ : Type} : M ⊕ G₁ → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Uniform `G0` sampling distribution on every coordinate of `M + G1`. -/
@[expose] public noncomputable def popDistReal (M G₁ G₀ : Type) [Fintype G₀] [Nonempty G₀] :
    M ⊕ G₁ → PMF G₀ :=
  fun _ => PMF.uniformOfFintype G₀

/-- Uniform on `G0` for message queries and uniform on `G0 \ {0}` for PoP queries (when
`|G0| > 1`). -/
@[expose] public noncomputable def popDistNZ (M G₁ G₀ : Type) [Fintype G₀] [Nonempty G₀]
    [DecidableEq G₀] [Zero G₀] : M ⊕ G₁ → PMF G₀
  | .inl _ => PMF.uniformOfFintype G₀
  | .inr _ =>
    if h : ∃ g : G₀, g ≠ 0 then
      haveI : Nonempty {g : G₀ // g ≠ 0} := ⟨⟨h.choose, h.choose_spec⟩⟩
      (PMF.uniformOfFintype {g : G₀ // g ≠ 0}).map Subtype.val
    else PMF.uniformOfFintype G₀

/-- Under bijective `k |-> k * g0`, pushing uniform `F` forward gives uniform `G0`. -/
public theorem map_smul_eq_uniform {F G₀ : Type} [Field F] [Fintype F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [Nonempty G₀]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) :
    (PMF.uniformOfFintype F).map (fun k : F => k • g₀) = PMF.uniformOfFintype G₀ :=
  Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (fun k : F => k • g₀) hg₀)

/-- Under bijective `k |-> k * g0` and `y != 0`, pushing uniform `F*` forward via `r |-> r * y`
gives `popDistNZ (.inr pk)`. -/
public theorem map_units_smul_eq_popDistNZ {F G₀ M G₁ : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0) (pk : G₁) :
    (PMF.uniformOfFintype Fˣ).map (fun r : Fˣ => (r : F) • y) = popDistNZ M G₁ G₀ (.inr pk) := by
  have hex : ∃ g : G₀, g ≠ 0 := ⟨y, hy⟩
  have : Nonempty {g : G₀ // g ≠ 0} := ⟨⟨y, hy⟩⟩
  have hybij : Function.Bijective fun k : F => k • y := by
    obtain ⟨c, rfl⟩ := hg₀.2 y
    have hc : c ≠ 0 := fun h => hy (by simp [h])
    have heq : (fun k : F => k • (c • g₀)) = (fun k : F => (k * c) • g₀) := by
      funext k
      rw [mul_smul]
    rw [heq]
    exact hg₀.comp (Equiv.mulRight₀ c hc).bijective
  let e : Fˣ ≃ {g : G₀ // g ≠ 0} :=
    Equiv.ofBijective (fun r : Fˣ => ⟨(r : F) • y, smul_ne_zero r.ne_zero hy⟩)
      ⟨fun r₁ r₂ h => Units.ext (hybij.1 (congrArg Subtype.val h)), fun ⟨g, hg⟩ => by
        obtain ⟨k, hk⟩ := hybij.2 g
        have hkne : k ≠ 0 := fun h => hg (by simp [← hk, h])
        exact ⟨Units.mk0 k hkne, Subtype.ext hk⟩⟩
  have hmap := Probability.PMF.uniformOfFintype_map_equiv e
  simp only [popDistNZ, dite_eq_left hex, ← hmap, PMF.map_comp, Function.comp_def, e]
  rfl

private theorem distReal_apply_le_distNZ {M G₁ G₀ : Type} [Fintype G₀] [Nonempty G₀]
    [DecidableEq G₀] [Zero G₀] (pk : G₁) {v : G₀} (hv : v ≠ 0) :
    popDistReal M G₁ G₀ (.inr pk) v ≤ popDistNZ M G₁ G₀ (.inr pk) v := by
  have hex : ∃ g : G₀, g ≠ 0 := ⟨v, hv⟩
  have : Nonempty {g : G₀ // g ≠ 0} := ⟨⟨v, hv⟩⟩
  have hcard : Fintype.card {g : G₀ // g ≠ 0} = Fintype.card G₀ - 1 := by
    rw [Fintype.card_subtype_compl, show Fintype.card {g : G₀ // g = 0} = 1 from by simp]
  have hne : popDistNZ M G₁ G₀ (.inr pk) v = (Fintype.card {g : G₀ // g ≠ 0} : ENNReal)⁻¹ := by
    simp only [popDistNZ, dite_eq_left hex, PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [tsum_eq_single ⟨v, hv⟩]
    · simp
    · intro u hu
      have : v ≠ u.val := fun h => hu (Subtype.ext h.symm)
      simp [this]
  rw [popDistReal, PMF.uniformOfFintype_apply, hne]
  refine ENNReal.inv_le_inv.mpr ?_
  rw [hcard]
  exact_mod_cast Nat.sub_le (Fintype.card G₀) 1

private theorem answer_distReal_step_le {M G₁ G₀ : Type} [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [Zero G₀]
    (hG : 1 < Fintype.card G₀) (pk : G₁) (c : RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀))
    (K : ℕ) (f₁ f₂ : G₀ → RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀) → ENNReal)
    (hf1 : ∀ v c', f₁ v c' ≤ 1)
    (hih : ∀ v, f₁ v (Function.update c (.inr pk) (some v)) ≤
      (K : ENNReal) / (Fintype.card G₀ : ENNReal) +
      f₂ v (Function.update c (.inr pk) (some v))) :
    ∑' v : G₀, popDistReal M G₁ G₀ (.inr pk) v * f₁ v (Function.update c (.inr pk) (some v)) ≤
      ((K + 1 : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) +
      ∑' v : G₀, popDistNZ M G₁ G₀ (.inr pk) v * f₂ v (Function.update c (.inr pk) (some v)) := by
  have hzero : popDistNZ M G₁ G₀ (.inr pk) 0 = 0 := by
    have hex : ∃ g : G₀, g ≠ 0 := by
      have := Fintype.one_lt_card_iff_nontrivial.mp hG
      exact exists_ne 0
    have : Nonempty {g : G₀ // g ≠ 0} := ⟨⟨hex.choose, hex.choose_spec⟩⟩
    simp only [popDistNZ, dite_eq_left hex, PMF.map_apply, PMF.uniformOfFintype_apply]
    exact tsum_eq_zero_iff.mpr fun a => ite_eq_right (Ne.symm a.property)
  calc ∑' v : G₀, popDistReal M G₁ G₀ (.inr pk) v * f₁ v (Function.update c (.inr pk) (some v))
      ≤ ∑' v : G₀, ((if v = 0 then (Fintype.card G₀ : ENNReal)⁻¹ else 0) +
          popDistReal M G₁ G₀ (.inr pk) v * ((K : ENNReal) / (Fintype.card G₀ : ENNReal)) +
          popDistNZ M G₁ G₀ (.inr pk) v * f₂ v (Function.update c (.inr pk) (some v))) := by
        refine tsum_le_tsum fun v => ?_
        by_cases hv : v = 0
        · subst hv
          rw [ite_eq_left rfl, popDistReal, PMF.uniformOfFintype_apply, hzero, zero_mul, add_zero]
          exact (mul_le_of_le_one_right zero_le (hf1 0 _)).trans le_self_add
        · rw [ite_eq_right hv, zero_add]
          calc popDistReal M G₁ G₀ (.inr pk) v * f₁ v _
              ≤ popDistReal M G₁ G₀ (.inr pk) v *
                  ((K : ENNReal) / (Fintype.card G₀ : ENNReal) + f₂ v _) :=
                mul_le_mul_of_nonneg_left (hih v) zero_le
            _ = popDistReal M G₁ G₀ (.inr pk) v * ((K : ENNReal) / (Fintype.card G₀ : ENNReal)) +
                  popDistReal M G₁ G₀ (.inr pk) v * f₂ v _ := mul_add _ _ _
            _ ≤ _ := add_le_add_right
                (mul_le_mul_of_nonneg_right (distReal_apply_le_distNZ pk hv) zero_le) _
    _ = ((K + 1 : ℕ) : ENNReal) / (Fintype.card G₀ : ENNReal) +
          ∑' v : G₀, popDistNZ M G₁ G₀ (.inr pk) v *
            f₂ v (Function.update c (.inr pk) (some v)) := by
        rw [tsum_add, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right,
          PMF.tsum_coe, one_mul, div_eq_mul_inv, div_eq_mul_inv]
        push_cast
        ring

private theorem step_sample_eq {M G₁ G₀ : Type} [DecidableEq M] [DecidableEq G₁]
    (dist : M ⊕ G₁ → PMF G₀) (n : ℕ)
    (cont : unifSpec n → ProbOracleComp (fun _ : M ⊕ G₁ => G₀) Bool)
    (c : RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀)) :
    ((ProbOracleComp.runWith (RandomOracle.answer dist)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) c).map Prod.fst) true =
      ∑' a : Fin (n + 1), ProbComp.unifOracle n a *
        ((ProbOracleComp.runWith (RandomOracle.answer dist) (cont a) c).map Prod.fst) true := by
  rw [runWith_freeMBind, ProbOracleComp.runWith, OracleComp.runWith_query]
  simp only [ProbComp.unifOracle, PMF.map_bind, PMF.bind_map, PMF.bind_apply, Function.comp_def]

private theorem step_query_eq {M G₁ G₀ : Type} [DecidableEq M] [DecidableEq G₁]
    (dist : M ⊕ G₁ → PMF G₀) (x : M ⊕ G₁) (cont : G₀ → ProbOracleComp (fun _ : M ⊕ G₁ => G₀) Bool)
    (c : RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀)) :
    ((ProbOracleComp.runWith (RandomOracle.answer dist)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont) c).map Prod.fst) true =
      ((RandomOracle.answer dist x c).bind fun r =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) (cont r.1) r.2).map Prod.fst) true := by
  rw [runWith_freeMBind, ProbOracleComp.runWith, OracleComp.runWith_query, PMF.map_bind]

private theorem tsum_mul_le_add_const {α : Type*} (p : PMF α) (f g : α → ENNReal) (c : ENNReal)
    (h : ∀ a, f a ≤ c + g a) :
    ∑' a, p a * f a ≤ c + ∑' a, p a * g a :=
  (tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le).trans_eq (by
    simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- Express `(μ.map Prod.fst) true` as an expectation of `if q.1 then 1 else 0`. -/
public theorem map_fst_true_eq_tsum_ite {α : Type} (μ : PMF (Bool × α)) :
    (μ.map Prod.fst) true = ∑' q, μ q * (if q.1 then 1 else 0) := by
  rw [PMF.map_apply]
  exact tsum_congr fun q => by cases q.1 <;> simp

/-- Express `(μ.map Prod.fst) true` as an expectation of `q.1.toNat`. -/
public theorem map_fst_true_eq_tsum_toNat {α : Type} (μ : PMF (Bool × α)) :
    (μ.map Prod.fst) true = ∑' q, μ q * (q.1.toNat : ENNReal) := by
  rw [map_fst_true_eq_tsum_ite]
  exact tsum_congr fun q => by cases q.1 <;> simp

/-- Recover `planted = some (m, y)` from `planted.map Prod.fst = some m` and a value invariant. -/
public theorem planted_map_fst_iff {M G₀ : Type} {planted : Option (M × G₀)} {m : M} {y : G₀}
    (hpy : ∀ x w, planted = some (x, w) → w = y) :
    planted.map Prod.fst = some m ↔ planted = some (m, y) := by
  constructor
  · intro hm
    cases hp : planted with
    | none => simp [hp] at hm
    | some p =>
      have h1 : p.1 = m := by simpa [hp] using hm
      have h2 : p.2 = y := hpy p.1 p.2 hp
      cases p
      simp_all
  · intro hs
    rw [hs]
    rfl

/-- Replacing uniform `G0` draws on PoP queries `Sum.inr pk` with `popDistNZ` incurs at most
`K / |G0|` additive loss for any program making at most `K` PoP queries. -/
public theorem runWith_answer_distReal_le_distNZ {M G₁ G₀ : Type}
    [Fintype G₀] [Nonempty G₀] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [Zero G₀]
    (hG : 1 < Fintype.card G₀) :
    ∀ {K : ℕ} (p : ProbOracleComp (fun _ : M ⊕ G₁ => G₀) Bool)
      (_ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (isInrCost (M := M) (G₁ := G₁))) p K)
      (c : RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀)),
      ((ProbOracleComp.runWith (RandomOracle.answer (popDistReal M G₁ G₀)) p c).map Prod.fst) true ≤
        (K : ENNReal) / (Fintype.card G₀ : ENNReal) +
        ((ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀)) p c).map Prod.fst) true
  | K, p, hp, c => by
    induction p using OracleComp.induction generalizing K c with
    | pure b =>
      simp only [runWith_pure, PMF.pure_map]
      exact le_add_of_nonneg_left zero_le
    | query_bind q cont ih =>
      obtain ⟨hqK, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
      rcases q with n | x
      · rw [step_sample_eq (popDistReal M G₁ G₀), step_sample_eq (popDistNZ M G₁ G₀)]
        exact tsum_mul_le_add_const _ _ _ _ fun a =>
          ih a K (by simpa only [PFunctor.FreeM.pure_bind, Sum.elim_inl, Nat.sub_zero]
            using hcont a) c
      · rw [step_query_eq (popDistReal M G₁ G₀), step_query_eq (popDistNZ M G₁ G₀)]
        rcases x with m | pk
        · cases hc : c (.inl m) with
          | some v =>
            simp only [RandomOracle.answer, hc, PMF.pure_bind]
            exact ih v K
              (by simpa only [PFunctor.FreeM.pure_bind, Sum.elim_inr, isInrCost, Nat.sub_zero]
                using hcont v) c
          | none =>
            simp only [RandomOracle.answer, hc, PMF.bind_map, PMF.bind_apply, Function.comp_def,
              popDistReal, popDistNZ]
            exact tsum_mul_le_add_const _ _ _ _ fun v =>
              ih v K (by simpa only [PFunctor.FreeM.pure_bind, Sum.elim_inr, isInrCost,
                Nat.sub_zero] using hcont v) _
        · have hKpos : 1 ≤ K := by simpa only [Sum.elim_inr, isInrCost] using hqK
          cases hc : c (.inr pk) with
          | some v =>
            simp only [RandomOracle.answer, hc, PMF.pure_bind]
            exact (ih v (K - 1)
              (by simpa only [PFunctor.FreeM.pure_bind, Sum.elim_inr, isInrCost]
                using hcont v) c).trans
              (add_le_add_left (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.sub_le K 1)) _) _)
          | none =>
            simp only [RandomOracle.answer, hc, PMF.bind_map, PMF.bind_apply, Function.comp_def]
            have h := answer_distReal_step_le hG pk c (K - 1)
              (fun v c' => ((ProbOracleComp.runWith (RandomOracle.answer (popDistReal M G₁ G₀))
                (cont v) c').map Prod.fst) true)
              (fun v c' => ((ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀))
                (cont v) c').map Prod.fst) true)
              (fun _ _ => PMF.coe_le_one _ _)
              fun v => ih v (K - 1)
                (by simpa only [PFunctor.FreeM.pure_bind, Sum.elim_inr, isInrCost]
                  using hcont v) _
            simpa only [Nat.sub_add_cancel hKpos] using h

end NonZeroOracle

end Cslib.Crypto.AIROM.SaltedBLSPoP
