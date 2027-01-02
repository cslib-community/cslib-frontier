/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Oracle-Split Bridge Between `ResumpDomain` and `SaltedAEDomain`

This module splits the session-resumption oracle domain `ResumpDomain Salt K N RNonce n` into
the AEAD domain `SaltedAEDomain Salt K N n` and the resumption-key domain
`ResKdfDomain Salt RNonce n = Salt × BitString n × (RNonce × RNonce)`, transports
`BitFixingOracle` and `uniformOracle` across the sum decomposition (`toPMF_split_eq`,
`uniformOracle_split_eq`), provides stateless simulation handlers (`aeSimHandler`, `resSimHandler`)
via `ProbOracleComp.simulate`, and adapts `ResumpOnline` adversaries to `SaltedAEOnline`
(`toAEResumpOnline`, `isQueryBounded_toAEResumpOnline`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSessionResump.ResKdfDomain`: resumption key-derivation oracle domain.
* `Cslib.Crypto.AIROM.SaltedSessionResump.resumpDomEquiv`: domain equivalence into
  `SaltedAEDomain ⊕ ResKdfDomain`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.splitAE`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.splitRes`: `BitFixingOracle` projections.
* `Cslib.Crypto.AIROM.SaltedSessionResump.combineOracle`: recombines plain `SaltedAEDomain` and
  `ResKdfDomain` oracle functions into an oracle function on `ResumpDomain`.
* `Cslib.Crypto.AIROM.SaltedSessionResump.aeSimHandler`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.resSimHandler`: single-branch oracle handlers.
* `Cslib.Crypto.AIROM.SaltedSessionResump.ticketToAE`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketOfAE`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.ticketEquivAE`: ticket/ciphertext conversions.
* `Cslib.Crypto.AIROM.SaltedSessionResump.ARState`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.aeStepFrom`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.toAEResumpOnline`: `ResumpOnline` to `SaltedAEOnline`
  adapter (using `lookupTicket` from `Defs`).

## Main results

* `Cslib.Crypto.AIROM.SaltedSessionResump.toPMF_split_eq`,
  `Cslib.Crypto.AIROM.SaltedSessionResump.uniformOracle_split_eq`: independent oracle splitting.
* `Cslib.Crypto.AIROM.SaltedSessionResump.isQueryBounded_toAEResumpOnline`: query-bound
  preservation for the `SaltedAEOnline` adapter.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-- Resumption key-derivation oracle domain `Salt × BitString n × (RNonce × RNonce)`. -/
public abbrev ResKdfDomain (Salt RNonce : Type) (n : ℕ) : Type :=
  Salt × BitString n × (RNonce × RNonce)

/-- Equivalence decomposing `ResumpDomain` into `SaltedAEDomain` and `ResKdfDomain`. -/
@[expose] public def resumpDomEquiv {Salt K N RNonce : Type} {n : ℕ} :
    ResumpDomain Salt K N RNonce n ≃ SaltedAEDomain Salt K N n ⊕ ResKdfDomain Salt RNonce n where
  toFun
    | (a, .ticketPad k_s r) => .inl (a, k_s, .inl r)
    | (a, .ticketTag k_s r c) => .inl (a, k_s, .inr (r, c))
    | (a, .tagRes rms n_c n_s) => .inr (a, rms, (n_c, n_s))
  invFun
    | .inl (a, k_s, .inl r) => (a, .ticketPad k_s r)
    | .inl (a, k_s, .inr (r, c)) => (a, .ticketTag k_s r c)
    | .inr (a, rms, (n_c, n_s)) => (a, .tagRes rms n_c n_s)
  left_inv
    | (_, .ticketPad _ _) => rfl
    | (_, .ticketTag _ _ _) => rfl
    | (_, .tagRes _ _ _) => rfl
  right_inv
    | .inl (_, _, .inl _) => rfl
    | .inl (_, _, .inr (_, _)) => rfl
    | .inr (_, _, (_, _)) => rfl

/-- Project a `P`-bit-fixing oracle on `ResumpDomain` onto `SaltedAEDomain`. -/
@[expose] public def splitAE {Salt K N RNonce : Type} {n P : ℕ} [Fintype K] [Fintype N]
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [DecidableEq N]
    [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P) :
    BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P where
  fixed := Finset.univ.filter fun x => resumpDomEquiv.symm (.inl x) ∈ O.fixed
  card_le := by
    refine (Finset.card_le_card_of_injOn (fun x => resumpDomEquiv.symm (.inl x)) ?_ ?_).trans
      O.card_le
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact Sum.inl_injective (resumpDomEquiv.symm.injective h)
  vals x := O.vals (resumpDomEquiv.symm (.inl x))

/-- Project a `P`-bit-fixing oracle on `ResumpDomain` onto `ResKdfDomain`. -/
@[expose] public def splitRes {Salt K N RNonce : Type} {n P : ℕ}
    [Fintype RNonce] [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [DecidableEq N]
    [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P) :
    BitFixingOracle (ResKdfDomain Salt RNonce n) (BitString n) P where
  fixed := Finset.univ.filter fun y => resumpDomEquiv.symm (.inr y) ∈ O.fixed
  card_le := by
    refine (Finset.card_le_card_of_injOn (fun y => resumpDomEquiv.symm (.inr y)) ?_ ?_).trans
      O.card_le
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h
      exact Sum.inr_injective (resumpDomEquiv.symm.injective h)
  vals y := O.vals (resumpDomEquiv.symm (.inr y))

/-- Recombine `SaltedAEDomain` and `ResKdfDomain` oracles into an oracle on `ResumpDomain`. -/
@[expose] public def combineOracle {Salt K N RNonce : Type} {n : ℕ}
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) :
    ResumpDomain Salt K N RNonce n → BitString n :=
  fun d => Sum.elim H_ae H_res (resumpDomEquiv d)

private theorem card_splitAE_add_splitRes {Salt K N RNonce : Type} {n P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype RNonce] [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P) :
    O.fixed.card = (splitAE O).fixed.card + (splitRes O).fixed.card := by
  have hbij : O.fixed.card = ((splitAE O).fixed.disjSum (splitRes O).fixed).card :=
    Finset.card_bij (fun d _ => resumpDomEquiv d)
      (fun d hd => by
        cases h : resumpDomEquiv d with
        | inl x =>
          have hdx : resumpDomEquiv.symm (.inl x) = d := h ▸ resumpDomEquiv.symm_apply_apply d
          simpa [splitAE, Finset.mem_disjSum, hdx] using hd
        | inr y =>
          have hdy : resumpDomEquiv.symm (.inr y) = d := h ▸ resumpDomEquiv.symm_apply_apply d
          simpa [splitRes, Finset.mem_disjSum, hdy] using hd)
      (fun _ _ _ _ h => resumpDomEquiv.injective h)
      (fun s hs => ⟨resumpDomEquiv.symm s, by cases s <;> simpa [splitAE, splitRes] using hs,
        resumpDomEquiv.apply_symm_apply s⟩)
  simpa [Finset.card_disjSum] using hbij

private theorem toPMF_split_toReal {Salt K N RNonce : Type} {n P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype RNonce] [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (H : ResumpDomain Salt K N RNonce n → BitString n) :
    (O.toPMF H).toReal =
      ((splitAE O).toPMF (fun x => H (resumpDomEquiv.symm (.inl x))) *
        (splitRes O).toPMF (fun y => H (resumpDomEquiv.symm (.inr y)))).toReal := by
  classical
  rw [ENNReal.toReal_mul, toPMF_apply_eq, toPMF_apply_eq, toPMF_apply_eq]
  have hfix : (∀ d ∈ O.fixed, H d = O.vals d) ↔
      (∀ x ∈ (splitAE O).fixed, H (resumpDomEquiv.symm (.inl x)) = (splitAE O).vals x) ∧
        (∀ y ∈ (splitRes O).fixed, H (resumpDomEquiv.symm (.inr y)) = (splitRes O).vals y) := by
    refine ⟨fun h => ⟨fun x hx => h _ (Finset.mem_filter.mp hx).2,
        fun y hy => h _ (Finset.mem_filter.mp hy).2⟩, fun ⟨h1, h2⟩ d hd => ?_⟩
    cases h : resumpDomEquiv d with
    | inl x =>
      have hd' : resumpDomEquiv.symm (.inl x) = d := h ▸ resumpDomEquiv.symm_apply_apply d
      simpa [splitAE, hd'] using h1 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd' ▸ hd⟩)
    | inr y =>
      have hd' : resumpDomEquiv.symm (.inr y) = d := h ▸ resumpDomEquiv.symm_apply_apply d
      simpa [splitRes, hd'] using h2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd' ▸ hd⟩)
  have hcard_fix := card_splitAE_add_splitRes O
  have hcard_dom : Fintype.card (ResumpDomain Salt K N RNonce n) =
      Fintype.card (SaltedAEDomain Salt K N n) + Fintype.card (ResKdfDomain Salt RNonce n) := by
    simpa [Fintype.card_sum] using Fintype.card_congr (@resumpDomEquiv Salt K N RNonce n)
  have ha : (splitAE O).fixed.card ≤ Fintype.card (SaltedAEDomain Salt K N n) :=
    Finset.card_le_univ _
  have hr : (splitRes O).fixed.card ≤ Fintype.card (ResKdfDomain Salt RNonce n) :=
    Finset.card_le_univ _
  by_cases h0 : ∀ d ∈ O.fixed, H d = O.vals d
  · obtain ⟨h1, h2⟩ := hfix.mp h0
    simp only [ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    rw [show Fintype.card (ResumpDomain Salt K N RNonce n) - O.fixed.card =
        (Fintype.card (SaltedAEDomain Salt K N n) - (splitAE O).fixed.card) +
          (Fintype.card (ResKdfDomain Salt RNonce n) - (splitRes O).fixed.card) by omega,
      pow_add, ← div_div, div_eq_mul_one_div]
  · simp only [ite_eq_right h0]
    by_cases h1 : ∀ x ∈ (splitAE O).fixed,
        H (resumpDomEquiv.symm (.inl x)) = (splitAE O).vals x
    · have h2 : ¬ ∀ y ∈ (splitRes O).fixed,
          H (resumpDomEquiv.symm (.inr y)) = (splitRes O).vals y :=
        fun h => h0 (hfix.mpr ⟨h1, h⟩)
      simp only [ite_eq_right h2, mul_zero]
    · simp only [ite_eq_right h1, zero_mul]

/-- `O.toPMF` factors as the independent product of `(splitAE O).toPMF` and `(splitRes O).toPMF`. -/
public theorem toPMF_split_eq {Salt K N RNonce : Type} {n P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype RNonce] [DecidableEq RNonce]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P) :
    O.toPMF = (splitAE O).toPMF.bind fun H_ae =>
      (splitRes O).toPMF.map fun H_res => combineOracle H_ae H_res := by
  classical
  ext H
  let H₁ : SaltedAEDomain Salt K N n → BitString n := fun x => H (resumpDomEquiv.symm (.inl x))
  let H₂ : ResKdfDomain Salt RNonce n → BitString n := fun y => H (resumpDomEquiv.symm (.inr y))
  have heq (H₁' H₂') : combineOracle H₁' H₂' = H ↔ H₁' = H₁ ∧ H₂' = H₂ :=
    ⟨fun h =>
      ⟨funext fun x => by
        have hx := congrFun h (resumpDomEquiv.symm (.inl x))
        simpa [combineOracle, H₁] using hx,
       funext fun y => by
        have hy := congrFun h (resumpDomEquiv.symm (.inr y))
        simpa [combineOracle, H₂] using hy⟩,
     fun ⟨h1, h2⟩ => funext fun d => by
      subst h1; subst h2
      change Sum.elim H₁ H₂ (resumpDomEquiv d) = H d
      cases h : resumpDomEquiv d <;> simp [H₁, H₂, h ▸ resumpDomEquiv.symm_apply_apply d]⟩
  have hcomb : combineOracle H₁ H₂ = H := (heq H₁ H₂).mpr ⟨rfl, rfl⟩
  rw [PMF.bind_apply, tsum_eq_single H₁]
  · rw [PMF.map_apply, tsum_eq_single H₂]
    · simp only [hcomb, ↓reduceIte]
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
        (toPMF_split_toReal O H)
    · exact fun H₂' hne => ite_eq_right fun h => hne ((heq H₁ H₂').mp h.symm).2
  · intro H₁' hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    exact fun H₂' => ite_eq_right fun h => hne ((heq H₁' H₂').mp h.symm).1

/-- `uniformOracle` on `ResumpDomain` factors as the independent product of uniform oracles on
`SaltedAEDomain` and `ResKdfDomain`. -/
public theorem uniformOracle_split_eq {Salt K N RNonce : Type} {n : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype RNonce] [DecidableEq RNonce] :
    uniformOracle (ResumpDomain Salt K N RNonce n) (BitString n) =
      (uniformOracle (SaltedAEDomain Salt K N n) (BitString n)).bind fun H_ae =>
        (uniformOracle (ResKdfDomain Salt RNonce n) (BitString n)).map
          fun H_res => combineOracle H_ae H_res := by
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  have h1 : (splitAE O0).fixed = ∅ := by
    ext x
    simp [splitAE, O0]
  have h2 : (splitRes O0).fixed = ∅ := by
    ext y
    simp [splitRes, O0]
  have h0 := toPMF_split_eq O0
  rwa [toPMF_emptyOracle O0 rfl, toPMF_emptyOracle (splitAE O0) h1,
    toPMF_emptyOracle (splitRes O0) h2] at h0

/-- Stateless handler forwarding AEAD queries to `SaltedAEDomain` and answering `.tagRes` queries
from a fixed `H_res`. -/
@[expose] public def aeSimHandler {Salt K N RNonce : Type} {n : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (d : ResumpDomain Salt K N RNonce n) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) (BitString n) :=
  match resumpDomEquiv d with
  | .inl x => ProbOracleComp.query x
  | .inr y => pure (H_res y)

/-- `aeSimHandler` makes at most `1` outer oracle query per call. -/
public theorem isQueryBounded_aeSimHandler {Salt K N RNonce : Type} {n : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (d : ResumpDomain Salt K N RNonce n) :
    (aeSimHandler (K := K) (N := N) H_res d).IsQueryBounded 1 := by
  unfold aeSimHandler
  cases resumpDomEquiv d with
  | inl x => exact IsQueryBounded.query x
  | inr y => exact (OracleComp.IsCostBounded.pure (H_res y) 0).mono (Nat.zero_le 1)

/-- Running a program simulated with `aeSimHandler H_res` against `H_ae` agrees with running
the original program against `combineOracle H_ae H_res`. -/
public theorem run_simulate_aeSimHandler {Salt K N RNonce α : Type} {n : ℕ}
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (p : ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) α) :
    (ProbOracleComp.simulate (aeSimHandler H_res) p).run (fun x => pure (H_ae x)) =
      p.run (fun d => pure (combineOracle H_ae H_res d)) := by
  unfold ProbOracleComp.run
  rw [ProbOracleComp.interpret_simulate]
  refine congrArg (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin f) p) ?_
  funext d
  change (aeSimHandler H_res d).run (fun x => pure (H_ae x)) = pure (combineOracle H_ae H_res d)
  simp only [aeSimHandler, combineOracle]
  cases resumpDomEquiv d with
  | inl x => simp
  | inr y => simp

/-- Stateless handler answering AEAD queries from a fixed `H_ae` and forwarding `.tagRes` queries
to `ResKdfDomain`. -/
@[expose] public def resSimHandler {Salt K N RNonce : Type} {n : ℕ}
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (d : ResumpDomain Salt K N RNonce n) :
    ProbOracleComp (fun _ : ResKdfDomain Salt RNonce n => BitString n) (BitString n) :=
  match resumpDomEquiv d with
  | .inl x => pure (H_ae x)
  | .inr y => ProbOracleComp.query y

/-- `resSimHandler` makes at most `1` outer oracle query per call. -/
public theorem isQueryBounded_resSimHandler {Salt K N RNonce : Type} {n : ℕ}
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (d : ResumpDomain Salt K N RNonce n) :
    (resSimHandler (RNonce := RNonce) H_ae d).IsQueryBounded 1 := by
  unfold resSimHandler
  cases resumpDomEquiv d with
  | inl x => exact (OracleComp.IsCostBounded.pure (H_ae x) 0).mono (Nat.zero_le 1)
  | inr y => exact IsQueryBounded.query y

/-- Running a program simulated with `resSimHandler H_ae` against `H_res` agrees with running
the original program against `combineOracle H_ae H_res`. -/
public theorem run_simulate_resSimHandler {Salt K N RNonce α : Type} {n : ℕ}
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (p : ProbOracleComp (fun _ : ResumpDomain Salt K N RNonce n => BitString n) α) :
    (ProbOracleComp.simulate (resSimHandler H_ae) p).run (fun y => pure (H_res y)) =
      p.run (fun d => pure (combineOracle H_ae H_res d)) := by
  unfold ProbOracleComp.run
  rw [ProbOracleComp.interpret_simulate]
  refine congrArg (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin f) p) ?_
  funext d
  change (resSimHandler H_ae d).run (fun y => pure (H_res y)) = pure (combineOracle H_ae H_res d)
  simp only [resSimHandler, combineOracle]
  cases resumpDomEquiv d with
  | inl x => simp
  | inr y => simp

/-- Convert a `SessionTicket` to a `SaltedAECiphertext`. -/
@[expose] public def ticketToAE {N : Type} {n : ℕ} (tk : SessionTicket N n) :
    SaltedAECiphertext N n :=
  ⟨tk.nonce, tk.body, tk.tag⟩

/-- Convert a `SaltedAECiphertext` to a `SessionTicket`. -/
@[expose] public def ticketOfAE {N : Type} {n : ℕ} (ct : SaltedAECiphertext N n) :
    SessionTicket N n :=
  ⟨ct.nonce, ct.body, ct.tag⟩

/-- Equivalence between `SessionTicket N n` and `SaltedAECiphertext N n`. -/
@[expose] public def ticketEquivAE (N : Type) (n : ℕ) :
    SessionTicket N n ≃ SaltedAECiphertext N n where
  toFun := ticketToAE
  invFun := ticketOfAE
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform distribution on `SessionTicket N n` maps under `ticketToAE` to three independent
uniform samples over `(nonce, body, tag)`. -/
public theorem map_ticketToAE_uniformOfFintype {N : Type} {n : ℕ} [Fintype N] [Nonempty N] :
    (PMF.uniformOfFintype (SessionTicket N n)).map ticketToAE =
      (PMF.uniformOfFintype N).bind fun r =>
        (PMF.uniformOfFintype (BitString n)).bind fun c =>
          (PMF.uniformOfFintype (BitString n)).map fun t =>
            (⟨r, c, t⟩ : SaltedAECiphertext N n) := by
  have he : (PMF.uniformOfFintype (SessionTicket N n)).map
      (fun tk => (tk.nonce, tk.body, tk.tag)) =
      PMF.uniformOfFintype (N × BitString n × BitString n) :=
    Probability.PMF.uniformOfFintype_map_equiv (SessionTicket.equivProd N n)
  rw [← Probability.PMF.uniformOfFintype_prod, ← Probability.PMF.uniformOfFintype_prod] at he
  have hres := congrArg (PMF.map fun (r, c, t) => (⟨r, c, t⟩ : SaltedAECiphertext N n)) he
  rw [PMF.map_comp, PMF.map_bind] at hres
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hres
  exact hres

/-- If `lookupTicket table tk = some rms`, then `(tk, rms)` is in `table`. -/
public theorem mem_of_lookupTicket_eq_some {N : Type} {n : ℕ} [DecidableEq N]
    {table : List (SessionTicket N n × BitString n)} {tk : SessionTicket N n}
    {rms : BitString n} (h : lookupTicket table tk = some rms) :
    (tk, rms) ∈ table := by
  unfold lookupTicket at h
  cases hf : table.find? (fun p => decide (p.1 = tk)) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hp := List.mem_of_find?_eq_some hf
    have heq : p.1 = tk := decide_eq_true_eq.mp (List.find?_eq_some_iff_append.mp hf).1
    rcases p with ⟨tk', rms'⟩
    simp only at heq h
    subst heq
    subst h
    exact hp

/-- If `lookupTicket table tk = none`, then `tk` is absent from `table.map Prod.fst`. -/
public theorem not_mem_of_lookupTicket_eq_none {N : Type} {n : ℕ} [DecidableEq N]
    {table : List (SessionTicket N n × BitString n)} {tk : SessionTicket N n}
    (h : lookupTicket table tk = none) :
    tk ∉ table.map Prod.fst := by
  unfold lookupTicket at h
  cases hf : table.find? (fun p => decide (p.1 = tk)) with
  | some p => simp [hf] at h
  | none =>
    intro hmem
    obtain ⟨p, hp, hptk⟩ := List.mem_map.mp hmem
    exact absurd (decide_eq_true_eq.mpr hptk) (List.find?_eq_none.mp hf p hp)

/-- Adapter state tracking the ticket lookup table and pending resumption query. -/
public inductive ARState (State N RNonce : Type) (n : ℕ) : Type where
  | issued (st : State) (table : List (SessionTicket N n × BitString n)) (rms : BitString n)
  | resumed (st : State) (table : List (SessionTicket N n × BitString n))
      (tk : SessionTicket N n) (n_c : RNonce)

/-- One online step of `B` wrapped as a `SaltedAE` query or output. -/
@[expose] public noncomputable def aeStepFrom {Salt K N RNonce State : Type} {n : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (B : ResumpOnline Salt K N RNonce State n) (a : Salt)
    (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n)) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n (ARState State N RNonce n) ⊕ Bool) := do
  match ← ProbOracleComp.simulate (aeSimHandler H_res) (B (a, stB)) with
  | .done b => pure (Sum.inr b)
  | .query .issue st' =>
    let rms ← ProbOracleComp.sample ($ᵗ BitString n)
    pure (Sum.inl (SaltedAEQuery.enc rms (.issued st' table rms)))
  | .query (.resume tk n_c) st' =>
    pure (Sum.inl (SaltedAEQuery.dec (ticketToAE tk) (.resumed st' table tk n_c)))

/-- Adapt a `ResumpOnline` adversary to a `SaltedAEOnline` adversary with `H_res` fixed. -/
@[expose] public noncomputable def toAEResumpOnline {Salt K N RNonce State : Type} {n : ℕ}
    [DecidableEq N] [Fintype RNonce] [Nonempty RNonce]
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (B : ResumpOnline Salt K N RNonce State n) :
    SaltedAEOnline Salt K N (ARState State N RNonce n) n := fun (a, st) => do
  match st with
  | none => aeStepFrom H_res B a [] none
  | some (.issued st' table rms, .inl ct) =>
    let tk := ticketOfAE ct
    aeStepFrom H_res B a ((tk, rms) :: table) (some (st', .issue tk))
  | some (.resumed st' table tk n_c, .inr opt) =>
    match (lookupTicket table tk).or opt with
    | none => aeStepFrom H_res B a table (some (st', .resume none))
    | some rms =>
      let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
      aeStepFrom H_res B a table
        (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))
  | some (.issued _ _ _, .inr _) => pure (Sum.inr false)
  | some (.resumed _ _ _ _, .inl _) => pure (Sum.inr false)

private theorem isQueryBounded_aeStepFrom {Salt K N RNonce State : Type} {n T : ℕ}
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (table : List (SessionTicket N n × BitString n))
    (stB : Option (State × ResumpReply N RNonce n)) :
    (aeStepFrom H_res B a table stB).IsQueryBounded T := by
  unfold aeStepFrom
  refine ((IsQueryBounded.simulate (isQueryBounded_aeSimHandler H_res) (hB (a, stB))).bind
    (m := 0) fun resp => ?_).mono (by simp)
  cases resp with
  | done b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0
  | query qry st' => cases qry with
    | issue =>
      exact (IsQueryBounded.sample ($ᵗ BitString n)).bind fun rms =>
        OracleComp.IsCostBounded.pure (Sum.inl (SaltedAEQuery.enc rms _)) 0
    | resume tk n_c =>
      exact OracleComp.IsCostBounded.pure (Sum.inl (SaltedAEQuery.dec _ _)) 0

/-- Query bound for `toAEResumpOnline`. -/
public theorem isQueryBounded_toAEResumpOnline {Salt K N RNonce State : Type} {n T : ℕ}
    [DecidableEq N] [Fintype RNonce] [Nonempty RNonce]
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (toAEResumpOnline H_res B c).IsQueryBounded T := by
  intro ⟨a, st⟩
  unfold toAEResumpOnline
  dsimp only
  rcases st with _ | ⟨s, rep⟩
  · exact isQueryBounded_aeStepFrom H_res hB a [] none
  · cases s with
    | issued st' table rms => cases rep with
      | inl _ => exact isQueryBounded_aeStepFrom H_res hB a _ _
      | inr _ => exact (OracleComp.IsCostBounded.pure (Sum.inr false) 0).mono (Nat.zero_le T)
    | resumed st' table tk n_c => cases rep with
      | inl _ => exact (OracleComp.IsCostBounded.pure (Sum.inr false) 0).mono (Nat.zero_le T)
      | inr opt =>
        dsimp only
        cases (lookupTicket table tk).or opt with
        | none => exact isQueryBounded_aeStepFrom H_res hB a table _
        | some _ =>
          exact ((IsQueryBounded.sample ($ᵗ RNonce)).bind (m := T) fun _ =>
            isQueryBounded_aeStepFrom H_res hB a table _).mono (Nat.le_of_eq (Nat.zero_add T))

end Cslib.Crypto.AIROM.SaltedSessionResump
