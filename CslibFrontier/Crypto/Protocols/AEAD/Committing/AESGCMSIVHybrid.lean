/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 8452 AES-GCM-SIV Multi-Nonce Independent-Key MRAE Hybrid

This module completes the RFC 8452 `AEAD_AES_128_GCM_SIV` and `AEAD_AES_256_GCM_SIV` per-nonce
key-derivation MRAE security reduction from `AESGCMSIV.lean` by reducing the idealized per-nonce
independent-key MRAE game (`mraeIndepKeyRealExperiment`) over any finite injective `u`-nonce
schedule `nonces : Fin u ↪ N` to the sum of `u` single-nonce MRAE advantages via the explicit
hybrid reduction `mraeSingleNonceHybrid`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.nonceIdx`: decidable lookup of a nonce index in a finite
  injective schedule `Fin u ↪ N`.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeMultiNonceHybridOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeMultiNonceHybridExperiment`: `j`-th hybrid MRAE
  oracle and experiment interpolating between `mraeIndepKeyRealExperiment` and
  `mraeIdealExperiment`.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHandler`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHybrid`: explicit `j`-th single-nonce
  MRAE hybrid reduction.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isQueryBounded_mraeSingleNonceHybrid`: `1:1` external
  query preservation for `mraeSingleNonceHybrid`.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeIndepKeyAdvantage_le_sum_single`: multi-nonce
  independent-key MRAE advantage is bounded by the sum of the `u` single-nonce advantages.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher128_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher256_le`: full end-to-end
  RFC 8452 `AEAD_AES_128_GCM_SIV` and `AEAD_AES_256_GCM_SIV` per-nonce key-derivation MRAE bounds.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 5. Multi-nonce hybrid over independent per-nonce SIV keys -/

section MultiNonceHybrid

variable {K' M D C N : Type}

/-- Decidable lookup of the index `i : Fin u` of a nonce in a finite injective schedule `nonces`. -/
@[expose]
def nonceIdx {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (n : N) : Option (Fin u) :=
  (List.finRange u).find? fun i => decide (nonces i = n)

/-- `nonceIdx nonces n = some i` iff `nonces i = n`. -/
@[simp, scoped grind =]
theorem nonceIdx_eq_some_iff {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (n : N) (i : Fin u) :
    nonceIdx nonces n = some i ↔ nonces i = n := by
  constructor
  · intro h
    have hp := List.find?_some h
    exact of_decide_eq_true hp
  · intro h
    cases hf : nonceIdx nonces n with
    | none =>
      unfold nonceIdx at hf
      have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp [h] at hnone
    | some j =>
      unfold nonceIdx at hf
      have hp := List.find?_some hf
      exact congrArg some (nonces.injective ((of_decide_eq_true hp).trans h.symm))

/-- Looking up `nonces i` returns `some i`. -/
@[simp, scoped grind =]
theorem nonceIdx_apply {u : ℕ} [DecidableEq N] (nonces : Fin u ↪ N) (i : Fin u) :
    nonceIdx nonces (nonces i) = some i :=
  (nonceIdx_eq_some_iff nonces (nonces i) i).mpr rfl

private theorem uniformOfFintype_bind_update {u : ℕ} [Fintype K'] [Nonempty K'] (j : Fin u) :
    (PMF.uniformOfFintype K').bind (fun k =>
      (PMF.uniformOfFintype (Fin u → K')).map fun keys => Function.update keys j k) =
      PMF.uniformOfFintype (Fin u → K') := by
  classical
  let e : K' × (Fin u → K') ≃ (Fin u → K') × K' :=
    { toFun := fun (k, keys) => (Function.update keys j k, keys j)
      invFun := fun (keys, old) => (keys j, Function.update keys j old)
      left_inv := fun ⟨k, keys⟩ => Prod.ext (by simp) (by funext i; by_cases h : i = j <;> simp [h])
      right_inv := fun ⟨keys, old⟩ =>
        Prod.ext (by funext i; by_cases h : i = j <;> simp [h]) (by simp) }
  have hneK : (Fintype.card K' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneF : (Fintype.card (Fin u → K') : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod : ((PMF.uniformOfFintype K').bind fun k =>
      (PMF.uniformOfFintype (Fin u → K')).map fun keys => (k, keys)) =
      PMF.uniformOfFintype (K' × (Fin u → K')) := by
    ext ⟨k, keys⟩
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
    have hinner : ∀ a : K',
        (∑ b : Fin u → K', if k = a ∧ keys = b then (Fintype.card (Fin u → K') : ℝ≥0∞)⁻¹ else 0) =
          if k = a then (Fintype.card (Fin u → K') : ℝ≥0∞)⁻¹ else 0 := by
      intro a
      by_cases hka : k = a <;> simp [hka]
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ENNReal.mul_inv (Or.inl hneK) (Or.inl (ENNReal.natCast_ne_top _))]
  have hmap : (PMF.uniformOfFintype ((Fin u → K') × K')).map Prod.fst =
      PMF.uniformOfFintype (Fin u → K') := by
    ext g
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
      Nat.cast_mul, Fintype.sum_prod_type]
    have hsum : ∀ x : Fin u → K',
        (∑ _ : K', if g = x then ((Fintype.card (Fin u → K') : ℝ≥0∞) * Fintype.card K')⁻¹
          else 0) =
          if g = x then (Fintype.card (Fin u → K') : ℝ≥0∞)⁻¹ else 0 := by
      intro x
      by_cases hgx : g = x
      · simp only [hgx, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv (Or.inl hneF) (Or.inl (ENNReal.natCast_ne_top _))]
        rw [mul_left_comm, ENNReal.mul_inv_cancel hneK (ENNReal.natCast_ne_top _), mul_one]
      · simp [hgx]
    simp only [hsum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    (PMF.uniformOfFintype K').bind (fun k =>
        (PMF.uniformOfFintype (Fin u → K')).map fun keys => Function.update keys j k)
        = (((PMF.uniformOfFintype K').bind fun k =>
            (PMF.uniformOfFintype (Fin u → K')).map fun keys => (k, keys)).map e).map Prod.fst := by
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]
    _ = ((PMF.uniformOfFintype (K' × (Fin u → K'))).map e).map Prod.fst := by rw [hprod]
    _ = (PMF.uniformOfFintype ((Fin u → K') × K')).map Prod.fst := by
          rw [PMF.uniformOfFintype_map_equiv e]
    _ = PMF.uniformOfFintype (Fin u → K') := hmap

/-- `j`-th hybrid multi-nonce MRAE oracle: nonces with index `< j` are answered ideally
(`sampleCt` / `none`), and nonces with index `≥ j` use independent uniform keys `keys i`. -/
@[expose]
def mraeMultiNonceHybridOracle {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : ℕ)
    (keys : Fin u → K') (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j then do
            let ct ← sampleCt q.msg
            return (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
          else
            let ct := inner.encrypt (keys i) q.msg q.ad q.nonce
            pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
        | none =>
          pure (none, ⟨false, st.seenQueries, st.log⟩)
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j then
            pure (none, st)
          else
            pure (inner.decrypt (keys i) q.ct q.ad q.nonce, st)
        | none =>
          pure (none, st)
      else
        pure (none, st)

/-- `j`-th hybrid experiment interpolating between `mraeIndepKeyRealExperiment` (`j = 0`) and
`mraeIdealExperiment` (`j = u`). -/
@[expose]
noncomputable def mraeMultiNonceHybridExperiment {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : ℕ)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ProbComp Bool := do
  let keys ← ProbComp.uniform (Fin u → K')
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces j keys))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Stateful handler for the `j`-th single-nonce hybrid reduction: answers nonce indices `< j`
ideally, forwards nonce `nonces j` to the external single-key MRAE challenger, and answers nonce
indices `> j` with locally sampled independent keys `keys i`. -/
@[expose]
def mraeSingleNonceHandler {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N)
      (ProbOracleComp
        (Sum.elim (fun _ : EncQuery M D N => Option C) (fun _ : DecQuery C D N => Option M)))
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j.val then
            (fun ct => (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)) <$>
              ProbOracleComp.sample (sampleCt q.msg)
          else if i = j then
            (fun opt =>
              match opt with
              | some ct => (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
              | none => (none, ⟨false, st.seenQueries, st.log⟩)) <$>
              ProbOracleComp.query
                (spec := Sum.elim (fun _ : EncQuery M D N => Option C)
                  (fun _ : DecQuery C D N => Option M)) (Sum.inl q)
          else
            let ct := inner.encrypt (keys i) q.msg q.ad q.nonce
            pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
        | none =>
          pure (none, ⟨false, st.seenQueries, st.log⟩)
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        match nonceIdx nonces q.nonce with
        | some i =>
          if i.val < j.val then
            pure (none, st)
          else if i = j then
            (fun opt => (opt, st)) <$>
              ProbOracleComp.query
                (spec := Sum.elim (fun _ : EncQuery M D N => Option C)
                  (fun _ : DecQuery C D N => Option M)) (Sum.inr q)
          else
            pure (inner.decrypt (keys i) q.ct q.ad q.nonce, st)
        | none =>
          pure (none, st)
      else
        pure (none, st)

/-- Explicit `j`-th single-nonce MRAE hybrid reduction: interpolates between hybrid `j` and hybrid
`j + 1` by embedding the external single-key MRAE challenger at nonce `nonces j`. -/
@[expose]
noncomputable def mraeSingleNonceHybrid {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool := do
  let keys ← ProbOracleComp.sample (ProbComp.uniform (Fin u → K'))
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `mraeSingleNonceHybrid` forwards at most `1` external query per MRAE query of `adversary`. -/
theorem isQueryBounded_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool} {Q : ℕ}
    (hQ : adversary.IsQueryBounded Q) :
    (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary).IsQueryBounded
      Q := by
  have hstep : ∀ (keys : Fin u → K') (q : EncQuery M D N ⊕ DecQuery C D N)
      (st : MRAEState M D C N),
      (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q st).IsQueryBounded
        1 := by
    intro keys q st
    cases q with
    | inl eq =>
      simp only [mraeSingleNonceHandler]
      split_ifs
      · cases hidx : nonceIdx nonces eq.nonce with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some i =>
        dsimp only
        split_ifs with hlt heq
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query _)
        · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
    | inr dq =>
      simp only [mraeSingleNonceHandler]
      split_ifs
      · cases hidx : nonceIdx nonces dq.nonce with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some i =>
          dsimp only
          split_ifs
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)
          · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
  unfold mraeSingleNonceHybrid
  refine ProbOracleComp.isCostBounded_sample_bind fun keys => ?_
  exact OracleComp.IsCostBounded.bind_pure
    (ProbOracleComp.IsCostBounded.run_interpret (hstep keys) hQ ⟨true, [], []⟩)

private theorem eval_mraeMultiNonceHybridExperiment_zero {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K'] [AddCommGroup K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces 0
        adversary) =
      ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) := by
  simp only [mraeMultiNonceHybridExperiment, mraeIndepKeyRealExperiment, eval_mraeRealExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, runWith_norm]
  rw [← PMF.uniformOfFintype_map_comp (Q := N) (R := K') nonces.injective, PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (N → K'))) (funext fun f => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.map]
  congr 1
  congr 1
  funext q st
  cases q with
  | inl eq =>
    simp only [mraeMultiNonceHybridOracle, mraeRealOracle, derivedKeyCipher]
    split_ifs with hcond
    · have hvn : validNonce eq.nonce = true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
      obtain ⟨i, hi⟩ := hvalid eq.nonce hvn
      have hidx : nonceIdx nonces eq.nonce = some i :=
        (nonceIdx_eq_some_iff nonces eq.nonce i).mpr hi
      simp [hidx, Function.comp_apply, hi]
    · rfl
  | inr dq =>
    simp only [mraeMultiNonceHybridOracle, mraeRealOracle, derivedKeyCipher]
    split_ifs with hcond
    · have hvn : validNonce dq.nonce = true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
      obtain ⟨i, hi⟩ := hvalid dq.nonce hvn
      have hidx : nonceIdx nonces dq.nonce = some i :=
        (nonceIdx_eq_some_iff nonces dq.nonce i).mpr hi
      simp [hidx, Function.comp_apply, hi]
    · rfl

private theorem eval_mraeMultiNonceHybridExperiment_u {u : ℕ} [DecidableEq M] [DecidableEq C]
    [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces u
        adversary) =
      ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) := by
  simp only [mraeMultiNonceHybridExperiment, eval_mraeIdealExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have hfixed : ∀ keys : Fin u → K',
      (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces u keys q st))
          adversary ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
          adversary ⟨true, []⟩).map (fun (guess, st) => st.ok && guess) := by
    intro keys
    let proj : MRAEState M D C N → MRAEIdealState M D N := fun st => ⟨st.ok, st.seenQueries⟩
    have hsim := ProbOracleComp.runWith_map_state
      (fun q st => ProbComp.eval
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces u keys q st))
      (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
      proj (fun q st => by
        cases q with
        | inl eq =>
          simp only [mraeMultiNonceHybridOracle, mraeIdealOracle, proj]
          split_ifs with hcond
          · have hvn : validNonce eq.nonce = true := by
              simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
            obtain ⟨i, hi⟩ := hvalid eq.nonce hvn
            have hidx : nonceIdx nonces eq.nonce = some i :=
              (nonceIdx_eq_some_iff nonces eq.nonce i).mpr hi
            simp [hidx, i.isLt, pmf_norm, Function.comp_def]
          · simp [pmf_norm]
        | inr dq =>
          simp only [mraeMultiNonceHybridOracle, mraeIdealOracle, proj]
          split_ifs with hcond
          · have hvn : validNonce dq.nonce = true := by
              simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
            obtain ⟨i, hi⟩ := hvalid dq.nonce hvn
            have hidx : nonceIdx nonces dq.nonce = some i :=
              (nonceIdx_eq_some_iff nonces dq.nonce i).mpr hi
            simp [hidx, i.isLt, pmf_norm]
          · simp [pmf_norm])
      adversary ⟨true, [], []⟩
    have hcomp := congrArg (PMF.map fun p : Bool × MRAEIdealState M D N => p.2.ok && p.1) hsim
    simpa only [PMF.map_comp, Function.comp_def, proj] using hcomp
  trans (PMF.uniformOfFintype (Fin u → K')).bind (fun _ =>
    (ProbOracleComp.runWith
      (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
      adversary ⟨true, []⟩).map fun (guess, st) => st.ok && guess)
  · refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K'))) (funext fun keys => ?_)
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    exact hfixed keys
  · exact PMF.bind_const _ _

private def mraeSingleNonceRealInv {M D C N : Type}
    (lst est : MRAEState M D C N) : Prop :=
  est.ok = true ∧ (∀ q ∈ est.seenQueries, q ∈ lst.seenQueries) ∧ (∀ d ∈ est.log, d ∈ lst.log)

private theorem mraeSingleNonceReal_invStep {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (k : K') (q : EncQuery M D N ⊕ DecQuery C D N)
    (lst est : MRAEState M D C N) (hinv : mraeSingleNonceRealInv lst est)
    (a : Sum.elim (fun _ => Option C) (fun _ => Option M) q) (lst' est' : MRAEState M D C N)
    (hmem : ((a, lst'), est') ∈
      (ProbOracleComp.runWith
        (fun q' st => ProbComp.eval
          (inner.mraeRealOracle validMsg (fun n => decide (n = nonces j)) k q' st))
        ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
        est).support) :
    mraeSingleNonceRealInv lst' est' := by
  obtain ⟨hok, hseen, hlog⟩ := hinv
  cases q with
  | inl eq =>
    simp only [StateT.run, mraeSingleNonceHandler] at hmem
    split_ifs at hmem with hcond
    · cases hidx : nonceIdx nonces eq.nonce with
      | none =>
        simp only [hidx] at hmem
        supp_cases hmem [runWith_norm, pmf_norm]
        exact ⟨hok, hseen, hlog⟩
      | some i =>
        simp only [hidx] at hmem
        split_ifs at hmem with hlt heq
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, fun x hx => List.mem_cons_of_mem _ (hseen x hx),
            fun x hx => List.mem_cons_of_mem _ (hlog x hx)⟩
        · subst heq
          have hqn : eq.nonce = nonces i := ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm
          have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces i) &&
              decide (eq ∉ est.seenQueries)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
            exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
          simp only [runWith_norm, mraeRealOracle, hcond', ↓reduceIte, pmf_norm] at hmem
          supp_cases hmem
          refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hseen x ht)
          · rcases List.mem_cons.mp hx with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hlog x ht)
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, fun x hx => List.mem_cons_of_mem _ (hseen x hx),
            fun x hx => List.mem_cons_of_mem _ (hlog x hx)⟩
    · supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hok, hseen, hlog⟩
  | inr dq =>
    simp only [StateT.run, mraeSingleNonceHandler] at hmem
    split_ifs at hmem with hcond
    · cases hidx : nonceIdx nonces dq.nonce with
      | none =>
        simp only [hidx] at hmem
        supp_cases hmem [runWith_norm, pmf_norm]
        exact ⟨hok, hseen, hlog⟩
      | some i =>
        simp only [hidx] at hmem
        split_ifs at hmem with hlt heq
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, hseen, hlog⟩
        · simp only [runWith_norm, mraeRealOracle, pmf_norm] at hmem
          split_ifs at hmem <;> supp_cases hmem <;> exact ⟨hok, hseen, hlog⟩
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, hseen, hlog⟩
    · supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hok, hseen, hlog⟩

private def mraeRealRep {M D C N : Type}
    (lst est : MRAEState M D C N) : MRAEState M D C N :=
  ⟨est.ok && lst.ok, lst.seenQueries, lst.log⟩

private theorem mraeSingleNonceReal_stepEq {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (k : K') (q : EncQuery M D N ⊕ DecQuery C D N)
    (lst est : MRAEState M D C N) (hinv : mraeSingleNonceRealInv lst est) :
    (ProbOracleComp.runWith
        (fun q' st => ProbComp.eval
          (inner.mraeRealOracle validMsg (fun n => decide (n = nonces j)) k q' st))
        ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
        est).map (fun ((a, lst'), est') => (a, mraeRealRep lst' est')) =
      ProbComp.eval
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces j.val
          (Function.update keys j k) q (mraeRealRep lst est)) := by
  obtain ⟨hok, hseen, hlog⟩ := hinv
  have hrep : mraeRealRep lst est = lst := by simp [mraeRealRep, hok]
  rw [hrep]
  cases q with
  | inl eq =>
    simp only [StateT.run, mraeSingleNonceHandler, mraeMultiNonceHybridOracle]
    split_ifs with hcond
    · cases hidx : nonceIdx nonces eq.nonce with
      | none => simp [mraeRealRep, hok, runWith_norm, pmf_norm]
      | some i =>
        dsimp only
        split_ifs with hlt heq
        · simp [mraeRealRep, hok, runWith_norm, pmf_norm, Function.comp_def]
        · subst heq
          have hqn : eq.nonce = nonces i := ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm
          have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces i) &&
              decide (eq ∉ est.seenQueries)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
            exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
          simp only [runWith_norm, mraeRealOracle, hcond', ↓reduceIte, pmf_norm, mraeRealRep,
            Bool.true_and, Function.update_self]
        · simp [mraeRealRep, hok, runWith_norm, pmf_norm, Function.update_of_ne heq]
    · simp [mraeRealRep, hok, runWith_norm, pmf_norm]
  | inr dq =>
    simp only [StateT.run, mraeSingleNonceHandler, mraeMultiNonceHybridOracle]
    split_ifs with hcond
    · cases hidx : nonceIdx nonces dq.nonce with
      | none => simp [mraeRealRep, hok, runWith_norm, pmf_norm]
      | some i =>
        dsimp only
        split_ifs with hlt heq
        · simp [mraeRealRep, hok, runWith_norm, pmf_norm]
        · subst heq
          have hqn : dq.nonce = nonces i := ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm
          have hcond' : (est.ok && decide (dq.nonce = nonces i) &&
              decide (dq ∉ est.log)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
            exact ⟨⟨hok, hqn⟩, fun hm => hcond.2 (hlog dq hm)⟩
          simp only [runWith_norm, mraeRealOracle, hcond', ↓reduceIte, pmf_norm, mraeRealRep]
          simp only [hok, Bool.true_and, Function.update_self]
        · simp [mraeRealRep, hok, runWith_norm, pmf_norm, Function.update_of_ne heq]
    · simp [mraeRealRep, hok, runWith_norm, pmf_norm]

private theorem eval_mraeRealExperiment_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M]
    [DecidableEq C] [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (inner.mraeRealExperiment (ProbComp.uniform K') validMsg
        (fun n => decide (n = nonces j))
        (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary)) =
      ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces j.val
        adversary) := by
  simp only [eval_mraeRealExperiment, mraeSingleNonceHybrid, mraeMultiNonceHybridExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [← uniformOfFintype_bind_update j, PMF.bind_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k => ?_)
  rw [PMF.bind_map, ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K'))) (funext fun keys => ?_)
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys)
    (fun q st => ProbComp.eval
      (inner.mraeRealOracle validMsg (fun n => decide (n = nonces j)) k q st))
    (fun q st => ProbComp.eval
      (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces j.val
        (Function.update keys j k) q st))
    mraeRealRep mraeSingleNonceRealInv
    (mraeSingleNonceReal_invStep inner sampleCt validMsg validNonce nonces j keys k)
    (mraeSingleNonceReal_stepEq inner sampleCt validMsg validNonce nonces j keys k)
    adversary ⟨true, [], []⟩ ⟨true, [], []⟩ ⟨rfl, fun _ h => h, fun _ h => h⟩
  have hmap := congrArg (PMF.map fun p : Bool × MRAEState M D C N => p.2.ok && p.1) hsim
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def, mraeRealRep, Bool.true_and, Bool.and_assoc] at hmap ⊢
  simpa only [PMF.map, Function.comp_def] using hmap

private def mraeSingleNonceIdealInv {M D C N : Type}
    (lst : MRAEState M D C N) (est : MRAEIdealState M D N) : Prop :=
  est.ok = true ∧ (∀ q ∈ est.seenQueries, q ∈ lst.seenQueries)

private theorem mraeSingleNonceIdeal_invStep {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (q : EncQuery M D N ⊕ DecQuery C D N)
    (lst : MRAEState M D C N) (est : MRAEIdealState M D N)
    (hinv : mraeSingleNonceIdealInv lst est)
    (a : Sum.elim (fun _ => Option C) (fun _ => Option M) q) (lst' : MRAEState M D C N)
    (est' : MRAEIdealState M D N)
    (hmem : ((a, lst'), est') ∈
      (ProbOracleComp.runWith
        (fun q' st => ProbComp.eval
          (mraeIdealOracle (D := D) sampleCt validMsg (fun n => decide (n = nonces j)) q' st))
        ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
        est).support) :
    mraeSingleNonceIdealInv lst' est' := by
  obtain ⟨hok, hseen⟩ := hinv
  cases q with
  | inl eq =>
    simp only [StateT.run, mraeSingleNonceHandler] at hmem
    split_ifs at hmem with hcond
    · cases hidx : nonceIdx nonces eq.nonce with
      | none =>
        simp only [hidx] at hmem
        supp_cases hmem [runWith_norm, pmf_norm]
        exact ⟨hok, hseen⟩
      | some i =>
        simp only [hidx] at hmem
        split_ifs at hmem with hlt heq
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, fun x hx => List.mem_cons_of_mem _ (hseen x hx)⟩
        · subst heq
          have hqn : eq.nonce = nonces i := ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm
          have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces i) &&
              decide (eq ∉ est.seenQueries)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
            exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
          simp only [runWith_norm, mraeIdealOracle, hcond', ↓reduceIte, pmf_norm] at hmem
          supp_cases hmem
          refine ⟨rfl, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | ht
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hseen x ht)
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, fun x hx => List.mem_cons_of_mem _ (hseen x hx)⟩
    · supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hok, hseen⟩
  | inr dq =>
    simp only [StateT.run, mraeSingleNonceHandler] at hmem
    split_ifs at hmem with hcond
    · cases hidx : nonceIdx nonces dq.nonce with
      | none =>
        simp only [hidx] at hmem
        supp_cases hmem [runWith_norm, pmf_norm]
        exact ⟨hok, hseen⟩
      | some i =>
        simp only [hidx] at hmem
        split_ifs at hmem with hlt heq
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, hseen⟩
        · supp_cases hmem [Functor.map_map, runWith_norm, mraeIdealOracle, pmf_norm]
          exact ⟨hok, hseen⟩
        · supp_cases hmem [runWith_norm, pmf_norm]
          exact ⟨hok, hseen⟩
    · supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hok, hseen⟩

private def mraeIdealRep {M D C N : Type}
    (lst : MRAEState M D C N) (est : MRAEIdealState M D N) : MRAEState M D C N :=
  ⟨est.ok && lst.ok, lst.seenQueries, lst.log⟩

private theorem mraeSingleNonceIdeal_stepEq {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (keys : Fin u → K') (q : EncQuery M D N ⊕ DecQuery C D N)
    (lst : MRAEState M D C N) (est : MRAEIdealState M D N)
    (hinv : mraeSingleNonceIdealInv lst est) :
    (ProbOracleComp.runWith
        (fun q' st => ProbComp.eval
          (mraeIdealOracle (D := D) sampleCt validMsg (fun n => decide (n = nonces j)) q' st))
        ((mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys q).run lst)
        est).map (fun ((a, lst'), est') => (a, mraeIdealRep lst' est')) =
      ProbComp.eval
        (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces (j.val + 1)
          keys q (mraeIdealRep lst est)) := by
  obtain ⟨hok, hseen⟩ := hinv
  have hrep : mraeIdealRep lst est = lst := by simp [mraeIdealRep, hok]
  rw [hrep]
  cases q with
  | inl eq =>
    simp only [StateT.run, mraeSingleNonceHandler, mraeMultiNonceHybridOracle]
    split_ifs with hcond
    · cases hidx : nonceIdx nonces eq.nonce with
      | none => simp [mraeIdealRep, hok, runWith_norm, pmf_norm]
      | some i =>
        by_cases hlt : i.val < j.val
        · have hlt1 : i.val < j.val + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt1, mraeIdealRep, hok, runWith_norm, pmf_norm, Function.comp_def]
        · by_cases heq : i = j
          · subst heq
            have hlt1 : i.val < i.val + 1 := Nat.lt_succ_self _
            have hqn : eq.nonce = nonces i := ((nonceIdx_eq_some_iff _ _ _).mp hidx).symm
            have hcond' : (est.ok && validMsg eq.msg && decide (eq.nonce = nonces i) &&
                decide (eq ∉ est.seenQueries)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
              exact ⟨⟨⟨hok, hcond.1.1.2⟩, hqn⟩, fun hm => hcond.2 (hseen eq hm)⟩
            simp only [Nat.lt_irrefl, ↓reduceIte, hlt1, runWith_norm, mraeIdealOracle, hcond',
              pmf_norm, mraeIdealRep, Bool.true_and]
          · have hnot : ¬ i.val < j.val + 1 := by
              intro h
              have hle : i.val ≤ j.val := Nat.lt_succ_iff.mp h
              rcases Nat.lt_or_eq_of_le hle with hl | he
              · exact hlt hl
              · exact heq (Fin.ext he)
            simp [hlt, heq, hnot, mraeIdealRep, hok, runWith_norm, pmf_norm]
    · simp [mraeIdealRep, hok, runWith_norm, pmf_norm]
  | inr dq =>
    simp only [StateT.run, mraeSingleNonceHandler, mraeMultiNonceHybridOracle]
    split_ifs with hcond
    · cases hidx : nonceIdx nonces dq.nonce with
      | none => simp [mraeIdealRep, hok, runWith_norm, pmf_norm]
      | some i =>
        by_cases hlt : i.val < j.val
        · have hlt1 : i.val < j.val + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt1, mraeIdealRep, hok, runWith_norm, pmf_norm]
        · by_cases heq : i = j
          · subst heq
            have hlt1 : i.val < i.val + 1 := Nat.lt_succ_self _
            simp only [Nat.lt_irrefl, ↓reduceIte, hlt1, runWith_norm, mraeIdealOracle, pmf_norm,
              mraeIdealRep, hok, Bool.true_and]
          · have hnot : ¬ i.val < j.val + 1 := by
              intro h
              have hle : i.val ≤ j.val := Nat.lt_succ_iff.mp h
              rcases Nat.lt_or_eq_of_le hle with hl | he
              · exact hlt hl
              · exact heq (Fin.ext he)
            simp [hlt, heq, hnot, mraeIdealRep, hok, runWith_norm, pmf_norm]
    · simp [mraeIdealRep, hok, runWith_norm, pmf_norm]

private theorem eval_mraeIdealExperiment_mraeSingleNonceHybrid {u : ℕ} [DecidableEq M]
    [DecidableEq C] [DecidableEq D] [DecidableEq N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N) (j : Fin u)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg
        (fun n => decide (n = nonces j))
        (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary)) =
      ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces
        (j.val + 1) adversary) := by
  simp only [eval_mraeIdealExperiment, mraeSingleNonceHybrid, mraeMultiNonceHybridExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin u → K'))) (funext fun keys => ?_)
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys)
    (fun q st => ProbComp.eval
      (mraeIdealOracle (D := D) sampleCt validMsg (fun n => decide (n = nonces j)) q st))
    (fun q st => ProbComp.eval
      (mraeMultiNonceHybridOracle inner sampleCt validMsg validNonce nonces (j.val + 1)
        keys q st))
    mraeIdealRep mraeSingleNonceIdealInv
    (mraeSingleNonceIdeal_invStep inner sampleCt validMsg validNonce nonces j keys)
    (mraeSingleNonceIdeal_stepEq inner sampleCt validMsg validNonce nonces j keys)
    adversary ⟨true, [], []⟩ ⟨true, []⟩ ⟨rfl, fun _ h => h⟩
  have hmap := congrArg (PMF.map fun p : Bool × MRAEState M D C N => p.2.ok && p.1) hsim
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def, mraeIdealRep, Bool.true_and, Bool.and_assoc] at hmap ⊢
  simpa only [PMF.map, Function.comp_def] using hmap

/-- **Multi-nonce independent-key MRAE hybrid bound**: when all admissible nonces belong to a
finite injective schedule `nonces : Fin u ↪ N`, the idealized per-nonce independent-key MRAE
advantage is at most the sum of the `u` single-nonce MRAE advantages of `mraeSingleNonceHybrid`. -/
theorem mraeIndepKeyAdvantage_le_sum_single {u : ℕ} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K'] [AddCommGroup K']
    (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool) (nonces : Fin u ↪ N)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    Game.advantage
        (ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary))
        (ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary)) ≤
      ∑ j : Fin u,
        mraeAdvantage inner (ProbComp.uniform K') sampleCt validMsg
          (fun n => decide (n = nonces j))
          (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j adversary) := by
  let H : ℕ → PMF Bool := fun j =>
    ProbComp.eval (mraeMultiNonceHybridExperiment inner sampleCt validMsg validNonce nonces j
      adversary)
  have h0 : H 0 = ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) :=
    eval_mraeMultiNonceHybridExperiment_zero inner sampleCt validMsg validNonce nonces hvalid
      adversary
  have hu : H u =
      ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) :=
    eval_mraeMultiNonceHybridExperiment_u inner sampleCt validMsg validNonce nonces hvalid
      adversary
  rw [← h0, ← hu]
  refine (Game.advantage_hybrid_le_sum H u).trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => Game.advantage (H j) (H (j + 1)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [H, mraeAdvantage, eval_mraeRealExperiment_mraeSingleNonceHybrid,
    eval_mraeIdealExperiment_mraeSingleNonceHybrid]

/-- **Full RFC 8452 `AEAD_AES_128_GCM_SIV` per-nonce key-derivation MRAE reduction**: bounds the
`MRAE` advantage of `gcmSivCipher128 (fun k => ⇑(P k))` over any `u`-nonce schedule by the
master-key PRP advantage, the exact `(4 * Q).choose 2 / 2 ^ 128` KDF switching term, and the sum
of `u` single-nonce SIV MRAE advantages under fresh independent derived keys. -/
theorem mraeAdvantage_gcmSivCipher128_le {u : ℕ}
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (nonces : Fin u ↪ FixedBytes 12)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher128 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 16))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf128ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((4 * Q).choose 2 : ℝ) / 2 ^ 128 +
        ∑ j : Fin u,
          (mraeAdvantage (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            (ProbComp.uniform (FixedBytes 16 × FixedBytes 16)) sampleCt validMsg
            (fun n => decide (n = nonces j))
            (mraeSingleNonceHybrid (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg
              validNonce nonces j adversary) : ℝ) := by
  have h1 := mraeAdvantage_gcmSivCipher128_le_indepKey P sampleCt validMsg validNonce hQ
  have h2 := NNReal.coe_le_coe.mpr (mraeIndepKeyAdvantage_le_sum_single
    (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg validNonce nonces hvalid adversary)
  rw [NNReal.coe_sum] at h2
  exact h1.trans (add_le_add le_rfl h2)

/-- **Full RFC 8452 `AEAD_AES_256_GCM_SIV` per-nonce key-derivation MRAE reduction**: same
end-to-end MRAE bound with 6 block-cipher KDF calls per nonce and switching term
`(6 * Q).choose 2 / 2 ^ 128`. -/
theorem mraeAdvantage_gcmSivCipher256_le {u : ℕ}
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (nonces : Fin u ↪ FixedBytes 12)
    (hvalid : ∀ n, validNonce n = true → ∃ i : Fin u, nonces i = n)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher256 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 32))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf256ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((6 * Q).choose 2 : ℝ) / 2 ^ 128 +
        ∑ j : Fin u,
          (mraeAdvantage (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            (ProbComp.uniform (FixedBytes 16 × FixedBytes 32)) sampleCt validMsg
            (fun n => decide (n = nonces j))
            (mraeSingleNonceHybrid (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg
              validNonce nonces j adversary) : ℝ) := by
  have h1 := mraeAdvantage_gcmSivCipher256_le_indepKey P sampleCt validMsg validNonce hQ
  have h2 := NNReal.coe_le_coe.mpr (mraeIndepKeyAdvantage_le_sum_single
    (gcmSivSingleKeyCipher (fun k => ⇑(P k))) sampleCt validMsg validNonce nonces hvalid adversary)
  rw [NNReal.coe_sum] at h2
  exact h1.trans (add_le_add le_rfl h2)

end MultiNonceHybrid

end Cslib.Crypto.Protocols.AEAD.Committing
