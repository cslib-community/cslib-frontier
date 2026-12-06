/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition

/-!
# Single-step closed-evaluation wiring for composed UC protocols

Generic one-step `Machine.closeEval` and `Machine.runFrom` lemmas for a statically corrupted
composed protocol `corruptRouter C (compose ρ σ κ C)`, factored out so hybrid protocol
constructions (`DolevStrong`, `ROCommitment`, `UCVSS`) do not duplicate `hybridWrap` /
`corruptRouter` / `comp` plumbing.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_toProtocol_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_toProtocol_inr`: closed single-step evaluation of
  `IdealFunctionality.toProtocol` on party inputs and backdoor queries.
* `Cslib.Crypto.Protocols.UC.runFrom_corruptRouter_queryParty`,
  `Cslib.Crypto.Protocols.UC.runFrom_corruptRouter_toProtocol_queryParty_pure`: an honest party
  query `queryParty i x` (`i ∉ C`) against `corruptRouter C P` evaluates `P`'s party handler
  (and specializes for pure `F.toProtocol`).
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_party_pure`: closed evaluation of a
  party input `.inl (i, x)` when `ρ`'s party handler returns `pure (r, sρ')` on honest inputs.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_routed_party`: adversary-routed
  party queries `.inr (.inl (i, x))` return `.inl none` unchanged when corrupted party inputs on
  `ρ` return `pure (none, sρ)`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet_sample_bind`: closed
  evaluation of hybrid-network scheduling queries `.inr (.inr (.inl q))` (general, pure
  `runFrom`, and `ProbOracleComp.sample`-prefixed).
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_subNet`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_subNet_routedPure`: closed
  evaluation of direct subroutine-network queries `.inr (.inr (.inr subQ))` (general and
  routed-pure `IdealFunctionality`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a party input reduces to
`onInput`. -/
theorem closeEval_toProtocol_inl (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (x : In) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inl (i, x))).run s) =
      ((F.onInput i x).run s).eval :=
  Machine.closeEval_sample ((F.onInput i x).run s)

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a backdoor query reduces to
`onBackdoor`. -/
theorem closeEval_toProtocol_inr (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ)
    (C : Finset (Fin n)) (q : NetQ) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inr q)).run s) =
      ((F.onBackdoor q).run s).eval :=
  Machine.closeEval_sample ((F.onBackdoor q).run s)

/-- Running an honest party query `queryParty i x` (`i ∉ C`) against `corruptRouter C P`
evaluates `P`'s party-port handler on `(.inl (i, x))`. -/
theorem runFrom_corruptRouter_queryParty (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : P.State) :
    (corruptRouter C P).runFrom (queryParty i x) s = (P.handle (.inl (i, x))).run s := by
  erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C P hi x]; rfl

/-- Specialization of `runFrom_corruptRouter_queryParty` for `F.toProtocol` when
`(F.onInput i x).run s` is pure (`(F.onInput i x).run s = pure res`). -/
theorem runFrom_corruptRouter_toProtocol_queryParty_pure
    (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : F.State)
    (res : Option Out × F.State) (h : (F.onInput i x).run s = pure res) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x) s = pure res := by
  rw [runFrom_corruptRouter_queryParty C (F.toProtocol κ C) hi x s]
  change ProbOracleComp.sample ((F.onInput i x).run s) = _
  rw [h, ProbOracleComp.sample_pure]

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a party query `.inl (i, x)` when
`ρ` handles honest party inputs purely as `pure (r, sρ')`: returns `none` unchanged for `i ∈ C`,
and `(r, (sρ', sσ))` otherwise. -/
theorem closeEval_corruptRouter_compose_party_pure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (sρ sρ' : (ρ κ C).State) (sσ : (σ κ C).State)
    (r : Option Out)
    (h : i ∉ C → ((ρ κ C).handle (.inl (i, x))).run sρ = pure (r, sρ')) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inl (i, x))).run (sρ, sσ)) =
      if i ∈ C then PMF.pure (none, (sρ, sσ))
      else PMF.pure (r, (sρ', sσ)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_mem C _ hi]
    exact Machine.closeEval_pure _
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle,
      hybridWrap_handle_inl, h hi, liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map]
    rfl

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on an adversary-routed party query
`.inr (.inl (i, x))` when `ρ` handles corrupted party inputs purely as `pure (none, sρ)`: always
returns `.inl none` without changing state. -/
theorem closeEval_corruptRouter_compose_routed_party
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (sρ : (ρ κ C).State) (sσ : (σ κ C).State)
    (h : i ∈ C → ((ρ κ C).handle (.inl (i, x))).run sρ = pure (none, sρ)) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inl (i, x)))).run (sρ, sσ)) =
      PMF.pure (.inl none, (sρ, sσ)) := by
  by_cases hi : i ∈ C
  · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle,
      hybridWrap_handle_inl, h hi, liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a hybrid-network query
`.inr (.inr (.inl q))` reduces to `closeEval` of `(ρ κ C).handle (.inr q)` run against
`corruptRouter C (σ κ C)`. -/
theorem closeEval_corruptRouter_compose_hybridNet
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      (Machine.closeEval ((corruptRouter C (σ κ C)).runFrom
        (liftParty (((ρ κ C).handle (.inr q)).run sρ)) sσ)).map
        fun ((r, sρ'), sσ') => (.inr (.inl r), (sρ', sσ')) := by
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle, hybridWrap_handle_inr_inl,
    Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Pure specialization of `closeEval_corruptRouter_compose_hybridNet`: when running
`(ρ κ C).handle (.inr q)` from `sρ` against `corruptRouter C (σ κ C)` from `sσ` returns
`pure ((r, sρ'), sσ')`, closed evaluation returns `PMF.pure (.inr (.inl r), (sρ', sσ'))`. -/
theorem closeEval_corruptRouter_compose_hybridNet_pure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ sρ' : (ρ κ C).State) (sσ sσ' : (σ κ C).State) (r : NetR)
    (h : (corruptRouter C (σ κ C)).runFrom
        (liftParty (((ρ κ C).handle (.inr q)).run sρ)) sσ = pure ((r, sρ'), sσ')) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      PMF.pure (.inr (.inl r), (sρ', sσ')) := by
  erw [closeEval_corruptRouter_compose_hybridNet, h, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Sample-prefixed specialization of `closeEval_corruptRouter_compose_hybridNet`: marginalizes an
initial private `ProbComp` draw `p` out via `closeEval_runFrom_liftParty_sample_bind`. -/
theorem closeEval_corruptRouter_compose_hybridNet_sample_bind
    {α : Type} (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State)
    (p : ProbComp α) (k : α → ProbOracleComp (partySpec n SubIn SubOut) (NetR × (ρ κ C).State))
    (h : ((ρ κ C).handle (.inr q)).run sρ = ProbOracleComp.sample p >>= k) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      p.eval.bind fun a =>
        (Machine.closeEval ((corruptRouter C (σ κ C)).runFrom (liftParty (k a)) sσ)).map
          fun ((r, sρ'), sσ') => (.inr (.inl r), (sρ', sσ')) := by
  erw [closeEval_corruptRouter_compose_hybridNet, h, closeEval_runFrom_liftParty_sample_bind,
    PMF.map_bind]

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a direct subroutine-network query
`.inr (.inr (.inr subQ))` delegates directly to `corruptRouter C (σ κ C)` without modifying
`ρ`'s state `sρ`. -/
theorem closeEval_corruptRouter_compose_subNet
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n SubIn NQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inr subQ)))).run (sρ, sσ)) =
      (Machine.closeEval (((corruptRouter C (σ κ C)).handle (.inr subQ)).run sσ)).map
        fun (r, sσ') => (.inr (.inr r), (sρ, sσ')) := by
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle, hybridWrap_handle_inr_inr,
    Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Specialization of `closeEval_corruptRouter_compose_subNet` when the subroutine `F.toProtocol`
answers party inputs and backdoor queries via pure functions `onIn` and `onBack`, reducing
`.inr (.inr (.inr subQ))` to `routedPure C onIn onBack subQ sσ`. -/
theorem closeEval_corruptRouter_compose_subNet_routedPure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : NQ → F.State → NR × F.State)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (subQ : RoutedNetQ n SubIn NQ) (sρ : (ρ κ C).State) (sσ : F.State) :
    Machine.closeEval (((corruptRouter C (compose ρ F.toProtocol κ C)).handle
        (.inr (.inr (.inr subQ)))).run (sρ, sσ)) =
      PMF.pure (.inr (.inr (routedPure C onIn onBack subQ sσ).1),
        (sρ, (routedPure C onIn onBack subQ sσ).2)) := by
  erw [closeEval_corruptRouter_compose_subNet]
  rcases subQ with ⟨i, sx⟩ | bq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, closeEval_toProtocol_inl, hIn,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, routedPure_inl]
      simp only [hi, ↓reduceIte]
      rfl
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.pure_map, routedPure_inl]
      simp only [hi, ↓reduceIte]
      rfl
  · erw [closeEval_corruptRouter_inr_inr, closeEval_toProtocol_inr, hBack, ProbComp.eval_pure,
      PMF.pure_map, PMF.pure_map, routedPure_inr]
    rfl

end Cslib.Crypto.Protocols.UC
