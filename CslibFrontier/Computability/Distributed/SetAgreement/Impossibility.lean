/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SetAgreement.Involution
public import CslibFrontier.Computability.Distributed.SetAgreement.SpernerParity
import CslibFrontier.Tactic.FinsetCard

/-!
# Combinatorial Sperner Parity and Wait-Free `k`-Set Agreement Impossibility in `IIS`

As an `R`-round Iterated Immediate Snapshot (`IIS`) step toward `#7504` (leaving the general
asynchronous read/write shared-memory to `IIS` simulation open in `#7504`), this module re-exports
the split/merge interior-facet involution (`SetAgreement.Involution`) and combinatorial Sperner
parity (`SetAgreement.SpernerParity`), and proves the impossibility of wait-free `k`-set agreement
for `R`-round deterministic `IIS` protocols (after [HerlihyShavit1999], §3.3, Theorem 3.3,
pp. 880–881; [BorowskyGafni1993]; [SaksZaharoglou2000]; [BorowskyGafni1997], §3.5):

* **Wait-Free `k`-Set Agreement Impossibility & Quorum Sharpness (`#7504` steps):**
  - `not_solvesSetAgreement_iis`: when `k + 1 ≤ Fintype.card V` and `k + 1 ≤ Fintype.card Val`, no
    `R`-round `IIS` protocol solves `k`-set agreement (`IISProtocol.SolvesSetAgreement`).
  - `exists_iis_setAgreement_iff`: `k`-set agreement is solvable in `IIS` if and only if
    `Fintype.card V ≤ k ∨ Fintype.card Val ≤ k`.
  - `exists_quorumSetAgreement_of_lt`: in contrast, in the one-round `(n - t)`-quorum model where
    at most `t < k` processes are missed, the `(t + 1)`-leader protocol solves `k`-set agreement.

## Model scope

The impossibility theorem `not_solvesSetAgreement_iis` applies to deterministic full-information
protocols in the `R`-round Iterated Immediate Snapshot (`IIS`) model (`IISProtocol V Val R`) as a
step toward `#7504`. The asynchronous read/write shared-memory to `IIS` simulation
([BorowskyGafni1993]; [BorowskyGafni1997]; [HerlihyShavit1999]) is tracked separately in #7504.

## Main definitions

* `Cslib.Distributed.SetAgreement.IISProtocol.SolvesSetAgreement`: wait-free `k`-set agreement
  specification for `R`-round `IIS` protocols.
* `Cslib.Distributed.SetAgreement.IsQuorumSchedule`,
  `Cslib.Distributed.SetAgreement.QuorumProtocol`,
  `Cslib.Distributed.SetAgreement.QuorumProtocol.SolvesSetAgreement`: one-round `(n - t)`-quorum
  `k`-set agreement model and specification.

## Main results

* `Cslib.Distributed.SetAgreement.not_solvesSetAgreement_iis`,
  `Cslib.Distributed.SetAgreement.exists_iis_setAgreement_iff`: wait-free `k`-set agreement
  impossibility step and sharp solvability criterion in `IIS`.
* `Cslib.Distributed.SetAgreement.exists_quorumSetAgreement_of_lt`: positive one-round
  `(n - t)`-quorum `k`-set agreement protocol whenever `t < k`.

## References

* [E. Borowsky, E. Gafni, *Generalized FLP Impossibility Result for t-Resilient Asynchronous
  Computations*][BorowskyGafni1993]
* [E. Borowsky, E. Gafni, *A Simple Algorithmically Reasoned Characterization of Wait-Free
  Computations*][BorowskyGafni1997]
* [M. Herlihy, N. Shavit, *The Topological Structure of Asynchronous
  Computability*][HerlihyShavit1999]
* [M. Saks, F. Zaharoglou, *Wait-Free k-Set Agreement Is Impossible: The Topology of Public
  Knowledge*][SaksZaharoglou2000]
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

section SetAgreementImpossibility

/-- An `R`-round `IIS` protocol `P : IISProtocol V Val R` solves wait-free `k`-set agreement
([HerlihyShavit1999], §3.3, p. 879; [BorowskyGafni1993]; [SaksZaharoglou2000]) when:
1. **Validity (`P.IsValid`):** every decided value is the initial input of some process, and
2. **`k`-Agreement:** in every execution, at most `k` distinct values are decided across all
   processes. -/
@[expose]
def IISProtocol.SolvesSetAgreement {V Val : Type*} [Fintype V] [DecidableEq V] [DecidableEq Val]
    {R : ℕ} (P : IISProtocol V Val R) (k : ℕ) : Prop :=
  P.IsValid ∧
    ∀ (inp : V → Val) (E : Fin R → ISSchedule (univ : Finset V)),
      #((univ : Finset V).image fun p => P.decide p (iisRun inp E p)) ≤ k

/-- Iterated immediate snapshot (`IIS`) impossibility step for #7504 (after
[Herlihy and Shavit, §3.3, Theorem 3.3, p. 881][HerlihyShavit1999]; see also [BorowskyGafni1993]
and [SaksZaharoglou2000]): on `Fintype.card V ≥ k + 1` processes with `Fintype.card Val ≥ k + 1`
possible input values, no `R`-round deterministic `IIS` protocol solves wait-free `k`-set agreement
(the general asynchronous read/write shared-memory to `IIS` reduction remains open in #7504). -/
theorem not_solvesSetAgreement_iis {V Val : Type*} [Fintype V] [DecidableEq V] [Fintype Val]
    [DecidableEq Val] {k R : ℕ} (hV : k + 1 ≤ Fintype.card V) (hVal : k + 1 ≤ Fintype.card Val)
    (P : IISProtocol V Val R) :
    ¬ P.SolvesSetAgreement k := by
  classical
  rintro ⟨hvalid, hagree⟩
  have hcarrier := P.isCarrierValid_of_isValid hvalid
  -- Choose `k + 1` active processes `U` and `k + 1` distinct input values `W`
  obtain ⟨U, -, hU_card⟩ := exists_subset_card_eq (s := (univ : Finset V)) hV
  obtain ⟨W, -, hW_card⟩ := exists_subset_card_eq (s := (univ : Finset Val)) hVal
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (by omega : 0 < #U)
  let e : U ≃ W := Finset.equivOfCardEq (hU_card.trans hW_card.symm)
  let inp : V → Val := fun p => if hp : p ∈ U then (e ⟨p, hp⟩).val else (e ⟨p₀, hp₀⟩).val
  have hinj_U : ∀ {p₁ p₂ : V}, p₁ ∈ U → p₂ ∈ U → inp p₁ = inp p₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ heq
    dsimp only [inp] at heq
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  -- Pull back decisions along `inp` on `U` to obtain a carrier-valid coloring `c : IISView → V`
  let invInp : Val → V := fun val =>
    if h : ∃ q ∈ U, inp q = val then Classical.choose h else p₀
  let c : IISView V Val R → V := fun v => invInp (P.decide v.proc v)
  have hc_spec : ∀ U' ⊆ U, ∀ (E' : Fin R → ISSchedule U') {p : V} (hp : p ∈ U'),
      c (iisRun inp E' p) ∈ (iisRun inp E' p).carrier ∧
        inp (c (iisRun inp E' p)) = P.decide p (iisRun inp E' p) := by
    intro U' hU' E' p hp
    let E_ext : Fin R → ISSchedule (univ : Finset V) := fun r => (E' r).extendToUniv
    have hview := iisRun_extendToUniv_of_mem inp E' hp
    have hmem_img := hcarrier inp E_ext p
    rw [hview] at hmem_img
    obtain ⟨q, hq_car, hq_inp⟩ := mem_image.mp hmem_img
    have hqU : q ∈ U := hU' (carrier_iisRun_subset inp E' hp hq_car)
    have hex : ∃ r ∈ U, inp r = P.decide p (iisRun inp E' p) := ⟨q, hqU, hq_inp⟩
    have hproc_eq : P.decide (iisRun inp E' p).proc (iisRun inp E' p) =
        P.decide p (iisRun inp E' p) := by
      rw [iisRun_proc]
    have hc_eq : c (iisRun inp E' p) = Classical.choose hex := by
      dsimp only [c, invInp]
      rw [hproc_eq]
      simp only [hex, ↓reduceDIte]
    obtain ⟨hrU, hr_inp⟩ := Classical.choose_spec hex
    have hr_eq_q : Classical.choose hex = q := hinj_U hrU hqU (hr_inp.trans hq_inp.symm)
    exact ⟨hc_eq.trans hr_eq_q ▸ hq_car, hc_eq ▸ hr_inp⟩
  have hc_on : IsCarrierColoringOn U inp c :=
    fun U' hU' E' p hp => (hc_spec U' hU' E' hp).1
  -- Apply Odd Panchromatic `IIS` Execution Parity!
  obtain ⟨E, hpanch'⟩ := exists_panchromatic_iis_of_on U inp hc_on
  let E_ext : Fin R → ISSchedule (univ : Finset V) := fun r => (E r).extendToUniv
  -- Every value in `U.image inp` is decided in `E_ext`!
  have hsub : U.image inp ⊆ (univ : Finset V).image (fun p => P.decide p (iisRun inp E_ext p)) := by
    intro val hval
    obtain ⟨q, hqU, rfl⟩ := mem_image.mp hval
    obtain ⟨p, hpU, hcp⟩ := hpanch' q hqU
    have hdec : P.decide p (iisRun inp E_ext p) = inp q := by
      rw [iisRun_extendToUniv_of_mem inp E hpU, ← (hc_spec U Subset.rfl E hpU).2, hcp]
    exact mem_image.mpr ⟨p, mem_univ p, hdec⟩
  have hcard_img : #(U.image inp) = k + 1 := by
    rw [card_image_of_injOn (fun x hx y hy hxy => hinj_U hx hy hxy), hU_card]
  have hle : k + 1 ≤ k := by
    rw [← hcard_img]
    exact le_trans (card_le_card hsub) (hagree inp E_ext)
  omega

/-- Iterated immediate snapshot (`IIS`) solvability threshold step for #7504: for every `k : ℕ`
and finite types `V` and `Val`, there exists an `R`-round `IIS` protocol solving wait-free `k`-set
agreement if and only if `Fintype.card V ≤ k ∨ Fintype.card Val ≤ k`. -/
theorem exists_iis_setAgreement_iff (V Val : Type*) [Fintype V] [DecidableEq V]
    [Fintype Val] [DecidableEq Val] (k : ℕ) :
    (∃ (R : ℕ) (P : IISProtocol V Val R), P.SolvesSetAgreement k) ↔
      Fintype.card V ≤ k ∨ Fintype.card Val ≤ k := by
  constructor
  · rintro ⟨R, P, hsol⟩
    by_contra hnot
    push Not at hnot
    exact not_solvesSetAgreement_iis hnot.1 hnot.2 P hsol
  · intro hbound
    -- `0`-round protocol: every process immediately decides its own initial input!
    refine ⟨0, ⟨fun _ v => InitView.input v⟩, ?_, ?_⟩
    · intro inp E p
      exact mem_image_of_mem inp (mem_univ p)
    · intro inp E
      rcases hbound with hV | hVal
      · exact le_trans card_image_le (by simpa only [card_univ] using hV)
      · exact le_trans (card_le_univ _) hVal

/-! ### Contrast: positive one-round `(n - t)`-quorum `k`-set agreement when `t < k` -/

/-- A one-round `(n - t)`-quorum schedule over `V`: at most `t` processes are missed, so every
deciding process `p` hears from a quorum `Q p : Finset V` containing `p` of cardinality at least
`Fintype.card V - t`. -/
@[expose]
def IsQuorumSchedule {V : Type*} [Fintype V] (t : ℕ) (Q : V → Finset V) : Prop :=
  (∀ p : V, p ∈ Q p) ∧ ∀ p : V, Fintype.card V - t ≤ #(Q p)

/-- Local quorum view observed by `p` in a one-round `(n - t)`-quorum exchange: the set of
`(process, input)` pairs from `Q p`. -/
@[expose]
def quorumRun {V Val : Type*} [DecidableEq V] [DecidableEq Val] (inp : V → Val)
    (Q : V → Finset V) (p : V) : Finset (V × Val) :=
  (Q p).image fun q => (q, inp q)

/-- One-round deterministic quorum decision protocol. -/
structure QuorumProtocol (V Val : Type*) where
  /-- Per-process decision rule applied to the received `(process, input)` set. -/
  decide : V → Finset (V × Val) → Val

/-- A `QuorumProtocol` solves `(n - t)`-quorum `k`-set agreement when in every
`IsQuorumSchedule t Q` schedule, every process decides an observed input from `Q p` and at most `k`
distinct values are decided globally. -/
@[expose]
def QuorumProtocol.SolvesSetAgreement {V Val : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Val] (P : QuorumProtocol V Val) (t k : ℕ) : Prop :=
  (∀ (inp : V → Val) (Q : V → Finset V), IsQuorumSchedule t Q →
      ∀ p : V, P.decide p (quorumRun inp Q p) ∈ (Q p).image inp) ∧
    (∀ (inp : V → Val) (Q : V → Finset V), IsQuorumSchedule t Q →
      #((univ : Finset V).image fun p => P.decide p (quorumRun inp Q p)) ≤ k)

/-- Original one-round `(n - t)`-quorum contrast step for #7504: whenever `t < k`, a fixed leader
set `L` of size `min (t + 1) |V|` intersects every quorum `Q p` of size `≥ |V| - t`, so adopting
any heard leader's input solves `(n - t)`-quorum `k`-set agreement in one round. -/
theorem exists_quorumSetAgreement_of_lt (V Val : Type*) [Fintype V] [DecidableEq V]
    [DecidableEq Val] [Nonempty Val] {t k : ℕ} (htk : t < k) :
    ∃ P : QuorumProtocol V Val, P.SolvesSetAgreement t k := by
  classical
  obtain ⟨L, -, hL_card⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (n := min (t + 1) (Fintype.card V)) (by finset_card)
  let dflt : Val := Classical.arbitrary Val
  let P : QuorumProtocol V Val :=
    { decide := fun _ view =>
        if h : ∃ qv ∈ view, qv.1 ∈ L then (Classical.choose h).2 else dflt }
  -- Key pigeonhole intersection: every quorum `Q p` of size `≥ |V| - t` meets `L`!
  have hmeet : ∀ {Q : V → Finset V}, IsQuorumSchedule t Q → ∀ p : V, (Q p ∩ L).Nonempty :=
    fun hQ p => by have := hQ.1 p; have := hQ.2 p; finset_card
  have hdec : ∀ {inp : V → Val} {Q : V → Finset V}, IsQuorumSchedule t Q → ∀ p : V,
      ∃ q ∈ Q p, q ∈ L ∧ P.decide p (quorumRun inp Q p) = inp q := by
    intro inp Q hQ p
    obtain ⟨q₀, hq₀⟩ := hmeet hQ p
    have hex : ∃ qv ∈ quorumRun inp Q p, qv.1 ∈ L :=
      ⟨(q₀, inp q₀), mem_image_of_mem _ (mem_inter.mp hq₀).1, (mem_inter.mp hq₀).2⟩
    obtain ⟨hqv_in, hqvL⟩ := Classical.choose_spec hex
    obtain ⟨q, hqQ, hq_eq⟩ := mem_image.mp hqv_in
    rw [← hq_eq] at hqvL
    refine ⟨q, hqQ, hqvL, ?_⟩
    dsimp only [P]
    simp only [hex, ↓reduceDIte, ← hq_eq]
  refine ⟨P, fun inp Q hQ p => ?_, fun inp Q hQ => ?_⟩
  · obtain ⟨q, hqQ, -, hq⟩ := hdec hQ p
    exact hq ▸ mem_image_of_mem inp hqQ
  · have hsub : ((univ : Finset V).image fun p => P.decide p (quorumRun inp Q p)) ⊆
        L.image inp := by
      intro val hval
      obtain ⟨p, -, rfl⟩ := mem_image.mp hval
      obtain ⟨q, -, hqL, hq⟩ := hdec hQ p
      exact hq ▸ mem_image_of_mem inp hqL
    finset_card

end SetAgreementImpossibility

end Cslib.Distributed.SetAgreement
