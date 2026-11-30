/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.CorruptCommitter
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestGames
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Honest-Committer Security of the Random-Oracle Commitment Protocol

This module completes the UC simulation bound for `roCommitProtocol` against `fcom` and
`roCommitSim` for every static corruption set `C ⊆ Fin 2` with `0 ∉ C` (covering both `C = ∅`
and `C = {1}` uniformly without duplication).

Building on the intermediate games `RealFn`, `G₀`, `G₁`, and `G₂` defined in `HonestGames.lean`,
this module proves:

1. `g2Step_preserves_inv`: reachability invariant `G2Inv C` for `G₂`.
2. `g2_to_ideal`: exact equivalence between `G₂` and the ideal execution `(fcom, roCommitSim)`.
3. `g2_simulates_g1`: lazy-sampling simulation coupling `G₂` to `G₁` via `g2Relate`.
4. `g2_badProb_le`: exact query-bounded bad-event probability bound `(q - 1) / 2 ^ saltBits κ`.
5. `advantage_roCommit_honestCommitter`: main honest-committer UC advantage theorem.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommit_honestCommitter`: for any `C` with `0 ∉ C` and
  environment budget `pZ`, the dummy-adversary distinguishing advantage is at most
  `((pZ.eval κ - 1 : ℕ) : ℝ≥0) / 2 ^ saltBits κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Invariant and ideal-world projection of `G₂` -/

private theorem g2Step_preserves_inv (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) (hinv : G2Inv C s) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support, G2Inv C x.2 := by
  rcases hinv with ⟨hidle, hact⟩
  intro ⟨a, s'⟩ hm
  have hsame : s' = s → G2Inv C s' := fun h => h ▸ ⟨hidle, hact⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases fin2_cases i with rfl | rfl
    · cases x with
      | commit b =>
        cases hf : s.fcomState with
        | idle =>
          obtain ⟨hsc, hso, hrec⟩ := hidle hf
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          refine ⟨by simp [CommitmentState.committed], fun b' ph h => ?_⟩
          simp only [CommitmentState.committed, CommitmentState.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun _ => hso, fun o ho => by simp [hso] at ho,
            fun ho => by simp [hrec] at ho, fun _ => ⟨hrec, rfl, rfl⟩, fun _ => ?_⟩
          exact ⟨by simp [hrec], fun _ hr => by simp [hrec] at hr, fun hr => by simp [hrec] at hr⟩
        | active b₀ ph =>
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      | openCom =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | active b₀ ph =>
          obtain ⟨_, h2, h3, h4, h5⟩ := hact b₀ ph hf
          simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm
          refine ⟨by simp, fun b' ph' h => ?_⟩
          simp only [CommitmentState.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp, h2, h3, fun h1c => h4 h1c, fun h1c => ?_⟩
          obtain ⟨ha, hb, hc⟩ := h5 h1c
          exact ⟨ha, hb, fun hr => ⟨rfl, (hc hr).2.1, (hc hr).2.2⟩⟩
      | query =>
        cases hf : s.fcomState <;> (
          simp only [g2Step, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl))
  · simp only [g2Step, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · cases q with
    | readCommit =>
      cases hsc : s.sim.simCommit with
      | some h =>
        simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hsc, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | active b₀ ph =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hact b₀ ph hf
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨h, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          refine ⟨by simp, fun b' ph' h' => ?_⟩
          obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
          refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, h3, h4, fun h1c => ?_⟩
          obtain ⟨ha, hb, hc⟩ := h5 h1c
          exact ⟨ha, fun hRec hr => by have := (hb hRec hr).1; simp [hsc] at this, hc⟩
    | readOpen =>
      cases hso : s.sim.simOpen with
      | some o =>
        simp only [g2Step, hso, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hso, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | active b₀ ph =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hact b₀ ph hf
          by_cases hop : ph.opened = true
          · cases hsc : s.sim.simCommit with
            | some h =>
              simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨r, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              refine ⟨by simp, fun b' ph' h' => ?_⟩
              obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
              refine ⟨by simp [hop], fun o ho => ?_, fun _ => by simp, h4, fun h1c => ?_⟩
              · simp only [Option.some.injEq] at ho; subst ho; simp
              · obtain ⟨ha, hb, hc⟩ := h5 h1c
                exact ⟨ha, fun hRec hr => by simpa [hsc] using hb hRec hr, hc⟩
            | none =>
              simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.mem_support_bind_iff] at hm
              obtain ⟨h, _, hm⟩ := hm
              simp only [PMF.mem_support_map_iff] at hm
              obtain ⟨r, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              refine ⟨by simp, fun b' ph' h' => ?_⟩
              obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
              refine ⟨by simp [hop], fun o ho => ?_, fun _ => by simp, h4, fun h1c => ?_⟩
              · simp only [Option.some.injEq] at ho; subst ho; simp
              · obtain ⟨ha, hb, hc⟩ := h5 h1c
                exact ⟨ha, fun hRec hr => by have := (hb hRec hr).1; simp [hsc] at this, hc⟩
          · simp only [g2Step, hso, hf, hop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      · cases hrec : s.sim.recState with
        | committed _ | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | waiting =>
          cases hsc : s.sim.simCommit with
          | some h =>
            by_cases hch : c = h
            · cases hf : s.fcomState with
              | idle => have := (hidle hf).1; simp [hsc] at this
              | active b₀ ph =>
                obtain ⟨h1, h2, h3, _, h5⟩ := hact b₀ ph hf
                obtain ⟨ha, _, _⟩ := h5 h1c
                obtain ⟨_, hopenD⟩ := ha.mp hrec
                simp only [g2Step, h1c, hrec, hsc, hch, hf, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, by simp,
                  fun h => absurd h h1c, fun _ => ?_⟩
                exact ⟨by simp, fun hRec hr => by
                    simp only [ROCommitSimRec.committed.injEq] at hr; subst hr
                    exact ⟨by simp, rfl, hopenD⟩,
                  by simp⟩
            · simp only [g2Step, h1c, hrec, hsc, hch, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
          | none =>
            cases hf : s.fcomState with
            | idle =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
            | active b₀ ph =>
              obtain ⟨h1, h2, h3, _, h5⟩ := hact b₀ ph hf
              obtain ⟨ha, hb, hc⟩ := h5 h1c
              obtain ⟨hrecD, hopenD⟩ := ha.mp hrec
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h
              · simp only [hch, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, by simp,
                  fun hc' => absurd hc' h1c, fun _ => ?_⟩
                exact ⟨by simp, fun hRec hr => by
                    simp only [ROCommitSimRec.committed.injEq] at hr; subst hr
                    exact ⟨by simp, rfl, hopenD⟩,
                  by simp⟩
              · simp only [hch, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                refine ⟨h1, fun o ho => ⟨(h2 o ho).1, by simp⟩, by simp,
                  fun hc' => absurd hc' h1c, fun _ => ?_⟩
                exact ⟨by simpa [hrec] using ha, fun hRec hr => by simp at hr, by simp⟩
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
      · cases hrec : s.sim.recState with
        | waiting | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
        | committed hRec =>
          cases hf : s.fcomState with
          | idle => have := (hidle hf).2.2; simp [hrec] at this
          | active b₀ ph =>
            obtain ⟨h1, h2, h3, _, h5⟩ := hact b₀ ph hf
            obtain ⟨_, hb, _⟩ := h5 h1c
            obtain ⟨hsc, hrecD, _⟩ := hb hRec hrec
            cases hso : s.sim.simOpen with
            | some o' =>
              have hop : ph.opened = true := by
                cases h : ph.opened with
                | true => rfl
                | false => have := h1 h; simp [hso] at this
              by_cases hoo : o = o'
              · simp only [g2Step, h1c, hrec, hso, hoo, hf, hop, hrecD, Bool.and_self,
                  ↓reduceIte, PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm
                refine ⟨by simp, fun b' ph' h' => ?_⟩
                obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                refine ⟨by simp, fun o₁ ho₁ => h2 o₁ (hso.trans ho₁), fun _ => by simp,
                  fun hc' => absurd hc' h1c, fun _ => ?_⟩
                exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
              · simp only [g2Step, h1c, hrec, hso, hoo, ↓reduceIte, PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
            | none =>
              by_cases hop : ph.opened = true
              · simp only [g2Step, h1c, hrec, hso, hf, hop, hrecD, Bool.and_self, ↓reduceIte,
                  PMF.mem_support_map_iff] at hm
                obtain ⟨r, _, heq⟩ := hm
                by_cases hoo : o = (b₀, r)
                · simp only [hoo, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                  refine ⟨by simp, fun b' ph' h' => ?_⟩
                  obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                  refine ⟨by simp, fun o₁ ho₁ => ?_, fun _ => by simp,
                    fun hc' => absurd hc' h1c, fun _ => ?_⟩
                  · simp only [Option.some.injEq] at ho₁; subst ho₁; simp [hsc]
                  · exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
                · simp only [hoo, ↓reduceIte] at heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                  refine ⟨by simp, fun b' ph' h' => ?_⟩
                  obtain ⟨rfl, rfl⟩ := CommitmentState.active.inj h'
                  refine ⟨by simp [hop], fun o₁ ho₁ => ?_, by simp,
                    fun hc' => absurd hc' h1c, fun _ => ?_⟩
                  · simp only [Option.some.injEq] at ho₁; subst ho₁; simp [hsc]
                  · exact ⟨by simp [← hrec, (h5 h1c).1], fun hRec' hr => by
                      simp only [ROCommitSimRec.committed.injEq] at hr; subst hr
                      exact ⟨hsc, hrecD, (hb hRec hrec).2.2⟩, by simp⟩
              · simp only [g2Step, h1c, hrec, hso, hf, hop, Bool.false_eq_true, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hm
                obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, cache'⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨hidle, hact⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hsame rfl
  · simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨v, cache'⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact ⟨hidle, hact⟩

private theorem closeEval_lr_pure {σA α : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (a : α) (sA : σA) (sF : CommitmentState) :
    (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (R := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (pure (a, sA))) sF)).map
      (Equiv.prodAssoc _ _ _) = PMF.pure (a, (sA, sF)) := by
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem closeEval_lr_sample_pure {σA α β : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (d : ProbComp β) (f : β → α × σA) (sF : CommitmentState) :
    (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (R := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
        (ProbOracleComp.sample d >>= fun v => pure (f v))) sF)).map
      (Equiv.prodAssoc _ _ _) = d.eval.map fun v => ((f v).1, ((f v).2, sF)) := by
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, Machine.closeEval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply]; rfl

private theorem g2_to_ideal (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (Z κ z) {}).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval := by
  rw [exec, eval_machine_run_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ C)]
  let rep : G2State → ROCommitSimState × CommitmentState := fun s => (s.sim, s.fcomState)
  have hstep : ∀ q s,
      (g2Step saltBits outBits κ C q s).map (fun (a, s') => (a, rep s')) =
        Machine.closeEval (((execMachine fcom.toProtocol
          (roCommitSim saltBits outBits) κ C).handle q).run (rep s)) := by
    intro q s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl
      · erw [closeEval_ideal_inl saltBits outBits κ C h0]
        simp only [g2Step, ↓reduceIte, rep]
        cases x <;> cases hf : s.fcomState <;>
          (simp [hf, fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl)
      · by_cases h1c : (1 : Fin 2) ∈ C
        · rw [execMachine_handle_inl_of_mem _ _ _ _ h1c]; erw [closeEval_statePure]
          simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, rep, PMF.pure_map]
        · erw [closeEval_ideal_inl saltBits outBits κ C h1c]
          simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, rep]
          cases x <;> cases hf : s.fcomState with
          | idle =>
            simp [hf, fcom, one_ne_zero, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl
          | active b ph =>
            simp only [fcom, one_ne_zero, ↓reduceIte, StateT.run]
            (try split_ifs) <;> (simp only [hf, ProbComp.eval_pure, PMF.pure_map]; rfl)
    · erw [closeEval_ideal_inr_inl]; simp only [g2Step, rep, PMF.pure_map]; rfl
    · cases q with
      | readCommit =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, ↓reduceIte, StateT.run, rep]
        cases hsc : s.sim.simCommit with
        | some h => simp only [g2Step, hsc, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        | none =>
          simp only [Machine.liftRightProgram_bind]
          erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
          cases hf : s.fcomState with
          | idle =>
            simp only [g2Step, hsc, hf, fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
            erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
          | active b ph =>
            cases hop : ph.opened <;> (
              simp only [g2Step, hsc, hf, fcom, hop, Bool.false_eq_true, ↓reduceIte,
                StateT.run, ProbComp.eval_pure, PMF.pure_map]
              erw [PMF.pure_bind, PMF.map_comp, closeEval_lr_sample_pure]; rfl)
      | readOpen =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, ↓reduceIte, StateT.run, rep]
        cases hso : s.sim.simOpen with
        | some o => simp only [g2Step, hso, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        | none =>
          simp only [Machine.liftRightProgram_bind]
          erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
          cases hf : s.fcomState with
          | idle =>
            simp only [g2Step, hso, hf, fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
            erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
          | active b ph =>
            cases hop : ph.opened with
            | false =>
              simp only [g2Step, hso, hf, fcom, hop, Bool.false_eq_true, ↓reduceIte,
                StateT.run, ProbComp.eval_pure, PMF.pure_map]
              erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
            | true =>
              simp only [g2Step, hso, hf, fcom, hop, ↓reduceIte, StateT.run,
                ProbComp.eval_pure, PMF.pure_map]
              erw [PMF.pure_bind]
              cases hsc : s.sim.simCommit with
              | some h =>
                simp only [pure_bind, PMF.map_comp]; erw [closeEval_lr_sample_pure]; rfl
              | none =>
                rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
                erw [Machine.runFrom_bind, Machine.runFrom_sample]
                simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
                  PMF.map_bind, PMF.bind_map, Function.comp_apply]
                refine congrArg (PMF.bind _) (funext fun h => ?_)
                erw [PMF.map_comp, closeEval_lr_sample_pure]; rfl
      | deliverCommit c =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run, rep]
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        · cases hrec : s.sim.recState with
          | committed _ | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.pure_map]
            exact (closeEval_lr_pure _ _ _).symm
          | waiting =>
            simp only [g2Step, h1c, hrec, h0, ↓reduceIte]
            cases hsc : s.sim.simCommit with
            | some h =>
              by_cases hch : c = h
              · simp only [hch, ↓reduceIte, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_pure]
                erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
                cases hf : s.fcomState <;> (
                  simp only [fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
                  erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
                    PMF.pure_map]; rfl)
              · simp only [hch, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
            | none =>
              simp only [Machine.liftRightProgram_bind]
              erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
              cases hf : s.fcomState with
              | idle =>
                simp only [hf, fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
                erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
              | active b ph =>
                cases hop : ph.opened <;> (
                  simp only [fcom, hop, Bool.false_eq_true, ↓reduceIte, StateT.run,
                    ProbComp.eval_pure, PMF.pure_map]
                  erw [PMF.pure_bind]
                  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
                  erw [Machine.runFrom_bind, Machine.runFrom_sample]
                  simp only [Machine.closeEval_bind, Machine.closeEval_map,
                    Machine.closeEval_sample, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun h => ?_)
                  by_cases hch : c = h
                  · simp only [hch, ↓reduceIte, Machine.liftRightProgram_bind,
                      Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
                    simp only [fcom, StateT.run, hop, ProbComp.eval_pure, PMF.pure_map]
                    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
                      PMF.pure_bind]; rfl
                  · simp only [hch, ↓reduceIte, Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl)
      | deliverOpen o =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run, rep]
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
        · cases hrec : s.sim.recState with
          | waiting | opened =>
            simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.pure_map]
            exact (closeEval_lr_pure _ _ _).symm
          | committed hRec =>
            simp only [g2Step, h1c, hrec, h0, ↓reduceIte]
            cases hso : s.sim.simOpen with
            | some o' =>
              by_cases hoo : o = o'
              · simp only [hoo, ↓reduceIte, Machine.liftRightProgram_bind,
                  Machine.liftRightProgram_pure]
                erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
                cases hf : s.fcomState with
                | idle =>
                  simp only [fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
                  erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
                    PMF.pure_map]; rfl
                | active b ph =>
                  simp only [fcom, StateT.run]
                  split_ifs <;> (
                    simp only [ProbComp.eval_pure, PMF.pure_map]
                    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
                      PMF.pure_map]; rfl)
              · simp only [hoo, ↓reduceIte, PMF.pure_map]; exact (closeEval_lr_pure _ _ _).symm
            | none =>
              simp only [Machine.liftRightProgram_bind]
              erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
              cases hf : s.fcomState with
              | idle =>
                simp only [hf, fcom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
                erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
              | active b ph =>
                cases hop : ph.opened with
                | false =>
                  simp only [hf, fcom, hop, Bool.false_eq_true, ↓reduceIte, StateT.run,
                    ProbComp.eval_pure, PMF.pure_map]
                  erw [PMF.pure_bind]; exact (closeEval_lr_pure _ _ _).symm
                | true =>
                  simp only [fcom, hop, ↓reduceIte, StateT.run, ProbComp.eval_pure, PMF.pure_map]
                  erw [PMF.pure_bind]
                  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
                  erw [Machine.runFrom_bind, Machine.runFrom_sample]
                  simp only [Machine.closeEval_bind, Machine.closeEval_map,
                    Machine.closeEval_sample, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun r => ?_)
                  by_cases hoo : o = (b, r)
                  · simp only [hoo, ↓reduceIte, Machine.liftRightProgram_bind,
                      Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
                    simp only [fcom, StateT.run, hop]
                    split_ifs <;> (
                      simp only [ProbComp.eval_pure, PMF.pure_map]
                      erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
                        PMF.pure_bind]; rfl)
                  · simp only [hoo, ↓reduceIte, Machine.liftRightProgram_pure]
                    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]; rfl
    · erw [closeEval_ideal_roParty]
      by_cases hi : i ∈ C
      · simp only [g2Step, hi, ↓reduceIte, rep, PMF.map_comp]; rfl
      · simp only [g2Step, hi, ↓reduceIte, rep, PMF.pure_map]; rfl
    · erw [closeEval_ideal_roBackdoor]
      simp only [g2Step, rep, PMF.map_comp]; rfl
  have hmap := ProbOracleComp.runWith_map_state (g2Step saltBits outBits κ C)
    (fun q st => Machine.closeEval (((execMachine fcom.toProtocol
      (roCommitSim saltBits outBits) κ C).handle q).run st))
    rep hstep (Z κ z) {}
  have hfst := congrArg (PMF.map Prod.fst) hmap
  have hcomp : Prod.fst ∘ (fun (x : Bool × G2State) => match x with | (a, s') => (a, rep s')) =
      Prod.fst := funext fun ⟨_, _⟩ => rfl
  erw [PMF.map_comp, hcomp] at hfst
  exact hfst

private theorem g2_simulates_g1 {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog {}).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      ProbOracleComp.runWith (honestStep false saltBits outBits κ C) prog {} := by
  have hstep : ∀ q s, G2Inv C s →
      (g2Step saltBits outBits κ C q s).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
        (g2Relate saltBits outBits κ s).bind (honestStep false saltBits outBits κ C q) := by
    intro q s hinv
    have ⟨hidle, hact⟩ := hinv
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl
      · cases x with
        | commit b =>
          cases hf : s.fcomState with
          | idle =>
            obtain ⟨hsc, hso, _⟩ := hidle hf
            simp only [g2Step, g2Relate, honestStep, ↓reduceIte, Bool.false_eq_true, hf,
              CommitmentState.committed, hsc, hso, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
            rfl
          | active b₀ ph =>
            cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        | openCom =>
          cases hf : s.fcomState with
          | idle =>
            simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, PMF.pure_bind, PMF.pure_map]
          | active b₀ ph =>
            cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        | query =>
          simp only [g2Step, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, ↓reduceIte]
      · by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by
            simp only [honestStep, one_ne_zero, h1c, ↓reduceIte]
        · cases hf : s.fcomState with
          | idle => cases x <;> simp [g2Step, g2Relate, honestStep, h1c, hf]
          | active b₀ ph =>
            obtain ⟨_, _, _, _, h5⟩ := hact b₀ ph hf
            obtain ⟨ha, hb, hc⟩ := h5 h1c
            cases hsc : s.sim.simCommit with
            | none =>
              obtain ⟨_, hwait⟩ := g2Inv_none_aux hinv hf hsc
              obtain ⟨hrecD, hopenD⟩ := ha.mp hwait
              cases x <;> simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc,
                hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | some h =>
              cases hrec : s.sim.recState with
              | waiting =>
                obtain ⟨hrecD, hopenD⟩ := ha.mp hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | committed hRec =>
                obtain ⟨_, hrecD, hopenD⟩ := hb hRec hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hrecD, hopenD, Bool.false_eq_true, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | opened =>
                obtain ⟨_, _, hopenD⟩ := hc hrec
                cases hso : s.sim.simOpen <;> cases x <;>
                  simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, hf, hsc, hso, hrec,
                    simRecToRO, hopenD, ↓reduceIte,
                    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
    · simp only [g2Step]
      exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep]
    · cases q with
      | readCommit =>
        cases hf : s.fcomState with
        | idle =>
          obtain ⟨hsc, _, _⟩ := hidle hf
          simp only [g2Step, g2Relate, honestStep, hf, hsc, PMF.pure_bind, PMF.pure_map]
        | active b₀ ph =>
          cases hsc : s.sim.simCommit with
          | some h =>
            cases hso : s.sim.simOpen <;>
              simp only [g2Step, g2Relate, honestStep, hf, hsc, hso,
                PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          | none =>
            obtain ⟨hso, hrec⟩ := g2Inv_none_aux hinv hf hsc
            simp only [g2Step, g2Relate, honestStep, hf, hsc, hso, hrec, simRecToRO,
              PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            exact PMF.bind_comm _ _ _
      | readOpen =>
        cases hf : s.fcomState with
        | idle =>
          obtain ⟨_, hso, _⟩ := hidle hf
          simp only [g2Step, g2Relate, honestStep, hf, hso, Bool.false_eq_true, ↓reduceIte,
            PMF.pure_bind, PMF.pure_map]
        | active b₀ ph =>
          obtain ⟨h1, h2, _, _, _⟩ := hact b₀ ph hf
          cases hop : ph.opened with
          | false =>
            have hso : s.sim.simOpen = none := h1 hop
            cases hsc : s.sim.simCommit <;>
              simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, Bool.false_eq_true,
                ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          | true =>
            cases hso : s.sim.simOpen with
            | some o =>
              obtain ⟨hob, hsc_some⟩ := h2 o hso
              cases hsc : s.sim.simCommit with
              | none => simp [hsc] at hsc_some
              | some h =>
                have ho_eq : (b₀, o.2) = o := Prod.ext hob.symm rfl
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ho_eq, ↓reduceIte,
                  PMF.pure_bind, PMF.pure_map]
            | none =>
              cases hsc : s.sim.simCommit with
              | some h =>
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ↓reduceIte,
                  PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
              | none =>
                obtain ⟨_, hrec⟩ := g2Inv_none_aux hinv hf hsc
                simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, hrec, simRecToRO,
                  ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
                exact PMF.bind_comm _ _ _
      | deliverCommit c =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, h1c, ↓reduceIte]
        · cases hf : s.fcomState with
          | idle =>
            obtain ⟨hsc, _, hrec⟩ := hidle hf
            simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hsc, hrec,
              PMF.pure_bind, PMF.pure_map]
          | active b₀ ph =>
            obtain ⟨_, h2, h3, _, h5⟩ := hact b₀ ph hf
            obtain ⟨_, hb, _⟩ := h5 h1c
            cases hrec : s.sim.recState with
            | committed hRec =>
              cases hsc : s.sim.simCommit with
              | none => have := (hb hRec hrec).1; simp [hsc] at this
              | some h =>
                cases hso : s.sim.simOpen <;>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | opened =>
              have hso_some := h3 hrec
              cases hso : s.sim.simOpen with
              | none => simp [hso] at hso_some
              | some o =>
                have hsc_some := (h2 o hso).2
                cases hsc : s.sim.simCommit with
                | none => simp [hsc] at hsc_some
                | some h =>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.pure_bind, PMF.pure_map]
            | waiting =>
              cases hsc : s.sim.simCommit with
              | some h =>
                by_cases hch : c = h <;> cases hso : s.sim.simOpen <;>
                  simp only [g2Step, g2Relate, honestStep, h1c, hrec, hsc, hso, hch, hf,
                    simRecToRO, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
              | none =>
                obtain ⟨hso, _⟩ := g2Inv_none_aux hinv hf hsc
                have hlhs : (g2Step saltBits outBits κ C
                      (.inr (.inr (.inl (.deliverCommit c)))) s).bind
                    (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
                    (dyadicSample outBits κ).eval.bind fun h =>
                      (dyadicSample saltBits κ).eval.bind fun r =>
                        PMF.pure (.inr (.inl .ack),
                          { cache := s.sim.cache, status := .pending b₀ h r,
                            opened := ph.opened,
                            recState := if c = h then .committed c else .waiting }) := by
                  simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.bind_map]
                  refine congrArg (PMF.bind _) (funext fun h => ?_)
                  by_cases hch : c = h <;>
                    simp [g2Relate, hch, hso, simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind,
                      Function.comp_apply]
                rw [hlhs, PMF.bind_comm]
                simp only [g2Relate, honestStep, h1c, hsc, hf, ↓reduceIte,
                  PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
      | deliverOpen o =>
        by_cases h1c : (1 : Fin 2) ∈ C
        · simp only [g2Step, h1c, ↓reduceIte]
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, h1c, ↓reduceIte]
        · cases hf : s.fcomState with
          | idle =>
            obtain ⟨_, _, hrec⟩ := hidle hf
            simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec,
              PMF.pure_bind, PMF.pure_map]
          | active b₀ ph =>
            obtain ⟨h1, h2, h3, _, h5⟩ := hact b₀ ph hf
            obtain ⟨_, hb, _⟩ := h5 h1c
            cases hrec : s.sim.recState with
            | waiting =>
              cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
                simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                  simRecToRO, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
            | opened =>
              have hso_some := h3 hrec
              cases hso : s.sim.simOpen with
              | none => simp [hso] at hso_some
              | some o' =>
                have hsc_some := (h2 o' hso).2
                cases hsc : s.sim.simCommit with
                | none => simp [hsc] at hsc_some
                | some h =>
                  simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso,
                    simRecToRO, PMF.pure_bind, PMF.pure_map]
            | committed hRec =>
              obtain ⟨hsc, hrecD, _⟩ := hb hRec hrec
              cases hop : ph.opened with
              | false =>
                have hso : s.sim.simOpen = none := h1 hop
                simp only [g2Step, g2Relate, honestStep, h1c, ↓reduceIte, hf, hrec, hsc, hso, hop,
                  simRecToRO, Bool.false_eq_true, PMF.map, PMF.bind_bind, PMF.pure_bind,
                  Function.comp_apply]
              | true =>
                cases hso : s.sim.simOpen with
                | some o' =>
                  obtain ⟨hob, _⟩ := h2 o' hso
                  have ho_eq : (b₀, o'.2) = o' := Prod.ext hob.symm rfl
                  by_cases hoo : o = o' <;>
                    simp [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrecD,
                      hoo, ho_eq, simRecToRO]
                | none =>
                  simp only [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrecD,
                    simRecToRO, Bool.and_self, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_apply]
                  refine congrArg (PMF.bind _) (funext fun r => ?_)
                  by_cases hoo : o = (b₀, r) <;> simp [hoo, hop]
    · by_cases hi : i ∈ C
      · simp only [g2Step, hi, ↓reduceIte]
        refine (g2Relate_ro_comm saltBits outBits κ
          (fun v => (.inr (.inr (.inl (some v))) :
            RoutedNetR CommitmentOutput ROCommitFullNetR)) q s).trans ?_
        exact congrArg (PMF.bind _) (funext fun hs => by simp only [honestStep, hi, ↓reduceIte])
      · simp only [g2Step, hi, ↓reduceIte]
        exact g2Relate_pure_noop _ _ _ _ _ _ fun hs => by simp only [honestStep, hi, ↓reduceIte]
    · simp only [g2Step]
      exact g2Relate_ro_comm saltBits outBits κ
        (fun v => (.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR)) q s
  have hinit : g2Relate saltBits outBits κ {} = PMF.pure {} := rfl
  have hinv0 : G2Inv C {} := ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩
  simpa only [hinit, PMF.pure_bind] using
    ProbOracleComp.runWith_simulation_of_invariant (g2Step saltBits outBits κ C)
      (honestStep false saltBits outBits κ C) (g2Relate saltBits outBits κ) (G2Inv C)
      (fun q s hinv a s' hm => g2Step_preserves_inv saltBits outBits κ C q s hinv (a, s') hm)
      hstep prog {} hinv0

/-! ### Bad-event probability bound in `G₂` -/

private theorem g2Relate_badProb_le (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State)
    (hso : s.sim.simOpen = none) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} ≤
      (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  cases hf : s.fcomState with
  | idle =>
    simp [g2Relate, hf, badG, PMF.toOuterMeasure_pure_apply]
  | active b ph =>
    let salts : List ℕ := s.sim.cache.map (fun ⟨⟨_, r'⟩, _⟩ => r')
    have hlookup : ∀ r, (s.sim.cache.lookup (b, r)).isSome = true → r ∈ salts :=
      fun _ => mem_map_snd_of_lookup_isSome
    cases hsc : s.sim.simCommit with
    | none =>
      simp only [g2Relate, hf, hsc, PMF.toOuterMeasure_bind_apply]
      have hinner : ∀ r,
          PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
            ({ cache := s.sim.cache, status := .pending b h r,
               opened := ph.opened, recState := .waiting } : HonestState)))
            {t | badG t} ≤
            Set.indicator {r | r ∈ salts} (fun _ => (1 : ℝ≥0∞)) r := by
        intro r
        by_cases hbad : (s.sim.cache.lookup (b, r)).isSome = true
        · simp only [Set.indicator_of_mem (show r ∈ {r | r ∈ salts} from hlookup r hbad)]
          calc _ ≤ ((dyadicSample outBits κ).eval.map _).toOuterMeasure Set.univ :=
                MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact PMF.tsum_coe _
        · have hzero : PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
              ({ cache := s.sim.cache, status := .pending b h r,
                 opened := ph.opened, recState := .waiting } : HonestState)))
              {t | badG t} = 0 := by
            rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff,
              Set.disjoint_left]
            intro h _ hh
            exact hbad hh
          simp [hzero]
      calc ∑' r, (dyadicSample saltBits κ).eval r *
              PMF.toOuterMeasure ((dyadicSample outBits κ).eval.map (fun h =>
                ({ cache := s.sim.cache, status := .pending b h r,
                   opened := ph.opened, recState := .waiting } : HonestState)))
                {t | badG t}
          ≤ ∑' r, (dyadicSample saltBits κ).eval r *
              Set.indicator {r | r ∈ salts} (fun _ => 1) r :=
            tsum_le_tsum fun r => by gcongr; exact hinner r
        _ = (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} := by
            rw [PMF.toOuterMeasure_apply]
            refine tsum_congr fun r => ?_
            by_cases hm : r ∈ salts <;> simp [hm]
        _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
        _ = (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by simp [salts]
    | some h =>
      simp only [g2Relate, hf, hsc, hso, PMF.toOuterMeasure_map_apply]
      let f : ℕ → HonestState := fun r =>
        { cache := s.sim.cache, status := .pending b h r,
          opened := ph.opened, recState := simRecToRO b s.sim.recState }
      have hsub : f ⁻¹' {t | badG t} ⊆ {r | r ∈ salts} := fun r hr => hlookup r hr
      calc (dyadicSample saltBits κ).eval.toOuterMeasure (f ⁻¹' {t | badG t})
          ≤ (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} :=
            MeasureTheory.OuterMeasure.mono _ hsub
        _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
        _ = (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by simp [salts]

private theorem g2Relate_badProb_of_revealed (saltBits outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {s : G2State} (hinv : G2Inv C s) {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} =
      if s.badAtReveal then 1 else 0 := by
  rcases hinv with ⟨hidle, hact⟩
  cases hf : s.fcomState with
  | idle => have := (hidle hf).2.1; simp [hso] at this
  | active b ph =>
    have hsc_some := ((hact b ph hf).2.1 o hso).2
    cases hsc : s.sim.simCommit with
    | none => simp [hsc] at hsc_some
    | some h =>
      cases hbad : s.badAtReveal <;>
        simp [g2Relate, hf, hsc, hso, hbad, badG, PMF.toOuterMeasure_pure_apply]

private theorem g2Step_preserves_revealed {saltBits outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    {s : G2State} {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support,
      x.2.sim.simOpen = some o ∧ x.2.badAtReveal = s.badAtReveal := by
  intro ⟨a, s'⟩ hm
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases fin2_cases i with rfl | rfl
    · cases x <;> cases hf : s.fcomState <;> (
        simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        exact ⟨(Prod.mk.inj hm).2 ▸ hso, congrArg G2State.badAtReveal (Prod.mk.inj hm).2⟩
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩))
  · simp only [g2Step, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩
  · cases q with
    | readCommit =>
      cases hsc : s.sim.simCommit with
      | some _ =>
        simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hsc, hf, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
        | active _ _ =>
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩
    | readOpen =>
      simp only [g2Step, hso, PMF.mem_support_pure_iff] at hm; cases hm; exact ⟨hso, rfl⟩
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; exact ⟨hso, rfl⟩
      · cases hrec : s.sim.recState with
        | committed _ | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm; exact ⟨hso, rfl⟩
        | waiting =>
          cases hsc : s.sim.simCommit with
          | some h =>
            by_cases hch : c = h <;> (
              simp only [g2Step, h1c, hrec, hsc, hch, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, rfl⟩)
          | none =>
            cases hf : s.fcomState with
            | idle =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_pure_iff] at hm
              cases hm; exact ⟨hso, rfl⟩
            | active _ _ =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte, PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h <;> (
                simp only [hch, ↓reduceIte] at heq
                obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩)
    | deliverOpen o' =>
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; exact ⟨hso, rfl⟩
      · cases hrec : s.sim.recState with
        | waiting | opened =>
          simp only [g2Step, h1c, hrec, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm; exact ⟨hso, rfl⟩
        | committed _ =>
          by_cases hoo : o' = o <;> (
            simp only [g2Step, h1c, hrec, hso, hoo, ↓reduceIte, PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨by simp [hso], rfl⟩)
  · by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨_, _⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      cases hm; exact ⟨hso, rfl⟩
  · simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨_, _⟩, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact ⟨hso, rfl⟩

private theorem g2_badProb_of_revealed {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) {s : G2State} (hinv : G2Inv C s)
    {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog s).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
      {x | badG x.2} = if s.badAtReveal then 1 else 0 := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    exact g2Relate_badProb_of_revealed saltBits outBits κ hinv hso
  | query_bind q k ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
      PMF.toOuterMeasure_bind_apply]
    have hconst : ∀ x ∈ (g2Step saltBits outBits κ C q s).support,
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} = if s.badAtReveal then 1 else 0 := by
      intro x hx
      have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv x hx
      obtain ⟨hso', hbad'⟩ := g2Step_preserves_revealed q hso x hx
      rw [ih x.1 hinv' hso', hbad']
    calc ∑' x, (g2Step saltBits outBits κ C q s) x *
            ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
                (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
              {y | badG y.2}
        = ∑' x, (g2Step saltBits outBits κ C q s) x * (if s.badAtReveal then 1 else 0) := by
          refine tsum_congr fun x => ?_
          by_cases hx : x ∈ (g2Step saltBits outBits κ C q s).support
          · rw [hconst x hx]
          · have h0 : (g2Step saltBits outBits κ C q s) x = 0 := by
              simpa [PMF.mem_support_iff] using hx
            rw [h0, zero_mul, zero_mul]
      _ = (∑' x, (g2Step saltBits outBits κ C q s) x) * (if s.badAtReveal then 1 else 0) :=
          ENNReal.tsum_mul_right
      _ = if s.badAtReveal then 1 else 0 := by rw [PMF.tsum_coe, one_mul]
  | sample_bind u k ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    calc ∑' v, (ProbComp.unifFin u).eval v *
            PMF.toOuterMeasure ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k v) s).bind
                (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
              {y | badG y.2}
        = ∑' v, (ProbComp.unifFin u).eval v * (if s.badAtReveal then 1 else 0) := by
          refine tsum_congr fun v => by rw [ih v hinv hso]
      _ = (∑' v, (ProbComp.unifFin u).eval v) * (if s.badAtReveal then 1 else 0) :=
          ENNReal.tsum_mul_right
      _ = if s.badAtReveal then 1 else 0 := by rw [PMF.tsum_coe, one_mul]

private theorem g2_step_unrev_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹)
    (hdom : ∀ a s', (a, s') ∈ (g2Step saltBits outBits κ C q s).support →
      s'.sim.simOpen = none ∧ g2Pot s' m ≤ g2Pot s (m + 1)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  calc ∑' x, (g2Step saltBits outBits κ C q s) x *
          ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
              (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
            {y | badG y.2}
      ≤ ∑' x, (g2Step saltBits outBits κ C q s) x *
          ((g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) := by
        refine tsum_le_tsum fun ⟨a, s'⟩ => ?_
        by_cases hx : (a, s') ∈ (g2Step saltBits outBits κ C q s).support
        · have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv (a, s') hx
          obtain ⟨hso', hpot'⟩ := hdom a s' hx
          gcongr; exact (ih a s' hinv' hso').trans (by gcongr)
        · simp only [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul, zero_mul]
    _ = (∑' x, (g2Step saltBits outBits κ C q s) x) *
          ((g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :=
        ENNReal.tsum_mul_right
    _ = (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
        rw [PMF.tsum_coe, one_mul]

private theorem g2_reveal_r_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (b : Bool) (f : ℕ → ROExecSpec q × G2State)
    (hmem_f : ∀ r, r ∈ (dyadicSample saltBits κ).eval.support →
      f r ∈ (g2Step saltBits outBits κ C q s).support)
    (hf : ∀ r, (f r).2.sim.simOpen = some (b, r) ∧
      (f r).2.badAtReveal = (s.sim.cache.lookup (b, r)).isSome)
    (hlen : s.sim.cache.length ≤ g2Pot s (m + 1)) :
    ∑' r, (dyadicSample saltBits κ).eval r *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  let salts : List ℕ := s.sim.cache.map (fun ⟨⟨_, r'⟩, _⟩ => r')
  calc ∑' r, (dyadicSample saltBits κ).eval r *
          ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
              (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
            {y | badG y.2}
      ≤ ∑' r, (dyadicSample saltBits κ).eval r *
          Set.indicator {r | r ∈ salts} (fun _ => 1) r := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (dyadicSample saltBits κ).eval.support
        · have hinv' := g2Step_preserves_inv saltBits outBits κ C q s hinv (f r) (hmem_f r hr)
          obtain ⟨hso', hbad'⟩ := hf r
          rw [g2_badProb_of_revealed saltBits outBits κ C (k (f r).1) hinv' hso', hbad']
          by_cases hb : (s.sim.cache.lookup (b, r)).isSome = true
          · have hm : r ∈ {r | r ∈ salts} := mem_map_snd_of_lookup_isSome hb
            simp [hb, Set.indicator_of_mem hm]
          · simp [hb]
        · simp only [PMF.mem_support_iff, not_not] at hr; rw [hr, zero_mul, zero_mul]
    _ = (dyadicSample saltBits κ).eval.toOuterMeasure {r | r ∈ salts} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        by_cases hm : r ∈ salts <;> simp [hm]
    _ ≤ (salts.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
        toOuterMeasure_dyadicSample_mem_list_le saltBits κ salts
    _ ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
        simp only [salts, List.length_map]; gcongr

private theorem g2_reveal_map_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (b : Bool) (f : ℕ → ROExecSpec q × G2State)
    (hmap : g2Step saltBits outBits κ C q s = (dyadicSample saltBits κ).eval.map f)
    (hf : ∀ r, (f r).2.sim.simOpen = some (b, r) ∧
      (f r).2.badAtReveal = (s.sim.cache.lookup (b, r)).isSome)
    (hlen : s.sim.cache.length ≤ g2Pot s (m + 1)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤
    (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  have hrew : ∑' x, (g2Step saltBits outBits κ C q s) x *
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} =
      ∑' r, (dyadicSample saltBits κ).eval r *
        ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k (f r).1) (f r).2).bind
            (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
          {y | badG y.2} := by
    have := PMF.toOuterMeasure_bind_apply (g2Step saltBits outBits κ C q s)
      (fun x => (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))) {y | badG y.2}
    rw [← this, hmap, PMF.bind_map, PMF.toOuterMeasure_bind_apply]; rfl
  rw [hrew]
  exact g2_reveal_r_bound saltBits outBits κ C q k hinv b f
    (fun r hr => by rw [hmap, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩) hf hlen

private theorem g2_step_pure_same {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) {s : G2State} {m : ℕ}
    (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹)
    (a₀ : ROExecSpec q) (hpure : g2Step saltBits outBits κ C q s = PMF.pure (a₀, s)) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
  g2_step_unrev_bound saltBits outBits κ C q k hinv ih fun _ _ hm => by
    rw [hpure, PMF.mem_support_pure_iff] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩

private theorem g2_step_readOpen {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (k : ROExecSpec (.inr (.inr (.inl .readOpen))) → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  cases hf : s.fcomState with
  | idle =>
    exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv hso ih
      (.inr (.inl (.openMsg none))) (by simp [g2Step, hso, hf])
  | active b ph =>
    cases hop : ph.opened with
    | false =>
      exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv hso ih
        (.inr (.inl (.openMsg none))) (by simp [g2Step, hso, hf, hop])
    | true =>
      cases hsc : s.sim.simCommit with
      | some h =>
        refine g2_reveal_map_bound saltBits outBits κ C (.inr (.inr (.inl .readOpen))) k hinv b
          (fun r => (.inr (.inl (.openMsg (some (b, r)))),
            { s with
              sim := { s.sim with
                cache := ((b, r), h) :: s.sim.cache, simOpen := some (b, r) }
              badAtReveal := (s.sim.cache.lookup (b, r)).isSome }))
          (by simp [g2Step, hso, hf, hop, hsc]) (fun _ => ⟨rfl, rfl⟩) (by simp [g2Pot, hf])
      | none =>
        let stepF (h r : ℕ) : ROExecSpec (.inr (.inr (.inl .readOpen))) × G2State :=
          (.inr (.inl (.openMsg (some (b, r)))),
            { sim := { s.sim with
                cache := ((b, r), h) :: s.sim.cache
                simCommit := some h
                simOpen := some (b, r) }
              fcomState := .active b ph
              badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
        have hrew : ∑' x,
              (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s) x *
              PMF.toOuterMeasure
                (PMF.bind
                  (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2)
                  (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                {y | badG y.2} =
            ∑' h, (dyadicSample outBits κ).eval h *
              ∑' r, (dyadicSample saltBits κ).eval r *
                PMF.toOuterMeasure
                  (PMF.bind
                    (ProbOracleComp.runWith (g2Step saltBits outBits κ C)
                      (k (stepF h r).1) (stepF h r).2)
                    (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                  {y | badG y.2} := by
          have h1 := PMF.toOuterMeasure_bind_apply
            (g2Step saltBits outBits κ C (.inr (.inr (.inl .readOpen))) s)
            (fun x => PMF.bind
              (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2)
              (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
            {y | badG y.2}
          rw [← h1]
          simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
            PMF.toOuterMeasure_bind_apply, Function.comp_apply]; rfl
        rw [hrew]
        calc ∑' h, (dyadicSample outBits κ).eval h *
                ∑' r, (dyadicSample saltBits κ).eval r *
                  PMF.toOuterMeasure
                    (PMF.bind
                      (ProbOracleComp.runWith (g2Step saltBits outBits κ C)
                        (k (stepF h r).1) (stepF h r).2)
                      (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                    {y | badG y.2}
            ≤ ∑' h, (dyadicSample outBits κ).eval h *
                ((g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) := by
              refine tsum_le_tsum fun h => ?_
              by_cases hh : h ∈ (dyadicSample outBits κ).eval.support
              · gcongr
                refine g2_reveal_r_bound saltBits outBits κ C
                  (.inr (.inr (.inl .readOpen))) k hinv b (stepF h)
                  (fun r hr => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp [g2Pot, hf])
                simp only [g2Step, hso, hf, hop, hsc, ↓reduceIte,
                  PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
                exact ⟨h, hh, r, hr, rfl⟩
              · simp only [PMF.mem_support_iff, not_not] at hh; rw [hh, zero_mul, zero_mul]
          _ = (∑' h, (dyadicSample outBits κ).eval h) *
                ((g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :=
              ENNReal.tsum_mul_right
          _ = (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
              rw [PMF.tsum_coe, one_mul]

private theorem g2_step_deliverOpen {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (o : ROCommitQuery)
    (k : ROExecSpec (.inr (.inr (.inl (.deliverOpen o)))) → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  by_cases h1c : (1 : Fin 2) ∈ C
  · exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv hso
      ih (.inr (.inl .ack)) (by simp [g2Step, h1c])
  · cases hrec : s.sim.recState with
    | waiting | opened =>
      exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv hso
        ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec])
    | committed hRec =>
      cases hf : s.fcomState with
      | idle =>
        exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv
          hso ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec, hso, hf])
      | active b ph =>
        cases hop : ph.opened with
        | false =>
          exact g2_step_pure_same saltBits outBits κ C (.inr (.inr (.inl (.deliverOpen o)))) k hinv
            hso ih (.inr (.inl .ack)) (by simp [g2Step, h1c, hrec, hso, hf, hop])
        | true =>
          refine g2_reveal_map_bound saltBits outBits κ C
            (.inr (.inr (.inl (.deliverOpen o)))) k hinv b
            (fun r =>
              let sim₁ : ROCommitSimState :=
                { s.sim with
                  cache := ((b, r), hRec) :: s.sim.cache
                  simOpen := some (b, r) }
              let badF := (s.sim.cache.lookup (b, r)).isSome
              if o = (b, r) then
                let sF' : CommitmentState :=
                  if ph.opened && ph.recDelivered then
                    .active b { ph with openDelivered := true }
                  else .active b ph
                (.inr (.inl .ack),
                  { sim := { sim₁ with recState := .opened }
                    fcomState := sF', badAtReveal := badF })
              else (.inr (.inl .ack), { s with sim := sim₁, badAtReveal := badF }))
            (by simp [g2Step, h1c, hrec, hso, hf, hop])
            (fun r => by by_cases hoo : o = (b, r) <;> simp [hoo])
            (by simp [g2Pot, hf])

private theorem g2_step_nonReveal_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv C s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv C s' → s'.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k a) s').bind
          (fun (a, s'') => (g2Relate saltBits outBits κ s'').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    ∑' x, (g2Step saltBits outBits κ C q s) x *
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k x.1) x.2).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {y | badG y.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · refine g2_step_unrev_bound saltBits outBits κ C (.inl (i, x)) k hinv ih fun a s' hm => ?_
    rcases fin2_cases i with rfl | rfl
    · cases x <;> cases hf : s.fcomState <;> (
        simp only [g2Step, ↓reduceIte, hf, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
    · by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, one_ne_zero, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      · cases x <;> cases hf : s.fcomState <;> (
          simp only [g2Step, one_ne_zero, h1c, hf, ↓reduceIte] at hm
          (try split_ifs at hm) <;> (
            rw [PMF.mem_support_pure_iff] at hm
            obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩))
  · exact g2_step_pure_same saltBits outBits κ C (.inr (.inl (i, x))) k hinv hso ih
      (.inl none) (by simp [g2Step])
  · cases q with
    | readCommit =>
      refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inl .readCommit))) k hinv ih
        fun a s' hm => ?_
      cases hsc : s.sim.simCommit with
      | some h =>
        simp only [g2Step, hsc, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      | none =>
        cases hf : s.fcomState with
        | idle =>
          simp only [g2Step, hsc, hf, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
        | active _ _ =>
          simp only [g2Step, hsc, hf, PMF.mem_support_map_iff] at hm
          obtain ⟨_, _, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
    | readOpen => exact g2_step_readOpen saltBits outBits κ C k hinv hso ih
    | deliverCommit c =>
      refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inl (.deliverCommit c)))) k
        hinv ih fun a s' hm => ?_
      by_cases h1c : (1 : Fin 2) ∈ C
      · simp only [g2Step, h1c, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
      · cases hrec : s.sim.recState with
        | committed _ | opened =>
          simp only [g2Step, h1c, ↓reduceIte, hrec, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
        | waiting =>
          cases hsc : s.sim.simCommit with
          | some h =>
            by_cases hch : c = h <;> cases hf : s.fcomState <;> (
              simp only [g2Step, h1c, hrec, hsc, hch, hf, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
          | none =>
            cases hf : s.fcomState with
            | idle =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte,
                PMF.mem_support_pure_iff] at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
            | active _ _ =>
              simp only [g2Step, h1c, hrec, hsc, hf, ↓reduceIte,
                PMF.mem_support_map_iff] at hm
              obtain ⟨h, _, heq⟩ := hm
              by_cases hch : c = h <;> (
                simp only [hch, ↓reduceIte] at heq
                obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩)
    | deliverOpen o => exact g2_step_deliverOpen saltBits outBits κ C o k hinv hso ih
  · refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inr (.inl (i, q))))) k
      hinv ih fun a s' hm => ?_
    by_cases hi : i ∈ C
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨_, cache'⟩, hv, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨hso, g2Pot_le_of_fcom_eq rfl (memoize_length_le hv)⟩
    · simp only [g2Step, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact ⟨hso, g2Pot_le_of_cache_le le_rfl⟩
  · refine g2_step_unrev_bound saltBits outBits κ C (.inr (.inr (.inr (.inr q)))) k
      hinv ih fun a s' hm => ?_
    simp only [g2Step, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨_, cache'⟩, hv, heq⟩ := hm; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact ⟨hso, g2Pot_le_of_fcom_eq rfl (memoize_length_le hv)⟩

private theorem g2_badProb_le {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {prog : ProbOracleComp ROExecSpec α} {n : ℕ}
    (hbd : ProbOracleComp.IsQueryBounded prog n) :
    ∀ (s : G2State), G2Inv C s → s.sim.simOpen = none →
      ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog s).bind
          (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·))).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  induction hbd with
  | pure a m =>
    intro s _ hso
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    cases hf : s.fcomState with
    | idle => simp [g2Relate, hf, badG, PMF.toOuterMeasure_pure_apply]
    | active b ph =>
      calc (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t}
          ≤ (s.sim.cache.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ :=
            g2Relate_badProb_le saltBits outBits κ s hso
        _ ≤ (g2Pot s m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
            gcongr; simp [g2Pot, hf]
  | liftBind q k m _ ih =>
    cases q with
    | inl u =>
      intro s hinv hso
      have hfree : OracleComp.query (Sum.inl u) >>= k =
          ProbOracleComp.sample (ProbComp.unifFin u) >>= k := by
        rw [ProbOracleComp.sample_unifFin]
      simp only [Sum.elim_inl, Nat.add_zero]
      rw [hfree, ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
      calc ∑' v, (ProbComp.unifFin u).eval v *
              PMF.toOuterMeasure
                ((ProbOracleComp.runWith (g2Step saltBits outBits κ C) (k v) s).bind
                  (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)))
                {x | badG x.2}
          ≤ ∑' v, (ProbComp.unifFin u).eval v *
              ((g2Pot s m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :=
            tsum_le_tsum fun v => by gcongr; exact ih v s hinv hso
        _ = (∑' v, (ProbComp.unifFin u).eval v) *
              ((g2Pot s m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :=
            ENNReal.tsum_mul_right
        _ = (g2Pot s m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by rw [PMF.tsum_coe, one_mul]
    | inr q =>
      intro s hinv hso
      have hfree : OracleComp.query (Sum.inr q) >>= k = ProbOracleComp.query q >>= k := rfl
      simp only [Sum.elim_inr]
      rw [hfree, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
        PMF.toOuterMeasure_bind_apply]
      exact g2_step_nonReveal_bound saltBits outBits κ C q k hinv hso ih

/-! ### Main theorem for honest committer (`0 ∉ C`) -/

/-- When the committer is honest (`0 ∉ C`, covering both `C = ∅` and `C = {1}`), `roCommitProtocol`
realizes `fcom` via `roCommitSim` with dummy-adversary distinguishing advantage at most
`(pZ.eval κ - 1) / 2 ^ saltBits κ`. -/
theorem advantage_roCommit_honestCommitter (saltBits outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C Z κ z ≤
      ((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ := by
  have hid := g1_g0_identicalUntilBad saltBits outBits κ C
  have hclose : CloseTo
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {})
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
      (PMF.toOuterMeasure
        (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
        {x | badG x.2}) :=
    (hid.closeTo_run (Z κ z) {}).symm
  have hsim := g2_simulates_g1 saltBits outBits κ C (Z κ z)
  have hbad : PMF.toOuterMeasure
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {})
      {x | badG x.2} ≤
      ((pZ.eval κ - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
    rw [← hsim]
    have hle := g2_badProb_le saltBits outBits κ C (probIsQueryBounded_of_polyBounded (hZ κ z))
      {} ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩ rfl
    have hpot0 : g2Pot {} (pZ.eval κ) = pZ.eval κ - 1 := by
      simp only [g2Pot, List.length_nil, Nat.zero_add]
      split_ifs with hq <;> omega
    simpa only [hpot0] using hle
  have hclose' := hclose.mono hbad
  have hadv := advantage_le_of_closeTo_div_two_pow hclose'
  have hreal : PMF.map Prod.fst
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {}) =
      (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval := by
    rw [g0_to_realFn, ← real_to_realFn saltBits outBits h0]
  have hideal : PMF.map Prod.fst
      (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {}) =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval := by
    have hfst := congrArg (PMF.map Prod.fst) hsim
    rw [← hfst, PMF.map_bind]
    have hdrop : (fun (x : Bool × G2State) =>
        ((g2Relate saltBits outBits κ x.2).map (x.1, ·)).map Prod.fst) =
        fun x => PMF.pure x.1 := by
      funext ⟨a, s'⟩
      rw [PMF.map_comp]
      have hconst : Prod.fst ∘ (fun y : HonestState => (a, y)) = Function.const _ a := rfl
      rw [hconst, PMF.map_const]
    rw [hdrop]
    change PMF.map Prod.fst (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (Z κ z) {}) = _
    exact g2_to_ideal saltBits outBits h0 Z κ z
  rw [hreal, hideal] at hadv
  exact hadv

end Cslib.Crypto.Protocols.UC

end
